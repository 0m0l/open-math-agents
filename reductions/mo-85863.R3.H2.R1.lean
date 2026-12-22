import OMAReductions.R_mo_85863_R3

/-!
# A finite signed multiset identity and two quadratic coefficient bounds

Reduction mo-85863.R3.H2.R1 by @Valdemar1703.
Source: Wadim Zudilin, https://mathoverflow.net/questions/85863

Expand only the last product in the sum grouped by s = j + m.
The new free index is a = m - b. The alternating polynomial that
remains has order t = s - 2a and uses 2R + t elementary labels.

H1 concerns short intervals and low orders. It implies positivity for
all k ≥ 13n, a lower band 196i ≤ (n+k)(n+29k), and an upper band
169i + 6k² > 169n(n+4k), in addition to the known upper edge.
For the upper band, a missed high label costs at least S+1 in degree
until the remaining order reaches S = floor(k/13). This file proves
the implication. The counting proof of H1 is in desk note 2950215.
H2 is the remaining middle range.

Credit: @bigdegenenergy for the parent split, @masmt555 for R1
(Gaussian preliminaries and the old upper band), the s grouping in
root desk note 2393025 and @mariebks for the signed expansion in
note 2398074. See also @dzako and collaborators, PR 300340, for the
earlier 32n split using logarithmic derivatives. See step note 2950212
for the finite expansion and the new ranges.
-/

namespace OMA.R_mo_85863_R3_H2_R1
open Polynomial Finset OMA.S_mo_85863

/-- An elementary symmetric polynomial on a short interval, with the signed multiset correction.
A paper proof by counting pairs of labels is in the step's desk notes. -/
def H1 : Prop := ∀ R K M t i : ℕ, 13*t ≤ K → K ≤ R → R+7*t+1 ≤ M →
    0 ≤ (∑ b ∈ range (t/2+1),
      (-1 : ℤ[X])^b * X^(K*b + b.choose 2) * qbinom (R+b) b *
        (X^((t-2*b).choose 2) * qbinom M (t-2*b))).coeff i

/-- Only the inner coefficients in rows below the linear cutoff. -/
def H2 : Prop := ∀ n k i : ℕ, 3 ≤ n → k < 13*n →
    (n+k)*(n+29*k) < 196*i → i+2*k < n*(n+4*k) →
    169*i + 6*k^2 ≤ 169*(n*(n+4*k)) → 0 ≤ (U n k k).coeff i

/- Gaussian preliminaries adapted from masmt555's R1 reduction. -/
theorem poch_end (m : ℕ) : qPoch (m+1) = qPoch m * (1-X^(m+1)) := by
  unfold qPoch
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (a:=1) (b:=m) (by omega),
    Finset.prod_insert (by simp)]
  exact mul_comm _ _

theorem qzero {n m : ℕ} (h : n < m) : qbinom n m = 0 := by
  induction n generalizing m with
  | zero => cases m with | zero => omega | succ m => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => simp [qbinom, ih (show n < m by omega), ih (show n < m+1 by omega)]

theorem diag (n : ℕ) : qbinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qbinom, ih, qzero (show n<n+1 by omega)]

theorem pos_zero (i : ℕ) : 0 ≤ (0 : ℤ[X]).coeff i := by simp
theorem pos_one (i : ℕ) : 0 ≤ (1 : ℤ[X]).coeff i := by
  simp [coeff_one]; split <;> positivity
theorem pos_x (n i : ℕ) : 0 ≤ (X^n : ℤ[X]).coeff i := by
  rw [coeff_X_pow]; split <;> positivity
theorem pos_add {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i)
    (i : ℕ) : 0 ≤ (p+q).coeff i := by
  rw [coeff_add]; exact add_nonneg (hp i) (hq i)
theorem pos_mul {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i)
    (i : ℕ) : 0 ≤ (p*q).coeff i := by
  rw [coeff_mul]; exact sum_nonneg fun z _ => mul_nonneg (hp _) (hq _)
theorem pos_sum (s : Finset ℕ) (f : ℕ → ℤ[X]) (hf : ∀ j ∈ s, ∀ i, 0 ≤ (f j).coeff i)
    (i : ℕ) : 0 ≤ (∑ j ∈ s, f j).coeff i := by
  rw [finsetSum_coeff]; exact sum_nonneg fun j hj => hf j hj i
theorem pos_q (n m : ℕ) : ∀ i, 0 ≤ (qbinom n m).coeff i := by
  induction n generalizing m with
  | zero => cases m with | zero => exact pos_one | succ m => exact pos_zero
  | succ n ih => cases m with
    | zero => exact pos_one
    | succ m => exact pos_add (ih m) (pos_mul (pos_x _) (ih _))

theorem q_cancel (n m : ℕ) : qbinom n m * qPoch m =
    ∏ i ∈ range m, (1-X^(n-i)) := by
  let tail (n m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (n-i))
  have tail_end (n m : ℕ) : tail n (m+1) = tail n m * (1-X^(n-m)) := by
    simp [tail, prod_range_succ]
  have tail_start (n m : ℕ) : tail (n+1) (m+1) = tail n m * (1-X^(n+1)) := by
    simp [tail, prod_range_succ', Nat.succ_sub_succ_eq_sub]
  have tail_zero {n m : ℕ} (h : n < m) : tail n m = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr h)
    simp
  have cancel (n m : ℕ) : qbinom n m * qPoch m = tail n m := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => simp [qbinom, qPoch, tail]
      | succ m => rw [qzero (by omega), zero_mul, tail_zero (by omega)]
    | succ n ih =>
      cases m with
      | zero => simp [qbinom, qPoch, tail]
      | succ m =>
        by_cases h : m ≤ n
        · change (qbinom n m + X^(m+1)*qbinom n (m+1)) * qPoch (m+1) = _
          rw [add_mul, mul_assoc, ih (m+1), poch_end, ← mul_assoc, ih m,
            tail_end, tail_start]
          have hx : (X : ℤ[X])^(n+1) = X^(m+1)*X^(n-m) := by
            rw [← pow_add]; congr 1; omega
          rw [hx]; ring
        · rw [qzero (by omega), zero_mul, tail_zero (by omega)]
  exact cancel n m

theorem q_monic {a b : ℕ} (hab : b ≤ a) : (qbinom a b).IsMonicOfDegree (b*(a-b)) := by
  induction a generalizing b with
  | zero =>
    have hb : b=0 := by omega
    subst b
    simp [qbinom,isMonicOfDegree_zero_iff]
  | succ a ih =>
    cases b with
    | zero => simp [qbinom,isMonicOfDegree_zero_iff]
    | succ b =>
      change (qbinom a b + X^(b+1)*qbinom a (b+1)).IsMonicOfDegree _
      by_cases he : b=a
      · subst b
        rw [qzero (n := a) (m := a+1) (by omega),mul_zero,add_zero]
        simpa using ih (le_refl a)
      · have hb : b+1 ≤ a := by omega
        obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hb
        have h := (isMonicOfDegree_X_pow ℤ (b+1)).mul (ih hb)
        have heq : b+1+(b+1)*(a-(b+1))=(b+1)*(a+1-(b+1)) := by
          rw [show a-(b+1)=r by omega,show a+1-(b+1)=r+1 by omega];ring
        rw [← heq]
        apply h.add_left
        rw [(ih (show b ≤ a by omega)).natDegree_eq,show a-b=r+1 by omega,
          show a-(b+1)=r by omega]
        nlinarith

theorem poch_ne (m : ℕ) : qPoch m ≠ 0 := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    rw [poch_end]; apply mul_ne_zero ih
    intro h; have hh := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp [coeff_sub, coeff_X_pow] at hh


theorem factorial (a b : ℕ) :
    qbinom (a+b) b * qPoch b * qPoch a = qPoch (a+b) := by
  rw [q_cancel]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ', Nat.add_succ, poch_end (a+b)]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [← ih, Nat.succ_eq_add_one]
    ring

theorem flag (a b c : ℕ) :
    qbinom (a+(b+c)) (b+c) * qbinom (b+c) c =
      qbinom (a+b) b * qbinom (a+b+c) c := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (poch_ne c) (poch_ne b)) (poch_ne a))
  calc
    _ = qbinom (a+(b+c)) (b+c) * qPoch (b+c) * qPoch a := by
      conv_rhs => rw [← factorial b c]
      ring
    _ = qPoch (a+b+c) := by rw [factorial, Nat.add_assoc]
    _ = qbinom (a+b+c) c * qPoch c * qPoch (a+b) := (factorial _ _).symm
    _ = _ := by
      conv_lhs => rw [← factorial a b]
      ring

theorem choose_twice (x : ℕ) : 2 * x.choose 2 + x = x^2 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

/-- Finite product expansion, in the forward variable. -/
theorem signed_tail (d m : ℕ) :
    qbinom (d+m) m * qPoch m =
      ∑ b ∈ range (m+1), (-1 : ℤ[X])^b * X^(d*b+(b+1).choose 2) * qbinom m b := by
  let S (d b : ℕ) : ℤ[X] := (-1)^b * X^(d*b+(b+1).choose 2)
  change _ = ∑ b ∈ range (m+1), S d b * qbinom m b
  apply mul_right_cancel₀ (poch_ne d)
  rw [factorial]
  induction m generalizing d with
  | zero => simp [S, qbinom]
  | succ m ih =>
    have step (b : ℕ) :
        S d (b+1) * qbinom (m+1) (b+1) =
          -(X^(d+1)) * (S (d+1) b * qbinom m b) +
            S (d+1) (b+1) * qbinom m (b+1) := by
      have h : d*(b+1)+(b+1+1).choose 2 = d+1+((d+1)*b+(b+1).choose 2) := by
        rw [Nat.choose_succ_succ (b+1) 1, Nat.choose_one_right]
        ring
      have h' : (d+1)*(b+1)+(b+1+1).choose 2 =
          d*(b+1)+(b+1+1).choose 2+(b+1) := by ring
      unfold S
      rw [qbinom, h', h, pow_add _ _ (b+1), pow_add _ (d+1), pow_succ (-1 : ℤ[X])]
      ring
    rw [sum_range_succ', sum_congr rfl (fun b _ => step b), sum_add_distrib, ← mul_sum,
      add_assoc]
    have hs : (∑ b ∈ range (m+1), S (d+1) (b+1) * qbinom m (b+1)) +
        S d 0 * qbinom (m+1) 0 = ∑ b ∈ range (m+1), S (d+1) b * qbinom m b := by
      have h0 : S d 0 * qbinom (m+1) 0 = S (d+1) 0 * qbinom m 0 := by simp [S,qbinom]
      rw [h0, ← sum_range_succ' (fun b ↦ S (d+1) b * qbinom m b), sum_range_succ, qzero (show m < m+1 by omega),
        mul_zero, add_zero]
    rw [hs, show d+(m+1) = d+1+m by omega, ih (d+1), poch_end]
    ring

/- Two finite changes of indices. -/
theorem sum_jm (n : ℕ) (f g : ℕ → ℕ → ℤ[X])
    (h : ∀ j m, m ≤ j → j+m ≤ n → f j m = g (j+m) m) :
    (∑ j ∈ range (n+1), ∑ m ∈ range (min j (n-j)+1), f j m) =
    ∑ s ∈ range (n+1), ∑ m ∈ range (s/2+1), g s m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1 + a.2, a.2⟩) (fun a _ => ⟨a.1-a.2, a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,m⟩ hm; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨s,m⟩ hm; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨j,m⟩ hm; simp
  · rintro ⟨s,m⟩ hm; simp only [mem_sigma, mem_range] at hm
    simp [Nat.sub_add_cancel (show m ≤ s by omega)]
  · rintro ⟨j,m⟩ hm; simp only [mem_sigma, mem_range] at hm
    exact h j m (by omega) (by omega)

theorem sum_mb (s : ℕ) (f g : ℕ → ℕ → ℤ[X])
    (h : ∀ a b, 2*(a+b) ≤ s → f (a+b) b = g a b) :
    (∑ m ∈ range (s/2+1), ∑ b ∈ range (m+1), f m b) =
    ∑ a ∈ range (s/2+1), ∑ b ∈ range ((s-2*a)/2+1), g a b := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1-a.2, a.2⟩) (fun a _ => ⟨a.1+a.2, a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m,b⟩ hm; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨a,b⟩ hm; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨m,b⟩ hm; simp only [mem_sigma, mem_range] at hm
    simp [Nat.sub_add_cancel (show b ≤ m by omega)]
  · rintro ⟨a,b⟩ hm; simp
  · rintro ⟨m,b⟩ hm; simp only [mem_sigma, mem_range] at hm
    have hh := h (m-b) b (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hh
    exact hh

theorem swap_letters (a m k : ℕ) :
    qbinom (a+m+k) k * qbinom (a+m) m =
    qbinom (a+k) k * qbinom (a+k+m) m := by
  have hs : qbinom (m+k) k = qbinom (k+m) m := by
    apply mul_right_cancel₀ (mul_ne_zero (poch_ne k) (poch_ne m))
    rw [← mul_assoc, factorial, mul_comm (qPoch k), ← mul_assoc, factorial, Nat.add_comm m]
  rw [mul_comm, ← flag a m k, ← flag a k m, hs, Nat.add_comm m]

/-- Group first by the sum of the two indices. -/
theorem regroup (n k : ℕ) :
    U n k k = ∑ s ∈ range (n+1), X^(2*k*s) * qbinom (n+k-s) k *
      ∑ m ∈ range (s/2+1), X^((s-m)^2 + m^2) *
        qbinom (2*(n+k-s)+s) (s-2*m) * qbinom (n+k-s+m) m *
          (qbinom (n+k-s+m) m * qPoch m) := by
  let f (j m : ℕ) := X^(j^2+(k+k)*j) * qbinom (n+k-j) k *
    (X^(m^2+(k+k)*m) * qbinom (2*n+2*k-j-m) (j-m) * qbinom (n+k-j) m *
      qbinom (n-j) m * qPoch m)
  have he : U n k k = ∑ j ∈ range (n+1), ∑ m ∈ range (min j (n-j)+1), f j m := by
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
  have h : qbinom (n+k-j) k * qbinom (n-j) m =
      qbinom (n+k-(j+m)) k * qbinom (n+k-(j+m)+m) m := by
    rw [show n+k-j=a+m+k by unfold a;omega,show n-j=a+m by unfold a;omega,
      show n+k-(j+m)=a+k by unfold a;omega, swap_letters]
  dsimp only [f]
  rw [show j+m-2*m=j-m by omega, show j+m-m=j by omega,
    show 2*(n+k-(j+m))+(j+m) = 2*n+2*k-j-m by omega]
  have hw : (X : ℤ[X])^(j^2+(k+k)*j) * X^(m^2+(k+k)*m) =
      X^(2*k*(j+m)) * X^(j^2+m^2) := by rw [← pow_add, ← pow_add]; congr 1; ring
  calc
    _ = (X^(j^2+(k+k)*j) * X^(m^2+(k+k)*m)) *
        (qbinom (n+k-j) k * qbinom (n-j) m) * qbinom (2*n+2*k-j-m) (j-m) *
        qbinom (n+k-j) m * qPoch m := by ring
    _ = _ := by
      rw [hw,h,show n+k-j=n+k-(j+m)+m by omega]
      ring

theorem power_identity (s a b d : ℕ) (h : 2*(a+b) ≤ s) :
    (s-(a+b))^2 + (a+b)^2 + (d*b+(b+1).choose 2) =
    (s+1).choose 2-a + (d*b+b.choose 2) + (s-2*a-2*b).choose 2 := by
  have h₀ : a ≤ (s+1).choose 2 := by
    rw [Nat.choose_succ_succ s 1, Nat.choose_one_right]; omega
  have he : s-(a+b) = (s-2*a-2*b) + (a+b) := by omega
  have he' : s = (s-2*a-2*b)+2*(a+b) := by omega
  have hq : (s+1)^2 = ((s-2*a-2*b)+2*(a+b)+1)^2 := by
    exact congrArg (fun x : ℕ => (x+1)^2) he'
  rw [he]
  nlinarith only [h₀, Nat.sub_add_cancel h₀, he', hq, choose_twice (s+1),
    choose_twice (s-2*a-2*b), choose_twice (b+1), choose_twice b]

section Packets
variable (F : ℕ → ℕ → ℕ → ℕ → ℤ[X])
variable (hF : ∀ R K M t, F R K M t =
    ∑ b ∈ range (t/2+1), (-1 : ℤ[X])^b * X^(K*b + b.choose 2) * qbinom (R+b) b *
      (X^((t-2*b).choose 2) * qbinom M (t-2*b)))
include hF

/-- Finite packet identity. Expand only the last q-Pochhammer ratio. -/
theorem packets (s d : ℕ) :
    (∑ m ∈ range (s/2+1), X^((s-m)^2 + m^2) *
        qbinom (2*d+s) (s-2*m) * qbinom (d+m) m * (qbinom (d+m) m * qPoch m)) =
    ∑ a ∈ range (s/2+1), X^((s+1).choose 2-a) * qbinom (d+a) a *
      F (d+a) d (2*d+s) (s-2*a) := by
  simp only [signed_tail, hF, mul_sum]
  apply sum_mb
  intro a b hab
  rw [show s-2*(a+b)=s-2*a-2*b by omega]
  let Z := qbinom (2*d+s) (s-2*a-2*b)
  calc
    _ = (-1 : ℤ[X])^b * X^((s-(a+b))^2+(a+b)^2+(d*b+(b+1).choose 2)) *
        (qbinom (d+(a+b)) (a+b) * qbinom (a+b) b) * Z := by
      rw [pow_add _ _ (d*b+(b+1).choose 2)]
      unfold Z
      ring
    _ = _ := by
      rw [power_identity s a b d hab, flag, pow_add _ _ ((s-2*a-2*b).choose 2),
        pow_add _ _ (d*b+b.choose 2)]
      unfold Z
      ring

omit hF in
theorem lower_ratio (N k : ℕ) : (1-X^(k+1))*qbinom N (k+1) = (1-X^(N-k))*qbinom N k := by
  let tail (n m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (n-i))
  have tail_end (n m : ℕ) : tail n (m+1) = tail n m * (1-X^(n-m)) := by
    simp [tail, prod_range_succ]
  have cancel (n m : ℕ) : qbinom n m*qPoch m=tail n m := q_cancel n m
  apply mul_right_cancel₀ (poch_ne k)
  calc
      _ = qbinom N (k+1)*qPoch (k+1) := by rw [poch_end]; ring
      _ = tail N (k+1) := cancel _ _
      _ = _ := by rw [tail_end, mul_assoc, cancel]; ring

omit hF in
theorem elementary_step (M r : ℕ) (hr : r ≤ M) :
    (X : ℤ[X])^((r+1).choose 2) * qbinom (M+1) (r+1) =
    X^((r+1).choose 2) * qbinom M (r+1) + X^M * (X^(r.choose 2) * qbinom M r) := by
  have hp : qbinom (M+1) (r+1) = qbinom M (r+1) + X^(M-r) * qbinom M r := by
    rw [qbinom]
    linear_combination -(lower_ratio M r)
  have he : (r+1).choose 2 + (M-r) = M + r.choose 2 := by
    nlinarith only [choose_twice (r+1), choose_twice r, Nat.sub_add_cancel hr]
  rw [hp, mul_add, ← mul_assoc, ← pow_add, he, pow_add, mul_assoc]

/-- Expose the largest label. If it is selected the order goes down by one. -/
theorem take_last (R K M t : ℕ) (ht : t ≤ M) :
    F R K (M+1) (t+1) = F R K M (t+1) + X^M * F R K M t := by
  let C (b : ℕ) := (-1 : ℤ[X])^b * X^(K*b + b.choose 2) * qbinom (R+b) b
  let E (m u : ℕ) := (X : ℤ[X])^(u.choose 2) * qbinom m u
  let W (b : ℕ) := C b * E (M+1) (t+1-2*b) - C b * E M (t+1-2*b)
  rw [← sub_eq_iff_eq_add',hF,hF,hF,← sum_sub_distrib,mul_sum]
  change (∑ b ∈ range ((t+1)/2+1), W b) =
    ∑ b ∈ range (t/2+1), X^M * (C b * E M (t-2*b))
  have hs : (∑ b ∈ range (t/2+1), W b) = ∑ b ∈ range ((t+1)/2+1), W b := by
    apply sum_subset (range_mono (by omega))
    intro b hb h'
    simp only [mem_range] at hb h'
    simp [W, E, show t+1-2*b=0 by omega, qbinom]
  rw [← hs]
  apply sum_congr rfl
  intro b hb
  simp only [mem_range] at hb
  have he := elementary_step M (t-2*b) (by omega)
  dsimp only [W,E]
  rw [show t+1-2*b=t-2*b+1 by omega, he]
  ring


omit hF in
theorem packet_term_degree (R K Q t b : ℕ) (hK : K ≤ R) (hR : R ≤ Q) (hb : 2*b ≤ t) :
    let W := (-1 : ℤ[X])^b * X^(K*b + b.choose 2) * qbinom (R+b) b *
      (X^((t-2*b).choose 2) * qbinom (Q+t) (t-2*b))
    W.natDegree ≤ Q*t+t.choose 2 ∧
      (0 < b → W.natDegree + 2*(Q-R) < Q*t+t.choose 2) := by
  intro W
  let L := K*b+b.choose 2+b*R+((t-2*b).choose 2+(t-2*b)*(Q+2*b))
  have hL : W.natDegree ≤ L := by
    have e₁ := (q_monic (a:=R+b) (b:=b) (by omega)).natDegree_eq
    have e₂ := (q_monic (a:=Q+t) (b:=t-2*b) (by omega)).natDegree_eq
    rw [show R+b-b=R by omega] at e₁
    rw [show Q+t-(t-2*b)=Q+2*b by omega] at e₂
    dsimp only [W,L]
    apply natDegree_mul_le.trans
    apply add_le_add
    · apply natDegree_mul_le.trans
      rw [e₁]
      apply Nat.add_le_add_right
      apply natDegree_mul_le.trans
      simp
    · apply natDegree_mul_le.trans
      rw [e₂, natDegree_X_pow]
  have hi : L+2*(Q-R)*b + (2*b).choose 2 ≤ Q*t + t.choose 2 + b.choose 2 := by
    have hs : t^2 = (t-2*b+2*b)^2 := by rw [Nat.sub_add_cancel hb]
    have he := congrArg (fun x : ℕ => Q*x) (Nat.sub_add_cancel hb)
    have he' := congrArg (fun x : ℕ => x*b) (Nat.sub_add_cancel hR)
    unfold L
    nlinarith only [hs, he, he', Nat.mul_le_mul_right b hK, Nat.sub_add_cancel hb,
      choose_twice (t-2*b),choose_twice t,choose_twice (2*b)]
  have hc : b.choose 2 ≤ (2*b).choose 2 := Nat.choose_le_choose 2 (by omega)
  constructor
  · omega
  · intro hb'
    have hc' : b.choose 2 < (2*b).choose 2 := by
      nlinarith only [hb', Nat.mul_le_mul_right b hb', choose_twice b, choose_twice (2*b)]
    have hm : 2*(Q-R) ≤ 2*(Q-R)*b := Nat.le_mul_of_pos_right _ hb'
    omega

theorem packet_above (R K Q t i : ℕ) (hK : K ≤ R) (hR : R ≤ Q)
    (hi : Q*t + t.choose 2 < i) : (F R K (Q+t) t).coeff i = 0 := by
  rw [hF, finsetSum_coeff]
  apply sum_eq_zero
  intro b hb
  apply coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (packet_term_degree R K Q t b hK hR
    (by simp only [mem_range] at hb; omega)).1 hi

theorem packet_first (R K Q t i : ℕ) (hK : K ≤ R) (hR : R ≤ Q)
    (hi : Q*t + t.choose 2 ≤ i+2*(Q-R)) : 0 ≤ (F R K (Q+t) t).coeff i := by
  rw [hF, finsetSum_coeff]
  apply sum_nonneg
  intro b hb
  by_cases h : b = 0
  · subst b
    exact pos_mul (pos_mul (pos_mul (by simpa only [pow_zero] using pos_one) (pos_x _))
      (pos_q _ _)) (pos_mul (pos_x _) (pos_q _ _)) _
  · have hd := (packet_term_degree R K Q t b hK hR
      (by simp only [mem_range] at hb;omega)).2 (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]

theorem short_packet (small : H1) (R K M t : ℕ)
    (h : 13*t ≤ K) (hr : K ≤ R) (hm : R+7*t+1 ≤ M) :
    ∀ i, 0 ≤ (F R K M t).coeff i := by
  rw [hF]
  exact fun i => small R K M t i h hr hm

/-- Only low orders are needed for a quadratic band at the top.
Skipping a high label costs at least S+1 in degree until we reach those orders. -/
theorem high_packet (small : H1) (R K S : ℕ) (hK : K ≤ R) (hS : 13*S ≤ K) :
    ∀ j t i : ℕ, (R+7*S+1+j)*t+t.choose 2 < i+j*(S+1) →
      0 ≤ (F R K (R+7*S+1+j+t) t).coeff i := by
  let B := R+7*S+1
  change ∀ j t i : ℕ, (B+j)*t+t.choose 2 < i+j*(S+1) →
      0 ≤ (F R K (B+j+t) t).coeff i
  intro j
  induction j with
  | zero =>
    intro t i hi
    rw [packet_above F hF R K (B+0) t i hK (by unfold B; omega) (by simpa using hi)]
  | succ j ih =>
    intro t
    induction t with
    | zero =>
      intro i _
      exact short_packet F hF small R K _ 0 (by omega) hK (by unfold B;omega) i
    | succ t it =>
      intro i hi
      by_cases h : t+1 ≤ S
      · exact short_packet F hF small R K _ (t+1) (by omega) hK (by unfold B; omega) i
      rw [show B+(j+1)+(t+1) = B+j+(t+1)+1 by omega, take_last F hF _ _ _ _ (by omega),
        coeff_add, coeff_X_pow_mul']
      apply add_nonneg
      · apply ih
        nlinarith
      · split
        · rename_i hle
          rw [show B+j+(t+1)=B+(j+1)+t by omega] at hle ⊢
          apply it
          nlinarith only [hi, Nat.sub_add_cancel hle, choose_twice (t+1), choose_twice t]
        · exact le_rfl

omit hF in
theorem lower_arithmetic (s d k a b : ℕ) (ha : 2*a ≤ s)
    (ht : d < 13*(s-2*a)) (hb : 2*b ≤ s-2*a) :
    (s+d)*(s+d+28*k) < 196*(2*k*s + ((s+1).choose 2-a) +
      (d*b+b.choose 2+(s-2*a-2*b).choose 2)) := by
  let r := s-2*a-2*b
  have he : s=2*a+2*b+r := by unfold r; omega
  have h₀ : a ≤ (s+1).choose 2 := by
    rw [Nat.choose_succ_succ s 1, Nat.choose_one_right]; omega
  have h₁ : d ≤ 13*r+26*b := by omega
  have h₂ : d^2 ≤ 169*r^2 + 338*d*b := by
    nlinarith only [Nat.mul_le_mul_right d h₁, sq_nonneg ((d : ℤ)-13*r),
      Nat.zero_le (d*b)]
  have h₃ : d < 13*s := by omega
  have h₄ : 0 < 1261*s+71*d+169*28*k := by omega
  have h₅ := Nat.mul_lt_mul_of_pos_right h₃ h₄
  have h₆ : 2*((s+1).choose 2-a+(d*b+b.choose 2+r.choose 2)) =
      s^2 + r^2 + 2*d*b+b^2+b := by
    nlinarith only [choose_twice (s+1), choose_twice b, choose_twice r,
      Nat.sub_add_cancel h₀,he]
  change _ < 196*(2*k*s + ((s+1).choose 2-a) + (d*b+b.choose 2+r.choose 2))
  nlinarith only [h₂,h₅,h₆,Nat.zero_le b,sq_nonneg b]

theorem low_packet (s d k a i : ℕ) (ha : 2*a ≤ s) (ht : d < 13*(s-2*a))
    (hi : 196*(2*k*s+((s+1).choose 2-a)+i) ≤ (s+d)*(s+d+28*k)) :
    0 ≤ (F (d+a) d (2*d+s) (s-2*a)).coeff i := by
  rw [hF, finsetSum_coeff]
  apply sum_nonneg
  intro b hb
  have hl := lower_arithmetic s d k a b ha ht (by simp only [mem_range] at hb; omega)
  have he : i < d*b+b.choose 2+(s-2*a-2*b).choose 2 := by omega
  let P := qbinom (d+a+b) b
  let Q := qbinom (2*d+s) (s-2*a-2*b)
  have hf : (-1 : ℤ[X])^b * X^(d*b+b.choose 2) * P *
      (X^((s-2*a-2*b).choose 2)*Q) =
      X^(d*b+b.choose 2+(s-2*a-2*b).choose 2) * ((-1)^b*P*Q) := by
    rw [pow_add _ _ ((s-2*a-2*b).choose 2)]
    ring
  rw [hf,coeff_X_pow_mul',if_neg (by omega)]

omit hF in
theorem window (P Q : ℤ[X]) (e i : ℕ) (hp : ∀ j, 0 ≤ P.coeff j)
    (hq : ∀ j, e+j ≤ i → i ≤ e+P.natDegree+j → 0 ≤ Q.coeff j) :
    0 ≤ (X^e * (P*Q)).coeff i := by
  rw [coeff_X_pow_mul']
  split
  · rename_i h
    rw [coeff_mul]
    apply sum_nonneg
    intro w hw
    have ha := mem_antidiagonal.mp hw
    by_cases hw' : w.1 ≤ P.natDegree
    · exact mul_nonneg (hp _) (hq _ (by omega) (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hw'), zero_mul]
  · exact le_rfl

omit hF in
theorem size_ceiling (n k s a : ℕ) (hs : s ≤ n) (ha : 2*a ≤ s) :
    let d := n+k-s
    let P := qbinom d k * qbinom (d+a) a
    2*k*s + ((s+1).choose 2-a) + P.natDegree +
      (2*(d+a)*(s-2*a)+(s-2*a).choose 2) ≤ n*(n+4*k) := by
  intro d P
  have hd : d = n+k-s := rfl
  have h₀ : a ≤ (s+1).choose 2 := by
    rw [Nat.choose_succ_succ s 1, Nat.choose_one_right]; omega
  have hk : k ≤ d := by omega
  have hq : P.natDegree ≤ k*(d-k) + a*d := by
    unfold P
    apply natDegree_mul_le.trans
    rw [(q_monic hk).natDegree_eq, (q_monic (a:=d+a) (b:=a) (by omega)).natDegree_eq,
      show d+a-a=d by omega]
  have he : (s-2*a)^2 + 4*a*s = s^2+4*a^2 := by
    have ht := congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel ha)
    nlinarith only [ht, congrArg (fun x : ℕ => a*x) (Nat.sub_add_cancel ha)]
  have he' : d+s=n+k := by omega
  have he'' : d-k+s=n := by omega
  nlinarith only [hq, choose_twice (s+1), choose_twice (s-2*a), Nat.sub_add_cancel h₀,he,
    Nat.sub_add_cancel ha, congrArg (fun x : ℕ => k*x) he'',
    congrArg (fun x : ℕ => s*x) he',
    congrArg (fun x : ℕ => (d+a)*x) (Nat.sub_add_cancel ha),
    Nat.zero_le (a*d), Nat.zero_le (a*a), Nat.mul_le_mul_left k hs,
    Nat.zero_le ((n-s)^2),
    congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel hs),
    congrArg (fun x : ℕ => s*x) (Nat.sub_add_cancel hs)]

omit hF in
theorem upper_arithmetic (k R : ℕ) (hk : 2 ≤ k) (hR : k ≤ R) :
    6*k^2 ≤ 169*((R-7*(k/13)-1)*(k/13+1)) := by
  let S := k/13
  let u := k%13
  have he : k = 13*S+u := by unfold S u; omega
  have hu : u ≤ 12 := by unfold u; omega
  have hd : 6*(13*S+u)^2 ≤ 169*((6*S+u-1)*(S+1)) := by
    have hh : 1 ≤ 6*S+u := by omega
    have hh' := congrArg (fun x : ℕ => x*(S+1)) (Nat.sub_add_cancel hh)
    by_cases h : S = 0
    · have h' : 2 ≤ u := by omega
      nlinarith only [h,hh',h',hu,Nat.mul_le_mul_right u hu]
    · have hh₀ : 1 ≤ S := by omega
      nlinarith only [hh', hh₀, Nat.mul_le_mul_right u hu, Nat.zero_le (S*u),Nat.zero_le u]
  change 6*k^2 ≤ 169*((R-7*S-1)*(S+1))
  rw [he]
  exact hd.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))

theorem high_final (small : H1) (R d k t i : ℕ)
    (hk : 2 ≤ k) (hd : k ≤ d) (hr : d ≤ R)
    (hi : 169*(2*R*t+t.choose 2) < 169*i + 6*k^2) :
    0 ≤ (F R d (2*R+t) t).coeff i := by
  have he : R+7*(k/13)+1+(R-7*(k/13)-1)=2*R := by omega
  have hh := high_packet F hF small R d (k/13) hr (by omega) (R-7*(k/13)-1) t i
  rw [he] at hh
  apply hh
  have hu := upper_arithmetic k R hk (by omega)
  omega

/-- The noncentral part of the target follows from short-interval positivity. -/
theorem exterior (small : H1) (n k i : ℕ)
    (hi : 13*n ≤ k ∨ 196*i ≤ (n+k)*(n+29*k) ∨ n*(n+4*k) ≤ i+2*k ∨
      169*(n*(n+4*k)) < 169*i + 6*k^2) :
    0 ≤ (U n k k).coeff i := by
  rw [regroup]
  simp only [packets F hF, mul_sum, finsetSum_coeff]
  apply sum_nonneg
  intro s hs
  apply sum_nonneg
  intro a ha
  simp only [mem_range] at hs ha
  let d := n+k-s
  let R := d+a
  let t := s-2*a
  let e := 2*k*s + ((s+1).choose 2-a)
  let P := qbinom d k * qbinom (d+a) a
  change 0 ≤ (X^(2*k*s) * qbinom d k *
    (X^((s+1).choose 2-a) * qbinom (d+a) a * F R d (2*d+s) t)).coeff i
  have hw : X^(2*k*s) * qbinom d k *
      (X^((s+1).choose 2-a) * qbinom (d+a) a * F R d (2*d+s) t) =
      X^e * (P * F R d (2*d+s) t) := by
    unfold e P
    rw [pow_add _ (2*k*s)]
    ring
  rw [hw]
  apply window P (F R d (2*d+s) t) e i (pos_mul (pos_q _ _) (pos_q _ _))
  intro j hj hj'
  have hd : d+s=n+k := by unfold d; omega
  have ht : t+2*a=s := by unfold t; omega
  have hr : R=d+a := rfl
  by_cases h : 13*t ≤ d
  · by_cases ht' : t=0
    · rw [ht',hF]
      simpa [qbinom] using pos_one j
    · exact short_packet F hF small R d _ t h (by omega) (by omega) _
  have bound : e+P.natDegree+(2*R*t+t.choose 2) ≤ n*(n+4*k) :=
    size_ceiling n k s a (by omega) (by omega)
  rcases hi with big | low | top | high
  · omega
  · have eq : n+29*k=s+d+28*k := by omega
    apply low_packet F hF s d k a j (by omega) (by omega)
    rw [eq, show s+d=n+k by omega] at low
    rw [show s+d=n+k by omega]
    unfold e at hj
    omega
  · rw [show 2*d+s=2*R+t by omega]
    apply packet_first F hF R d (2*R) t j (by omega) (by omega)
    omega
  · rw [show 2*d+s=2*R+t by omega]
    by_cases hk : 2 ≤ k
    · apply high_final F hF small R d k t j hk (by omega) (by omega)
      omega
    · apply packet_first F hF R d (2*R) t j (by omega) (by omega)
      have hsml : 6*k^2 ≤ 169 := by interval_cases k <;> decide
      omega
end Packets

theorem main : H1 → H2 → OMA.R_mo_85863_R3.H2 := by
  intro small middle n k i hn
  by_cases h : 13*n ≤ k ∨ 196*i ≤ (n+k)*(n+29*k) ∨ n*(n+4*k) ≤ i+2*k ∨
      169*(n*(n+4*k)) < 169*i + 6*k^2
  · let F (R K M t : ℕ) := ∑ b ∈ range (t/2+1),
      (-1 : ℤ[X])^b * X^(K*b + b.choose 2) * qbinom (R+b) b *
        (X^((t-2*b).choose 2) * qbinom M (t-2*b))
    exact exterior F (by intros; rfl) small n k i h
  · push Not at h
    exact middle n k i hn h.1 h.2.1 h.2.2.1 h.2.2.2

end OMA.R_mo_85863_R3_H2_R1
