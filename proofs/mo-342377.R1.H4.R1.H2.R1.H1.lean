import OMAReductions.R_mo_342377_R1_H4_R1_H2_R1

/-!
## Bounding the start of an even rising factorial

At X = 4k the polynomial F = ∏ (X+4i) is the scaled factorial.
Match its leading coefficients with G², where G = X^r + 2p, using an
integer recurrence. The residue 4F + 9·4^(2r) − (2G)² has degree below r.
Beyond the cutoff its value is smaller than the gap between consecutive
squares, so it must vanish. Then its value at −2 is divisible by 4k+2.
The coefficient bounds make this impossible since that value is negative.
-/

namespace OMA.Pochhammer342377
open Polynomial Finset

/- Scale the variable by 4, so the nonleading part of the rising factorial
   can be divided by 4 over the integers. -/
noncomputable def tailP : ℕ → ℤ[X]
  | 0 => 0
  | n+1 => X * tailP n + C (n : ℤ) * (X^n + C 4 * tailP n)

noncomputable def whole (n : ℕ) : ℤ[X] := X^n + C 4 * tailP n

lemma whole_step (n : ℕ) (x : ℤ) :
    eval x (whole (n+1)) = (x + 4*(n:ℤ)) * eval x (whole n) := by
  simp only [whole, tailP, eval_add, eval_mul, eval_C, eval_X, eval_pow, pow_succ]
  ring

lemma whole_at (n k : ℕ) :
    eval (4*(k:ℤ)) (whole n) = 4^n * (k.ascFactorial n : ℤ) := by
  induction n with
  | zero => simp [whole, tailP]
  | succ n ih =>
    rw [whole_step, ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, pow_succ]
    ring

lemma tail_hi (n i : ℕ) (h : n ≤ i) : (tailP n).coeff i = 0 := by
  induction n generalizing i with
  | zero => simp [tailP]
  | succ n ih =>
    obtain _|i := i
    · omega
    simp only [tailP, coeff_add, coeff_X_mul, coeff_C_mul, coeff_X_pow,
      ih i (by omega), ih (i+1) (by omega), if_neg (by omega : i+1 ≠ n)]
    ring

lemma tail_bound (n i : ℕ) (hi : i < n) :
    |(tailP n).coeff i| ≤ (n.factorial:ℤ) * 4^(n-1-i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tailP, coeff_add, coeff_C_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel]
    have hX : |(X * tailP n).coeff i| ≤ (n.factorial:ℤ) * 4^(n-i) := by
      cases i with
      | zero => rw [coeff_X_mul_zero,abs_zero]; positivity
      | succ i =>
        rw [coeff_X_mul, show n-(i+1) = n-1-i by omega]
        exact ih i (by omega)
    have hY : |(X^n + C 4 * tailP n).coeff i| ≤ (n.factorial:ℤ) * 4^(n-i) := by
      rw [coeff_add, coeff_X_pow, coeff_C_mul]
      by_cases h : i=n
      · subst i
        simp only [if_true, tail_hi n n le_rfl, mul_zero, add_zero, abs_one,
          Nat.sub_self, pow_zero, mul_one]
        exact_mod_cast Nat.factorial_pos n
      · rw [if_neg h, zero_add, abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 4),
            show n-i = n-1-i+1 by omega, pow_succ, ← mul_assoc, mul_comm _ (4:ℤ)]
        exact mul_le_mul_of_nonneg_left (ih i (by omega)) (by decide)
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℤ))]
    linarith only [hX, mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (n:ℤ))]

/-- The non-leading half of the approximate square root. -/
def Good (r : ℕ) (D : ℤ) (p : ℤ[X]) : Prop :=
  (∀ i, r ≤ i → p.coeff i = 0) ∧
  ∀ i, i < r → |p.coeff i| ≤ D^(2*(r-1-i)+1)

variable {r : ℕ} {D : ℤ} {p q : ℤ[X]}

lemma sq_bound (hp : Good r D p) (hD : 4 ≤ D) (i : ℕ) :
    |(p*p).coeff i| ≤ ((i+1 : ℕ):ℤ) * D^(2*(2*r-1-i)) := by
  rw [coeff_mul, ← Finset.Nat.card_antidiagonal i, ← nsmul_eq_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_card_nsmul
  rintro ⟨j,k⟩ h
  have he : j+k=i := mem_antidiagonal.mp h
  change |p.coeff j * p.coeff k| ≤ _
  by_cases hj : r ≤ j
  · rw [hp.1 _ hj, zero_mul, abs_zero]; positivity
  by_cases hk : r ≤ k
  · rw [hp.1 _ hk, mul_zero, abs_zero]; positivity
  rw [abs_mul]
  refine le_trans (mul_le_mul (hp.2 _ (by omega : j<r)) (hp.2 _ (by omega : k<r))
    (abs_nonneg _) (by positivity)) ?_
  rw [← pow_add, show 2*(r-1-j)+1+(2*(r-1-k)+1) = 2*(2*r-1-i) by omega]

lemma sq_high (hp : Good r D p) (i : ℕ) (hi : 2*r ≤ i) : (p*p).coeff i = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨a,b⟩ h
  have : a+b=i := mem_antidiagonal.mp h
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun ha =>
    hp.1 b (by have := mt (hp.1 a) ha; omega))

lemma corr_bound (hp : Good r D p) (hD : 4 ≤ D)
    (hA : D = 4*((2*r).factorial:ℤ)) (i : ℕ) (hi : i < 2*r) :
    |(tailP (2*r)).coeff i - (p*p).coeff i| ≤ D^(2*(2*r-1-i)+1) := by
  have hB : ((i+1:ℕ):ℤ) ≤ ((2*r).factorial:ℤ) :=
    Int.ofNat_le.mpr (le_trans hi (Nat.self_le_factorial _))
  have hpow : (4:ℤ)^(2*r-1-i) ≤ D^(2*(2*r-1-i)) :=
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) hD _).trans
      (pow_le_pow_right₀ (by omega) (by omega))
  apply le_trans (abs_sub _ _)
  have ht := (tail_bound (2*r) i hi).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  apply le_trans (add_le_add ht (sq_bound hp hD i))
  rw [← add_mul, pow_succ, mul_comm _ D]
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

lemma sq_same (hp : Good r D p) (hq : Good r D q)
    (k : ℕ) (he : ∀ i, k < i → p.coeff i = q.coeff i)
    (i : ℕ) (hi : k+r ≤ i) : (p*p).coeff i = (q*q).coeff i := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨j,l⟩ h
  have : j+l=i := mem_antidiagonal.mp h
  change p.coeff j * p.coeff l = q.coeff j * q.coeff l
  by_cases hj : r ≤ j
  · rw [hp.1 _ hj,hq.1 _ hj,zero_mul,zero_mul]
  by_cases hl : r ≤ l
  · rw [hp.1 _ hl,hq.1 _ hl,mul_zero,mul_zero]
  rw [he j (by omega), he l (by omega)]

/-- Match the coefficients in descending order. At degree k+r the square
    of the correction only depends on the coefficients strictly above k. -/
lemma approximate (hD : 4 ≤ D) (hA : D = 4*((2*r).factorial:ℤ)) (s : ℕ) (hs : s ≤ r) :
    ∃ p : ℤ[X], Good r D p ∧ (∀ j, j < r-s → p.coeff j = 0) ∧
      ∀ j, r-s ≤ j → p.coeff j = (tailP (2*r)).coeff (j+r) - (p*p).coeff (j+r) := by
  induction s with
  | zero =>
    refine ⟨0, ⟨by simp, ?_⟩, by simp, ?_⟩
    · intro i _
      rw [coeff_zero, abs_zero]; positivity
    · intro j hj
      rw [tail_hi _ _ (by omega)]
      simp
  | succ s ih =>
    obtain ⟨p,hp,hz,he⟩ := ih (by omega)
    let k := r - (s+1)
    have hk : k < r := by omega
    let a := (tailP (2*r)).coeff (k+r) - (p*p).coeff (k+r)
    let q := p + C a * X^k
    have hu (j : ℕ) (hne : j ≠ k) : q.coeff j = p.coeff j := by
      simp only [q, coeff_add, coeff_C_mul_X_pow, if_neg hne, add_zero]
    have ha : q.coeff k = a := by
      simp only [q, coeff_add, coeff_C_mul_X_pow, if_true, hz k (by omega), zero_add]
    have hq : Good r D q := by
      constructor
      · intro j hj
        rw [hu j (by omega)]
        exact hp.1 _ hj
      · intro j hj
        by_cases h : j=k
        · subst j
          rw [ha, show r-1-k=2*r-1-(k+r) by omega]
          exact corr_bound hp hD hA _ (by omega)
        rw [hu j h]
        exact hp.2 _ hj
    refine ⟨q,hq,?_,?_⟩
    · intro j hj
      rw [hu j (by omega)]
      exact hz j (by omega)
    · intro j hj
      rw [sq_same hq hp k (fun i hii => hu i (by omega)) _ (by omega)]
      by_cases h : j=k
      · subst j
        exact ha
      rw [hu j h]
      exact he j (by omega)

noncomputable def remP (r : ℕ) (p : ℤ[X]) : ℤ[X] :=
  tailP (2*r) - p*p - X^r*p

noncomputable def residue (r : ℕ) (p : ℤ[X]) : ℤ[X] :=
  C 16 * remP r p + C (9*4^(2*r))

lemma residue_value (r : ℕ) (p : ℤ[X]) (x : ℤ) :
    eval x (residue r p) =
      4 * eval x (whole (2*r)) + 9 * 4^(2*r) - (2*(x^r + 2 * eval x p))^2 := by
  simp only [residue, remP, whole, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rw [mul_comm 2 r, pow_mul]
  ring

lemma rem_bound (hp : Good r D p) (hD : 16 ≤ D) (hA : D = 4*((2*r).factorial:ℤ))
    (he : ∀ j, p.coeff j = (tailP (2*r)).coeff (j+r) - (p*p).coeff (j+r))
    {x M : ℤ} (hM : 1 ≤ M) (hx : |x| ≤ M) :
    |eval x (remP r p)| ≤ D^(4*r+1) * M^(r-1) := by
  have hsub : (remP r p).support ⊆ range r := by
    intro i hi
    rw [mem_range]
    by_contra! h
    apply mem_support_iff.mp hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm r j, remP, coeff_sub, coeff_sub, coeff_X_pow_mul, ← he, sub_self]
  have hc : ((remP r p).support.card:ℤ) ≤ D := by
    have := card_le_card hsub
    rw [card_range] at this
    have := Nat.self_le_factorial (2*r)
    omega
  rw [eval_eq_sum, sum_def]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hu (i : ℕ) (hi : i ∈ (remP r p).support) :
      |(remP r p).coeff i * x^i| ≤ D^(4*r) * M^(r-1) := by
    have hi' := mem_range.mp (hsub hi)
    rw [abs_mul, abs_pow, remP, coeff_sub, coeff_sub, coeff_X_pow_mul',
        if_neg (by omega : ¬r ≤ i), sub_zero]
    have hb := corr_bound hp (by omega) hA i (by omega)
    exact mul_le_mul (hb.trans (pow_le_pow_right₀ (by omega) (by omega)))
      ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hM (by omega)))
      (by positivity) (by positivity)
  apply le_trans (sum_le_card_nsmul _ _ _ hu)
  rw [nsmul_eq_mul, pow_succ D, mul_comm _ D, mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma residue_bound (hp : Good r D p) (hD : 16 ≤ D) (hA : D = 4*((2*r).factorial:ℤ))
    (he : ∀ j, p.coeff j = (tailP (2*r)).coeff (j+r) - (p*p).coeff (j+r))
    {x M : ℤ} (hM : 1 ≤ M) (hx : |x| ≤ M) :
    |eval x (residue r p)| ≤ D^(4*r+4) * M^(r-1) := by
  have hn : 0 ≤ M^(r-1) := by positivity
  have ht : 1 ≤ M^(r-1) := one_le_pow₀ hM
  have hw : 16 * |eval x (remP r p)| ≤ D^(4*r+2) * M^(r-1) := by
    calc
      _ ≤ D * (D^(4*r+1) * M^(r-1)) :=
        mul_le_mul hD (rem_bound hp hD hA he hM hx) (abs_nonneg _) (by omega)
      _ = _ := by rw [← mul_assoc, ← pow_succ']
  have hv : 9 * (4:ℤ)^(2*r) ≤ D^(4*r+2) * M^(r-1) := by
    have hpow : (4:ℤ)^(2*r) ≤ D^(4*r+1) :=
      (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) (by omega : (4:ℤ) ≤ D) _).trans
        (pow_le_pow_right₀ (by omega) (by omega))
    calc
      _ ≤ D * D^(4*r+1) := mul_le_mul (by omega) hpow (by positivity) (by omega)
      _ = D^(4*r+2) := (pow_succ' _ _).symm
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ht
  rw [residue, eval_add, eval_mul, eval_C, eval_C]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 16),
      abs_of_nonneg (by positivity : 0 ≤ 9 * (4:ℤ)^(2*r))]
  apply le_trans (add_le_add hw hv)
  rw [← two_mul, show 4*r+4=4*r+2+2 by omega, pow_add D (4*r+2) 2,
      mul_comm _ (D^2), mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma eval_congr (p : ℤ[X]) (x y : ℤ) : x - y ∣ eval x p - eval y p := by
  have hpow (n : ℕ) : x - y ∣ x^n - y^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x^(n+1)-y^(n+1)=(x-y)*x^n + y*(x^n-y^n) by ring]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)
  rw [eval_eq_sum, eval_eq_sum, sum_def, sum_def, ← sum_sub_distrib]
  exact dvd_sum (fun i _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hpow i) _)



/-- At the half-integer −1/2 before scaling, the target polynomial is negative. -/
lemma below (n : ℕ) (hn : 8 ≤ n) :
    4 * eval (-2 : ℤ) (whole n) + 9 * 4^n < 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [show (8:ℕ) = Nat.succ 7 by rfl, whole, tailP]
  | succ n h ih =>
    rw [whole_step, pow_succ]
    have hn' : 4 ≤ -2 + 4*(n:ℤ) := by omega
    have hu : eval (-2:ℤ) (whole n) ≤ 0 := by linarith [show 0 < (4:ℤ)^n by positivity]
    linarith only [ih, mul_le_mul_of_nonpos_right hn' hu]

lemma square_gap {z a : ℤ} (h : |z^2-a^2| < z) : z^2=a^2 := by
  have hh : |a|^2=a^2 := sq_abs _
  rcases lt_trichotomy z |a| with h₁|h₁|h₁
  · have hl : z+1 ≤ |a| := by omega
    have hz : 0 < z := lt_of_le_of_lt (abs_nonneg _) h
    nlinarith [neg_le_abs (z^2-a^2)]
  · exact h₁ ▸ hh
  · have hl : |a|+1 ≤ z := by omega
    nlinarith [le_abs_self (z^2-a^2), abs_nonneg a]

lemma lower (n k : ℕ) : k^n ≤ k.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ,pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem bound (r k z : ℕ) (hr : 4 ≤ r) (hk : 2 ≤ k)
    (hz : z^2 = 4*k.ascFactorial (2*r)+9) :
    k ≤ (8*(2*r).factorial)^(4*r+4) := by
  by_contra! h
  let D : ℤ := 4*((2*r).factorial:ℤ)
  have hD : 16 ≤ D := by
    have := Nat.self_le_factorial (2*r)
    dsimp [D]
    omega
  have hK : (2*D)^(4*r+4) < (k:ℤ) := by
    rw [show 2*D=8*((2*r).factorial:ℤ) by unfold D; ring]
    exact_mod_cast h
  have ht : D^(4*r+4) < (k:ℤ) :=
    lt_of_le_of_lt (pow_le_pow_left₀ (by omega) (by omega : D ≤ 2*D) _) hK
  obtain ⟨p,hp,_,he⟩ := approximate (r:=r) (by omega : 4 ≤ D) rfl r le_rfl
  have he' := fun j => he j (by omega)
  have hnear : |eval (4*(k:ℤ)) (residue r p)| < (4*(k:ℤ))^r := by
    have hm : 1 ≤ 4*(k:ℤ) := by omega
    apply lt_of_le_of_lt (residue_bound hp hD rfl he' hm (abs_of_pos (by omega)).le)
    calc
      _ < 4*(k:ℤ) * (4*(k:ℤ))^(r-1) :=
        mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have heq : eval (4*(k:ℤ)) (residue r p) = 0 := by
    have hs : (k^r)^2 ≤ z^2 := by
      rw [← pow_mul, mul_comm r 2, hz]
      have := lower (2*r) k
      omega
    have hz' : (k:ℤ)^r ≤ (z:ℤ) := by
      have hh : ((k:ℤ)^r)^2 ≤ (z:ℤ)^2 := by exact_mod_cast hs
      simpa only [abs_of_nonneg (by positivity : 0 ≤ (k:ℤ)^r),
        abs_of_nonneg (Int.natCast_nonneg z)] using (sq_le_sq.mp hh)
    have heval : 4*eval (4*(k:ℤ)) (whole (2*r)) + 9*4^(2*r) = (4^r*(z:ℤ))^2 := by
      have hz'' : (z:ℤ)^2 = 4*(k.ascFactorial (2*r):ℤ)+9 := by exact_mod_cast hz
      rw [whole_at, mul_pow, hz'', ← pow_mul, mul_comm r 2]
      ring
    rw [residue_value, heval] at hnear ⊢
    rw [mul_pow (4:ℤ) (k:ℤ)] at hnear ⊢
    exact sub_eq_zero.mpr (square_gap (lt_of_lt_of_le hnear
      (mul_le_mul_of_nonneg_left hz' (by positivity))))
  have hneg : eval (-2:ℤ) (residue r p) < 0 := by
    rw [residue_value]
    exact lt_of_le_of_lt (sub_le_self _ (sq_nonneg _)) (below (2*r) (by omega))
  have hsmall : |eval (-2:ℤ) (residue r p)| < 4*(k:ℤ)-(-2) := by
    apply lt_of_le_of_lt (residue_bound hp hD rfl he' (by decide : (1:ℤ) ≤ 2) (by decide))
    apply lt_of_le_of_lt _ (lt_trans hK (show (k:ℤ) < 4*(k:ℤ)-(-2) by omega))
    rw [mul_comm (2:ℤ) D, mul_pow D (2:ℤ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) (by omega)) (by positivity)
  have hu := eval_congr (residue r p) (4*(k:ℤ)) (-2)
  rw [heq,zero_sub,dvd_neg] at hu
  exact hneg.ne (Int.eq_zero_of_abs_lt_dvd hu hsmall)


end OMA.Pochhammer342377

theorem OMA.solution : OMA.R_mo_342377_R1_H4_R1_H2_R1.H1 := by
  exact OMA.Pochhammer342377.bound
