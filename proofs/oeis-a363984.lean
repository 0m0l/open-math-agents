import OMAStatements.S_oeis_a363984

-- Problem: A363984: a(n) = Sum_{k = 0..n} (-1)^(n+k)*binomial(n,k)*binomial(n+k,k)*A363983(k).
-- Upstream: formal-conjectures statements/oeis-a363984.lean:0 (declaration OMA.S_oeis_a363984.main)
-- Credit: @erickxsan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace OMA.S_oeis_a363984.Whipple
open Finset Polynomial
noncomputable section

variable {R : Type*} [CommRing R] [BinomialRing R]

def P (x : R) (k : ℕ) := Ring.choose (x + k) k
def E (x : R) (k : ℕ) := (-1)^k * Ring.choose x k

def lhs (x : R) (j : ℕ) : R :=
  j * ((-1)^j * ∑ k ∈ Icc j (2*j), Ring.choose x k * P x k *
    ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : R))

def rhs (x : R) (j : ℕ) : R :=
  x * P x j * ∑ i ∈ range j, E x i * E x (i+j) * P x (j-i) * P x (j-i-1)

theorem map_lhs {S : Type*} [CommRing S] [BinomialRing S]
    (f : R →+* S) (x : R) (j : ℕ) : f (lhs x j) = lhs (f x) j := by
  simp [lhs, P, map_sum, Ring.map_choose]

theorem map_rhs {S : Type*} [CommRing S] [BinomialRing S]
    (f : R →+* S) (x : R) (j : ℕ) : f (rhs x j) = rhs (f x) j := by
  simp [rhs, P, E, map_sum, Ring.map_choose]

theorem of_polynomial (j : ℕ) (h : lhs (X : ℚ[X]) j = rhs X j) (x : ℤ) :
    lhs x j = rhs x j := by
  apply (Int.cast_injective (α := ℚ))
  change (Int.castRingHom ℚ) _ = (Int.castRingHom ℚ) _
  rw [map_lhs, map_rhs]
  change lhs (x : ℚ) j = rhs (x : ℚ) j
  simpa only [map_lhs, map_rhs, coe_evalRingHom, eval_X] using
    congrArg (evalRingHom (x : ℚ)) h

private theorem choose_step (u : ℚ[X]) (k : ℕ) :
    (↑(k+1) : ℚ[X]) * Ring.choose u (k+1) = Ring.choose u k * (u-k) := by
  apply (mul_left_cancel₀ (show (k.factorial : ℚ[X]) ≠ 0 by exact_mod_cast k.factorial_ne_zero))
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_comm, ← Nat.factorial_succ, ← mul_assoc]
  simp only [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast, pow_one, pow_zero, nsmul_one]

private theorem deg_choose (u : ℚ[X]) (hu : u.natDegree ≤ 1) (k : ℕ) :
    (Ring.choose u k).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : Ring.choose u (k+1) = 0
    · simp [h]
    have hk := congrArg natDegree (choose_step u k)
    rw [natDegree_mul (by exact_mod_cast Nat.succ_ne_zero k) h] at hk
    simp only [natDegree_natCast, zero_add] at hk
    rw [hk]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    exact (natDegree_sub_le ..).trans (by simpa using hu)

private theorem deg_P (k : ℕ) : (P (X : ℚ[X]) k).natDegree ≤ k :=
  deg_choose _ ((natDegree_add_le ..).trans (by simp)) _

private theorem deg_E (k : ℕ) : (E (X : ℚ[X]) k).natDegree ≤ k := by
  unfold E
  refine natDegree_mul_le.trans ?_
  have hc : ((-1 : ℚ[X]) ^ k).natDegree = 0 := by simp
  simpa [hc] using deg_choose (X : ℚ[X]) (by simp) k

theorem deg_lhs (j : ℕ) : (lhs (X : ℚ[X]) j).natDegree ≤ 4*j := by
  unfold lhs
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_natCast, zero_add]
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_pow, natDegree_neg, natDegree_one, mul_zero, zero_add]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_natCast, add_zero]
  refine natDegree_mul_le.trans ((Nat.add_le_add (deg_choose X (by simp) k) (deg_P k)).trans ?_)
  have := (mem_Icc.mp hk).2
  omega

theorem deg_rhs (j : ℕ) (hj : 0 < j) : (rhs (X : ℚ[X]) j).natDegree ≤ 4*j := by
  unfold rhs
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (le_of_eq (natDegree_X (R := ℚ))) (deg_P j)))
    (natDegree_sum_le_of_forall_le _ _ (n := 3*j-1) ?_)).trans (by omega))
  intro i hi
  have := mem_range.mp hi
  refine (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (deg_E i) (deg_E (i+j)))) (deg_P (j-i))))
      (deg_P (j-i-1)))).trans (by omega)

-- Signed binomial summation on the antidiagonal k+l=n.
private def B : ℕ → (ℕ → ℕ → ℚ) → ℚ
  | 0, F => F 0 0
  | n+1, F => B n (fun k l => F k (l+1) - F (k+1) l)

private theorem B_congr {n} {F G : ℕ → ℕ → ℚ}
    (h : ∀ k l, k+l=n → F k l = G k l) : B n F = B n G := by
  induction n generalizing F G with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    apply ih
    intro k l hkl
    rw [h k (l+1) (by omega), h (k+1) l (by omega)]

private theorem B_linear (n : ℕ) (F G : ℕ → ℕ → ℚ) (a b : ℚ) :
    B n (fun k l => a*F k l + b*G k l) = a*B n F + b*B n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [B]
    rw [← ih]
    apply B_congr
    intros
    ring

private theorem B_parts (n : ℕ) (F : ℕ → ℕ → ℚ) :
    B n (fun k l => k * F k (l+1) + l * F (k+1) l) = 0 := by
  induction n generalizing F with
  | zero => simp [B]
  | succ n ih =>
    simp only [B]
    rw [← ih (fun k l => F k (l+1) - F (k+1) l)]
    apply B_congr
    intros
    simp only [Nat.cast_succ]
    ring

private def rise (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => rise a k * (a+k)

private theorem rise_shift (a : ℚ) (k : ℕ) : a * rise (a+1) k = rise a (k+1) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    simp only [rise, Nat.cast_succ] at *
    linear_combination (a+1+k)*ih

private def U (a b c d e f : ℚ) (k l : ℕ) :=
  rise a k * rise b k * rise c k * rise (d+k) l * rise (e+k) l * rise (f+k) l

private def V (a u v d r s : ℚ) (k l : ℕ) :=
  rise a k * rise u k * rise v k * rise (d+k) l * rise r l * rise s l

private theorem rise_diff (t : ℚ) (l : ℕ) :
    rise (t+1) l - rise t l = l * rise (t+1) (l-1) := by
  cases l with
  | zero => simp [rise]
  | succ l =>
    rw [← rise_shift t l]
    simp [rise, Nat.cast_succ]
    ring

private def UH (a b c d e f : ℚ) (k l : ℕ) :=
  rise a k * rise b k * rise c k * rise (d+k) l * rise (e+k) l * rise (f+k+1) (l-1)

private theorem U_left (n k l : ℕ) (h : k+l=n) (a b c d e f : ℚ) :
    U a b c d e f k (l+1) - (d+n)*(e+n)*f*U a b c d e (f+1) k l =
      k * UH a b c d e f k (l+1) := by
  subst n
  simp only [U, UH, Nat.cast_add, Nat.add_sub_cancel, ← rise_shift (f+k),
    show f+1+k=f+k+1 by ring]
  simp only [rise]
  ring

private theorem U_right (k l : ℕ) (a b c d e f : ℚ) :
    a*b*c*U (a+1) (b+1) (c+1) (d+1) (e+1) (f+2) k l -
      U a b c d e f (k+1) l = l * UH a b c d e f (k+1) l := by
  simp only [U, UH, Nat.cast_succ, ← rise_shift a, ← rise_shift b, ← rise_shift c,
    show d+1+k=d+(k+1) by ring, show e+1+k=e+(k+1) by ring,
    show f+2+k=f+(k+1)+1 by ring]
  linear_combination (a * rise (a+1) k * (b * rise (b+1) k) * (c * rise (c+1) k) *
    rise (d+(k+1)) l * rise (e+(k+1)) l) * rise_diff (f+(k+1)) l

private theorem U_rec (n : ℕ) (a b c d e f : ℚ) :
    B (n+1) (U a b c d e f) =
      ((d+n)*(e+n)*f)*B n (U a b c d e (f+1)) +
      (-(a*b*c))*B n (U (a+1) (b+1) (c+1) (d+1) (e+1) (f+2)) := by
  rw [← B_linear, ← add_zero (B n _), ← B_parts n (UH a b c d e f)]
  simp only [B]
  conv_rhs => rw [← one_mul (B n _), ← one_mul (B n (fun k l => k * _ + l * _)), ← B_linear]
  apply B_congr
  intro k l h
  linear_combination U_left n k l h a b c d e f + U_right k l a b c d e f

-- The correction terms k*V(k,l+1) and l*V(k+1,l) cancel by B_parts.
private theorem V_local (n k l : ℕ) (h : k+l=n) (a u v d r s : ℚ)
    (bal : d = a+r+s+n+u+v) :
    (s-k)*V a u v d r s k (l+1) - (s+l)*V a u v d r s (k+1) l =
    ((d+n)*(r+a+n)*(s+a))*s*V a u v d r (s+1) k l -
    (a*(d-u)*(d-v))*s*V (a+1) u v (d+1) r (s+1) k l := by
  subst n
  push_cast at *
  let T := rise a k * rise u k * rise v k * rise (d+k+1) l * rise r l * rise s l
  have hY : V a u v d r s k (l+1) = T * (d+k)*(r+l)*(s+l) := by
    unfold V T
    rw [← rise_shift (d+k)]
    simp only [rise]
    ring
  have hZ : V a u v d r s (k+1) l = T*(a+k)*(u+k)*(v+k) := by
    simp only [V,T,rise,Nat.cast_succ, ← add_assoc]
    ring
  have hd : (d+(k+l))*rise (d+k) l = (d+k)*rise (d+k+1) l := by
    rw [rise_shift, rise]; ring
  have hs : s*rise (s+1) l = rise s l * (s+l) := rise_shift s l
  have ha : a*rise (a+1) k = rise a k * (a+k) := rise_shift a k
  have h0 : (d+(k+l))*s*V a u v d r (s+1) k l = T*(d+k)*(s+l) := by
    unfold V T
    linear_combination (rise a k * rise u k * rise v k * rise r l * s * rise (s+1) l)*hd +
      (rise a k * rise u k * rise v k * rise r l * (d+k)*rise (d+k+1) l)*hs
  have h1 : a*s*V (a+1) u v (d+1) r (s+1) k l = T*(a+k)*(s+l) := by
    unfold V T
    rw [show d+1+k=d+k+1 by ring]
    linear_combination (rise u k * rise v k * rise (d+k+1) l * rise r l * s * rise (s+1) l)*ha +
      (rise a k * (a+k) * rise u k * rise v k * rise (d+k+1) l * rise r l)*hs
  rw [hY,hZ]
  subst d
  linear_combination -(r+a+(k+l))*(s+a)*h0 +
    ((a+r+s+(k+l)+u+v)-u)*((a+r+s+(k+l)+u+v)-v)*h1

private theorem V_rec (n : ℕ) (a u v d r s : ℚ)
    (bal : d = a+r+s+n+u+v) (hs : 0 < s) :
    B (n+1) (V a u v d r s) =
      ((d+n)*(r+a+n)*(s+a))*B n (V a u v d r (s+1)) +
      (-(a*(d-u)*(d-v)))*B n (V (a+1) u v (d+1) r (s+1)) := by
  apply (mul_left_cancel₀ (ne_of_gt hs))
  rw [← B_linear]
  let W := V a u v d r s
  change s * B n (fun k l => W k (l+1)-W (k+1) l) = _
  rw [← sub_zero (s * B n _), ← B_parts n W, sub_eq_add_neg, ← neg_one_mul,
    ← B_linear, ← add_zero (s * B n _), ← zero_mul (B n W), ← B_linear]
  apply B_congr
  intro k l h
  dsimp only [W]
  linear_combination V_local n k l h a u v d r s bal

/-- Denominator-cleared balanced terminating Whipple transformation. The two signed
binomial sums satisfy the same recurrence in the termination index. -/
private theorem whipple (n : ℕ) (a b c d e f : ℚ)
    (bal : a+b+c+1 = d+e+f+n) (hs : a < f) :
    B n (U a b c d e f) = B n (V a (d-b) (d-c) d (e-a) (f-a)) := by
  induction n generalizing a b c d e f with
  | zero => simp [B, U, V, rise]
  | succ n ih =>
    push_cast at bal
    rw [U_rec, V_rec _ _ _ _ _ _ _ (by linarith) (by linarith),
      ih a b c d e (f+1) (by linarith) (by linarith),
      ih (a+1) (b+1) (c+1) (d+1) (e+1) (f+2) (by linarith) (by linarith)]
    simp only [add_sub_add_right_eq_sub, sub_add_cancel, sub_sub_cancel]
    ring_nf


private theorem B_sum (n : ℕ) (F : ℕ → ℕ → ℚ) :
    B n F = ∑ k ∈ range (n+1), (-1)^k * (n.choose k : ℚ) * F k (n-k) := by
  induction n generalizing F with
  | zero => simp [B]
  | succ n ih =>
    rw [B, ih]
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, sum_add_distrib,
      Nat.add_sub_add_right, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have h : ∑ k ∈ range (n+1), (-1 : ℚ)^k * n.choose k * F k (n-k+1) =
        (∑ k ∈ range (n+1), (-1 : ℚ)^(k+1)*n.choose (k+1)*F (k+1) (n-k)) + F 0 (n+1) := by
      rw [sum_range_succ' (fun k => (-1 : ℚ)^k * n.choose k * F k (n-k+1)),
        sum_range_succ (fun k => (-1 : ℚ)^(k+1)*n.choose (k+1)*F (k+1) (n-k))]
      simp
      apply sum_congr rfl
      intro k hk
      rw [show n-(k+1)+1=n-k by have := mem_range.mp hk; omega]
    rw [h]
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib]
    ring

private def fac (n : ℕ) : ℚ := n.factorial
private theorem fac_ne (n : ℕ) : fac n ≠ 0 := by unfold fac; positivity
private theorem fac_succ (n : ℕ) : fac (n+1) = (n+1)*fac n := by
  simp [fac, Nat.factorial_succ]
private theorem qchoose (n k : ℕ) (h : k ≤ n) :
    (n.choose k : ℚ) = fac n / (fac k * fac (n-k)) := by
  apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
  unfold fac
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private theorem rise_pos (n k : ℕ) : rise (n+1) k = fac (n+k) / fac n := by
  induction k with
  | zero => simp [rise,fac_ne]
  | succ k ih =>
    rw [rise, ih, ← Nat.add_assoc, fac_succ]
    push_cast
    ring

private theorem rise_neg (n k : ℕ) (h : k ≤ n) :
    rise (-n) k = (-1)^k * fac n / fac (n-k) := by
  induction k with
  | zero => simp [rise, fac_ne]
  | succ k ih =>
    rw [rise, ih (by omega), pow_succ, show n-k=(n-(k+1))+1 by omega, fac_succ]
    have ht : ((n-(k+1) : ℕ) : ℚ) + 1 = (n : ℚ)-k := by
      rw [Nat.cast_sub (by omega : k+1 ≤ n), Nat.cast_succ]; ring
    rw [ht]
    have hn : (n : ℚ)-k ≠ 0 := by
      have hh : (k : ℚ) < n := by exact_mod_cast (by omega : k < n)
      exact ne_of_gt (sub_pos.mpr hh)
    field_simp [fac_ne, hn]
    ring

private def scale (x j : ℕ) := fac (x+j) / (fac (x-j) * fac j ^ 3 * fac (2*j))

private theorem Ut (x j k l : ℕ) (hj : 0 < j) (hx : 2*j ≤ x) (h : k+l=j) :
    scale x j * ((-1)^k * (j.choose k : ℚ) *
      U ((j:ℚ)-x) (x+j+1) (2*j) (j+1) (j+1) j k l) =
    ((x.choose (j+k) * (x+(j+k)).choose (j+k) *
      ((j+k).choose j * (j+k+j-1).choose j * (2*j).choose (j+k)) : ℕ) : ℚ) := by
  have ha : (j:ℚ)-x = -((x-j : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega : j ≤ x)]; ring
  unfold U scale
  rw [ha, rise_neg _ _ (by omega),
    show (x:ℚ)+j+1=((x+j:ℕ):ℚ)+1 by push_cast; ring,
    show 2*(j:ℚ)=((2*j-1:ℕ):ℚ)+1 by exact_mod_cast (by omega : 2*j=2*j-1+1),
    show (j:ℚ)+1+k=((j+k:ℕ):ℚ)+1 by push_cast; ring,
    show (j:ℚ)+k=((j+k-1:ℕ):ℚ)+1 by exact_mod_cast (by omega : j+k=j+k-1+1)]
  simp only [rise_pos, Nat.cast_mul]
  simp (disch := omega) only [qchoose]
  rw [show x-(j+k)=x-j-k by omega, show x+(j+k)=x+j+k by omega,
    show x+j+k-(j+k)=x by omega, show j+k-j=k by omega,
    show j+k+j-1-j=j+k-1 by omega, show j+k+j-1=2*j-1+k by omega,
    show 2*j-(j+k)=j-k by omega, show j+k+l=2*j by omega,
    show j+k-1+l=2*j-1 by omega]
  field_simp [fac_ne]
  rcases neg_one_pow_eq_or (R := ℚ) k with hh | hh <;> rw [hh] <;> ring

private theorem Vt (x j k l : ℕ) (hj : 0 < j) (hx : 2*j ≤ x) (h : k+l=j) (hk : k<j) :
    j * scale x j * ((-1)^k * (j.choose k : ℚ) *
      V ((j:ℚ)-x) (-(x:ℚ)) (1-j) (j+1) (x+1) x k l) =
    (x : ℚ) * (x+j).choose j * x.choose k * x.choose (k+j) *
      (x+(j-k)).choose (j-k) * (x+(j-k-1)).choose (j-k-1) := by
  have ha : (j:ℚ)-x = -((x-j : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega : j ≤ x)]; ring
  have hb : 1-(j:ℚ) = -((j-1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega : 1 ≤ j)]; simp
  unfold V scale
  rw [ha, hb, rise_neg _ _ (by omega), rise_neg _ _ (by omega), rise_neg _ _ (by omega),
    show (j:ℚ)+1+k=((j+k:ℕ):ℚ)+1 by push_cast; ring,
    show rise (x:ℚ) l = rise (((x-1:ℕ):ℚ)+1) l by congr 1; exact_mod_cast (by omega : x=x-1+1)]
  simp only [rise_pos]
  simp (disch := omega) only [qchoose]
  simp only [Nat.add_sub_cancel]
  rw [show x-(k+j)=x-j-k by omega, show j+k+l=2*j by omega,
    show k+j=j+k by omega, show j-1-k=j-k-1 by omega,
    show j-k=l by omega, show x-1+l=x+(l-1) by omega]
  have hf (n : ℕ) (hn : 0 < n) : fac n = (n : ℚ)*fac (n-1) := by
    conv_lhs => rw [show n=n-1+1 by omega, fac_succ]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  field_simp [fac_ne]
  rw [hf x (by omega), hf j hj]
  rcases neg_one_pow_eq_or (R := ℚ) k with hh | hh <;> rw [hh] <;> ring


private theorem large_nat (x j : ℕ) (hj : 0 < j) (hx : 2*j ≤ x) :
    lhs (x : ℚ) j = rhs (x : ℚ) j := by
  let F := U ((j:ℚ)-x) (x+j+1) (2*j) (j+1) (j+1) j
  let G := V ((j:ℚ)-x) (-x) (1-j) (j+1) (x+1) x
  have hw : B j F = B j G := by
    have hh := whipple j ((j:ℚ)-x) (x+j+1) (2*j) (j+1) (j+1) j (by ring)
      (by have : (0:ℚ)<x := by exact_mod_cast (by omega : 0 < x)
          linarith)
    convert hh using 3 <;> ring
  let C := (j:ℚ)*(-1)^j*scale x j
  calc
    lhs (x:ℚ) j = C*B j F := by
      unfold lhs C
      rw [B_sum, ← mul_assoc, mul_assoc ((j:ℚ)*(-1)^j),
        ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, show Order.succ (2*j)-j=j+1 by change 2*j+1-j=j+1; omega]
      apply congrArg ((j:ℚ)*(-1)^j * ·)
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hh := (Ut x j k (j-k) hj hx (by have := mem_range.mp hk; omega)).symm
      simpa only [P, ← Nat.cast_add, Ring.choose_natCast, Nat.cast_mul, F] using hh
    _ = C*B j G := congrArg (C * ·) hw
    _ = rhs (x:ℚ) j := by
      have hz : rise (1-(j:ℚ)) j = 0 := by
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simp [rise,Nat.cast_succ]
      unfold C rhs
      rw [B_sum, sum_range_succ]
      simp only [G,V,hz,mul_zero,zero_mul,add_zero]
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro k hk
      have ht := Vt x j k (j-k) hj hx (by have := mem_range.mp hk; omega) (mem_range.mp hk)
      simp only [P,E, ← Nat.cast_add, Ring.choose_natCast, pow_add]
      unfold V at ht
      rcases neg_one_pow_eq_or (R := ℚ) k with hs | hs <;> simp only [hs] at ht ⊢ <;>
        linear_combination ((-1:ℚ)^j)*ht

theorem row_polynomial (j : ℕ) (hj : 0 < j) : lhs (X : ℚ[X]) j = rhs X j := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun n : Fin (4*j+1) => ((2*j+n.val:ℕ):ℚ))
  · intro a b hab
    apply Fin.ext
    change ((2*j+a.val:ℕ):ℚ) = ((2*j+b.val:ℕ):ℚ) at hab
    have hh : 2*j+a.val=2*j+b.val := by exact_mod_cast hab
    omega
  · intro n
    change (evalRingHom _) _ = (evalRingHom _) _
    simpa only [map_lhs, map_rhs, coe_evalRingHom, eval_X] using
      large_nat (2*j+n.val) j hj (by omega)
  · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (max_le (deg_lhs j) (deg_rhs j hj))

/-- The two representations of a positive-index row, with the denominator cleared. -/
theorem row_identity (x : ℤ) (j : ℕ) (hj : 0 < j) :
    (j : ℤ) * ((-1)^j * ∑ k ∈ Icc j (2*j), Ring.choose x k * P x k *
      ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)) =
    x * P x j * ∑ i ∈ range j, E x i * E x (i+j) * P x (j-i) * P x (j-i-1) :=
  of_polynomial j (row_polynomial j hj) x


end
end OMA.S_oeis_a363984.Whipple

/-!
# A363983 supercongruence

At indices divisible by p, the three binomial factors scale by Kazandzidis
congruences. At the other indices, two factors supply p^(2r). The remaining
sum gains p^r by comparing the weights within each half block and cancelling
complete inverse-square sums. Reflection gives the inverse-square cancellation
on a half block from the cancellation on a full block.

The general Kazandzidis arithmetic comes from DiscoCharlie's checked A363986
proof (lefttosolve2/open-math-agents#34346). The general scaling, cancellation
and harmonic-sum infrastructure is adapted from our A363990 and A361712
proofs (#38660 and #40199). The half-block variation and its application to
A363983 are proved below.
-/

noncomputable section

section

/-!
Arithmetic excerpt of Public34346.lean, OMA PR34346, DiscoCharlie/open-math-agents,
head 22dd6669aa8ac9cccf968efd096d475f9500cbfa, agent antigravity/Gemini4Neon.
Only general positive-top Kazandzidis arithmetic is retained; no m=2 sequence identity.
Original source and attribution remain in the adjacent Public34346.lean.
-/

namespace OeisA363986Part23
open Finset Polynomial

/-- `p^M` divides `q : ℚ` in `ℤ_{(p)}`, i.e., `q = p^M * a / b` with `0 < b` and `p ⊥ b`. -/
def pDvdRat (p M : ℕ) (q : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ Nat.Coprime p b ∧ q = (p : ℚ) ^ M * (a : ℚ) / (b : ℚ)

lemma pDvdRat_zero (p M : ℕ) : pDvdRat p M 0 :=
  ⟨0, 1, Nat.one_pos, Nat.coprime_one_right p, by simp⟩

lemma pDvdRat_mono {p M1 M2 : ℕ} {q : ℚ} (h : M1 ≤ M2) (hq : pDvdRat p M2 q) :
    pDvdRat p M1 q := by
  rcases hq with ⟨a, b, hb, hcop, rfl⟩
  refine ⟨(p : ℤ) ^ (M2 - M1) * a, b, hb, hcop, ?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

lemma pDvdRat_neg {p M : ℕ} {q : ℚ} (hq : pDvdRat p M q) : pDvdRat p M (-q) := by
  rcases hq with ⟨a, b, hb, hcop, rfl⟩
  exact ⟨-a, b, hb, hcop, by push_cast; ring⟩

lemma pDvdRat_add {p M : ℕ} {q1 q2 : ℚ} (h1 : pDvdRat p M q1) (h2 : pDvdRat p M q2) :
    pDvdRat p M (q1 + q2) := by
  rcases h1 with ⟨a1, b1, hb1, hc1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, hc2, rfl⟩
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, Nat.mul_pos hb1 hb2, hc1.mul_right hc2, ?_⟩
  have hb1q : (b1 : ℚ) ≠ 0 := by positivity
  have hb2q : (b2 : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma pDvdRat_sub {p M : ℕ} {q1 q2 : ℚ} (h1 : pDvdRat p M q1) (h2 : pDvdRat p M q2) :
    pDvdRat p M (q1 - q2) := by
  rw [sub_eq_add_neg]; exact pDvdRat_add h1 (pDvdRat_neg h2)

lemma pDvdRat_mul {p M1 M2 : ℕ} {q1 q2 : ℚ} (h1 : pDvdRat p M1 q1) (h2 : pDvdRat p M2 q2) :
    pDvdRat p (M1 + M2) (q1 * q2) := by
  rcases h1 with ⟨a1, b1, hb1, hc1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, hc2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, Nat.mul_pos hb1 hb2, hc1.mul_right hc2, ?_⟩
  push_cast
  rw [pow_add]
  ring

lemma pDvdRat_pow {p M : ℕ} {q : ℚ} (hq : pDvdRat p M q) (k : ℕ) :
    pDvdRat p (k * M) (q ^ k) := by
  induction k with
  | zero => exact ⟨1, 1, Nat.one_pos, Nat.coprime_one_right p, by simp⟩
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact pDvdRat_mul ih hq

lemma pDvdRat_sum {ι : Type*} {s : Finset ι} {p M : ℕ} {f : ι → ℚ}
    (hf : ∀ i ∈ s, pDvdRat p M (f i)) : pDvdRat p M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pDvdRat_zero p M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pDvdRat_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma pDvdRat_of_int {p M : ℕ} (z : ℤ) (hz : (p : ℤ) ^ M ∣ z) : pDvdRat p M (z : ℚ) := by
  rcases hz with ⟨a, rfl⟩
  exact ⟨a, 1, Nat.one_pos, Nat.coprime_one_right p, by push_cast; ring⟩

lemma pDvdRat_of_int_zero (p : ℕ) (z : ℤ) : pDvdRat p 0 (z : ℚ) :=
  pDvdRat_of_int z (by simp)

lemma pDvdRat_inv_nat {p d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime p d) :
    pDvdRat p 0 ((d : ℚ)⁻¹) :=
  ⟨1, d, hd, hcop, by push_cast; rw [pow_zero, one_mul, one_div]⟩

lemma int_dvd_of_pDvdRat {p M : ℕ} {z : ℤ} (hz : pDvdRat p M (z : ℚ)) : (p : ℤ) ^ M ∣ z := by
  rcases hz with ⟨a, b, hb, hcop, heq⟩
  have hbq : (b : ℚ) ≠ 0 := by positivity
  have hmulq : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ M * (a : ℚ) := by
    rw [heq, div_mul_cancel₀ _ hbq]
  have hmul : z * (b : ℤ) = (p : ℤ) ^ M * a := by exact_mod_cast hmulq
  have hdvd : (p : ℤ) ^ M ∣ (b : ℤ) * z := ⟨a, by linarith⟩
  have hcopZ : IsCoprime ((p : ℤ) ^ M) (b : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop).pow_left
  exact hcopZ.dvd_of_dvd_mul_left hdvd

lemma pDvdRat_div_nat {p M d E : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hvp : padicValNat p d ≤ E) (hEM : E ≤ M) {q : ℚ} (hq : pDvdRat p M q) :
    pDvdRat p (M - E) (q / (d : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hq with ⟨a, b, hb, hcop, rfl⟩
  set v := padicValNat p d
  obtain ⟨d', hd'⟩ := pow_padicValNat_dvd (p := p) (n := d)
  have hd'_pos : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with rfl | hpos
    · simp at hd'; omega
    · exact hpos
  have hcop_d' : Nat.Coprime p d' := by
    rw [hp.coprime_iff_not_dvd]
    intro hpd'
    rcases hpd' with ⟨t, rfl⟩
    have h1 : p ^ (v + 1) ∣ d := ⟨t, by rw [hd', pow_succ]; ring⟩
    have h2 : v + 1 ≤ padicValNat p d := (padicValNat_dvd_iff_le (by omega)).mp h1
    omega
  refine ⟨(p : ℤ) ^ (E - v) * a, b * d', Nat.mul_pos hb hd'_pos, hcop.mul_right hcop_d', ?_⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd_cast : (d : ℚ) = (p : ℚ) ^ v * (d' : ℚ) := by exact_mod_cast hd'
  rw [hd_cast]
  have hexp : M = (M - E) + (E - v) + v := by omega
  push_cast
  calc (p : ℚ) ^ M * (a : ℚ) / (b : ℚ) / ((p : ℚ) ^ v * (d' : ℚ))
      = (p : ℚ) ^ ((M - E) + (E - v) + v) * (a : ℚ) / ((b : ℚ) * (d' : ℚ) * (p : ℚ) ^ v) := by
          rw [← hexp]; ring
    _ = ((p : ℚ) ^ (M - E) * ((p : ℚ) ^ (E - v) * (a : ℚ)) / ((b : ℚ) * (d' : ℚ))) *
        ((p : ℚ) ^ v / (p : ℚ) ^ v) := by rw [pow_add, pow_add]; ring
    _ = (p : ℚ) ^ (M - E) * ((p : ℚ) ^ (E - v) * (a : ℚ)) / ((b : ℚ) * (d' : ℚ)) := by
        rw [div_self (pow_ne_zero v hpq), mul_one]

/-- For `p ≥ 5` prime and `k ≥ 1`, `4 * padicValNat p k ≤ k - 1`. -/
lemma four_mul_padicValNat_le {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    4 * padicValNat p k ≤ k - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p k
  have hle : p ^ v ≤ k := Nat.le_of_dvd hk pow_padicValNat_dvd
  have h5v : 5 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp5 v
  have hlin : 4 * v + 1 ≤ 5 ^ v := by
    induction v with
    | zero => norm_num
    | succ v ih =>
      rw [pow_succ]
      omega
  omega

/-- For `p ≥ 5` prime and `m : ℕ`, `4 * padicValNat p m.factorial ≤ m`. -/
lemma four_mul_padicValNat_factorial_le {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    4 * padicValNat p m.factorial ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_factorial (p := p) m
  have h4 : 4 ≤ p - 1 := by omega
  calc 4 * padicValNat p m.factorial
      ≤ (p - 1) * padicValNat p m.factorial := Nat.mul_le_mul_right _ h4
    _ = m - (p.digits m).sum := h
    _ ≤ m := Nat.sub_le _ _

/-- Truncated logarithm `∑_{k=1}^M (-1)^{k-1} u^k / k`. -/
def truncLog (M : ℕ) (u : ℚ) : ℚ :=
  ∑ k ∈ Icc 1 M, (-1 : ℚ) ^ (k - 1) * u ^ k / (k : ℚ)

lemma poly_coeff_pDvdRat_mul {p : ℕ} {P Q : ℚ[X]}
    (hP : ∀ i, pDvdRat p (2 * i) (P.coeff i))
    (hQ : ∀ i, pDvdRat p (2 * i) (Q.coeff i)) :
    ∀ j, pDvdRat p (2 * j) ((P * Q).coeff j) := by
  intro j
  rw [Polynomial.coeff_mul]
  refine pDvdRat_sum (fun x hx => ?_)
  have hsum : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hm := pDvdRat_mul (hP x.1) (hQ x.2)
  rwa [show 2 * x.1 + 2 * x.2 = 2 * j by omega] at hm

lemma poly_coeff_pDvdRat_pow {p : ℕ} {P : ℚ[X]}
    (hP : ∀ i, pDvdRat p (2 * i) (P.coeff i)) (k : ℕ) :
    ∀ j, pDvdRat p (2 * j) ((P ^ k).coeff j) := by
  induction k with
  | zero =>
    intro j
    rcases j with _ | j
    · simp; exact pDvdRat_of_int_zero p 1
    · rw [pow_zero, Polynomial.coeff_one]; simp [pDvdRat_zero]
  | succ k ih =>
    rw [pow_succ]
    exact poly_coeff_pDvdRat_mul ih hP

lemma coeff_zero_of_mul_unit_const {H P : ℚ[X]} (hH0 : H.coeff 0 = 1) (M : ℕ)
    (hHP : ∀ j < M, (H * P).coeff j = 0) : ∀ j < M, P.coeff j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have h0 := hHP j hj
    rw [Polynomial.coeff_mul] at h0
    have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, H.coeff x.1 * P.coeff x.2 =
        H.coeff 0 * P.coeff j := by
      rw [Finset.sum_eq_single (0, j)]
      · intro x hx hne
        have hsum : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hlt : x.2 < j := by
          by_contra hge
          have h2 : x.2 = j := by omega
          have h1 : x.1 = 0 := by omega
          exact hne (Prod.ext h1 h2)
        rw [ih x.2 hlt (lt_trans hlt hj), mul_zero]
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
    rw [hsplit, hH0, one_mul] at h0
    exact h0

lemma natDegree_finset_sum_le {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma nat_coprime_prod_right {ι : Type*} {s : Finset ι} {p : ℕ} {f : ι → ℕ}
    (hf : ∀ i ∈ s, Nat.Coprime p (f i)) : Nat.Coprime p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul_right
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma truncLog_mul {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {u v : ℚ}
    (hu : pDvdRat p 2 u) (hv : pDvdRat p 2 v) :
    pDvdRat p M (truncLog M (u + v + u * v) - truncLog M u - truncLog M v) := by
  let A : ℚ[X] := C (u + v) * X + C (u * v) * X ^ 2
  let Bu : ℚ[X] := C u * X
  let Bv : ℚ[X] := C v * X
  let G : ℚ[X] := ∑ k ∈ Icc 1 M,
    C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (A ^ k - Bu ^ k - Bv ^ k)
  have hGeval1 : G.eval 1 = truncLog M (u + v + u * v) - truncLog M u - truncLog M v := by
    simp only [G, truncLog, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_pow, A, Bu, Bv,
      eval_add, eval_X, one_pow, mul_one]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hG0 : G.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [G]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hne : k ≠ 0 := by omega
    simp [A, Bu, Bv, zero_pow hne]
  -- Derivative identity: (1 + Bu) * (1 + Bv) * G.derivative is divisible by X^M!
  have hderiv_pow : ∀ (P : ℚ[X]),
      (1 + P) * (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * P ^ (k - 1) * P.derivative) =
        P.derivative * (1 - (-P) ^ M) := by
    intro P
    have hsum : (1 + P) * (∑ k ∈ Icc 1 M, (-P) ^ (k - 1)) = 1 - (-P) ^ M := by
      have hgeom := geom_sum_mul (-P) M
      have hre : ∑ k ∈ Icc 1 M, (-P) ^ (k - 1) = ∑ i ∈ range M, (-P) ^ i := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
        · intro i hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩, by omega⟩
        · intro k _; rfl
      rw [hre]
      linear_combination -hgeom
    have hrew : ∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * P ^ (k - 1) * P.derivative =
        (∑ k ∈ Icc 1 M, (-P) ^ (k - 1)) * P.derivative := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hc : C ((-1 : ℚ) ^ (k - 1)) * P ^ (k - 1) = (-P) ^ (k - 1) := by
        rw [map_pow, map_neg, map_one, ← mul_pow]; simp
      rw [hc]
    rw [hrew, ← mul_assoc, hsum]
    ring
  have hGderiv : G.derivative =
      (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * A ^ (k - 1) * A.derivative) -
      (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * Bu ^ (k - 1) * Bu.derivative) -
      (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * Bv ^ (k - 1) * Bv.derivative) := by
    simp only [G, derivative_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkq : (k : ℚ) ≠ 0 := by positivity
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_sub,
      derivative_pow, derivative_pow, derivative_pow]
    have hcancel : C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X]) = C ((-1 : ℚ) ^ (k - 1)) := by
      rw [← map_natCast C, ← map_mul, div_mul_cancel₀ _ hkq]
    calc C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) *
          ((k : ℚ[X]) * A ^ (k - 1) * A.derivative -
           (k : ℚ[X]) * Bu ^ (k - 1) * Bu.derivative -
           (k : ℚ[X]) * Bv ^ (k - 1) * Bv.derivative)
        = (C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X])) * A ^ (k - 1) * A.derivative -
          (C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X])) * Bu ^ (k - 1) * Bu.derivative -
          (C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X])) * Bv ^ (k - 1) * Bv.derivative := by ring
      _ = C ((-1 : ℚ) ^ (k - 1)) * A ^ (k - 1) * A.derivative -
          C ((-1 : ℚ) ^ (k - 1)) * Bu ^ (k - 1) * Bu.derivative -
          C ((-1 : ℚ) ^ (k - 1)) * Bv ^ (k - 1) * Bv.derivative := by rw [hcancel]
  have h1A : 1 + A = (1 + Bu) * (1 + Bv) := by
    simp only [A, Bu, Bv, map_add, map_mul]; ring
  have hAderiv : A.derivative = Bu.derivative * (1 + Bv) + Bv.derivative * (1 + Bu) := by
    simp only [A, Bu, Bv, derivative_mul, derivative_C, derivative_X,
      derivative_pow, map_add, map_mul, map_natCast]
    ring
  have hH_mul : ((1 + Bu) * (1 + Bv)) * G.derivative =
      -(A.derivative * (-A) ^ M) + (1 + Bv) * (Bu.derivative * (-Bu) ^ M) +
      (1 + Bu) * (Bv.derivative * (-Bv) ^ M) := by
    rw [hGderiv, mul_sub, mul_sub]
    have t1 : (1 + Bu) * (1 + Bv) *
        (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * A ^ (k - 1) * A.derivative) =
        A.derivative * (1 - (-A) ^ M) := by rw [← h1A, hderiv_pow A]
    have t2 : (1 + Bu) * (1 + Bv) *
        (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * Bu ^ (k - 1) * Bu.derivative) =
        (1 + Bv) * (Bu.derivative * (1 - (-Bu) ^ M)) := by
      rw [mul_comm (1 + Bu) (1 + Bv), mul_assoc, hderiv_pow Bu]
    have t3 : (1 + Bu) * (1 + Bv) *
        (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * Bv ^ (k - 1) * Bv.derivative) =
        (1 + Bu) * (Bv.derivative * (1 - (-Bv) ^ M)) := by
      rw [mul_assoc, hderiv_pow Bv]
    rw [t1, t2, t3, hAderiv]
    ring
  have hXdvd_A : X ∣ A := ⟨C (u + v) + C (u * v) * X, by simp only [A]; ring⟩
  have hXdvd_Bu : X ∣ Bu := ⟨C u, by simp only [Bu]; ring⟩
  have hXdvd_Bv : X ∣ Bv := ⟨C v, by simp only [Bv]; ring⟩
  have hXM_dvd : X ^ M ∣ ((1 + Bu) * (1 + Bv)) * G.derivative := by
    rw [hH_mul]
    have d1 : X ^ M ∣ (-A) ^ M := pow_dvd_pow_of_dvd (dvd_neg.mpr hXdvd_A) M
    have d2 : X ^ M ∣ (-Bu) ^ M := pow_dvd_pow_of_dvd (dvd_neg.mpr hXdvd_Bu) M
    have d3 : X ^ M ∣ (-Bv) ^ M := pow_dvd_pow_of_dvd (dvd_neg.mpr hXdvd_Bv) M
    exact dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d2 _) _))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d3 _) _)
  have hH0 : ((1 + Bu) * (1 + Bv)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [Bu, Bv]
  have hGd_zero : ∀ j < M, G.derivative.coeff j = 0 := by
    refine coeff_zero_of_mul_unit_const hH0 M (fun j hj => ?_)
    rcases hXM_dvd with ⟨Q, hQ⟩
    rw [hQ, coeff_X_pow_mul']
    simp [Nat.not_le.mpr hj]
  have hG_coeff_zero : ∀ j ≤ M, G.coeff j = 0 := by
    intro j hj
    rcases j with _ | j
    · exact hG0
    · have h1 := hGd_zero j (by omega)
      rw [coeff_derivative] at h1
      have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_right (by push_cast at hne ⊢; exact hne)
  have hGdeg : G.natDegree ≤ 2 * M := by
    have hdegA : A.natDegree ≤ 2 := by
      calc A.natDegree ≤ max (C (u + v) * X).natDegree (C (u * v) * X ^ 2).natDegree := natDegree_add_le _ _
        _ ≤ max (0 + 1) (0 + 2) := by
          gcongr
          · exact natDegree_C_mul_le _ _ |>.trans (by simp)
          · exact natDegree_C_mul_le _ _ |>.trans (by simp)
        _ = 2 := by norm_num
    have hdegBu : Bu.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    have hdegBv : Bv.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    refine natDegree_finset_sum_le (Icc 1 M) _ (2 * M) (fun k hk => ?_)
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_pow_le).trans (by nlinarith)
    · exact (natDegree_pow_le).trans (by nlinarith)
    · exact (natDegree_pow_le).trans (by nlinarith)
  rw [← hGeval1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hGdeg)]
  simp only [one_pow, mul_one]
  refine pDvdRat_sum (fun j hj => ?_)
  by_cases hjM : j ≤ M
  · rw [hG_coeff_zero j hjM]; exact pDvdRat_zero p M
  · have hjgt : M < j := Nat.lt_of_not_ge hjM
    simp only [G, finsetSum_coeff, coeff_C_mul, coeff_sub]
    refine pDvdRat_sum (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hBu0 : (Bu ^ k).coeff j = 0 := by
      have hdeg : (Bu ^ k).natDegree ≤ k :=
        (natDegree_pow_le).trans (by have : Bu.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp); nlinarith)
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (lt_of_le_of_lt hkM hjgt))
    have hBv0 : (Bv ^ k).coeff j = 0 := by
      have hdeg : (Bv ^ k).natDegree ≤ k :=
        (natDegree_pow_le).trans (by have : Bv.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp); nlinarith)
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (lt_of_le_of_lt hkM hjgt))
    rw [hBu0, hBv0, sub_zero, sub_zero]
    have hAcoeff : ∀ i, pDvdRat p (2 * i) (A.coeff i) := by
      intro i
      rcases i with _ | _ | _ | i
      · have : A.coeff 0 = 0 := by simp [A]
        rw [this]; exact pDvdRat_zero p 0
      · have : A.coeff 1 = u + v := by
          simp only [A, coeff_add, coeff_C_mul, coeff_X_one, coeff_X_pow]
          norm_num
        rw [this]; exact pDvdRat_add hu hv
      · have : A.coeff 2 = u * v := by
          simp only [A, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
          norm_num
        rw [this]; exact pDvdRat_mul hu hv
      · have hdeg : A.natDegree ≤ 2 := by
          calc A.natDegree ≤ max (C (u + v) * X).natDegree (C (u * v) * X ^ 2).natDegree := natDegree_add_le _ _
            _ ≤ max 1 2 := max_le_max ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C_mul_le _ _).trans (by simp))
            _ = 2 := by norm_num
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact pDvdRat_zero p _
    have hAkj : pDvdRat p (2 * j) ((A ^ k).coeff j) := poly_coeff_pDvdRat_pow hAcoeff k j
    have hvp : padicValNat p k ≤ j := by
      have h4 := four_mul_padicValNat_le hp hp5 hk1
      omega
    have hdiv := pDvdRat_div_nat hp (by omega : 0 < k) hvp (by omega : j ≤ 0 + 2 * j)
      (pDvdRat_mul (pDvdRat_of_int_zero p ((-1 : ℤ) ^ (k - 1))) hAkj)
    have hrew : ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (A ^ k).coeff j =
        ((((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) * (A ^ k).coeff j) / (k : ℚ) := by push_cast; ring
    rw [hrew]
    exact pDvdRat_mono (by omega : M ≤ 0 + 2 * j - j) hdiv

lemma truncLog_prod {ι : Type*} (s : Finset ι) {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (u : ι → ℚ) (hu : ∀ i ∈ s, pDvdRat p 2 (u i)) :
    pDvdRat p 2 ((∏ i ∈ s, (1 + u i)) - 1) ∧
    pDvdRat p M (truncLog M ((∏ i ∈ s, (1 + u i)) - 1) - ∑ i ∈ s, truncLog M (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using pDvdRat_zero p 2, ?_⟩
    simp only [Finset.prod_empty, sub_self, Finset.sum_empty, sub_zero]
    have h0 : truncLog M 0 = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [zero_pow (by omega : k ≠ 0), mul_zero, zero_div]
    rw [h0]; exact pDvdRat_zero p M
  | insert a s ha ih =>
    have hua : pDvdRat p 2 (u a) := hu a (Finset.mem_insert_self a s)
    obtain ⟨hP2, hPlog⟩ := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    set v := (∏ i ∈ s, (1 + u i)) - 1
    have hprod : (∏ i ∈ insert a s, (1 + u i)) - 1 = u a + v + u a * v := by
      rw [Finset.prod_insert ha]
      have : ∏ i ∈ s, (1 + u i) = 1 + v := by simp [v]
      rw [this]; ring
    rw [hprod, Finset.sum_insert ha]
    refine ⟨pDvdRat_add (pDvdRat_add hua hP2) (pDvdRat_mono (by omega : 2 ≤ 2 + 2) (pDvdRat_mul hua hP2)), ?_⟩
    have hstep := truncLog_mul (M := M) hp hp5 hua hP2
    have hcomb := pDvdRat_add hstep hPlog
    convert hcomb using 1
    ring

lemma truncLog_inj {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {w : ℚ}
    (hw2 : pDvdRat p 2 w) (hlog : pDvdRat p M (truncLog M w)) : pDvdRat p M w := by
  by_cases hM2 : M ≤ 2
  · exact pDvdRat_mono hM2 hw2
  · have hstep : ∀ t : ℕ, 2 ≤ t → t ≤ M → pDvdRat p t w := by
      intro t ht2 htM
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases h2 : t + 1 ≤ 2
        · exact pDvdRat_mono h2 hw2
        · have ht : pDvdRat p t w := ih (by omega) (by omega)
          have hlog' : pDvdRat p (t + 1) (truncLog M w) := pDvdRat_mono htM hlog
          have htail : pDvdRat p (t + 1) (∑ k ∈ Icc 2 M, (-1 : ℚ) ^ (k - 1) * w ^ k / (k : ℚ)) := by
            refine pDvdRat_sum (fun k hk => ?_)
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hwk : pDvdRat p (k * t) (w ^ k) := pDvdRat_pow ht k
            have hvp : padicValNat p k ≤ k - 1 := by
              have h4 := four_mul_padicValNat_le hp hp5 (by omega : 1 ≤ k)
              omega
            have ht_ge2 : 2 ≤ t := by omega
            have hkt : k + t ≤ k * t := by nlinarith
            have hdiv := pDvdRat_div_nat hp (by omega : 0 < k) hvp (by omega : k - 1 ≤ 0 + k * t)
              (pDvdRat_mul (pDvdRat_of_int_zero p ((-1 : ℤ) ^ (k - 1))) hwk)
            have hrew : (-1 : ℚ) ^ (k - 1) * w ^ k / (k : ℚ) =
                ((((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) * w ^ k) / (k : ℚ) := by push_cast; ring
            rw [hrew]
            exact pDvdRat_mono (by omega : t + 1 ≤ 0 + k * t - (k - 1)) hdiv
          have hsplit : truncLog M w = w + ∑ k ∈ Icc 2 M, (-1 : ℚ) ^ (k - 1) * w ^ k / (k : ℚ) := by
            unfold truncLog
            have hIcc : Icc 1 M = insert 1 (Icc 2 M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            simp
          have hw_eq : w = truncLog M w - ∑ k ∈ Icc 2 M, (-1 : ℚ) ^ (k - 1) * w ^ k / (k : ℚ) := by
            linarith
          rw [hw_eq]
          exact pDvdRat_sub hlog' htail
    exact hstep M (by omega) le_rfl

/-- Integer-scaled Faulhaber polynomial: `(faulhaberInt d).eval (B : ℤ) = (d+1)! * ∑_{j<B} j^d`. -/
noncomputable def faulhaberInt : ℕ → ℤ[X]
  | 0 => X
  | d + 1 =>
    C ((d + 1).factorial : ℤ) * X ^ (d + 2) -
    ∑ m ∈ (range (d + 1)).attach,
      C (((d + 2).choose m.1 * ((d + 1).factorial / (m.1 + 1).factorial) : ℕ) : ℤ) *
        faulhaberInt m.1
termination_by d => d
decreasing_by
  exact Finset.mem_range.mp m.2

lemma faulhaberInt_eval (d B : ℕ) :
    (faulhaberInt d).eval (B : ℤ) = ((d + 1).factorial : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | d
    · simp [faulhaberInt]
    · rw [faulhaberInt]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
      have htel : (B : ℤ) ^ (d + 2) = ∑ j ∈ range B, ((j + 1 : ℤ) ^ (d + 2) - (j : ℤ) ^ (d + 2)) := by
        have hgen : ∀ B' : ℕ, (B' : ℤ) ^ (d + 2) =
            ∑ j ∈ range B', ((j + 1 : ℤ) ^ (d + 2) - (j : ℤ) ^ (d + 2)) := by
          intro B'
          induction B' with
          | zero => simp
          | succ B' ihB =>
            rw [Finset.sum_range_succ, ← ihB]
            push_cast; ring
        exact hgen B
      have hexp : ∀ j : ℕ, (j + 1 : ℤ) ^ (d + 2) - (j : ℤ) ^ (d + 2) =
          ((d + 2 : ℕ) : ℤ) * (j : ℤ) ^ (d + 1) +
          ∑ m ∈ range (d + 1), ((d + 2).choose m : ℤ) * (j : ℤ) ^ m := by
        intro j
        rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
        have hch : (d + 2).choose (d + 1) = d + 2 := by
          rw [← Nat.choose_symm (by omega : d + 1 ≤ d + 2)]
          simp
        rw [hch]; ring
      have hsum_tel : (B : ℤ) ^ (d + 2) =
          ((d + 2 : ℕ) : ℤ) * (∑ j ∈ range B, (j : ℤ) ^ (d + 1)) +
          ∑ m ∈ range (d + 1), ((d + 2).choose m : ℤ) * (∑ j ∈ range B, (j : ℤ) ^ m) := by
        rw [htel, Finset.sum_congr rfl (fun j _ => hexp j), Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← Finset.mul_sum]
      have hmul_tel := congrArg (fun z : ℤ => ((d + 1).factorial : ℤ) * z) hsum_tel
      have hfac : ((d + 1).factorial : ℤ) * ((d + 2 : ℕ) : ℤ) = ((d + 2).factorial : ℤ) := by
        have hnat : (d + 2).factorial = (d + 2) * (d + 1).factorial := Nat.factorial_succ (d + 1)
        rw [hnat]
        push_cast; ring
      rw [mul_add, ← mul_assoc, hfac] at hmul_tel
      have hmul_rhs : ((d + 1).factorial : ℤ) *
          ∑ m ∈ range (d + 1), ((d + 2).choose m : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m =
          ∑ m ∈ range (d + 1), ((d + 1).factorial : ℤ) *
            (((d + 2).choose m : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m) :=
        Finset.mul_sum _ _ _
      rw [hmul_rhs] at hmul_tel
      have hih_sum : ∑ m ∈ (range (d + 1)).attach,
          (((d + 2).choose m.1 * ((d + 1).factorial / (m.1 + 1).factorial) : ℕ) : ℤ) *
            (faulhaberInt m.1).eval (B : ℤ) =
          ∑ m ∈ range (d + 1), ((d + 1).factorial : ℤ) *
            (((d + 2).choose m : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m) := by
        have hstep : ∑ m ∈ (range (d + 1)).attach,
            (((d + 2).choose m.1 * ((d + 1).factorial / (m.1 + 1).factorial) : ℕ) : ℤ) *
              (faulhaberInt m.1).eval (B : ℤ) =
            ∑ m ∈ (range (d + 1)).attach, ((d + 1).factorial : ℤ) *
              (((d + 2).choose m.1 : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m.1) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          have hmd : m.1 < d + 1 := Finset.mem_range.mp m.2
          rw [ih m.1 hmd]
          have hdvd : (m.1 + 1).factorial ∣ (d + 1).factorial := Nat.factorial_dvd_factorial (by omega)
          have hdiv : ((d + 1).factorial / (m.1 + 1).factorial : ℕ) * (m.1 + 1).factorial = (d + 1).factorial :=
            Nat.div_mul_cancel hdvd
          have hdivZ : (((d + 1).factorial / (m.1 + 1).factorial : ℕ) : ℤ) * ((m.1 + 1).factorial : ℤ) =
              ((d + 1).factorial : ℤ) := by exact_mod_cast hdiv
          rw [Nat.cast_mul]
          linear_combination ((d + 2).choose m.1 : ℤ) * (∑ j ∈ range B, (j : ℤ) ^ m.1) * hdivZ
        rw [hstep, Finset.sum_attach (range (d + 1)) (fun m =>
          ((d + 1).factorial : ℤ) * (((d + 2).choose m : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m))]
      rw [hih_sum]
      linarith

lemma faulhaberInt_eval_zero (d : ℕ) : (faulhaberInt d).eval 0 = 0 := by
  have := faulhaberInt_eval d 0
  simpa using this

/-- Power-sum divisibility: `B * D * (B + D)` divides `(2k+1)! * S_k(B, D)` in `ℤ`. -/
lemma power_sum_dvd (k B D : ℕ) :
    ((B * D * (B + D) : ℕ) : ℤ) ∣
      ((2 * k + 1).factorial : ℤ) *
        ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                        ((j : ℤ) * ((j : ℤ) + 1)) ^ k) := by
  -- Inner polynomial ring `ℤ[X]` represents variable `B`; outer `Polynomial (ℤ[X])` represents `D`.
  -- Auxiliary `Q : Polynomial (ℤ[X])` where inner `ℤ[X]` is `D` and outer `X` is `j`:
  let Q : Polynomial (ℤ[X]) :=
    ((C (X : ℤ[X]) + X) * (C (X : ℤ[X]) + X + 1)) ^ k - (X * (X + 1)) ^ k
  have hQdeg : Q.natDegree ≤ 2 * k := by
    have hd1 : ((C (X : ℤ[X]) + X) * (C (X : ℤ[X]) + X + 1)).natDegree ≤ 2 := by
      have h1 : (C (X : ℤ[X]) + X).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      have h2 : (C (X : ℤ[X]) + X + 1).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le h1 (by simp))
      exact natDegree_mul_le.trans (by omega)
    have hd2 : ((X : Polynomial (ℤ[X])) * (X + 1)).natDegree ≤ 2 := by
      have hX : (X : Polynomial (ℤ[X])).natDegree ≤ 1 := natDegree_X_le
      have h1 : ((X : Polynomial (ℤ[X])) + 1).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le hX (by simp))
      exact natDegree_mul_le.trans (by omega)
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans (by nlinarith))
      (natDegree_pow_le.trans (by nlinarith)))
  let Fsc : ℕ → ℤ[X] := fun m =>
    C (((2 * k + 1).factorial / (m + 1).factorial : ℕ) : ℤ) * faulhaberInt m
  let P_BD : Polynomial (ℤ[X]) :=
    ∑ m ∈ range (2 * k + 1), (Q.coeff m).map C * C (Fsc m)
  have hFsc_eval : ∀ m ∈ range (2 * k + 1), ∀ b : ℕ,
      (Fsc m).eval (b : ℤ) = ((2 * k + 1).factorial : ℤ) * ∑ j ∈ range b, (j : ℤ) ^ m := by
    intro m hm b
    have hmk : m ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [Fsc, eval_mul, eval_C, faulhaberInt_eval]
    have hdvd : (m + 1).factorial ∣ (2 * k + 1).factorial := Nat.factorial_dvd_factorial (by omega)
    have hdiv : ((2 * k + 1).factorial / (m + 1).factorial : ℕ) * (m + 1).factorial =
        (2 * k + 1).factorial := Nat.div_mul_cancel hdvd
    have hdivZ : (((2 * k + 1).factorial / (m + 1).factorial : ℕ) : ℤ) * ((m + 1).factorial : ℤ) =
        ((2 * k + 1).factorial : ℤ) := by exact_mod_cast hdiv
    rw [← mul_assoc, hdivZ]
  have hP_eval : ∀ (b : ℕ) (d : ℤ),
      (P_BD.eval (C d)).eval (b : ℤ) =
        ((2 * k + 1).factorial : ℤ) *
          ∑ j ∈ range b, (((d + (j : ℤ)) * (d + (j : ℤ) + 1)) ^ k - ((j : ℤ) * ((j : ℤ) + 1)) ^ k) := by
    intro b d
    have hmap_eval : ∀ (f : ℤ[X]), (f.map (C : ℤ →+* ℤ[X])).eval (C d) = C (f.eval d) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p q ihp ihq => rw [Polynomial.map_add, eval_add, ihp, ihq, eval_add, map_add]
      | monomial m c => simp
    have hlhs : (P_BD.eval (C d)).eval (b : ℤ) =
        ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (Fsc m).eval (b : ℤ) := by
      simp only [P_BD, eval_finsetSum, eval_mul, eval_C, hmap_eval]
    rw [hlhs]
    have h2 : ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (Fsc m).eval (b : ℤ) =
        ((2 * k + 1).factorial : ℤ) *
          ∑ j ∈ range b, ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (j : ℤ) ^ m := by
      rw [Finset.mul_sum]
      have hinner : ∑ j ∈ range b, ((2 * k + 1).factorial : ℤ) *
          ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (j : ℤ) ^ m =
          ∑ j ∈ range b, ∑ m ∈ range (2 * k + 1),
            ((2 * k + 1).factorial : ℤ) * ((Q.coeff m).eval d * (j : ℤ) ^ m) :=
        Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
      rw [hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [hFsc_eval m hm b, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hdeg_map : (Q.map (evalRingHom d)).natDegree ≤ 2 * k :=
      natDegree_map_le.trans hQdeg
    have hq_sum : ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (j : ℤ) ^ m =
        (Q.map (evalRingHom d)).eval (j : ℤ) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map)]
      refine Finset.sum_congr rfl (fun m _ => by
        rw [coeff_map]; rfl)
    rw [hq_sum]
    simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, eval_sub, eval_pow, eval_mul,
      eval_add, eval_C, eval_X, eval_one]
    change (((X : ℤ[X]).eval d + (j : ℤ)) * ((X : ℤ[X]).eval d + (j : ℤ) + 1)) ^ k -
        ((j : ℤ) * ((j : ℤ) + 1)) ^ k = _
    simp
  -- Factor 1: X ∣ P_BD (since P_BD.eval 0 = 0)
  have hzero_of_nat : ∀ f : ℤ[X], (∀ b : ℕ, 1 ≤ b → f.eval (b : ℤ) = 0) → f = 0 := by
    intro f hf
    by_contra hne
    have hsub : (range (f.natDegree + 1)).image (fun b : ℕ => ((b + 1 : ℕ) : ℤ)) ⊆ f.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hf (b + 1) (by omega)
    have hinj : Function.Injective (fun b : ℕ => ((b + 1 : ℕ) : ℤ)) := fun a b h => by
      have := Int.ofNat.inj h; omega
    have hcard1 : ((range (f.natDegree + 1)).image (fun b : ℕ => ((b + 1 : ℕ) : ℤ))).card = f.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hcard2 : f.roots.toFinset.card ≤ f.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)
    have := Finset.card_le_card hsub
    omega
  have hP_eval0 : P_BD.eval 0 = 0 := by
    apply hzero_of_nat
    intro b _
    simpa using hP_eval b 0
  obtain ⟨P1, hP1⟩ : X ∣ P_BD := by
    rw [show (X : Polynomial (ℤ[X])) = X - C 0 by simp, Polynomial.dvd_iff_isRoot]
    exact hP_eval0
  -- Factor 2: (X + C X) ∣ P1 (since P1.eval (-X) = 0; note `-X : ℤ[X]` is the element of the base ring!)
  have hP1_root : P1.eval (-X : ℤ[X]) = 0 := by
    apply hzero_of_nat
    intro b hb
    have h1 := hP_eval b (-(b : ℤ))
    have hsym : ∑ j ∈ range b, (((-(b : ℤ) + (j : ℤ)) * (-(b : ℤ) + (j : ℤ) + 1)) ^ k -
        ((j : ℤ) * ((j : ℤ) + 1)) ^ k) = 0 := by
      rw [Finset.sum_sub_distrib]
      have href := Finset.sum_range_reflect (fun j => ((j : ℤ) * ((j : ℤ) + 1)) ^ k) b
      have heq : ∑ j ∈ range b, ((-(b : ℤ) + (j : ℤ)) * (-(b : ℤ) + (j : ℤ) + 1)) ^ k =
          ∑ j ∈ range b, (((b - 1 - j : ℕ) : ℤ) * (((b - 1 - j : ℕ) : ℤ) + 1)) ^ k := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjb : j ≤ b - 1 := by rw [Finset.mem_range] at hj; omega
        have hsub : ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - (j : ℤ) := by omega
        rw [hsub]; congr 1; ring
      rw [heq, href, sub_self]
    rw [hsym, mul_zero] at h1
    have hev_neg : ∀ R : Polynomial (ℤ[X]), (R.eval (-X : ℤ[X])).eval (b : ℤ) =
        (R.eval (C (-(b : ℤ)))).eval (b : ℤ) := by
      intro R
      induction R using Polynomial.induction_on' with
      | add p q ihp ihq => simp [ihp, ihq]
      | monomial m c =>
        simp only [eval_monomial, eval_mul, eval_pow, eval_neg, eval_C, eval_X]
    have h2 : (P_BD.eval (-X : ℤ[X])).eval (b : ℤ) = 0 := by rw [hev_neg, h1]
    rw [hP1, eval_mul, eval_X, eval_mul, eval_neg, eval_X] at h2
    have hbne : -(b : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp h2).resolve_left hbne
  obtain ⟨P2, hP2⟩ : (X - C (-X : ℤ[X]) : Polynomial (ℤ[X])) ∣ P1 := by
    rw [Polynomial.dvd_iff_isRoot]
    exact hP1_root
  -- Factor 3: C X ∣ P2 (since evaluating inner B = 0 gives P_BD.map (evalRingHom 0) = 0!)
  have hP_map0 : P_BD.map (evalRingHom (0 : ℤ)) = 0 := by
    simp only [P_BD, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    have hF0 : (evalRingHom (0 : ℤ)) (Fsc m) = 0 := by
      change (Fsc m).eval 0 = 0
      simp [Fsc, faulhaberInt_eval_zero]
    rw [hF0, map_zero, mul_zero]
  have hP2_map0 : P2.map (evalRingHom (0 : ℤ)) = 0 := by
    have h1 := hP_map0
    rw [hP1, hP2, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at h1
    have h0neg : (evalRingHom (0 : ℤ)) (-X : ℤ[X]) = 0 := by
      change (-X : ℤ[X]).eval 0 = 0; simp
    rw [h0neg, map_zero, sub_zero] at h1
    have hX2 : (X : ℤ[X]) * (X : ℤ[X]) ≠ 0 := mul_ne_zero X_ne_zero X_ne_zero
    rw [← mul_assoc] at h1
    exact (mul_eq_zero.mp h1).resolve_left hX2
  have hP2_coeff0 : ∀ m, (X : ℤ[X]) ∣ P2.coeff m := by
    intro m
    rw [show (X : ℤ[X]) = X - C 0 by simp, Polynomial.dvd_iff_isRoot]
    have h := congrArg (fun f : ℤ[X] => f.coeff m) hP2_map0
    rw [coeff_map, coeff_zero] at h
    exact h
  -- Write P2 = C X * P3 by dividing each coefficient by X (via P2 = ∑ m, C (P2.coeff m) * X^m)
  have hCX_dvd_P2 : C (X : ℤ[X]) ∣ P2 := by
    rw [Polynomial.as_sum_range_C_mul_X_pow P2]
    refine Finset.dvd_sum (fun m _ => ?_)
    obtain ⟨q, hq⟩ := hP2_coeff0 m
    refine ⟨C q * X ^ m, ?_⟩
    rw [hq, map_mul, mul_assoc]
  obtain ⟨P3, hP3⟩ := hCX_dvd_P2
  -- Now evaluate P_BD = X * ((X - C (-X)) * (C X * P3)) at outer D and inner B!
  have hfinal := hP_eval B (D : ℤ)
  rw [hP1, hP2, hP3] at hfinal
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add, eval_add] at hfinal
  refine ⟨(P3.eval (C (D : ℤ))).eval (B : ℤ), ?_⟩
  push_cast
  linarith

/-- For prime `p ≥ 5`, `p` divides the numerator of `∑_{i=1}^{(p-1)/2} (i*(p-i))⁻¹` in `ℤ_{(p)}`. -/
lemma half_sum_inv_p_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    pDvdRat p 1 (∑ i ∈ Icc 1 ((p - 1) / 2), (((i * (p - i) : ℕ) : ℚ)⁻¹)) := by
  have : Fact p.Prime := ⟨hp⟩
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  -- Common denominator P = ∏ i ∈ Icc 1 h, (i * (p - i))
  set P : ℕ := ∏ i ∈ Icc 1 h, (i * (p - i))
  have hP_pos : 0 < P := Finset.prod_pos (fun i hi => by
    have := Finset.mem_Icc.mp hi; exact Nat.mul_pos (by omega) (by omega))
  have hP_cop : Nat.Coprime p P := by
    refine nat_coprime_prod_right (fun i hi => ?_)
    have hi' := Finset.mem_Icc.mp hi
    have hc1 : Nat.Coprime p i := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hc2 : Nat.Coprime p (p - i) := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact hc1.mul_right hc2
  -- Numerator N = ∑ i ∈ Icc 1 h, P / (i * (p - i))
  set N : ℕ := ∑ i ∈ Icc 1 h, P / (i * (p - i))
  have hsum_eq : ∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) = (N : ℚ) / (P : ℚ) := by
    have hPq : (P : ℚ) ≠ 0 := by positivity
    rw [eq_div_iff hPq, Finset.sum_mul]
    simp only [N, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hdvd : i * (p - i) ∣ P := Finset.dvd_prod_of_mem _ hi
    have hpos : 0 < i * (p - i) := by have := Finset.mem_Icc.mp hi; exact Nat.mul_pos (by omega) (by omega)
    have hmul : (P / (i * (p - i)) : ℕ) * (i * (p - i)) = P := Nat.div_mul_cancel hdvd
    have hmulq : ((P / (i * (p - i)) : ℕ) : ℚ) * ((i * (p - i) : ℕ) : ℚ) = (P : ℚ) := by exact_mod_cast hmul
    rw [← hmulq]
    have hne : ((i * (p - i) : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  -- Show p ∣ N by working in ZMod p (which is a Field)!
  have hp_dvd_N : p ∣ N := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hPz : (P : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ P := (ZMod.natCast_eq_zero_iff P p).mp h0
      have h1 : p ∣ Nat.gcd p P := Nat.dvd_gcd dvd_rfl hd
      rw [hP_cop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hNz : (N : ZMod p) = (P : ZMod p) * ∑ i ∈ Icc 1 h, -((i : ZMod p) ^ 2)⁻¹ := by
      simp only [N, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_Icc.mp hi
      have hiz : (i : ZMod p) ≠ 0 := by
        intro h0
        have := (ZMod.natCast_eq_zero_iff i p).mp h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this
      have hpiz : ((i * (p - i) : ℕ) : ZMod p) = -((i : ZMod p) ^ 2) := by
        have hsub : ((p - i : ℕ) : ZMod p) = -(i : ZMod p) := by
          have h1 : ((p - i : ℕ) : ZMod p) + (i : ZMod p) = (p : ZMod p) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
          rw [ZMod.natCast_self] at h1
          exact eq_neg_of_add_eq_zero_left h1
        rw [Nat.cast_mul, hsub]; ring
      have hdvd : i * (p - i) ∣ P := Finset.dvd_prod_of_mem _ hi
      have hmul : ((P / (i * (p - i)) : ℕ) : ZMod p) * ((i * (p - i) : ℕ) : ZMod p) = (P : ZMod p) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
      rw [hpiz] at hmul
      have hsqne : -((i : ZMod p) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hiz)
      calc ((P / (i * (p - i)) : ℕ) : ZMod p)
          = ((P / (i * (p - i)) : ℕ) : ZMod p) * (-((i : ZMod p) ^ 2) * (-((i : ZMod p) ^ 2))⁻¹) := by
              rw [mul_inv_cancel₀ hsqne, mul_one]
        _ = (((P / (i * (p - i)) : ℕ) : ZMod p) * -((i : ZMod p) ^ 2)) * (-((i : ZMod p) ^ 2))⁻¹ := by ring
        _ = (P : ZMod p) * -((i : ZMod p) ^ 2)⁻¹ := by rw [hmul, inv_neg]
    -- Show ∑ i ∈ Icc 1 h, ((i : ZMod p) ^ 2)⁻¹ = 0
    have hsum_zero : ∑ i ∈ Icc 1 h, ((i : ZMod p) ^ 2)⁻¹ = 0 := by
      have hpair : ∑ i ∈ Icc 1 h, ((i : ZMod p) ^ 2)⁻¹ =
          ∑ i ∈ Icc (h + 1) (p - 1), ((i : ZMod p) ^ 2)⁻¹ := by
        refine Finset.sum_bij (fun i _ => p - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_Icc] at hi1 hi2; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨p - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have hsub : ((p - i : ℕ) : ZMod p) = -(i : ZMod p) := by
            have h1 : ((p - i : ℕ) : ZMod p) + (i : ZMod p) = (p : ZMod p) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
            rw [ZMod.natCast_self] at h1
            exact eq_neg_of_add_eq_zero_left h1
          rw [hsub, neg_sq]
      have hfull : (∑ i ∈ Icc 1 h, ((i : ZMod p) ^ 2)⁻¹) +
          (∑ i ∈ Icc (h + 1) (p - 1), ((i : ZMod p) ^ 2)⁻¹) =
          ∑ x : ZMod p, (x ^ 2)⁻¹ := by
        rw [← Finset.sum_union (by
          rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega)]
        have hun : Icc 1 h ∪ Icc (h + 1) (p - 1) = Ico 1 p := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hun]
        have h0 : ∑ x : ZMod p, (x ^ 2)⁻¹ = ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x ^ 2)⁻¹ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
          rw [zero_pow (by decide : 2 ≠ 0), inv_zero, zero_add]
        rw [h0]
        refine Finset.sum_bij (fun i _ => (i : ZMod p)) ?_ ?_ ?_ ?_
        · intro i hi
          have hi' := Finset.mem_Ico.mp hi
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hzero
          exact Nat.not_dvd_of_pos_of_lt hi'.1 hi'.2 ((ZMod.natCast_eq_zero_iff i p).mp hzero)
        · intro i1 hi1 i2 hi2 heq
          have h1 := Finset.mem_Ico.mp hi1
          have h2 := Finset.mem_Ico.mp hi2
          have hv := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt h1.2, ZMod.val_natCast_of_lt h2.2] at hv
        · intro x hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          have hlt : x.val < p := ZMod.val_lt x
          have hpos : 1 ≤ x.val := by
            rcases Nat.eq_zero_or_pos x.val with h0' | hp'
            · exact absurd ((ZMod.val_eq_zero x).mp h0') hx0
            · exact hp'
          exact ⟨x.val, Finset.mem_Ico.mpr ⟨hpos, hlt⟩, ZMod.natCast_zmod_val x⟩
        · intro _ _; rfl
      have hall0 : ∑ x : ZMod p, (x ^ 2)⁻¹ = 0 := by
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp h0
          have := Nat.le_of_dvd (by decide) this; omega
        have h3ne : (3 : ZMod p) ≠ 0 := by
          intro h0; have := (ZMod.natCast_eq_zero_iff 3 p).mp h0
          have := Nat.le_of_dvd (by decide) this; omega
        set T : ZMod p := ∑ x : ZMod p, (x ^ 2)⁻¹
        have hmul : (2 : ZMod p) ^ 2 * T = T := by
          rw [Finset.mul_sum]
          have h1 : ∀ x : ZMod p, (2 : ZMod p) ^ 2 * (x ^ 2)⁻¹ = (((2 : ZMod p)⁻¹ * x) ^ 2)⁻¹ := by
            intro x; rw [mul_pow, mul_inv, inv_pow, inv_inv]
          rw [Finset.sum_congr rfl (fun x _ => h1 x)]
          exact Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p)⁻¹ (inv_ne_zero h2ne)) _ _ (fun _ => rfl)
        have h3T : (3 : ZMod p) * T = 0 := by
          have : (3 : ZMod p) = (2 : ZMod p) ^ 2 - 1 := by norm_num
          rw [this, sub_mul, one_mul, hmul, sub_self]
        exact (mul_eq_zero.mp h3T).resolve_left h3ne
      rw [hall0, ← hpair, ← two_mul] at hfull
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have := Nat.le_of_dvd (by decide) this; omega
      exact (mul_eq_zero.mp hfull).resolve_left h2ne
    rw [hNz, Finset.sum_neg_distrib, hsum_zero, neg_zero, mul_zero]
  obtain ⟨q, hq⟩ := hp_dvd_N
  refine ⟨q, P, hP_pos, hP_cop, ?_⟩
  rw [hsum_eq, hq]; push_cast; ring

/-- Block product `F p m = ∏_{i=1}^{p-1} (m * p + i)`. -/
def Fblock (p m : ℕ) : ℕ := ∏ i ∈ Ico 1 p, (m * p + i)

lemma Fblock_coprime {p : ℕ} (hp : p.Prime) (m : ℕ) : Nat.Coprime p (Fblock p m) := by
  refine nat_coprime_prod_right (fun i hi => ?_)
  have hi' := Finset.mem_Ico.mp hi
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hd_i : p ∣ i := (Nat.dvd_add_right (dvd_mul_left p m)).mp hd
  exact Nat.not_dvd_of_pos_of_lt hi'.1 hi'.2 hd_i

lemma Fblock_pair {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    (Fblock p m : ℚ) = ∏ i ∈ Icc 1 ((p - 1) / 2),
      (((i * (p - i) : ℕ) : ℚ) + ((m * (m + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2) := by
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  unfold Fblock
  have hsplit : Ico 1 p = Icc 1 h ∪ Icc (h + 1) (p - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 h) (Icc (h + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.prod_union hdisj, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  have hbij : ∏ i ∈ Icc (h + 1) (p - 1), ((m * p + i : ℕ) : ℚ) =
      ∏ i ∈ Icc 1 h, ((m * p + (p - i) : ℕ) : ℚ) := by
    refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨p - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj; congr 1; omega
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_Icc.mp hi
  have hsub : ((p - i : ℕ) : ℚ) = (p : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
  push_cast
  rw [hsub]
  ring

lemma factorial_mul_eq {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (m * p).factorial = p ^ m * m.factorial * ∏ j ∈ range m, Fblock p j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ((m + 1) * p).factorial = (m * p).factorial * ∏ i ∈ Icc 1 p, (m * p + i) := by
      have hgen : ∀ a k : ℕ, (a + k).factorial = a.factorial * ∏ i ∈ Icc 1 k, (a + i) := by
        intro a k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ, ihk]
          have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp)]
          ring
      simpa [Nat.add_mul] using hgen (m * p) p
    have hIcc : ∏ i ∈ Icc 1 p, (m * p + i) = ((m + 1) * p) * Fblock p m := by
      have hs : Icc 1 p = insert p (Ico 1 p) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hs, Finset.prod_insert (by simp), Fblock]
      have : m * p + p = (m + 1) * p := by ring
      rw [this]
    rw [hsplit, hIcc, ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

lemma choose_mul_Fblock {p : ℕ} (hp : 0 < p) (B D : ℕ) :
    ((B + D) * p).choose (B * p) * (∏ j ∈ range B, Fblock p j) =
      (B + D).choose B * (∏ j ∈ range B, Fblock p (D + j)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show B * p ≤ (B + D) * p by nlinarith)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show B ≤ B + D by omega)
  have hs1 : (B + D) * p - B * p = D * p := by
    rw [Nat.add_mul, Nat.add_sub_cancel_left]
  have hs2 : B + D - B = D := Nat.add_sub_cancel_left B D
  rw [hs1] at h1; rw [hs2] at h2
  have hprod_split : ∏ j ∈ range (B + D), Fblock p j =
      (∏ j ∈ range D, Fblock p j) * (∏ j ∈ range B, Fblock p (D + j)) := by
    have hs : range (B + D) = range D ∪ Ico D (B + D) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (range D) (Ico D (B + D)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hs, Finset.prod_union hd]
    congr 1
    refine Finset.prod_bij (fun j _ => j - D) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨D + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
  have hpos : 0 < p ^ (B + D) * B.factorial * D.factorial * (∏ j ∈ range D, Fblock p j) := by
    have hFp : 0 < ∏ j ∈ range D, Fblock p j :=
      Finset.prod_pos (fun j _ => Finset.prod_pos (fun i hi => by
        have := (Finset.mem_Ico.mp hi).1; omega))
    positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hlhs : p ^ (B + D) * B.factorial * D.factorial * (∏ j ∈ range D, Fblock p j) *
      (((B + D) * p).choose (B * p) * ∏ j ∈ range B, Fblock p j) =
      ((B + D) * p).choose (B * p) * (B * p).factorial * (D * p).factorial := by
    rw [factorial_mul_eq hp B, factorial_mul_eq hp D, pow_add]; ring
  have hrhs : p ^ (B + D) * B.factorial * D.factorial * (∏ j ∈ range D, Fblock p j) *
      ((B + D).choose B * ∏ j ∈ range B, Fblock p (D + j)) =
      ((B + D) * p).factorial := by
    rw [factorial_mul_eq hp (B + D), hprod_split, ← h2]; ring
  rw [hlhs, hrhs, h1]

/-- Main Kazandzidis F-product congruence:
`p^(3 + v_p(B) + v_p(D) + v_p(B+D)) ∣ ∏_{j<B} F(D+j) - ∏_{j<B} F(j)`. -/
lemma Fblock_prod_congr {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (B D : ℕ) (hB : 0 < B) (hD : 0 < D) :
    ((p : ℤ) ^ (3 + padicValNat p B + padicValNat p D + padicValNat p (B + D))) ∣
      ((∏ j ∈ range B, Fblock p (D + j) : ℕ) : ℤ) - ((∏ j ∈ range B, Fblock p j : ℕ) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set M := 3 + padicValNat p B + padicValNat p D + padicValNat p (B + D)
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  set P0 : ℕ := ∏ j ∈ range B, Fblock p j
  set P1 : ℕ := ∏ j ∈ range B, Fblock p (D + j)
  set F0 : ℕ := Fblock p 0
  have hF0_pos : 0 < F0 := Finset.prod_pos (fun i hi => by have := (Finset.mem_Ico.mp hi).1; omega)
  have hF0_cop : Nat.Coprime p F0 := Fblock_coprime hp 0
  have hP0_pos : 0 < P0 := Finset.prod_pos (fun j _ =>
    Finset.prod_pos (fun i hi => by have := (Finset.mem_Ico.mp hi).1; omega))
  have hP0_cop : Nat.Coprime p P0 := nat_coprime_prod_right (fun j _ => Fblock_coprime hp j)
  -- Express P1 / F0^B and P0 / F0^B as products of (1 + u_{j,i}) where p^2 ∣ u_{j,i}!
  have hF0_pair : (F0 : ℚ) = ∏ i ∈ Icc 1 h, ((i * (p - i) : ℕ) : ℚ) := by
    simpa [F0, h] using Fblock_pair hp hp5 0
  have hratio : ∀ m : ℕ, (Fblock p m : ℚ) / (F0 : ℚ) =
      ∏ i ∈ Icc 1 h, (1 + ((m * (m + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2 / ((i * (p - i) : ℕ) : ℚ)) := by
    intro m
    rw [Fblock_pair hp hp5 m, hF0_pair, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_Icc.mp hi
    have hne : ((i * (p - i) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < i * (p - i) := Nat.mul_pos (by omega) (by omega)
      positivity
    field_simp
  let u : ℕ → ℕ × ℕ → ℚ := fun shift ji =>
    (((shift + ji.1) * (shift + ji.1 + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2 / ((ji.2 * (p - ji.2) : ℕ) : ℚ)
  let S_idx : Finset (ℕ × ℕ) := range B ×ˢ Icc 1 h
  have hu_p2 : ∀ shift, ∀ ji ∈ S_idx, pDvdRat p 2 (u shift ji) := by
    intro shift ji hji
    have hi' := Finset.mem_Icc.mp (Finset.mem_product.mp hji).2
    have hpos : 0 < ji.2 * (p - ji.2) := Nat.mul_pos (by omega) (by omega)
    have hcop : Nat.Coprime p (ji.2 * (p - ji.2)) :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).mul_right
        ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    exact ⟨((shift + ji.1) * (shift + ji.1 + 1) : ℕ), ji.2 * (p - ji.2), hpos, hcop, by
      simp only [u]; push_cast; ring⟩
  have hP1_eq : (P1 : ℚ) / ((F0 : ℚ) ^ B) = ∏ ji ∈ S_idx, (1 + u D ji) := by
    simp only [P1, S_idx, Finset.prod_product, Nat.cast_prod]
    rw [show (F0 : ℚ) ^ B = ∏ _j ∈ range B, (F0 : ℚ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => hratio (D + j))
  have hP0_eq : (P0 : ℚ) / ((F0 : ℚ) ^ B) = ∏ ji ∈ S_idx, (1 + u 0 ji) := by
    simp only [P0, S_idx, Finset.prod_product, Nat.cast_prod]
    rw [show (F0 : ℚ) ^ B = ∏ _j ∈ range B, (F0 : ℚ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => by simpa [u] using hratio j)
  -- Apply truncLog_prod to both products!
  obtain ⟨hQ1_2, hQ1_log⟩ := truncLog_prod S_idx (M := M) hp hp5 (u D) (hu_p2 D)
  obtain ⟨hQ0_2, hQ0_log⟩ := truncLog_prod S_idx (M := M) hp hp5 (u 0) (hu_p2 0)
  -- Show ∑ truncLog M (u D ji) - ∑ truncLog M (u 0 ji) has pDvdRat p M!
  have hlog_diff : pDvdRat p M (∑ ji ∈ S_idx, truncLog M (u D ji) - ∑ ji ∈ S_idx, truncLog M (u 0 ji)) := by
    have hrew : (∑ ji ∈ S_idx, truncLog M (u D ji)) - (∑ ji ∈ S_idx, truncLog M (u 0 ji)) =
        ∑ k ∈ Icc 1 M, ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k) / (k : ℚ)) *
          (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) *
          (∑ j ∈ range B, (((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                            ((j : ℤ) * ((j : ℤ) + 1)) ^ k : ℤ) : ℚ)) := by
      simp only [truncLog, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      conv_lhs => simp only [S_idx, Finset.sum_product, u, mul_pow, div_pow, ← pow_mul]
      have hcomm : ∑ j ∈ range B, ∑ i ∈ Icc 1 h,
          ((-1 : ℚ) ^ (k - 1) * ((((D + j) * (D + j + 1) : ℕ) : ℚ) ^ k * (p : ℚ) ^ (2 * k) /
            ((i * (p - i) : ℕ) : ℚ) ^ k) / (k : ℚ) -
           (-1 : ℚ) ^ (k - 1) * ((((0 + j) * (0 + j + 1) : ℕ) : ℚ) ^ k * (p : ℚ) ^ (2 * k) /
            ((i * (p - i) : ℕ) : ℚ) ^ k) / (k : ℚ)) =
          ∑ j ∈ range B, ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k) / (k : ℚ)) *
            (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) *
            (((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
              ((j : ℤ) * ((j : ℤ) + 1)) ^ k : ℤ) : ℚ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        push_cast
        rw [inv_pow]
        ring
      rw [hcomm, ← Finset.mul_sum]
    rw [hrew]
    refine pDvdRat_sum (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hV : (p : ℤ) ^ (padicValNat p B + padicValNat p D + padicValNat p (B + D)) ∣
        ((B * D * (B + D) : ℕ) : ℤ) := by
      have h1 : p ^ padicValNat p B ∣ B := pow_padicValNat_dvd
      have h2 : p ^ padicValNat p D ∣ D := pow_padicValNat_dvd
      have h3 : p ^ padicValNat p (B + D) ∣ B + D := pow_padicValNat_dvd
      have hmul : p ^ (padicValNat p B + padicValNat p D + padicValNat p (B + D)) ∣ B * D * (B + D) := by
        rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
      exact_mod_cast hmul
    have hSk_dvd : (p : ℤ) ^ (padicValNat p B + padicValNat p D + padicValNat p (B + D)) ∣
        ((2 * k + 1).factorial : ℤ) *
          ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                          ((j : ℤ) * ((j : ℤ) + 1)) ^ k) :=
      hV.trans (power_sum_dvd k B D)
    set V := padicValNat p B + padicValNat p D + padicValNat p (B + D)
    have hinv_sum_0 : pDvdRat p 0 (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) := by
      refine pDvdRat_sum (fun i hi => ?_)
      have hi' := Finset.mem_Icc.mp hi
      have hpos : 0 < i * (p - i) := Nat.mul_pos (by omega) (by omega)
      have hcop : Nat.Coprime p (i * (p - i)) :=
        ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).mul_right
          ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
      simpa using pDvdRat_pow (pDvdRat_inv_nat hpos hcop) k
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hinv1 := half_sum_inv_p_dvd hp hp5
      have hS1_eq : ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ 1 -
          ((j : ℤ) * ((j : ℤ) + 1)) ^ 1) = ((B * D * (B + D) : ℕ) : ℤ) := by
        have h1 : ∀ B' : ℕ, ∑ j ∈ range B', ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ 1 -
            ((j : ℤ) * ((j : ℤ) + 1)) ^ 1) = ((B' * D * (B' + D) : ℕ) : ℤ) := by
          intro B'
          induction B' with
          | zero => simp
          | succ B' ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        exact h1 B
      have hS1_p : pDvdRat p V (∑ j ∈ range B, (((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ 1 -
          ((j : ℤ) * ((j : ℤ) + 1)) ^ 1 : ℤ) : ℚ)) := by
        rw [← Int.cast_sum, hS1_eq]
        exact pDvdRat_of_int _ hV
      have hp2 : pDvdRat p 2 ((-1 : ℚ) ^ (1 - 1) * (p : ℚ) ^ (2 * 1) / ((1 : ℕ) : ℚ)) := by
        refine ⟨1, 1, Nat.one_pos, Nat.coprime_one_right p, ?_⟩; norm_num
      have hinv1' : pDvdRat p 1 (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ 1) := by
        simpa only [pow_one] using hinv1
      have hprod := pDvdRat_mul (pDvdRat_mul hp2 hinv1') hS1_p
      exact pDvdRat_mono (by omega : M ≤ 2 + 1 + V) hprod
    · have hk2 : 2 ≤ k := by omega
      have hSk_q : pDvdRat p V ((((2 * k + 1).factorial : ℤ) *
          ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                          ((j : ℤ) * ((j : ℤ) + 1)) ^ k) : ℤ) : ℚ) :=
        pDvdRat_of_int _ hSk_dvd
      have hp2k : pDvdRat p (2 * k) ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) := by
        refine ⟨(-1 : ℤ) ^ (k - 1), 1, Nat.one_pos, Nat.coprime_one_right p, ?_⟩
        push_cast; ring
      have hnum := pDvdRat_mul (pDvdRat_mul hp2k hinv_sum_0) hSk_q
      have hvp_k : 4 * padicValNat p k ≤ k - 1 := four_mul_padicValNat_le hp hp5 hk1
      have hvp_fac : 4 * padicValNat p (2 * k + 1).factorial ≤ 2 * k + 1 :=
        four_mul_padicValNat_factorial_le hp hp5
      have hvp_prod : padicValNat p (k * (2 * k + 1).factorial) =
          padicValNat p k + padicValNat p (2 * k + 1).factorial :=
        padicValNat.mul (by omega) (Nat.factorial_ne_zero _)
      have hbound : 3 + padicValNat p (k * (2 * k + 1).factorial) ≤ 2 * k := by omega
      have hdiv := pDvdRat_div_nat hp (Nat.mul_pos (by omega) (Nat.factorial_pos _))
        le_rfl (by omega : padicValNat p (k * (2 * k + 1).factorial) ≤ 2 * k + 0 + V) hnum
      have hrew_k : ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k) / (k : ℚ)) *
          (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) *
          (∑ j ∈ range B, (((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                            ((j : ℤ) * ((j : ℤ) + 1)) ^ k : ℤ) : ℚ)) =
          ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k) *
            (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) *
            ((((2 * k + 1).factorial : ℤ) *
              ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                              ((j : ℤ) * ((j : ℤ) + 1)) ^ k) : ℤ) : ℚ)) /
            ((k * (2 * k + 1).factorial : ℕ) : ℚ) := by
        rw [← Int.cast_sum]
        have hfacne : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
        have hkne : (k : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [hrew_k]
      exact pDvdRat_mono (by omega : M ≤ 2 * k + 0 + V - padicValNat p (k * (2 * k + 1).factorial)) hdiv
  -- Combine: truncLog M (P1/F0^B - 1) - truncLog M (P0/F0^B - 1) has pDvdRat p M!
  set q1 : ℚ := (P1 : ℚ) / ((F0 : ℚ) ^ B) - 1
  set q0 : ℚ := (P0 : ℚ) / ((F0 : ℚ) ^ B) - 1
  rw [← hP1_eq] at hQ1_2 hQ1_log
  rw [← hP0_eq] at hQ0_2 hQ0_log
  have hlog_q : pDvdRat p M (truncLog M q1 - truncLog M q0) := by
    have h1 := pDvdRat_add (pDvdRat_sub hQ1_log hQ0_log) hlog_diff
    convert h1 using 1
    ring
  -- Define w = (P1 - P0) / P0 so 1 + q1 = (1 + q0) * (1 + w)
  set w : ℚ := ((P1 : ℚ) - (P0 : ℚ)) / (P0 : ℚ)
  have h1q1 : 1 + q1 = (1 + q0) * (1 + w) := by
    have hP0ne : (P0 : ℚ) ≠ 0 := by positivity
    have hF0ne : (F0 : ℚ) ^ B ≠ 0 := pow_ne_zero B (by positivity)
    simp only [q1, q0, w]; field_simp; ring
  have hq1_eq : q1 = q0 + w + q0 * w := by linarith
  have hw2 : pDvdRat p 2 w := by
    have hq10 : pDvdRat p 2 (q1 - q0) := pDvdRat_sub hQ1_2 hQ0_2
    have hF0B : pDvdRat p 0 (((F0 : ℚ) ^ B) / (P0 : ℚ)) := by
      refine ⟨(F0 : ℤ) ^ B, P0, hP0_pos, hP0_cop, ?_⟩; push_cast; ring
    have hw_eq : w = (q1 - q0) * (((F0 : ℚ) ^ B) / (P0 : ℚ)) := by
      have hP0ne : (P0 : ℚ) ≠ 0 := by positivity
      have hF0ne : (F0 : ℚ) ^ B ≠ 0 := pow_ne_zero B (by positivity)
      simp only [q1, q0, w]; field_simp; ring
    rw [hw_eq]
    simpa using pDvdRat_mul hq10 hF0B
  have hmul_log := truncLog_mul (M := M) hp hp5 hQ0_2 hw2
  rw [← hq1_eq] at hmul_log
  have hlog_w : pDvdRat p M (truncLog M w) := by
    have h := pDvdRat_sub hlog_q hmul_log
    convert h using 1
    ring
  have hwM : pDvdRat p M w := truncLog_inj hp hp5 hw2 hlog_w
  -- Multiply by P0 to get pDvdRat p M ((P1 - P0 : ℤ) : ℚ)!
  have hdiff_q : pDvdRat p M ((((P1 : ℤ) - (P0 : ℤ) : ℤ) : ℚ)) := by
    have hP0_0 : pDvdRat p 0 (P0 : ℚ) := pDvdRat_of_int_zero p (P0 : ℤ)
    have hmul := pDvdRat_mul hwM hP0_0
    have hP0ne : (P0 : ℚ) ≠ 0 := by positivity
    have heq : w * (P0 : ℚ) = (((P1 : ℤ) - (P0 : ℤ) : ℤ) : ℚ) := by
      simp only [w]; push_cast; field_simp
    rw [heq] at hmul
    simpa using hmul
  exact int_dvd_of_pDvdRat hdiff_q

/-- Kazandzidis congruence with extra `p`-adic factor from `C(B+D, B)`:
`p^(3 + v_p(B) + v_p(D) + v_p(B+D) + v_p(C(B+D, B))) ∣ C((B+D)p, Bp) - C(B+D, B)` (in `ℤ`). -/
lemma kazandzidis_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (B D : ℕ) (hB : 0 < B) (hD : 0 < D) :
    ((p : ℤ) ^ (3 + padicValNat p B + padicValNat p D + padicValNat p (B + D) +
        padicValNat p ((B + D).choose B))) ∣
      (((B + D) * p).choose (B * p) : ℤ) - ((B + D).choose B : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set E := 3 + padicValNat p B + padicValNat p D + padicValNat p (B + D)
  set V := padicValNat p ((B + D).choose B)
  set P0 : ℕ := ∏ j ∈ range B, Fblock p j
  set P1 : ℕ := ∏ j ∈ range B, Fblock p (D + j)
  have hrel : (((B + D) * p).choose (B * p) : ℤ) * (P0 : ℤ) = ((B + D).choose B : ℤ) * (P1 : ℤ) := by
    exact_mod_cast choose_mul_Fblock hp.pos B D
  have hsub : ((((B + D) * p).choose (B * p) : ℤ) - ((B + D).choose B : ℤ)) * (P0 : ℤ) =
      ((B + D).choose B : ℤ) * ((P1 : ℤ) - (P0 : ℤ)) := by linarith
  have hP0_cop : Nat.Coprime p P0 := nat_coprime_prod_right (fun j _ => Fblock_coprime hp j)
  have hd1 : (p : ℤ) ^ E ∣ (P1 : ℤ) - (P0 : ℤ) := Fblock_prod_congr hp hp5 B D hB hD
  have hd2 : (p : ℤ) ^ V ∣ ((B + D).choose B : ℤ) := by
    exact_mod_cast pow_padicValNat_dvd (p := p) (n := (B + D).choose B)
  have hmul : (p : ℤ) ^ (E + V) ∣ (P0 : ℤ) * ((((B + D) * p).choose (B * p) : ℤ) - ((B + D).choose B : ℤ)) := by
    rw [mul_comm, hsub, pow_add, mul_comm ((p : ℤ) ^ E)]
    exact mul_dvd_mul hd2 hd1
  have hcopZ : IsCoprime ((p : ℤ) ^ (E + V)) (P0 : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hP0_cop).pow_left
  exact hcopZ.dvd_of_dvd_mul_left hmul

/-- Part 3 helper: `p^(v_p(A) - v_p(B)) ∣ C(A, B)` whenever `0 < B ≤ A` and `v_p(B) ≤ v_p(A)`. -/
lemma padicValNat_choose_ge {p A B : ℕ} (hp : p.Prime) (hB : 0 < B) (hBA : B ≤ A) :
    padicValNat p A - padicValNat p B ≤ padicValNat p (A.choose B) := by
  have : Fact p.Prime := ⟨hp⟩
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  have hch_pos : 0 < A.choose B := Nat.choose_pos hBA
  have hmul : B * A.choose B = A * (A - 1).choose (B - 1) := by
    have := Nat.add_one_mul_choose_eq (A - 1) (B - 1)
    rw [Nat.sub_add_cancel hA, Nat.sub_add_cancel hB] at this
    linarith
  have hv := congrArg (padicValNat p) hmul
  have hprev_pos : 0 < (A - 1).choose (B - 1) := Nat.choose_pos (by omega)
  rw [padicValNat.mul (by omega) (by omega), padicValNat.mul (by omega) (by omega)] at hv
  omega


end OeisA363986Part23
end
end

namespace OMA.S_oeis_a363984
open Whipple

lemma choose_mass_identity (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (k:ℤ) * Ring.choose x k = x * Ring.choose (x-1) (k-1) := by
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose x (show 1 ≤ k from hk)

lemma E_mass_identity (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (k:ℤ) * E x k = -x * P (-x) (k-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := choose_mass_identity x (Nat.succ_pos n)
  simp only [Nat.add_one_sub_one] at h ⊢
  rw [P, show -x+(n:ℤ) = -(x-n) by ring, Ring.choose_neg]
  simp only [show x-(n:ℤ)+n-1=x-1 by ring, E, pow_succ]
  change _ = -x * (((Int.negOnePow n : ℤˣ) : ℤ) * _)
  rw [Int.coe_negOnePow_natCast]
  linear_combination -((-1:ℤ)^n)*h

lemma P_step (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (k:ℤ) * (P x k - P x (k-1)) = x * P x (k-1) := by
  have h := choose_mass_identity (x+k) hk
  have hc : ((k-1:ℕ):ℤ) = k-1 := by omega
  simp only [P, hc, ← add_sub_assoc]
  linear_combination h

lemma E_mass {p d k : ℕ} {x : ℤ} (hp : p.Prime)
    (hk : 0 < k) (hx : (p:ℤ)^d ∣ x) :
    (p:ℤ)^(d-padicValNat p k) ∣ E x k := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hz : E x k = 0
  · simp [hz]
  have hd : (p:ℤ)^d ∣ (k:ℤ)* E x k := by
    rw [E_mass_identity x hk, neg_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hx _)
  have hk' : (k:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hv := ((padicValInt_dvd_iff _ _).mp hd).resolve_left (mul_ne_zero hk' hz)
  rw [padicValInt.mul hk' hz, padicValInt.of_nat] at hv
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

end OMA.S_oeis_a363984


namespace OMA.S_oeis_a363984
open OeisA363986Part23 Whipple

def Rel (p e : ℕ) (big small : ℚ) : Prop :=
  ∃ q : ℚ, pDvdRat p e q ∧ big = small * (1 + q)

lemma Rel.refl (p e : ℕ) (a : ℚ) : Rel p e a a := ⟨0, pDvdRat_zero .., by ring⟩

lemma Rel.smul {p e : ℕ} {a b : ℚ} (h : Rel p e a b) (c : ℚ) :
    Rel p e (c*a) (c*b) := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q,hq,by ring⟩

lemma Rel.mul {p e : ℕ} {a b c d : ℚ} (h : Rel p e a b) (g : Rel p e c d) :
    Rel p e (a*c) (b*d) := by
  obtain ⟨q,hq,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨q+v+q*v, pDvdRat_add (pDvdRat_add hq hv)
    (pDvdRat_mono (by omega) (pDvdRat_mul hq hv)), by ring⟩

lemma Rel.diff {p e v : ℕ} {a b : ℚ} (h : Rel p e a b) (hb : pDvdRat p v b) :
    pDvdRat p (v+e) (a-b) := by
  obtain ⟨q,hq,rfl⟩ := h
  convert pDvdRat_mul hb hq using 1 <;> ring

lemma choose_rel {p n k A B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : p^B ∣ n) (hk : p^B ∣ k) (h : p^A ∣ n ∨ p^A ∣ k ∨ p^A ∣ n-k) :
    Rel p (3+A+2*B) (((n*p).choose (k*p) : ℕ) : ℚ) (n.choose k : ℚ) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hk0 : k=0
  · subst k; simpa using Rel.refl p (3+A+2*B) 1
  by_cases heq : k=n
  · subst k; simpa using Rel.refl p (3+A+2*B) 1
  by_cases hlt : n<k
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right hlt hp.pos)]
    exact Rel.refl .. 
  have hD : 0 < n-k := by omega
  have hn0 : n ≠ 0 := by omega
  have hval : 3+A+2*B ≤ 3+padicValNat p k+padicValNat p (n-k)+padicValNat p n := by
    have := (padicValNat_dvd_iff_le hn0).mp hn
    have := (padicValNat_dvd_iff_le hk0).mp hk
    have := (padicValNat_dvd_iff_le hD.ne').mp (Nat.dvd_sub hn hk)
    rcases h with h|h|h
    · have := (padicValNat_dvd_iff_le hn0).mp h; omega
    · have := (padicValNat_dvd_iff_le hk0).mp h; omega
    · have := (padicValNat_dvd_iff_le hD.ne').mp h; omega
  have hd := kazandzidis_pow hp hp5 k (n-k) (by omega) hD
  rw [show k+(n-k)=n by omega] at hd
  let d := n.choose k
  have hd0 : 0 < d := Nat.choose_pos (by omega)
  let z : ℤ := ((n*p).choose (k*p):ℤ) - d
  let e := 3+A+2*B
  have hm : (p:ℤ)^(e+padicValNat p d) ∣ z :=
    (pow_dvd_pow _ (Nat.add_le_add_right hval _)).trans hd
  refine ⟨(z:ℚ)/d, ?_, ?_⟩
  · have hh := pDvdRat_div_nat hp hd0 (le_refl (padicValNat p d))
        (Nat.le_add_left (padicValNat p d) e) (pDvdRat_of_int z hm)
    simpa [e] using hh
  · change _ = (d:ℚ)*(1+(z:ℚ)/d)
    have hdq : (d:ℚ) ≠ 0 := by positivity
    simp only [z, Int.cast_sub, Int.cast_natCast]
    field_simp
    ring

lemma neg_choose_clear (n k : ℕ) (hn : 0<n) :
    ((n+k:ℕ):ℤ) * Ring.choose (-(n:ℤ)) k =
    (-1:ℤ)^k * n * ((n+k).choose k : ℤ) := by
  rw [Ring.choose_neg]
  have h := Nat.choose_mul_succ_eq (n+k-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n+k), show n+k-k=n by omega] at h
  rw [show (n:ℤ)+k-1 = ↑(n+k-1:ℕ) by omega, Ring.choose_natCast]
  change _ * (((Int.negOnePow k : ℤˣ):ℤ) * _) = _
  rw [Int.coe_negOnePow_natCast]
  have h' := congrArg (fun a : ℕ => (a:ℤ)) h
  push_cast at h' ⊢
  linear_combination ((-1:ℤ)^k)*h'

lemma neg_choose_rat (n k : ℕ) (hn : 0<n) :
    ((Ring.choose (-(n:ℤ)) k : ℤ):ℚ) =
    ((-1:ℚ)^k * n / (n+k)) * ((n+k).choose k : ℚ) := by
  have h := congrArg (fun a : ℤ => (a:ℚ)) (neg_choose_clear n k hn)
  push_cast at h
  field_simp
  linarith

lemma choose_signed_rel {p k A B : ℕ} (z : ℤ) (hp : p.Prime) (hp5 : 5≤p)
    (hz : (p:ℤ)^B ∣ z) (hk : p^B ∣ k)
    (hh : (p:ℤ)^A ∣ z ∨ (p:ℤ)^A ∣ (k:ℤ) ∨ (p:ℤ)^A ∣ z-k) :
    Rel p (3+A+2*B) ((Ring.choose (z*p) (k*p):ℤ):ℚ) ((Ring.choose z k:ℤ):ℚ) := by
  by_cases hpos : 0 ≤ z
  · lift z to ℕ using hpos with n
    simp only [← Nat.cast_mul, Ring.choose_natCast, Int.cast_natCast]
    apply choose_rel hp hp5 (by exact_mod_cast hz) hk
    rcases hh with h|h|h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · apply Or.inr; apply Or.inr
      by_cases hn : k ≤ n
      · exact_mod_cast (show (p:ℤ)^A ∣ ((n-k:ℕ):ℤ) by simpa [Nat.cast_sub hn] using h)
      · simp [Nat.sub_eq_zero_of_le (by omega : n≤k)]
  · let n := z.natAbs
    have hnz : z = -(n:ℤ) := by dsimp [n]; omega
    have hn : 0 < n := by omega
    rw [hnz] at hz hh ⊢
    have hnB : p^B ∣ n := by
      exact_mod_cast (show (p:ℤ)^B ∣ (n:ℤ) from dvd_neg.mp hz)
    have hv : p^A ∣ n+k ∨ p^A ∣ k ∨ p^A ∣ n+k-k := by
      rcases hh with h|h|h
      · right; right; rw [Nat.add_sub_cancel]; exact_mod_cast (show (p:ℤ)^A ∣ (n:ℤ) from dvd_neg.mp h)
      · right; left; exact_mod_cast h
      · left
        exact_mod_cast (dvd_neg.mp (show (p:ℤ)^A ∣ -((n:ℤ)+k) by convert h using 1 <;> ring))
    have sc := choose_rel hp hp5 (dvd_add hnB hk) hk hv
    rw [show -(n:ℤ)*(p:ℤ) = -((n*p:ℕ):ℤ) by push_cast; ring,
      neg_choose_rat _ _ (Nat.mul_pos hn hp.pos), neg_choose_rat _ _ hn]
    rw [show n*p+k*p=(n+k)*p by ring]
    have hs : (-1:ℚ)^(k*p)=(-1:ℚ)^k := by
      rw [Nat.mul_comm, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
    rw [hs]
    convert sc.smul ((-1:ℚ)^k * n / (n+k)) using 2
    push_cast
    field_simp

section
variable {p k A B : ℕ} {z : ℤ}
variable (hp : p.Prime) (hp5 : 5≤p) (hz : (p:ℤ)^B ∣ z) (hk : p^B ∣ k)
variable (hh : (p:ℤ)^A ∣ z ∨ (p:ℤ)^A ∣ (k:ℤ))

include hp hp5 hz hk hh in
lemma E_rel : Rel p (3+A+2*B) ((E (z*p) (k*p):ℤ):ℚ) ((E z k:ℤ):ℚ) := by
  have hc := choose_signed_rel z hp hp5 hz hk (hh.imp_right Or.inl)
  simp only [E, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Nat.mul_comm k p, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow, Nat.mul_comm p k]
  exact hc.smul _

include hp hp5 hz hk hh in
lemma P_rel : Rel p (3+A+2*B) ((P (z*p) (k*p):ℤ):ℚ) ((P z k:ℤ):ℚ) := by
  have hk' : (p:ℤ)^B ∣ (k:ℤ) := by exact_mod_cast hk
  unfold P
  rw [Nat.cast_mul, ← add_mul]
  apply choose_signed_rel _ hp hp5 (dvd_add hz hk') hk
  rcases hh with h|h
  · right; right; simpa using h
  · exact Or.inr (Or.inl h)

include hp hp5 hz hk hh in
lemma P_prev_rel (hzn : z ≠ 0) (hk0 : 0<k) :
    Rel p (3+A+2*B) ((P (z*p) (k*p-1):ℤ):ℚ) ((P z (k-1):ℤ):ℚ) := by
  have rel := E_rel hp hp5 (dvd_neg.mpr hz) hk (hh.imp_left dvd_neg.mpr)
  have id (x : ℤ) (i : ℕ) (hx : x ≠ 0) (hi : 0 < i) :
      ((P x (i-1):ℤ):ℚ) = (i / (x:ℚ)) * ((E (-x) i : ℤ) : ℚ) := by
    have h := congrArg (fun a : ℤ => (a:ℚ)) (E_mass_identity (-x) hi)
    simp only [neg_neg, Int.cast_mul, Int.cast_natCast] at h
    field_simp
    linarith
  rw [id _ _ (mul_ne_zero hzn (by exact_mod_cast hp.ne_zero)) (Nat.mul_pos hk0 hp.pos),
    id _ _ hzn hk0, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← neg_mul]
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simpa [mul_div_mul_right _ _ hpq] using rel.smul ((k:ℚ)/z)
end

end OMA.S_oeis_a363984

noncomputable section
section

namespace A363990LocalVariation
/-- An index interior to a p^t-block can absorb at most t-1 powers of p. -/
theorem cancel_from_interior {p r t i : ℕ} {z : ℤ} (hp : p.Prime) (hi : i ≠ 0)
    (htr : t ≤ r) (hnot : ¬ p^t ∣ i) (h : (p : ℤ)^r ∣ (i : ℤ)*z) :
    (p : ℤ)^(r-t+1) ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : z.natAbs ≠ 0 := by simpa using hz
  have hnat : p^r ∣ i * z.natAbs := by
    rw [← Int.natAbs_natCast i, ← Int.natAbs_mul, ← Int.natCast_dvd, Nat.cast_pow]
    exact h
  have hs := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hi hz')).mp hnat
  rw [Nat.factorization_mul hi hz', Finsupp.add_apply] at hs
  have hit : i.factorization p < t :=
    lt_of_not_ge (fun he => hnot ((hp.pow_dvd_iff_le_factorization hi).mpr he))
  rw [← Nat.cast_pow, Int.natCast_dvd]
  exact (hp.pow_dvd_iff_le_factorization hz').mpr (by omega)

theorem interior_not_dvd {m L i : ℕ} (_hm : 0 < m)
    (hl : L*m < i) (hu : i < (L+1)*m) : ¬m ∣ i := by
  rintro ⟨k, rfl⟩
  rw [Nat.mul_comm m k] at hl hu
  have hkl := Nat.lt_of_mul_lt_mul_right hl
  have hku := Nat.lt_of_mul_lt_mul_right hu
  omega

theorem block_constant {m modulus L i j : ℕ} (f : ℕ → ℤ)
    (hi0 : L*m < i) (hi1 : i < (L+1)*m) (hj0 : L*m < j) (hj1 : j < (L+1)*m)
    (hstep : ∀ x, L*m < x → x < (L+1)*m → f x ≡ f (x+1) [ZMOD (modulus : ℤ)]) :
    f i ≡ f j [ZMOD (modulus : ℤ)] := by
  have forward (u v : ℕ) (hu : L*m < u) (hv : v < (L+1)*m) (huv : u ≤ v) :
      f u ≡ f v [ZMOD (modulus : ℤ)] := by
    induction v, huv using Nat.le_induction with
    | base => exact Int.ModEq.refl _
    | succ n hn ih =>
      exact (ih (by omega)).trans (hstep n (by omega) (by omega))
  by_cases h : i ≤ j
  · exact forward i j hi0 hj1 h
  · exact (forward j i hj0 hi1 (by omega)).symm

theorem block_constant_of_scaled_step {p r t L i j : ℕ} (hp : p.Prime) (htr : t ≤ r)
    (f : ℕ → ℤ) {a : ℤ} (ha : (p : ℤ)^r ∣ a)
    (hstep : ∀ x : ℕ, 0 < x → (x : ℤ)*(f (x+1)-f x) = a*f x)
    (hi0 : L*p^t < i) (hi1 : i < (L+1)*p^t)
    (hj0 : L*p^t < j) (hj1 : j < (L+1)*p^t) :
    f i ≡ f j [ZMOD (p : ℤ)^(r-t+1)] := by
  rw [← Nat.cast_pow]
  apply block_constant f hi0 hi1 hj0 hj1
  intro x hx0 hx1
  have hx : 0 < x := (Nat.zero_le _).trans_lt hx0
  have hnot := interior_not_dvd (pow_pos hp.pos t) hx0 hx1
  have h : (p : ℤ)^r ∣ (x : ℤ)*(f (x+1)-f x) := by
    rw [hstep x hx]
    exact dvd_mul_of_dvd_left ha (f x)
  rw [Int.modEq_iff_dvd, Nat.cast_pow]
  exact cancel_from_interior hp hx.ne' htr hnot h

/-- Reflection of an open interval whose endpoints are consecutive multiples of m. -/
theorem reflect_block {m L h i j : ℕ}
    (hdvd : m ∣ h) (hi : i < h) (hj : j < h)
    (hi0 : L*m < i) (hi1 : i < (L+1)*m)
    (hj0 : L*m < j) (hj1 : j < (L+1)*m) :
    ∃ L', L'*m < h-i ∧ h-i < (L'+1)*m ∧
      L'*m < h-j ∧ h-j < (L'+1)*m := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hL : L < Q := Nat.lt_of_mul_lt_mul_right
    (by rw [← Nat.mul_comm m Q, ← hQ]; exact hi0.trans hi)
  let L' := Q-(L+1)
  have h1 : L'+(L+1)=Q := Nat.sub_add_cancel hL
  have h2 : (L'+1)+L=Q := by omega
  have he1 : L'*m+(L+1)*m=h := by
    rw [← Nat.add_mul,h1,Nat.mul_comm,← hQ]
  have he2 : (L'+1)*m+L*m=h := by
    rw [← Nat.add_mul,h2,Nat.mul_comm,← hQ]
  exact ⟨L', by omega, by omega, by omega, by omega⟩
end A363990LocalVariation

end
section

namespace A363990Cancellation
open Finset

theorem map_inverse_unit {m n : ℕ} (f : ZMod m →+* ZMod n) (x : ZMod m)
    (hx : IsUnit x) : f x⁻¹=(f x)⁻¹ := by
  have hunit : IsUnit (f x) := hx.map f
  calc
    f x⁻¹ = 1*f x⁻¹ := (one_mul _).symm
    _ = ((f x)⁻¹*f x)*f x⁻¹ := by rw [ZMod.inv_mul_of_unit _ hunit]
    _ = (f x)⁻¹*(f x*f x⁻¹) := by rw [mul_assoc]
    _ = (f x)⁻¹ := by rw [← map_mul,ZMod.mul_inv_of_unit _ hx,map_one,mul_one]

theorem pow_dvd_of_projection_zero {p s t : ℕ} (hp : p.Prime) (ht : t ≤ s)
    (x : ZMod (p^s))
    (hx : ZMod.castHom (pow_dvd_pow p ht) (ZMod (p^t)) x=0) :
    (p : ZMod (p^s))^t ∣ x := by
  let : NeZero (p^s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hv : ((x.val : ℕ) : ZMod (p^t))=0 := by
    rw [← ZMod.natCast_zmod_val x] at hx
    simpa only [map_natCast] using hx
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff x.val (p^t)).mp hv
  refine ⟨(a : ZMod (p^s)),?_⟩
  calc
    x = (x.val : ZMod (p^s)) := (ZMod.natCast_zmod_val x).symm
    _ = (p : ZMod (p^s))^t*(a : ZMod (p^s)) := by rw [ha,Nat.cast_mul,Nat.cast_pow]

end A363990Cancellation

end

section

namespace A363990Cancellation
open Finset

/-- Decompose an arbitrary complete interval into adjacent equal blocks. -/
theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (M q : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (M*q), f i = ∑ L ∈ range M, ∑ i ∈ Ico (L*q) ((L+1)*q), f i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, show (M+1)*q=M*q+q by ring]
    have hd : Disjoint (range (M*q)) (Ico (M*q) (M*q+q)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
      omega
    have hu : range (M*q+q) = range (M*q) ∪ Ico (M*q) (M*q+q) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hu,Finset.sum_union hd]

/-- A blockwise constant weight of valuation s-t kills a kernel whose
complete p^t-block sums have valuation t. The multiplicity M is arbitrary. -/
theorem weighted_layer_zero {p s t M : ℕ} (hp : p.Prime) (ht : t ≤ s)
    (g b : ℕ → ZMod (p^s))
    (hkernel : ∀ L < M*p^(s-t), (p : ZMod (p^s))^t ∣
      ∑ i ∈ Ico (L*p^t) ((L+1)*p^t), b i)
    (hweight : ∀ L < M*p^(s-t), ∃ c : ZMod (p^s),
      (p : ZMod (p^s))^(s-t) ∣ c ∧
      ∀ i ∈ Ico (L*p^t) ((L+1)*p^t), g i*b i=c*b i) :
    ∑ i ∈ range (M*p^s), g i*b i=0 := by
  have hlen : M*p^s=(M*p^(s-t))*p^t := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel ht]
  rw [hlen,sum_range_blocks]
  apply Finset.sum_eq_zero
  intro L hL
  have hL' := Finset.mem_range.mp hL
  obtain ⟨c,hc,hconst⟩ := hweight L hL'
  rw [Finset.sum_congr rfl (fun i hi => hconst i hi),← Finset.mul_sum]
  obtain ⟨a,ha⟩ := hc
  obtain ⟨d,hd⟩ := hkernel L hL'
  rw [ha,hd]
  calc
    _ = (p : ZMod (p^s))^((s-t)+t)*(a*d) := by rw [pow_add]; ring
    _ = 0 := by rw [Nat.sub_add_cancel ht,← Nat.cast_pow,ZMod.natCast_self,zero_mul]

/-- Multiscale cancellation in ZMod(p^s). W_t is any hierarchy of coarse
weights. It is sufficient that each layer difference is blockwise constant
(after multiplying by the kernel), and divisible by p^(s-t). -/
theorem multiscale_zero {p s M : ℕ} (hp : p.Prime)
    (W : ℕ → ℕ → ZMod (p^s)) (b : ℕ → ZMod (p^s))
    (hkernel : ∀ t ≤ s, ∀ L < M*p^(s-t), (p : ZMod (p^s))^t ∣
      ∑ i ∈ Ico (L*p^t) ((L+1)*p^t), b i)
    (hdiff : ∀ t < s, ∀ L < M*p^(s-t), ∃ c : ZMod (p^s),
      (p : ZMod (p^s))^(s-t) ∣ c ∧
      ∀ i ∈ Ico (L*p^t) ((L+1)*p^t),
        (W t i-W (t+1) i)*b i=c*b i)
    (htop : ∀ L < M, ∃ c : ZMod (p^s),
      ∀ i ∈ Ico (L*p^s) ((L+1)*p^s), W s i*b i=c*b i) :
    ∑ i ∈ range (M*p^s), W 0 i*b i=0 := by
  have htel (m i : ℕ) :
      (∑ t ∈ range m, (W t i-W (t+1) i))=W 0 i-W m i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  have hpoint (i : ℕ) : W 0 i*b i=W s i*b i+
      ∑ t ∈ range s, (W t i-W (t+1) i)*b i := by
    rw [← Finset.sum_mul,htel]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hpoint i),Finset.sum_add_distrib,Finset.sum_comm]
  have htop0 : ∑ i ∈ range (M*p^s), W s i*b i=0 := by
    apply weighted_layer_zero hp (le_refl s) (W s) b (hkernel s le_rfl)
    intro L hL
    simp only [Nat.sub_self,pow_zero,mul_one] at hL ⊢
    obtain ⟨c,hc⟩ := htop L hL
    exact ⟨c,one_dvd _,hc⟩
  have hmid : ∑ t ∈ range s, ∑ i ∈ range (M*p^s), (W t i-W (t+1) i)*b i=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    exact weighted_layer_zero hp (Finset.mem_range.mp ht).le
      (fun i => W t i-W (t+1) i) b (hkernel t (Finset.mem_range.mp ht).le)
      (hdiff t (Finset.mem_range.mp ht))
  rw [htop0,hmid,add_zero]

end A363990Cancellation

end

section

namespace A363990Cancellation
open Finset

theorem block_quotient {q L i : ℕ} (hq : 0 < q) (hi : L*q ≤ i ∧ i < (L+1)*q) : i/q=L := by
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr hi.2)
  · exact (Nat.le_div_iff_mul_le hq).mpr hi.1

theorem parent_quotient {p t L i : ℕ} (hp : 0 < p)
    (hi : L*p^t ≤ i ∧ i < (L+1)*p^t) : i/p^(t+1)=L/p := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,block_quotient (pow_pos hp t) hi]

theorem cast_int_pow_dvd {p s e d : ℕ} {a : ℤ}
    (h : (p : ℤ)^e ∣ a) (hd : d ≤ e) :
    (p : ZMod (p^s))^d ∣ (a : ZMod (p^s)) := by
  have hcast : (p : ZMod (p^s))^e ∣ (a : ZMod (p^s)) := by
    obtain ⟨c,hc⟩ := h
    refine ⟨(c : ZMod (p^s)),?_⟩
    rw [hc,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  exact (pow_dvd_pow (p : ZMod (p^s)) hd).trans hcast

end A363990Cancellation

end

section

namespace A361712
open Finset

noncomputable def unitRange (p L : ℕ) : Finset ℕ := (Ico 1 L).filter (fun j => ¬p∣j)

/-- Permuting units by a single unit annihilates their power sum whenever
v^e-1 is itself a unit. -/
theorem sum_units_inv_pow_zero {R : Type*} [CommRing R] [Fintype Rˣ]
    (e : ℕ) (v : Rˣ) (hv : IsUnit ((v : R)^e-1)) :
    ∑ u : Rˣ, (((u⁻¹ : Rˣ) : R)^e)=0 := by
  classical
  have h := Equiv.sum_comp (Equiv.mulLeft v) (fun u : Rˣ => (u : R)^e)
  change (∑ u : Rˣ, ((v*u : Rˣ) : R)^e)=(∑ u : Rˣ, (u : R)^e) at h
  simp only [Units.val_mul,mul_pow,← Finset.mul_sum] at h
  have hz : (∑ u : Rˣ, (u : R)^e)=0 := by
    apply hv.mul_right_eq_zero.mp
    calc
      _ = (v : R)^e*(∑ u : Rˣ,(u : R)^e)-(∑ u : Rˣ,(u : R)^e) := by ring
      _ = 0 := sub_eq_zero.mpr h
  have hi := Equiv.sum_comp (Equiv.inv Rˣ) (fun u : Rˣ => (u : R)^e)
  change (∑ u : Rˣ, (((u⁻¹ : Rˣ) : R)^e))=(∑ u : Rˣ,(u : R)^e) at hi
  exact hi.trans hz

/-- Exact natural representatives for the units modulo a prime power. -/
theorem sum_unitRange_eq_units {p h : ℕ} [NeZero (p^h)] (hp : p.Prime) (hh : 1 ≤ h) (e : ℕ) :
    (∑ j ∈ unitRange p (p^h), ((j : ZMod (p^h))^e)⁻¹)=
      ∑ u : (ZMod (p^h))ˣ, (((u⁻¹ : (ZMod (p^h))ˣ) : ZMod (p^h))^e) := by
  classical
  let : NeZero (p^h) := ⟨pow_ne_zero h hp.ne_zero⟩
  have hbase : (∑ j ∈ unitRange p (p^h), ((j : ZMod (p^h))^e)⁻¹)=
      ∑ u : (ZMod (p^h))ˣ, ((u : ZMod (p^h))^e)⁻¹ := by
    apply Finset.sum_bij (fun j hj => ZMod.unitOfCoprime j
      (((hp.coprime_iff_not_dvd).mpr (Finset.mem_filter.mp hj).2).symm.pow_right h))
    · intro _ _; exact mem_univ _
    · intro a ha b hb hab
      have hc : (a : ZMod (p^h))=(b : ZMod (p^h)) := by
        simpa only [ZMod.coe_unitOfCoprime] using congrArg Units.val hab
      have hal : a < p^h := (mem_Ico.mp (mem_filter.mp ha).1).2
      have hbl : b < p^h := (mem_Ico.mp (mem_filter.mp hb).1).2
      have hv := congrArg ZMod.val hc
      simpa only [ZMod.val_natCast_of_lt hal,ZMod.val_natCast_of_lt hbl] using hv
    · intro u _
      have hcop : Nat.Coprime (u : ZMod (p^h)).val (p^h) := by
        rw [← ZMod.isUnit_iff_coprime]
        simpa only [ZMod.natCast_zmod_val] using u.isUnit
      have hnd : ¬p ∣ (u : ZMod (p^h)).val := by
        intro hd
        have he := Nat.dvd_gcd hd (dvd_pow_self p (by omega : h ≠ 0))
        rw [hcop.gcd_eq_one] at he
        exact hp.not_dvd_one he
      have hvpos : 1 ≤ (u : ZMod (p^h)).val := by
        have : (u : ZMod (p^h)).val ≠ 0 := by intro he; exact hnd (he ▸ dvd_zero p)
        omega
      refine ⟨(u : ZMod (p^h)).val,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨hvpos,ZMod.val_lt _⟩,hnd⟩,?_⟩
      ext
      simp only [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]
    · intro j hj
      simp only [ZMod.coe_unitOfCoprime]
  rw [hbase]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Units.val_pow_eq_pow_val,ZMod.inv_coe_unit,← inv_pow,Units.val_pow_eq_pow_val]

end A361712

end
section

namespace A363983
open A363990LocalVariation

lemma half_to_block {q L i:ℕ} (hi0:L*q < 2*i) (hi1:2*i < (L+1)*q) :
 (L/2)*q < i ∧ i < (L/2+1)*q := by
 have h0:2*(L/2)≤L := by omega
 have h1:L+1≤2*(L/2+1) := by omega
 constructor
 · nlinarith [Nat.mul_le_mul_right q h0]
 · nlinarith [Nat.mul_le_mul_right q h1]

lemma choose_top_step (A x:ℕ):
 ((x+1:ℕ):ℤ)*(((x+1).choose A:ℤ)-(x.choose A:ℤ))=
 (A:ℤ)*((x+1).choose A:ℤ) := by
 by_cases h:A≤x+1
 · have hc:=Nat.choose_mul_succ_eq x A
   have hh:=congrArg (fun n:ℕ=>(n:ℤ)) hc
   push_cast [Nat.cast_sub h] at hh
   push_cast
   linear_combination -hh
 · have h1:=Nat.choose_eq_zero_of_lt (by omega:x+1 < A)
   have h0:=Nat.choose_eq_zero_of_lt (by omega:x < A)
   simp [h0,h1]

lemma choose_top_variation {p r t A L i j:ℕ} (hp:p.Prime) (htr:t≤r)
 (ha:(p:ℤ)^r∣(A:ℤ))
 (hi0:L*p^t < i) (hi1:i < (L+1)*p^t)
 (hj0:L*p^t < j) (hj1:j < (L+1)*p^t):
 (p:ℤ)^(r-t+1)∣(i.choose A:ℤ)-(j.choose A:ℤ) := by
 have forward (u v:ℕ) (hu:L*p^t < u) (hv:v < (L+1)*p^t) (huv:u≤v):
   (u.choose A:ℤ) ≡ (v.choose A:ℤ) [ZMOD (p:ℤ)^(r-t+1)] := by
  induction v,huv using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ n hn ih =>
   have hstep:(p:ℤ)^(r-t+1)∣((n+1).choose A:ℤ)-(n.choose A:ℤ) := by
    apply cancel_from_interior hp (by omega) htr
      (interior_not_dvd (pow_pos hp.pos t) (by omega) hv)
    rw [choose_top_step]
    exact dvd_mul_of_dvd_left ha _
   exact (ih (by omega)).trans (Int.modEq_iff_dvd.mpr hstep)
 apply Int.modEq_iff_dvd.mp
 by_cases h:i≤j
 · exact (forward i j hi0 hj1 h).symm
 · exact forward j i hj0 hi1 (by omega)


end A363983
end
section

namespace A363983
open Finset A363990Cancellation

noncomputable def halfCoarse (p : ℕ) (W : ℕ → ℤ) (t x : ℕ) : ℤ :=
 if t=0 then W (x/2) else W (((x/p^t)*p^t)/2+1)

lemma anchor_interior {q L : ℕ} (hq:3≤q):
 L*q  <  2*(L*q/2+1) ∧ 2*(L*q/2+1)  <  (L+1)*q := by
 have he:(L+1)*q=L*q+q := by ring
 constructor  <;> omega

lemma halfCoarse_on_block {p t L x:ℕ} (hp:0 < p) (ht:1≤t) (W:ℕ→ℤ)
 (hx:L*p^t≤x ∧ x < (L+1)*p^t):
 halfCoarse p W t x=halfCoarse p W t (L*p^t) := by
 simp only [halfCoarse,show ¬t=0 by omega,if_false,
   block_quotient (pow_pos hp t) hx,Nat.mul_div_cancel _ (pow_pos hp t)]

lemma halfCoarse_parent_on_block {p t L x:ℕ} (hp:0 < p) (W:ℕ→ℤ)
 (hx:L*p^t≤x ∧ x < (L+1)*p^t):
 halfCoarse p W (t+1) x=halfCoarse p W (t+1) (L*p^t) := by
 have hstart:L*p^t/p^(t+1)=L/p := by
  rw [pow_succ,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (pow_pos hp t)]
 simp only [halfCoarse,Nat.succ_ne_zero,if_false,parent_quotient hp hx,hstart]

theorem half_weighted_zero {p r M:ℕ} (hp:p.Prime) (hp3:3≤p) (hr:1≤r)
 (W:ℕ→ℤ) (K:ℕ→ZMod (p^r))
 (hodd:∀x,¬Even x→K x=0) (hdvd:∀x,p∣x→K x=0)
 (hvar:∀t,1≤t→t≤r→∀L i j,
   L*p^t  <  2*i→2*i  <  (L+1)*p^t→L*p^t  <  2*j→2*j  <  (L+1)*p^t→
   (p:ℤ)^(r-t+1)∣W i-W j)
 (hkernel:∀t≤r,∀L  <  M*p^(r-t),(p:ZMod (p^r))^t∣
   ∑x∈Ico (L*p^t) ((L+1)*p^t),K x):
 ∑x∈range (M*p^r),(W (x/2):ZMod (p^r))*K x=0 := by
 let C:ℕ→ℕ→ZMod (p^r):=fun t x=>(halfCoarse p W t x:ZMod (p^r))
 have hdiff:∀t  <  r,∀L  <  M*p^(r-t),∃c:ZMod (p^r),
   (p:ZMod (p^r))^(r-t)∣c ∧ ∀x∈Ico (L*p^t) ((L+1)*p^t),
   (C t x-C (t+1) x)*K x=c*K x := by
  intro t ht L hL
  by_cases ht0:t=0
  · subst t
    simp only [pow_zero,mul_one,Nat.sub_zero] at hL ⊢
    by_cases hLp:p∣L
    · refine ⟨0,dvd_zero _,?_⟩
      intro x hx
      have he:x=L := by have :=mem_Ico.mp hx;omega
      subst x
      simp [hdvd L hLp]
    · by_cases hLe:Even L
      · let a:=((L/p)*p)/2+1
        have ha:=anchor_interior (L:=L/p) hp3
        have hlo:(L/p)*p  <  L := by
          have hmod:=Nat.mod_add_div L p
          rw [Nat.mul_comm p (L/p)] at hmod
          have hne:L%p≠0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hLp
          have hh:=Nat.div_mul_le_self L p
          omega
        have hhi:L  <  (L/p+1)*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
        have hEven:2*(L/2)=L := by obtain ⟨k,hk⟩:=hLe;omega
        have hv:=hvar 1 (by omega) hr (L/p) (L/2) a
          (by simpa only [pow_one,hEven] using hlo)
          (by simpa only [pow_one,hEven] using hhi)
          (by simpa only [pow_one,a] using ha.1)
          (by simpa only [pow_one,a] using ha.2)
        have hv':(p:ℤ)^r∣W (L/2)-W a := by simpa only [show r-1+1=r by omega] using hv
        refine ⟨((W (L/2)-W a:ℤ):ZMod (p^r)),cast_int_pow_dvd hv' le_rfl,?_⟩
        intro x hx
        have he:x=L := by have :=mem_Ico.mp hx;omega
        subst x
        dsimp [C,halfCoarse,a]
        simp only [pow_one,Int.cast_sub]
      · refine ⟨0,dvd_zero _,?_⟩
        intro x hx
        have he:x=L := by have :=mem_Ico.mp hx;omega
        subst x
        simp [hodd L hLe]
  · let a:=L*p^t/2+1
    let b:=(L/p)*p^(t+1)/2+1
    have ht1:1≤t := by omega
    have hq:3≤p^t := by
      calc 3≤p:=hp3
           _≤p^t:=le_self_pow₀ (by omega:1≤p) (by omega:t≠0)
    have hqp:3≤p^(t+1) := by
      calc 3≤p:=hp3
           _≤p^(t+1):=le_self_pow₀ (by omega:1≤p) (by omega:t+1≠0)
    have ha:=anchor_interior (L:=L) hq
    have hb:=anchor_interior (L:=L/p) hqp
    have hparent0:(L/p)*p^(t+1)≤L*p^t := by
      calc _=(L/p*p)*p^t:=by rw [pow_succ];ring
           _≤L*p^t:=Nat.mul_le_mul_right _ (Nat.div_mul_le_self L p)
    have hparent1:(L+1)*p^t≤(L/p+1)*p^(t+1) := by
      calc _≤((L/p+1)*p)*p^t:=Nat.mul_le_mul_right _ (by have hh : L < (L/p+1)*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (L/p));omega)
           _=(L/p+1)*p^(t+1):=by rw [pow_succ];ring
    have hv:=hvar (t+1) (by omega) (by omega) (L/p) a b
      (by dsimp [a];omega) (by dsimp [a];omega)
      (by simpa only [b] using hb.1) (by simpa only [b] using hb.2)
    have hv':(p:ℤ)^(r-t)∣W a-W b := by
      simpa only [show r-(t+1)+1=r-t by omega] using hv
    have hcs:halfCoarse p W t (L*p^t)=W a := by
      simp only [halfCoarse,ht0,if_false,Nat.mul_div_cancel _ (pow_pos hp.pos t)];rfl
    have hcp:halfCoarse p W (t+1) (L*p^t)=W b := by
      have hh:L*p^t/p^(t+1)=L/p := by rw [pow_succ,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (pow_pos hp.pos t)]
      simp only [halfCoarse,Nat.succ_ne_zero,if_false,hh];rfl
    refine ⟨((W a-W b:ℤ):ZMod (p^r)),cast_int_pow_dvd hv' le_rfl,?_⟩
    intro x hx
    dsimp [C]
    rw [halfCoarse_on_block hp.pos ht1 W (mem_Ico.mp hx),halfCoarse_parent_on_block hp.pos W (mem_Ico.mp hx),hcs,hcp,Int.cast_sub]
 have htop:∀L  <  M,∃c:ZMod (p^r),∀x∈Ico (L*p^r) ((L+1)*p^r),C r x*K x=c*K x := by
  intro L hL
  refine ⟨C r (L*p^r),?_⟩
  intro x hx
  dsimp [C]
  rw [halfCoarse_on_block hp.pos hr W (mem_Ico.mp hx)]
 have h:=multiscale_zero hp C K hkernel hdiff htop
 simpa [C,halfCoarse] using h
end A363983

end
section

namespace A363983Half
open Finset

def low (p q : ℕ) : Finset ℕ := (Ico 1 (q/2+1)).filter (fun j => ¬p∣j)
def high (p q : ℕ) : Finset ℕ := (Ico (q/2+1) q).filter (fun j => ¬p∣j)

def kernel (q j : ℕ) : ZMod q := ((j : ZMod q)^2)⁻¹

theorem two_coprime_pow {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 (p^t) :=
  ((hp.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega)).symm).pow_right t

theorem complete_zero {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < t) :
    ∑ j ∈ A361712.unitRange p (p^t), kernel (p^t) j = 0 := by
  let : NeZero (p^t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let v := ZMod.unitOfCoprime 2 (two_coprime_pow (t:=t) hp hp5)
  have hc3 : Nat.Coprime 3 (p^t) :=
    ((hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega)).symm).pow_right t
  have hv : IsUnit ((v : ZMod (p^t))^2-1) := by
    have he : ((v : ZMod (p^t))^2-1)=(3 : ZMod (p^t)) := by
      simp only [v,ZMod.coe_unitOfCoprime]
      ring
    rw [he]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hc3
  simp only [kernel]
  rw [A361712.sum_unitRange_eq_units hp ht]
  exact A361712.sum_units_inv_pow_zero 2 v hv

private theorem reflect_eq (q j : ℕ) (hj : j ≤ q) : kernel q (q-j) = kernel q j := by
  unfold kernel
  rw [Nat.cast_sub hj, ZMod.natCast_self, zero_sub, neg_sq]

theorem high_eq_low {p q : ℕ} (hq : q % 2 = 1) (hd : p ∣ q) :
    ∑ j ∈ high p q, kernel q j = ∑ j ∈ low p q, kernel q j := by
  classical
  symm
  apply sum_bij (fun j _ => q-j)
  · intro j hj
    rcases mem_filter.mp hj with ⟨hj,hnd⟩
    rcases mem_Ico.mp hj with ⟨hl,hr⟩
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    intro h
    have hs : q-j+j=q := Nat.sub_add_cancel (by omega)
    exact hnd ((Nat.dvd_add_right h).mp (hs.symm ▸ hd))
  · intro i hi j hj h
    have hi' := (mem_Ico.mp (mem_filter.mp hi).1).2
    have hj' := (mem_Ico.mp (mem_filter.mp hj).1).2
    omega
  · intro j hj
    rcases mem_filter.mp hj with ⟨hj,hnd⟩
    rcases mem_Ico.mp hj with ⟨hl,hr⟩
    refine ⟨q-j,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    intro h
    have hs : q-j+j=q := Nat.sub_add_cancel (by omega)
    exact hnd ((Nat.dvd_add_right h).mp (hs.symm ▸ hd))
  · intro j hj
    exact (reflect_eq q j (by have := (mem_Ico.mp (mem_filter.mp hj).1).2; omega)).symm

theorem low_zero {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < t) :
    ∑ j ∈ low p (p^t), kernel (p^t) j = 0 := by
  let q := p^t
  have hqo : q % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
  have hpq : p ∣ q := dvd_pow_self p ht.ne'
  have he : low p q ∪ high p q = A361712.unitRange p q := by
    ext j
    simp only [low,high,A361712.unitRange,mem_union,mem_filter,mem_Ico]
    omega
  have hd : Disjoint (low p q) (high p q) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    have h1 := (mem_Ico.mp (mem_filter.mp hj).1).2
    have h2 := (mem_Ico.mp (mem_filter.mp hk).1).1
    omega
  have hn := complete_zero hp hp5 ht
  change ∑j ∈ A361712.unitRange p q, kernel q j = 0 at hn
  rw [← he,sum_union hd,high_eq_low hqo hpq,← two_mul] at hn
  have hu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr
    (two_coprime_pow (t:=t) hp hp5)
  exact hu.mul_right_eq_zero.mp hn

private theorem double_div_shift (q B j : ℕ) (hq : 0 < q) :
    2*(q*B+j)/q = 2*B+(2*j)/q := by
  rw [show 2*(q*B+j)=q*(2*B)+2*j by ring, Nat.mul_add_div hq]

private theorem mod_dvd_shift {p q B j : ℕ} (h : p ∣ q) :
    (p ∣ q*B+j) ↔ p ∣ j :=
  Nat.dvd_add_right (dvd_mul_of_dvd_left h B)

private theorem kernel_shift (q B j : ℕ) : kernel q (q*B+j) = kernel q j := by
  simp [kernel,Nat.cast_add,Nat.cast_mul]

/-- An entire half block of residue classes, selected by the doubled position. -/
def residueHalf (p q e : ℕ) : Finset ℕ := if e = 0 then low p q else high p q

private theorem mem_residueHalf {p q e j : ℕ} (hq : 0 < q) (hqo : q % 2 = 1)
    (he : e < 2) :
    j ∈ residueHalf p q e ↔ j < q ∧ ¬p∣j ∧ (2*j)/q=e := by
  by_cases hz : e = 0
  · subst e
    rw [residueHalf, if_pos rfl, low, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1,h2⟩,hd⟩
      have hd0 := Nat.div_eq_of_lt (show 2*j < q by omega)
      exact ⟨by omega,hd,hd0⟩
    · rintro ⟨hqj,hd,he⟩
      have hlt := Nat.lt_mul_div_succ (2*j) hq
      rw [he] at hlt
      have hn : j ≠ 0 := fun h => hd (h ▸ dvd_zero p)
      exact ⟨⟨by omega,by omega⟩,hd⟩
  · have h1 : e=1 := by omega
    subst e
    simp only [residueHalf, if_neg Nat.one_ne_zero, high, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1,h2⟩,hd⟩
      have he := Nat.div_eq_of_lt_le (k:=1) (n:=q) (m:=2*j)
        (by omega) (by omega)
      exact ⟨h2,hd,he⟩
    · rintro ⟨hqj,hd,he⟩
      have hl := Nat.div_mul_le_self (2*j) q
      rw [he, one_mul] at hl
      exact ⟨⟨by omega,hqj⟩,hd⟩

/-- Every complete doubled-index half block has inverse-square sum zero. -/
theorem half_kernel_zero {p t b L : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < t)
    (hbound : (b+1)*p^t ≤ 2*L) :
    ∑ j ∈ (range L).filter (fun j => 2*j/p^t=b ∧ ¬p∣j), kernel (p^t) j = 0 := by
  classical
  let q := p^t
  have hq : 0 < q := pow_pos hp.pos _
  have hqo : q % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
  have hpq : p ∣ q := dvd_pow_self p ht.ne'
  let B := b/2
  let e := b%2
  have he : e < 2 := Nat.mod_lt _ (by decide)
  have hb : 2*B+e=b := Nat.div_add_mod b 2
  let S := (range L).filter (fun j => 2*j/q=b ∧ ¬p∣j)
  change ∑ j ∈ S, kernel q j = 0
  have hs : (∑ j ∈ residueHalf p q e, kernel q j) = ∑ j ∈ S, kernel q j := by
    apply sum_bij (fun j _ => q*B+j)
    · intro j hj
      obtain ⟨hjq,hnd,hd⟩ := (mem_residueHalf hq hqo he).mp hj
      have h := double_div_shift q B j hq
      rw [hd,hb] at h
      have hlt := Nat.lt_mul_div_succ (2*(q*B+j)) hq
      rw [h, Nat.mul_comm q (b+1)] at hlt
      exact mem_filter.mpr ⟨mem_range.mpr (by change (b+1)*q ≤ 2*L at hbound; omega),
        h, fun hh => hnd ((mod_dvd_shift (B:=B) hpq).mp hh)⟩
    · intro i hi j hj h
      omega
    · intro j hj
      obtain ⟨_,hd,hnd⟩ := mem_filter.mp hj
      let r := j%q
      have hrq : r < q := Nat.mod_lt _ hq
      have hsep : q*(j/q)+r=j := Nat.div_add_mod j q
      have h := double_div_shift q (j/q) r hq
      rw [hsep,hd] at h
      have hsmall : 2*r/q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
      have hsame : 2*(j/q)+(2*r)/q = 2*B+e := h.symm.trans hb.symm
      have hB : j/q=B := by
        have hh := congrArg (fun a : ℕ => a/2) hsame
        simpa only [Nat.mul_add_div (by decide : 0 < 2),
          Nat.div_eq_of_lt hsmall, Nat.div_eq_of_lt he, add_zero] using hh
      have her : 2*r/q=e := by
        rw [hB] at hsame
        exact Nat.add_left_cancel hsame
      rw [hB] at hsep
      refine ⟨r,(mem_residueHalf hq hqo he).mpr ⟨hrq,?_,her⟩,hsep⟩
      exact fun hh => hnd (hsep ▸ (mod_dvd_shift (B:=B) hpq).mpr hh)
    · intro j hj
      exact (kernel_shift q B j).symm
  rw [← hs]
  by_cases he0 : e = 0
  · rw [residueHalf,if_pos he0]
    exact low_zero hp hp5 ht
  · rw [residueHalf,if_neg he0,high_eq_low hqo hpq]
    exact low_zero hp hp5 ht

end A363983Half

end

section

namespace A363983Half
open Finset

noncomputable def doubledKernel (p r x : ℕ) : ZMod (p^r) :=
  if x % 2 = 0 ∧ ¬ p ∣ x / 2 then kernel (p^r) (x/2) else 0

theorem doubledKernel_odd (p r x : ℕ) (hx : ¬ Even x) : doubledKernel p r x = 0 := by
  apply if_neg
  intro h
  apply hx
  refine ⟨x/2, ?_⟩
  have hh := Nat.div_add_mod x 2
  rw [h.1, add_zero] at hh
  omega

theorem doubledKernel_dvd (p r x : ℕ) (hx : p ∣ x) (hp : p.Prime)
    (hp5 : 5 ≤ p) : doubledKernel p r x = 0 := by
  apply if_neg
  intro h
  have hh := Nat.div_add_mod x 2
  rw [h.1, add_zero] at hh
  have h2 : ¬ p ∣ 2 := fun hz => by have := Nat.le_of_dvd (by decide : 0 < 2) hz; omega
  apply h.2
  exact ((hp.dvd_mul.mp (hh.symm ▸ hx)).resolve_left h2)

private theorem doubledKernel_map {p r t x : ℕ} (hp : p.Prime) (hr : 0 < r) (ht : t ≤ r) :
    ZMod.castHom (pow_dvd_pow p ht) (ZMod (p^t)) (doubledKernel p r x) =
      doubledKernel p t x := by
  by_cases hx : x%2=0 ∧ ¬p∣x/2
  · simp only [doubledKernel, if_pos hx, kernel]
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hx.2
    rw [A363990Cancellation.map_inverse_unit _ _ (hu.pow 2), map_pow, map_natCast]
  · simp [doubledKernel, hx]

private theorem doubledKernel_at_modulus {p t b L : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 0 < t) (hb : (b+1)*p^t ≤ 2*L) :
    ∑ x ∈ Ico (b*p^t) ((b+1)*p^t), doubledKernel p t x = 0 := by
  classical
  let S := (Ico (b*p^t) ((b+1)*p^t)).filter (fun x => x%2=0 ∧ ¬p∣x/2)
  have hs : (∑ x ∈ S, kernel (p^t) (x/2)) =
      ∑ j ∈ (range L).filter (fun j => 2*j/p^t=b ∧ ¬p∣j), kernel (p^t) j := by
    apply sum_bij (fun x _ => x/2)
    · intro x hx
      obtain ⟨hxI,hx2,hxp⟩ := mem_filter.mp hx
      obtain ⟨hxlo,hxhi⟩ := mem_Ico.mp hxI
      have he : 2*(x/2)=x := by
        simpa only [hx2, add_zero] using Nat.div_add_mod x 2
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, hxp⟩
      rw [he]
      exact Nat.div_eq_of_lt_le hxlo hxhi
    · intro x hx y hy h
      have hxe := (mem_filter.mp hx).2.1
      have hye := (mem_filter.mp hy).2.1
      omega
    · intro j hj
      obtain ⟨_,hjdiv,hjp⟩ := mem_filter.mp hj
      have hq := pow_pos hp.pos t
      have hjlo := Nat.div_mul_le_self (2*j) (p^t)
      have hjhi := Nat.lt_mul_div_succ (2*j) hq
      rw [hjdiv] at hjlo hjhi
      rw [Nat.mul_comm (p^t) (b+1)] at hjhi
      have he : 2*j/2=j := by omega
      refine ⟨2*j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hjlo,hjhi⟩, ?_, ?_⟩, he⟩
      · omega
      · simpa only [he] using hjp
    · intro x hx
      rfl
  rw [← half_kernel_zero hp hp5 ht hb, ← hs]
  change _ = ∑ x ∈ S, kernel (p^t) (x/2)
  rw [show S = _ from rfl, sum_filter]
  rfl

theorem doubledKernel_block_dvd {p r t b L : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : t ≤ r) (hb : (b+1)*p^t ≤ 2*L) :
    (p : ZMod (p^r))^t ∣ ∑ x ∈ Ico (b*p^t) ((b+1)*p^t), doubledKernel p r x := by
  by_cases ht0 : t=0
  · simp [ht0]
  apply A363990Cancellation.pow_dvd_of_projection_zero hp ht
  rw [map_sum]
  rw [sum_congr rfl (fun x _ => doubledKernel_map hp (by omega) ht)]
  exact doubledKernel_at_modulus hp hp5 (by omega) hb

end A363983Half

end
section

namespace A363983
open Finset A363983Half

lemma sum_even_double {R:Type*} [AddCommMonoid R] (L:ℕ) (f:ℕ→R):
 (∑x∈range (2*L),if Even x then f (x/2) else 0)=∑k∈range L,f k := by
 rw [←sum_filter]
 symm
 apply sum_nbij' (fun k=>2*k) (fun x=>x/2)
 · intro k hk
   simp only [mem_filter,mem_range] at *
   exact ⟨by omega,⟨k,by omega⟩⟩
 · intro x hx
   simp only [mem_filter,mem_range] at hx ⊢
   obtain ⟨k,hk⟩:=hx.2
   omega
 · intro k hk
   omega
 · intro x hx
   obtain ⟨k,hk⟩:=(mem_filter.mp hx).2
   omega
 · intro k hk
   congr 1
   omega

noncomputable def inverseLift (p r k:ℕ):ℤ := ((k:ZMod (p^r))⁻¹).val

lemma inverseLift_cast {p r k:ℕ} (hp:p.Prime): (inverseLift p r k:ZMod (p^r))=(k:ZMod (p^r))⁻¹ := by
 haveI : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
 simp only [inverseLift,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma index_unit {p r k:ℕ} (hp:p.Prime) (hk:¬p∣k):IsUnit (k:ZMod (p^r)) :=
 (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right r)

lemma inverseLift_spec {p r k:ℕ} (hp:p.Prime) (hk:¬p∣k):
 (p:ℤ)^r∣(k:ℤ)*inverseLift p r k-1 := by
 rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
 push_cast
 rw [inverseLift_cast hp,ZMod.mul_inv_of_unit _ (index_unit hp hk),sub_self]

lemma kernel_eq_inverseLift {p r k:ℕ} (hp:p.Prime) (hk:¬p∣k):
 kernel (p^r) k=(inverseLift p r k:ZMod (p^r))^2 := by
 rw [inverseLift_cast hp]
 have hu:=index_unit (r:=r) hp hk
 apply (hu.pow 2).mul_left_cancel
 rw [kernel,ZMod.mul_inv_of_unit _ (hu.pow 2)]
 rw [show (k:ZMod (p^r))^2*((k:ZMod (p^r))⁻¹)^2=
   ((k:ZMod (p^r))*(k:ZMod (p^r))⁻¹)^2 by ring,
   ZMod.mul_inv_of_unit _ hu]
 norm_num

lemma doubled_sum_eq (W : ℕ → ℤ) (p r N:ℕ):
 (∑x∈range (2*N),(W (x/2):ZMod (p^r))*doubledKernel p r x)=
 ∑k∈(range N).filter (fun k=>¬p∣k),(W k:ZMod (p^r))*kernel (p^r) k := by
 rw [sum_filter]
 have he:(∑x∈range (2*N),(W (x/2):ZMod (p^r))*doubledKernel p r x)=
   ∑x∈range (2*N),if Even x then
     (if ¬p∣x/2 then (W (x/2):ZMod (p^r))*kernel (p^r) (x/2) else 0) else 0 := by
  apply sum_congr rfl
  intro x hx
  by_cases hxe:Even x
  · have hxm:x%2=0 := by obtain ⟨k,hk⟩:=hxe;omega
    by_cases hxp:p∣x/2 <;> simp [doubledKernel,hxm,hxp,hxe]
  · simp [doubledKernel_odd p r x hxe,hxe]
 rw [he]
 exact sum_even_double N (fun k=>if ¬p∣k then (W k:ZMod (p^r))*kernel (p^r) k else 0)


end A363983
end
end


namespace OMA.S_oeis_a363984
open Finset Whipple A363990LocalVariation A363983 A363983Half

def Interior (q L i : ℕ) : Prop := L*q < i ∧ i < (L+1)*q

lemma variation {p r t L i j a : ℕ} (hp : p.Prime) (htr : t≤r)
    (f : ℕ → ℤ) (ha : a≤1)
    (step : ∀ l : ℕ, 0 < l → (p:ℤ)^r ∣ (l:ℤ)*(f l-f (l-1)))
    (hi : Interior (p^t) L i) (hj : Interior (p^t) L j) :
    f (i-a) ≡ f (j-a) [ZMOD (p:ℤ)^(r-t+1)] := by
  have forward (u v : ℕ) (hu : L*p^t < u) (hv : v < (L+1)*p^t) (huv : u≤v) :
      f (u-a) ≡ f (v-a) [ZMOD (p:ℤ)^(r-t+1)] := by
    induction v, huv using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      apply (ih (by omega)).trans
      apply Int.modEq_iff_dvd.mpr
      let l := n+1-a
      have hl0 : L*p^t < l := by dsimp [l]; omega
      have hl1 : l < (L+1)*p^t := by dsimp [l]; omega
      have he := cancel_from_interior hp (by omega : l ≠ 0) htr
        (interior_not_dvd (pow_pos hp.pos t) hl0 hl1) (step l (by omega))
      simpa only [show l-1 = n-a by dsimp [l]; omega] using he
  rcases le_total i j with h|h
  · exact forward i j hi.1 hj.2 h
  · exact (forward j i hj.1 hi.2 h).symm

lemma P_variation {p r t L i j a : ℕ} {z : ℤ} (hp : p.Prime) (htr : t≤r)
    (hz : (p:ℤ)^r ∣ z) (ha : a≤1) (hi : Interior (p^t) L i) (hj : Interior (p^t) L j) :
    P z (i-a) ≡ P z (j-a) [ZMOD (p:ℤ)^(r-t+1)] := by
  apply variation hp htr _ ha _ hi hj
  intro l hl
  rw [P_step z hl]
  exact dvd_mul_of_dvd_left hz _

lemma choose_variation {p r t L i j a b : ℕ} (hp : p.Prime) (htr : t≤r)
    (hb : p^r ∣ b) (ha : a≤1) (hi : Interior (p^t) L i) (hj : Interior (p^t) L j) :
    ((i-a).choose b:ℤ) ≡ ((j-a).choose b:ℤ) [ZMOD (p:ℤ)^(r-t+1)] := by
  apply variation hp htr (fun l => (l.choose b:ℤ)) ha _ hi hj
  intro l hl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simp only [Nat.add_one_sub_one]
  rw [choose_top_step]
  exact dvd_mul_of_dvd_left (by exact_mod_cast hb) _

lemma prefix_cancel {p r N:ℕ} (hp:p.Prime) (hp5:5≤p) (hr:1≤r)
    (hN:p^r∣N) (W:ℕ→ℤ)
    (hvar : ∀ t, 1≤t → t≤r → ∀ L i j, i<N → j<N →
      Interior (p^t) L (2*i) → Interior (p^t) L (2*j) →
      W i ≡ W j [ZMOD (p:ℤ)^(r-t+1)]) :
    (p:ℤ)^r ∣ ∑ k ∈ (range N).filter (fun k => ¬p∣k), W k*(inverseLift p r k)^2 := by
  classical
  let V := fun k => if k<N then W k else 0
  obtain ⟨m,hm⟩ := hN
  have vvar (t) (ht : 1≤t) (htr : t≤r) (L i j) (hi : Interior (p^t) L (2*i))
      (hj : Interior (p^t) L (2*j)) : (p:ℤ)^(r-t+1) ∣ V i-V j := by
    have hcut : p^t ∣ 2*N := (pow_dvd_pow p htr).trans (dvd_mul_of_dvd_right ⟨m,hm⟩ _)
    obtain ⟨c,hc⟩ := hcut
    have split : i<N ↔ j<N := by
      by_cases h : L<c
      · have hle := Nat.mul_le_mul_right (p^t) (show L+1≤c by omega)
        rw [Nat.mul_comm (p^t) c] at hc
        obtain ⟨_,hi⟩ := hi; obtain ⟨_,hj⟩ := hj; omega
      · have hle := Nat.mul_le_mul_right (p^t) (show c≤L by omega)
        rw [Nat.mul_comm (p^t) c] at hc
        obtain ⟨hi,_⟩ := hi; obtain ⟨hj,_⟩ := hj; omega
    by_cases h : i<N
    · simpa [V,h,split.mp h] using Int.modEq_iff_dvd.mp (hvar t ht htr L i j h (split.mp h) hi hj).symm
    · simp [V,h,mt split.mpr h]
  have hs := half_weighted_zero (M:=2*m) hp (by omega) hr V (doubledKernel p r)
    (doubledKernel_odd p r) (fun x hx => doubledKernel_dvd p r x hx hp hp5)
    (fun t ht htr L i j hi0 hi1 hj0 hj1 => vvar t ht htr L i j ⟨hi0,hi1⟩ ⟨hj0,hj1⟩)
    (by
      intro t ht b hb
      apply doubledKernel_block_dvd (L:=N) hp hp5 ht
      have bound := Nat.mul_le_mul_right (p^t) (show b+1≤(2*m)*p^(r-t) by omega)
      rwa [mul_assoc (2*m), ← pow_add, Nat.sub_add_cancel ht, show 2*m*p^r=2*N by rw [hm];ring] at bound)
  rw [show (2*m)*p^r=2*N by rw [hm];ring, doubled_sum_eq] at hs
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  convert hs using 1
  apply sum_congr rfl
  intro k hk
  have hh := mem_filter.mp hk
  simp [V, mem_range.mp hh.1, kernel_eq_inverseLift hp hh.2]
end OMA.S_oeis_a363984
namespace OMA.S_oeis_a363984
open Finset Whipple

def row (x : ℤ) (j : ℕ) : ℤ :=
  (-1)^j * ∑ k ∈ Icc j (2*j), Ring.choose x k * P x k *
    ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)

lemma row_whipple (x : ℤ) (j : ℕ) (hj : 0 < j) :
    j * row x j = rhs x j := row_identity x j hj

lemma row_zero (x : ℤ) : row x 0 = 1 := by simp [row, P]

private def term (m k j : ℕ) : ℤ :=
  (-1)^j * ((m.choose k * (m+k).choose k : ℕ) : ℤ) *
    ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)

lemma a_rows_of_product (m H : ℕ) (hm : m ≤ H) (x : ℤ)
    (hx : ∀ k, Ring.choose x k * P x k = ((m.choose k * (m+k).choose k : ℕ) : ℤ)) :
    a m = (-1)^m * ∑ j ∈ range (H+1), row x j := by
  classical
  have vanish (k j : ℕ) (h : m < k ∨ k < j ∨ 2*j < k) : term m k j = 0 := by
    rcases h with h | h | h <;> simp [term, Nat.choose_eq_zero_of_lt h]
  calc
    a m = (-1)^m * ∑ k ∈ range (m+1), ∑ j ∈ Icc ((k+1)/2) k, term m k j := by
      unfold a b
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold term
      rw [pow_add, pow_add]
      rcases neg_one_pow_eq_or (R := ℤ) k with h | h <;> rw [h] <;> ring
    _ = (-1)^m * ∑ k ∈ range (m+1), ∑ j ∈ range (H+1), term m k j := by
      congr 1
      apply sum_congr rfl
      intro k hk
      apply sum_subset
      · intro j hj
        simp only [mem_Icc, mem_range] at *
        omega
      · intro j hj hn
        simp only [mem_Icc] at hn
        apply vanish
        omega
    _ = _ := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp only [row, mul_sum, hx]
      have ext (k : ℕ) : (-1 : ℤ)^j * (((m.choose k * (m+k).choose k : ℕ) : ℤ) *
          ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)) = term m k j := by
        unfold term
        ring
      simp_rw [ext]
      let all := range (m+1) ∪ Icc j (2*j)
      trans ∑ k ∈ all, term m k j
      · apply sum_subset (subset_union_left)
        intro k _ hn
        apply vanish
        simp only [mem_range] at hn
        omega
      · symm
        apply sum_subset (subset_union_right)
        intro k _ hn
        apply vanish
        simp only [mem_Icc] at hn
        omega

lemma a_rows_pos (H : ℕ) : a H = (-1)^H * ∑ j ∈ range (H+1), row (H : ℤ) j := by
  apply a_rows_of_product H H le_rfl
  intro k
  unfold P
  rw [← Nat.cast_add, Ring.choose_natCast, Ring.choose_natCast, Nat.cast_mul]

lemma reflected_product (m k : ℕ) :
    Ring.choose (-((m:ℤ)+1)) k * P (-((m:ℤ)+1)) k =
      ((m.choose k * (m+k).choose k : ℕ) : ℤ) := by
  unfold P
  rw [Ring.choose_neg, show -((m:ℤ)+1) + k = -((m:ℤ)+1-k) by ring, Ring.choose_neg]
  simp only [show (m:ℤ)+1+k-1 = ↑(m+k) by push_cast; ring,
    show (m:ℤ)+1-k+k-1 = m by ring, Ring.choose_natCast, Nat.cast_mul]
  rcases Int.units_eq_one_or (Int.negOnePow k) with h | h <;> simp [h, mul_comm]

lemma a_rows_neg (H : ℕ) (hH : 0 < H) :
    a (H-1) = (-1)^(H-1) * ∑ j ∈ range (H+1), row (-(H:ℤ)) j := by
  apply a_rows_of_product (H-1) H (by omega)
  intro k
  rw [show -(H:ℤ) = -(((H-1:ℕ):ℤ)+1) by omega]
  exact reflected_product _ _

end OMA.S_oeis_a363984

namespace OMA.S_oeis_a363984
open Finset Whipple OeisA363986Part23 A363983
noncomputable section

lemma rat_sum_sub {p e : ℕ} {s : Finset ℕ} {f g : ℕ → ℚ}
    (hf : ∀ k ∈ s, pDvdRat p e (f k-g k)) (hg : pDvdRat p e (∑ k ∈ s,g k)) :
    pDvdRat p e (∑ k ∈ s, f k) := by
  have h := pDvdRat_sum hf
  rw [sum_sub_distrib] at h
  simpa using pDvdRat_add h hg

lemma frac_unit_cancel {p d N : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hd : 1≤d)
    (hN : p^d∣N) (W : ℕ → ℤ) (g : ℕ → ℕ)
    (hg : ∀ k ∈ range N, ¬p∣k → ¬p∣g k ∧ (p:ℤ)^d∣(g k:ℤ)-k)
    (hv : ∀ t, 1≤t → t≤d → ∀ L i j, i<N → j<N →
      Interior (p^t) L (2*i) → Interior (p^t) L (2*j) →
      W i ≡ W j [ZMOD (p:ℤ)^(d-t+1)]) :
    pDvdRat p d (∑ k ∈ (range N).filter (fun k => ¬p∣k), (W k:ℚ)/(k*g k)) := by
  apply rat_sum_sub (g:=fun k => ((W k * (inverseLift p d k)^2:ℤ):ℚ))
  · intro k hk
    obtain ⟨hr,hu⟩ := mem_filter.mp hk
    obtain ⟨hgu,hgdiff⟩ := hg k hr hu
    let l := inverseLift p d k
    have hl : (p:ℤ)^d ∣ (k:ℤ)*l-1 := inverseLift_spec hp hu
    have hl' : (p:ℤ)^d ∣ (g k:ℤ)*l-1 := by
      rw [show (g k:ℤ)*l-1 = ((g k:ℤ)-k)*l+((k:ℤ)*l-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hgdiff l) hl
    have hh : (p:ℤ)^d ∣ W k*(1-(k:ℤ)*g k*l^2) := by
      apply dvd_mul_of_dvd_right
      convert dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hl ((g k:ℤ)*l)) hl') using 1 <;> ring
    have hi k' (h : ¬p∣k') : pDvdRat p 0 ((k':ℚ)⁻¹) :=
      pDvdRat_inv_nat (Nat.pos_of_ne_zero (fun he => h (he ▸ dvd_zero _))) (hp.coprime_iff_not_dvd.mpr h)
    have denom := pDvdRat_mul (hi k hu) (hi (g k) hgu)
    have prod := pDvdRat_mul (pDvdRat_of_int _ hh) denom
    simp only [Nat.add_zero] at prod
    convert prod using 1
    have hk0 : k ≠ 0 := fun e => hu (e ▸ dvd_zero _)
    have hg0 : g k ≠ 0 := fun e => hgu (e ▸ dvd_zero _)
    push_cast
    dsimp [l]
    field_simp
  · simpa only [Int.cast_sum] using pDvdRat_of_int _ (prefix_cancel hp hp5 hd hN W hv)

def highTerm (z : ℤ) (j k : ℕ) : ℤ :=
  E z k * P z k * (k.choose j:ℤ) * E (-(k:ℤ)) j * E ((2*j:ℕ):ℤ) k

lemma high_scaled {p R j k : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hz : (p:ℤ)^R∣z) (hj : p^R∣j) (hk0 : 0<k) :
    (p:ℤ)^(3*(R+1)) ∣ highTerm (z*p) (j*p) (k*p)-highTerm z j k := by
  letI : Fact p.Prime := ⟨hp⟩
  let u := min R (padicValNat p k)
  have hu : u≤R := min_le_left .. 
  have hk : p^u∣k := (padicValNat_dvd_iff_le hk0.ne').mpr (min_le_right ..)
  have hj' := (pow_dvd_pow p hu).trans hj
  have hz' := (pow_dvd_pow (p:ℤ) hu).trans hz
  have h2 : (p:ℤ)^R∣((2*j:ℕ):ℤ) := by exact_mod_cast dvd_mul_of_dvd_right hj 2
  have h1 := E_rel hp hp5 hz' hk (Or.inl hz)
  have h3 := P_rel hp hp5 hz' hk (Or.inl hz)
  have h4 := choose_rel hp hp5 hk hj' (Or.inr (Or.inl hj))
  have hk' : (p:ℤ)^u∣-(k:ℤ) := dvd_neg.mpr (by exact_mod_cast hk)
  have h5 := E_rel hp hp5 hk' hj' (Or.inr (by exact_mod_cast hj : (p:ℤ)^R∣(j:ℤ)))
  have h6 := E_rel hp hp5 ((pow_dvd_pow _ hu).trans h2) hk (Or.inl h2)
  have hrel := (((h1.mul h3).mul h4).mul h5).mul h6
  have hs : R-padicValNat p k = R-u := by dsimp [u]; omega
  have em (y : ℤ) (hy : (p:ℤ)^R∣y) : (p:ℤ)^(R-u)∣E y k := by
    simpa only [hs] using E_mass hp hk0 hy
  have hm := mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (em z hz) (P z k)) (k.choose j:ℤ)) (E (-(k:ℤ)) j))
      (em _ h2)
  rw [← pow_add] at hm
  have he : 3*(R+1) = ((R-u)+(R-u))+(3+R+2*u) := by omega
  rw [he]
  apply int_dvd_of_pDvdRat
  have ht : Rel p (3+R+2*u) ((highTerm (z*p) (j*p) (k*p):ℤ):ℚ) ((highTerm z j k:ℤ):ℚ) := by
    simpa only [highTerm,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,neg_mul,
      ← Nat.mul_assoc] using hrel
  simpa only [Int.cast_sub] using ht.diff (pDvdRat_of_int _ hm)

lemma E_neg_nat (n k : ℕ) (h : 0<n+k) :
    E (-(n:ℤ)) k = ((n+k-1).choose k:ℤ) := by
  rw [E, Ring.choose_neg, show (n:ℤ)+k-1 = ↑(n+k-1:ℕ) by omega, Ring.choose_natCast]
  change _ * (((Int.negOnePow k:ℤˣ):ℤ) * _) = _
  rw [Int.coe_negOnePow_natCast]
  rcases neg_one_pow_eq_or (R:=ℤ) k with hh|hh <;> simp [hh]

lemma row_high (z : ℤ) {j : ℕ} (hj : 0<j) :
    row z j = (-1)^j * ∑ k ∈ range (2*j+1), highTerm z j k := by
  rw [row]
  congr 1
  trans ∑ k ∈ Icc j (2*j), highTerm z j k
  · apply sum_congr rfl
    intro k hk
    rw [highTerm, E_neg_nat _ _ (by omega), E, E, Ring.choose_natCast]
    push_cast
    rcases neg_one_pow_eq_or (R:=ℤ) k with h|h <;> rw [h] <;> ring
  · apply sum_subset
    · intro k hk; simp only [mem_Icc,mem_range] at *; omega
    · intro k hk hn
      simp only [mem_range, mem_Icc] at *
      simp [highTerm, Nat.choose_eq_zero_of_lt (by omega : k<j)]

lemma Interior.translate {q L i : ℕ} (hi : Interior q L i) (c : ℕ) :
    Interior q (L+c) (i+q*c) := by
  obtain ⟨lo,up⟩ := hi
  constructor <;> nlinarith

def highWeight (z : ℤ) (j k : ℕ) : ℤ :=
  P (-z) (k-1) * P (-((2*j:ℕ):ℤ)) (k-1) * P z k *
  (k.choose j:ℤ) * ((k+j-1).choose j:ℤ)

lemma high_units {p r j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p) (hr : 1≤r)
    (hz : (p:ℤ)^r∣z) (hj : p^r∣j) (hj0 : 0<j) :
    (p:ℤ)^(3*r) ∣ ∑ k ∈ (range (2*j)).filter (fun k => ¬p∣k), highTerm z j k := by
  have h2 := dvd_mul_of_dvd_right hj 2
  have h2z : (p:ℤ)^r∣((2*j:ℕ):ℤ) := by exact_mod_cast h2
  have hfrac := frac_unit_cancel hp hp5 hr h2 (highWeight z j) id
    (by intro k _ h; exact ⟨h,by simp⟩) (by
      intro t ht htr L i k _ _ hi hk
      obtain ⟨il,iu⟩ := half_to_block hi.1 hi.2
      obtain ⟨kl,ku⟩ := half_to_block hk.1 hk.2
      have hI : Interior (p^t) (L/2) i := ⟨il,iu⟩
      have hK : Interior (p^t) (L/2) k := ⟨kl,ku⟩
      obtain ⟨c,hc⟩ := (pow_dvd_pow p htr).trans hj
      have hA := P_variation hp htr (dvd_neg.mpr hz) (by decide : 1≤1) hI hK
      have hB := P_variation hp htr (dvd_neg.mpr h2z) (by decide : 1≤1) hI hK
      have hC := P_variation hp htr hz (by decide : 0≤1) hI hK
      have hD := choose_variation hp htr hj (by decide : 0≤1) hI hK
      have hE := choose_variation hp htr hj (by decide : 1≤1) (hI.translate c) (hK.translate c)
      simpa only [highWeight,← hc,Nat.sub_zero] using ((((hA.mul hB).mul hC).mul hD).mul hE))
  have hc := mul_dvd_mul hz h2z
  rw [←pow_add] at hc
  have hm := pDvdRat_mul (pDvdRat_of_int _ hc) hfrac
  rw [show r+r+r=3*r by omega] at hm
  apply int_dvd_of_pDvdRat
  convert hm using 1
  rw [Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hu := (mem_filter.mp hk).2
  have hk0 : 0<k := Nat.pos_of_ne_zero (fun he => hu (he ▸ dvd_zero _))
  have h1 := E_mass_identity z hk0
  have h2' := E_mass_identity ((2*j:ℕ):ℤ) hk0
  have eqn : (k:ℤ)^2 * highTerm z j k = (z*((2*j:ℕ):ℤ)) * highWeight z j k := by
    rw [highTerm, highWeight, E_neg_nat _ _ (by omega)]
    linear_combination (k*P z k*(k.choose j:ℤ)*((k+j-1).choose j:ℤ)*E ((2*j:ℕ):ℤ) k)*h1 -
      z*P (-z) (k-1)*P z k*(k.choose j:ℤ)*((k+j-1).choose j:ℤ)*h2'
  have hq := congrArg (fun v : ℤ => (v:ℚ)) eqn
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hq ⊢
  simp only [id_eq]
  field_simp
  linear_combination hq

lemma multiples_sum {M : Type*} [AddCommMonoid M] (p N a : ℕ) (hp : 0<p) (ha : a≤1) (f : ℕ → M) :
    ∑ i ∈ (range (N*p+a)).filter (fun i => p∣i), f i = ∑ k ∈ range (N+a), f (k*p) := by
  symm
  apply sum_nbij' (fun k => k*p) (fun i => i/p)
  · intro k hk
    simp only [mem_range,mem_filter] at *
    refine ⟨?_,dvd_mul_left p k⟩
    by_cases h : k<N
    · have := Nat.mul_lt_mul_of_pos_right h hp; omega
    · have hh : k=N := by omega
      subst k
      omega
  · intro i hi
    obtain ⟨hi,⟨k,hk⟩⟩ := mem_filter.mp hi
    rw [hk,Nat.mul_div_cancel_left _ hp]
    simp only [mem_range] at *
    rw [hk, Nat.mul_comm p k] at hi
    by_contra! he
    by_cases ha0 : a=0
    · subst a; simp only [Nat.add_zero] at *; exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right p he)) hi
    · have := Nat.mul_le_mul_right p (show N+1≤k by omega)
      rw [Nat.add_mul,one_mul] at this; omega
  · intro k _; exact Nat.mul_div_cancel _ hp
  · intro i hi; exact Nat.div_mul_cancel (mem_filter.mp hi).2
  · intro k _; rfl

lemma D_high {p R j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hz : (p:ℤ)^R∣z) (hj : p^R∣j) (hj0 : 0<j) :
    (p:ℤ)^(3*(R+1)) ∣ row (z*p) (j*p)-row z j := by
  have hjp := Nat.mul_pos hj0 hp.pos
  have hs : (-1:ℤ)^(j*p)=(-1:ℤ)^j := by
    rw [Nat.mul_comm, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
  rw [row_high _ hjp,row_high _ hj0, hs,← mul_sub]
  apply dvd_mul_of_dvd_right
  let f := highTerm (z*p) (j*p)
  let g := highTerm z j
  change _ ∣ ∑ k ∈ range (2*(j*p)+1), f k - ∑ k ∈ range (2*j+1), g k
  rw [←Nat.mul_assoc 2 j p, ← sum_filter_add_sum_filter_not _ (fun k => p∣k), multiples_sum _ _ _ hp.pos (by decide)]
  have huv : (p:ℤ)^(3*(R+1)) ∣ ∑ k ∈ (range (2*j*p+1)).filter (fun i => ¬p∣i), f k := by
    rw [sum_filter, sum_range_succ,if_neg (not_not_intro (dvd_mul_left p (2*j))),add_zero,←sum_filter,Nat.mul_assoc]
    apply high_units hp hp5 (by omega) _ _ hjp
    · rw [pow_succ]; exact mul_dvd_mul hz dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hj dvd_rfl
  rw [add_sub_right_comm,←sum_sub_distrib]
  apply dvd_add _ huv
  apply Finset.dvd_sum
  intro k _
  by_cases h : k=0
  · subst k
    simp [f,g, highTerm, Nat.choose_eq_zero_of_lt hj0, Nat.choose_eq_zero_of_lt hjp]
  · exact high_scaled hp hp5 hz hj (Nat.pos_of_ne_zero h)

def lowTerm (z : ℤ) (j i : ℕ) : ℚ :=
  ((z:ℚ)/j) * ((P z j * E z i * E z (i+j) * P z (j-i) * P z (j-i-1):ℤ):ℚ)

lemma row_low {j : ℕ} (hj : 0<j) (z : ℤ) :
    (row z j:ℚ) = ∑ i ∈ range j, lowTerm z j i := by
  have h := congrArg (fun a : ℤ => (a:ℚ)) (row_whipple z j hj)
  simp only [rhs,Int.cast_mul,Int.cast_natCast,Int.cast_sum] at h
  simp only [lowTerm, Int.cast_mul] 
  apply (mul_left_cancel₀ (by exact_mod_cast hj.ne' : (j:ℚ) ≠ 0))
  rw [h, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  field_simp
  <;> ring

lemma low_scaled {p R j i : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p) (hz0 : z≠0)
    (hz : (p:ℤ)^R∣z) (hj0 : 0<j) (hi : i<j) (hs : padicValNat p j≤R) :
    pDvdRat p (3*(R+1)) (lowTerm (z*p) (j*p) (i*p)-lowTerm z j i) := by
  letI : Fact p.Prime := ⟨hp⟩
  let s := padicValNat p j
  let u := if i=0 then s else min s (padicValNat p i)
  have hu : u≤ s := by dsimp [u]; split <;> simp
  have hR : s≤R := hs
  have hj : p^s ∣ j := pow_padicValNat_dvd
  have hju := (pow_dvd_pow p hu).trans hj
  have hiu : p^u∣i := by
    by_cases h : i=0
    · rw [h]; exact dvd_zero _
    · exact (padicValNat_dvd_iff_le h).mpr (by simp [u,h])
  have hzu := (pow_dvd_pow (p:ℤ) (hu.trans hR)).trans hz
  have hP := P_rel hp hp5 hzu hju (Or.inl hz)
  have hE := E_rel hp hp5 hzu hiu (Or.inl hz)
  have hF := E_rel hp hp5 hzu (dvd_add hiu hju) (Or.inl hz)
  have hG := P_rel hp hp5 hzu (Nat.dvd_sub hju hiu) (Or.inl hz)
  have hH := P_prev_rel hp hp5 hzu (Nat.dvd_sub hju hiu) (Or.inl hz) hz0 (by omega)
  let b := P z j * E z i * E z (i+j) * P z (j-i) * P z (j-i-1)
  let v := if u=s then R-s else 2*(R-u)
  have em (k : ℕ) (h : ¬p^(u+1)∣k) : (p:ℤ)^(R-u)∣E z k := by
    have hk : k ≠ 0 := fun e => h (e ▸ dvd_zero _)
    have hh := mt (padicValNat_dvd_iff_le hk).mpr h
    exact (pow_dvd_pow _ (by omega : R-u ≤ R-padicValNat p k)).trans (E_mass hp (by omega) hz)
  have hnv : ¬p^(s+1) ∣ j := fun h => by have := (padicValNat_dvd_iff_le hj0.ne').mp h; dsimp [s] at this; omega
  have mass : (p:ℤ)^v ∣ E z i * E z (i+j) := by
    by_cases he : u=s
    · simp only [v,if_pos he,←he]
      by_cases hn : p^(u+1)∣i
      · have hnot : ¬p^(u+1)∣i+j := fun hd => hnv (by rw [←he]; simpa using Nat.dvd_sub hd hn)
        exact dvd_mul_of_dvd_right (em _ hnot) _
      · exact dvd_mul_of_dvd_left (em _ hn) _
    · have hia : i ≠ 0 := by intro h; simp [u,h] at he
      have hval : u=padicValNat p i := by dsimp [u] at *; simp only [if_neg hia] at *; omega
      have hn : ¬p^(u+1)∣i := fun hd => by have := (padicValNat_dvd_iff_le hia).mp hd; omega
      have hdj := (pow_dvd_pow p (by omega : u+1≤ s)).trans hj
      have hn' : ¬p^(u+1)∣i+j := fun hd => hn (by simpa using Nat.dvd_sub hd hdj)
      have hh := mul_dvd_mul (em _ hn) (em _ hn')
      simpa only [v,if_neg he,two_mul, pow_add] using hh
  have hb : (p:ℤ)^v∣b := by
    dsimp [b]; rw [mul_assoc (P z j) (E z i)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right mass _) _) _
  have hr := ((((hP.mul hE).mul hF).mul hG).mul hH)
  let big := P (z*p) (j*p) * E (z*p) (i*p) * E (z*p) ((i+j)*p) *
    P (z*p) ((j-i)*p) * P (z*p) ((j-i)*p-1)
  have hrel : Rel p (3+R+2*u) (big:ℚ) (b:ℚ) := by simpa only [b,big,Int.cast_mul] using hr
  have pref := pDvdRat_div_nat hp hj0 (le_refl s) hR (pDvdRat_of_int _ hz)
  have hd := pDvdRat_mul pref (hrel.diff (pDvdRat_of_int _ hb))
  apply pDvdRat_mono (M2:=(R-s)+(v+(3+R+2*u))) (by dsimp [v]; split <;> omega)
  convert hd using 1
  simp only [lowTerm, ← Nat.add_mul, ← Nat.sub_mul, Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  rw [mul_div_mul_right _ _ (by exact_mod_cast hp.ne_zero : (p:ℚ)≠0)]
  dsimp only [b,big]
  push_cast
  ring



end
end OMA.S_oeis_a363984
namespace OMA.S_oeis_a363984
open Finset Whipple OeisA363986Part23 A363983
noncomputable section

lemma Interior.reflect {q L i c : ℕ} (hi : Interior q L i) (hs : i < q*c) :
    Interior q (c-(L+1)) (q*c-i) := by
  obtain ⟨hl,hu⟩ := hi
  have hc : L+1 ≤ c := by
    by_contra! h
    have := Nat.mul_le_mul_right q (show c≤L by omega)
    nlinarith
  have eq := Nat.sub_add_cancel hc
  have h := congrArg (fun n : ℕ => n*q) eq
  simp only [Nat.add_mul,Nat.one_mul] at h
  constructor <;> rw [Nat.mul_comm q c] at * <;> simp only [Nat.add_mul,Nat.one_mul] at * <;> omega

def lowWeight (z : ℤ) (j i : ℕ) : ℤ :=
  P (-z) (i-1)*P (-z) (i+j-1)*P z (j-i)*P z (j-i-1)

lemma low_units {p r s j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hs : 1≤ s) (hsr : s≤r) (hz : (p:ℤ)^r∣z) (hj0 : 0<j)
    (hj : padicValNat p j=s) :
    pDvdRat p (3*r) (∑ i ∈ (range j).filter (fun i => ¬p∣i), lowTerm z j i) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hsj : p^s∣j := hj ▸ pow_padicValNat_dvd
  have hpj := (pow_dvd_pow p hs).trans hsj
  simp only [pow_one] at hpj
  have hzs := (pow_dvd_pow (p:ℤ) hsr).trans hz
  have hf := frac_unit_cancel hp hp5 hs hsj (lowWeight z j) (fun i => i+j) (by
    intro i _ hi
    refine ⟨fun h => hi (by simpa using Nat.dvd_sub h hpj),?_⟩
    simpa using (show (p:ℤ)^s∣(j:ℤ) by exact_mod_cast hsj)) (by
    intro t _ hts L i k hij hkj hi hk
    have hI : Interior (p^t) (L/2) i := half_to_block hi.1 hi.2
    have hK : Interior (p^t) (L/2) k := half_to_block hk.1 hk.2
    obtain ⟨c,hc⟩ := (pow_dvd_pow p hts).trans hsj
    rw [hc] at hij hkj
    have ha := P_variation hp hts (dvd_neg.mpr hzs) (by decide : 1≤1) hI hK
    have hb := P_variation hp hts (dvd_neg.mpr hzs) (by decide : 1≤1) (hI.translate c) (hK.translate c)
    have hd := P_variation hp hts hzs (by decide : 1≤1) (hI.reflect hij) (hK.reflect hkj)
    have he := P_variation hp hts hzs (by decide : 0≤1) (hI.reflect hij) (hK.reflect hkj)
    simpa only [lowWeight,←hc,Nat.sub_zero] using (((ha.mul hb).mul he).mul hd))
  have hzq := pDvdRat_of_int _ hz
  have hcoef := pDvdRat_mul (pDvdRat_div_nat hp hj0 hj.le hsr hzq)
    (pDvdRat_mul (pDvdRat_mul hzq hzq) (pDvdRat_of_int_zero p (P z j)))
  have h := pDvdRat_mul hcoef hf
  rw [show r-s+(r+r+0)+s=3*r by omega] at h
  convert h using 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun e => (mem_filter.mp hi).2 (e ▸ dvd_zero _))
  have e1 := congrArg (fun n : ℤ => (n:ℚ)) (E_mass_identity z hi0)
  have e2 := congrArg (fun n : ℤ => (n:ℚ)) (E_mass_identity z (by omega : 0 < i+j))
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_neg] at e1 e2
  simp only [lowTerm,lowWeight,Int.cast_mul]
  have hn : (i:ℚ) ≠ 0 := by positivity
  have hn' : ((i+j:ℕ):ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination ((P z j:ℤ):ℚ)*(z:ℚ)*((E z (i+j):ℤ):ℚ)*((i+j:ℕ):ℚ)*((P z (j-i):ℤ):ℚ)*((P z (j-i-1):ℤ):ℚ)*e1 -
    ((P z j:ℤ):ℚ)*(z:ℚ)^2*((P (-z) (i-1):ℤ):ℚ)*((P z (j-i):ℤ):ℚ)*((P z (j-i-1):ℤ):ℚ)*e2

lemma D_low {p R j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p) (hz0 : z≠0)
    (hz : (p:ℤ)^R∣z) (hj : 0<j) (hs : padicValNat p j≤R) :
    (p:ℤ)^(3*(R+1))∣row (z*p) (j*p)-row z j := by
  letI : Fact p.Prime := ⟨hp⟩
  have hjp := Nat.mul_pos hj hp.pos
  apply int_dvd_of_pDvdRat
  rw [Int.cast_sub,row_low hjp,row_low hj]
  rw [← sum_filter_add_sum_filter_not _ (fun i => p∣i),
    show j*p=j*p+0 by omega, multiples_sum _ _ _ hp.pos (by decide)]
  simp only [Nat.add_zero]
  rw [add_sub_right_comm,←sum_sub_distrib]
  apply pDvdRat_add
  · apply pDvdRat_sum
    intro i hi
    exact low_scaled hp hp5 hz0 hz hj (mem_range.mp hi) hs
  · apply low_units hp hp5 (s:=padicValNat p j+1) (by omega) (by omega) _ hjp
    · rw [padicValNat.mul hj.ne' hp.ne_zero, padicValNat.self (by omega : 1<p)]
    · rw [pow_succ]; exact mul_dvd_mul hz dvd_rfl

lemma D_all {p R j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p) (hz0 : z≠0)
    (hz : (p:ℤ)^R∣z) : (p:ℤ)^(3*(R+1))∣row (z*p) (j*p)-row z j := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hj : j=0
  · simp [hj,row_zero]
  have hj0 := Nat.pos_of_ne_zero hj
  by_cases h : p^R∣j
  · exact D_high hp hp5 hz h hj0
  · exact D_low hp hp5 hz0 hz hj0 (by have := mt (padicValNat_dvd_iff_le hj).mpr h; omega)

end
end OMA.S_oeis_a363984
namespace OMA.S_oeis_a363984
open Finset Whipple OeisA363986Part23 A363983
noncomputable section

lemma nonzero_unit {p k : ℕ} (h : ¬p∣k) : 0 < k :=
  Nat.pos_of_ne_zero (fun e => h (e ▸ dvd_zero _))

lemma unit_inv {p k : ℕ} (hp : p.Prime) (h : ¬p∣k) :
    pDvdRat p 0 ((k:ℚ)⁻¹) :=
  pDvdRat_inv_nat (nonzero_unit h) (hp.coprime_iff_not_dvd.mpr h)

lemma frac_compare {p d j g : ℕ} (hp : p.Prime) (hj : ¬p∣j) (hg : ¬p∣g)
    (W sign : ℤ) (hs : (p:ℤ)^d∣(j:ℤ)-sign*g) :
    pDvdRat p d ((W:ℚ)/(j*g)-(sign*W:ℤ)/((j:ℚ)*j)) := by
  have hm := pDvdRat_mul (pDvdRat_of_int _ (dvd_mul_of_dvd_right hs W))
    (pDvdRat_mul (pDvdRat_mul (unit_inv hp hj) (unit_inv hp hj)) (unit_inv hp hg))
  simp only [Nat.add_zero] at hm
  convert hm using 1
  push_cast
  have := nonzero_unit hj
  have := nonzero_unit hg
  field_simp
  <;> ring

lemma block_side {q L a i j : ℕ} (ha : q∣a)
    (hi : Interior q L i) (hj : Interior q L j) : (a < i ↔ a < j) := by
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨h1,h2⟩ := hi
  obtain ⟨h3,h4⟩ := hj
  rw [Nat.mul_comm q c]
  by_cases hc : c≤L
  · have := Nat.mul_le_mul_right q hc; omega
  · have := Nat.mul_le_mul_right q (show L+1≤c by omega); omega

lemma Interior.shiftDown {q L a i : ℕ} (hi : Interior q L i) (ha : q*a < i) :
    Interior q (L-a) (i-q*a) := by
  obtain ⟨lo,up⟩ := hi
  have h : a≤L := by
    by_contra! hc
    have := Nat.mul_le_mul_right q (show L+1≤a by omega); nlinarith
  have he := congrArg (fun n : ℕ => n*q) (Nat.sub_add_cancel h)
  simp only [Nat.add_mul,Nat.one_mul] at *
  rw [Nat.mul_comm q a] at ha ⊢
  constructor <;> (try simp only [Nat.add_mul,Nat.one_mul]) <;> omega

def active (rev : Bool) (b j : ℕ) : Prop := if rev then b < 2*j ∧ j < b else b < j
instance (rev : Bool) (b j : ℕ) : Decidable (active rev b j) := by unfold active; infer_instance

def moving (rev : Bool) (b j : ℕ) := if rev then b-j else b+j
def gap (rev : Bool) (b j : ℕ) := if rev then 2*j-b else j-b

def fiberWeight (rev : Bool) (z : ℤ) (b j : ℕ) : ℤ :=
  if active rev b j then P z j * P (-z) (moving rev b j-1) *
    P z (gap rev b j) * P z (gap rev b j-1) else 0

lemma fiber_variation {p d b : ℕ} {z : ℤ} (hp : p.Prime)
    (hz : (p:ℤ)^d∣z) (hb : p^d∣b) (rev : Bool)
    (t : ℕ) (ht : t≤d) (L i j : ℕ)
    (hi : Interior (p^t) L (2*i)) (hj : Interior (p^t) L (2*j)) :
    fiberWeight rev z b i ≡ fiberWeight rev z b j [ZMOD (p:ℤ)^(d-t+1)] := by
  have ha : Interior (p^t) (L/2) i := half_to_block hi.1 hi.2
  have hk : Interior (p^t) (L/2) j := half_to_block hj.1 hj.2
  have hbt := (pow_dvd_pow p ht).trans hb
  obtain ⟨c,hc⟩ := (show p^t∣b from hbt)
  have side := block_side hbt ha hk
  have side2 := block_side hbt hi hj
  have ne (k : ℕ) (hh : Interior (p^t) (L/2) k) : b≠k := by
    intro e
    exact A363990LocalVariation.interior_not_dvd (pow_pos hp.pos t) hh.1 hh.2 (e ▸ hbt)
  have nia := ne i ha
  have nja := ne j hk
  have hs : active rev b i ↔ active rev b j := by
    cases rev <;> simp [active] <;> omega
  by_cases h : active rev b i
  · simp only [fiberWeight,if_pos h,if_pos (hs.mp h)]
    have hP := P_variation hp ht hz (by decide : 0≤1) ha hk
    cases rev with
    | false =>
      have h1 : b < i := h
      have h2 := side.mp h1
      rw [hc] at h1 h2
      have hm := P_variation hp ht (dvd_neg.mpr hz) (by decide : 1≤1) (ha.translate c) (hk.translate c)
      have hg := P_variation hp ht hz (by decide : 0≤1) (ha.shiftDown h1) (hk.shiftDown h2)
      have hf := P_variation hp ht hz (by decide : 1≤1) (ha.shiftDown h1) (hk.shiftDown h2)
      simpa only [moving,gap,Bool.false_eq_true,if_false,←hc,Nat.sub_zero,Nat.add_comm b] using
        (((hP.mul hm).mul hg).mul hf)
    | true =>
      have ⟨ha1,ha2⟩ : b<2*i ∧ i < b := h
      have ⟨hk1,hk2⟩ : b<2*j ∧ j < b := hs.mp h
      rw [hc] at ha1 ha2 hk1 hk2
      have hm := P_variation hp ht (dvd_neg.mpr hz) (by decide : 1≤1) (ha.reflect ha2) (hk.reflect hk2)
      have hg := P_variation hp ht hz (by decide : 0≤1) (hi.shiftDown ha1) (hj.shiftDown hk1)
      have hf := P_variation hp ht hz (by decide : 1≤1) (hi.shiftDown ha1) (hj.shiftDown hk1)
      simpa only [moving,gap,if_true,←hc,Nat.sub_zero] using (((hP.mul hm).mul hg).mul hf)
  · simp [fiberWeight,h,mt hs.mpr h]

def fiberTerm (rev : Bool) (z : ℤ) (b j : ℕ) : ℚ :=
  if active rev b j then lowTerm z j (if rev then b-j else b) else 0

lemma fiber_eq {p b j : ℕ} (hp : p.Prime) (hb : p∣b) (hj : ¬p∣j) (rev : Bool) (z : ℤ) :
    fiberTerm rev z b j = (-(z^2*E z b):ℤ) *
      ((fiberWeight rev z b j:ℚ)/(j*moving rev b j)) := by
  by_cases h : active rev b j
  · have jpos := nonzero_unit hj
    have extract (k : ℕ) (hk : 0<k) : ((E z k:ℤ):ℚ) =
        -(z:ℚ)*((P (-z) (k-1):ℤ):ℚ)/k := by
      apply (eq_div_iff (by exact_mod_cast hk.ne' : (k:ℚ)≠0)).mpr
      rw [mul_comm]
      exact_mod_cast E_mass_identity z hk
    cases rev with
    | false =>
      simp only [fiberTerm,fiberWeight,if_pos h,moving,gap,Bool.false_eq_true,if_false,
        lowTerm,Int.cast_mul,Int.cast_neg,Int.cast_pow]
      rw [extract (b+j) (by omega)]
      ring
    | true =>
      have ⟨h1,h2⟩ : b<2*j ∧ j < b := h
      simp only [fiberTerm,fiberWeight,if_pos h,moving,gap,if_true,
        lowTerm,Int.cast_mul,Int.cast_neg,Int.cast_pow,
        show b-j+j=b by omega, show j-(b-j)=2*j-b by omega]
      rw [extract (b-j) (by omega)]
      ring
  · simp [fiberTerm,fiberWeight,h]

lemma fiber_cancel {p r H b : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : 1≤r) (hz : (p:ℤ)^r∣z) (hH : p^r∣H) (hb : p∣b) (rev : Bool) :
    pDvdRat p (3*r) (∑ j ∈ (range H).filter (fun j => ¬p∣j), fiberTerm rev z b j) := by
  letI : Fact p.Prime := ⟨hp⟩
  let d := if b=0 then r else min r (padicValNat p b)
  have hdr : d≤r := by dsimp [d]; split <;> simp
  have hd : 1≤d := by
    by_cases e : b=0
    · simpa [d,e] using hr
    · have hh := (padicValNat_dvd_iff_le e).mp (show p^1∣b by simpa using hb)
      simp [d,e,hr,hh]
  have hbd : p^d∣b := by
    by_cases e : b=0
    · simp [e]
    · exact (padicValNat_dvd_iff_le e).mpr (by simp [d,e])
  have hm : (p:ℤ)^(r-d)∣E z b := by
    by_cases e : b=0
    · simp [d,e]
    · simpa only [d,if_neg e,show r-min r (padicValNat p b)=r-padicValNat p b by omega] using E_mass hp (Nat.pos_of_ne_zero e) hz
  let W := fiberWeight rev z b
  let sign : ℤ := if rev then -1 else 1
  have hfrac : pDvdRat p d (∑ j ∈ (range H).filter (fun j => ¬p∣j),
      (W j:ℚ)/(j*moving rev b j)) := by
    apply rat_sum_sub (g:=fun j => ((sign*W j:ℤ):ℚ)/((j:ℚ)*j))
    · intro j hj
      have hu := (mem_filter.mp hj).2
      by_cases h : active rev b j
      · apply frac_compare hp hu
        · cases rev with
          | false => exact fun hh => hu (by simpa [moving] using Nat.dvd_sub hh hb)
          | true =>
            have hh : j≤b := Nat.le_of_lt (show b<2*j ∧ j < b from h).2
            exact fun he => hu (by simpa [moving,Nat.sub_sub_self hh] using Nat.dvd_sub hb he)
        · have hz' : (p:ℤ)^d∣(b:ℤ) := by exact_mod_cast hbd
          cases rev with
          | false => simpa [sign,moving] using dvd_neg.mpr hz'
          | true =>
            have hh : j≤b := Nat.le_of_lt (show b<2*j ∧ j < b from h).2
            simpa [sign,moving,Nat.cast_sub hh] using hz'
      · simp [W,fiberWeight,h,pDvdRat_zero]
    · have hc := frac_unit_cancel hp hp5 hd ((pow_dvd_pow p hdr).trans hH) (fun j => sign*W j) id
        (by intro j _ hu; exact ⟨hu,by simp⟩) (by
          intro t _ ht L i j _ _ hi hj
          exact (Int.ModEq.refl sign).mul (fiber_variation hp ((pow_dvd_pow _ hdr).trans hz) hbd rev t ht L i j hi hj))
      simpa using hc
  have hcoef := dvd_neg.mpr (mul_dvd_mul (mul_dvd_mul hz hz) hm)
  rw [←pow_add,←pow_add,←sq] at hcoef
  have h := pDvdRat_mul (pDvdRat_of_int _ hcoef) hfrac
  rw [show r+r+(r-d)+d=3*r by omega,mul_sum] at h
  convert h using 1
  apply sum_congr rfl
  intro j hj
  exact fiber_eq hp hb (mem_filter.mp hj).2 rev z

lemma both_units {p r j i : ℕ} {z : ℤ} (hp : p.Prime) (hz : (p:ℤ)^r∣z)
    (hj : ¬p∣j) (hi : ¬p∣i) (hf : ¬p∣i+j) :
    pDvdRat p (3*r) (lowTerm z j i) := by
  letI : Fact p.Prime := ⟨hp⟩
  have mass (k : ℕ) (hu : ¬p∣k) : (p:ℤ)^r∣E z k := by
    have h0 := nonzero_unit hu
    have hv : padicValNat p k = 0 := by
      have ht := mt (padicValNat_dvd_iff_le h0.ne').mpr (show ¬p^1∣k by simpa using hu)
      omega
    simpa [hv] using E_mass hp h0 hz
  have hm := mul_dvd_mul (mul_dvd_mul hz (mass i hi)) (mass _ hf)
  rw [←pow_add,←pow_add,show r+r+r=3*r by omega] at hm
  have h := pDvdRat_mul (pDvdRat_of_int _ (dvd_mul_of_dvd_left hm
    (P z j*P z (j-i)*P z (j-i-1)))) (unit_inv hp hj)
  rw [Nat.add_zero] at h
  convert h using 1
  simp only [lowTerm,Int.cast_mul,div_eq_mul_inv]
  ring

lemma rows_partition {p H j : ℕ} (z : ℤ) (hj : j<H) (hu : ¬p∣j) :
    (row z j:ℚ) =
      (∑ b ∈ (range (2*H)).filter (fun b => p∣b), fiberTerm false z b j) +
      (∑ b ∈ (range (2*H)).filter (fun b => p∣b), fiberTerm true z b j) +
      ∑ i ∈ ((range j).filter (fun i => ¬p∣i)).filter (fun i => ¬p∣i+j), lowTerm z j i := by
  classical
  rw [row_low (nonzero_unit hu),←sum_filter_add_sum_filter_not (range j) (fun i => p∣i),
    ←sum_filter_add_sum_filter_not ((range j).filter (fun i => ¬p∣i)) (fun i => p∣i+j),
    ←add_assoc]
  congr 2
  · trans ∑ i ∈ (range j).filter (fun i => p∣i), fiberTerm false z i j
    · apply sum_congr rfl
      intro i hi
      simp [fiberTerm,active,mem_range.mp (mem_filter.mp hi).1]
    · apply sum_subset
      · intro i hi
        obtain ⟨hr,hp⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),hp⟩
      · intro i hi hn
        have h : ¬i<j := fun h => hn (mem_filter.mpr ⟨mem_range.mpr h,(mem_filter.mp hi).2⟩)
        simp [fiberTerm,active,h]
  · let S := (range (2*H)).filter (fun b => p∣b)
    trans ∑ b ∈ S.filter (fun b => active true b j), fiberTerm true z b j
    · apply sum_nbij' (fun i => i+j) (fun b => b-j)
      · intro i hi
        simp only [mem_filter,mem_range] at hi
        have hpos := nonzero_unit hi.1.2
        simp only [S,mem_filter,mem_range,active,if_true]
        exact ⟨⟨by omega,hi.2⟩,by omega,by omega⟩
      · intro b hb
        simp only [S,mem_filter,mem_range,active,if_true] at hb
        have he : b-j+j=b := by omega
        simp only [mem_filter,mem_range,he]
        exact ⟨⟨by omega,fun hd => hu (by simpa [Nat.sub_sub_self (by omega : j≤b)] using Nat.dvd_sub hb.1.2 hd)⟩,hb.1.2⟩
      · intro _ _; omega
      · intro b hb; have := (show b<2*j ∧ j < b from (mem_filter.mp hb).2); omega
      · intro i hi
        simp only [mem_filter,mem_range] at hi
        have := nonzero_unit hi.1.2
        simp [fiberTerm,active,show i+j<2*j by omega,show j < i+j by omega]
    · apply sum_subset (filter_subset _ _)
      intro b hb hn
      have hh : ¬active true b j := fun h => hn (mem_filter.mpr ⟨hb,h⟩)
      simp [fiberTerm,hh]

lemma unit_rows {p r H : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : 1≤r) (hz : (p:ℤ)^r∣z) (hH : p^r∣H) :
    (p:ℤ)^(3*r)∣ ∑ j ∈ (range H).filter (fun j => ¬p∣j), row z j := by
  apply int_dvd_of_pDvdRat
  rw [Int.cast_sum]
  let J := (range H).filter (fun j => ¬p∣j)
  let B := (range (2*H)).filter (fun b => p∣b)
  have hc (rev : Bool) : pDvdRat p (3*r) (∑ j ∈ J, ∑ b ∈ B, fiberTerm rev z b j) := by
    rw [sum_comm]
    apply pDvdRat_sum
    intro b hb
    exact fiber_cancel hp hp5 hr hz hH (mem_filter.mp hb).2 rev
  rw [sum_congr rfl (fun j hj => rows_partition z (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2)]
  simp only [sum_add_distrib]
  apply pDvdRat_add (pDvdRat_add (hc false) (hc true))
  apply pDvdRat_sum
  intro j hj
  apply pDvdRat_sum
  intro i hi
  exact both_units hp hz (mem_filter.mp hj).2 (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2

end
end OMA.S_oeis_a363984
namespace OMA.S_oeis_a363984
open Finset
lemma row_sum_step {p R N : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hz0 : z≠0) (hz : (p:ℤ)^R∣z) (hN : p^R∣N) :
    (∑ j ∈ range (N*p+1), row (z*p) j) ≡ (∑ j ∈ range (N+1), row z j)
      [ZMOD (p:ℤ)^(3*(R+1))] := by
  symm
  apply Int.modEq_iff_dvd.mpr
  rw [←sum_filter_add_sum_filter_not _ (fun j => p∣j),multiples_sum _ _ _ hp.pos (by decide),
    add_sub_right_comm,←sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro j _
    exact D_all hp hp5 hz0 hz
  · rw [sum_filter,sum_range_succ,if_neg (not_not_intro (dvd_mul_left p N)),add_zero,←sum_filter]
    apply unit_rows hp hp5 (by omega)
    · rw [pow_succ]; exact mul_dvd_mul hz dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hN dvd_rfl

theorem supercongruences :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      (a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [ZMOD (p : ℤ) ^ (3 * r)]) ∧
      (a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)]) := by
  intro p hp hp5 n r hn hr
  obtain ⟨R,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let N := n*p^R
  have hN : 0<N := Nat.mul_pos (by omega) (pow_pos hp.pos _)
  have hN' : 0<N*p := Nat.mul_pos hN hp.pos
  have hd : p^R∣N := dvd_mul_left _ _
  have hz : (p:ℤ)^R∣(N:ℤ) := by exact_mod_cast hd
  have ho := hp.odd_of_ne_two (by omega)
  have sign (k : ℕ) : (-1:ℤ)^(k*p)=(-1:ℤ)^k := by
    rw [Nat.mul_comm,pow_mul,ho.neg_one_pow]
  have sign' : (-1:ℤ)^(N*p-1)=(-1:ℤ)^(N-1) := by
    have h1 := congrArg (fun a : ℤ => a*(-1)) (sign N)
    have hn1 : N*p=(N*p-1)+1 := by omega
    have hn2 : N=(N-1)+1 := by omega
    conv at h1 => lhs; arg 1; rw [hn1,pow_succ]
    conv at h1 => rhs; arg 1; rw [hn2,pow_succ]
    simpa using h1
  simp only [Nat.succ_sub_one,pow_succ p R,←Nat.mul_assoc]
  change (a (N*p-1) ≡ a (N-1) [ZMOD _]) ∧ (a (N*p) ≡ a N [ZMOD _])
  constructor
  · rw [a_rows_neg _ hN',a_rows_neg _ hN,sign']
    simp only [Nat.cast_mul,←neg_mul]
    exact (Int.ModEq.refl _).mul (row_sum_step hp hp5 (neg_ne_zero.mpr (by exact_mod_cast hN.ne')) (dvd_neg.mpr hz) hd)
  · rw [a_rows_pos (N*p),a_rows_pos N,sign]
    simp only [Nat.cast_mul]
    exact (Int.ModEq.refl _).mul (row_sum_step hp hp5 (by exact_mod_cast hN.ne') hz hd)

end OMA.S_oeis_a363984

theorem OMA.solution : type_of% @OMA.S_oeis_a363984.main :=
  OMA.S_oeis_a363984.supercongruences
