import OMAReductions.R_oeis_a233592_R2_H2_R1

-- Reduction oeis-a233592.R2.H2.R1.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A233592

/-!
# Integer tests for a late constant Blazys tail

Write t_i = 1 + 1/r_{i+1}. If the first digit is m, then
sqrt k = m t_0. The next digit d_i takes t_{i+1} back to t_i
by the matrix [[d_i,1],[d_i,0]]. At a fixed point with digit q,
q t² = q t + 1. Comparing the rational and irrational coefficients
gives two integer equations on the product matrix.

For the larger-gap step these rule out a first hit at indices 0
through 3. At index 4 we also remove the entire family in which the
last digit equals twice the product of the second digit in the word
and one more than its first. The two remaining obstruction statements
are about positive integers only. They are open hypotheses.
-/

namespace OMA.R_oeis_a233592_R2_H2_R1_H2_R1

open OMA.S_oeis_a233592

private theorem separate {x : ℝ} (hx : Irrational x) {a b c d : ℕ}
    (h : (a:ℝ)*x+b = c*x+d) : a=c ∧ b=d := by
  have e : a = c := by
    by_contra bad
    apply hx.ne_rat (((d:ℚ)-b)/(a-c))
    push_cast
    have hne : (a:ℝ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast bad)
    exact (eq_div_iff hne).mpr (by linarith)
  subst c
  exact ⟨rfl,by exact_mod_cast add_left_cancel h⟩

/-- Compare coefficients after squaring the fractional linear relation. -/
private theorem coefficients {k m q A B C D : ℕ} {x t s : ℝ}
    (irr : Irrational x) (root : s^2 = k) (link : x = q*t)
    (rel : q*t^2=q*t+1)
    (eq : s*(C*t+D)=m*(A*t+B)) :
    k*(C*(C+2*D)) = m^2*(A*(A+2*B)) ∧
    k*(C^2+q*D^2) = m^2*(A^2+q*B^2) := by
  have sqe : (k:ℝ)*(C*t+D)^2=(m:ℝ)^2*(A*t+B)^2 := by
    rw [←root,←mul_pow,←mul_pow,eq]
  apply separate irr
  push_cast
  rw [link]
  linear_combination (q:ℝ)*sqe -
    ((k:ℝ)*C^2-(m:ℝ)^2*A^2)*rel

private theorem ratio {k m q A B C D : ℕ}
    (mk : 0 < m) (det : A*D ≠ B*C)
    (first : k*(C*(C+2*D)) = m^2*(A*(A+2*B)))
    (second : k*(C^2+q*D^2) = m^2*(A^2+q*B^2)) :
    q*(A*D+B*C+2*B*D)=2*A*C := by
  have elim : A*(A+2*B)*(C^2+q*D^2) = C*(C+2*D)*(A^2+q*B^2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m^2 by positivity)
    rw [← mul_assoc, ←first, mul_left_comm (m^2), ←second]
    ring
  have eq : (A*D)*(q*(A*D+B*C+2*B*D))+(B*C)*(2*A*C) =
      (A*D)*(2*A*C)+(B*C)*(q*(A*D+B*C+2*B*D)) := by
    linear_combination elim
  have ex := congrArg (fun n : ℕ => (n:ℤ)) eq
  push_cast at ex
  have zero : ((A:ℤ)*D-B*C)*(q*(A*D+B*C+2*B*D)-2*A*C) = 0 := by
    linear_combination ex
  have hne : (A:ℤ)*D - B*C ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast det)
  have ans := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hne)
  exact_mod_cast ans

/-- The inequality 2j < w is a strict separation of two continuants. -/
private theorem far {k m q A B C D : ℕ} (pos : 0 < C)
    (big : m^2*(q+4) < k*q)
    (first : k*(C*(C+2*D)) = m^2*(A*(A+2*B)))
    (qeq : q*(A*D+B*C+2*B*D)=2*A*C) : C+2*D < A := by
  have e : q*(A+2*B)*(C+2*D) = (q+4)*A*C := by
    linear_combination 2*qeq
  by_contra! small
  have bad : k*q*(C*(C+2*D)) ≤ m^2*(q+4)*(C*(C+2*D)) := by
    calc
      _ = m^2 * (q*(A+2*B)*A) := by rw [mul_right_comm k q, first]; ring
      _ ≤ m^2 * (q*(A+2*B)*(C+2*D)) := by gcongr
      _ = m^2 * ((q+4)*A*C) := by rw [e]
      _ ≤ m^2 * ((q+4)*(C+2*D)*C) := by gcongr
      _ = _ := by ring
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right big (by positivity))) bad

/-- Two digits after m would give a nonzero multiple of the second
digit strictly smaller than that digit. -/
private theorem no_two {a d q : ℕ} (ap : 0 < a) (dq : d < q)
    (eq : q*((a+1)*d*a + a*(a*d) + 2*a*a) = 2*((a+1)*d)*(a*d)) : False := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le dq.le
  have sp : 0 < s := by omega
  have E : d*(2*a+s*(2*a+1))+2*a*s = d*d := by
    apply Nat.eq_of_mul_eq_mul_left ap
    linear_combination eq
  have hp : 0<2*a*s := by positivity
  have le : 2*a+s*(2*a+1)<d := Nat.lt_of_mul_lt_mul_left (by omega : d*(2*a+s*(2*a+1))<d*d)
  have dv : d ∣ 2*a*s := (Nat.dvd_add_right (dvd_mul_right d _)).mp
    (E.symm ▸ dvd_mul_right d d)
  have := Nat.le_of_dvd hp dv
  nlinarith

/-- A divisibility obstruction for a full family of three-digit words.
For the last digit 2(a+1)e the integrality constraint reduces to
k a² L = m² (a+1)² (L-2), with L = (a+1)(e+1)+1 > m². -/
private theorem special {a e m k : ℕ} (mp : 0 < m) (ma : m ≤ a) (ae : a ≤ e)
    (eq : k*a^2*((a+1)*(e+1)+1) = m^2*(a+1)^2*((a+1)*e+a)) : False := by
  let L := (a+1)*(e+1)+1
  have big : m^2 < L := by unfold L; nlinarith
  have inc : 2 < L := by unfold L; nlinarith
  have cp : L.Coprime (a+1) := by simp [L,Nat.coprime_mul_left_add_left]
  have div : L ∣ 2*m^2 := by
    apply (cp.pow_right 2).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right (dvd_mul_left L (k*a^2))).mp
    have id : k*a^2*L + (a+1)^2*(2*m^2) = (m^2*(a+1)^2)*L := by
      unfold L
      linear_combination eq
    rw [id]
    exact dvd_mul_left _ _
  have E : L = 2*m^2 := by
    obtain ⟨d,hd⟩ := div
    rcases d with _|d
    · simp at hd
      omega
    rw [Nat.mul_succ] at hd
    by_cases d0 : d=0
    · simp [d0] at hd
      omega
    have := Nat.mul_le_mul_left L (show 1 ≤ d by omega)
    omega
  have small : k*a^2+(a+1)^2 = (a+1)^2*m^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < L by omega)
    have h : k*a^2*L + (a+1)^2*(2*m^2) = (m^2*(a+1)^2)*L := by
      unfold L
      linear_combination eq
    calc
      _ = k*a^2*L + (a+1)^2*(2*m^2) := by rw [←E]; ring
      _ = _ := by rw [h]; ring
  have pos : 1 < m^2 := by omega
  have cop : a.Coprime (a+1) := by simp [Nat.Coprime]
  have div2 : a^2 ∣ m^2-1 := by
    apply ((cop.pow_left 2).pow_right 2).dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,←small,Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have := Nat.le_of_dvd (by omega : 0 < m^2-1) div2
  have := Nat.pow_le_pow_left ma 2
  omega

private theorem three_family {a e d m k : ℕ}
    (mp : 0 < m) (ma : m ≤ a) (ae : a ≤ e) (ed : d = 2*(a+1)*e)
    (eq : let A := ((a+1)*e+a)*d
          let B := (a+1)*e
          let C := (a*e+a)*d
          let D := a*e
          k*(C*(C+2*D)) = m^2*(A*(A+2*B))) : False := by
  apply special (k:=k) mp ma ae
  have ep : 0 < e := by omega
  subst d
  dsimp only at eq
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*(a+1)*e*2*e*(e+1) by positivity)
  linear_combination eq

private theorem walk_step {s m a b c d u v t : ℝ}
    (rel : s*(c*t+d)=m*(a*t+b)) (recn : t*(u*v)=u*v+1) :
    s*((c+d)*u*v+c) = m*((a+b)*u*v+a) := by
  linear_combination (u*v)*rel - (s*c-m*a)*recn

private theorem digit_step {k : ℕ} (hk : 1≤k) (hs : ¬ IsSquare k) (i : ℕ) :
    r k i = (b k i:ℝ)*(1+1/r k (i+1)) := by
  have hd : (0:ℝ) < b k i := by exact_mod_cast Sykora.digit_pos hk hs i
  change r k i = (b k i:ℝ)*(1+1/((b k i:ℝ)/(r k i-b k i)))
  rw [one_div,inv_div,mul_add,mul_one,mul_div_cancel₀ _ hd.ne']
  ring

private theorem walk {k m : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (start : b k 0 = m)
    (d A B C D : ℕ → ℕ) (ed : ∀ i, (d i : ℝ) = b k (i+1))
    (init : A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
    (up : ∀ i, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) (n : ℕ) :
    let t := 1 + 1/r k (n+1)
    r k 0 * (C n*t + D n) = m*(A n*t+B n) := by
  induction n with
  | zero =>
    obtain ⟨ha,hb,hc,hd⟩ := init
    simpa [ha,hb,hc,hd,start] using digit_step hk hs 0
  | succ i ih =>
    dsimp only at ih ⊢
    obtain ⟨ha,hb,hc,hd⟩ := up i
    rw [ha,hb,hc,hd]
    push_cast
    apply walk_step ih
    rw [ed,←digit_step hk hs (i+1)]
    have p : 0 < r k (i+1) := lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs (i+1)).2
    field_simp

private theorem det {d A B C D : ℕ → ℕ} (pos : ∀ i, 0 < d i)
    (init : A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
    (up : ∀ i, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) (n : ℕ) :
    A n * D n ≠ B n * C n := by
  induction n with
  | zero => simp [init.1,init.2.1,init.2.2.1,init.2.2.2]
  | succ i ih =>
    obtain ⟨ha,hb,hc,hd⟩ := up i
    rw [ha,hb,hc,hd]
    intro e
    apply ih
    apply Nat.eq_of_mul_eq_mul_left (pos i)
    symm
    linear_combination e

private theorem positive_c {d C D : ℕ → ℕ} (pos : ∀ i, 0 < d i)
    (init : D 0=1) (up : ∀ i, C (i+1)=(C i+D i)*d i)
    (n : ℕ) : 0 < C (n+1) := by
  induction n with
  | zero => rw [up,init]; have := pos 0; positivity
  | succ n ih => rw [up]; exact Nat.mul_pos (by omega) (pos _)

private theorem first_hit {k q : ℕ} (hk : 1≤k) (hs : ¬ IsSquare k) (hq : 0 < q)
    (n : ℕ) (hit : r k (n+1)^2 = (q:ℝ)*(r k (n+1)+1))
    (before : r k n ^ 2 ≠ (q:ℝ)*(r k n+1)) :
    (b k n:ℝ) < q ∧ r k (n+1) = (q:ℝ)*(1+1/r k (n+1)) ∧
    (q:ℝ)*(1+1/r k (n+1))^2 = q*(1+1/r k (n+1))+1 := by
  let x := r k (n+1)
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs _).2
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  change x^2=(q:ℝ)*(x+1) at hit
  have link : x=q*(1+1/x) := by field_simp; nlinarith only [hit]
  have lo : (q:ℝ)<x := by nlinarith
  have hi : x < (q:ℝ)+1 := by nlinarith
  have digit : b k (n+1) = q := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨lo.le,hi⟩
  refine ⟨?_,link,?_⟩
  · have le := (Sykora.digit_mono hk hs (Nat.le_succ n)).trans_eq digit
    have ne : b k n ≠ (q:ℤ) := by
      intro eq
      have e : r k n = x := by rw [digit_step hk hs n,eq,Int.cast_natCast]; exact link.symm
      exact before (by rw [e]; exact hit)
    exact_mod_cast lt_of_le_of_ne le ne
  · change (q:ℝ)*(1+1/x)^2=q*(1+1/x)+1
    rw [sq,←mul_assoc,←link]
    field_simp

private theorem word {k q m : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (mp : 0 < m)
    (digit : b k 0 = m) (hq : 0 < q) (big : m^2*(q+4) < k*q)
    (hit : ∃ i, r k i ^ 2 = (q:ℝ)*(r k i + 1)) :
    ∃ (n : ℕ) (d A B C D : ℕ → ℕ),
      Monotone d ∧ m ≤ d 0 ∧ 0 < n ∧ d (n-1) < q ∧
      (A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1) ∧
      (∀ i, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
        C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) ∧
      C n + 2*D n < A n ∧
      q*(A n*D n+B n*C n+2*B n*D n)=2*A n*C n ∧
      k*(C n*(C n+2*D n))=m^2*(A n*(A n+2*B n)) := by
  classical
  let i := Nat.find hit
  have eq : r k i ^ 2 = (q:ℝ)*(r k i+1) := Nat.find_spec hit
  have sq0 : r k 0 ^ 2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  have nz : i ≠ 0 := by
    intro hi
    rw [hi,sq0] at eq
    have e : (q:ℝ)*r k 0+q=(0:ℕ)*r k 0+k := by push_cast; linarith
    have := (separate (Sykora.orbit hk hs 0).1 e).1
    omega
  obtain ⟨n,ei⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [ei] at eq
  have prev : r k n ^ 2 ≠ (q:ℝ)*(r k n+1) := by
    exact Nat.find_min hit (show n < i by omega)
  obtain ⟨small,link,rel⟩ := first_hit hk hs hq n eq prev
  let d := fun l : ℕ => (b k (l+1)).toNat
  have cast (l : ℕ) : (d l:ℤ) = b k (l+1) :=
    Int.toNat_of_nonneg (Sykora.digit_pos hk hs _).le
  have castR (l : ℕ) : (d l : ℝ) = b k (l+1) := by exact_mod_cast cast l
  have pos (l : ℕ) : 0 < d l := by
    have := cast l
    have := Sykora.digit_pos hk hs (l+1)
    omega
  have mono : Monotone d := by
    intro x y h
    exact Int.toNat_le_toNat (Sykora.digit_mono hk hs (Nat.succ_le_succ h))
  have first : m ≤ d 0 := by
    have := Sykora.digit_mono hk hs (show 0 ≤ 0+1 by omega)
    have := cast 0
    omega
  let M := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (1,0,0,1)
    (fun l v => ((v.1+v.2.1)*d l,v.1,(v.2.2.1+v.2.2.2)*d l,v.2.2.1))
  let A := fun l => (M l).1
  let B := fun l => (M l).2.1
  let C := fun l => (M l).2.2.1
  let D := fun l => (M l).2.2.2
  have init : A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1 := ⟨rfl,rfl,rfl,rfl⟩
  have up (l : ℕ) : A (l+1)=(A l+B l)*d l ∧ B (l+1)=A l ∧
      C (l+1)=(C l+D l)*d l ∧ D (l+1)=C l := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨eq₁,eq₂⟩ := coefficients (Sykora.orbit hk hs (n+1)).1 sq0 link rel
    (walk hk hs digit d A B C D castR init up n)
  have qeq := ratio mp (det pos init up n) eq₁ eq₂
  have np : 0 < n := by
    by_contra! hn
    have : n=0 := by omega
    rw [this,init.1,init.2.1,init.2.2.1] at eq₁
    simp at eq₁
    exact (show 0 < m^2 by positivity).ne eq₁
  have cp : 0 < C n := by
    simpa only [Nat.sub_add_cancel np] using
      positive_c (C:=C) (D:=D) pos init.2.2.2 (fun l => (up l).2.2.1) (n-1)
  have lt : d (n-1) < q := by
    have h : (d (n-1):ℝ) < q := by rw [castR,Nat.sub_add_cancel np];exact small
    exact_mod_cast h
  exact ⟨n,d,A,B,C,D,mono,first,np,lt,init,up,far cp big eq₁ qeq,qeq,eq₁⟩

private theorem geometry {k q c j m w : ℕ}
    (fac : c^2*k = j^2*(q*(q+4))) (eq : c*m+w = j*(q+2)) (high : 2*j < w) :
    m^2*(q+4) < k*q := by
  have sep : c*m < j*q := by nlinarith
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (c^2))
  calc
    _ = (c*m)^2*(q+4) := by ring
    _ < (j*q)^2*(q+4) := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left sep (by decide)) (by omega)
    _ = c^2*(k*q) := by rw [←mul_assoc,fac];ring

/-- The unclassified triples. A possible fourth-index hit must pass
both a test for the half-digit h and a test for the radicand. -/
def H1 : Prop :=
  ∀ a e d : ℕ, 0 < a → a ≤ e → e ≤ d → 2*a < d → d ≠ 2*(a+1)*e →
    let U := (a+1)*e+a
    (∃ h : ℕ, d < 2*h ∧
      h*(e*((2*U+1)*d+2*(a+1)*e)) = d^2*U*(e+1)) →
    ∀ m : ℕ, 0 < m → m ≤ a →
      ¬ a^2*(e+1)*(d*(e+1)+2*e) ∣ m^2*U*(d*U+2*(a+1)*e)

/-- Longer words. The recurrence uses four integer registers and
can be evaluated without any quadratic surds or floor operations. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ d A B C D : ℕ → ℕ,
    Monotone d → 0 < d 0 →
    (A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1) →
    (∀ i < n, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) →
    C n + 2*D n < A n →
    (∃ h : ℕ, d (n-1) < 2*h ∧
      h*(A n*D n+B n*C n+2*B n*D n)=A n*C n) →
    ∀ m : ℕ, 0 < m → m ≤ d 0 →
      ¬ C n*(C n+2*D n) ∣ m^2*(A n*(A n+2*B n))

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_oeis_a233592_R2_H2_R1.H2 := by
  intro triples long q c u j m w ev c8 cq _ _ _ _ fac _ _ _ lo hi ew high _ _ i hit
  let k := j^2*u
  let t := k-m^2
  have kd : k = m^2+t := (Nat.add_sub_of_le lo.le).symm
  have mp : 0 < m := by
    change m^2 < k at lo
    change k < (m+1)^2 at hi
    by_contra! bad
    rw [show m=0 by omega] at lo hi
    norm_num at lo hi
    omega
  have tp : 0 < t := Nat.sub_pos_of_lt lo
  have tu : t ≤ 2*m := by
    change k < (m+1)^2 at hi
    nlinarith only [kd,hi]
  have hk : 1 ≤ k := by omega
  have hs : ¬ IsSquare k := by rw [kd]; exact Sykora.nonsquare tp tu
  have digit : b k 0 = m := by rw [kd];exact Sykora.first_digit tp tu
  have scale : c^2*k = j^2*(q*(q+4)) := by rw [←fac];unfold k;ring
  have big := geometry scale ew high
  obtain ⟨n,d,A,B,C,D,mono,ma,np,last,init,up,gap,terminal,eq⟩ :=
    word hk hs mp digit (by omega : 0 < q) big ⟨i,hit⟩
  have ap : 0 < d 0 := by omega
  have half : ∃ h : ℕ, d (n-1) < 2*h ∧
      h*(A n*D n+B n*C n+2*B n*D n)=A n*C n := by
    obtain ⟨h,rfl⟩ := ev
    rw [add_mul, mul_assoc 2 (A n) (C n)] at terminal
    exact ⟨h,by omega,by omega⟩
  by_cases many : 4 ≤ n
  · apply long n many d A B C D mono ap init (fun l _ => up l) gap half m mp ma
    exact ⟨k,by rw [←eq,mul_comm k]⟩
  obtain ⟨a0,b0,c0,d0⟩ := init
  obtain ⟨a1,b1,c1,d1⟩ := up 0
  simp only [a0,b0,c0,d0,zero_add,add_zero,one_mul] at a1 b1 c1 d1
  obtain ⟨a2,b2,c2,d2⟩ := up 1
  simp only [a1,b1,c1,d1,add_zero] at a2 b2 c2 d2
  obtain ⟨a3,b3,c3,d3⟩ := up 2
  simp only [a2,b2,c2,d2] at a3 b3 c3 d3
  rcases (by omega : n=1 ∨ n=2 ∨ n=3) with rfl|rfl|rfl
  · rw [c1,d1,a1] at gap
    omega
  · rw [a2,b2,c2,d2] at terminal
    exact no_two ap last terminal
  · rw [a3,b3,c3,d3] at eq
    have ae := mono (show 0 ≤ 1 by decide)
    have ed := mono (show 1 ≤ 2 by decide)
    by_cases family : d 2 = 2*(d 0+1)*d 1
    · exact three_family mp ma ae family eq
    have size : 2*d 0 < d 2 := by
      rw [a3,c3,d3] at gap
      exact Nat.lt_of_mul_lt_mul_left (by nlinarith only [gap] : d 1*(2*d 0) < d 1*d 2)
    refine triples (d 0) (d 1) (d 2) ap ae ed size family ?_ m mp ma ?_
    swap
    · refine ⟨k,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < d 2 by omega)
      symm
      linear_combination eq
    · obtain ⟨h,lt,e⟩ := half
      rw [a3,b3,c3,d3] at e
      refine ⟨h,lt,?_⟩
      apply Nat.eq_of_mul_eq_mul_left ap
      linear_combination e

end OMA.R_oeis_a233592_R2_H2_R1_H2_R1
