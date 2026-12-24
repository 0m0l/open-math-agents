import OMAReductions.R_oeis_a233592_R1

-- Reduction oeis-a233592.R1.H1.R1 of step oeis-a233592.R1.H1
-- Credit: @SNHazelMak

namespace OMA.R_oeis_a233592_R1_H1_R1

def H1 : Prop := ∀ (m d n : ℕ) (w A B C D : ℕ → ℤ), 0 < d → d ≤ 2*m → 7 ≤ n → Odd n →
  w 0 = m → (∀ i < n, 0 < w i ∧ (i+1 < n → w i ≤ w (i+1))) →
  A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1 →
  (∀ i<n, A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
    C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) →
  let E := A n*D n+B n*C n
  let G := 2*B n*D n
  let H := 2*A n*C n
  let δ := |A n*D n-B n*C n|
  let t := G / δ
  let q := (H*t)/(E+δ)
  δ ∣ G → E+δ ∣ H*t → w (n-1) ≤ t → t < q →
  ((m^2+d:ℕ):ℤ)*C n*(C n*t+2*D n) = A n*(A n*t+2*B n) →
  ¬ Squarefree ((q.toNat+4)/Nat.gcd q.toNat 4) → d ∣ 2*m^2

def H2 : Prop := ∀ (m d n : ℕ) (w A B C D : ℕ → ℤ), 0 < d → d ≤ 2*m → 8 ≤ n → Even n →
  w 0 = m → (∀ i < n, 0 < w i ∧ (i+1 < n → w i ≤ w (i+1))) →
  A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1 →
  (∀ i<n, A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
    C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) →
  let E := A n*D n+B n*C n
  let G := 2*B n*D n
  let H := 2*A n*C n
  let δ := |A n*D n-B n*C n|
  let t := G / δ
  let q := (H*t)/(E+δ)
  δ ∣ G → E+δ ∣ H*t → w (n-1) ≤ t → t < q →
  ((m^2+d:ℕ):ℤ)*C n*(C n*t+2*D n) = A n*(A n*t+2*B n) →
  ¬ Squarefree ((q.toNat+4)/Nat.gcd q.toNat 4) → d ∣ 2*m^2

lemma common {A B C D t g k : ℤ}
    (reg : g*t = 2*B*D) (rad : k*C*(C*t+2*D) = A*(A*t+2*B)) :
    k*C*D*(B*C+g) = A*B*(A*D+g) := by
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination g*rad + (A^2-k*C^2)*reg

lemma odd_norm {A B C D t g k : ℤ} (hc : C ≠ 0)
    (det : A*D-B*C = -g) (reg : g*t = 2*B*D)
    (rad : k*C*(C*t+2*D) = A*(A*t+2*B)) :
    B^2*(k*C^2-A^2) = k*g^2 := by
  have e : k*D*(B*C+g) = A*B^2 := by
    apply mul_left_cancel₀ hc
    linear_combination common reg rad + A*B*det
  linear_combination A*e - k*(B*C+g)*det

lemma even_norm {A B C D t g k : ℤ} (ha : A ≠ 0)
    (det : A*D-B*C = g) (reg : g*t = 2*B*D)
    (rad : k*C*(C*t+2*D) = A*(A*t+2*B)) :
    D^2*(A^2-k*C^2) = g^2 := by
  have e : k*C*D^2 = B*(A*D+g) := by
    apply mul_left_cancel₀ ha
    linear_combination common reg rad + k*C*D*det
  linear_combination (A*D+g)*det - C*e

-- After the three inner digits c,d,e, every common divisor of d and ce
-- divides the final entry of either row, whatever its initial values r,t.
lemma row_dvd {c d e g : ℤ} (r t s : ℤ) (hd : g ∣ d) (hu : g ∣ c*e) :
    g ∣ (((r*c+t)*d+r*c)*e+(r*c+t)*d)*s+((r*c+t)*d+r*c)*e := by
  obtain ⟨i, hi⟩ := hd
  obtain ⟨j, hj⟩ := hu
  refine ⟨i*(r*c+t)*(e*s+s+e) + j*r*(s+1), ?_⟩
  linear_combination (r*c+t)*(e*s+s+e)*hi + r*(s+1)*hj

-- Work with the integral signed norm Z rather than extracting a square
-- factor of the radicand. Cancel the content of d and u = ce first.
lemma middle_dvd {d u v L Z : ℤ} (hd : 0 < d)
    (content : ∀ g : ℤ, g ∣ d → g ∣ u → g^2 ∣ Z)
    (norm : (u+d*v)^2 * Z = L*(d*u)^2) : d^2 ∣ Z := by
  let g : ℤ := Int.gcd d u
  obtain ⟨a, ha⟩ : g ∣ d := Int.gcd_dvd_left d u
  obtain ⟨b, hb⟩ : g ∣ u := Int.gcd_dvd_right d u
  obtain ⟨z, hz⟩ := content g ⟨a,ha⟩ ⟨b,hb⟩
  have gn : g ≠ 0 := by
    intro h
    rw [h, zero_mul] at ha
    exact hd.ne' ha
  have cop : IsCoprime a (b+a*v) := by
    refine ⟨Int.gcdA d u - v*Int.gcdB d u, Int.gcdB d u, ?_⟩
    apply mul_left_cancel₀ gn
    have h : g = d*Int.gcdA d u + u*Int.gcdB d u := Int.gcd_eq_gcd_ab d u
    linear_combination -h - Int.gcdA d u * ha - Int.gcdB d u * hb
  have eq : (b+a*v)^2 * z = L*(a*b)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 gn)
    rw [ha,hb,hz] at norm
    linear_combination norm
  have dv : a^2 ∣ (b+a*v)^2 * z := ⟨L*b^2, by linear_combination eq⟩
  obtain ⟨w, hw⟩ := cop.pow.dvd_of_dvd_mul_left dv
  exact ⟨w, by rw [ha,hz,hw]; ring⟩

lemma three_inner {c d e L Z : ℤ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hl : 0 < L) (bound : L < (d+1)^2)
    (content : ∀ g : ℤ, g ∣ d → g ∣ c*e → g^2 ∣ Z)
    (norm : (c*e+d*((c+1)*(e+1)))^2 * Z = L*(d*(c*e))^2) : False := by
  have dv := middle_dvd hd content norm
  have zp : 0 < Z := by
    apply (mul_pos_iff_of_pos_left (by positivity : 0 < (c*e+d*((c+1)*(e+1)))^2)).mp
    rw [norm]
    positivity
  have le := Int.le_of_dvd zp dv
  have big : (d+1)*(c*e) ≤ c*e+d*((c+1)*(e+1)) := by
    nlinarith
  have bad : L*(d*(c*e))^2 < (c*e+d*((c+1)*(e+1)))^2 * Z := by
    calc
      _ < (d+1)^2 * (d*(c*e))^2 := mul_lt_mul_of_pos_right bound (by positivity)
      _ = ((d+1)*(c*e))^2 * d^2 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) big 2) le
        (by positivity) (by positivity)
  exact bad.ne norm.symm

set_option maxHeartbeats 1200000 in
lemma four_suffix (i : ℕ) (w A B C D : ℕ → ℤ) (m k t : ℤ)
    (hm : 0 < m) (hk : 0 < k) (ku : k < (m+1)^2) (mc : m ≤ w i)
    (hw : ∀ j < i+4, 0 < w j ∧ (j+1 < i+4 → w j ≤ w (j+1)))
    (step : ∀ j < i+4, A (j+1)=A j*w j+B j ∧ B (j+1)=A j*w j ∧
      C (j+1)=C j*w j+D j ∧ D (j+1)=C j*w j)
    (start : (A i=m ∧ B i=m ∧ C i=1 ∧ D i=0) ∨
      ∃ b : ℤ, 0 < b ∧ A i=m*b+m ∧ B i=m*b ∧ C i=b ∧ D i=b)
    (reg : |A (i+4)*D (i+4)-B (i+4)*C (i+4)| * t = 2*B (i+4)*D (i+4))
    (rad : k*C (i+4)*(C (i+4)*t+2*D (i+4)) = A (i+4)*(A (i+4)*t+2*B (i+4))) :
    False := by
  let c := w i
  let d := w (i+1)
  let e := w (i+2)
  let s := w (i+3)
  have hc : 0 < c := (hw i (by omega)).1
  have hd : 0 < d := (hw (i+1) (by omega)).1
  have he : 0 < e := (hw (i+2) (by omega)).1
  have hs : 0 < s := (hw (i+3) (by omega)).1
  have md : m ≤ d := mc.trans ((hw i (by omega)).2 (by omega))
  obtain ⟨a1,b1,c1,d1⟩ := step i (by omega)
  obtain ⟨a2,b2,c2,d2⟩ := step (i+1) (by omega)
  obtain ⟨a3,b3,c3,d3⟩ := step (i+2) (by omega)
  obtain ⟨a4,b4,c4,d4⟩ := step (i+3) (by omega)
  have hA : A (i+4) = (((A i*c+B i)*d+A i*c)*e+(A i*c+B i)*d)*s+
      ((A i*c+B i)*d+A i*c)*e := by
    rw [a4,a3,b3,a2,b2,a1,b1]
  have hB : B (i+4) = (((A i*c+B i)*d+A i*c)*e+(A i*c+B i)*d)*s := by
    rw [b4,a3,a2,b2,a1,b1]
  have hC : C (i+4) = (((C i*c+D i)*d+C i*c)*e+(C i*c+D i)*d)*s+
      ((C i*c+D i)*d+C i*c)*e := by
    rw [c4,c3,d3,c2,d2,c1,d1]
  have hD : D (i+4) = (((C i*c+D i)*d+C i*c)*e+(C i*c+D i)*d)*s := by
    rw [d4,c3,c2,d2,c1,d1]
  have det : A (i+4)*D (i+4)-B (i+4)*C (i+4) =
      (A i*D i-B i*C i)*s*(d*(c*e)) := by
    rw [hA,hB,hC,hD]
    ring
  have content (g : ℤ) (gd : g ∣ d) (gu : g ∣ c*e) :
      g^2 ∣ (A (i+4))^2 ∧ g^2 ∣ (C (i+4))^2 := by
    rw [hA,hC]
    exact ⟨pow_dvd_pow_of_dvd (row_dvd _ _ _ gd gu) 2,
      pow_dvd_pow_of_dvd (row_dvd _ _ _ gd gu) 2⟩
  rcases start with ⟨a,b,f,h⟩ | ⟨r,hr,a,b,f,h⟩
  · have cp : 0 < C (i+4) := by rw [hC,f,h]; positivity
    have eq : A (i+4)*D (i+4)-B (i+4)*C (i+4) = -(m*s*(d*(c*e))) := by
      rw [det,a,b,f,h]
      ring
    rw [eq, abs_neg, abs_of_pos (by positivity : 0 < m*s*(d*(c*e)))] at reg
    have norm := odd_norm cp.ne' eq reg rad
    have entry : B (i+4) = m*s*(c*e+d*((c+1)*(e+1))) := by
      rw [hB,a,b]
      ring
    rw [entry] at norm
    apply three_inner (Z := k*C (i+4)^2-A (i+4)^2) hc hd he hk
    · exact ku.trans_le (pow_le_pow_left₀ (by positivity) (by omega) 2)
    · intro g gd gu
      obtain ⟨ga,gc⟩ := content g gd gu
      exact dvd_sub (dvd_mul_of_dvd_right gc k) ga
    · apply mul_left_cancel₀ (by positivity : (m*s)^2 ≠ 0)
      linear_combination norm
  · have ap : 0 < A (i+4) := by rw [hA,a,b]; positivity
    have eq : A (i+4)*D (i+4)-B (i+4)*C (i+4) = m*(r*s)*(d*(c*e)) := by
      rw [det,a,b,f,h]
      ring
    rw [eq, abs_of_pos (by positivity : 0 < m*(r*s)*(d*(c*e)))] at reg
    have norm := even_norm ap.ne' eq reg rad
    have entry : D (i+4) = r*s*(c*e+d*((c+1)*(e+1))) := by
      rw [hD,f,h]
      ring
    rw [entry] at norm
    apply three_inner (Z := A (i+4)^2-k*C (i+4)^2) hc hd he (pow_pos hm 2)
    · nlinarith
    · intro g gd gu
      obtain ⟨ga,gc⟩ := content g gd gu
      exact dvd_sub ga (dvd_mul_of_dvd_right gc k)
    · apply mul_left_cancel₀ (by positivity : (r*s)^2 ≠ 0)
      linear_combination norm

theorem main : H1 → H2 → OMA.R_oeis_a233592_R1.H1 := by
  intro oddCase evenCase m d n w A B C D hd hu hn
  by_cases large : 7 ≤ n
  · rcases Nat.even_or_odd n with he | ho
    · have h8 : 8 ≤ n := by obtain ⟨r,hr⟩ := he; omega
      exact evenCase m d n w A B C D hd hu h8 he
    · exact oddCase m d n w A B C D hd hu large ho
  intro first hw init step E G H δ t q ht _ _ _ rad _
  have reg : δ*t = G := Int.mul_ediv_cancel' ht
  have hm : 0 < (m:ℤ) := by omega
  have hk : 0 < ((m^2+d:ℕ):ℤ) := by positivity
  have ku : ((m^2+d:ℕ):ℤ) < ((m:ℤ)+1)^2 := by
    exact_mod_cast (show m^2+d < (m+1)^2 by nlinarith)
  have mc : (m:ℤ) ≤ w 1 := first ▸ (hw 0 (by omega)).2 (by omega)
  obtain ⟨a0,b0,c0,d0⟩ := init
  have one : A 1=m ∧ B 1=m ∧ C 1=1 ∧ D 1=0 := by
    simpa only [first,a0,b0,c0,d0,one_mul,zero_mul,add_zero,zero_add]
      using step 0 (by omega)
  have cases : n=5 ∨ n=6 := by omega
  rcases cases with rfl | rfl
  · exact False.elim (four_suffix 1 w A B C D m _ t hm hk ku mc hw step (.inl one) reg rad)
  · have mc' : (m:ℤ) ≤ w 2 := mc.trans ((hw 1 (by decide)).2 (by decide))
    apply False.elim
    refine four_suffix 2 w A B C D m _ t hm hk ku mc' hw step (.inr ?_) reg rad
    obtain ⟨a1,b1,c1,d1⟩ := one
    exact ⟨w 1,(hw 1 (by decide)).1,by
      simpa only [a1,b1,c1,d1,one_mul,add_zero] using step 1 (by decide)⟩

end OMA.R_oeis_a233592_R1_H1_R1
