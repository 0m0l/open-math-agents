import OMAReductions.R_arxiv_2012_06160_R1

/-!
# The exact power of two in a primitive zero

Reduction arxiv-2012.06160.R1.H2.R1 of step arxiv-2012.06160.R1.H2
Credit: @cngilliland

Write d = 2m - 1. For three odd coordinates the complete homogeneous
polynomial has the same two-part as m. For exactly one even coordinate x,
a zero forces x and m times the sum of the other coordinates to have the
same two-part. This is expressed by equality after multiplication by odd
integers, so the remaining cases use integer arithmetic alone.

The key identity doubles m in the alternating numerator. The correction is
a product of two power differences, so it gains at least two factors of two
after removing the Vandermonde, whereas the leading term gains just one.
-/

namespace OMA.R_arxiv_2012_06160_R1_H2_R1

private def alt (m : ℕ) (x y z : ℤ) :=
  x^(2*m+1)*(y-z) + y^(2*m+1)*(z-x) + z^(2*m+1)*(x-y)

private def det (x y z : ℤ) := (x-y)*(x-z)*(y-z)

private lemma alt_base (m : ℕ) {x y z : ℤ} (hx : Odd x) (hy : Odd y) (hz : Odd z) :
    ∃ t : ℤ, alt m x y z = det x y z * t ∧ Even (t-m) := by
  induction m with
  | zero => exact ⟨0, by simp [alt]; ring, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, he⟩ := ih
    obtain ⟨r,hr⟩ : (y-z) ∣ y^(2*n+1)-z^(2*n+1) := sub_dvd_pow_sub_pow y z _
    refine ⟨x^2*t + (x+y)*r + z^(2*n+1), ?_, ?_⟩
    · unfold alt det at *
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add, pow_add y, pow_add z]
      linear_combination x^2 * ht + (x-y)*(x-z)*(x+y)*hr
    · have h₁ := ((hx.pow (n := 2)).sub_odd (show Odd (1:ℤ) by simp)).mul_right t
      have h₂ := (hx.add_odd hy).mul_right r
      have h₃ := (hz.pow (n := 2*n+1)).sub_odd (show Odd (1:ℤ) by simp)
      push_cast
      rw [show x^2*t + (x+y)*r + z^(2*n+1) - ((n:ℤ)+1) =
        ((x^2-1)*t + (t-n) + (x+y)*r) + (z^(2*n+1)-1) by ring]
      exact ((h₁.add he).add h₂).add h₃

private lemma pair_base (m : ℕ) {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    ∃ t : ℤ, x^(2*m)-y^(2*m) = (x-y)*(x+y)*t ∧ Even (t-m) := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨x^2*t+y^(2*n), ?_, ?_⟩
    · rw [mul_add, mul_one, pow_add, pow_add y]
      linear_combination x^2 * ht
    · have h₁ := ((hx.pow (n := 2)).sub_odd (show Odd (1:ℤ) by simp)).mul_right t
      have h₂ := (hy.pow (n := 2*n)).sub_odd (show Odd (1:ℤ) by simp)
      push_cast
      rw [show x^2*t+y^(2*n) - ((n:ℤ)+1) =
        (x^2-1)*t + (t-n) + (y^(2*n)-1) by ring]
      exact (h₁.add he).add h₂

private lemma half_sum (m : ℕ) {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    ∃ t : ℤ, Odd t ∧ x^(2*m)+y^(2*m) = 2*t := by
  obtain ⟨u,hu⟩ := hx.pow (n := m)
  obtain ⟨v,hv⟩ := hy.pow (n := m)
  refine ⟨2*(u^2+u+v^2+v)+1, ⟨_,rfl⟩, ?_⟩
  rw [mul_comm 2 m, pow_mul, pow_mul y, hu, hv]
  ring

private lemma doubling (m : ℕ) (x y z : ℤ) :
    alt (m+m) x y z = (x^(2*m)+y^(2*m))*alt m x y z +
      z*(x-y)*(x^(2*m)-z^(2*m))*(y^(2*m)-z^(2*m)) := by
  unfold alt
  rw [mul_add]
  simp only [pow_succ, pow_add]
  ring

/-- For odd inputs, the divided difference and the geometric rows after
removing the sum of the inputs have exactly the same two-part as m. -/
private lemma dyadic (m : ℕ) (hm : 0 < m) :
    ∃ k q : ℤ, (m:ℤ) = k*q ∧ Odd q ∧
    (∀ x y : ℤ, Odd x → Odd y → ∃ v : ℤ, Odd v ∧
      x^(2*m)-y^(2*m) = (x-y)*(x+y)*k*v) ∧
    (∀ x y z : ℤ, Odd x → Odd y → Odd z → ∃ t : ℤ, Odd t ∧
      alt m x y z = det x y z * k * t) := by
  rcases Nat.even_or_odd m with ⟨n,rfl⟩ | ho
  · obtain ⟨k,q,eq,hq,row,tri⟩ := dyadic n (by omega)
    refine ⟨2*k,q,by push_cast; rw [eq]; ring,hq,?_,?_⟩
    · intro x y hx hy
      obtain ⟨u,hu,eu⟩ := half_sum n hx hy
      obtain ⟨v,hv,ev⟩ := row x y hx hy
      refine ⟨v*u,hv.mul hu,?_⟩
      rw [mul_add, pow_add, pow_add y]
      linear_combination (x^(2*n)+y^(2*n)) * ev + ((x-y)*(x+y)*k*v) * eu
    · intro x y z hx hy hz
      obtain ⟨u,hu,eu⟩ := half_sum n hx hy
      obtain ⟨v,hv,ev⟩ := tri x y z hx hy hz
      obtain ⟨r,_,er⟩ := row x z hx hz
      obtain ⟨s,_,es⟩ := row y z hy hz
      obtain ⟨a,ha⟩ := hx.add_odd hz
      refine ⟨u*v + (y+z)*(a*z*k*r*s),
        (hu.mul hv).add_even ((hy.add_odd hz).mul_right _), ?_⟩
      rw [doubling, eu, ev, er, es, ha]
      unfold det
      ring
  · have h : Odd (m:ℤ) := (Int.odd_coe_nat _).mpr ho
    refine ⟨1,m, by simp, h, ?_, ?_⟩
    · intro x y hx hy
      obtain ⟨v,hv,he⟩ := pair_base m hx hy
      exact ⟨v, by simpa using he.add_odd h, by simpa using hv⟩
    · intro x y z hx hy hz
      obtain ⟨v,hv,he⟩ := alt_base m hx hy hz
      exact ⟨v, by simpa using he.add_odd h, by simpa using hv⟩
termination_by m
decreasing_by omega

private lemma slopes {x y z : ℤ} {m : ℕ} (h : alt m x y z = 0) :
    x*(x^(2*m)-z^(2*m))*(y-z) = y*(y^(2*m)-z^(2*m))*(x-z) := by
  unfold alt at h
  simp only [pow_succ] at h
  linear_combination h

private lemma two_even {x y z : ℤ} {m : ℕ} (hm : 0 < m)
    (hx : Even x) (hy : Odd y) (hz : Even z) (hne : x ≠ z)
    (h : alt m x y z = 0) : False := by
  obtain ⟨r,hr⟩ : (x-z) ∣ x^(2*m)-z^(2*m) := sub_dvd_pow_sub_pow _ _ _
  have s := slopes h
  rw [hr] at s
  have t : x*(r*(y-z)) = y*(y^(2*m)-z^(2*m)) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination s
  have e := hx.mul_right (r*(y-z))
  rw [t] at e
  exact Int.not_even_iff_odd.mpr
    (hy.mul (hy.pow.sub_even (hz.pow_of_ne_zero (by omega)))) e

private lemma single_even {x y z : ℤ} {m : ℕ} (hm : 0 < m)
    (hx : Even x) (hy : Odd y) (hz : Odd z) (hne : y ≠ z)
    (h : alt m x y z = 0) :
    ∃ u v : ℤ, Odd u ∧ Odd v ∧ x*u = (m:ℤ)*(y+z)*v := by
  obtain ⟨k,q,eq,hq,row,-⟩ := dyadic m hm
  obtain ⟨r,ho,hr⟩ := row y z hy hz
  have s := slopes h
  rw [hr] at s
  refine ⟨(x^(2*m)-z^(2*m))*q, y*r*(x-z),
    ((hx.pow_of_ne_zero (by omega : 2*m ≠ 0)).sub_odd hz.pow).mul hq,
    (hy.mul ho).mul (hx.sub_odd hz), ?_⟩
  rw [eq]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination q*s

private lemma rotate {m : ℕ} {x y z : ℤ} (h : alt m x y z = 0) :
    alt m y z x = 0 := by
  unfold alt at *
  linear_combination h

private lemma swap {m : ℕ} {x y z : ℤ} (h : alt m x y z = 0) :
    alt m y x z = 0 := by
  unfold alt at *
  linear_combination -h

private lemma three_odd {m : ℕ} {x y z : ℤ} (hm : 0 < m)
    (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : alt m x y z = 0) : False := by
  obtain ⟨k,q,eq,-,-,tri⟩ := dyadic m hm
  obtain ⟨v,hv,ev⟩ := tri x y z hx hy hz
  have hk : k ≠ 0 := by
    intro e
    rw [e,zero_mul] at eq
    omega
  have hn : v ≠ 0 := by
    rw [Int.odd_iff] at hv
    omega
  have hd : det x y z ≠ 0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz)
  exact (mul_ne_zero (mul_ne_zero hd hk) hn) (ev.symm.trans h)

/-- The middle coordinate carries the even factor. -/
def H1 : Prop := ∀ (m : ℕ) (a b c : ℤ), 4 ≤ m → IsCoprime a b →
    0 < b → b < a → a < c → (m = 4 → (3:ℤ) ∣ a*b*c ∧ (9:ℤ) ∣ a+b-c) →
    2*(c-a) < b → c^(2*m) < 2*(2*(m:ℤ)+1)*a^(2*m) →
    (2*b ≤ a → (2*(m:ℤ)-1)*(c-a) < 4*b) →
    Even a → Odd b → Odd c →
    (∃ u v : ℤ, Odd u ∧ Odd v ∧ a*u = (m:ℤ)*(c-b)*v) →
    (a-b)*c^(2*m+1) ≠ (b+c)*a^(2*m+1)-(a+c)*b^(2*m+1)

/-- The smallest coordinate carries the even factor. -/
def H2 : Prop := ∀ (m : ℕ) (a b c : ℤ), 4 ≤ m → IsCoprime a b →
    0 < b → b < a → a < c → (m = 4 → (3:ℤ) ∣ a*b*c ∧ (9:ℤ) ∣ a+b-c) →
    2*(c-a) < b → c^(2*m) < 2*(2*(m:ℤ)+1)*a^(2*m) →
    (2*b ≤ a → (2*(m:ℤ)-1)*(c-a) < 4*b) →
    Even b → Odd a → Odd c →
    (∃ u v : ℤ, Odd u ∧ Odd v ∧ b*u = (m:ℤ)*(c-a)*v) →
    (a-b)*c^(2*m+1) ≠ (b+c)*a^(2*m+1)-(a+c)*b^(2*m+1)

/-- The largest coordinate carries the even factor. -/
def H3 : Prop := ∀ (m : ℕ) (a b c : ℤ), 4 ≤ m → IsCoprime a b →
    0 < b → b < a → a < c → (m = 4 → (3:ℤ) ∣ a*b*c ∧ (9:ℤ) ∣ a+b-c) →
    2*(c-a) < b → c^(2*m) < 2*(2*(m:ℤ)+1)*a^(2*m) →
    (2*b ≤ a → (2*(m:ℤ)-1)*(c-a) < 4*b) →
    Even c → Odd a → Odd b →
    (∃ u v : ℤ, Odd u ∧ Odd v ∧ c*u = (m:ℤ)*(a+b)*v) →
    (a-b)*c^(2*m+1) ≠ (b+c)*a^(2*m+1)-(a+c)*b^(2*m+1)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2012_06160_R1.H2 := by
  intro A B C d a b c hd hodd hab hb hba hac special gap bound small zero
  obtain ⟨k,hk⟩ := hodd
  let m := k+1
  have hm : 4 ≤ m := by unfold m; omega
  have hm0 : 0 < m := by omega
  have hd1 : d+1 = 2*m := by omega
  have hd2 : d+2 = 2*m+1 := by omega
  have e : (a-b)*c^(2*m+1) = (b+c)*a^(2*m+1)-(a+c)*b^(2*m+1) := by
    have h := OMA.R_arxiv_2012_06160_R1.odd_equation (show Odd d from ⟨k,hk⟩) zero
    rw [hd2] at h
    exact_mod_cast h
  have eq : alt m a b (-c) = 0 := by
    unfold alt
    rw [show (-c)^(2*m+1) = -(c^(2*m+1)) from
      (show Odd (2*m+1) from ⟨m,rfl⟩).neg_pow c]
    linear_combination -e
  have sp (h : m=4) := special (by omega)
  have g : 2*(c-a) < b := by exact_mod_cast gap
  have u : c^(2*m) < 2*(2*(m:ℤ)+1)*a^(2*m) := by
    rw [hd1,hd2] at bound
    exact_mod_cast bound
  have l (h : 2*b ≤ a) : (2*(m:ℤ)-1)*(c-a) < 4*b := by
    have hh := small (by exact_mod_cast h)
    rw [hd2] at hh
    have hh' : (2*(m:ℤ)+1)*(c-a) < 2*(2*b+(c-a)) := by exact_mod_cast hh
    linarith
  have ac : a ≠ -c := by omega
  have bc : b ≠ -c := by omega
  rcases Int.even_or_odd a with ea|oa <;> rcases Int.even_or_odd b with eb|ob
  · obtain ⟨r,s,h⟩ := hab
    exact Int.not_even_one (h ▸ (ea.mul_left r).add (eb.mul_left s))
  · rcases Int.even_or_odd c with ec|oc
    · exact two_even hm0 ea ob ec.neg ac eq
    obtain ⟨r,s,hr,hs,he⟩ := single_even hm0 ea ob oc.neg bc eq
    exact A m a b c hm hab hb hba hac sp g u l ea ob oc
      ⟨r,-s,hr,hs.neg,by rw [he]; ring⟩ e
  · rcases Int.even_or_odd c with ec|oc
    · exact two_even hm0 eb oa ec.neg bc (swap eq)
    obtain ⟨r,s,hr,hs,he⟩ := single_even hm0 eb oa oc.neg ac (swap eq)
    exact B m a b c hm hab hb hba hac sp g u l eb oa oc
      ⟨r,-s,hr,hs.neg,by rw [he]; ring⟩ e
  · rcases Int.even_or_odd c with ec|oc
    · obtain ⟨r,s,hr,hs,he⟩ :=
        single_even hm0 ec.neg oa ob hba.ne' (rotate (rotate eq))
      exact C m a b c hm hab hb hba hac sp g u l ec oa ob
        ⟨r,-s,hr,hs.neg,by linear_combination -he⟩ e
    exact three_odd hm0 oa ob oc.neg hba.ne' ac bc eq

end OMA.R_arxiv_2012_06160_R1_H2_R1

