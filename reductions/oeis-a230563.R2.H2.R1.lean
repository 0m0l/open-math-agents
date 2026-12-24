import OMAReductions.R_oeis_a230563_R2

-- Reduction oeis-a230563.R2.H2.R1 of step oeis-a230563.R2.H2
-- Credit: @kumagi

/-!
# A width bound for colliding triples

Expand at the maximum w, so the alternating second- and third-order
remainders are bounded throughout the entire interval. A first moment
imbalance forces a quadratic bound in the width. At equal first moments
a recurrence orders all lower moments strictly from degree two onward.
This gives a cubic bound and a single sign transition under translation.
All bounds are proved here. The two residual arithmetic questions remain open.
-/

namespace OMA.R_oeis_a230563_R2_H2_R1

/-- The first remainder A and the next remainder B add up to the
quadratic term. Multiplication by t gives recurrences with positive
forcing terms, so no analytic Taylor theorem is needed. -/
lemma expansion (w t : ℤ) (ht : 0 ≤ t) (hw : t ≤ w) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : ℤ, 0 ≤ A ∧ 0 ≤ B ∧
      2*w^2*t^n + 2*w*n*(w-t)*w^n = 2*w^2*w^n + A ∧
      A+B = n*((n:ℤ)-1)*(w-t)^2*w^n ∧
      3*w*B ≤ n*((n:ℤ)-1)*((n:ℤ)-2)*(w-t)^3*w^n := by
  have hw0 := ht.trans hw
  have h : 0 ≤ w-t := by omega
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨2*(w-t)^2*w^2,0,by positivity,by simp,?_,?_,?_⟩ <;> norm_num
    ring
  | succ n hn ih =>
    obtain ⟨A,B,hA,hB,he,hs,hb⟩ := ih
    have hn' : 0 ≤ (n:ℤ)-1 := by omega
    refine ⟨t*A+2*w*n*(w-t)^2*w^n, t*B+n*((n:ℤ)-1)*(w-t)^3*w^n,
      by positivity,by positivity,?_,?_,?_⟩
    · push_cast
      rw [pow_succ t, pow_succ w]
      linear_combination t*he
    · push_cast
      rw [pow_succ w]
      linear_combination t*hs
    · push_cast
      rw [pow_succ w]
      have extra : 0 ≤ 3*w*(w-t)*B := by positivity
      linear_combination w*hb + extra

/-- Simultaneous remainder bounds at three points. -/
lemma triple (w H x y z : ℤ) (n : ℕ) (hn : 7 ≤ n)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ w) (hh : w-x ≤ H) :
    ∃ A B : ℤ, 0 ≤ A ∧ 0 ≤ B ∧
      2*w^2*(x^n+y^n+z^n) + 2*w*n*(3*w-(x+y+z))*w^n = 6*w^2*w^n + A ∧
      A+B = n*((n:ℤ)-1)*((w-x)^2+(w-y)^2+(w-z)^2)*w^n ∧
      A ≤ 3*n*((n:ℤ)-1)*H^2*w^n ∧
      3*w*B ≤ 3*n*((n:ℤ)-1)*((n:ℤ)-2)*H^3*w^n := by
  obtain ⟨a,b,ha,hb,he,hs,hb'⟩ := expansion w x hx (by omega) n (by omega)
  obtain ⟨c,d,hc,hd,hf,ht,hd'⟩ := expansion w y (by omega) (by omega) n (by omega)
  obtain ⟨e,f,hi,hj,hg,hu,hj'⟩ := expansion w z (by omega) hz n (by omega)
  have hw : 0 ≤ w := by omega
  have hn1 : 0 ≤ (n:ℤ)-1 := by omega
  have hn2 : 0 ≤ (n:ℤ)-2 := by omega
  have bound (k : ℕ) : (w-x)^k+(w-y)^k+(w-z)^k ≤ 3*H^k := by
    have i := pow_le_pow_left₀ (by omega : 0 ≤ w-x) hh k
    have j := pow_le_pow_left₀ (by omega : 0 ≤ w-y) (by omega : w-y ≤ H) k
    have l := pow_le_pow_left₀ (by omega : 0 ≤ w-z) (by omega : w-z ≤ H) k
    linarith
  refine ⟨a+c+e,b+d+f,by positivity,by positivity,?_,?_,?_,?_⟩
  · linear_combination he+hf+hg
  · linear_combination hs+ht+hu
  · have q := mul_le_mul_of_nonneg_left (bound 2)
      (by positivity : 0 ≤ (n:ℤ)*(n-1)*w^n)
    linear_combination hs+ht+hu+q+hb+hd+hj
  · have q := mul_le_mul_of_nonneg_left (bound 3)
      (by positivity : 0 ≤ (n:ℤ)*(n-1)*(n-2)*w^n)
    linear_combination hb'+hd'+hj'+q

/-- A common separating slope for increments below and above c.
The upper side is strict for a nontrivial increment. -/
lemma slopes (c : ℤ) (hc : 0 < c) (n : ℕ) (hn : 2 ≤ n) :
    ∃ K : ℤ, 0 < K ∧
    (∀ a b : ℤ, 0 < a → a ≤ b → b ≤ c → b^n-a^n ≤ K*(b-a)) ∧
    (∀ a b : ℤ, c ≤ a → a < b → K*(b-a) < b^n-a^n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨2*c, by positivity, ?_, ?_⟩
    · intro a b _ h h'
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*c-(b+a) by omega)]
    intro a b h h'
    nlinarith [mul_pos (sub_pos.mpr h') (show 0 < b+a-2*c by omega)]
  | succ n hn ih =>
    obtain ⟨K,hK,hlo,hhi⟩ := ih
    refine ⟨c*K+c^n,by positivity,?_,?_⟩
    · intro a b ha hab hbc
      have h1 := mul_le_mul_of_nonneg_left (hlo a b ha hab hbc) ha.le
      have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.le.trans hab) hbc n)
        (sub_nonneg.mpr hab)
      have h3 := mul_le_mul_of_nonneg_right (hab.trans hbc)
        (mul_nonneg hK.le (sub_nonneg.mpr hab))
      rw [pow_succ,pow_succ]
      linear_combination h1+h2+h3
    intro a b hca hab
    have h1 := mul_lt_mul_of_pos_left (hhi a b hca hab) (hc.trans_le hca)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hca.trans hab.le) n)
      (sub_nonneg.mpr hab.le)
    have h3 := mul_le_mul_of_nonneg_right hca
      (mul_nonneg hK.le (sub_nonneg.mpr hab.le))
    rw [pow_succ,pow_succ]
    linear_combination h1+h2+h3

lemma crosses {x y z u v w : ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hu : 0 < u) (huv : u ≤ v) (hzw : z < w)
    (hs : x+y+z ≤ u+v+w)
    (he : x^n+y^n+z^n = u^n+v^n+w^n) : x < u ∧ v < y := by
  have hz : 0 < z := by omega
  have a : x < u := by
    by_contra! hux
    rcases le_or_gt v y with hv|hv
    · obtain ⟨K,hK,lo,hi⟩ := slopes z hz n hn
      have h1 := lo u x hu hux (hxy.trans hyz)
      have h2 := lo v y (by omega) hv hyz
      have h3 := hi z w le_rfl hzw
      have h4 := mul_le_mul_of_nonneg_left hs hK.le
      linarith only [he,h1,h2,h3,h4]
    obtain ⟨K,hK,lo,hi⟩ := slopes x hx n hn
    have h1 := lo u x hu hux le_rfl
    have h2 := hi y v hxy hv
    have h3 := hi z w (hxy.trans hyz) hzw
    have h4 := mul_le_mul_of_nonneg_left hs hK.le
    linarith only [he,h1,h2,h3,h4]
  refine ⟨a,?_⟩
  by_contra! hv
  have h1 := pow_le_pow_left₀ hx.le a.le n
  have h2 := pow_le_pow_left₀ (hx.le.trans hxy) hv n
  have h3 := pow_lt_pow_left₀ hzw hz.le (by omega : n ≠ 0)
  linarith

/-- For unequal first moments, each unit of imbalance costs another
factor of twice the maximum. -/
lemma linear_bound {x y z u v q w H : ℤ} {n : ℕ} (hn : 7 ≤ n)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ w)
    (hu : 0 ≤ u) (huv : u ≤ v) (hvq : v ≤ q) (hq : q ≤ w)
    (hw : 0 < w) (hH : w-x ≤ H) (hH' : w-u ≤ H)
    (he : x^n+y^n+z^n = u^n+v^n+q^n) :
    2*w*(u+v+q-(x+y+z)) ≤ 3*((n:ℤ)-1)*H^2 := by
  obtain ⟨A,B,_,_,h1,_,ha,_⟩ := triple w H x y z n hn hx hxy hyz hz hH
  obtain ⟨C,D,hc,_,h2,_,_,_⟩ := triple w H u v q n hn hu huv hvq hq hH'
  rw [he] at h1
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℤ)*w^n by positivity)
  linear_combination h1-h2+ha+hc

/-- A sign change in a weighted first difference controls sign changes
in the sequence starting from a nonpositive initial value. -/
lemma lift_sign (f : ℕ → ℤ) (c : ℤ) (hc : 0 < c) (h0 : f 0 ≤ 0)
    (h : ∀ i, 0 ≤ f (i+1)-c*f i → 0 < f (i+2)-c*f (i+1)) :
    ∀ i, 0 ≤ f (i+1) → 0 < f (i+2) := by
  have aux : ∀ i, 0 ≤ f (i+1) → 0 ≤ f (i+1)-c*f i := by
    intro i
    induction i with
    | zero =>
      intro h1
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hc.le h0).trans h1)
    | succ i ih =>
      intro h1
      rcases le_total 0 (f (i+1)) with h2|h2
      · exact (h i (ih h2)).le
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hc.le h2).trans h1)
  intro i hi
  exact (mul_nonneg hc.le hi).trans_lt (sub_pos.mp (h i (aux i hi)))

/-- Write D for the right minus left power sum. Apply three operators
f(i+1) - c f(i) with c = v,z,x. They annihilate those bases and leave
three terms of favorable sign. Thus if D(n) ≤ 0, then D(i) < 0 for
every i from 2 to n-1. -/
lemma lower_moments {x y z u v w : ℤ} {n : ℕ} (_hn : 3 ≤ n)
    (hx : 0 < x) (hyz : y ≤ z) (hxu : x < u) (huv : u ≤ v) (hvy : v < y)
    (hzw : z < w) (hs : x+y+z = u+v+w)
    (he : u^n+v^n+w^n ≤ x^n+y^n+z^n) :
    ∀ i : ℕ, 2 ≤ i → i < n → u^i+v^i+w^i < x^i+y^i+z^i := by
  let D := fun i : ℕ => u^i+v^i+w^i-(x^i+y^i+z^i)
  let G := fun i : ℕ => D (i+1)-v*D i
  let F := fun i : ℕ => G (i+1)-z*G i
  have step : ∀ i, 0 ≤ F i → 0 < F (i+1) := by
    intro i hi
    have e : F (i+1)-x*F i =
        u^i*(u-x)*(v-u)*(z-u) + y^i*(y-x)*(y-v)*(z-y) + w^i*(w-x)*(w-v)*(w-z) := by
      dsimp [F,G,D]
      simp only [pow_succ]
      ring
    have hu : 0 < u := by omega
    have hy : 0 < y := by omega
    have hw : 0 < w := by omega
    have : 0 < u-x := by omega
    have : 0 ≤ v-u := by omega
    have : 0 < z-u := by omega
    have : 0 < y-x := by omega
    have : 0 < y-v := by omega
    have : 0 ≤ z-y := by omega
    have : 0 < w-x := by omega
    have : 0 < w-v := by omega
    have : 0 < w-z := by omega
    have pos : 0 < F (i+1)-x*F i := by rw [e]; positivity
    exact (mul_nonneg hx.le hi).trans_lt (sub_pos.mp pos)
  have zero : D 0 = 0 := by simp [D]
  have one : D 1 = 0 := by simp [D,hs]
  have hg := lift_sign G z (by omega) (by simp [G,zero,one]) step
  have hd := lift_sign (fun j => D (j+1)) v (by omega) one.le hg
  have rise : ∀ j, 2 ≤ j → 0 ≤ D j → 0 < D (j+1) := by
    intro j hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact hd i
  intro i hi hin
  apply sub_neg.mp
  change D i < 0
  by_contra! h
  have pos : ∀ k, i+1 ≤ k → 0 < D k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact rise i hi h
    | succ j hj ih => exact rise j (by omega) ih.le
  exact (pos n hin).not_ge (sub_nonpos.mpr he)

/-- Along a balanced translation family, any nonpositive difference
is followed by strictly negative differences. In particular at most
one positive integer translate can be a collision. -/
lemma translated {x y z u v w : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hx : 0 < x) (hyz : y ≤ z) (hxu : x < u) (huv : u ≤ v) (hvy : v < y)
    (hzw : z < w) (hs : x+y+z = u+v+w)
    (he : u^n+v^n+w^n ≤ x^n+y^n+z^n) (t : ℤ) (ht : 0 < t) :
    (u+t)^n+(v+t)^n+(w+t)^n < (x+t)^n+(y+t)^n+(z+t)^n := by
  have low := lower_moments hn hx hyz hxu huv hvy hzw hs he
  simp only [add_pow, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have h : u^i+v^i+w^i ≤ x^i+y^i+z^i := by
      by_cases hn' : i = n
      · subst i; exact he
      by_cases h2 : 2 ≤ i
      · exact (low i h2 (by omega)).le
      interval_cases i <;> simp [hs]
    simpa only [add_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (show 0 ≤ t^(n-i) by positivity))
      (show 0 ≤ (n.choose i : ℤ) by positivity)
  refine ⟨2,Finset.mem_range.mpr (by omega),?_⟩
  have h2 := low 2 le_rfl (by omega)
  have hch : 0 < (n.choose 2 : ℤ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  simpa only [add_mul] using mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right h2 (show 0 < t^(n-2) by positivity)) hch

lemma square_bound {x y z u v w H : ℤ} {n : ℕ} (hn : 7 ≤ n)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hzw : z < w)
    (hH : w-x ≤ H) (hH' : w-u ≤ H)
    (he : x^n+y^n+z^n = u^n+v^n+w^n) (hs : x+y+z = u+v+w) :
    x < u ∧ v < y ∧ u^2+v^2+w^2 < x^2+y^2+z^2 ∧
    w*(x^2+y^2+z^2-(u^2+v^2+w^2)) ≤ ((n:ℤ)-2)*H^3 := by
  obtain ⟨hxu,hvy⟩ := crosses (by omega) hx hxy hyz hu huv hzw hs.le he
  refine ⟨hxu,hvy,lower_moments (by omega) hx hyz hxu huv hvy hzw hs he.ge 2 le_rfl (by omega),?_⟩
  obtain ⟨A,B,_,_,h1,hs1,_,hb⟩ := triple w H x y z n hn hx.le hxy hyz hzw.le hH
  obtain ⟨C,D,_,hd,h2,hs2,_,_⟩ := triple w H u v w n hn hu.le huv hvw le_rfl hH'
  rw [he,hs] at h1
  have hac : A = C := by linarith only [h1,h2]
  have hw : 0 < w := by omega
  have hn' : 0 < (n:ℤ)-1 := by omega
  have ht : (w-x)^2+(w-y)^2+(w-z)^2 - ((w-u)^2+(w-v)^2+(w-w)^2) =
      x^2+y^2+z^2-(u^2+v^2+w^2) := by linear_combination -2*w*hs
  have hk : B-D = (n:ℤ)*(n-1)*(x^2+y^2+z^2-(u^2+v^2+w^2))*w^n := by
    rw [← ht]
    linear_combination hs1-hs2-hac
  apply le_of_mul_le_mul_right _ (show 0 < 3*(n:ℤ)*(n-1)*w^n by positivity)
  linear_combination hb-3*w*hk+3*w*hd


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c84898d247fe3892e0c51ca654b61f9c91bdaa2a/reductions/oeis-a230563.R1.lean (via LTS Wiki)
theorem exponent_divisor (n : ℕ) (hn : 7 ≤ n) :
    ∃ d, d ∣ n ∧ ((d.Prime ∧ 7 ≤ d) ∨ d ∈ ([8, 9, 10, 12, 15, 25] : List ℕ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 36
    · have table : ∀ k : Fin 37, 7 ≤ k.val → ∃ j : Fin 37, j.val ∣ k.val ∧
          ((j.val.Prime ∧ 7 ≤ j.val) ∨ j.val ∈ ([8, 9, 10, 12, 15, 25] : List ℕ)) := by decide
      obtain ⟨j, hj⟩ := table ⟨n, by omega⟩ hn
      exact ⟨j.val, hj⟩
    by_cases prime : n.Prime
    · exact ⟨n, dvd_refl _, Or.inl ⟨prime, hn⟩⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp prime
    by_cases large : 7 ≤ a
    · obtain ⟨d, hd, hkind⟩ := ih a ha large
      exact ⟨d, dvd_trans hd ⟨b, hab.symm⟩, hkind⟩
    have lb : 7 ≤ b := by
      by_contra! h
      have := Nat.mul_le_mul (by omega : a ≤ 6) (by omega : b ≤ 6)
      omega
    obtain ⟨d, hd, hkind⟩ := ih b hb lb
    exact ⟨d, dvd_trans hd ⟨a, by simpa [Nat.mul_comm] using hab.symm⟩, hkind⟩


/-- For any fixed diameter H, the entire unequal-sum question now has
a finite search box. For primes the height bound is independent of n. -/
def H1 : Prop := ∀ n x y z u v w : ℕ, 7 ≤ n →
    0 < x → x ≤ y → y ≤ z → 0 < u → u ≤ v → v ≤ w → z < w →
    List.Disjoint [x,y,z] [u,v,w] → n*(w-z) < 2*z → x+y+z ≠ u+v+w →
    let H := w - min x u
    2*w*Nat.dist (x+y+z) (u+v+w) ≤ 3*(n-1)*H^2 →
    ((n.Prime ∧ n ≤ 3*H ∧ 2*w < 3*H^2 ∧ x+y+z ≡ u+v+w [MOD n]) ∨
      (n ∈ ([8,9,10,12,15,25] : List ℕ) ∧ w ≤ 36*H^2)) →
    x^n+y^n+z^n ≠ u^n+v^n+w^n

/-- Balanced shapes. The offsets are 0,b,c versus d,e,f. Find a cut
where the two signs are strict at neighboring translations. A cut at
either boundary needs only the sign facing into the interval. -/
def H2 : Prop := ∀ n b c d e f : ℕ, 7 ≤ n →
    (n.Prime ∨ n ∈ ([8,9,10,12,15,25] : List ℕ)) →
    0 < d → d ≤ e → e < b → b ≤ c → c < f →
    b+c = d+e+f → d^2+e^2+f^2 < b^2+c^2 →
    ¬ (n = 7 ∧ 2 ≤ d ∧ e = d ∧ b = 3*d-1 ∧ c = 3*d+1 ∧ f = 4*d) →
    let N := (n-2)*f^3 / (b^2+c^2-(d^2+e^2+f^2)) - f
    let L := fun i : ℕ => i^n+(i+b)^n+(i+c)^n
    let R := fun i : ℕ => (i+d)^n+(i+e)^n+(i+f)^n
    ∃ a ≤ N, (0 < a → L a < R a) ∧ (a < N → R (a+1) < L (a+1))

lemma unbalanced (h : H1) {n x y z u v w : ℕ} (hn : 7 ≤ n)
    (hk : n.Prime ∨ n ∈ ([8,9,10,12,15,25] : List ℕ))
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hzw : z < w)
    (hd : List.Disjoint [x,y,z] [u,v,w]) (hg : n*(w-z) < 2*z)
    (hs : x+y+z ≠ u+v+w) (he : x^n+y^n+z^n = u^n+v^n+w^n) : False := by
  let H := w - min x u
  let m := Nat.dist (x+y+z) (u+v+w)
  have hm : 0 < m := Nat.dist_pos_of_ne hs
  have hH : 0 < H := by unfold H; omega
  have hw : 0 < w := by omega
  have box : 2*w*m ≤ 3*(n-1)*H^2 := by
    have hx' : (w:ℤ)-x ≤ H := by unfold H; omega
    have hu' : (w:ℤ)-u ≤ H := by unfold H; omega
    have eq : (x:ℤ)^n+(y:ℤ)^n+(z:ℤ)^n = (u:ℤ)^n+(v:ℤ)^n+(w:ℤ)^n := by
      exact_mod_cast he
    have tar : 2*(w:ℤ)*m ≤ 3*((n:ℤ)-1)*(H:ℤ)^2 := by
      unfold m
      rcases le_total (x+y+z) (u+v+w) with hle|hle
      · rw [Nat.dist_eq_sub_of_le hle,Int.natCast_sub hle]
        push_cast
        exact linear_bound hn (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) le_rfl (by omega) hx' hu' eq
      rw [Nat.dist_eq_sub_of_le_right hle,Int.natCast_sub hle]
      push_cast
      exact linear_bound hn (by omega) (by omega) (by omega) le_rfl
        (by omega) (by omega) (by omega) (by omega) (by omega) hu' hx' eq.symm
    rw [show (n:ℤ)-1 = ↑(n-1:ℕ) by omega] at tar
    exact_mod_cast tar
  apply h n x y z u v w hn hx hxy hyz hu huv hvw hzw hd hg hs box _ he
  rcases hk with hp|hc
  · have : Fact n.Prime := ⟨hp⟩
    have hm' : x+y+z ≡ u+v+w [MOD n] := by
      have h' := congrArg (fun a : ℕ => (a : ZMod n)) he
      push_cast at h'
      simp only [ZMod.pow_card] at h'
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact h'
    have hnm : n ≤ m := by
      unfold m Nat.dist
      by_contra! hf
      exact hs (le_antisymm (hm'.le_of_lt_add (by omega)) (hm'.symm.le_of_lt_add (by omega)))
    have hnH : n ≤ 3*H := by unfold m Nat.dist H at *; omega
    refine Or.inl ⟨hp,hnH,?_,hm'⟩
    change 2*w < 3*H^2
    apply (Nat.mul_lt_mul_right (by omega : 0 < n)).mp
    have hst := Nat.mul_lt_mul_of_pos_right (by omega : n-1 < n) (by positivity : 0 < H^2)
    nlinarith only [box, Nat.mul_le_mul_left (2*w) hnm,hst]
  right
  refine ⟨hc,?_⟩
  have h25 : n ≤ 25 := by simp at hc; omega
  have h1 := Nat.mul_le_mul_left (2*w) (show 1 ≤ m from hm)
  have h2 := Nat.mul_le_mul_right (H^2) (show 3*(n-1) ≤ 72 by omega)
  change w ≤ 36*H^2
  omega

lemma no_zero_at_cut {N : ℕ} (L R : ℕ → ℕ)
    (hstep : ∀ i j, 0 < i → i < j → R i ≤ L i → R j < L j)
    (hcut : ∃ a ≤ N, (0 < a → L a < R a) ∧ (a < N → R (a+1) < L (a+1)))
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ N) : L k ≠ R k := by
  obtain ⟨a,_,ha,hb⟩ := hcut
  intro he
  rcases lt_trichotomy k a with h|rfl|h
  · exact (hstep k a hk h he.ge).not_ge (ha (by omega)).le
  · exact (ha hk).ne he
  have hh := hb (by omega)
  rcases eq_or_lt_of_le (by omega : a+1 ≤ k) with h'|h'
  · rw [h'] at hh
    exact hh.ne he.symm
  exact (hstep (a+1) k (by omega) h' hh.le).ne he.symm

lemma shape_shift {n b c d e f : ℕ} (hn : 3 ≤ n)
    (hd : 0 < d) (hde : d ≤ e) (_heb : e < b) (hbc : b ≤ c)
    (hcf : c < f) (hs : b+c = d+e+f) :
    ∀ i j : ℕ, 0 < i → i < j →
      (i+d)^n+(i+e)^n+(i+f)^n ≤ i^n+(i+b)^n+(i+c)^n →
      (j+d)^n+(j+e)^n+(j+f)^n < j^n+(j+b)^n+(j+c)^n := by
  intro i j hi hij hij'
  have hcur : ((i:ℤ)+d)^n+((i:ℤ)+e)^n+((i:ℤ)+f)^n ≤
      (i:ℤ)^n+((i:ℤ)+b)^n+((i:ℤ)+c)^n := by exact_mod_cast hij'
  have hshift := translated (x := i) (y := (i:ℤ)+b) (z := (i:ℤ)+c)
    (u := (i:ℤ)+d) (v := (i:ℤ)+e) (w := (i:ℤ)+f) hn
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hcur ((j:ℤ)-i) (by omega)
  simp only [show (i:ℤ)+((j:ℤ)-i)=j by omega,
    show (i:ℤ)+d+((j:ℤ)-i)=(j:ℤ)+d by omega,
    show (i:ℤ)+e+((j:ℤ)-i)=(j:ℤ)+e by omega,
    show (i:ℤ)+f+((j:ℤ)-i)=(j:ℤ)+f by omega,
    show (i:ℤ)+b+((j:ℤ)-i)=(j:ℤ)+b by omega,
    show (i:ℤ)+c+((j:ℤ)-i)=(j:ℤ)+c by omega] at hshift
  exact_mod_cast hshift

set_option maxHeartbeats 1200000 in
/-- A two-parameter family at square imbalance two. For m ≥ 2 the
sign changes across 10m³-7m-1 and its successor, so the cubic scale
is needed to locate sign changes even at exponent seven. -/
lemma seventh_family {m i : ℕ} (hm : 2 ≤ m) (hi : 0 < i) :
    i^7+(i+(3*m-1))^7+(i+(3*m+1))^7 ≠
      (i+m)^7+(i+m)^7+(i+4*m)^7 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show 3*(r+2)-1 = 3*r+5 by omega]
  let a := 10*r^3+60*r^2+113*r+65
  let L := fun t : ℕ => t^7+(t+(3*r+5))^7+(t+(3*(r+2)+1))^7
  let R := fun t : ℕ => (t+(r+2))^7+(t+(r+2))^7+(t+4*(r+2))^7
  have h1 : L a < R a := by
    unfold L R a
    ring_nf
    omega
  have h2 : R (a+1) < L (a+1) := by
    unfold L R a
    ring_nf
    omega
  apply no_zero_at_cut (N := i+a) L R _ ⟨a, by omega, fun _ => h1, fun _ => h2⟩ hi (by omega)
  exact shape_shift (n := 7) (b := 3*r+5) (c := 3*(r+2)+1) (d := r+2) (e := r+2)
    (f := 4*(r+2)) (by decide) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)

lemma balanced (h : H2) {n x y z u v w : ℕ} (hn : 7 ≤ n)
    (hk : n.Prime ∨ n ∈ ([8,9,10,12,15,25] : List ℕ))
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hzw : z < w)
    (hs : x+y+z = u+v+w) (he : x^n+y^n+z^n = u^n+v^n+w^n) : False := by
  have eq : (x:ℤ)^n+(y:ℤ)^n+(z:ℤ)^n = (u:ℤ)^n+(v:ℤ)^n+(w:ℤ)^n := by
    exact_mod_cast he
  obtain ⟨hxu,hvy,hsq,hbound⟩ := square_bound (x := x) (y := y) (z := z)
    (u := u) (v := v) (w := w) (H := (w:ℤ)-min (x:ℤ) u) hn
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) eq (by omega)
  have hxu' : x < u := by omega
  rw [min_eq_left hxu.le] at hbound
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hxy
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (hxy.trans hyz)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hxu'.le
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (hxu'.le.trans huv)
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (hxu'.le.trans (huv.trans hvw))
  push_cast at hsq hbound
  have hoff : (b:ℤ)+c = (d:ℤ)+e+f := by omega
  have ht : (x:ℤ)^2+(x+(b:ℤ))^2+(x+(c:ℤ))^2 -
      ((x+(d:ℤ))^2+(x+(e:ℤ))^2+(x+(f:ℤ))^2) =
      (b:ℤ)^2+c^2-((d:ℤ)^2+e^2+f^2) := by linear_combination 2*(x:ℤ)*hoff
  have ht' : (d:ℤ)^2+e^2+f^2 < (b:ℤ)^2+c^2 := by linarith only [ht,hsq]
  have hpos : d^2+e^2+f^2 < b^2+c^2 := by exact_mod_cast ht'
  rw [ht, show (x:ℤ)+f-x = f by omega, show (n:ℤ)-2 = ↑(n-2:ℕ) by omega] at hbound
  have ht'' : ((b^2+c^2-(d^2+e^2+f^2):ℕ):ℤ) = (b:ℤ)^2+c^2-((d:ℤ)^2+e^2+f^2) := by
    rw [Int.natCast_sub hpos.le]
    push_cast
    rfl
  rw [← ht''] at hbound
  have hprod : (x+f)*(b^2+c^2-(d^2+e^2+f^2)) ≤ (n-2)*f^3 := by exact_mod_cast hbound
  have hlim := (Nat.le_div_iff_mul_le (by omega : 0 < b^2+c^2-(d^2+e^2+f^2))).mpr hprod
  by_cases fam : n = 7 ∧ 2 ≤ d ∧ e = d ∧ b = 3*d-1 ∧ c = 3*d+1 ∧ f = 4*d
  · obtain ⟨rfl,hm,rfl,rfl,rfl,rfl⟩ := fam
    exact seventh_family hm hx he
  have cut := h n b c d e f hn hk (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hpos fam
  apply no_zero_at_cut _ _ _ cut hx (by omega) he
  exact shape_shift (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a230563_R2.H2 := by
  intro h1 h2 n x y z u v w hn hx hxy hyz hu huv hvw hdis hzw _ he
  obtain ⟨d,⟨k,hk⟩,hd⟩ := exponent_divisor n hn
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
  have hd7 : 7 ≤ d := by
    rcases hd with h|h
    · exact h.2
    simp at h
    omega
  have hkind : d.Prime ∨ d ∈ ([8,9,10,12,15,25] : List ℕ) :=
    hd.imp_left And.left
  have eq : (x^k)^d+(y^k)^d+(z^k)^d = (u^k)^d+(v^k)^d+(w^k)^d := by
    rw [show n = k*d by rw [hk, Nat.mul_comm],pow_mul,pow_mul,pow_mul,pow_mul,
      pow_mul,pow_mul] at he
    exact he
  have a := pow_pos hx k
  have b := Nat.pow_le_pow_left hxy k
  have c := Nat.pow_le_pow_left hyz k
  have e := pow_pos hu k
  have f := Nat.pow_le_pow_left huv k
  have g := Nat.pow_le_pow_left hvw k
  have i := Nat.pow_lt_pow_left hzw hk0
  by_cases hs : x^k+y^k+z^k = u^k+v^k+w^k
  · exact balanced h2 hd7 hkind a b c e f g i hs eq
  have inj : Function.Injective (fun t : ℕ => t^k) :=
    fun _ _ h => (Nat.pow_left_inj hk0).mp h
  have hsep : List.Disjoint [x^k,y^k,z^k] [u^k,v^k,w^k] := List.disjoint_map inj hdis
  have hg : d*(w^k-z^k) < 2*z^k := by
    apply OMA.R_oeis_a230563_R2.close_max (by omega) i.le
    have := Nat.pow_le_pow_left (b.trans c) d
    have := Nat.pow_le_pow_left c d
    have := pow_pos e d
    omega
  exact unbalanced h1 hd7 hkind a b c e f g i hsep hg hs eq

end OMA.R_oeis_a230563_R2_H2_R1
