import OMAReductions.R_oeis_a373613_R1_H2_R1

-- Reduction oeis-a373613.R1.H2.R1.H3.R1 of step oeis-a373613.R1.H2.R1.H3
-- Credit: @ksepehr

namespace OMA.R_oeis_a373613_R1_H2_R1_H3_R1

open Finset

/- Write f(k) = k(4k-3). For the bounded range a product of three
factors suffices. The first is a power of two and each of the other
two is small enough to preserve the divisor inequality. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 34359738368 →
    ∃ k a u v : ℕ, 0 < u ∧ u ≤ 2*2^a ∧ 0 < v ∧ v ≤ (2*2^a-1)*u+1 ∧
      n = k*(4*k-3) + 2^a*(u*v)

/- Only normalized inputs n = f(r) + 2^a p with a large prime p
remain. Find a second decagonal summand with no oversized prime in
the complementary quotient. A natural first choice of b is the least
one with n ≤ 4*(2^b)^3. For that scale one can search a single
progression of k modulo 2^b. No fixed choice is required here. -/
def H2 : Prop :=
  ∀ a r p : ℕ, 16 ≤ a → r < 2^a → p.Prime →
    2*2^a < p → p ≤ 8*r+4*2^a-3 →
    let n := r*(4*r-3) + 2^a*p
    34359738368 < n →
      ∃ b k q : ℕ, 0 < q ∧ q ≤ (2*2^b)^2 ∧
        n = k*(4*k-3) + 2^b*q ∧
        ∀ d : ℕ, d.Prime → d ∣ q → d^2 ≤ 2*(2^b*q)

/- The product argument below is also used in my solution of
oeis-a373613.R1.H2.R1.H2.R1.H1. Related divisor scaling arguments
are due to @jh005479-sudo and @timzbinden08-afk. -/
/-- Extend the inequality on divisors to an arbitrary threshold. -/
lemma threshold (r b : ℕ)
    (h : ∀ d ∈ r.divisors, d ≤ 1 + ∑ e ∈ r.divisors.filter (· < d), e)
    (hb : b ≤ 1 + ∑ e ∈ r.divisors, e) :
    b ≤ 1 + ∑ e ∈ r.divisors.filter (· < b), e := by
  let T := r.divisors.filter (b ≤ ·)
  by_cases ne : T.Nonempty
  · let d := T.min' ne
    obtain ⟨hd,bd⟩ := mem_filter.mp (T.min'_mem ne)
    have incl : r.divisors.filter (· < d) ⊆ r.divisors.filter (· < b) := by
      intro i hi
      obtain ⟨dv,il⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨dv,lt_of_not_ge fun l =>
        il.not_ge (T.min'_le _ (mem_filter.mpr ⟨dv,l⟩))⟩
    exact bd.trans ((h d hd).trans (Nat.add_le_add_left (sum_le_sum_of_subset incl) _))
  have all : r.divisors.filter (· < b) = r.divisors := filter_true_of_mem fun e he =>
    lt_of_not_ge fun l => ne ⟨e, mem_filter.mpr ⟨he,l⟩⟩
  rwa [all]

/-- A divisor d=a*b has two disjoint sources of smaller divisors:
all divisors of r below b, and b times the divisors of r below a. -/
theorem multiply : ∀ r s : ℕ,
    (∀ d ∈ r.divisors, d ≤ 1 + ∑ e ∈ r.divisors.filter (fun e => e < d), e) →
    s ≤ 1 + ∑ e ∈ r.divisors, e →
    ∀ d ∈ (r * s).divisors,
      d ≤ 1 + ∑ e ∈ (r * s).divisors.filter (fun e => e < d), e := by
  intro r s hr hs d hd
  obtain ⟨dvd,rs⟩ := Nat.mem_divisors.mp hd
  obtain ⟨a,b,ar,bs,rfl⟩ := Nat.dvd_mul.mp dvd
  have sr : 0<r := Nat.pos_of_ne_zero (left_ne_zero_of_mul rs)
  have ss : 0<s := Nat.pos_of_ne_zero (right_ne_zero_of_mul rs)
  have ha := Nat.pos_of_dvd_of_pos ar sr
  have hb := Nat.pos_of_dvd_of_pos bs ss
  let C (i : ℕ) := r.divisors.filter (· < i)
  let D := (C a).image (· * b)
  have lower := threshold r b hr ((Nat.le_of_dvd ss bs).trans hs)
  have upper := hr a (Nat.mem_divisors.mpr ⟨ar,sr.ne'⟩)
  have dis : Disjoint (C b) D := by
    rw [Finset.disjoint_left]
    intro d h hd'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd'
    have pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hx).1).1 sr
    exact (mem_filter.mp h).2.not_ge (Nat.le_mul_of_pos_left b pos)
  have sub : C b ∪ D ⊆ (r*s).divisors.filter (· < a*b) := by
    intro d mem
    rcases mem_union.mp mem with left|right
    · obtain ⟨dv,l⟩ := mem_filter.mp left
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp dv).1 s,rs⟩,l.trans_le (Nat.le_mul_of_pos_left _ ha)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp right
    obtain ⟨dv,l⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp dv).1 bs,rs⟩,Nat.mul_lt_mul_of_pos_right l hb⟩
  have sumD : ∑ e ∈ D, e = (∑ e ∈ C a, e)*b := by
    rw [show D = (C a).image (· * b) from rfl,sum_image (by
      intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_right hb eq),sum_mul]
  have h := sum_le_sum_of_subset (f:=fun i : ℕ => i) sub
  rw [sum_union dis,sumD] at h
  change b ≤ 1 + ∑ e ∈ C b, e at lower
  change a ≤ 1 + ∑ e ∈ C a, e at upper
  nlinarith [Nat.mul_le_mul_right b upper]

lemma two_sum (a : ℕ) : 1 + (∑ d ∈ (2^a : ℕ).divisors, d) = 2*2^a := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide : 2 ≤ 2),
    pow_succ, Nat.div_one]
  have hp : 0 < 2^a := by positivity
  omega

lemma gap_two (a : ℕ) :
    ∀ d ∈ (2^a : ℕ).divisors,
      d ≤ 1 + ∑ e ∈ (2^a : ℕ).divisors.filter (fun e => e < d), e := by
  induction a with
  | zero =>
    intro d hd
    simp at hd
    omega
  | succ a ih =>
    rw [pow_succ]
    have hp : 0 < 2^a := by positivity
    exact multiply _ _ ih (by rw [two_sum]; omega)

lemma scaled (a u : ℕ) (hu : 0 < u) :
    (2*2^a - 1)*u + 1 ≤ 1 + ∑ d ∈ (2^a*u : ℕ).divisors, d := by
  have hm : 0 < 2^a := by positivity
  have e : 2*2^a - 1 = ∑ d ∈ (2^a : ℕ).divisors, d := by
    rw [← two_sum]; omega
  rw [e, Finset.sum_mul, Nat.add_comm 1]
  apply Nat.add_le_add_right
  let s := (2^a : ℕ).divisors.image (· * u)
  have sub : s ⊆ (2^a*u : ℕ).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) u,
      (Nat.mul_pos hm hu).ne'⟩
  have h := sum_le_sum_of_subset (f := fun x => x) sub
  dsimp [s] at h
  rwa [sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_right hu eq)] at h

lemma translate (r m j : ℕ) (hm : 0 < m) :
    (r + m*j)*(4*(r + m*j) - 3) =
      r*(4*r - 3) + m*(j*(8*r + 4*m*j - 3)) := by
  have f : ∀ x : ℕ, x*(4*x-3)+3*x=4*x*x := by
    intro x
    cases x with
    | zero => simp
    | succ x =>
      rw [Nat.mul_sub, mul_comm 3, Nat.sub_add_cancel (Nat.mul_le_mul_left _ (by omega))]
      ring
  have g : j*(8*r + 4*m*j - 3) + 3*j = j*(8*r+4*m*j) := by
    cases j with
    | zero => simp
    | succ j =>
      have h : 3 ≤ 8*r + 4*m*(j+1) := by nlinarith
      rw [Nat.mul_sub, mul_comm 3, Nat.sub_add_cancel (Nat.mul_le_mul_left _ h)]
  nlinarith only [f (r+m*j),f r,congrArg (m*·) g]

lemma double_le_sum {x : ℕ} (hx : 0 < x)
    (gap : ∀ d ∈ x.divisors, d ≤ 1 + ∑ e ∈ x.divisors.filter (· < d), e) :
    2*x ≤ 1 + ∑ e ∈ x.divisors, e := by
  have hm := Nat.mem_divisors.mpr ⟨dvd_refl x,hx.ne'⟩
  have a := gap x hm
  let F := x.divisors.filter (· < x)
  have ne : x ∉ F := by simp [F]
  have sub : insert x F ⊆ x.divisors := insert_subset hm (filter_subset _ _)
  have bound := sum_le_sum_of_subset (f := id) sub
  rw [sum_insert ne] at bound
  change x + ∑ e ∈ x.divisors.filter (· < x), e ≤ ∑ e ∈ x.divisors, e at bound
  omega

/-- Look for the greatest amount of the residual that can be absorbed
while preserving the complete sequence condition. The remaining factor
has no small prime factors. -/
lemma rough_part_strong (a q : ℕ) (hq : 0 < q)
    (no : ¬ ∀ d ∈ (2^a*q : ℕ).divisors,
      d ≤ 1 + ∑ e ∈ (2^a*q : ℕ).divisors.filter (fun e => e < d), e) :
    ∃ u v : ℕ, q = u*v ∧ 0 < u ∧ 1 < v ∧
      2*(2^a*u) < v.minFac := by
  let P (t : ℕ) := ∀ d ∈ (2^a*t : ℕ).divisors,
    d ≤ 1 + ∑ e ∈ (2^a*t : ℕ).divisors.filter (fun e => e < d), e
  let _ : DecidablePred P := fun t => Classical.propDecidable (P t)
  let S := q.divisors.filter P
  have one : 1 ∈ S := (mem_filter (p := P)).mpr
    ⟨Nat.one_mem_divisors.mpr hq.ne', by simpa only [P, mul_one] using gap_two a⟩
  let u := S.max' ⟨1, one⟩
  have hu : 0 < u := S.le_max' 1 one
  obtain ⟨hd,hg⟩ := (mem_filter (p := P)).mp (show u ∈ S from S.max'_mem _)
  obtain ⟨v, hv⟩ := Nat.dvd_of_mem_divisors hd
  have v1 : v ≠ 1 := by
    intro e
    rw [e,mul_one] at hv
    apply no
    rw [hv]
    exact hg
  have vp : 0 < v := Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (show u*v ≠ 0 from hv ▸ hq.ne'))
  refine ⟨u,v,hv,hu,by omega,?_⟩
  apply lt_of_le_of_lt (double_le_sum (Nat.mul_pos (Nat.two_pow_pos a) hu) hg)
  by_contra! small
  have more : u * v.minFac ∈ S := by
    apply (mem_filter (p := P)).mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨by rw [hv]; exact Nat.mul_dvd_mul_left _ (Nat.minFac_dvd v),
        hq.ne'⟩
    · dsimp only [P]
      rw [← mul_assoc]
      exact multiply _ _ hg small
  exact (lt_mul_of_one_lt_right hu (Nat.minFac_prime v1).one_lt).not_ge
    (S.le_max' _ more)

/-- If the residual is at most four times the square of the dyadic
scale, the entire rough part is one oversized prime. -/
lemma prime_obstruction_strong (a q : ℕ) (hq : 0 < q) (le : q ≤ (2*2^a)^2)
    (no : ¬ ∀ d ∈ (2^a*q : ℕ).divisors,
      d ≤ 1 + ∑ e ∈ (2^a*q : ℕ).divisors.filter (fun e => e < d), e) :
    ∃ u p : ℕ, q = u*p ∧ 0 < u ∧ p.Prime ∧
      2*(2^a*u) < p ∧ 2*(2^a*q) < p^2 := by
  obtain ⟨u,v,eq,hu,hv,gap⟩ := rough_part_strong a q hq no
  have factor : 2*2^a ≤ 2*(2^a*u) := by
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_right _ hu
  have pr : v.Prime := by
    by_contra np
    have vs : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) np
    have vq : v ≤ q := Nat.le_of_dvd hq ⟨u,by rw [eq, Nat.mul_comm]⟩
    exact (Nat.pow_lt_pow_left (factor.trans_lt gap) (by decide : 2 ≠ 0)).not_ge
      (vs.trans (vq.trans le))
  rw [pr.minFac_eq] at gap
  refine ⟨u,v,eq,hu,pr,gap,?_⟩
  rw [eq,← mul_assoc (2^a) u v,← mul_assoc 2 (2^a*u) v,sq]
  exact Nat.mul_lt_mul_of_pos_right gap (by omega)

/-- Choose the last power of two admitting a positive complementary
quotient and a root in the fundamental interval. -/
lemma last_root (n : ℕ) (hn : 0 < n) :
    ∃ a r t : ℕ, r < 2^a ∧ 0 < t ∧ n = r*(4*r-3) + 2^a*t ∧
      t%2 = 1 ∧ t ≤ 8*r + 4*2^a - 3 := by
  let P (a : ℕ) := ∃ r < 2^a, ∃ t : ℕ, 0 < t ∧ n = r*(4*r-3) + 2^a*t
  let _ : DecidablePred P := fun a => Classical.propDecidable (P a)
  let S := (range n).filter P
  have mem (a : ℕ) (h : P a) : a ∈ S := by
    refine (mem_filter (p := P)).mpr ⟨mem_range.mpr ?_,h⟩
    obtain ⟨r,_,t,ht,e⟩ := h
    have l := Nat.lt_two_pow_self (n := a)
    have b := Nat.le_mul_of_pos_right (2^a) ht
    omega
  have z : 0 ∈ S := mem 0 ⟨0,by decide,n,hn,by simp⟩
  let a := S.max' ⟨0,z⟩
  obtain ⟨r,hr,t,ht,eq⟩ :=
    ((mem_filter (p := P)).mp (show a ∈ S from S.max'_mem _)).2
  have next : ¬P (a+1) := fun h => (Nat.lt_succ_self a).not_ge (S.le_max' _ (mem _ h))
  have odd : t%2=1 := by
    by_contra h
    apply next
    rw [show P (a+1) = (∃ r < 2^a*2, ∃ t : ℕ, 0 < t ∧ n = r*(4*r-3) + 2^a*2*t)
        by simp only [P,pow_succ]]
    refine ⟨r,by omega,t/2,by omega,?_⟩
    rw [mul_assoc,show 2*(t/2)=t by omega,eq]
  refine ⟨a,r,t,hr,ht,eq,odd,?_⟩
  by_contra! h
  apply next
  unfold P
  rw [pow_succ]
  let v := 8*r + 4*2^a - 3
  have hv : v%2=1 := by dsimp [v]; have := Nat.two_pow_pos a; omega
  have vt : v < t := h
  refine ⟨r+2^a,by omega,(t-v)/2,by omega,?_⟩
  have tr := translate r _ 1 (Nat.two_pow_pos a)
  simp only [mul_one,one_mul] at tr
  change (r+2^a)*(4*(r+2^a)-3) = r*(4*r-3)+2^a*v at tr
  rw [tr,mul_assoc (2^a) 2,add_assoc,← mul_add,show v+2*((t-v)/2)=t by omega,eq]

lemma normalize (n : ℕ) (hn : 34359738368 < n)
    (no : ¬ ∃ k : ℕ, k*(4*k-3) < n ∧
      ∀ d ∈ (n-k*(4*k-3)).divisors,
        d ≤ 1 + ∑ e ∈ (n-k*(4*k-3)).divisors.filter (· < d), e) :
    ∃ a r p : ℕ, 16 ≤ a ∧ r < 2^a ∧ n = r*(4*r-3) + 2^a*p ∧
      p.Prime ∧ 2*2^a < p ∧ p ≤ 8*r+4*2^a-3 := by
  obtain ⟨a,r,t,hr,ht,e,odd,b⟩ := last_root n (by omega)
  have tb : t < 12*2^a := by omega
  have large : 16 ≤ a := by
    by_contra! h
    have B : 2^a ≤ 32768 := Nat.pow_le_pow_right (by decide) (show a ≤ 15 by omega)
    have f := Nat.mul_le_mul (show r ≤ 32768 by omega) (show 4*r-3 ≤ 4*32768 by omega)
    have g := Nat.mul_le_mul B (show t ≤ 12*32768 by omega)
    omega
  have m : 3 ≤ 2^a :=
    le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have lim : t ≤ (2*2^a)^2 := by nlinarith
  have bad : ¬ ∀ d ∈ (2^a*t : ℕ).divisors,
      d ≤ 1 + ∑ e ∈ (2^a*t : ℕ).divisors.filter (· < d), e := by
    intro yes
    apply no
    refine ⟨r,?_,?_⟩
    · rw [e]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos a) ht)
    · rwa [e,Nat.add_sub_cancel_left]
  obtain ⟨u,p,eq,hu,pp,big,_⟩ := prime_obstruction_strong a t ht lim bad
  have small : u < 3 := by
    by_contra! h
    have B := Nat.mul_le_mul_left (2^a) h
    have C := Nat.mul_le_mul_right p h
    omega
  have single : u = 1 := by
    by_contra h
    rw [show u = 2 by omega] at eq
    omega
  rw [single,one_mul] at eq
  rw [single,mul_one] at big
  subst t
  exact ⟨a,r,p,large,hr,e,pp,big,b⟩

theorem main : H1 → H2 → OMA.R_oeis_a373613_R1_H2_R1.H3 := by
  intro finite large n hn
  by_cases hi : n ≤ 34359738368
  · obtain ⟨k,a,u,v,hu,ub,hv,vb,rfl⟩ := finite n hn hi
    refine ⟨k,Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos hu hv)),?_⟩
    rw [Nat.add_sub_cancel_left,← mul_assoc]
    exact multiply _ _ (multiply _ _ (gap_two a) (by rw [two_sum]; exact ub))
      (vb.trans (scaled a u hu))
  by_contra no
  obtain ⟨a,r,p,ha,hr,e,pp,lo,up⟩ := normalize n (lt_of_not_ge hi) no
  have normalized := large a r p ha hr pp lo up
  dsimp only at normalized
  rw [← e] at normalized
  obtain ⟨b,k,q,hq,lim,eq,c⟩ := normalized (lt_of_not_ge hi)
  apply no
  refine ⟨k,?_,?_⟩
  · rw [eq]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos b) hq)
  rw [eq,Nat.add_sub_cancel_left]
  by_contra gap
  obtain ⟨u,d,f,_,pd,_,big⟩ := prime_obstruction_strong b q hq lim gap
  exact big.not_ge (c d pd ⟨u,by rw [mul_comm,f]⟩)

end OMA.R_oeis_a373613_R1_H2_R1_H3_R1
