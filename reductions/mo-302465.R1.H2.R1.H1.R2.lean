import OMAReductions.R_mo_302465_R1_H2_R1

-- Reduction mo-302465.R1.H2.R1.H1.R2 of step mo-302465.R1.H2.R1.H1
-- Credit: @TexanJimBo

/-!
# Two close squares in the progression 128b + 97

For b ≥ 8 take the largest positive odd t with (32t+1)² ≤ M = 128b+97.
After subtracting (32t+1)² and (32t-1)² and dividing by 32, we get
u and v = u+4t, both congruent to 1 modulo 4, with u ≤ 128t+129.

If neither remainder is a sum of two squares, each contains at least two
distinct primes congruent to 3 modulo 4 to odd order. In particular the
smaller such prime p satisfies p(p+4) ≤ u or p(p+4) ≤ v. This puts it
on the scale of the fourth root of M.

If the lists share a prime p, it divides t. Dividing through by p gives
the smaller parameters i = t/p and j = u/p in H1. Otherwise four distinct
primes obstruct the pair and we can use H2.

For x from 0 through t the candidate square (32t+1-64x)² leaves
the residual R(x) = u + 4x(32(t-x)+1) after division by 32. The
endpoints are u and v. Call the interval covered if each R(x) has a
prime l ≡ 3 modulo 4 of odd order with l(l+4) ≤ R(x). For each l, the
possible indices lie in at most two residue classes modulo l, since
R(x)-R(y) = 4(x-y)(32(t-x-y)+1) over the integers.
The remaining conjectures classify the covered intervals for nonsquares.
They are stronger than necessary, since a different square can still work.

Evidence from finite search, separate from the proof below: the covered
nonsquares for b ≥ 8 through 1000000000 have b equal to 40, 60, 61, 70,
132, 186, 195 or 2266. The statement excludes 40 and below we give
representations for the other seven. The three common-prime cases
are 132, 186 and 195.
-/

namespace OMA.R_mo_302465_R1_H2_R1_H1_R2

/-- In the common-prime case all covered intervals should end at t = 3. -/
def H1 : Prop := ∀ p i j : ℕ, p.Prime → p%4 = 3 → Odd i → j%4 = 3 →
    j ≤ 128*i + 43 → Even (padicValNat p j) → Even (padicValNat p (j+4*i)) →
    let t := p*i
    let u := p*j
    u ≤ 128*t+129 → ¬ IsSquare ((32*t+1)^2 + 32*u) →
    (∀ x : ℕ, x ≤ t →
      let r := u + 4*x*(32*(t-x)+1)
      ∃ l : ℕ, l.Prime ∧ l%4 = 3 ∧ l*(l+4) ≤ r ∧ Odd (padicValNat l r)) →
    p = 3 ∧ i = 1 ∧ (j = 79 ∨ j = 151 ∨ j = 163)

/-- With two disjoint pairs of primes the predicted endpoints are 1 and 15.
The omitted pair (129,133) corresponds to the excluded b = 40. -/
def H2 : Prop := ∀ t u : ℕ, Odd t → u%4 = 1 → u ≤ 128*t+129 →
    let v := u+4*t
    (u,v) ≠ (129,133) →
    (∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      p%4 = 3 ∧ q%4 = 3 ∧ r%4 = 3 ∧ s%4 = 3 ∧ p < q ∧ r < s ∧
      p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ p*q ∣ u ∧ r*s ∣ v ∧
      Odd (padicValNat p u) ∧ Odd (padicValNat q u) ∧
      Odd (padicValNat r v) ∧ Odd (padicValNat s v)) →
    ¬ IsSquare ((32*t+1)^2 + 32*u) →
    (∀ x : ℕ, x ≤ t →
      let r := u + 4*x*(32*(t-x)+1)
      ∃ l : ℕ, l.Prime ∧ l%4 = 3 ∧ l*(l+4) ≤ r ∧ Odd (padicValNat l r)) →
    (t = 1 ∧ (u = 209 ∨ u = 213 ∨ u = 249)) ∨ (t = 15 ∧ u = 1837)

lemma bad_pair {n : ℕ} (hr : n % 4 = 1) (hf : ¬ ∃ y z : ℕ, n = y^2 + z^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p < q ∧ p*q ∣ n ∧
      Odd (padicValNat p n) ∧ Odd (padicValNat q n) := by
  rw [Nat.eq_sq_add_sq_iff] at hf
  push Not at hf
  obtain ⟨p,hp,hp4,hp'⟩ := hf
  have pp := Nat.prime_of_mem_primeFactors hp
  have hnp : (p*n) % 4 = 3 := by rw [Nat.mul_mod,hp4,hr]
  have hbad : ¬ ∃ y z : ℕ, p*n = y^2 + z^2 := by
    have aux (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
      rw [Nat.pow_mod]
      have hmod : x % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases x % 4 <;> decide
    rintro ⟨y,z,he⟩
    rw [he,Nat.add_mod] at hnp
    rcases aux y with h | h <;> rcases aux z with k | k <;> omega
  rw [Nat.eq_sq_add_sq_iff] at hbad
  push Not at hbad
  obtain ⟨q,hq,hq4,hq'⟩ := hbad
  have pq := Nat.prime_of_mem_primeFactors hq
  have hn : n ≠ 0 := by omega
  have hpodd : Odd (padicValNat p n) := Nat.not_even_iff_odd.mp hp'
  have hqodd : Odd (padicValNat q (p*n)) := Nat.not_even_iff_odd.mp hq'
  let : Fact q.Prime := ⟨pq⟩
  rw [padicValNat.mul pp.ne_zero hn] at hqodd
  have hne : p ≠ q := by
    rintro rfl
    rw [padicValNat.self pp.one_lt] at hqodd
    obtain ⟨x,hx⟩ := hpodd
    obtain ⟨y,hy⟩ := hqodd
    omega
  have hnd : ¬ q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq pq pp).mp h).symm
  rw [padicValNat.eq_zero_of_not_dvd hnd,zero_add] at hqodd
  have hd := ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hp)
    ((pq.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)).resolve_left hnd)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p,q,pp,pq,hp4,hq4,h,hd,hpodd,hqodd⟩
  · exact ⟨q,p,pq,pp,hq4,hp4,h,by rw [mul_comm]; exact hd,hqodd,hpodd⟩

lemma edge (b : ℕ) (hb : 8 ≤ b) :
    ∃ t u : ℕ, Odd t ∧ u%4 = 1 ∧ u ≤ 128*t+129 ∧
      128*b+97 = (32*t+1)^2 + 32*u := by
  let P := fun t : ℕ => Odd t ∧ 32*t^2 + 2*t ≤ 4*b+3
  classical
  let t := Nat.findGreatest P (4*b+3)
  have ht : P t := Nat.findGreatest_spec (by omega : 1 ≤ 4*b+3) ⟨by decide,by norm_num; omega⟩
  obtain ⟨ho,hle⟩ := ht
  have hpos := ho.pos
  have hlt : 4*b+3 < 32*(t+2)^2 + 2*(t+2) := by
    by_contra! h
    have hm : P (t+2) := ⟨by obtain ⟨i,hi⟩ := ho; exact ⟨i+1,by omega⟩,h⟩
    have hh : t+2 ≤ t := Nat.le_findGreatest (by omega : t+2 ≤ 4*b+3) hm
    omega
  let u := 4*b+3 - (32*t^2 + 2*t)
  have hu : u + (32*t^2 + 2*t) = 4*b+3 := Nat.sub_add_cancel hle
  have hu4 : u%4 = 1 := by obtain ⟨i,hi⟩ := ho; omega
  refine ⟨t,u,ho,hu4,?_,?_⟩
  · have he : (t+2)^2 = t^2+4*t+4 := by ring
    rw [he] at hlt
    omega
  · nlinarith only [hu]

lemma residual {t u : ℕ}
    (hf : ¬ ∃ w y z : ℤ, (((32*t+1)^2 + 32*u : ℕ):ℤ) = w^2 + 32*y^2 + 32*z^2)
    (x : ℕ) (hx : x ≤ t) :
    ¬ ∃ y z : ℕ, u + 4*x*(32*(t-x)+1) = y^2 + z^2 := by
  rintro ⟨y,z,h⟩
  apply hf
  refine ⟨32*(t:ℤ)+1-64*x,y,z,?_⟩
  have he : (u:ℤ) + 4*x*(32*((t-x : ℕ):ℤ)+1) = (y:ℤ)^2 + (z:ℤ)^2 := by
    exact_mod_cast h
  rw [Int.ofNat_sub hx] at he
  push_cast
  linear_combination 32 * he

lemma covering {t u : ℕ} (hu : u%4 = 1)
    (hf : ¬ ∃ w y z : ℤ, (((32*t+1)^2 + 32*u : ℕ):ℤ) = w^2 + 32*y^2 + 32*z^2) :
    (∀ x : ℕ, x ≤ t →
      let r := u + 4*x*(32*(t-x)+1)
      ∃ l : ℕ, l.Prime ∧ l%4 = 3 ∧ l*(l+4) ≤ r ∧ Odd (padicValNat l r)) := by
  intro x hx
  let r := u + 4*x*(32*(t-x)+1)
  have hr : r%4 = 1 := by
    dsimp only [r]
    rw [Nat.mul_assoc]
    omega
  have hbad := residual hf x hx
  obtain ⟨p,q,hp,_,hp4,hq4,hlt,hdv,hodd,_⟩ := bad_pair hr hbad
  have hle : p * (p + 4) ≤ r :=
    (Nat.mul_le_mul_left p (by omega : p + 4 ≤ q)).trans (Nat.le_of_dvd (by omega) hdv)
  exact ⟨p,hp,hp4,hle,hodd⟩

lemma shared (h₁ : H1) {t u p : ℕ} (ht : Odd t) (hu : u%4 = 1)
    (hub : u ≤ 128*t + 129) (hp : p.Prime) (h4 : p%4 = 3)
    (hpu : Odd (padicValNat p u)) (hpv : Odd (padicValNat p (u+4*t)))
    (hns : ¬ IsSquare ((32*t+1)^2 + 32*u)) :
    ∃ w y z : ℤ, (((32*t+1)^2 + 32*u : ℕ):ℤ) = w^2 + 32*y^2 + 32*z^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdu : p ∣ u := (dvd_iff_padicValNat_ne_zero (by omega : u ≠ 0)).mpr hpu.pos.ne'
  have hdv : p ∣ u+4*t :=
    (dvd_iff_padicValNat_ne_zero (by omega : u+4*t ≠ 0)).mpr hpv.pos.ne'
  have hp3 : 3 ≤ p := by omega
  have hp4 : ¬ p ∣ 4 := by
    intro hd
    have hl := Nat.le_of_dvd (by decide : 0 < 4) hd
    have he : p = 3 := by omega
    rw [he] at hd
    omega
  have hdt := (hp.dvd_mul.mp ((Nat.dvd_add_right hdu).mp hdv)).resolve_left hp4
  obtain ⟨i,rfl⟩ := hdt
  obtain ⟨j,rfl⟩ := hdu
  have hi : Odd i := Odd.of_dvd_nat ht (dvd_mul_left i p)
  have hj : j%4 = 3 := by
    rw [Nat.mul_mod,h4] at hu
    omega
  have hjb : j ≤ 128*i+43 := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    nlinarith only [hub,hp3]
  have hjp : j ≠ 0 := by omega
  have hval (d : ℕ) (hd : d ≠ 0) (ho : Odd (padicValNat p (p*d))) :
      Even (padicValNat p d) := by
    rw [padicValNat.mul hp.ne_zero hd, padicValNat.self hp.one_lt] at ho
    obtain ⟨m,hm⟩ := ho
    exact ⟨m,by omega⟩
  rw [show p*j + 4*(p*i) = p*(j+4*i) by ring] at hpv
  by_contra hf
  have hh := h₁ p i j hp h4 hi hj hjb (hval _ hjp hpu) (hval _ (by omega) hpv)
    hub hns (covering hu hf)
  rcases hh with ⟨rfl,rfl,rfl|rfl|rfl⟩
  · exact hf ⟨17,9,21,by norm_num⟩
  · exact hf ⟨17,3,27,by norm_num⟩
  · exact hf ⟨81,7,23,by norm_num⟩

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R1.H1 := by
  intro h₁ h₂ b h0 h40
  by_cases hb : 8 ≤ b
  swap
  · have hlo : 1 ≤ b := by omega
    have hhi : b ≤ 7 := by omega
    interval_cases b
    · exact ⟨15,0,0,by norm_num⟩
    · exact ⟨15,0,2,by norm_num⟩
    · exact ⟨15,2,2,by norm_num⟩
    · exact ⟨17,1,3,by norm_num⟩
    · exact ⟨15,0,4,by norm_num⟩
    · exact ⟨15,2,4,by norm_num⟩
    · exact ⟨31,0,1,by norm_num⟩
  obtain ⟨t,u,ht,hu,hub,he⟩ := edge b hb
  by_cases hs : IsSquare (128*b+97)
  · obtain ⟨m,hm⟩ := hs
    exact ⟨m,0,0,by rw [hm]; push_cast; ring⟩
  rw [he] at hs ⊢
  by_contra hfail
  have hrep : ¬ ∃ y z : ℕ, u = y^2 + z^2 := by
    simpa using residual hfail 0 (Nat.zero_le t)
  have hrep' : ¬ ∃ y z : ℕ, u+4*t = y^2 + z^2 := by
    simpa using residual hfail t le_rfl
  by_cases hsame : ∃ p : ℕ, p.Prime ∧ p%4 = 3 ∧
      Odd (padicValNat p u) ∧ Odd (padicValNat p (u+4*t))
  · obtain ⟨p,hp,h4,hpu,hpv⟩ := hsame
    exact hfail (shared h₁ ht hu hub hp h4 hpu hpv hs)
  obtain ⟨p,q,hp,hq,hp4,hq4,hpq,hdu,hpu,hqu⟩ := bad_pair hu hrep
  obtain ⟨r,s,hr,hs',hr4,hs4,hrs,hdv,hrv,hsv⟩ :=
    bad_pair (by omega : (u+4*t)%4 = 1) hrep'
  have hdist {l m : ℕ} (hl : l.Prime) (h4 : l%4 = 3) (hlu : Odd (padicValNat l u))
      (hmv : Odd (padicValNat m (u+4*t))) : l ≠ m := by
    rintro rfl
    exact hsame ⟨_,hl,h4,hlu,hmv⟩
  have hne : (u,u+4*t) ≠ (129,133) := by
    intro h
    simp only [Prod.mk.injEq] at h
    have ht1 : t = 1 := by omega
    rw [ht1,h.1] at he
    omega
  have hh := h₂ t u ht hu hub hne
    ⟨p,q,r,s,hp,hq,hr,hs',hp4,hq4,hr4,hs4,hpq,hrs,hdist hp hp4 hpu hrv,
      hdist hp hp4 hpu hsv,hdist hq hq4 hqu hrv,hdist hq hq4 hqu hsv,hdu,hdv,hpu,hqu,hrv,hsv⟩
    hs (covering hu hfail)
  rcases hh with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl⟩
  · exact hfail ⟨17,3,15,by norm_num⟩
  · exact hfail ⟨47,3,13,by norm_num⟩
  · exact hfail ⟨17,7,15,by norm_num⟩
  · exact hfail ⟨49,44,84,by norm_num⟩

end OMA.R_mo_302465_R1_H2_R1_H1_R2
