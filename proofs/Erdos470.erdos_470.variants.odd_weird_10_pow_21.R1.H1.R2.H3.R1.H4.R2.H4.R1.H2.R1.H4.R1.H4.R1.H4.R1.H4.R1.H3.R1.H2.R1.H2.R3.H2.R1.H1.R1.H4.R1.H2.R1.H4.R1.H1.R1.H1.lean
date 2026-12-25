import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1

/- Use primitive deficiency to bound the extra multiplier beyond the
minimal powers. It is 1, 19 or 31. When it is 19, AM–GM forces
large excess. For multiplier 31, sigma modulo 27 avoids
all the small gaps. For multiplier 1, the two possible gaps give a short
list of congruence classes for the product of the four remaining primes.
The certificate tests the two smallest primes against this list.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def Reaches (D : Finset ℕ) (t : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = t

private lemma Reaches.mono {D E : Finset ℕ} {t : ℕ} (h : Reaches D t) (sub : D ⊆ E) :
    Reaches E t := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨S,hS.trans sub,e⟩

private lemma Reaches.add {D : Finset ℕ} {t : ℕ} (h : Reaches D t) {d : ℕ} (fresh : d ∉ D) :
    Reaches (insert d D) (d+t) := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨insert d S,insert_subset_insert d hS,by rw [sum_insert (fun hd => fresh (hS hd)),e]⟩

-- Bit t records whether a subset has sum t.
private def mask : List ℕ → ℕ
  | [] => 1
  | d::ds => let n := mask ds; n ||| (n <<< d)

private lemma mask_sound (ds : List ℕ) (nd : ds.Nodup) (t : ℕ)
    (bit : (mask ds).testBit t = true) : Reaches ds.toFinset t := by
  induction ds generalizing t with
  | nil =>
    change ((2:ℕ)^0).testBit t = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact ⟨∅,empty_subset _,by simpa using bit⟩
  | cons d ds ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons]
    simp only [mask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with h | ⟨le,h⟩
    · exact (ih nd t h).mono (subset_insert _ _)
    · simpa only [Nat.add_sub_of_le le] using (ih nd (t-d) h).add
        (d := d) (by simpa using fresh)

private def seed : List ℕ :=
  [1,3,7,9,13,19,21,27,31,39,
   57,63,91,93,117,133,169,171,189,217,
   247,273]

-- Once the interval is long enough we need only the endpoints.
private def chain (lo : ℕ) : ℕ → List ℕ → ℕ
  | hi, [] => hi
  | hi, d::ds => if d+lo ≤ hi+1 then chain lo (hi+d) ds else 0

private def Covers (D : Finset ℕ) (lo hi : ℕ) :=
  ∀ t : ℕ, lo ≤ t → t ≤ hi → Reaches D t

private lemma grow (lo hi : ℕ) (xs ds : List ℕ) (nd : (ds ++ xs).Nodup)
    (h : Covers xs.toFinset lo hi) (pos : 0 < lo) :
    Covers (ds ++ xs).toFinset lo (chain lo hi ds) := by
  induction ds generalizing xs hi with
  | nil => simpa [chain] using h
  | cons d ds ih =>
    change (d :: (ds ++ xs)).Nodup at nd
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [List.mem_append,not_or] at fresh
    rw [chain]
    split
    · rename_i hb
      have nd' : (ds ++ d :: xs).Nodup := by
        obtain ⟨nd₁,nd₂,disj⟩ := List.nodup_append.mp nd
        refine List.nodup_append.mpr ⟨nd₁,List.nodup_cons.mpr ⟨fresh.2,nd₂⟩,?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact fun e => fresh.1 (e ▸ ha)
        · exact disj a ha b hb
      have sub : (ds ++ d :: xs).toFinset ⊆ (d :: ds ++ xs).toFinset := by
        intro a hmem
        simp at hmem ⊢
        tauto
      have step : Covers (d :: xs).toFinset lo (hi+d) := by
        rw [List.toFinset_cons]
        intro t hl hu
        by_cases ht : t ≤ hi
        · exact (h t hl ht).mono (subset_insert _ _)
        · have eq : d + (t-d) = t := by omega
          simpa only [eq] using (h (t-d) (by omega) (by omega)).add
            (d := d) (by simpa using fresh.2)
      exact fun t l u => (ih _ _ nd' step _ l u).mono sub
    · intro t ht hu
      omega

private def B : ℕ := 27*7*169*19*31

private def more : List ℕ :=
  [279,351,399,403,507,513,589,651,741,
   819,837,1183,1197,1209,1521,1729,1767,1953,
   2223,2457,2821,3211,3549,3591,3627,4123,4563,
   5187,5239,5301,5859,6669,7657,8463,9633,10647,
   10881,12369,15561,15717,15903,22477,22971,25389,28899,
   31941,36673,37107,46683,47151,53599,67431,68913,76167,
   86697,99541,110019,111321,141453,160797,202293,206739,298623,
   330057,482391,606879,696787,895869,990171,1447173,2090361,2687607,
   6271083]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 10000000)
    (low : 23 ≤ t ∨ t%27 = 0 ∨ t%27 = 9 ∨ 6 ∣ t ∧ t ≠ 6 ∧ t ≠ 18) : Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 10000000 ≤ chain 23 1000 more := by decide +kernel
  have cert : ∀ u ∈ List.range 1001, 23 ≤ u ∨ u%27 = 0 ∨ u%27 = 9 ∨ 6 ∣ u ∧ u ≠ 6 ∧ u ≠ 18 →
      (mask seed).testBit u = true := by decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 1000) (hl : 23 ≤ u ∨ u%27 = 0 ∨ u%27 = 9 ∨ 6 ∣ u ∧ u ≠ 6 ∧ u ≠ 18) :
      Reaches seed.toFinset u :=
    mask_sound _ (List.nodup_append.mp hd).2.1 u (cert u (List.mem_range.mpr (by omega)) hl)
  by_cases small : t ≤ 1000
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 23 1000 := fun u l r => hseed u r (.inl l)
  exact (grow 23 1000 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 23*p + 23 ≤ H) (cov : Covers b.divisors 23 H) :
    Covers (b*p).divisors 23 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-23)/p
  have jlo : 23 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 23).trans high)
  let i := 23 + (t-23)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-23) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-23) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  obtain ⟨V,hV,eV⟩ := cov j jlo jhi
  have disj : Disjoint U (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,_,rfl⟩ := mem_image.mp h₂
    exact np (dvd_trans (dvd_mul_right p r) (Nat.mem_divisors.mp (hU h₁)).1)
  refine ⟨U ∪ V.image (p * ·),union_subset (hU.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      eU,← mul_sum,eV,eq]

-- Separate multiples of p from the divisors prime to p. The latter divide
-- n / p^e, which sharpens the excess estimate whenever an exponent repeats.
private lemma excess_bound {n p e : ℕ} (hn : 0 < n) (hp : p.Prime)
    (pe : 0 < e) (dvd : p^e ∣ n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    σ 1 n < 2*n + 2*(n / p^e) := by
  have def_lt {d : ℕ} (hd : d ∣ n) (big : 1 < d) : σ 1 (n/d) < 2*(n/d) := by
    have bad := prim (n/d) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hn big⟩)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at bad
    omega
  have pd : p ∣ n := dvd_trans (dvd_pow_self p pe.ne') dvd
  have hl := Nat.mul_lt_mul_of_pos_left (def_lt pd hp.one_lt) hp.pos
  rw [show p*(2*(n/p)) = 2*n by rw [mul_left_comm,Nat.mul_div_cancel' pd]] at hl
  have hr := def_lt dvd (one_lt_pow₀ hp.one_lt pe.ne')
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add hl hr)
  simp only [sigma_one_apply]
  let S := (n/p).divisors.image (p * ·)
  have sub : n.divisors ⊆ S ∪ (n / p^e).divisors := by
    intro d hd
    have div := (Nat.mem_divisors.mp hd).1
    rw [mem_union]
    by_cases hit : p ∣ d
    · obtain ⟨q,rfl⟩ := hit
      exact .inl (mem_image.mpr ⟨q,Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd pd).mpr div,(Nat.div_pos (Nat.le_of_dvd hn pd) hp.pos).ne'⟩,rfl⟩)
    · have co := (hp.coprime_iff_not_dvd.mpr hit).symm.pow_right e
      have div' : d ∣ (n / p^e) * p^e := by rwa [Nat.div_mul_cancel dvd]
      exact .inr (Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_right div',
        (Nat.div_pos (Nat.le_of_dvd hn dvd) (pow_pos hp.pos _)).ne'⟩)
  have total : ∑ i ∈ S, i = p * ∑ i ∈ (n/p).divisors, i := by
    unfold S
    rw [sum_image (by exact fun _ _ _ _ eq => Nat.mul_left_cancel hp.pos eq),mul_sum]
  rw [← total]
  refine (sum_le_sum_of_subset sub).trans ?_
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i := 1) hp

private lemma sigma_base : σ 1 B = 37478400 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7*169*19) 31),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7*169) 19),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7) 169),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 7),
    sigma_prime (by decide : Nat.Prime 31),sigma_prime (by decide : Nat.Prime 19),
    sigma_prime (by decide : Nat.Prime 7),show 27 = 3^3 by rfl,show 169 = 13^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 273 ≤ p) : ¬p ∣ B := by
  unfold B
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

private lemma sigma_sq : σ 1 (B*31) = 1163001600 := by
  unfold B
  rw [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7*169*19) (31*31)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7*169) 19),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7) 169),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 7),
    show 31*31 = 31^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31),sigma_prime (by decide : Nat.Prime 19),
    sigma_prime (by decide : Nat.Prime 7),show 27 = 3^3 by rfl,show 169 = 13^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
  norm_num [sum_range_succ]

private lemma coprime_sq {p : ℕ} (hp : p.Prime) (lp : 273 ≤ p) : ¬p ∣ (B*31) := by
  unfold B
  simp only [hp.dvd_mul]
  rintro (((((h|h)|h)|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _
private lemma quad (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
    have v : (4:ℤ)*x*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x : ℤ)-y)]
    exact_mod_cast v
  calc
    256*(a*b*c*d) = 16*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 16*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair (a+b) (c+d)) _
    _ = (a+b+c+d)^4 := by ring

private lemma amgm {p q r s a : ℕ}
    (h : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s) :
    (4*a)^4 < p*q*r*s := by
  let t := p*q*r*s
  let u := p*q*r+p*q*s+p*r*s+q*r*s
  have ag : 256*t^3 ≤ u^4 := by
    unfold u t
    convert quad (p*q*r) (p*q*s) (p*r*s) (q*r*s) using 1
    ring
  have lt : (4*a)^4*t^3 < t*t^3 := by
    calc
      (4*a)^4*t^3 = a^4*(256*t^3) := by ring
      _ ≤ a^4*u^4 := Nat.mul_le_mul_left _ ag
      _ = (a*u)^4 := by rw [mul_pow]
      _ < t^4 := Nat.pow_lt_pow_left h (by decide)
      _ = t*t^3 := by ring
  exact Nat.lt_of_mul_lt_mul_right lt

-- For a deficient product C*p*q*r*s the reciprocal sum is less than
-- the relative shortfall of the prefix divisor sum from 2*C.
private lemma mass {C a L p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 273 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 273 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have d := proper prim (show C*p*q*r*s ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at d
  have lower : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s := by
    suffices 2*C*(a*(p*q*r+p*q*s+p*r*s+q*r*s)) < 2*C*(p*q*r*s) from
      Nat.lt_of_mul_lt_mul_left this
    have ex : p*q*r*s+(p*q*r+p*q*s+p*r*s+q*r*s) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
      clear * - p q r s
      ring_nf
      omega
    have h := Nat.mul_le_mul weight ex
    have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
    linarith only [h,v]
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma successor_pair {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (hp : 273 ≤ p) (hq : 273 ≤ q) : ((p+1)*(q+1))%3 = 0 ∨ ((p+1)*(q+1))%3 = 1 := by
  have hr {x : ℕ} (px : x.Prime) (lx : 273 ≤ x) : (x+1)%3 = 0 ∨ (x+1)%3 = 2 := by
    have nd : ¬3 ∣ x := fun d => (px.eq_one_or_self_of_dvd 3 d).elim (by decide) (by omega)
    omega
  rw [Nat.mul_mod]
  rcases hr pp hp with h|h <;> rcases hr pq hq with i|i <;> rw [h,i] <;> decide

private lemma scale_pair {u v : ℕ} (h : u%3 = 0 ∨ u%3 = 1) (i : v%3 = 0 ∨ v%3 = 1) :
    (1163001600*(u*v))%27 = 0 ∨ (1163001600*(u*v))%27 = 9 := by
  have d : (u*v)%3 = 0 ∨ (u*v)%3 = 1 := by
    rw [Nat.mul_mod]
    rcases h with h|h <;> rcases i with i|i <;> rw [h,i] <;> decide
  rw [show 1163001600*(u*v) = 9*(u*v)+27*(43074133*(u*v)) by ring,Nat.add_mul_mod_self_left]
  clear * - d
  omega

private lemma residue {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 273 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    (σ 1 (B*31*p*q*r*s))%27 = 0 ∨ (σ 1 (B*31*p*q*r*s))%27 = 9 := by
  have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_sq pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (coprime_sq pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (coprime_sq pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (coprime_sq ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_sq]
  rw [show 1163001600*(p+1)*(q+1)*(r+1)*(s+1) = 1163001600*((p+1)*(q+1)*((r+1)*(s+1))) by ring]
  exact scale_pair (successor_pair pp pq hp (by omega))
    (successor_pair pr ps (by omega) (by omega))

private lemma reach {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 273 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (small : s ≤ 2700000) (psmall : p ≤ 100000) (t : ℕ) (ht : t ≤ 10000000*p*q*r*s) (dv : 23 ≤ t ∨ t%27 = 0 ∨ t%27 = 9 ∨ 6 ∣ t ∧ t ≠ 6 ∧ t ≠ 18) :
    Reaches (B*p*q*r*s).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  by_cases low : t ≤ 10000000
  · exact (base_interval t low dv).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have a : Covers B.divisors 23 10000000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have lp := Nat.mul_le_mul_left 10000000 hp
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (10000000*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (10000000*p*q) por
  exact dilate (by positivity) ps ns (by omega) d t (by omega) ht

private lemma bound_by_power {n t m p q r s k e : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ 10000000*k^e) : t ≤ 10000000*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ 10000000*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = 10000000*p*q*r*s*k^e := by ring

private lemma small_first {p q r s : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : 2*18813249*(p*q*r*s) < 37478400*((p+1)*(q+1)*(r+1)*(s+1))) : p ≤ 1030 := by
  by_contra! bad
  have aux (x : ℕ) (hx : 1030 ≤ x) : 1030*(x+1) ≤ 1031*x := by omega
  have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p bad.le) (aux q (by omega)))
    (Nat.mul_le_mul (aux r (by omega)) (aux s (by omega)))
  have g := Nat.mul_le_mul_left (1031^4) (Nat.zero_le (p*q*r*s))
  linarith only [h,v,g]

-- For t = 6e write P = pqrs = 99942400*i+26117053*e and
-- W = (p+1)(q+1)(r+1)(s+1)/16 = 6271083*i+1638766*e.
-- The two constraints p ∣ P and p+1 ∣ 2W combine into one linear
-- congruence modulo p(p+1). Each row stores p and a start value for
-- each e. The modulus after cancellation leaves at most 41 indices.
private def rows : List (ℕ × ℕ × ℕ) :=
  [(277,7688,23064),(281,0,12965),(283,33306,19546),(293,0,0),(307,0,0),
   (311,0,0),(313,18997,7850),(317,0,2624),(331,32692,43130),(337,0,0),
   (347,0,16938),(349,0,0),(353,0,3715),(359,0,0),(367,21246,63738),
   (373,6715,20145),(379,0,0),(383,0,16482),(389,0,0),(397,14577,43731),
   (401,0,6008),(409,7118,21354),(419,0,0),(421,38317,26120),(431,0,0),
   (433,0,0),(439,60098,83714),(443,0,19976),(449,0,0),(457,58133,69746),
   (461,0,0),(463,23742,71226),(467,0,0),(479,0,2194),(487,95734,49546),
   (491,0,23814),(499,68048,79394),(503,0,0),(509,0,28849),(521,0,0),
   (523,27886,83658),(541,102127,13159),(547,53114,9464),(557,0,0),(563,0,10380),
   (569,0,0),(571,0,0),(577,71060,46427),(587,0,0),(593,0,0),
   (599,0,57394),(601,0,0),(607,0,0),(613,108985,138764),(617,0,54746),
   (619,0,0),(631,82742,48830),(641,0,21096),(643,0,0),(647,0,0),
   (653,0,66098),(659,0,42464),(661,18705,56115),(673,144112,205535),(677,0,26487),
   (683,0,0),(691,158738,237128),(701,0,0),(709,225148,172054),(719,0,0),
   (727,0,0),(733,199969,61885),(739,45558,136674),(743,0,0),(751,257166,206746),
   (757,194328,9178),(761,0,80612),(769,0,0),(773,0,0),(787,76180,228540),
   (797,0,0),(809,0,0),(811,0,0),(821,0,46454),(823,137454,73286),
   (827,0,0),(829,91788,275364),(839,0,0),(853,0,0),(857,0,0),
   (859,66558,199674),(863,0,0),(877,232491,312470),(881,0,0),(883,0,0),
   (887,0,50834),(907,293920,58204),(911,0,0),(919,180498,118754),(929,0,0),
   (937,0,0),(941,0,25434),(947,0,7276),(953,0,0),(967,335582,70690),
   (971,0,0),(977,0,64093),(983,0,30046),(991,0,0),(997,30106,90318),
   (1009,492958,459784),(1013,0,0),(1019,0,29614),(1021,0,0)]

private def qs : List ℕ :=
  [277,281,283,293,307,311,313,317,331,337,347,349,353,359,
   367,373,379,383,389,397,401,409,419,421,431,433,439,443,
   449,457,461,463,467,479,487,491,499,503,509,521,523,541,
   547,557,563,569,571,577,587,593,599,601,607,613,617,619,
   631,641,643,647,653,659,661,673,677,683,691,701,709,719,
   727,733,739,743,751,757,761,769,773,787,797,809,811,821,
   823,827,829,839,853,857,859,863,877,881,883,887,907,911,
   919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,
   1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,
   1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,
   1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,
   1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,
   1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,
   1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,
   1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,
   1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,
   1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,
   1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,
   2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,
   2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,
   2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,
   2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,
   2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,
   2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,
   2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,
   2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,
   2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,
   3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,
   3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,
   3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,
   3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,
   3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,
   3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,
   3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,
   3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,
   3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,
   4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,
   4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,
   4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,
   4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,
   4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,
   4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,
   4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,
   4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,
   5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,
   5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,
   5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,
   5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,
   5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,
   5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,
   5783,5791]

private def allQ : ℕ := 17198620508150550191829108576321630934698304640148273674280665139097793159087529290030613702447298219596797296352987205231790650892572402772770603777727048288460049914124727012559214077072822098947818976342183937489993037410860918291881983047651469685737739196697127051074032518740430301791691347710617256455466261694361482451184846970195693840672155276200450816238134607878013785623984522416341920505467982283051635863803256794464649378299845340262854219451363851830571748580409161758973381960496333042502779740042546362973150198523769331941504961581079708311036271676490161117728791452113923106571850748539063496168883998251727693480699638826868451186255135193897612511009971292198173478130142236998383622868766755521272636918779148202546346784367785859453216747259370904437991938726079122085760471210164114682934018014101848541681160731704740547638183280631576153814709321485872501060074784901598593037749059957628321910640455085194034581790411437954081876190968662707290253630170222655617364189773048444183031672902212225962745127533954628990697711363082957439926031706371605022430848327422266676955490622815911422313975472553696277706579217519733948546017383642004262003150778390799287101158675293759370710821911841294844252229612116436649953012832621253879272462264008967591354335465509666392949906322266610302553953696874166268125847633761025983951009099031653933917780214062915333145695873282501685556569496750200241624977557399564676101977037000342320324118375655177809201161367367844058020901036957515703376987775067429402401128683950461609333203853271425309017925548211723281588435017144660243539884701438556457434908836143468474403770776069799758513450883794622108371406253957087407949434701069546499687219881641414296252304397635096711853214899558825940369457280650502816964994229696255924937159877270587819566755938702909897667323792719254989682087969540797165619580509307054131333697259491142457312810699562257172391846247024304094401413179269081343099198452524720442753310712531198146864617112410870217563017358277577822672106943274307473383235574634339191929501651465310840602471694058037718016586816539572492010301573905589970416207293484920393080414886687707778974778515092002188062754316766963598990519927524156820352258290055658276991058201061072269324780502149727062047251422082653590917662124892885450135390377836506465763645376838371159789

private def safe (p e i : ℕ) : Prop :=
  let P := 99942400*i+26117053*e
  let W := 6271083*i+1638766*e
  i < 531847 → p*p ≤ Nat.gcd P allQ →
    ∀ q ∈ qs, p < q → q ∣ P → ¬ (p+1)*(q+1) ∣ 4*W

private instance (p e i : ℕ) : Decidable (safe p e i) := by unfold safe; infer_instance

private def valid (p e r : ℕ) : Prop :=
  let L := p*(p+1)
  let a := (p+1)*99942400 + 2*p*6271083
  let b := ((p+1)*26117053 + 2*p*1638766)*e
  let D := L / L.gcd a
  L.gcd a ∣ b → 13207 ≤ D ∧ r < D ∧ L ∣ a*r+b ∧
    ∀ j ∈ List.range 41, safe p e (r+D*j)

private instance (p e r : ℕ) : Decidable (valid p e r) := by unfold valid; infer_instance

-- Trial division below 80 recognized by one gcd.
private def trial : ℕ := 3217644767340672907899084554130

private lemma hits {p : ℕ} (hp : p.Prime) {xs : List ℕ} (d : p ∣ xs.prod) :
    ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil => exact False.elim (hp.not_dvd_one d)
  | cons a xs ih =>
    rw [List.prod_cons,hp.dvd_mul] at d
    rcases d with h|h
    · exact ⟨a,.head _,h⟩
    obtain ⟨x,hx,dx⟩ := ih h
    exact ⟨x,.tail _ hx,dx⟩

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 273 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79],
        0 < (y : ℕ) ∧ y < 273 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

set_option maxRecDepth 12500 in
private lemma second_list {q : ℕ} (hq : q.Prime) (m : 273 ≤ q) (v : q ≤ 5800) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 5801, 273 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 5800 ∧ Nat.gcd y trial = 1 := by decide +kernel
  obtain ⟨a,da⟩ := dx
  have ma : a < 22 := by
    have := Nat.mul_le_mul_right a m
    have := (h x hx).1
    omega
  have sa : a = 1 := by
    have cd : Nat.gcd a trial = 1 := Nat.Coprime.of_dvd_left ⟨q,da.trans (Nat.mul_comm _ _)⟩ (h x hx).2
    have c : ∀ u ∈ List.range 22, Nat.gcd u trial = 1 → u = 1 := by decide +kernel
    exact c a (List.mem_range.mpr ma) cd
  simpa only [da,sa,mul_one] using hx

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private lemma first_list {p e : ℕ} (pp : p.Prime) (hp : 273 ≤ p) (mp : p ≤ 1030)
    (he : e = 1 ∨ e = 3) : ∃ r, valid p e r := by
  have cover : ∀ i ∈ List.range 1031, 273 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst := by
    decide +kernel
  have cert : ∀ r ∈ rows, valid r.1 1 r.2.1 ∧ valid r.1 3 r.2.2 := by decide +kernel
  obtain ⟨r,hr,er⟩ := List.mem_map.mp (cover p (List.mem_range.mpr (by omega)) hp (no_small pp hp))
  rw [← er]
  rcases he with rfl|rfl
  · exact ⟨_,(cert r hr).1⟩
  · exact ⟨_,(cert r hr).2⟩

private lemma linear {a b L r i : ℕ} (hl : 0 < L) (h : L ∣ a*i+b)
    (hi : i < 531847) (d : 13207 ≤ L / L.gcd a) (hr : r < L / L.gcd a)
    (s : L ∣ a*r+b) : ∃ j ∈ List.range 41, i = r + L / L.gcd a * j := by
  let D := L / L.gcd a
  have c : a*i+b ≡ a*r+b [MOD L] := (Nat.modEq_zero_iff_dvd.mpr h).trans
    (Nat.modEq_zero_iff_dvd.mpr s).symm
  have v : i % D = r % D := Nat.ModEq.cancel_left_div_gcd hl
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) c)
  rw [Nat.mod_eq_of_lt hr] at v
  refine ⟨i/D,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by unfold D; omega)).mpr ?_),?_⟩
  · unfold D; omega
  · simpa only [v] using (Nat.mod_add_div i D).symm

private lemma no_pair {p q i e : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 273 ≤ p)
    (mp : p ≤ 1030) (hpq : p < q) (mq : q ≤ 5800)
    (hi : i < 531847) (he : e = 1 ∨ e = 3)
    (dp : p ∣ 99942400*i+26117053*e) (dq : q ∣ 99942400*i+26117053*e)
    (sp : p+1 ∣ 2*(6271083*i+1638766*e))
    (sq : (p+1)*(q+1) ∣ 4*(6271083*i+1638766*e)) : False := by
  let L := p*(p+1)
  let a := (p+1)*99942400 + 2*p*6271083
  let b := ((p+1)*26117053 + 2*p*1638766)*e
  have hl : 0 < L := Nat.mul_pos pp.pos (Nat.succ_pos _)
  have s : L ∣ a*i+b := by
    rw [show a*i+b = (99942400*i+26117053*e)*(p+1) + p*(2*(6271083*i+1638766*e)) by
      unfold a b; ring]
    exact dvd_add (Nat.mul_dvd_mul dp (dvd_refl _)) (Nat.mul_dvd_mul (dvd_refl _) sp)
  have t : L.gcd a ∣ b := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right L a) i)).mpr ((Nat.gcd_dvd_left _ _).trans s)
  obtain ⟨r,hr⟩ := first_list pp hp mp he
  obtain ⟨d,u,h,v⟩ := hr t
  obtain ⟨j,hj,w⟩ := linear hl s hi d u h
  have ok : safe p e i := by rw [w]; exact v j hj
  obtain ⟨iq,aq⟩ := second_list pq (hp.trans hpq.le) mq
  have ap := (second_list pp hp (hpq.le.trans mq)).2
  have cp := (pq.coprime_iff_not_dvd.mpr (fun d => hpq.not_ge (Nat.le_of_dvd pp.pos d))).symm
  have g := Nat.dvd_gcd (cp.mul_dvd_of_dvd_of_dvd dp dq) (cp.mul_dvd_of_dvd_of_dvd ap aq)
  have pos : 0 < 99942400*i+26117053*e := by omega
  exact ok hi ((Nat.mul_le_mul_left p hpq.le).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) g))
    q iq hpq dq sq

private lemma parameter {P W e : ℕ} (he : e = 1 ∨ e = 3)
    (eq : 6271083*P + e = 99942400*W) (lt : 18813249*P < 10^21) :
    ∃ i < 531847, P = 99942400*i+26117053*e ∧ W = 6271083*i+1638766*e := by
  have d : 6271083*P+e ≡ 0 [MOD 99942400] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have k : 6271083*(26117053*e)+e ≡ 0 [MOD 99942400] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨1638766*e,by omega⟩
  have j : P%99942400 = 26117053*e%99942400 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 99942400 6271083 = 1)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (d.trans k.symm))
  rw [Nat.mod_eq_of_lt (by omega : 26117053*e < 99942400)] at j
  have h := Nat.mod_add_div P 99942400
  refine ⟨P/99942400, ?_, ?_, ?_⟩ <;> omega

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 273 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private lemma only_one {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 273 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 37478400*((p+1)*(q+1)*(r+1)*(s+1)) = 2*18813249*(p*q*r*s)+t)
    (lt : 18813249*(p*q*r*s) < 10^21) :
    6 ∣ t ∧ t ≠ 6 ∧ t ≠ 18 := by
  have vv : 6 ∣ t := by omega
  suffices not_bad : ∀ e : ℕ, e = 1 ∨ e = 3 → t ≠ 6*e from
    ⟨vv,not_bad 1 (.inl rfl),not_bad 3 (.inr rfl)⟩
  intro e he te
  have mp := small_first hpq hqr hrs (by rw [eq]; omega)
  have mq : q ≤ 5800 := by
    by_contra! bad
    have v := Nat.mul_le_mul_left 18813249 (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul hp bad.le) (show 5800 ≤ r by omega))
      (show 5800 ≤ s by omega))
    exact (by decide : 10^21 ≤ 18813249*(273*5800*5800*5800)).not_gt (v.trans_lt lt)
  obtain ⟨a,ha⟩ := plus_two pp hp
  obtain ⟨b,hb⟩ := plus_two pq (by omega)
  obtain ⟨c,hc⟩ := plus_two pr (by omega)
  obtain ⟨d,hd⟩ := plus_two ps (by omega)
  rw [ha,hb,hc,hd,show 2*a*(2*b)*(2*c)*(2*d) = 16*(a*b*c*d) by ring] at eq
  have norm : 6271083*(p*q*r*s)+e = 99942400*(a*b*c*d) := by clear * - eq te; omega
  obtain ⟨i,hi,hP,hW⟩ := parameter he norm lt
  apply no_pair pp pq hp mp hpq mq hi he
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [ha,← hW]; exact ⟨b*c*d,by ring⟩
  · rw [ha,hb,← hW]; exact ⟨c*d,by ring⟩

private lemma simple_gap {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 273 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : σ 1 (B*p*q*r*s) = 2*(B*p*q*r*s)+t) (lt : B*p*q*r*s < 10^21) :
    6 ∣ t ∧ t ≠ 6 ∧ t ≠ 18 := by
  have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_B pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (coprime_B pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (coprime_B pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (coprime_B ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_base] at eq
  have v : B*p*q*r*s = 18813249*(p*q*r*s) := by unfold B; ring
  rw [v] at eq lt
  apply only_one pp pq pr ps (by omega) hpq hqr hrs _ lt
  linarith only [eq]

private lemma sigma_nineteen : σ 1 (B*19) = 713963520 := by
  unfold B
  rw [show 27*7*169*19*31*19 = 27*7*169*(19*19)*31 by ring]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7*169*(19*19)) 31),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7*169) (19*19)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*7) 169),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 7),
    show 19*19 = 19^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),sigma_prime (by decide : Nat.Prime 31),
    sigma_prime (by decide : Nat.Prime 7),show 27 = 3^3 by rfl,show 169 = 13^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
  norm_num [sum_range_succ]

private lemma coprime_nineteen {p : ℕ} (hp : p.Prime) (lp : 273 ≤ p) : ¬p ∣ (B*19) := by
  unfold B
  simp only [hp.dvd_mul]
  rintro (((((h|h)|h)|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

-- With 19 repeated, small excess would force too small a reciprocal sum.
private lemma large_gap {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 273 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : σ 1 (B*19*p*q*r*s) = 2*(B*19*p*q*r*s)+t) (lt : B*19*p*q*r*s < 10^21) :
    23 ≤ t := by
  have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_nineteen pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (coprime_nineteen pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (coprime_nineteen pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (coprime_nineteen ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_nineteen] at eq
  by_contra! h
  have ex : p*q*r*s+(p*q*r+p*q*s+p*r*s+q*r*s)+1 ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    clear * - p q r s
    ring_nf
    omega
  have lo : 400*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s := by
    unfold B at eq
    linarith only [eq,h,ex,Nat.zero_le (p*q*r*s)]
  rw [show B*19*p*q*r*s = B*19*(p*q*r*s) by ring] at lt
  exact (show 10^21 ≤ B*19*(4*400)^4 by decide).not_gt
    ((Nat.mul_le_mul_left _ (amgm lo).le).trans_lt lt)

private lemma scale_factors {a b : ℕ} (u : a = 1 ∨ 51 ≤ a) (v : b = 1 ∨ 51 ≤ b) :
    a*b = 1 ∨ 51 ≤ a*b := by
  rcases u with rfl|u
  · simpa only [one_mul]
  rcases v with rfl|v
  · exact .inr (by simpa only [mul_one])
  exact .inr (u.trans (Nat.le_mul_of_pos_right _ (by omega)))

private lemma extra {p i : ℕ} (hp : 51 ≤ p) (hi : 0 < i) :
    ∃ a, p^i = p*a ∧ (a = 1 ∨ 51 ≤ a) := by
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨p^i,pow_succ' _ _,?_⟩
    cases i with
    | zero => exact .inl rfl
    | succ i =>
      have h : 0 < p := by omega
      exact .inr (hp.trans (by rw [pow_succ']; exact Nat.le_mul_of_pos_right _ (by positivity)))

private lemma multiplier {p q r s a y i j k l : ℕ} (hp : 273 ≤ p) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hy : 1 ≤ y) (ha : 1 ≤ a) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 0 < l) : ∃ m, 3^3*(7^1*(13^2*(19^y*(31^a*(p^i*(q^j*(r^k*s^l))))))) =
        B*p*q*r*s*m ∧ (m = 1 ∨ m = 31 ∨ m = 19 ∨ 51 ≤ m) := by
  obtain ⟨u,eu,hu⟩ := extra (p := p) (by omega) hi
  obtain ⟨v,ev,hv⟩ := extra (p := q) (by omega) hj
  obtain ⟨w,ew,hw⟩ := extra (p := r) (by omega) hk
  obtain ⟨z,ez,hz⟩ := extra (p := s) (by omega) hl
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
  refine ⟨19^c*31^b*(u*v*(w*z)),?_,?_⟩
  · rw [eu,ev,ew,ez,pow_succ (31 : ℕ) b,pow_succ (19 : ℕ) c]
    unfold B
    ring
  rcases scale_factors (scale_factors hu hv) (scale_factors hw hz) with h|h
  · rw [h,mul_one]
    rcases c with _|_|c
    · rw [pow_zero,one_mul]
      rcases b with _|_|b
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ((by decide : 51 ≤ 31^2).trans
          (Nat.pow_le_pow_right (by decide) (by omega)))))
    · cases b with
      | zero => exact .inr (.inr (.inl rfl))
      | succ b =>
        exact .inr (.inr (.inr ((by decide : 51 ≤ 19^1*31^1).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))))
    · exact .inr (.inr (.inr (((by decide : 51 ≤ 19^2).trans
        (Nat.pow_le_pow_right (by decide) (by omega))).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))))
  exact .inr (.inr (.inr (h.trans (Nat.le_mul_of_pos_left _ (by positivity)))))

private lemma no_weird {n p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 273 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (decomp : ∃ m, n = B*p*q*r*s*m ∧ (m = 1 ∨ m = 31 ∨ m = 19 ∨ 51 ≤ m))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨m,eqm,shape⟩ := decomp
  have div : B*p*q*r*s ∣ n := ⟨m,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have small : s ≤ 2700000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  have psmall : p ≤ 100000 := by
    by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B bad.le)
      (bad.le.trans hpq.le)) (bad.le.trans (hpq.le.trans hqr.le)))
      (bad.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (by decide : 10^21 ≤ B*100000*100000*100000*100000).not_gt (h.trans_lt (le.trans_lt lt))
  have mp : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at eqm; omega
  have ms : m ≤ 50 := mass (a := 253) pp pq pr ps hp hpq hqr hrs bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have hm : m = 1 ∨ m = 31 ∨ m = 19 := by clear * - ms shape; omega
  have dv : 23 ≤ t ∨ t%27 = 0 ∨ t%27 = 9 ∨ 6 ∣ t ∧ t ≠ 6 ∧ t ≠ 18 := by
    rcases hm with hm|hm|hm
    · have ex : n = B*p*q*r*s := by simpa only [hm,mul_one] using eqm
      rw [ex] at eq lt
      exact .inr (.inr (.inr (simple_gap pp pq pr ps hp hpq hqr hrs eq lt)))
    case inr.inr =>
      have ex : n = B*19*p*q*r*s := by rw [eqm,hm]; ring
      rw [ex] at eq lt
      exact .inl (large_gap pp pq pr ps hp hpq hqr hrs eq lt)
    have h := residue pp pq pr ps hp hpq hqr hrs
    have ex : n = B*31*p*q*r*s := by rw [eqm,hm]; ring
    rw [← ex,eq] at h
    have d : 27 ∣ n := by
      rw [ex]
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 27 ∣ B) _
    clear * - h d
    omega
  have ds : s^1 ∣ n := by
    rw [pow_one,eqm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have strict : t < n := by
    have v := excess_bound pos ps (by decide : 0 < 1) ds prim
    rw [eq,pow_one] at v
    have low := Nat.mul_le_mul_left (n/s) (show 3 ≤ s by clear * - hp hpq hqr hrs; omega)
    have g : n/s*s ≤ n := Nat.div_mul_le_self n s
    clear * - v low g pos
    omega
  have up := bound_by_power pos prim eq eqm ps (by decide) ds (by clear * - hm hp hpq hqr hrs; unfold B; rw [pow_one]; omega)
  have reached := (reach pp pq pr ps hp hpq hqr hrs small psmall t up dv).mono
    (Nat.divisors_subset_of_dvd (show n ≠ 0 from pos.ne') ⟨m,eqm⟩)
  obtain ⟨S,hS,hs⟩ := reached
  have sub : S ⊆ n.properDivisors := by
    intro d hd
    have d₀ := (Nat.mem_divisors.mp (hS hd)).1
    have d₁ := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [hs] at d₁
    exact Nat.mem_properDivisors.mpr ⟨d₀,d₁.trans_lt strict⟩
  apply weird.2
  refine ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have add := sum_sdiff sub (f := fun i : ℕ => i)
  rw [hs] at add
  clear * - add ab
  unfold t at add
  omega

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro _ xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_four.mp len
  rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,hs,_,ps,_,hl,_⟩
  cases slots
  rename_i h₁ slots
  cases slots
  rename_i h₂ slots
  cases slots
  rename_i h₃ slots
  cases slots
  rename_i h₄ slots
  cases slots
  rename_i h₅ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,← h₅.2.1,
    ← h₁.2.2.2 rfl,← h₂.2.2.2 rfl,← h₃.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    (multiplier hp (by omega) (by omega) (by omega) h₄.2.2.1 h₅.2.2.1 hi hj hk hl)
