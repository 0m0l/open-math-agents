import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

/- For the prefix 3²·7·11²·17²·31, primitive deficiency and AM-GM
bound the multiplier of the minimal exponents by 42. When 11 occurs
twice, 7 divides the excess. When it occurs three times, the only
uncovered excess is 6. It fixes the tail product modulo 3988701184,
leaving 334 possible products. Check the first prime and its successor
against each. Larger excesses are covered by disjoint dilations.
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
  [1,3,7,9,11,17,21,31,33,51,
   63,77,93,99,119,121,153,187,217,231,
   279]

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

private def B : ℕ := 9*7*121*289*31

private def more : List ℕ :=
  [289,341,357,363,527,561,651,693,847,
   867,1023,1071,1089,1309,1581,1683,1953,2023,
   2057,2387,2541,2601,3069,3179,3689,3751,3927,
   4743,5797,6069,6171,7161,7623,8959,9537,11067,
   11253,11781,14399,17391,18207,18513,21483,22253,26257,
   26877,28611,33201,33759,34969,40579,43197,52173,62713,
   63767,66759,78771,80631,98549,104907,121737,129591,188139,
   191301,200277,236313,244783,295647,314721,365211,446369,564417,
   573903,689843,734349,886941,1084039,1339107,2069529,2203047,3252117,
   4017321,6208587,7588273,9756351,22764819]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 60000000)
    (low : 7 ≤ t ∨ t = 0) : Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 60000000 ≤ chain 7 1000 more := by decide +kernel
  have cert : ∀ u ∈ List.range 1001, 7 ≤ u ∨ u = 0 →
      (mask seed).testBit u = true := by decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 1000) (hl : 7 ≤ u ∨ u = 0) :
      Reaches seed.toFinset u :=
    mask_sound _ (List.nodup_append.mp hd).2.1 u (cert u (List.mem_range.mpr (by omega)) hl)
  by_cases small : t ≤ 1000
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 7 1000 := fun u l r => hseed u r (.inl l)
  exact (grow 7 1000 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 7*p + 7 ≤ H) (cov : Covers b.divisors 7 H) :
    Covers (b*p).divisors 7 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-7)/p
  have jlo : 7 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 7).trans high)
  let i := 7 + (t-7)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-7) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-7) p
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

private lemma sigma_base : σ 1 B = 135885568 := by
  rw [show B = 3^2*7*11^2*17^2*31^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7*11^2*17^2) (31^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7*11^2) (17^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7) (11^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  norm_num [sum_range_succ]

private lemma sigma_31 : σ 1 (B*31) = 4216699032 := by
  rw [show B*31 = 3^2*7*11^2*17^2*31^2 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7*11^2*17^2) (31^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7*11^2) (17^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7) (11^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  norm_num [sum_range_succ]

private lemma sigma_11 : σ 1 (B*11) = 1495762944 := by
  rw [show B*11 = 3^2*7*11^3*17^2*31^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7*11^3*17^2) (31^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7*11^3) (17^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*7) (11^3)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 279 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 289 = 17*17 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|(h|h))|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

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
    (ps : s.Prime) (hp : 279 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 279 ≤ x → ¬x ∣ C)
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

private lemma reach {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 279 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (small : s ≤ 675000) (t : ℕ) (ht : t ≤ 60000000*p*q*r*s) (dv : 7 ≤ t ∨ t = 0) :
    Reaches (B*p*q*r*s).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  by_cases low : t ≤ 60000000
  · exact (base_interval t low dv).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have a : Covers B.divisors 7 60000000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (60000000*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (60000000*p*q) por
  exact dilate (by positivity) ps ns (by omega) d t (by omega) ht

private lemma bound_by_power {n t m p q r s k e : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ 60000000*k^e) : t ≤ 60000000*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ 60000000*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = 60000000*p*q*r*s*k^e := by ring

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

private def ps : List ℕ :=
  [281,283,293,307,311,313,317,331,337,347,349,353,
   359,367,373,379,383,389,397,401,409,419,421,431,
   433,439,443,449,457,461,463,467,479,487,491,499,
   503,509,521,523,541,547,557,563,569,571,577,587,
   593,599,601,607,613,617,619,631,641,643,647,653,
   659,661,673,677,683,691,701,709,719,727,733,739,
   743,751,757,761,769,773,787,797,809,811,821,823,
   827,829,839,853,857,859,863,877,881,883,887,907,
   911,919,929,937,941,947,953,967,971,977,983,991,
   997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,
   1069]

private def filt : ℕ := 349339665401725089686981946647106870164305497854955054723328949492702206585799646701350453663904538178932032067800992194696811193164465497985116368362072170494002557762450399351882296318183515143685726281679805139854008259661467645075776452140001322416327479013723329866551295577778583454464390531004546454729379671543467206026330531057527

set_option maxRecDepth 3500 in
private lemma no_first {i p : ℕ} (pp : p.Prime) (hp : 279 ≤ p) (mp : p ≤ 1075)
    (hi : i < 334) (dp : p ∣ 3988701184*i+974194383)
    (dw : p+1 ∣ 2*(250413009*i+61160497)) : False := by
  have cover : ∀ x ∈ List.range 1076, 279 ≤ x → Nat.gcd x trial = 1 → x ∈ ps ∧ x ∣ filt := by
    decide +kernel
  have cert : ∀ j ∈ List.range 334, 279 ≤ Nat.gcd (3988701184*j+974194383) filt →
      ∀ x ∈ ps, x ∣ 3988701184*j+974194383 → ¬x+1 ∣ 2*(250413009*j+61160497) := by
    decide +kernel
  obtain ⟨ip,d⟩ := cover p (List.mem_range.mpr (by omega)) hp (no_small pp (by omega))
  have h := Nat.dvd_gcd dp d
  exact cert i (List.mem_range.mpr hi)
    (hp.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) h)) p ip dp dw

private lemma parameter {P W : ℕ} (eq : 250413009*P+1 = 3988701184*W)
    (lt : 751239027*P < 10^21) :
    ∃ i < 334, P = 3988701184*i+974194383 ∧ W = 250413009*i+61160497 := by
  have d : 250413009*P+1 ≡ 0 [MOD 3988701184] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have k : 250413009*974194383+1 ≡ 0 [MOD 3988701184] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨61160497,by decide⟩
  have j : P%3988701184 = 974194383%3988701184 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3988701184 250413009 = 1)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (d.trans k.symm))
  rw [Nat.mod_eq_of_lt (by decide : 974194383 < 3988701184)] at j
  have h := Nat.mod_add_div P 3988701184
  rw [j,add_comm] at h
  refine ⟨P/3988701184, ?_, h.symm, ?_⟩
  · clear * - h lt; omega
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3988701184)
    rw [← eq]
    linarith only [h]

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 279 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private lemma obstruction {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 279 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 1495762944*((p+1)*(q+1)*(r+1)*(s+1)) = 2*751239027*(p*q*r*s)+t)
    (lt : 751239027*(p*q*r*s) < 10^21) : 7 ≤ t ∨ t = 0 := by
  by_contra! bad
  have te : t = 6 := by
    have l : 6 ∣ 1495762944*((p+1)*(q+1)*(r+1)*(s+1)) :=
      dvd_mul_of_dvd_left (by decide) _
    rw [eq] at l
    have d : 6 ∣ t := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (by decide : 6 ∣ 2*751239027)
      (p*q*r*s))).mpr l
    clear * - d bad
    omega
  have mp : p ≤ 1075 := by
    by_contra! b
    have v := Nat.mul_le_mul_left 751239027 (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul b.le (b.le.trans hpq.le))
        (b.le.trans (hpq.le.trans hqr.le))) (b.le.trans (hpq.le.trans (hqr.le.trans hrs.le))))
    exact (by decide : 10^21 ≤ 751239027*(1075*1075*1075*1075)).not_gt (v.trans_lt lt)
  obtain ⟨a,ha⟩ := plus_two pp hp
  obtain ⟨b,hb⟩ := plus_two pq (by omega)
  obtain ⟨c,hc⟩ := plus_two pr (by omega)
  obtain ⟨d,hd⟩ := plus_two ps (by omega)
  rw [ha,hb,hc,hd,show 2*a*(2*b)*(2*c)*(2*d) = 16*(a*b*c*d) by ring] at eq
  have norm : 250413009*(p*q*r*s)+1 = 3988701184*(a*b*c*d) := by rw [te] at eq; linarith only [eq]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt
  apply no_first pp hp mp hi
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [ha,← hW]; exact ⟨b*c*d,by ring⟩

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

private lemma multiplier {p q r s a b i j k l : ℕ} (hp : 279 ≤ p) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) (hl : 0 < l) : ∃ m, 3^2*(7^1*(11^a*(17^2*(31^b*(p^i*(q^j*(r^k*s^l))))))) =
        B*p*q*r*s*m ∧ (m = 1 ∨ m = 11 ∨ m = 31 ∨ 51 ≤ m) := by
  obtain ⟨u,eu,hu⟩ := extra (p := p) (by omega) hi
  obtain ⟨v,ev,hv⟩ := extra (p := q) (by omega) hj
  obtain ⟨w,ew,hw⟩ := extra (p := r) (by omega) hk
  obtain ⟨z,ez,hz⟩ := extra (p := s) (by omega) hl
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨11^c*31^d*(u*v*(w*z)),?_,?_⟩
  · rw [eu,ev,ew,ez,pow_add (11 : ℕ) 2 c,pow_add (31 : ℕ) 1 d]
    unfold B
    ring
  rcases scale_factors (scale_factors hu hv) (scale_factors hw hz) with h|h
  · rw [h,mul_one]
    by_cases hc : 2 ≤ c
    · have l : 51 ≤ 11^c := (by decide : 51 ≤ 11^2).trans (Nat.pow_le_pow_right (by decide) hc)
      exact .inr (.inr (.inr (l.trans (Nat.le_mul_of_pos_right _ (by positivity)))))
    by_cases hd : 2 ≤ d
    · have l : 51 ≤ 31^d := (by decide : 51 ≤ 31^2).trans (Nat.pow_le_pow_right (by decide) hd)
      exact .inr (.inr (.inr (l.trans (Nat.le_mul_of_pos_left _ (by positivity)))))
    clear * - hc hd
    interval_cases c <;> interval_cases d <;> decide
  exact .inr (.inr (.inr (h.trans (Nat.le_mul_of_pos_left _ (by positivity)))))

private lemma gap {p q r s m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 279 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hm : m = 1 ∨ m = 11 ∨ m = 31)
    (eq : σ 1 (B*m*p*q*r*s) = 2*(B*m*p*q*r*s)+t) (lt : B*m*p*q*r*s < 10^21) :
    7 ≤ t ∨ t = 0 := by
  have cp {x : ℕ} (px : x.Prime) (hx : 279 ≤ x) : ¬x ∣ B*m := by
    rw [px.dvd_mul]
    refine not_or.mpr ⟨coprime_B px hx,fun d => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < m) d
    omega
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at eq
  rcases hm with rfl|rfl|rfl
  · rw [mul_one,sigma_base] at eq
    have h : 7 ∣ 135885568*(p+1)*(q+1)*(r+1)*(s+1) := by
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    rw [eq] at h
    have d : 7 ∣ 2*(B*p*q*r*s) := by
      apply dvd_mul_of_dvd_right
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    have v := (Nat.dvd_add_iff_right d).mpr h
    clear * - v; omega
  · rw [sigma_11] at eq
    have ex : B*11*p*q*r*s = 751239027*(p*q*r*s) := by unfold B; ring
    rw [ex] at eq lt
    exact obstruction pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt
  · rw [sigma_31] at eq
    have h : 7 ∣ 4216699032*(p+1)*(q+1)*(r+1)*(s+1) := by
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    rw [eq] at h
    have d : 7 ∣ 2*(B*31*p*q*r*s) := by
      apply dvd_mul_of_dvd_right
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    have v := (Nat.dvd_add_iff_right d).mpr h
    clear * - v; omega

private lemma no_weird {n p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 279 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (decomp : ∃ m, n = B*p*q*r*s*m ∧ (m = 1 ∨ m = 11 ∨ m = 31 ∨ 51 ≤ m))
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
  have small : s ≤ 675000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  have mp : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at eqm; omega
  have ms : m ≤ 42 := mass (a := 193) pp pq pr ps hp hpq hqr hrs bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have hm : m = 1 ∨ m = 11 ∨ m = 31 := by clear * - ms shape; omega
  have dv : 7 ≤ t ∨ t = 0 := by
    have ex : n = B*m*p*q*r*s := by rw [eqm]; ring
    rw [ex] at eq lt
    exact gap pp pq pr ps hp hpq hqr hrs hm eq lt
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
  have reached := (reach pp pq pr ps hp hpq hqr hrs small t up dv).mono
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro xs ys h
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
    ← h₁.2.2.2 rfl,← h₂.2.2.2 rfl,← h₄.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    (multiplier hp (by omega) (by omega) (by omega) h₃.2.2.1 h₅.2.2.1 hi hj hk hl)
