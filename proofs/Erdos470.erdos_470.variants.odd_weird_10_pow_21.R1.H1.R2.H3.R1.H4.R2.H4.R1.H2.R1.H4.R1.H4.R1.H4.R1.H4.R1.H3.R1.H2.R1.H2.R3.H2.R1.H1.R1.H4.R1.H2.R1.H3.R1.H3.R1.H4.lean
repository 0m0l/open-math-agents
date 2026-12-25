import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

/- For the 19,43 prefix, deficiency and AM-GM bound the extra prime
powers. Two simultaneous congruences exclude excesses 6 and 18 in
the four-prime case. A separate square sieve handles a repeated
prime. All other possible excesses are covered by divisor subsets. -/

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
  [1,3,7,9,13,19,21,27,39,43,
   57,63,91,117,129,133,169,171,189,247,
   273,301]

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

private def B : ℕ := 27*7*169*19*43

private def more : List ℕ :=
  [351,387,399,507,513,559,741,817,819,
   903,1161,1183,1197,1521,1677,1729,2223,2451,
   2457,2709,3211,3549,3591,3913,4563,5031,5187,
   5719,6669,7267,7353,8127,9633,10621,10647,11739,
   15093,15561,17157,21801,22059,22477,28899,31863,31941,
   35217,46683,50869,51471,65403,67431,74347,86697,95589,
   105651,138073,152607,154413,196209,202293,223041,286767,414219,
   457821,606879,669123,966511,1242657,1373463,2007369,2899533,3727971,
   8698599]

set_option maxRecDepth 5000 in
private lemma twelve : Reaches B.divisors 12 := by
  refine ⟨{3,9},?_,by decide⟩
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl <;> exact Nat.mem_divisors.mpr ⟨by decide,by decide⟩

private lemma base_interval : Covers B.divisors 19 24000000 := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 24000000 ≤ chain 19 1000 more := by decide +kernel
  have cert : ∀ u ∈ List.range 1001, 19 ≤ u → (mask seed).testBit u = true := by decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have h : Covers seed.toFinset 19 1000 := fun u l r =>
    mask_sound _ (List.nodup_append.mp hd).2.1 u (cert u (List.mem_range.mpr (by omega)) l)
  exact fun t low ht => (grow 19 1000 seed more hd h (by decide) t low (ht.trans long)).mono sub

private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 19*p + 19 ≤ H) (cov : Covers b.divisors 19 H) :
    Covers (b*p).divisors 19 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-19)/p
  have jlo : 19 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 19).trans high)
  let i := 19 + (t-19)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-19) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-19) p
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

private lemma sigma_formula {a b c n : ℕ}
    (eq : n = 3^3*7^a*13^2*19^b*43^c)
    (h₀ : Nat.Coprime (3^3) (7^a)) (h₁ : Nat.Coprime (3^3*7^a) (13^2))
    (h₂ : Nat.Coprime (3^3*7^a*13^2) (19^b)) (h₃ : Nat.Coprime (3^3*7^a*13^2*19^b) (43^c)) :
    σ 1 n = 40 * (∑ i ∈ range (a+1), 7^i) * 183 * (∑ i ∈ range (b+1), 19^i) *
      (∑ i ∈ range (c+1), 43^i) := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₀,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 43)]
  norm_num [sum_range_succ]

private lemma sigma_1 : σ 1 (B*1) = 51532800 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 1) (n := B*1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_19 : σ 1 (B*19) = 981699840 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 1) (n := B*19)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_43 : σ 1 (B*43) = 2217081600 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 2) (n := B*43)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_361 : σ 1 (B*361) = 18654873600 := by
  exact (sigma_formula (a := 1) (b := 3) (c := 1) (n := B*361)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_817 : σ 1 (B*817) = 42235404480 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 2) (n := B*817)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_1849 : σ 1 (B*1849) = 95335680000 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 3) (n := B*1849)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 133 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 169 = 13*13 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|(h|h))|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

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
    (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 133 ≤ x → ¬x ∣ C)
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

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 133 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 19 H) (hl : 24000000 ≤ H)
    (lp : p ≤ 1000000) (small : s ≤ 57000000) : Covers (C*p*q*r*s).divisors 19 (H*p*q*r*s) := by
  have poq := pq.pos
  have por := pr.pos
  have np := cp pp hp
  have nq := extend pq pp hpq (cp pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (cp pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (cp ps (by omega))))
  have b := dilate bp pp np (by omega) a
  have h₀ := Nat.mul_le_mul hl hp
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (H*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (H*p*q) por
  exact dilate (by positivity) ps ns (by omega) d

private lemma bound_by_power {n t m p q r s k e H : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ H*k^e) : t ≤ H*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ H*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = H*p*q*r*s*k^e := by ring

private def BaseMultiplier (d : ℕ) := d = 1 ∨ d = 19 ∨ d = 43 ∨ d = 361 ∨ d = 817 ∨ d = 1849

private lemma bounded_multiplier {a b : ℕ} (h : 19^a*43^b ≤ 4043) : BaseMultiplier (19^a*43^b) := by
  have l : a < 3 := by
    by_contra! n
    have w := (Nat.pow_le_pow_right (show 0 < 19 by decide) n).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 43^b by positivity))
    omega
  have r : b < 3 := by
    by_contra! n
    have w := (Nat.pow_le_pow_right (show 0 < 43 by decide) n).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 19^a by positivity))
    omega
  unfold BaseMultiplier
  revert h
  interval_cases a <;> interval_cases b <;> decide

private def Tail (P m : ℕ) := m = 1 ∨ (Nat.Prime m ∧ 133 ≤ m ∧ m ∣ P) ∨ 4044 ≤ m

private lemma Tail.mul {a b p q : ℕ} (u : Tail p a) (v : Tail q b) : Tail (p*q) (a*b) := by
  by_cases ha : a = 1
  · rw [ha,one_mul]
    rcases v with h|⟨px,l,d⟩|h
    · exact .inl h
    · exact .inr (.inl ⟨px,l,dvd_mul_of_dvd_right d _⟩)
    · exact .inr (.inr h)
  by_cases hb : b = 1
  · rw [hb,mul_one]
    rcases u with h|⟨px,l,d⟩|h
    · exact .inl h
    · exact .inr (.inl ⟨px,l,dvd_mul_of_dvd_left d _⟩)
    · exact .inr (.inr h)
  have h₁ : 133 ≤ a := by unfold Tail at u; omega
  have h₂ : 133 ≤ b := by unfold Tail at v; omega
  exact .inr (.inr ((show 4044 ≤ 133*133 by decide).trans (Nat.mul_le_mul h₁ h₂)))

private lemma extra {p i : ℕ} (pp : p.Prime) (hp : 133 ≤ p) (hi : 0 < i) :
    ∃ a, p^i = p*a ∧ Tail p a := by
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨p^i,pow_succ' _ _,?_⟩
    rcases i with _|(_|i)
    · exact .inl rfl
    · rw [pow_one]; exact .inr (.inl ⟨pp,hp,dvd_refl _⟩)
    · exact .inr (.inr (((show 4044 ≤ 133^2 by decide).trans
        (Nat.pow_le_pow_left hp 2)).trans (Nat.pow_le_pow_right pp.pos (by omega))))

private lemma choice {p q r s a b i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 133 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i)
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) : ∃ c d u,
    3^3*(7^1*(13^2*(19^a*(43^b*(p^i*(q^j*(r^k*s^l))))))) = B*p*q*r*s*((19^c*43^d)*u) ∧
    Nat.Coprime B (p*q*r*s*u) ∧ Tail (p*q*r*s) u := by
  obtain ⟨x,ex,hx⟩ := extra pp (by omega) hi
  obtain ⟨y,ey,hy⟩ := extra pq (by omega) hj
  obtain ⟨z,ez,hz⟩ := extra pr (by omega) hk
  obtain ⟨w,ew,hw⟩ := extra ps (by omega) hl
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨c,d,x*y*z*w,?_,?_,((hx.mul hy).mul hz).mul hw⟩
  · rw [ex,ey,ez,ew,pow_add (19 : ℕ) 1 c,pow_add (43 : ℕ) 1 d]
    unfold B; ring
  have cop : Nat.Coprime B (p^i*q^j*r^k*s^l) := by
    have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_B pp (by omega))).symm
    have c₂ := (pq.coprime_iff_not_dvd.mpr (coprime_B pq (by omega))).symm
    have c₃ := (pr.coprime_iff_not_dvd.mpr (coprime_B pr (by omega))).symm
    have c₄ := (ps.coprime_iff_not_dvd.mpr (coprime_B ps (by omega))).symm
    exact (((c₁.pow_right i).mul_right (c₂.pow_right j)).mul_right (c₃.pow_right k)).mul_right
      (c₄.pow_right l)
  rw [ex,ey,ez,ew,show p*x*(q*y)*(r*z)*(s*w) = p*q*r*s*(x*y*z*w) by ring] at cop
  exact cop

private lemma cost {d u p q r s n t : ℕ} (ps : s.Prime) (ls : 133 ≤ s) (pos : 0 < n)
    (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*(d*u)) (ms : d*u ≤ 4043)
    (prim : ∀ a ∈ n.properDivisors, a.Deficient) (hd : BaseMultiplier d) (ht : Tail (p*q*r*s) u) :
    t ≤ 24000000*p*q*r*s := by
  have from_power (x e : ℕ) (px : x.Prime) (he : 0 < e) (h : x^e ∣ B*d)
      (cost : 2*B*(d*u) ≤ 24000000*x^e) : t ≤ 24000000*p*q*r*s := by
    have dh : x^e ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*(p*q*r*s*u) by ring]
      exact dvd_mul_of_dvd_left h _
    exact bound_by_power pos prim eq eqm px he dh cost
  have up : u ≤ 4043 := (Nat.le_mul_of_pos_left _ (show 0 < d by unfold BaseMultiplier at hd; omega)).trans ms
  rcases ht with rfl|⟨px,l,dx⟩|big
  · have ds : s^1 ∣ n := by
      rw [pow_one,eqm]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rcases hd with h|h|h|h|h|h
    · exact (bound_by_power pos prim eq eqm ps (by decide) ds
        (by rw [h,pow_one]; unfold B; omega))
    · exact (from_power 19 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact (from_power 43 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact (from_power 19 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact (from_power 43 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact (from_power 43 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
  · have dv : u^2 ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*((p*q*r*s)*u) by ring,pow_two]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul dx (dvd_refl u)) _
    exact (bound_by_power pos prim eq eqm px (by decide) dv
      (by have h := Nat.pow_le_pow_left l 2; clear * - ms h; unfold B; omega))

  · omega


private lemma product_sigma {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    σ 1 (p*q*r*s) = (p+1)*(q+1)*(r+1)*(s+1) := by
  have c₁ := (Nat.coprime_primes pp pq).mpr hpq.ne
  have c₂ := ((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).mul_left
    ((Nat.coprime_primes pq pr).mpr hqr.ne)
  have c₃ := (((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).mul_left
    ((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne)).mul_left
    ((Nat.coprime_primes pr ps).mpr hrs.ne)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_prime pq]

private def qs : List ℕ :=
  [137,139,149,151,157,163,167,173,179,181,191,193,
   197,199,211,223,227,229,233,239,241,251,257,263,
   269,271,277,281,283,293,307,311,313,317,331,337,
   347,349,353,359,367,373,379,383,389,397,401,409,
   419,421,431,433,439,443,449,457,461,463,467,479,
   487,491,499,503,509,521,523,541,547,557,563,569,
   571,577,587,593,599,601,607,613,617,619,631,641,
   643,647,653,659,661,673,677,683,691,701,709,719,
   727,733,739,743,751,757,761,769,773,787,797,809,
   811,821,823,827,829,839,853,857,859,863,877,881,
   883,887,907,911,919,929,937,941,947,953,967,971,
   977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,
   1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,
   1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,
   1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297]

private def allQ : ℕ := 12520294685913022207962080933250139788066058679436474309311733734006232473279537350223553657124300463247899918238211735104012365788554768958997120806721478777180932893094269595709075082986918658773788038634048946465930219627155552249165364995021776676045549602229999736479288666879081964909884798324921066211862066511485241001451948707542325250715580206370553238283175753850615722019253147952022436283280463567888163703170104857585946724892757092264486658802094369707213447130536909996594567598687

private def trial : ℕ := 267064515689275851355624017992790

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 133 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83],
        0 < (y : ℕ) ∧ y < 133 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

set_option maxRecDepth 18000 in
private lemma second_list {q : ℕ} (hq : q.Prime) (m : 133 ≤ q) (v : q ≤ 1300) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 1301, 133 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 1300 ∧ Nat.gcd y trial = 1 := by decide +kernel
  obtain ⟨a,da⟩ := dx
  have ma : a < 64 := by
    have := Nat.mul_le_mul_right a m
    have := (h x hx).1
    omega
  have sa : a = 1 := by
    have cd : Nat.gcd a trial = 1 := Nat.Coprime.of_dvd_left ⟨q,da.trans (Nat.mul_comm _ _)⟩ (h x hx).2
    have c : ∀ u ∈ List.range 64, Nat.gcd u trial = 1 → u = 1 := by decide +kernel
    exact c a (List.mem_range.mpr ma) cd
  simpa only [da,sa,mul_one] using hx

-- For a fixed excess and prefix, P = M*i+v is the product of the four
-- primes, and W = A*i+w is the product of their successors divided by 16.
-- Combine p ∣ P and p+1 ∣ 2W modulo p(p+1) before testing q.
private def safe (M v A w K p i : ℕ) : Prop :=
  let P := M*i+v
  let W := A*i+w
  i < K → p*p ≤ Nat.gcd P allQ →
    ∀ q ∈ qs, p < q → q ∣ P → ¬ (p+1)*(q+1) ∣ 4*W

private instance (M v A w K p i : ℕ) : Decidable (safe M v A w K p i) := by
  unfold safe; infer_instance

private def valid (M v A w K J p r : ℕ) : Prop :=
  let L := p*(p+1)
  let a := (p+1)*M + 2*p*A
  let b := (p+1)*v + 2*p*w
  let D := L / L.gcd a
  L.gcd a ∣ b → K ≤ J*D ∧ r < D ∧ L ∣ a*r+b ∧
    ∀ j ∈ List.range J, safe M v A w K p (r+D*j)

private instance (M v A w K J p r : ℕ) : Decidable (valid M v A w K J p r) := by
  unfold valid; infer_instance

private def checked (M v A w K J : ℕ) (rows : List (ℕ × ℕ)) :=
  (∀ i ∈ List.range 421, 133 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst) ∧
  ∀ r ∈ rows, valid M v A w K J r.1 r.2

private instance (M v A w K J : ℕ) (rows : List (ℕ × ℕ)) : Decidable (checked M v A w K J rows) := by
  unfold checked; infer_instance

private lemma linear {a b L r i K J : ℕ} (hl : 0 < L) (h : L ∣ a*i+b)
    (hi : i < K) (d : K ≤ J*(L / L.gcd a)) (hr : r < L / L.gcd a)
    (s : L ∣ a*r+b) : ∃ j ∈ List.range J, i = r + L / L.gcd a * j := by
  let D := L / L.gcd a
  have c : a*i+b ≡ a*r+b [MOD L] := (Nat.modEq_zero_iff_dvd.mpr h).trans
    (Nat.modEq_zero_iff_dvd.mpr s).symm
  have v : i % D = r % D := Nat.ModEq.cancel_left_div_gcd hl
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) c)
  rw [Nat.mod_eq_of_lt hr] at v
  refine ⟨i/D,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by unfold D; omega)).mpr ?_),?_⟩
  · unfold D; omega
  · simpa only [v] using (Nat.mod_add_div i D).symm

private lemma no_pair {p q i M v A w K J : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 133 ≤ p)
    (mp : p ≤ 420) (hpq : p < q) (mq : q ≤ 1300)
    {rows : List (ℕ × ℕ)} (hc : checked M v A w K J rows) (hi : i < K)
    (dp : p ∣ M*i+v) (dq : q ∣ M*i+v)
    (sp : p+1 ∣ 2*(A*i+w))
    (sq : (p+1)*(q+1) ∣ 4*(A*i+w)) : False := by
  let L := p*(p+1)
  let a := (p+1)*M + 2*p*A
  let b := ((p+1)*v + 2*p*w)
  have hl : 0 < L := Nat.mul_pos pp.pos (Nat.succ_pos _)
  have s : L ∣ a*i+b := by
    rw [show a*i+b = (M*i+v)*(p+1) + p*(2*(A*i+w)) by
      unfold a b; ring]
    exact dvd_add (Nat.mul_dvd_mul dp (dvd_refl _)) (Nat.mul_dvd_mul (dvd_refl _) sp)
  have t : L.gcd a ∣ b := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right L a) i)).mpr ((Nat.gcd_dvd_left _ _).trans s)
  obtain ⟨r,hr,e⟩ := List.mem_map.mp (hc.1 p (List.mem_range.mpr (by omega)) hp (no_small pp hp))
  have hx := hc.2 r hr
  rw [e] at hx
  obtain ⟨d,u,h,hv⟩ := hx t
  obtain ⟨j,hj,hw⟩ := linear hl s hi d u h
  have ok : safe M v A w K p i := by rw [hw]; exact hv j hj
  obtain ⟨iq,aq⟩ := second_list pq (hp.trans hpq.le) mq
  have ap := (second_list pp hp (hpq.le.trans mq)).2
  have cp := (pq.coprime_iff_not_dvd.mpr (fun d => hpq.not_ge (Nat.le_of_dvd pp.pos d))).symm
  have g := Nat.dvd_gcd (cp.mul_dvd_of_dvd_of_dvd dp dq) (cp.mul_dvd_of_dvd_of_dvd ap aq)
  have pos : 0 < allQ := by decide
  exact ok hi ((Nat.mul_le_mul_left p hpq.le).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos) g))
    q iq hpq dq sq

private def tab0 : List (ℕ × ℕ) :=
  [(137,0),(139,0),(149,0),(151,0),(157,11816),(163,5718),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,12159),
   (197,0),(199,226),(211,17434),(223,0),(227,0),(229,24416),
   (233,0),(239,0),(241,14710),(251,0),(257,0),(263,0),
   (269,0),(271,1338),(277,19334),(281,0),(283,22390),(293,0),
   (307,0),(311,0),(313,33024),(317,0),(331,43626),(337,0),
   (347,0),(349,0),(353,0),(359,0),(367,51970),(373,34488),
   (379,0),(383,0),(389,0),(397,30859),(401,0),(409,67546),
   (419,0)]

set_option maxRecDepth 6000 in
private lemma ok0 : checked 137420800 78677801 8698599 4980226 278855 23 tab0 := by decide +kernel

private def tab1 : List (ℕ × ℕ) :=
  [(137,730),(139,0),(149,179),(151,0),(157,10643),(163,3789),
   (167,0),(173,4360),(179,0),(181,0),(191,695),(193,17757),
   (197,0),(199,679),(211,7571),(223,0),(227,0),(229,20579),
   (233,0),(239,4719),(241,14970),(251,0),(257,0),(263,6115),
   (269,0),(271,4015),(277,19500),(281,12298),(283,26985),(293,0),
   (307,0),(311,0),(313,791),(317,13772),(331,20987),(337,0),
   (347,2881),(349,0),(353,12339),(359,0),(367,20855),(373,33714),
   (379,0),(383,3511),(389,0),(397,13575),(401,13658),(409,34949),
   (419,0)]

set_option maxRecDepth 6000 in
private lemma ok1 : checked 137420800 98612603 8698599 6242079 278855 89 tab1 := by decide +kernel

private def tab2 : List (ℕ × ℕ) :=
  [(137,0),(139,0),(149,0),(151,0),(157,11201),(163,13065),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,13670),
   (197,0),(199,19419),(211,211),(223,0),(227,0),(229,7199),
   (233,0),(239,0),(241,3677),(251,0),(257,0),(263,0),
   (269,0),(271,22547),(277,21272),(281,0),(283,18493),(293,0),
   (307,0),(311,0),(313,42203),(317,0),(331,51135),(337,0),
   (347,0),(349,0),(353,0),(359,0),(367,26059),(373,28174),
   (379,0),(383,0),(389,0),(397,10393),(401,0),(409,1749),
   (419,0)]

set_option maxRecDepth 6000 in
private lemma ok2 : checked 872622080 53287417 55091127 3364187 2312 1 tab2 := by decide +kernel

private def tab3 : List (ℕ × ℕ) :=
  [(137,0),(139,0),(149,0),(151,0),(157,11729),(163,545),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,9574),
   (197,0),(199,11175),(211,489),(223,0),(227,0),(229,4185),
   (233,0),(239,0),(241,14335),(251,0),(257,0),(263,0),
   (269,0),(271,7231),(277,24284),(281,0),(283,2955),(293,0),
   (307,0),(311,0),(313,19271),(317,0),(331,42497),(337,0),
   (347,0),(349,0),(353,0),(359,0),(367,54647),(373,28481),
   (379,0),(383,0),(389,0),(397,3268),(401,0),(409,36010),
   (419,0)]

set_option maxRecDepth 6000 in
private lemma ok3 : checked 1970739200 1091854321 124679919 69076775 453 1 tab3 := by decide +kernel

private def tab4 : List (ℕ × ℕ) :=
  [(137,0),(139,0),(149,0),(151,0),(157,7090),(163,7476),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,6785),
   (197,0),(199,18096),(211,278),(223,0),(227,0),(229,15121),
   (233,0),(239,0),(241,5772),(251,0),(257,0),(263,0),
   (269,0),(271,19052),(277,22529),(281,0),(283,34062),(293,0),
   (307,0),(311,0),(313,8690),(317,0),(331,6390),(337,0),
   (347,0),(349,0),(353,0),(359,0),(367,53140),(373,51675),
   (379,0),(383,0),(389,0),(397,69448),(401,0),(409,77791),
   (419,0)]

set_option maxRecDepth 6000 in
private lemma ok4 : checked 49746329600 20919394241 3140194239 1320518756 3 1 tab4 := by decide +kernel

private def tab5 : List (ℕ × ℕ) :=
  [(137,284),(139,0),(149,1139),(151,0),(157,8868),(163,9063),
   (167,0),(173,2656),(179,0),(181,0),(191,1069),(193,1635),
   (197,0),(199,14489),(211,835),(223,0),(227,0),(229,19029),
   (233,0),(239,6309),(241,17317),(251,0),(257,0),(263,1521),
   (269,0),(271,20301),(277,29085),(281,3622),(283,21815),(293,0),
   (307,0),(311,0),(313,26071),(317,11382),(331,19171),(337,0),
   (347,14111),(349,0),(353,12689),(359,0),(367,24365),(373,15524),
   (379,0),(383,2477),(389,0),(397,50339),(401,12141),(409,65684),
   (419,0)]

set_option maxRecDepth 6000 in
private lemma ok5 : checked 49746329600 13011853123 3140194239 821362029 3 1 tab5 := by decide +kernel

private def tab6 : List (ℕ × ℕ) :=
  [(137,0),(139,0),(149,0),(151,0),(157,383),(163,5590),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,4275),
   (197,0),(199,5532),(211,20550),(223,0),(227,0),(229,4147),
   (233,0),(239,0),(241,24625),(251,0),(257,0),(263,0),
   (269,0),(271,13084),(277,4043),(281,0),(283,1976),(293,0),
   (307,0),(311,0),(313,46586),(317,0),(331,3446),(337,0),
   (347,0),(349,0),(353,0),(359,0),(367,59876),(373,46999),
   (379,0),(383,0),(389,0),(397,55746),(401,0),(409,45442),
   (419,0)]

set_option maxRecDepth 6000 in
private lemma ok6 : checked 254228480000 85323272049 16083709551 5397958268 1 1 tab6 := by decide +kernel

private def tab7 : List (ℕ × ℕ) :=
  [(137,1609),(139,0),(149,3372),(151,0),(157,1150),(163,3405),
   (167,0),(173,929),(179,0),(181,0),(191,3253),(193,12826),
   (197,0),(199,16597),(211,16919),(223,0),(227,0),(229,12442),
   (233,0),(239,1917),(241,15554),(251,0),(257,0),(263,10769),
   (269,0),(271,2397),(277,12130),(281,770),(283,5929),(293,0),
   (307,0),(311,0),(313,41477),(317,10188),(331,10339),(337,0),
   (347,16415),(349,0),(353,17026),(359,0),(367,44573),(373,1496),
   (379,0),(383,2293),(389,0),(397,9233),(401,2896),(409,52482),
   (419,0)]

set_option maxRecDepth 6000 in
private lemma ok7 : checked 254228480000 1741336147 16083709551 110165253 1 1 tab7 := by decide +kernel

private lemma bounds {p q r s S C t : ℕ} (hp : 133 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t)
    (a : S*421^4 ≤ 2*C*420^4) (b : S*(134*1301^3) ≤ 2*C*(133*1300^3)) :
    p ≤ 420 ∧ q ≤ 1300 := by
  have aux (x m : ℕ) (hx : m ≤ x) : m*(x+1) ≤ (m+1)*x := by nlinarith
  constructor
  · by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 420 bad.le) (aux q 420 (by omega)))
      (Nat.mul_le_mul (aux r 420 (by omega)) (aux s 420 (by omega)))
    linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) a,eq,ht]
  · by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 133 hp) (aux q 1300 bad.le))
      (Nat.mul_le_mul (aux r 1300 (by omega)) (aux s 1300 (by omega)))
    linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) b,eq,ht]

private lemma parameter {P W C M v A w e K : ℕ}
    (eq : A*P+e = M*W) (lt : C*P < 10^21)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K)) : ∃ i < K, P = M*i+v ∧ W = A*i+w := by
  have d : A*P+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have g : A*v+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨w,cong⟩
  have j : P%M = v%M := Nat.ModEq.cancel_left_of_coprime cm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (d.trans g.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_add_div P M
  rw [j,add_comm] at h
  refine ⟨P/M,?_,h.symm,?_⟩
  · by_contra! l
    have low := (Nat.mul_le_mul_left M l).trans (Nat.mul_div_le P M)
    exact limit.not_gt ((Nat.mul_le_mul_left C low).trans_lt lt)
  · apply Nat.eq_of_mul_eq_mul_left mp
    rw [← eq]
    calc
      A*P+e = A*(M*(P/M)+v)+e := by rw [h]
      _ = M*(A*(P/M))+(A*v+e) := by ring
      _ = M*(A*(P/M)+w) := by rw [cong]; ring

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 133 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private lemma obstruct {p q r s C S t M v A w e K J : ℕ} {rows : List (ℕ × ℕ)}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 133 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21)
    (a : S*421^4 ≤ 2*C*420^4) (b : S*(134*1301^3) ≤ 2*C*(133*1300^3))
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K)) (cert : checked M v A w K J rows)
    {g : ℕ} (hg : 0 < g) (te : t = g*e) (ca : 2*C = g*A) (sm : 16*S = g*M) : False := by
  obtain ⟨up,uq⟩ := bounds hp hpq hqr hrs ht eq a b
  obtain ⟨x,hx⟩ := plus_two pp hp
  obtain ⟨y,hy⟩ := plus_two pq (by omega)
  obtain ⟨z,hz⟩ := plus_two pr (by omega)
  obtain ⟨u,hu⟩ := plus_two ps (by omega)
  rw [hx,hy,hz,hu,ca,te] at eq
  have norm : A*(p*q*r*s)+e = M*(x*y*z*u) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [eq,congrArg (· * (x*y*z*u)) sm]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt cm mp cong vr limit
  apply no_pair pp pq hp up hpq uq cert hi
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [hx,← hW]; exact ⟨y*z*u,by ring⟩
  · rw [hx,hy,← hW]; exact ⟨z*u,by ring⟩

private lemma simple_1 {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 51532800*((p+1)*(q+1)*(r+1)*(s+1)) = 2*26095797*(p*q*r*s)+t)
    (lt : 26095797*(p*q*r*s) < 10^21) (ht : 0 < t) : 19 ≤ t ∨ t = 12 := by
  have dv : 6 ∣ t := by clear * - eq; omega
  by_contra! h
  have bad : t = 6 ∨ t = 18 := by clear * - h ht dv; omega
  rcases bad with h|h
  · exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
      (M := 137420800) (A := 8698599) (v := 78677801) (w := 4980226) (K := 278855) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) ok0
      (g := 6) (by decide) h (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
      (M := 137420800) (A := 8698599) (v := 98612603) (w := 6242079) (K := 278855) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) ok1
      (g := 6) (by decide) h (by decide) (by decide)

private lemma simple_19 {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 981699840*((p+1)*(q+1)*(r+1)*(s+1)) = 2*495820143*(p*q*r*s)+t)
    (lt : 495820143*(p*q*r*s) < 10^21) (ht : 0 < t) : 19 ≤ t ∨ t = 12 := by
  have dv : 18 ∣ t := by clear * - eq; omega
  by_contra! h
  have bad : t = 18 := by clear * - h ht dv; omega
  · exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
      (M := 872622080) (A := 55091127) (v := 53287417) (w := 3364187) (K := 2312) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) ok2
      (g := 18) (by decide) bad (by decide) (by decide)

private lemma simple_43 {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 2217081600*((p+1)*(q+1)*(r+1)*(s+1)) = 2*1122119271*(p*q*r*s)+t)
    (lt : 1122119271*(p*q*r*s) < 10^21) (ht : 0 < t) : 19 ≤ t ∨ t = 12 := by
  have dv : 18 ∣ t := by clear * - eq; omega
  by_contra! h
  have bad : t = 18 := by clear * - h ht dv; omega
  · exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
      (M := 1970739200) (A := 124679919) (v := 1091854321) (w := 69076775) (K := 453) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) ok3
      (g := 18) (by decide) bad (by decide) (by decide)

private lemma simple_361 {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 18654873600*((p+1)*(q+1)*(r+1)*(s+1)) = 2*9420582717*(p*q*r*s)+t)
    (lt : 9420582717*(p*q*r*s) < 10^21) (ht : 0 < t) : 19 ≤ t ∨ t = 12 := by
  have dv : 6 ∣ t := by clear * - eq; omega
  by_contra! h
  have bad : t = 6 ∨ t = 18 := by clear * - h ht dv; omega
  rcases bad with h|h
  · exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
      (M := 49746329600) (A := 3140194239) (v := 20919394241) (w := 1320518756) (K := 3) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) ok4
      (g := 6) (by decide) h (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
      (M := 49746329600) (A := 3140194239) (v := 13011853123) (w := 821362029) (K := 3) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) ok5
      (g := 6) (by decide) h (by decide) (by decide)

private lemma simple_1849 {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 95335680000*((p+1)*(q+1)*(r+1)*(s+1)) = 2*48251128653*(p*q*r*s)+t)
    (lt : 48251128653*(p*q*r*s) < 10^21) (ht : 0 < t) : 19 ≤ t ∨ t = 12 := by
  have dv : 6 ∣ t := by clear * - eq; omega
  by_contra! h
  have bad : t = 6 ∨ t = 18 := by clear * - h ht dv; omega
  rcases bad with h|h
  · exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
      (M := 254228480000) (A := 16083709551) (v := 85323272049) (w := 5397958268) (K := 1) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) ok6
      (g := 6) (by decide) h (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
      (M := 254228480000) (A := 16083709551) (v := 1741336147) (w := 110165253) (K := 1) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) ok7
      (g := 6) (by decide) h (by decide) (by decide)

private def squareRows : List (ℕ × ℕ) :=
  [(137,6104),(139,18572),(149,20930),(151,5412),(157,16097),
   (163,7362),(167,27601),(173,22456),(179,29941),(181,3423),
   (191,27713),(193,2124),(197,14902),(199,24731),(211,4696),
   (223,12841),(227,24838),(229,15170),(233,14604),(239,41944),
   (241,16648),(251,12922),(257,38658),(263,42475),(269,70353),
   (271,62297),(277,19279),(281,24216),(283,39970),(293,48243),
   (307,36935),(311,9971),(313,64171),(317,86424),(331,1855),
   (337,14379),(347,56747),(349,98559),(353,113891),(359,120775),
   (367,66140),(373,70469),(379,134723),(383,146349),(389,15395),
   (397,101022),(401,35037),(409,90103),(419,26278),(421,150995),
   (431,163672),(433,92308),(439,4807),(443,32060),(449,186464),
   (457,136676),(461,77205),(463,21915),(467,204478),(479,7684),
   (487,124869),(491,102020),(499,118992),(503,161925),(509,246820),
   (521,269102),(523,150441),(541,116480),(547,281269),(557,270126),
   (563,169955),(569,37283),(571,168516),(577,3908),(587,224461),
   (593,283851),(599,114827),(601,158142),(607,77234),(613,250600),
   (617,72516),(619,289549),(631,214497),(641,209926),(643,340296),
   (647,155424),(653,336465),(659,77162),(661,20537),(673,5285),
   (677,123587),(683,150890),(691,402532),(701,404052),(709,425582),
   (719,13561),(727,71381),(733,327853),(739,295904),(743,135096),
   (751,77134),(757,37684),(761,392720),(769,575112),(773,321872),
   (787,417178),(797,498641),(809,555336),(811,588747),(821,622156),
   (823,69191),(827,301046),(829,17733),(839,232952),(853,510184),
   (857,81188),(859,197021),(863,570486),(877,332401),(881,615169),
   (883,290511),(887,569529),(907,735833),(911,412234),(919,800818),
   (929,395873),(937,437951),(941,238942),(947,230711),(953,130076),
   (967,934169),(971,61438),(977,175320),(983,461324),(991,178739),
   (997,516932),(1009,781325),(1013,885014),(1019,917818),(1021,277459),
   (1031,559680),(1033,282259),(1039,669847),(1049,681905),(1051,54048),
   (1061,1102025),(1063,466153),(1069,158476),(1087,778478),(1091,1080125),
   (1093,1100052),(1097,541457),(1103,100283),(1109,552706),(1117,840481),
   (1123,424996),(1129,30482),(1151,1312758),(1153,322734),(1163,421318),
   (1171,972890),(1181,893353),(1187,546854),(1193,1031665),(1201,1277018),
   (1213,745983),(1217,538940),(1223,1457533),(1229,1069436),(1231,532639),
   (1237,465558),(1249,1447775),(1259,1159465),(1277,570853),(1279,1624536),
   (1283,1608654),(1289,680068),(1291,1165945),(1297,1676913),(1301,372769),
   (1303,479369),(1307,78862),(1319,818846),(1321,1044691),(1327,252904),
   (1361,681677),(1367,1584724),(1373,100524),(1381,1743715),(1399,1001223),
   (1409,1971820),(1423,1100480),(1427,875885),(1429,1253420),(1433,1043708),
   (1439,47034),(1447,96419),(1451,1160939),(1453,1098507),(1459,1752910),
   (1471,1502617),(1481,2176035),(1483,732531),(1487,1901727),(1489,1116404),
   (1493,1967704),(1499,2049177),(1511,215248),(1523,1519192),(1531,1363598),
   (1543,1154840),(1549,470784),(1553,599403),(1559,1308544),(1567,2071333),
   (1571,550062),(1579,2250637),(1583,2170129),(1597,513727),(1601,844430),
   (1607,1650121),(1609,24450),(1613,1597393),(1619,1488771),(1621,1052999),
   (1627,53488),(1637,2523973),(1657,1163765),(1663,1157625),(1667,1827100),
   (1669,263783),(1693,2026663),(1697,1073511),(1699,1608757),(1709,797379),
   (1721,2101130),(1723,466956),(1733,790904),(1741,2426841),(1747,1521220),
   (1753,3044783),(1759,315851),(1777,447556),(1783,1472820),(1787,295536),
   (1789,2916816),(1801,2645122),(1811,1940140),(1823,141395),(1831,579912),
   (1847,2281956),(1861,1546740),(1867,1534699),(1871,3453502),(1873,438157),
   (1877,1114123),(1879,1240540),(1889,2997262),(1901,1245021),(1907,732282),
   (1913,1906050),(1931,2527155),(1933,67595),(1949,2781327),(1951,1941724),
   (1973,2590067),(1979,2557930),(1987,603164),(1993,996680),(1997,3773646),
   (1999,3171949),(2003,3324844),(2011,255399),(2017,2736082),(2027,1544431),
   (2029,2385187),(2039,274287),(2053,3574886),(2063,3605067),(2069,1189824),
   (2081,2919884),(2083,1198325),(2087,3799353),(2089,443076),(2099,2703970),
   (2111,2969126),(2113,2691681),(2129,1423704),(2131,2242600),(2137,1012375),
   (2141,863395),(2143,1207347),(2153,2965463),(2161,2462292),(2179,1202279),
   (2203,4193321),(2207,1342467),(2213,1945688),(2221,3606198),(2237,1877097),
   (2239,4924451),(2243,1409099),(2251,2027172),(2267,802072),(2269,1468345),
   (2273,4154386),(2281,4134330),(2287,4600835),(2293,2855188),(2297,4483568),
   (2309,4705202),(2311,3689365),(2333,922997),(2339,1004688),(2341,1938523),
   (2347,92794),(2351,424621),(2357,593789),(2371,1354108),(2377,2993323),
   (2381,658797),(2383,2621290),(2389,1257321),(2393,3058865),(2399,5129160),
   (2411,2772528),(2417,2458562),(2423,4384174),(2437,847798),(2441,161446),
   (2447,4479396),(2459,2388660),(2467,3462594),(2473,1381373),(2477,4643577),
   (2503,1589967),(2521,1835044),(2531,6390134),(2539,5815822),(2543,5996172),
   (2549,4717931),(2551,391022),(2557,3673164),(2579,555189),(2591,5726834),
   (2593,5271624),(2609,2649479),(2617,3894770),(2621,1576015),(2633,6415652),
   (2647,5313539),(2657,2993891),(2659,2659044),(2663,3179507),(2671,1851129),
   (2677,6805748),(2683,6291827),(2687,6126433),(2689,1802027),(2693,4312023),
   (2699,1216376),(2707,7130640),(2711,1092258),(2713,7285976),(2719,6503448),
   (2729,5244455),(2731,6243694),(2741,2766311),(2749,2069183),(2753,1576955),
   (2767,4129626),(2777,1810553),(2789,3195535),(2791,4695698),(2797,5719971),
   (2801,1394707),(2803,1772773),(2819,4857713),(2833,4795649),(2837,6498198),
   (2843,2971994),(2851,2341230),(2857,4903220),(2861,4321729),(2879,2503196),
   (2887,7671185),(2897,5279543),(2903,3277838),(2909,2780962),(2917,178351),
   (2927,7049853),(2939,1330948),(2953,7021014),(2957,7808723),(2963,5662325),
   (2969,25920),(2971,3090309),(2999,5894852),(3001,5261094),(3011,6546105),
   (3019,4304861),(3023,6039423),(3037,5479292),(3041,6031714),(3049,3286423),
   (3061,5336698),(3067,4295638),(3079,5200727),(3083,975993),(3089,968307),
   (3109,5091885),(3119,1761853),(3121,4202948),(3137,4517465),(3163,4751921),
   (3167,5296032),(3169,5812877),(3181,6011643),(3187,7893051),(3191,5492331),
   (3203,8273537),(3209,1685165),(3217,9481525),(3221,7150907),(3229,9409897),
   (3251,6885208),(3253,2178407),(3257,5017519),(3259,1753391),(3271,2789587),
   (3299,6400562),(3301,7327307),(3307,5012540),(3313,2596826),(3319,9362467),
   (3323,2245475),(3329,5501695),(3331,4240130),(3343,9207056),(3347,8741625),
   (3359,3695581),(3361,5966297),(3371,4319938),(3373,53378),(3389,134607),
   (3391,1427406),(3407,5671218),(3413,761082),(3433,2027622),(3449,6063276),
   (3457,9317929),(3461,8189781),(3463,270028),(3467,8936031),(3469,1023492),
   (3491,4343322),(3499,9560782),(3511,5001341),(3517,3295495),(3527,2446973),
   (3529,11256706),(3533,10826166),(3539,5653825),(3541,11896024),(3547,11794570),
   (3557,492175),(3559,2187102),(3571,7536366),(3581,2322867),(3583,1741206),
   (3593,7596460),(3607,4672496),(3613,10883890),(3617,12224657),(3623,1401851),
   (3631,8581962),(3637,12750588),(3643,8631983),(3659,5380986),(3671,12766082),
   (3673,11814099),(3677,11548818),(3691,7243486),(3697,13117139),(3701,4826098),
   (3709,2356325),(3719,8412227),(3727,6909880),(3733,5893108),(3739,3845982),
   (3761,168950),(3767,12331004),(3769,7752770),(3779,7141784),(3793,7612998),
   (3797,12726326),(3803,12903817),(3821,12932990),(3823,7091758),(3833,11018833),
   (3847,9113352),(3851,6008452),(3853,2370679),(3863,3231502),(3877,13555363),
   (3881,5110197),(3889,8834586),(3907,10384888),(3911,12869487),(3917,12542869),
   (3919,13805869),(3923,13932602),(3929,15196727),(3931,2405732),(3943,284254),
   (3947,12530606),(3967,11168300),(3989,13147416),(4001,6939618),(4003,2548222),
   (4007,1927427),(4013,6947728),(4019,6826840),(4021,8494738),(4027,16099941)]

private def squareOK (p r : ℕ) : Prop :=
  (p*p).gcd 68710400 = 1 ∧ p*p ∣ 68710400*r+9967401 ∧
    ∀ e ∈ [1,3], ∀ j ∈ List.range 32,
      let i := r*e%(p*p) + p*p*j
      i < 557709 → ¬ p^2+p+1 ∣ 8698599*i+1261853*e

private instance (p r : ℕ) : Decidable (squareOK p r) := by unfold squareOK; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
private lemma square_check {p i e : ℕ} (pp : p.Prime) (l : 133 ≤ p) (h : p ≤ 4043)
    (he : e ∈ [1,3]) (hi : i < 557709) (dp : p*p ∣ 68710400*i+9967401*e)
    (sp : p^2+p+1 ∣ 8698599*i+1261853*e) : False := by
  have cover : ∀ x ∈ List.range 4044, 133 ≤ x → x.gcd trial = 1 →
      x ∈ squareRows.map Prod.fst := by decide +kernel
  have cert : ∀ x ∈ squareRows, squareOK x.1 x.2 := by decide +kernel
  obtain ⟨⟨u,r⟩,hu,er⟩ := List.mem_map.mp (cover p (List.mem_range.mpr (by omega)) l
    (no_small pp l))
  change u = p at er
  subst u
  obtain ⟨hc,dr,ok⟩ := cert _ hu
  have d : p*p ∣ 68710400*(r*e)+9967401*e := by
    rw [← mul_assoc,← add_mul]; exact dvd_mul_of_dvd_left dr _
  have a := (Nat.modEq_zero_iff_dvd.mpr dp).trans (Nat.modEq_zero_iff_dvd.mpr d).symm
  have eq : i%(p*p) = (r*e)%(p*p) := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) a)
  have v := Nat.mod_add_div i (p*p)
  rw [eq] at v
  have z : i/(p*p) < 32 := (Nat.div_lt_iff_lt_mul (Nat.mul_pos pp.pos pp.pos)).mpr
    (by have t := Nat.mul_le_mul l l; omega)
  exact ok e he _ (List.mem_range.mpr z) (by rw [v]; exact hi) (by rw [v]; exact sp)

private lemma repeated {x y z u t : ℕ} (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pu : u.Prime)
    (lx : 133 ≤ x) (ly : 133 ≤ y) (lz : 133 ≤ z) (lu : 133 ≤ u) (hu : u ≤ 4043)
    (xy : x < y) (yz : y < z) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z)
    (eq : 51532800*σ 1 (x*y*z*u^2) = 2*26095797*(x*y*z*u^2)+t)
    (lt : 26095797*(x*y*z*u^2) < 10^21) (ht : 0 < t) : 19 ≤ t ∨ t = 12 := by
  have c₁ := (Nat.coprime_primes px py).mpr xy.ne
  have c₂ := ((Nat.coprime_primes px pz).mpr (xy.trans yz).ne).mul_left
    ((Nat.coprime_primes py pz).mpr yz.ne)
  have cs : Nat.Coprime (x*y*z) (u^2) := by
    exact ((((Nat.coprime_primes pu px).mpr ux).mul_right
      ((Nat.coprime_primes pu py).mpr uy)).mul_right
      ((Nat.coprime_primes pu pz).mpr uz)).symm.pow_right 2
  have g : σ 1 (u^2) = u^2+u+1 := by
    rw [sigma_one_apply_prime_pow pu]; norm_num [sum_range_succ]; ring
  rw [isMultiplicative_sigma.map_mul_of_coprime cs,g,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pz,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime px,sigma_prime py] at eq
  by_contra! bad
  have dv : 6 ∣ t := by clear * - eq; omega
  obtain ⟨e,he,te⟩ : ∃ e ∈ [1,3], t = 6*e := by
    rcases show t = 6 ∨ t = 18 from (by clear * - ht bad dv; omega) with h|h
    · exact ⟨1,by decide,h⟩
    · exact ⟨3,by decide,h⟩
  obtain ⟨a,ha⟩ := plus_two px lx
  obtain ⟨b,hb⟩ := plus_two py ly
  obtain ⟨c,hc⟩ := plus_two pz lz
  rw [ha,hb,hc,te] at eq
  have norm : 8698599*(x*y*z*u^2)+e = 68710400*(a*b*c*(u^2+u+1)) := by
    linarith only [eq]
  have offset : 8698599*(9967401*e)+e = 68710400*(1261853*e) := by ring
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt (by decide) (by decide) offset
    (by simp only [List.mem_cons,List.not_mem_nil,or_false] at he; omega)
    (K := 557709) (by decide)
  apply square_check pu lu hu he hi
  · rw [← hP,← pow_two]; exact dvd_mul_left _ _
  · rw [← hW]; exact dvd_mul_left _ _

set_option maxHeartbeats 1500000 in
private lemma gap {p q r s d u t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hd : BaseMultiplier d) (ht : Tail (p*q*r*s) u) (ms : d*u ≤ 4043)
    (nd : d = 19 → u ≤ 85)
    (cop : Nat.Coprime B (p*q*r*s*u)) (lt : B*d*(p*q*r*s*u) < 10^21)
    (eq : σ 1 (B*d*(p*q*r*s*u)) = 2*(B*d*(p*q*r*s*u))+t) (pos : 0 < t) : 19 ≤ t ∨ t = 12 := by
  have c : Nat.Coprime (B*d) (p*q*r*s*u) := cop.mul_left ((cop.pow_left 2).coprime_dvd_left (by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  rw [isMultiplicative_sigma.map_mul_of_coprime c] at eq
  have up : u ≤ 4043 := (Nat.le_mul_of_pos_left _ (show 0 < d by unfold BaseMultiplier at hd; omega)).trans ms
  rcases ht with rfl|⟨pu,lu,du⟩|big
  · rw [mul_one (p*q*r*s),product_sigma pp pq pr ps hpq hqr hrs] at eq
    rw [mul_one (p*q*r*s)] at lt
    rcases hd with h|h|h|h|h|h
    · rw [h,sigma_1,show B*1 = 26095797 by decide] at eq
      rw [h,show B*1 = 26095797 by decide] at lt
      exact simple_1 pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt pos
    · rw [h,sigma_19,show B*19 = 495820143 by decide] at eq
      rw [h,show B*19 = 495820143 by decide] at lt
      exact simple_19 pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt pos
    · rw [h,sigma_43,show B*43 = 1122119271 by decide] at eq
      rw [h,show B*43 = 1122119271 by decide] at lt
      exact simple_43 pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt pos
    · rw [h,sigma_361,show B*361 = 9420582717 by decide] at eq
      rw [h,show B*361 = 9420582717 by decide] at lt
      exact simple_361 pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt pos
    · rw [h,sigma_817] at eq
      clear * - eq pos; unfold B at eq; omega
    · rw [h,sigma_1849,show B*1849 = 48251128653 by decide] at eq
      rw [h,show B*1849 = 48251128653 by decide] at lt
      exact simple_1849 pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt pos
  · have d1 : d = 1 := by
      have z := Nat.mul_le_mul_left d lu
      unfold BaseMultiplier at hd
      clear * - z ms hd nd lu; omega
    rw [d1,sigma_1,show B*1 = 26095797 by decide,← mul_assoc 2] at eq
    rw [d1,show B*1 = 26095797 by decide] at lt
    clear c cop hd nd ms
    simp only [pu.dvd_mul] at du
    rcases du with ((h|h)|h)|h
    · have e := (pp.eq_one_or_self_of_dvd u h).resolve_left pu.ne_one
      subst u
      rw [show p*q*r*s*p = q*r*s*p^2 by ring] at eq lt
      exact repeated pq pr ps pp (by omega) (by omega) (by omega) lu up hqr hrs
        hpq.ne (hpq.trans hqr).ne ((hpq.trans hqr).trans hrs).ne eq lt pos
    · have e := (pq.eq_one_or_self_of_dvd u h).resolve_left pu.ne_one
      subst u
      rw [show p*q*r*s*q = p*r*s*q^2 by ring] at eq lt
      exact repeated pp pr ps pq (by omega) (by omega) (by omega) lu up (hpq.trans hqr) hrs
        hpq.ne' hqr.ne (hqr.trans hrs).ne eq lt pos
    · have e := (pr.eq_one_or_self_of_dvd u h).resolve_left pu.ne_one
      subst u
      rw [show p*q*r*s*r = p*q*s*r^2 by ring] at eq lt
      exact repeated pp pq ps pr (by omega) (by omega) (by omega) lu up hpq (hqr.trans hrs)
        (hpq.trans hqr).ne' hqr.ne' hrs.ne eq lt pos
    · have e := (ps.eq_one_or_self_of_dvd u h).resolve_left pu.ne_one
      subst u
      rw [show p*q*r*s*s = p*q*r*s^2 by ring] at eq lt
      exact repeated pp pq pr ps (by omega) (by omega) (by omega) lu up hpq hqr
        ((hpq.trans hqr).trans hrs).ne' (hqr.trans hrs).ne' hrs.ne' eq lt pos
  · omega

set_option maxHeartbeats 400000 in
private lemma no_weird {n p q r s a b i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 133 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^3*(7^1*(13^2*(19^a*(43^b*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨c,d,u,ec,cop,ht⟩ := choice pp pq pr ps hp hpq hqr hrs ha hb hi hj hk hl
  let m := 19^c*43^d
  have eqm : n = B*p*q*r*s*(m*u) := e.trans ec
  have div : B*p*q*r*s ∣ n := ⟨m*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have bound : s ≤ 57000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h; unfold B at h; omega
  have lp : p ≤ 1000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h.le)
      (h.le.trans hpq.le)) (h.le.trans (hpq.le.trans hqr.le)))
      (h.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (show 10^21 ≤ B*1000000*1000000*1000000*1000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have ms : m*u ≤ 4043 := mass (a := 78) pp pq pr ps hp hpq hqr hrs bp coprime_B
    (by rw [show σ 1 B = 51532800 by simpa using sigma_1]; decide)
    (by decide) (by decide) eqm lt prim
  have pu : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero,mul_zero] at eqm; omega)
  have hd : BaseMultiplier m := bounded_multiplier ((Nat.le_mul_of_pos_right _ pu).trans ms)
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have nd : m = 19 → u ≤ 85 := by
    intro hm
    have cp {x : ℕ} (px : x.Prime) (hx : 133 ≤ x) : ¬x ∣ B*19 := by
      rw [px.dvd_mul]
      exact not_or.mpr ⟨coprime_B px hx,fun h => hx.not_gt
        ((Nat.le_of_dvd (by decide) h).trans_lt (by decide))⟩
    have e' : n = B*19*p*q*r*s*u := by rw [eqm,hm]; ring
    exact mass (a := 98) pp pq pr ps hp hpq hqr hrs (by decide) cp
      (by rw [sigma_19]; decide) (by decide) (by decide) e' lt prim
  have low : 19 ≤ t ∨ t = 12 := by
    have ex : n = B*m*(p*q*r*s*u) := by rw [eqm]; ring
    rw [ex] at eq lt
    exact gap pp pq pr ps hp hpq hqr hrs hd ht ms nd cop lt eq (by clear * - ab t; unfold t; omega)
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
  have reached : Reaches n.divisors t := by
    rcases low with low|low
    · have up := cost ps (((hp.trans hpq.le).trans hqr.le).trans hrs.le) pos eq eqm ms prim hd ht
      exact (reach pp pq pr ps hp hpq hqr hrs bp coprime_B base_interval
        le_rfl lp bound t low up).mono (Nat.divisors_subset_of_dvd pos.ne' div)
    · rw [low]
      have d' : B ∣ n := dvd_trans (by simp only [mul_assoc]; exact dvd_mul_right _ _) div
      exact twelve.mono (Nat.divisors_subset_of_dvd pos.ne' d')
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
    ← h₁.2.2.2 rfl,← h₂.2.2.2 rfl,← h₃.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    h₄.2.2.1 h₅.2.2.1 hi hj hk hl rfl
