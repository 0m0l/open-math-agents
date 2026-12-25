import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

/- For the 23,37 prefix, deficiency excludes a repeated 7. Splitting
the least-prime reciprocal into thirds in AM-GM rules out two extra
tail factors. A congruence sieve handles excess 18. All larger
excesses are covered by four dilations of an interval of subset sums.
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
  [1,3,7,9,13,21,23,27,37,39,
   63,69,91,111,117,161,169,189,207,259,
   273,299]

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

private def B : ℕ := 27*7*169*23*37

private def more : List ℕ :=
  [333,351,481,483,507,621,777,819,851,
   897,999,1183,1443,1449,1521,2093,2331,2457,
   2553,2691,3367,3549,3887,4329,4347,4563,5957,
   6253,6279,6993,7659,8073,10101,10647,11063,11661,
   12987,17871,18759,18837,22977,27209,30303,31941,33189,
   34983,43771,53613,56277,56511,77441,81627,90909,99567,
   104949,131313,143819,160839,168831,232323,244881,298701,393939,
   431457,696969,734643,1006733,1181817,1294371,2090907,3020199,3883113,
   9060597]

set_option maxRecDepth 5000 in
private lemma base_interval : Covers B.divisors 19 25000000 := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 25000000 ≤ chain 19 1000 more := by decide +kernel
  have cert : ∀ u ∈ List.range 1001, 19 ≤ u → (mask seed).testBit u = true := by decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have h : Covers seed.toFinset 19 1000 := fun u l r =>
    mask_sound _ (List.nodup_append.mp hd).2.1 u (cert u (List.mem_range.mpr (by omega)) l)
  exact fun t low ht => (grow 19 1000 seed more hd h (by decide) t low (ht.trans long)).mono sub

private lemma extra_interval : Covers (B*37).divisors 19 39000000 := by
  intro t l h
  have sub : B.divisors ⊆ (B*37).divisors := Nat.divisors_subset_of_dvd
    (by decide) (dvd_mul_right _ _)
  by_cases small : t ≤ 25000000
  · exact (base_interval t l small).mono sub
  obtain ⟨U,hu,e⟩ := base_interval (t-14575743) (by omega) (by omega)
  have fresh : 14575743 ∉ U := fun d => (show ¬14575743 ∣ B by decide)
    (Nat.mem_divisors.mp (hu d)).1
  refine ⟨insert 14575743 U,insert_subset (Nat.mem_divisors.mpr ⟨by decide,by decide⟩)
    (hu.trans sub),?_⟩
  rw [sum_insert fresh,e]; omega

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
    (eq : n = 3^3*7^a*13^2*23^b*37^c)
    (h₀ : Nat.Coprime (3^3) (7^a)) (h₁ : Nat.Coprime (3^3*7^a) (13^2))
    (h₂ : Nat.Coprime (3^3*7^a*13^2) (23^b)) (h₃ : Nat.Coprime (3^3*7^a*13^2*23^b) (37^c)) :
    σ 1 n = 40 * (∑ i ∈ range (a+1), 7^i) * 183 * (∑ i ∈ range (b+1), 23^i) *
      (∑ i ∈ range (c+1), 37^i) := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₀,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 23),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
  norm_num [sum_range_succ]

private lemma sigma_1 : σ 1 (B*1) = 53406720 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 1) (n := B*1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_7 : σ 1 (B*7) = 380522880 := by
  exact (sigma_formula (a := 2) (b := 1) (c := 1) (n := B*7)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_23 : σ 1 (B*23) = 1230579840 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 1) (n := B*23)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_37 : σ 1 (B*37) = 1977454080 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 2) (n := B*37)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_529 : σ 1 (B*529) = 28305561600 := by
  exact (sigma_formula (a := 1) (b := 3) (c := 1) (n := B*529)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_851 : σ 1 (B*851) = 45563837760 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 2) (n := B*851)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_1369 : σ 1 (B*1369) = 73167206400 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 3) (n := B*1369)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 39 ≤ p) : ¬p ∣ B := by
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
private lemma low {C a p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 39 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 39 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1))
    (hm : 1 < m) (eq : n = C*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s := by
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
  suffices 2*C*(a*(p*q*r+p*q*s+p*r*s+q*r*s)) < 2*C*(p*q*r*s) from
    Nat.lt_of_mul_lt_mul_left this
  have ex : p*q*r*s+(p*q*r+p*q*s+p*r*s+q*r*s) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    clear * - p q r s
    ring_nf
    omega
  have h := Nat.mul_le_mul weight ex
  have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
  linarith only [h,v]

private lemma mass {C a L p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 39 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 39 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have lower := low pp pq pr ps hp hpq hqr hrs bp cp weight (by omega) eq prim
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma triple (x y z : ℕ) : 27*(x*y*z) ≤ (x+y+z)^3 := by
  have h₁ : 4*x*y ≤ (x+y)^2 := by
    have v : (4:ℤ)*x*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x : ℤ)-y)]
    exact_mod_cast v
  have h₂ (u : ℕ) : 27*u^2*z ≤ 4*(u+z)^3 := by
    have v : (27:ℤ)*u^2*z ≤ 4*((u:ℤ)+z)^3 := by
      have d : (0:ℤ) ≤ (u-2*(z:ℤ))^2*(4*(u:ℤ)+z) := by positivity
      linarith only [d]
    exact_mod_cast v
  linarith only [Nat.mul_le_mul_right z h₁, h₂ (x+y)]

private lemma weighted {p q r s : ℕ}
    (h : 55*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s) :
    36300^3 < p*q*r*s*p^2 := by
  let Q := q*r*s
  let T := q*r+q*s+r*s
  have v : p^2 + 12100 ≥ 220*p := by
    have e : (p:ℤ)^2 + 12100 ≥ 220*p := by nlinarith [sq_nonneg ((p:ℤ)-110)]
    exact_mod_cast e
  have a : 12100*T < p*Q := by
    suffices p*(12100*T) < p*(p*Q) from Nat.lt_of_mul_lt_mul_left this
    unfold Q T
    linarith only [Nat.mul_lt_mul_of_pos_right h (show 0 < 220 by decide),
      Nat.mul_le_mul_right (q*r*s) v]
  have b : 27*Q^2 ≤ T^3 := by
    unfold Q T
    convert triple (q*r) (q*s) (r*s) using 1; ring
  have high : 36300^3*Q^2 < (p*q*r*s*p^2)*Q^2 := by
    calc
      _ = 12100^3*(27*Q^2) := by ring
      _ ≤ 12100^3*T^3 := Nat.mul_le_mul_left _ b
      _ = (12100*T)^3 := by ring
      _ < (p*Q)^3 := Nat.pow_lt_pow_left a (by decide)
      _ = _ := by unfold Q; ring
  exact Nat.lt_of_mul_lt_mul_right high

private lemma lower {p q r s a b f i j k l n : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 39 ≤ p)
    (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j)
    (e : n = 3^3*(7^f*(13^2*(23^a*(37^b*(p^i*(q^j*(r^k*s^l))))))))
    (hk : 0 < k) (hl : 0 < l) (lt : n < 10^21) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : f = 1 ∧ 59 ≤ p := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have e' : n = B*7^x*p*(q*(23^y*37^z*p^u*q^v*r^k*s^l)) := by
    rw [e]; simp only [pow_add,pow_one]; unfold B; ring
  have h : σ 1 (B*7^x*p) < 2*(B*7^x*p) := proper prim ⟨_,e'⟩ (by
    rw [e']; exact lt_mul_of_one_lt_right (by unfold B; positivity)
      (one_lt_mul_of_lt_of_le pq.one_lt (by exact Nat.succ_le_of_lt (by positivity))))
  cases x with
  | zero =>
    rw [pow_zero,mul_one,isMultiplicative_sigma.map_mul_of_coprime
      (pp.coprime_iff_not_dvd.mpr (coprime_B pp hp)).symm,sigma_prime pp,
      show σ 1 B = 53406720 by simpa using sigma_1] at h
    have l : 56 ≤ p := by clear * - h; unfold B at h; omega
    exact ⟨rfl,by
      by_contra! bad
      interval_cases p <;> exact (by decide : ¬Nat.Prime _) pp⟩
  | succ x =>
    rw [pow_succ',← mul_assoc B] at e'
    have div : B*7*p*q*r*s ∣ n := by
      obtain ⟨rk,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
      obtain ⟨sl,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l from hl)
      refine ⟨7^x*23^y*37^z*p^u*q^v*r^rk*s^sl,?_⟩
      rw [e',pow_add r,pow_add s]; ring
    have w : B*7*p < n := lt_of_lt_of_le (by
      rw [show B*7*p*q*r*s = B*7*p*(q*r*s) by ring]
      exact lt_mul_of_one_lt_right (by unfold B; positivity)
        (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le pq.one_lt pr.one_lt.le) ps.one_lt.le))
      (Nat.le_of_dvd (by rw [e']; unfold B; positivity) div)
    have g := proper prim (dvd_trans (show B*7*p ∣ B*7*p*q*r*s by
      rw [mul_assoc (B*7*p*q),mul_assoc (B*7*p)]; exact dvd_mul_right _ _) div) w
    have cp : ¬p ∣ B*7 := by
      rw [pp.dvd_mul]; exact not_or.mpr ⟨coprime_B pp hp,fun d => hp.not_gt
        ((Nat.le_of_dvd (by decide) d).trans_lt (by decide))⟩
    rw [isMultiplicative_sigma.map_mul_of_coprime (pp.coprime_iff_not_dvd.mpr cp).symm,
      sigma_prime pp,sigma_7] at g
    have big : 17146 ≤ p := by clear * - g; unfold B at g; omega
    have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (B*7) big)
      (big.trans hpq.le)) (big.trans (hpq.le.trans hqr.le)))
      (big.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact False.elim ((show 10^21 ≤ B*7*17146*17146*17146*17146 by decide).not_gt
      (h₀.trans_lt ((Nat.le_of_dvd (by omega) div).trans_lt lt)))

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 59 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 39 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 19 H) (hl : 25000000 ≤ H)
    (lp : p ≤ 1000000) (lqq : q ≤ 57000000) (small : s ≤ 210000000) : Covers (C*p*q*r*s).divisors 19 (H*p*q*r*s) := by
  have poq := pq.pos
  have por := pr.pos
  have np := cp pp (by omega)
  have nq := extend pq pp hpq (cp pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (cp pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (cp ps (by omega))))
  have b := dilate bp pp np (by omega) a
  have h₀ := Nat.mul_le_mul hl hp
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.mul_le_mul h₀ (hp.trans hpq.le)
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

private def BaseMultiplier (d : ℕ) := d = 1 ∨ d = 23 ∨ d = 37 ∨ d = 529 ∨ d = 851 ∨ d = 1369

private lemma bounded_multiplier {a b : ℕ} (h : 23^a*37^b ≤ 15704) (h₁ : 23 ∣ 23^a*37^b → 23^a*37^b ≤ 23*422) : BaseMultiplier (23^a*37^b) := by
  have l : a < 3 := by
    by_contra! n
    have w := (Nat.pow_le_pow_right (show 0 < 23 by decide) n).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 37^b by positivity))
    have d := dvd_mul_of_dvd_left (dvd_pow_self 23 (by omega : a ≠ 0)) (37^b)
    have := h₁ d
    omega
  have r : b < 3 := by
    by_contra! n
    have w := (Nat.pow_le_pow_right (show 0 < 37 by decide) n).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 23^a by positivity))
    omega
  unfold BaseMultiplier
  revert h
  interval_cases a <;> interval_cases b <;> decide

private def Tail (p P m : ℕ) := m = 1 ∨ (Nat.Prime m ∧ p ≤ m ∧ m ∣ P) ∨ p^2 ≤ m

private lemma Tail.mul {a b p q l : ℕ} (h : 59 ≤ l) (u : Tail l p a) (v : Tail l q b) : Tail l (p*q) (a*b) := by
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
  have low : l ≤ l^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : l ≤ a := by unfold Tail at u; omega
  have h₂ : l ≤ b := by unfold Tail at v; omega
  exact .inr (.inr (by rw [pow_two]; exact Nat.mul_le_mul h₁ h₂))

private lemma extra {p i l : ℕ} (pp : p.Prime) (hp : l ≤ p) (hi : 0 < i) :
    ∃ a, p^i = p*a ∧ Tail l p a := by
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨p^i,pow_succ' _ _,?_⟩
    rcases i with _|(_|i)
    · exact .inl rfl
    · rw [pow_one]; exact .inr (.inl ⟨pp,hp,dvd_refl _⟩)
    · exact .inr (.inr ((Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right pp.pos (by omega))))

private lemma choice {p q r s a b i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 59 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i)
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) : ∃ c d u,
    3^3*(7^1*(13^2*(23^a*(37^b*(p^i*(q^j*(r^k*s^l))))))) = B*p*q*r*s*((23^c*37^d)*u) ∧
    Nat.Coprime B (p*q*r*s*u) ∧ Tail p (p*q*r*s) u := by
  obtain ⟨x,ex,hx⟩ := extra (l := p) pp (by omega) hi
  obtain ⟨y,ey,hy⟩ := extra (l := p) pq (by omega) hj
  obtain ⟨z,ez,hz⟩ := extra (l := p) pr (by omega) hk
  obtain ⟨w,ew,hw⟩ := extra (l := p) ps (by omega) hl
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨c,d,x*y*z*w,?_,?_,Tail.mul hp (Tail.mul hp (Tail.mul hp hx hy) hz) hw⟩
  · rw [ex,ey,ez,ew,pow_add (23 : ℕ) 1 c,pow_add (37 : ℕ) 1 d]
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

private lemma cost {d u p q r s n t : ℕ} (ps : s.Prime) (ls : 59 ≤ s) (pos : 0 < n)
    (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*(d*u)) (ms : d*u ≤ 15704)
    (prim : ∀ a ∈ n.properDivisors, a.Deficient) (hd : BaseMultiplier d) (hp : 59 ≤ p) (no : u < p^2) (ht : Tail p (p*q*r*s) u) :
    t ≤ 25000000*p*q*r*s ∨ (37 ∣ d ∧ t ≤ 39000000*p*q*r*s) := by
  have from_power (x e : ℕ) (px : x.Prime) (he : 0 < e) (h : x^e ∣ B*d)
      (cost : 2*B*(d*u) ≤ 25000000*x^e) : t ≤ 25000000*p*q*r*s := by
    have dh : x^e ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*(p*q*r*s*u) by ring]
      exact dvd_mul_of_dvd_left h _
    exact bound_by_power pos prim eq eqm px he dh cost
  have up : u ≤ 15704 := (Nat.le_mul_of_pos_left _ (show 0 < d by unfold BaseMultiplier at hd; omega)).trans ms
  rcases ht with rfl|⟨px,l,dx⟩|big
  · have ds : s^1 ∣ n := by
      rw [pow_one,eqm]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rcases hd with h|h|h|h|h|h
    · exact .inl (bound_by_power pos prim eq eqm ps (by decide) ds
        (by rw [h,pow_one]; unfold B; omega))
    · exact .inl (from_power 23 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact .inl (from_power 37 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact .inl (from_power 23 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · have dv : 37^2 ∣ n := by
        rw [eqm,show B*p*q*r*s*(d*1) = B*d*(p*q*r*s) by ring,h]
        exact dvd_mul_of_dvd_left (by decide) _
      exact .inr ⟨by rw [h]; decide,bound_by_power pos prim eq eqm (by decide : Nat.Prime 37)
        (by decide) dv (by rw [h]; decide)⟩
    · exact .inl (from_power 37 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
  · have dv : u^2 ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*((p*q*r*s)*u) by ring,pow_two]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul dx (dvd_refl u)) _
    have l₁ := hp.trans l
    have lim : d ≤ 37 := by
      have a := Nat.mul_le_mul_left d l₁
      clear * - hd ms a; unfold BaseMultiplier at hd; omega
    by_cases h : d = 37
    · exact .inr ⟨by rw [h],bound_by_power pos prim eq eqm px (by decide) dv (by
        rw [h,pow_two,← mul_assoc]
        exact (Nat.mul_le_mul_right u ((show 2*B*37 ≤ 39000000*59 by decide).trans
          (Nat.mul_le_mul_left _ l₁))).trans (by rw [mul_assoc]) )⟩
    · have ld : d ≤ 23 := by clear * - hd lim h; unfold BaseMultiplier at hd; omega
      exact .inl (bound_by_power pos prim eq eqm px (by decide) dv (by
        rw [pow_two,← mul_assoc]
        exact (Nat.mul_le_mul_right u (((Nat.mul_le_mul_left (2*B) ld).trans
          (show 2*B*23 ≤ 25000000*59 by decide)).trans
          (Nat.mul_le_mul_left _ l₁))).trans (by rw [mul_assoc]) ))
  · exact False.elim (no.not_ge big)

private lemma successor_pair {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (hp : 59 ≤ p) (hq : 59 ≤ q) : ((p+1)*(q+1))%3 = 0 ∨ ((p+1)*(q+1))%3 = 1 := by
  have hr {x : ℕ} (px : x.Prime) (lx : 59 ≤ x) : (x+1)%3 = 0 ∨ (x+1)%3 = 2 := by
    have nd : ¬3 ∣ x := fun d => (px.eq_one_or_self_of_dvd 3 d).elim (by decide) (by omega)
    omega
  rw [Nat.mul_mod]
  rcases hr pp hp with h|h <;> rcases hr pq hq with i|i <;> rw [h,i] <;> decide

private lemma residues {x y z w : ℕ} (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (lx : 59 ≤ x) (ly : 59 ≤ y) (lz : 59 ≤ z) :
    ((x+1)*(y+1)*(z+1)*(w^2+w+1))%3 = 0 ∨ ((x+1)*(y+1)*(z+1)*(w^2+w+1))%3 = 2 := by
  have h := successor_pair px py lx ly
  have nd : ¬3 ∣ z := fun d => (pz.eq_one_or_self_of_dvd 3 d).elim (by decide) (by omega)
  have a : (z+1)%3 = 0 ∨ (z+1)%3 = 2 := by omega
  have b : (w^2+w+1)%3 = 0 ∨ (w^2+w+1)%3 = 1 := by
    rw [Nat.add_mod,Nat.add_mod (w^2) w,Nat.pow_mod]
    have t := Nat.mod_lt w (by decide : 0 < 3)
    interval_cases w%3 <;> decide
  rw [Nat.mul_mod,Nat.mul_mod ((x+1)*(y+1)) (z+1)]
  rcases h with u|u <;> rcases a with v|v <;> rcases b with k|k <;> rw [u,v,k] <;> decide

private lemma one_square {x y z w : ℕ} (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (lx : 59 ≤ x) (ly : 59 ≤ y) (lz : 59 ≤ z) (xy : x < y) (yz : y < z)
    (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) :
    σ 1 (x*y*z*w^2)%3 = 0 ∨ σ 1 (x*y*z*w^2)%3 = 2 := by
  have c₁ := (Nat.coprime_primes px py).mpr xy.ne
  have c₂ := ((Nat.coprime_primes px pz).mpr (xy.trans yz).ne).mul_left
    ((Nat.coprime_primes py pz).mpr yz.ne)
  have c₃ := ((((Nat.coprime_primes pw px).mpr wx).mul_right
    ((Nat.coprime_primes pw py).mpr wy)).mul_right
    ((Nat.coprime_primes pw pz).mpr wz)).symm.pow_right 2
  have g : σ 1 (w^2) = w^2+w+1 := by
    rw [sigma_one_apply_prime_pow pw]; norm_num [sum_range_succ]; ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,g,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pz,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime px,sigma_prime py]
  exact residues px py pz lx ly lz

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
  [59,61,67,71,73,79,83,89,97,101,103,107,
   109,113,127,131,137,139,149,151,157,163,167,173,
   179,181,191,193,197,199,211,223,227,229,233,239,
   241,251,257,263,269,271,277,281,283,293,307,311,
   313,317,331,337,347,349,353,359,367,373,379,383,
   389,397,401,409,419,421,431,433,439,443,449,457,
   461,463,467,479,487,491,499,503,509,521,523,541,
   547,557,563,569,571,577,587,593,599,601,607,613,
   617,619,631,641,643,647,653,659,661,673,677,683,
   691,701,709,719,727,733,739,743,751,757,761,769,
   773,787,797,809,811,821,823,827,829,839,853,857,
   859,863,877,881,883,887,907,911,919,929,937,941,
   947,953,967,971,977,983,991,997,1009,1013,1019,1021,
   1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,
   1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,
   1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,
   1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,
   1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,
   1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,
   1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,
   1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,
   1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,
   1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,
   1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,
   2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,
   2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,
   2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,
   2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,
   2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,
   2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,
   2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,
   2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,
   2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,
   2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,
   2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,
   3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,
   3169,3181,3187,3191]

private def allQ : ℕ := 61519503446661452679414541580958619029776389619781402746531266843741981405031417199032338572277015895615739020341168489696662019698753263618312823926405778864187193278865457536823581971591314277001655616735237909281908216361350256314847407817923867546019965431761439174418800861802278329167978241271742050078177883449522788246352658544954237052579633719752345318022190703646761521697242606143897441321137907805175421070463127292073913416545820723565204196401600630094629029176756312654430403697197119059499432542991914794015864726347065623071293650220944685840957553964294989204728988574023315586529950115411397897960425977944865031391021043418123007959702669582885697770694236054194863687977442919537533731213072904019306570194740241072004082374608948558695686650622143345237640406163687560744205872415355876503571105677095891423269412397830587125402224090644812614286236454346166417490079024352151087654647075287197995687062971805703052521453035160559212111046199104710146185570400116793717934380112947658383955105734067302144463471435813762007739440551623743762286880682929227312340900470000462835187325611685014483058476952578578318299847013626775929544485206111670666609458831202069110993675353055378534120096939515301033229263430739317924023397169287389347413599451337950242543519435757952598446108675042332047505358529615799

private def trial : ℕ := 32589158477190044730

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 59 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53],
        0 < (y : ℕ) ∧ y < 59 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

set_option maxRecDepth 18000 in
private lemma second_list {q : ℕ} (hq : q.Prime) (m : 59 ≤ q) (v : q ≤ 3200) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 3201, 59 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 3200 ∧ Nat.gcd y trial = 1 := by decide +kernel
  obtain ⟨a,da⟩ := dx
  have ma : a < 55 := by
    have := Nat.mul_le_mul_right a m
    have := (h x hx).1
    omega
  have sa : a = 1 := by
    have cd : Nat.gcd a trial = 1 := Nat.Coprime.of_dvd_left ⟨q,da.trans (Nat.mul_comm _ _)⟩ (h x hx).2
    have c : ∀ u ∈ List.range 55, Nat.gcd u trial = 1 → u = 1 := by decide +kernel
    exact c a (List.mem_range.mpr ma) cd
  simpa only [da,sa,mul_one] using hx

-- For a fixed excess and prefix, P = M*i+v is the product of the four
-- primes, and W = A*i+w is the product of their successors divided by 16.
-- Combine p ∣ P and p+1 ∣ 2W modulo p(p+1) before testing q.
private def safe (M v A w K p i : ℕ) : Prop :=
  let P := M*i+v
  let W := A*i+w
  i < K → ¬31 ∣ P → p*p ≤ Nat.gcd P allQ →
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
  (∀ i ∈ List.range 231, 59 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst) ∧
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

private lemma no_pair {p q i M v A w K J : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 59 ≤ p)
    (mp : p ≤ 230) (hpq : p < q) (mq : q ≤ 3200)
    {rows : List (ℕ × ℕ)} (hc : checked M v A w K J rows) (hi : i < K)
    (avoid : ¬31 ∣ M*i+v) (dp : p ∣ M*i+v) (dq : q ∣ M*i+v)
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
  exact ok hi avoid ((Nat.mul_le_mul_left p hpq.le).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos) g))
    q iq hpq dq sq

private def rows : List (ℕ × ℕ) :=
  [(59,0),(61,0),(67,632),(71,0),(73,0),(79,2850),
   (83,0),(89,0),(97,0),(101,0),(103,0),(107,0),
   (109,2380),(113,0),(127,8034),(131,0),(137,0),(139,0),
   (149,0),(151,3038),(157,5122),(163,9058),(167,0),(173,0),
   (179,0),(181,0),(191,0),(193,18524),(197,0),(199,13970),
   (211,660),(223,0),(227,0),(229,0)]

set_option maxRecDepth 9000 in
private lemma sieve : checked 47472640 1703401 3020199 108370 774959 341 rows := by
  decide +kernel

private lemma bounds {p q r s S C t : ℕ} (hp : 59 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t)
    (a : S*231^4 ≤ 2*C*230^4) (b : S*(60*3201^3) ≤ 2*C*(59*3200^3)) :
    p ≤ 230 ∧ q ≤ 3200 := by
  have aux (x m : ℕ) (hx : m ≤ x) : m*(x+1) ≤ (m+1)*x := by nlinarith
  constructor
  · by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 230 bad.le) (aux q 230 (by omega)))
      (Nat.mul_le_mul (aux r 230 (by omega)) (aux s 230 (by omega)))
    linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) a,eq,ht]
  · by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 59 hp) (aux q 3200 bad.le))
      (Nat.mul_le_mul (aux r 3200 (by omega)) (aux s 3200 (by omega)))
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

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 59 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private lemma obstruct {p q r s C S t M v A w e K J : ℕ} {rows : List (ℕ × ℕ)}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 59 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21)
    (a : S*231^4 ≤ 2*C*230^4) (b : S*(60*3201^3) ≤ 2*C*(59*3200^3))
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
  have av {x : ℕ} (px : x.Prime) (l : 59 ≤ x) : ¬31 ∣ x := fun d =>
    (px.eq_one_or_self_of_dvd 31 d).elim (by decide) (by omega)
  apply no_pair pp pq hp up hpq uq cert hi
  · rw [← hP]
    simp only [(show Nat.Prime 31 by decide).dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨av pp hp,av pq (by omega)⟩,
      av pr (by omega)⟩,av ps (by omega)⟩
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [hx,← hW]; exact ⟨y*z*u,by ring⟩
  · rw [hx,hy,← hW]; exact ⟨z*u,by ring⟩

private lemma simple {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 59 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 53406720*((p+1)*(q+1)*(r+1)*(s+1)) = 2*27181791*(p*q*r*s)+t)
    (lt : 27181791*(p*q*r*s) < 10^21) (ht : 0 < t) : 19 ≤ t := by
  have dv : 18 ∣ t := by clear * - eq; omega
  by_contra! h
  have bad : t = 18 := by clear * - h ht dv; omega
  exact obstruct pp pq pr ps hp hpq hqr hrs ht eq lt (by decide) (by decide)
    (M := 47472640) (A := 3020199) (v := 1703401) (w := 108370) (K := 774959) (e := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) sieve
    (g := 18) (by decide) bad (by decide) (by decide)


private lemma square_gap {x y t S : ℕ} (hs : S%54 = 36) (hy : 54 ∣ y)
    (h : x%3 = 0 ∨ x%3 = 1) (e : S*x = y+t) (hp : 0 < t) : 19 ≤ t := by
  have u := congrArg (fun a : ℕ => a%54) e
  change (S*x)%54 = (y+t)%54 at u
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hy,zero_add,Nat.mod_mod,Nat.mul_mod,hs,
    ← Nat.mul_mod_mod] at u
  omega

private lemma four_mod {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 59 ≤ p) (hq : 59 ≤ q) (hr : 59 ≤ r) (hs : 59 ≤ s) :
    ((p+1)*(q+1)*((r+1)*(s+1)))%3 = 0 ∨ ((p+1)*(q+1)*((r+1)*(s+1)))%3 = 1 := by
  rw [Nat.mul_mod]
  rcases successor_pair pp pq hp hq with h|h <;>
    rcases successor_pair pr ps hr hs with v|v <;> rw [h,v] <;> decide

set_option maxHeartbeats 1400000 in
private lemma gap {p q r s d u t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 59 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hd : BaseMultiplier d) (ht : Tail p (p*q*r*s) u) (ms : d*u ≤ 15704)
    (no : u < p^2) (cop : Nat.Coprime B (p*q*r*s*u)) (lt : B*d*(p*q*r*s*u) < 10^21)
    (eq : σ 1 (B*d*(p*q*r*s*u)) = 2*(B*d*(p*q*r*s*u))+t) (pos : 0 < t) : 19 ≤ t := by
  have c : Nat.Coprime (B*d) (p*q*r*s*u) := cop.mul_left ((cop.pow_left 2).coprime_dvd_left (by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  rw [isMultiplicative_sigma.map_mul_of_coprime c] at eq
  have up : u ≤ 15704 := (Nat.le_mul_of_pos_left _ (show 0 < d by unfold BaseMultiplier at hd; omega)).trans ms
  have bound (g : ℕ) (hg : 19 ≤ g) (hb : g ∣ B) (hs : g ∣ σ 1 (B*d)) : 19 ≤ t := by
    have dw := dvd_mul_of_dvd_left hs (σ 1 (p*q*r*s*u))
    rw [eq] at dw
    have db : g ∣ 2*(B*d*(p*q*r*s*u)) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _) _
    exact hg.trans (Nat.le_of_dvd pos ((Nat.dvd_add_iff_right db).mpr dw))
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [sigma_1,mul_one B] at eq
    unfold B at eq
    by_contra! ne
    rcases ht with h|⟨pu,lu,du⟩|h
    · rw [h,mul_one,product_sigma pp pq pr ps hpq hqr hrs] at eq
      rw [h,mul_one,mul_one] at lt
      exact ne.not_ge (simple pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt pos)
    · clear bound cop ms c lt up
      have R : σ 1 (p*q*r*s*u)%3 = 0 ∨ σ 1 (p*q*r*s*u)%3 = 2 := by
        simp only [pu.dvd_mul] at du
        rcases du with ((d|d)|d)|d
        · have e := (pp.eq_one_or_self_of_dvd u d).resolve_left pu.ne_one
          rw [e,show p*q*r*s*p = q*r*s*p^2 by ring]
          exact one_square pq pr ps pp (by omega) (by omega) (by omega) hqr hrs
            hpq.ne (hpq.trans hqr).ne ((hpq.trans hqr).trans hrs).ne
        · have e := (pq.eq_one_or_self_of_dvd u d).resolve_left pu.ne_one
          rw [e,show p*q*r*s*q = p*r*s*q^2 by ring]
          exact one_square pp pr ps pq (by omega) (by omega) (by omega) (hpq.trans hqr) hrs
            hpq.ne' hqr.ne (hqr.trans hrs).ne
        · have e := (pr.eq_one_or_self_of_dvd u d).resolve_left pu.ne_one
          rw [e,show p*q*r*s*r = p*q*s*r^2 by ring]
          exact one_square pp pq ps pr (by omega) (by omega) (by omega) hpq (hqr.trans hrs)
            (hpq.trans hqr).ne' hqr.ne' hrs.ne
        · have e := (ps.eq_one_or_self_of_dvd u d).resolve_left pu.ne_one
          rw [e,show p*q*r*s*s = p*q*r*s^2 by ring]
          exact one_square pp pq pr ps (by omega) (by omega) (by omega) hpq hqr
            ((hpq.trans hqr).trans hrs).ne' (hqr.trans hrs).ne' hrs.ne'
      clear * - eq R ne pos; omega
    · exact (no.not_ge h)
  · exact bound 21 (by decide) (by decide) (by rw [sigma_23]; decide)
  · exact bound 27 (by decide) (by decide) (by rw [sigma_37]; decide)
  · have hu : u = 1 := by unfold Tail at ht; clear * - ht ms hp no; omega
    rw [hu,mul_one,sigma_529,product_sigma pp pq pr ps hpq hqr hrs] at eq
    rw [mul_assoc ((p+1)*(q+1)) (r+1) (s+1)] at eq
    exact square_gap (by decide) (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _)
      (four_mod pp pq pr ps hp (by omega) (by omega) (by omega)) eq pos
  · exact bound 63 (by decide) (by decide) (by rw [sigma_851]; decide)
  · have hu : u = 1 := by unfold Tail at ht; clear * - ht ms hp no; omega
    rw [hu,mul_one,sigma_1369,product_sigma pp pq pr ps hpq hqr hrs] at eq
    rw [mul_assoc ((p+1)*(q+1)) (r+1) (s+1)] at eq
    exact square_gap (by decide) (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _)
      (four_mod pp pq pr ps hp (by omega) (by omega) (by omega)) eq pos

set_option maxHeartbeats 600000 in
private lemma no_weird {n p q r s a b f i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 39 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^3*(7^f*(13^2*(23^a*(37^b*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨rfl,h59⟩ := lower pp pq pr ps hp hf ha hb hi hj e hk hl lt hpq hqr hrs prim
  obtain ⟨c,d,u,ec,cop,ht⟩ := choice pp pq pr ps h59 hpq hqr hrs ha hb hi hj hk hl
  let m := 23^c*37^d
  have eqm : n = B*p*q*r*s*(m*u) := e.trans ec
  have div : B*p*q*r*s ∣ n := ⟨m*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h59)
    (h59.trans hpq.le)) ((h59.trans hpq.le).trans hqr.le)
  have bound : s ≤ 210000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h; unfold B at h; omega
  have lp : p ≤ 1000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h.le)
      (h.le.trans hpq.le)) (h.le.trans (hpq.le.trans hqr.le)))
      (h.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (show 10^21 ≤ B*1000000*1000000*1000000*1000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have lqq : q ≤ 57000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h59) h.le)
      (h.le.trans hqr.le)) (h.le.trans (hqr.le.trans hrs.le))
    exact (show 10^21 ≤ B*59*57000000*57000000*57000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have ms : m*u ≤ 15704 := mass (a := 55) pp pq pr ps hp hpq hqr hrs bp coprime_B
    (by rw [show σ 1 B = 53406720 by simpa using sigma_1]; decide)
    (by decide) (by decide) eqm lt prim
  have pu : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero,mul_zero] at eqm; omega)
  have no : u < p^2 := by
    by_contra! bad
    have um := bad.trans (Nat.le_mul_of_pos_left u (show 0 < m by unfold m; positivity))
    have strong := low (a := 55) pp pq pr ps hp hpq hqr hrs bp coprime_B
      (by rw [show σ 1 B = 53406720 by simpa using sigma_1]; decide)
      ((show 1 < 59^2 by decide).trans_le ((Nat.pow_le_pow_left h59 2).trans um)) eqm prim
    have prod := weighted strong
    have v := Nat.mul_le_mul_left B prod.le
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc] at v
    exact (show 10^21 ≤ B*36300^3 by decide).not_gt
      ((v.trans (Nat.mul_le_mul_left _ um)).trans_lt (eqm ▸ lt))
  have hd : BaseMultiplier m := by
    apply bounded_multiplier ((Nat.le_mul_of_pos_right _ pu).trans ms)
    intro dm
    obtain ⟨k,he⟩ := dm
    have cp {x : ℕ} (px : x.Prime) (hx : 39 ≤ x) : ¬x ∣ B*23 := by
      rw [px.dvd_mul]
      exact not_or.mpr ⟨coprime_B px hx,fun h => hx.not_gt
        ((Nat.le_of_dvd (by decide) h).trans_lt (by decide))⟩
    change m = 23*k at he
    have eq23 : n = B*23*p*q*r*s*(k*u) := by rw [eqm,he]; ring
    have lt23 := mass (a := 62) (L := 422) pp pq pr ps hp hpq hqr hrs (by decide)
      cp (by rw [sigma_23]; decide) (by decide) (by decide) eq23 lt prim
    exact he.le.trans (Nat.mul_le_mul_left 23 ((Nat.le_mul_of_pos_right _ pu).trans lt23))
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have low : 19 ≤ t := by
    have ex : n = B*m*(p*q*r*s*u) := by rw [eqm]; ring
    rw [ex] at eq lt
    exact gap pp pq pr ps h59 hpq hqr hrs hd ht ms no cop lt eq (by clear * - ab t; unfold t; omega)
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
    rcases cost ps (((h59.trans hpq.le).trans hqr.le).trans hrs.le) pos eq eqm ms prim hd h59 no ht with
      v|⟨hm,v⟩
    · exact (reach pp pq pr ps h59 hpq hqr hrs bp coprime_B base_interval
        le_rfl lp lqq bound t low v).mono (Nat.divisors_subset_of_dvd pos.ne' div)
    · have cp {x : ℕ} (px : x.Prime) (hx : 39 ≤ x) : ¬x ∣ B*37 := by
        rw [px.dvd_mul]
        exact not_or.mpr ⟨coprime_B px hx,fun h => hx.not_gt
          ((Nat.le_of_dvd (by decide) h).trans_lt (by decide))⟩
      obtain ⟨z,hz⟩ := hm
      have d' : B*37*p*q*r*s ∣ n := ⟨z*u,by rw [eqm,hz]; ring⟩
      exact (reach pp pq pr ps h59 hpq hqr hrs (by decide) cp extra_interval
        (by decide) lp lqq bound t low v).mono (Nat.divisors_subset_of_dvd pos.ne' d')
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
    ← h₁.2.2.2 rfl,← h₃.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    h₂.2.2.1 h₄.2.2.1 h₅.2.2.1 hi hj hk hl rfl

