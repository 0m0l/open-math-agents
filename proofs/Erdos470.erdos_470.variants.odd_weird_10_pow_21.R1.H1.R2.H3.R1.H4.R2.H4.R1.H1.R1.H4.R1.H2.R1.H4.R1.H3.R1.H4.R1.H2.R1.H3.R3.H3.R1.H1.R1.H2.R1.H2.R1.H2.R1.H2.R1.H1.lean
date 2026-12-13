import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- The 37,41,47 branch of @AndrewRegnier's reduction.

Primitive deficiency bounds three successive primes from below. Thus
at least one of 41 and 47 has exponent one, forcing the excess to be
divisible by 3. A bit certificate followed by an interval argument
fills all such sums up to the required bound on the excess.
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

private def seed : List ℕ := [1,3,5,9,15,25,27,37,41,45,47,75,81,111,123,135,141,185]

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

private def B : ℕ := 81*25*37*41*47

private def more : List ℕ :=
  [205,225,235,333,369,405,423,555,615,
   675,705,925,999,1025,1107,1175,1269,1517,
   1665,1739,1845,1927,2025,2115,2775,2997,3075,
   3321,3525,3807,4551,4995,5217,5535,5781,6345,
   7585,8325,8695,9225,9635,10575,13653,14985,15651,
   16605,17343,19035,22755,24975,26085,27675,28905,31725,
   37925,40959,43475,46953,48175,52029,68265,71299,74925,
   78255,83025,86715,95175,113775,122877,130425,140859,144525,
   156087,204795,213897,234765,260145,341325,356495,391275,433575,
   614385,641691,704295,780435,1023975,1069485,1173825,1300725,1782475,
   1925073,3071925,3208455,3521475,3902175,5347425,5775219,9625365,16042275,
   28876095,48126825]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 120000000) (low : 23 ≤ t ∨ 3 ∣ t) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 120000000 ≤ chain 23 1083 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^7 ||| 2^11 ||| 2^22) &&& (2^1084-1)) = 2^1084-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 1083) (hl : 23 ≤ u ∨ 3 ∣ u) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 1084 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((yes|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 1083
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 23 1083 := fun u l r => hseed u r (.inl l)
  exact (grow 23 1083 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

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

private lemma sigma_base : σ 1 B = 287356608 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*37*41) 47),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*37) 41),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25) 37),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 25),
    sigma_prime (by decide : Nat.Prime 37),sigma_prime (by decide : Nat.Prime 41),
    sigma_prime (by decide : Nat.Prime 47),show 81 = 3^4 by rfl,show 25 = 5^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 49 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 81 = 3^4 by rfl,show 25 = 5^2 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) (hp.dvd_of_dvd_pow h); omega
  all_goals have := Nat.le_of_dvd (by decide) h; omega

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _

private lemma limits {p q r n : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r)
    (dvd : B*p*q*r ∣ n) (lt : B*p*q*r < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    200 ≤ p ∧ 400 ≤ q ∧ 600 ≤ r := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have a : B*p*q ∣ n := dvd_trans (dvd_mul_right _ r) dvd
  have l : B*p*q < n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ pr.pos) lt
  have sp := proper prim (dvd_trans (dvd_mul_right _ q) a)
    ((Nat.le_mul_of_pos_right _ pq.pos).trans_lt l)
  have sq := proper prim a l
  have sr := proper prim dvd lt
  have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_B pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (coprime_B pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (coprime_B pr (by omega))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr] at sr
  rw [isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq] at sq sr
  rw [isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_base] at sp sq sr
  change 287356608*(p+1) < 2*(144380475*p) at sp
  refine ⟨by omega,?_,?_⟩
  · by_contra! bad
    have v := Nat.mul_le_mul (show 401*p ≤ 400*(p+1) by omega)
      (show 401*q ≤ 400*(q+1) by omega)
    unfold B at sq
    ring_nf at v sq
    have h := Nat.zero_le (p*q)
    omega
  · by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (show 601*p ≤ 600*(p+1) by omega)
      (show 601*q ≤ 600*(q+1) by omega)) (show 601*r ≤ 600*(r+1) by omega)
    unfold B at sr
    ring_nf at v sr
    have h := Nat.zero_le (p*q*r)
    omega

private lemma factor_three {p q r s m k b : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (pk : k.Prime) (hk : k < 49) (h₃ : 3 ∣ k+1) (split : B = k*b)
    (cop : k.Coprime b) (hm : ¬ k ∣ m) : 3 ∣ σ 1 (B*p*q*r*s*m) := by
  have c {x : ℕ} (px : x.Prime) (lk : k < x) : k.Coprime x :=
    (px.coprime_iff_not_dvd.mpr fun d => lk.not_ge (Nat.le_of_dvd pk.pos d)).symm
  have co : k.Coprime (b*p*q*r*s*m) :=
    ((((cop.mul_right (c pp (by omega))).mul_right (c pq (by omega))).mul_right
      (c pr (by omega))).mul_right (c ps (by omega))).mul_right (pk.coprime_iff_not_dvd.mpr hm)
  rw [split,show k*b*p*q*r*s*m = k*(b*p*q*r*s*m) by ring,
    isMultiplicative_sigma.map_mul_of_coprime co,sigma_prime pk]
  exact dvd_mul_of_dvd_left h₃ _

private lemma residue {p q r s m : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hm : 0 < m) (small : m ≤ 240) : 3 ∣ σ 1 (B*p*q*r*s*m) := by
  by_cases h : 41 ∣ m
  · have nr : ¬47 ∣ m := by
      intro both
      have := Nat.le_of_dvd hm ((by decide : Nat.Coprime 41 47).mul_dvd_of_dvd_of_dvd h both)
      omega
    exact factor_three pp pq pr ps hp hpq hqr hrs (by decide : Nat.Prime 47)
      (by decide) (by decide) (b := B/47) (by decide) (by decide) nr
  exact factor_three pp pq pr ps hp hpq hqr hrs (by decide : Nat.Prime 41)
    (by decide) (by decide) (b := B/41) (by decide) (by decide) h

private lemma reach {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (small : s ≤ 150000) (t : ℕ) (ht : t ≤ 120000000*p*q*r*s) (dv : 3 ∣ t) :
    Reaches (B*p*q*r*s).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  by_cases low : t ≤ 120000000
  · exact (base_interval t low (.inr dv)).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have a : Covers B.divisors 23 120000000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (120000000*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (120000000*p*q) por
  exact dilate (by positivity) ps ns (by omega) d t (by omega) ht

set_option maxHeartbeats 600000 in
private lemma no_weird {n p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (div : B*p*q*r*s ∣ n) (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have lt' : B*p*q*r < n := lt_of_lt_of_le (lt_mul_of_one_lt_right
    (by positivity) ps.one_lt) le
  obtain ⟨lp,lq,lr⟩ := limits pp pq pr hp hpq hqr (dvd_trans (dvd_mul_right _ s) div) lt' prim
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B lp) lq) lr
  have small : s ≤ 150000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  obtain ⟨m,eqm⟩ := div
  have mp : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at eqm; omega
  have ms : m ≤ 240 := by
    have h := Nat.mul_le_mul_right m (Nat.mul_le_mul bot (lr.trans hrs.le))
    rw [← eqm] at h
    clear * - h lt
    unfold B at h
    omega
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have dv : 3 ∣ t := by
    have v := residue pp pq pr ps hp hpq hqr hrs mp ms
    rw [← eqm,eq,add_comm] at v
    have d : 3 ∣ n := by
      rw [eqm]
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 3 ∣ B) _
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d 2)).mpr v
  have upper : t ≤ 120000000*p*q*r*s := by
    have ds : s^1 ∣ n := by rw [eqm,pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have a := excess_bound pos ps (by decide) ds prim
    have b : n / s^1 = B*p*q*r*m := by
      rw [eqm,pow_one,mul_right_comm _ s m,Nat.mul_div_cancel _ ps']
    rw [eq,b] at a
    have c := Nat.mul_le_mul_left (B*p*q*r) ms
    have d := Nat.mul_le_mul_left (120000000*p*q*r) (lr.trans hrs.le)
    clear * - a c d
    unfold B at a c
    ring_nf at a c d ⊢
    omega
  obtain ⟨S,hS,hs⟩ := reach pp pq pr ps hp hpq hqr hrs small t upper dv
  have sub : S ⊆ n.properDivisors := by
    intro d hd
    have d₀ := (Nat.mem_divisors.mp (hS hd)).1.trans (show B*p*q*r*s ∣ n from ⟨m,eqm⟩)
    have d₁ := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [hs] at d₁
    have strict : 120000000*p*q*r*s < B*p*q*r*s := by
      gcongr
      decide
    exact Nat.mem_properDivisors.mpr ⟨d₀,(d₁.trans upper).trans_lt (strict.trans_le le)⟩
  apply weird.2
  refine ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have add := sum_sdiff sub (f := fun i : ℕ => i)
  rw [hs] at add
  clear * - add ab
  unfold t at add
  omega

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
    ← h₁.2.2.2 rfl]
  refine no_weird pp pq pr ps hp (by omega) (by omega) (by omega) ?_
  unfold B
  simp only [mul_assoc]
  exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h₂.2.2.1)
    (Nat.mul_dvd_mul (dvd_pow_self 37 (Nat.ne_of_gt h₃.2.2.1))
    (Nat.mul_dvd_mul (dvd_pow_self 41 (Nat.ne_of_gt h₄.2.2.1))
    (Nat.mul_dvd_mul (dvd_pow_self 47 (Nat.ne_of_gt h₅.2.2.1))
    (Nat.mul_dvd_mul (dvd_pow_self p hi.ne')
    (Nat.mul_dvd_mul (dvd_pow_self q hj.ne')
    (Nat.mul_dvd_mul (dvd_pow_self r hk.ne') (dvd_pow_self s hl.ne'))))))))
