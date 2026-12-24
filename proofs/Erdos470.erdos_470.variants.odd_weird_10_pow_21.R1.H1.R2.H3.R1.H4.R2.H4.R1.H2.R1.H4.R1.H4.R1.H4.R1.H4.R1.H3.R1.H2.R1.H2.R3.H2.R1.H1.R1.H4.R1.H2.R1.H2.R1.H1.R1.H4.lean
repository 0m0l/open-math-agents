import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1

/- For the 29,31 prefix, primitive deficiency and AM-GM restrict the
extra prime powers. Excess 18 is excluded by joint divisibility of the
tail product and its divisor sum. A repeated factor affords one further
dilation of the subset-sum interval using a smaller coprime seed. -/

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
  [1,3,7,9,13,21,27,29,31,39,
   63,87,91,93,117,169,189,203,217,261,
   273,279]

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

private def B : ℕ := 27*7*169*29*31

private def more : List ℕ :=
  [351,377,403,507,609,651,783,819,837,
   899,1131,1183,1209,1521,1827,1953,2457,2639,
   2697,2821,3393,3549,3627,4563,4901,5239,5481,
   5859,6293,7917,8091,8463,10179,10647,10881,11687,
   14703,15717,18879,23751,24273,25389,31941,34307,35061,
   36673,44109,47151,56637,71253,76167,81809,102921,105183,
   110019,132327,141453,151931,169911,245427,308763,315549,330057,
   455793,736281,926289,990171,1063517,1367379,2208843,3190551,4102137,
   9571653]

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

private def tiny : List ℕ := [1,3,7,9,13,21,27,39,63,91,117,169,189,273,351,507]

private lemma small_interval : Covers (27*7*169 : ℕ).divisors 19 1000 := by
  intro t lb ub
  have chk : ∀ i ∈ List.range 1001, 19 ≤ i → (mask tiny).testBit i = true := by decide +kernel
  have sub : tiny.toFinset ⊆ (27*7*169 : ℕ).divisors := by
    have h : ∀ d ∈ tiny, d ∣ 27*7*169 := by decide
    exact fun d hd => Nat.mem_divisors.mpr ⟨h d (List.mem_toFinset.mp hd),by decide⟩
  exact (mask_sound tiny (by decide) t (chk t (List.mem_range.mpr (by omega)) lb)).mono sub

private lemma repeat_dilate {A G b p H : ℕ} (dp : A ∣ b) (dg : G ≤ H) (bp : 0 < b) (pos : 0 < p) (np : ¬ p ∣ A)
    (room : 19*p + 19 ≤ G) (init : Covers A.divisors 19 G) (cov : Covers b.divisors 19 H) :
    Covers (b*p).divisors 19 (H*p) := by
  intro t low high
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
  have ihi : i ≤ G := by
    have := Nat.mod_lt (t-19) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-19) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := init i (by unfold i; omega) ihi
  obtain ⟨V,hV,eV⟩ := cov j jlo jhi
  have disj : Disjoint U (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,_,rfl⟩ := mem_image.mp h₂
    exact np (dvd_trans (dvd_mul_right p r) (Nat.mem_divisors.mp (hU h₁)).1)
  refine ⟨U ∪ V.image (p * ·),union_subset (hU.trans ((Nat.divisors_subset_of_dvd bp.ne' dp).trans sb)) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      eU,← mul_sum,eV,eq]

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
    (eq : n = 3^3*7^a*13^2*29^b*31^c)
    (h₀ : Nat.Coprime (3^3) (7^a)) (h₁ : Nat.Coprime (3^3*7^a) (13^2))
    (h₂ : Nat.Coprime (3^3*7^a*13^2) (29^b)) (h₃ : Nat.Coprime (3^3*7^a*13^2*29^b) (31^c)) :
    σ 1 n = 40 * (∑ i ∈ range (a+1), 7^i) * 183 * (∑ i ∈ range (b+1), 29^i) *
      (∑ i ∈ range (c+1), 31^i) := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₀,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  norm_num [sum_range_succ]

private lemma sigma_1 : σ 1 (B*1) = 56217600 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 1) (n := B*1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_7 : σ 1 (B*7) = 400550400 := by
  exact (sigma_formula (a := 2) (b := 1) (c := 1) (n := B*7)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_29 : σ 1 (B*29) = 1632184320 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 1) (n := B*29)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_31 : σ 1 (B*31) = 1744502400 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 2) (n := B*31)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_841 : σ 1 (B*841) = 47335219200 := by
  exact (sigma_formula (a := 1) (b := 3) (c := 1) (n := B*841)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_899 : σ 1 (B*899) = 50648719680 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 2) (n := B*899)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_961 : σ 1 (B*961) = 54081331200 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 3) (n := B*961)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 33 ≤ p) : ¬p ∣ B := by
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
    (ps : s.Prime) (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 33 ≤ x → ¬x ∣ C)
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
    (ps : s.Prime) (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 33 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have lower := low pp pq pr ps hp hpq hqr hrs bp cp weight (by omega) eq prim
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma lower {p q r s a b f i j k l n : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 33 ≤ p)
    (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j)
    (e : n = 3^3*(7^f*(13^2*(29^a*(31^b*(p^i*(q^j*(r^k*s^l))))))))
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : 47 ≤ p := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have e' : n = B*7^x*p*(q*(29^y*31^z*p^u*q^v*r^k*s^l)) := by
    rw [e]; simp only [pow_add,pow_one]; unfold B; ring
  have d : B*p ∣ n := ⟨7^x*(q*(29^y*31^z*p^u*q^v*r^k*s^l)),by rw [e']; ring⟩
  have h := proper prim d (by
    rw [e',show B*7^x*p = B*p*7^x by ring,mul_assoc]
    exact lt_mul_of_one_lt_right (by unfold B; positivity)
      (one_lt_mul_of_le_of_lt (by exact Nat.succ_le_of_lt (by positivity))
        (one_lt_mul_of_lt_of_le pq.one_lt (by exact Nat.succ_le_of_lt (by positivity)))))
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (pp.coprime_iff_not_dvd.mpr (coprime_B pp hp)).symm,sigma_prime pp,
    show σ 1 B = 56217600 by simpa using sigma_1] at h
  clear * - h; unfold B at h; omega

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 47 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 33 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 19 H) (hl : 25000000 ≤ H)
    (lp : p ≤ 1000000) (lqq : q ≤ 57000000) (small : s ≤ 350000000) : Covers (C*p*q*r*s).divisors 19 (H*p*q*r*s) := by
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

private def BaseMultiplier (d : ℕ) :=
  d = 1 ∨ d = 7 ∨ d = 29 ∨ d = 31 ∨ d = 841 ∨ d = 899 ∨ d = 961

private lemma classify {x a b u p q r s n : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (pu : 0 < u) (eq : n = B*p*q*r*s*(7^x*29^a*31^b*u)) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    BaseMultiplier (7^x*29^a*31^b) ∧ 7^x*29^a*31^b*u ≤ 30382 := by
  let d := 7^x*29^a*31^b
  have trim {z c L : ℕ} (hz : 0 < z) (lz : z < 33)
      (weight : 2*(B*z)*c ≤ σ 1 (B*z)*(c+1)) (limit : 10^21 ≤ (B*z)*(4*c)^4*(L+1))
      (lp : 0 < L) (dv : z ∣ d) : d ≤ z*L := by
    obtain ⟨m,he⟩ := dv
    have cp {w : ℕ} (pw : w.Prime) (hw : 33 ≤ w) : ¬ w ∣ B*z := by
      rw [pw.dvd_mul]
      exact not_or.mpr ⟨coprime_B pw hw,fun h => (lz.trans_le hw).not_ge (Nat.le_of_dvd hz h)⟩
    have eq' : n = B*z*p*q*r*s*(m*u) := by
      change n = B*p*q*r*s*(d*u) at eq
      rw [eq,he]; ring
    have h := mass pp pq pr ps hp hpq hqr hrs (Nat.mul_pos (by decide) hz)
      cp weight limit lp eq' lt prim
    exact he.le.trans (Nat.mul_le_mul_left z ((Nat.le_mul_of_pos_right _ pu).trans h))
  constructor
  · have U : 7^x ≤ d := by
      exact (Nat.le_mul_of_pos_right _ (show 0 < 29^a by positivity)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have V : 29^a ≤ d := by
      exact (Nat.le_mul_of_pos_left _ (show 0 < 7^x by positivity)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have W : 31^b ≤ d := Nat.le_mul_of_pos_left _ (by positivity)
    by_cases hx : x = 0
    · have la : a < 3 := by
        by_contra! bad
        have high := (Nat.pow_le_pow_right (show 0 < 29 by decide) bad).trans V
        exact (show ¬ 29^3 ≤ 29*813 by decide) (high.trans (trim (c := 49) (by decide)
          (by decide) (by rw [sigma_29]; decide) (by decide) (by decide)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega : a ≠ 0)) _) _)))
      have lb : b < 3 := by
        by_contra! bad
        have high := (Nat.pow_le_pow_right (show 0 < 31 by decide) bad).trans W
        exact (show ¬ 31^3 ≤ 31*826 by decide) (high.trans (trim (c := 48) (by decide)
          (by decide) (by rw [sigma_31]; decide) (by decide) (by decide)
          (dvd_mul_of_dvd_right (dvd_pow_self 31 (by omega : b ≠ 0)) _)))
      have h : 29^a*31^b ≤ 31*826 := by
        by_cases hb : b = 0
        · rw [hb,pow_zero,mul_one]
          exact (Nat.pow_le_pow_right (show 0 < 29 by decide) (show a ≤ 2 by omega)).trans (by decide)
        have t := trim (z := 31) (L := 826) (c := 48) (by decide) (by decide)
          (by rw [sigma_31]; decide) (by decide) (by decide)
          (dvd_mul_of_dvd_right (dvd_pow_self 31 hb) _)
        simpa only [d,hx,pow_zero,one_mul] using t
      rw [hx,pow_zero,one_mul]
      unfold BaseMultiplier
      revert h
      interval_cases a <;> interval_cases b <;> decide
    · have t := trim (z := 7) (L := 3) (c := 274) (by decide) (by decide)
        (by rw [sigma_7]; decide) (by decide) (by decide)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 7 hx) _) _)
      have hx₁ : x = 1 := by
        by_contra bad
        exact (show ¬ 7^2 ≤ 7*3 by decide) ((Nat.pow_le_pow_right (by decide : 0 < 7)
          (show 2 ≤ x by omega)).trans (U.trans t))
      have ha : a = 0 := by
        by_contra bad
        exact (show ¬ 29^1 ≤ 7*3 by decide) ((Nat.pow_le_pow_right (by decide : 0 < 29)
          (show 1 ≤ a by omega)).trans (V.trans t))
      have hb : b = 0 := by
        by_contra bad
        exact (show ¬ 31^1 ≤ 7*3 by decide) ((Nat.pow_le_pow_right (by decide : 0 < 31)
          (show 1 ≤ b by omega)).trans (W.trans t))
      rw [hx₁,ha,hb]; unfold BaseMultiplier; decide
  · exact mass (a := 46) pp pq pr ps hp hpq hqr hrs (by decide) coprime_B
      (by rw [show σ 1 B = 56217600 by simpa using sigma_1]; decide)
      (by decide) (by decide) eq lt prim

private def trial : ℕ := 13082761331670030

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 47 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43],
        0 < (y : ℕ) ∧ y < 47 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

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

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 47 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

-- For T = 6246400*i+3516249 and σ(T) = 2*(3190551*i+1796038),
-- x² ∣ T determines i modulo x². Check all lifts of that single class.
private def good (x r : ℕ) :=
  Nat.gcd (x*x) 6246400 = 1 ∧ r < x*x ∧ x*x ∣ 6246400*r+3516249 ∧
  ∀ j ∈ List.range (5575220/(x*x)+1),
    let i := r + x*x*j
    let t := 6246400*i+3516249
    let s := 2*(3190551*i+1796038)
    i < 5575220 → ¬ 3 ∣ t → ¬ x^2+x+1 ∣ s ∧ (x^3 ∣ t → ¬ x^3+x^2+x+1 ∣ s)

private instance (x r : ℕ) : Decidable (good x r) := by unfold good; infer_instance

private def checks (a : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, rs =>
    let x := a+n
    if x.gcd trial = 1 ∧ ¬61 ∣ x then
      match rs with
      | [] => false
      | r::rs => decide (good x r) && checks a n rs
    else checks a n rs

private lemma checks_good {a n x : ℕ} {rs : List ℕ} (h : checks a n rs = true)
    (left : a ≤ x) (right : x < a+n) (prime : x.gcd trial = 1 ∧ ¬61 ∣ x) : ∃ r, good x r := by
  induction n generalizing rs with
  | zero => omega
  | succ n ih =>
    rw [checks.eq_def] at h
    dsimp only at h
    by_cases v : (a+n).gcd trial = 1 ∧ ¬61 ∣ a+n
    · rw [if_pos v] at h
      cases rs with
      | nil => contradiction
      | cons r rs =>
        change (decide (good (a+n) r) && checks a n rs) = true at h
        obtain ⟨gg,more⟩ := Bool.and_eq_true_iff.mp h
        by_cases e : x = a+n
        · exact ⟨r,e.symm ▸ of_decide_eq_true gg⟩
        · exact ih more (by omega)
    · rw [if_neg v] at h
      have ne : x ≠ a+n := fun e => v (e ▸ prime)
      exact ih h (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma band0 {x : ℕ} (l : 47 ≤ x) (u : x < 155)
    (p : x.gcd trial = 1 ∧ ¬61 ∣ x) : ∃ r, good x r := by
  have ok : checks 47 108
    [8815,3251,2751,12722,13451,15621,680,10620,7702,8859,
   2506,2918,5001,4870,6155,1924,373,2508,1773,1717,
   1717] = true := by decide +kernel
  exact checks_good ok l u p

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma band1 {x : ℕ} (l : 155 ≤ x) (u : x < 1500)
    (p : x.gcd trial = 1 ∧ ¬61 ∣ x) : ∃ r, good x r := by
  have ok : checks 155 1345
    [1340649,4853,2093518,1940479,1739545,56185,1158439,610049,1355927,926387,
   217868,1615552,1494368,1821402,592825,79708,938968,507551,1852877,1446223,
   245325,688146,515412,20474,864312,1593607,1016652,114363,1469121,898906,
   294343,642434,283278,752729,690460,267987,39077,1354569,1332635,40774,
   627025,389871,305976,1356944,661699,1251544,1035255,236526,1300115,215027,
   847520,1171018,1059976,1124843,138512,468147,304476,130897,661477,508338,
   742070,681799,539647,108209,377543,108656,453747,815189,631921,830266,
   179143,385891,962322,68443,355668,54382,443598,4472,322141,881813,
   245877,88217,517251,629531,353903,152824,411643,737940,1684,278253,
   629406,274783,406689,531926,134302,173049,565931,189432,432131,274299,
   569125,571607,421484,527022,555995,133207,410454,464748,20805,11099,
   518094,61674,446680,105798,122162,84467,328813,84944,354436,45589,
   421204,136093,373761,270951,279651,26438,157826,115,101868,358046,
   156185,303898,233069,282373,244420,220305,196802,32880,99009,94036,
   136785,102263,19333,86111,190579,152934,155631,127594,205807,137169,
   65826,106624,89628,171466,102363,93421,173996,99683,86032,126176,
   39094,79787,59748,78408,110110,69147,7254,108568,77209,83099,
   34469,21674,19318,90029,60247,18769,82582,62627,13137,39834,
   15473,70742,23977,34634,29985,2941,45806,27102,50708,2816,
   17700,715,5590,26930,3266,35859,18917,15309,14579,11825,
   14137,5726,13462] = true := by decide +kernel
  exact checks_good ok l u p

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma band2 {x : ℕ} (l : 1500 ≤ x) (u : x < 6200)
    (p : x.gcd trial = 1 ∧ ¬61 ∣ x) : ∃ r, good x r := by
  have ok : checks 1500 4700
    [10024304,27888275,5202968,10847512,16728265,2567277,11641613,23218558,516375,1610428,
   35766196,15500802,24704193,28999805,1155346,24027635,8827576,26316095,22442343,31135485,
   7146292,280624,2293711,18383264,6936558,8606245,243291,25923217,22441389,15193010,
   34033617,13386218,18190908,11864729,9694989,638471,11304011,33997218,8726344,10582316,
   11392264,9693265,22403199,14487393,32453692,20215020,8078670,9564896,31957423,16281627,
   6795300,33035351,13732733,20096191,17106767,14481659,13853449,24010240,17736836,277518,
   9900322,19331637,29130562,1818855,4511648,16636552,13755490,18025300,3399834,29212030,
   18257408,24390306,30056236,30023068,721152,4654536,10802230,26125119,15997761,22319982,
   13137219,15214923,9188136,921253,28990046,23639874,16207798,11876719,13108785,16470465,
   13956780,20033861,21884963,27754064,8266978,26497128,24746858,24363776,1158138,7021408,
   7167400,4183270,19355564,21008055,936895,3816474,24627562,12873041,26939449,14644827,
   8521770,4271946,7356573,4827579,23058422,23272553,11822934,26780149,9393734,12361072,
   16672539,17451697,27055441,19933668,25561944,10172444,1876133,19023253,10357748,4515065,
   12817275,9411451,2570495,630424,10144565,20687289,23758606,18018864,26495619,22377779,
   5856003,13324523,15574813,25721104,17715030,18822429,2316536,1553151,13957448,19875985,
   7694086,12922961,9606278,864452,12607914,19891470,18681021,5882226,19243177,22075749,
   3200242,1084167,2899106,19364055,8843438,459587,23267977,5870920,10814701,9514915,
   18593274,501499,13472484,14462615,8999370,8912355,22279714,22635235,5245660,13684480,
   16861308,13658046,978889,16845342,21749910,6563280,10158115,9444524,7808483,21475998,
   4382353,14533125,16854716,4096875,60865,128098,6286322,10510075,12804591,15424729,
   117351,9906251,17138074,12084022,15350395,7423524,20119070,4262517,20881448,20799445,
   12929198,6992093,15929974,17511222,17078704,6027400,6999572,7763369,5105847,6862699,
   5149289,11227855,10729828,14684750,14427696,7822812,2939247,10739589,18887392,3468359,
   19736152,10582224,6764726,18770795,15245282,13019148,2963208,15128848,14664307,19398454,
   5874136,17344483,1106089,3035877,17336706,5454745,10294050,10224937,16315526,3141716,
   707028,9226423,12007059,7552603,1886098,11410063,16510539,8373397,13401410,6439454,
   4259817,6827503,1203690,4254337,5233665,11269420,16003012,15756105,7203962,355651,
   7854712,3765993,13488935,8123545,4591175,16064916,1323133,10249515,777333,12975479,
   4572855,7163004,7523955,3714434,8349589,7760070,12976441,10360537,12028794,1943114,
   12956769,4310466,3473706,12378590,3184606,4789045,6541435,3580241,11189689,4184000,
   14118379,9981508,11126755,6002410,5593043,3659837,11226596,3697374,11015323,10189357,
   1219741,6791070,4936002,716234,10198728,6524877,14293076,9481528,1763039,14202006,
   13213684,9470392,8468021,9185838,10771845,7007363,3823804,6454635,10797352,3535522,
   3140682,10578409,9074795,3707773,13466417,1453708,12672020,6556873,7213812,3441654,
   8073693,1506761,10525565,10051123,7592837,252283,1760028,10234883,8664179,4047208,
   10408169,5076668,2910278,7198375,675468,11480667,5499466,11596930,2401465,11988615,
   2299124,11498594,971476,8629385,12059957,7871488,2185724,6017151,4042384,4335781,
   8961024,176678,6577910,8831013,9832236,5126355,9389869,2385439,8220536,9119972,
   6460650,4617982,7170494,1512673,4752363,4235481,8875160,1563215,5881802,3021196,
   10213555,4598489,3610254,329407,1526063,3380335,8603639,2382085,3577461,3992976,
   4181337,7197346,2486167,5000305,4848479,2789114,2912818,7665387,2606128,2272591,
   816327,7760964,6610254,846954,5837474,1114829,1280477,1665894,6432036,3889547,
   576690,8593634,8791329,944075,7653558,8625150,8971897,7826768,1728458,1598795,
   463062,82032,6401915,7743679,8396426,7569949,5741443,2888131,5817313,3036172,
   3778646,4127484,4654416,1146975,5627608,6542159,1677553,5945561,5176861,3943209,
   2711973,2307983,3599320,7659235,1791007,4889661,1599620,2741988,5549327,2490031,
   4703878,7007132,7356269,2606605,4046366,971741,1681170,97895,4726223,5294504,
   2665897,5956571,7044023,7060013,2346059,6711781,3657287,2088572,1031558,4514014,
   5875228,5013389,3488205,1589763,2120980,3975631,5061958,5315375,4442052,1524240,
   1179865,1717,2361409,4685371,955083,1133877,2758434,2846770,2878514,4619635,
   854848,1618476,2760632,1602680,1241138,4726338,1608436,5363462,3615663,4305331,
   5135250,1526806,1187694,3092430,187727,443380,2342192,1893739,2536670,2094124,
   2584162,5052949,323263,3062511,86674,2911475,1991451,218484,1619132,852022,
   3456593,4842621,994013,78968,4652403,1165650,3509477,1836758,4042509,4351128,
   1938395,3849005,3665113,385993,467920,2824677,507519,2873273,3203312,21885,
   1043554,3573514,2479627,2958727,2146455,758770,2638379,2849766,1387580,3411572,
   3525895,139122,2770279,1250589,2644163,1919114,1446404,538835,3106382,2426199,
   2279425,1665664,1986543,879436,2986444,924904,851175,2833571,360250,580710,
   2006334,3230644,263756,203021,239022,1441098,768333,366986,975134,2492901,
   2195078,2706988,2507630,807848,1874760,1045240,2141060,573580,694473,518243,
   508919,374234,667749,126657,1082726,1111583,2325752,1911452,1157941,1936880,
   179902,112515,1877538,1688007,1074669,1152451,499074,2083014,2204596,1554007,
   413526] = true := by decide +kernel
  exact checks_good ok l u p

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma band3 {x : ℕ} (l : 6200 ≤ x) (u : x < 12000)
    (p : x.gcd trial = 1 ∧ ¬61 ∣ x) : ∃ r, good x r := by
  have ok : checks 6200 5800
    [63391677,101028926,87936754,120213476,11494889,61954996,10703694,97666603,68740752,98431960,
   76483369,2365749,131399611,33388306,69751079,79579881,110693982,23420154,65047214,57224887,
   99972399,35070610,137679490,70441252,114875223,13240772,80370795,120344895,105632502,89891233,
   67916176,37362534,39844071,13586088,13537950,41537398,121686932,120497449,30519700,7636249,
   55176910,22977490,125648227,97111853,70227455,55440024,16521914,102579293,27213636,82252781,
   16919605,9819352,7454594,20951777,7735545,115279729,55532861,14856609,38325959,1328390,
   100941357,32216801,68928541,130206970,35819060,103024925,51025369,69941008,6437459,110961960,
   92625767,102953422,85412620,115321484,88737452,70575857,43225385,34743415,54218614,91209647,
   115810027,62202962,17567467,96324524,14388596,90422995,83399579,48803637,69287484,97642283,
   78977885,124924987,23092139,81480829,124950855,40927167,99832729,52416433,97521468,79365092,
   89187098,110348546,28923590,41913784,65846468,17963096,117418662,66213495,35738014,119100167,
   2187119,113627190,16653337,117309220,115094684,51359653,52471961,15566981,78829591,22001572,
   7159178,8836160,108319000,119334539,120186841,18776103,49653435,101087644,109445153,53085301,
   107035461,119691264,113822211,65890765,89267594,97347795,32457412,37214997,67430223,108287428,
   112214652,15645104,60420076,60931545,71094529,54564227,51868414,19092540,16982546,41489963,
   108110548,11153797,21760231,58154919,55329786,53911424,17415257,90018233,116240204,71466094,
   63876430,30437271,28034854,14910535,97692265,94887312,13296212,38179864,16999765,29281450,
   115142718,62975323,63295006,32887857,110570412,107825826,68664288,35269253,30286473,28358650,
   19437298,104840835,90047877,87851548,90961069,109732575,56873014,92171506,72043969,82418076,
   35620166,48312786,70617288,2334356,48722720,44161936,96874522,21374788,59903642,70692899,
   12872201,84594680,57223791,23867671,26389359,410270,3671322,32971042,106521475,81617169,
   15189182,80012480,92531192,96482440,82660958,53460719,51459320,61647149,65887786,49179811,
   97988244,69931100,105055624,40959597,106172730,12825045,14567515,100356423,101435791,95251560,
   47419612,90795520,38705146,80885718,92875723,61140724,50624024,47078285,48230148,51740641,
   67195806,64587109,19569110,23146942,3889087,85211595,100729047,81582998,25971484,42011775,
   19772789,43442296,67722856,14602278,36719175,26324324,40220979,21168143,35321885,63499360,
   67924335,99252801,11909021,99271813,99914386,100517706,66304405,91120264,14188035,66594086,
   57273571,96605664,2260477,51064402,78897383,73999184,48718958,29269885,38424990,61931253,
   68218338,54363327,37531323,86598935,56937042,9115732,38774988,85574576,18283237,56323466,
   24482484,7973319,50800006,40225797,74001868,29782188,34587311,63270420,18300190,19473316,
   95504268,60220651,21841238,87933672,36594333,61161462,70887389,33089791,9523213,70742740,
   47723520,66596424,39922596,39419897,80518966,6663362,85777469,74108323,76593223,86715606,
   46219826,70238453,20232837,2868332,2242754,18816578,78442984,85607079,18754601,987629,
   80000872,72064962,42936785,17800659,43428986,87936022,63123859,42567356,80957134,58279841,
   38271533,81549978,34414226,19729251,9595383,31181499,88361141,3226732,85677176,30278370,
   65212154,59547586,26195555,52166414,25469556,71635864,4788051,50425461,70905018,51413552,
   3511818,57902345,64940506,2130636,13372274,66598066,29841545,75103478,6303479,837179,
   71511233,23434112,45479071,56964766,62015497,59540797,81657402,41751291,7277601,45229087,
   41528547,36691360,81801544,44177546,718668,31033151,40010704,21747224,36668575,76420562,
   45574514,23681112,74035153,34055213,11420896,40512583,44924804,79245595,11344547,10147257,
   56728837,68078468,55880425,13883131,65154143,24669968,68757552,7072286,60063888,11750252,
   9343412,5857442,57596776,69903099,39174346,42701687,48880601,10096696,4947922,53859741,
   7163416,60838184,429995,21069530,40723648,4774224,21538845,14248660,58947154,14432816,
   58845674,12081905,29799589,68941031,30420771,7605236,17963589,47977157,16448059,23893327,
   76973754,42762377,65626746,28530042,55289032,12466919,22774039,42058959,39574086,70206761,
   54924924,32008166,48115219,46396902,52689386,69132184,21763040,6389473,15713782,40908525,
   55696015,44724959,51801212,44482232,35126715,72117149,44486374,21230267,58702760,2533567,
   17830473,9921988,67218550,44392434,33844255,23200133,47546823,72176422,30911163,48119455,
   58115814,24310060,43644566,39131943,6863525,71509222,64092825,67327822,65904939,24923935,
   49574350,53712439,45712531,7754823,48396489,53132657,9341376,10958380,41961138,53781579,
   42417119,25038351,56485878,52072150,23665542,43021930,12796901,30969382,4126036,34241765,
   13651262,6649016,39399732,46135077,44359652,17256629,12023814,22967894,60104989,51717404,
   25649360,19439677,34688318,64744377,52368654,32342366,18456368,36032005,59907273,35328045,
   28391009,12756924,24036255,48367058,57917737,22376671,60831744,38995935,13360857,23413147,
   36318029,43340749,5977633,48454335,47335363,59732986,34619279,44874660,48574945,10434594,
   35879423,60245407,32540798,4050829,18710462,59632778,3411808,1222070,6951718,60955751,
   48688125,55958248,21760231,37563578,39519568,13410708,20500101,55824382,14712097,432472,
   26669011,58061853,24606325,9415091,15967608,4680438,56072237,56762599,44646650,17224766,
   39928213,45586136,55186066,10746496,50681223,29263515,29815922,30017341,11175457,36005310,
   25135337,20335159,25284718,41440154,51177620,40623174,58295754,15584155,51157104,17625634,
   24791715,34228763,2519625,951236,21559903,40461552,31485398,27888176,35841824,41707953,
   11831463,37853793,38536216,44351974,52443196,40142388,51123021,23341006,48643048,30289413,
   33983295,16073553,50793903,40490388,19221830,38653963,46425104,34972558,32684454,23983515,
   2127568,47451648,41194201,54413805,12386520,30878868,4504544,21238469,18243965,29894649,
   23583437,11453973,41850755,8166899,32269222,28049780,25013383,42460173,12569183,30589378,
   30086445,29852011,16611098,32807841,31818758,8541745,28729457,12142046,16521381,13481512,
   31928469,14079886,6098570,45648371,2110907,11147467,4097431,8852653,22020750,3049586,
   44835581,47019691,33531887,41255709,17194131,1438951,17525095,43736842,7127923,3904215,
   34986872,9416475,17148693,30574936,9726688,29077832,26822762,7452046,29734240,10268941,
   13594925,16441880,40990172,26836094,16806995,14495640,19221974,20844935,32235095,21353881,
   20335767,43961467,45442728,11546587,38728747,15429441,38931938,33884560,10529131,15010291,
   46379536,44826835,37293236,9186982,17291886,38711781,13069987,9814265,15743706,21962037,
   35940921,21822029,26657447,31262830,27016539,16183519,26058161,2657236,10144507,12006792,
   27620027,38385033,32749348,1619598,36229926,26785863,41671938,25419838,31865149,13469875,
   19777186,42764960,29496274,23041686,39204481,6830941,31942649,16348317,4717622,29314440,
   3521884,10238933,12282490,31510650,14359303,7780897,25221135,5711705,13732861,426455,
   31559565,28537104,13991863,31952626,8319487,28201720,21450777,10583069,5346758,6817837,
   11188186,14170104,2229622,26109598,24227419,27149675,5526120,10213308,23324572,36824374,
   22274846,4256980,5802674,25248575,22167903,34305186,28111457,21225555,28426298,27998934,
   11677753,11261998,20032991] = true := by decide +kernel
  exact checks_good ok l u p

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma band4 {x : ℕ} (l : 12000 ≤ x) (u : x < 18000)
    (p : x.gcd trial = 1 ∧ ¬61 ∣ x) : ∃ r, good x r := by
  have ok : checks 12000 6000
    [19187521,47937342,136989624,54504373,109562994,59375261,23126864,305891115,219942934,220201117,
   250210336,189749411,79966076,290203107,121061699,40185824,192047040,245981387,141299811,284499334,
   46698533,27774900,255819329,185561309,310886694,69304041,47569006,135707214,156991311,229481278,
   111351184,186106101,71237215,218316800,35971550,82881724,121804171,273368239,269396424,809741,
   138709632,149099183,32530385,260308387,294271269,289081741,76634770,88531573,277347934,51145874,
   55369834,254414279,78726933,151979010,74942920,74970296,173913931,135844330,164593423,176651421,
   34938535,225201652,84162166,190190424,203440044,279301050,221283744,71595358,93923297,241389193,
   224422708,13973556,272138168,214046636,262698658,67400172,222366957,170904716,277749404,104920045,
   273135046,34478156,151584921,45807815,291075899,278563451,39742139,250036815,131688,178718044,
   243963954,103859460,15819743,14104778,176030331,242862792,32812156,292163543,37054705,77652378,
   256055938,141952123,104626709,17401827,47148404,90023163,74664567,195799221,170809913,115362747,
   189691002,39421294,227000234,225568118,239878115,245730263,195610703,58206402,153076031,110435375,
   265338191,241406736,72900555,42793422,151553331,39750873,165169263,251159661,183146447,269191890,
   108210289,275664320,185007393,34516205,167984334,223885340,15656935,141907865,157799242,29688024,
   130028614,185493738,94035036,92049033,21407592,62492253,219946537,97300282,65919126,22757884,
   244817911,285517999,204292129,111061018,214226864,100120224,34288778,163136898,270425215,185470405,
   218067753,215235648,219358935,103828589,227664471,110527440,107754241,268512040,73262424,144957972,
   135619089,122101459,60065179,103667929,221099397,91564802,79464731,235448158,50789563,229655905,
   41876239,221606139,261566465,165741392,138150428,9998013,193152423,10241407,163699805,59654321,
   64617739,161305777,18753935,229357769,250469011,173122346,247933145,30574397,168976648,261856968,
   206885797,93127500,83655768,2488236,72029112,17847380,48199115,264428637,207291872,24230113,
   57514661,21526616,235064324,188367590,39966597,253872787,24713103,97688008,208845590,13929851,
   260937798,39790225,83589405,23867594,243723210,148418713,9084572,30914326,241788552,109563567,
   203023721,256299653,261321999,174450605,130589069,194312568,141361833,79567636,12955743,83554854,
   219455029,256402600,191477380,130454317,158300797,38466867,192699238,137176728,208897013,66726286,
   89590195,10193499,46021233,245321869,73730430,11741086,179386230,118926410,69324205,75286659,
   118970500,98849062,161877891,107048721,160771983,151267690,75789190,6986052,82321563,31433769,
   205101155,228992540,240217411,72113804,134125520,132321825,50906984,202474138,146050133,91204915,
   105438241,175635362,182526243,66691900,177787875,7059492,133962378,63404033,99059753,136858560,
   244384957,224427669,132871052,68911649,26338146,36124247,132955681,14899213,109354786,110540999,
   54311432,72725079,89397655,74498287,130340110,103980528,188435062,30145772,196797997,208217977,
   202432472,156185561,228294203,82037836,128906532,127259957,82793020,204496215,45212814,203897178,
   121331083,191330993,35824464,41943616,74688756,39739277,220872717,235908466,164476584,68509137,
   58843513,81431041,170290407,57031138,235735111,154152614,218996941,88215923,14373445,154345812,
   141769645,155277619,201653188,226632278,188861911,127751079,62529139,72592445,181134860,12310725,
   79506168,150509706,195587473,183128731,156795163,66978244,108058057,39819719,233278451,84672015,
   13973058,101550594,126370138,52755966,23351549,38910099,149882202,158217313,9821247,189538819,
   164042150,201157259,124444161,56388328,131133427,138415177,211300514,33708507,228775756,33689310,
   33165007,83232465,111857357,220459811,95027344,66590411,23150555,131631404,228600344,198858533,
   215018516,159569844,103304153,143356315,48167628,116373134,8878163,149274258,71284379,24682229,
   192072955,40993963,182159413,121384423,128614442,198412986,108464204,180299956,224334170,135024160,
   183916335,222690473,42702892,133118401,101102306,58398018,81080189,29656576,116541328,214758253,
   30455466,192616327,136108988,58564844,124000736,24979566,203204366,162279275,149641545,8962427,
   32181007,24741004,155891058,202815288,128290617,45187855,92577728,158713652,35621136,28724460,
   60102979,191644817,113976726,7500614,216537378,170147605,78873506,210071890,101750541,151589327,
   92290550,4168284,184700944,75291497,37435913,60918958,124197200,30985350,167749169,20340064,
   138784351,152956993,115438138,183704699,11664596,101571781,153767711,184618537,129837709,89494296,
   202525845,72341633,204690273,16204448,47121896,68751052,12785595,57553615,186924076,30952784,
   200852459,158851595,45446011,104164164,184666450,28064438,175812094,4123921,109383090,119543815,
   115805181,197428767,31306661,133379572,191472997,158092743,8655313,200832952,57916355,206023964,
   83516583,171494921,24842863,170449083,80161952,120815683,197914097,15493352,190031046,50757455,
   160129581,203719353,78441860,145009528,96270681,54507292,147404396,82605790,23050667,61226174,
   160297191,153429297,100181535,147459976,38985176,122172530,2194803,15736379,151222929,147763558,
   117059005,34968271,102961580,7193485,199121450,150863607,74578265,174192128,74356731,183205147,
   188640644,5064474,166868758,107479218,54812739,49031963,157518874,194271439,179050458,186447081,
   179290782,188664324,108586983,26527491,100754688,91702674,92679158,60378863,76515571,188308411,
   58716846,43956949,56197344,94520027,2832236,89637203,73802432,70330065,126021864,68593715,
   120826127,64238089,92861796,49433445,141708637,183370093,83124138,109755065,116939118,106822763,
   150781701,97542733,40848699,53091854,73892767,177700311,81487497,135699875,170801240,81049896,
   142090967,44513956,36761298,20097161,140799938,163782463,96974381,46550408,113266978,144642823,
   164912458,31611879,132515875,112275504,158386978,96774849,136027419,145668030,54333340,80170544,
   34562915,169111269,2789809,150146353,160054878,13006153,88194370,38329350,117786103,75066824,
   115450600,65186979,100646497,6225733,78699142,117107332,168267877,17060097,140736411,91838462,
   99028288,85816302,34643534,172530318,168328026,120182643,152465518,13152978,77826490,42464139,
   33663238,25088735,67880015,46122494,23426708,35561621,148524814,117027534,89968369,101726167,
   131632828,20116667,165949451,22549476,50865742,161732519,68688155,16153959,127382393,146739611,
   3273306,110870995,75103521,129930679,172703316,80390235,152714439,53721140,99288804,70315710,
   67357516,98320479,7360607,12787562,30353915,36654044,134150165,123231659,106402767,149862479,
   48477235,4273677,88255493,77751615,122163967,97032397,132476982,144037619,142731172,105364390,
   67622350,45366947,150156370,90158989,109991434,135334443,2351639,3231311,164126828,78570716,
   127868380,52258957,9488108,2308803,131543109,120595008,88181270,34671783,159342279,22514951,
   149403213,105750626,164049636,69445484,156486058,27596211,145430902,139038417,109150813,28434874,
   43577231,29721543,118608642,116962859,56809961,152679929,103067967,8220094,131011662,19679489,
   158945317,154554678,87134058,161395495,153883827,46754714,112524207,137197202,21675961,31722931,
   25152781,173123,85337596,97229930,15439680,34160814,98561071,146626462,21987016,109933763,
   32241800,156994569,94980501,118545747,998004,129314944,90697184,22290428,77327006,128172450,
   17353097,87237721,94168424,36622544,120838732,22399290,74115402,108330186,111061375,70823800,
   137219312,51257243,25431003,49346310,73428025,17106407,131466579,141106836,111404914,41594538,
   83871031,64675536,34239563,104414554,12900068,97988064,61877521,125857263,135410144,151197038,
   13693013,11760929,102789691,101847488,60109257,50783204,148883162,16141337,43828777,147515190,
   28651878,112379857,42488282,78121569,42365711,146399559,28869320,38057485,37134396,121429774,
   22306816,60315248,40860982,119498260,14161886,33005636,23061535,18982352,133062947,75899192,
   91681936,91909774,49020871,141176698,106440395,85406459,17000287,134167478,49809326,116690892,
   6201180,138166176,96553656] = true := by decide +kernel
  exact checks_good ok l u p

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma band5 {x : ℕ} (l : 18000 ≤ x) (u : x < 24000)
    (p : x.gcd trial = 1 ∧ ¬61 ∣ x) : ∃ r, good x r := by
  have ok : checks 18000 6000
    [539309,157131752,223411019,322632053,165719695,407298967,178393842,455746415,473945111,47431156,
   415266144,379464180,197391697,300398637,528249978,472091412,468741644,78126885,518087331,346214013,
   404543636,117986240,83372276,437229,129796140,400858810,77883548,348381984,430104561,53957853,
   70507006,31907882,182558197,214283100,473330336,234845494,213287747,412649175,179414545,281874777,
   215799915,408170557,105607461,358136680,379305049,203536733,191485399,66610708,503996005,443610888,
   449257844,390205863,136455976,138142950,311202602,207536135,155655362,499330675,363314064,460793610,
   260526862,421915111,172281605,101917717,82747311,406370842,479643786,297065827,182874056,508303600,
   424129949,482349473,69370211,31178808,205443307,53613045,485493528,77169307,178802934,409298621,
   345873933,137373491,250910597,282158014,324271057,293623509,516338280,213144995,37660716,262984163,
   284408262,215006632,471689706,161986839,34387869,363086306,304739191,532459034,339832118,313904970,
   515198755,335752306,315972082,514995243,488895009,443285778,198332816,433824413,79412398,509697605,
   57042355,453844521,30186990,531183483,129609887,269434327,181719111,252793910,78471449,207066174,
   298759193,20690123,123588987,201663791,426978273,79227502,174113659,458237582,196919420,141604543,
   105137971,141758926,334038924,16733344,394361323,39018592,267947926,179675454,518511961,77961861,
   15420989,320205590,86176739,297952601,130340424,225284147,407202398,34258294,342823313,282791803,
   509641658,369686746,90810487,349596502,357981469,516472544,67449739,362898115,345400206,343246939,
   263083833,373105871,152584435,326786862,461790081,358693353,134148017,261162262,24656696,404391902,
   481142441,227027941,11122235,256239245,84591172,268362475,464256628,424753560,438761726,96979834,
   70219115,384388023,132741556,253845948,194706787,85872893,67609204,168242734,141007409,391408783,
   291909927,377088144,248728660,174842510,70096100,204290326,136913277,263238474,258618287,85085221,
   416944768,8375210,336950855,335469959,212552745,5314012,241356868,115620640,127237908,264322048,
   354816199,35700103,138160074,444021587,489257684,259495045,355842300,176115151,302572799,382995758,
   152757211,439016594,33446728,102028365,216229756,355625075,265675678,209717408,254982146,144612956,
   58958641,443443994,296869342,320552029,454973282,436939695,474573840,341878571,365802159,168747497,
   122339786,29408154,158870893,424059393,339988919,276206919,186919364,221123939,21286585,138098568,
   370341158,5352862,226608858,195705192,485827069,84525922,184958286,249513712,249907145,356976271,
   452129240,48603025,334012405,199258196,433175682,245932835,37603477,202135509,477459593,271417895,
   301436794,401657975,248858494,116341903,157872043,259356935,459967218,1461518,389779127,308006533,
   56655550,411751858,24349288,25947251,162114595,104592950,289515042,323863328,357435589,478180729,
   332088964,64274188,157481663,135663578,92167002,434445268,92717173,88654216,117272491,476142867,
   251119902,383670792,117202078,265920270,247292230,379916248,310659075,351480174,221381138,443294171,
   244564488,36621904,7716965,224039745,151481683,100548135,87302311,94296586,377044707,327190419,
   165436589,187069280,44425114,276837920,159826631,320469291,303070452,295895058,454864632,17786202,
   80332818,395432102,270775120,126791463,399033820,351111582,50037411,4858230,171078550,97992268,
   214928488,439083710,329522820,401387932,309448266,338231919,293284150,458083927,281825502,7726311,
   67674967,278324641,331297360,337409836,402335581,51452503,249037573,140662001,9705516,228338596,
   350041912,18829797,248116190,404510329,52748646,424673902,449868883,50042051,454117988,300998905,
   134042999,378922127,164175577,68850315,273021556,338068767,61760235,236156588,35547763,143065397,
   167849760,363009696,415913210,344757150,207661937,324605933,112760595,277456051,241209637,338737959,
   175813836,354552556,194123672,303111789,346190691,382309989,215987644,386364925,228259650,327572667,
   141302490,26141734,150949119,207496947,153862524,399482241,65587739,235156394,365534564,281367370,
   110376062,138681980,218997011,126925061,250047661,400946846,304027275,108926593,122771127,118238409,
   9240419,240206802,96749705,159980631,107988064,99043346,361173981,368695737,147790565,9817476,
   384308164,313937713,9115398,177977941,46488361,205923596,321760780,198822314,225867885,363213177,
   27407562,424527238,277459345,179638778,384230759,234993038,74003508,103090159,95870111,39629346,
   30399825,245469876,129290052,327419320,54881221,323335235,219309557,315609135,200865719,382204220,
   165680193,306740818,2978185,300524879,199724899,289616553,385208909,120511409,425245346,2495896,
   123851535,217986098,118478508,293231004,248543291,77687421,314880972,230897860,183888462,391186110,
   250502175,335511001,244880509,394097817,273894560,254935843,349022161,216359553,92108360,260983217,
   136372993,384988251,300441704,384589530,208155537,376673821,37892961,179545589,405070529,284125908,
   326487386,6175380,36124278,193736020,333361928,242077731,216685674,66496840,135248155,316141057,
   25661960,265055240,198843314,368509306,303989198,41288788,339105527,288662043,37351049,191373938,
   365480707,245526892,280669954,172212667,69099669,61037912,206368706,246171330,260632757,277877652,
   105012936,320589235,93812277,311149802,94640955,184949922,82452101,104400859,41943412,182066027,
   337941226,231749676,211623388,305651406,379908338,3220058,265885898,398490435,352079820,109334622,
   70304511,332208102,392351425,271639302,308434913,251637106,177864135,219143081,172614032,6254889,
   63528339,109992673,60472567,248772431,12594475,46779241,380575721,53490123,76789926,22123481,
   366272953,23679580,79226418,186366012,366902330,188537388,113388176,166107507,368893786,58740283,
   302938627,256133897,338447968,343578376,13035794,160375809,25445947,17643221,341820316,97455051,
   77723516,349001655,20127916,81002724,152935122,194680777,180241202,113646322,207205158,127900777,
   114503093,237777010,255190738,378556011,1135273,125302326,149895540,103599168,257458458,237652170,
   151628387,211499274,269104076,145872066,144673616,218033238,48133608,14700845,289640242,207343635,
   212090781,2200683,349698854,84119722,79832468,245957250,29986685,216562619,240396152,45404296,
   244711696,76879557,154203159,97330247,282516828,329066459,220314675,355090365,281721250,365886348,
   237809357,351814922,365856566,351518618,16108346,318086197,234048327,100514677,322485857,48578551,
   202423633,332905974,76076194,361035110,90080030,87536271,284675638,242559671,221291085,139539013,
   324085719,370720274,99663046,92300127,347938214,104558190,320633687,188428015,279424567,261963090,
   252267136,30636353,369097725,170083672,111514023,53512975,297970777,266062809,191632764,238124442,
   190988528,206950691,28896103,282810347,72491321,31258548,197387117,130601220,354872762,88883285,
   129159203,263924527,271822559,159263002,178472431,349904918,339994388,226910192,179853069,171905648,
   106693155,39094022,179232301,18357166,65743838,271068079,35873051,26923041,103022932,263250854,
   36257484,106489763,211961896,329167504,12445054,178497413,8880857,47871661,5141831,352981719,
   14766822,193161095,168826704,299690432,24359822,253604464,188732355,132090821,88911435,180271119,
   318600317,166099603,196327613,308117331,147356923,2980797,192264975,37620100,158708624,170228915,
   96524575,235334778,130792191,288801021,270866639,243440345,95684164,59806205,65487522,115890966,
   68324348,39064975,8445522,135323510,167933874,127615800,126719494,36792285,244299599,319701920,
   161074973,260460597,242659170,148100517,228754115,144804116,236620641,149555438,100238168,162884725,
   293033401,323787109,196121577,78370892,317362695,142116414,69171433,249951701,204879285,41246562,
   305372044,56084919,32930403,227005434,138539709,120589194,112746346,63197150,210000060,276599985,
   334085367,126634951,282993008,243920784,166306936,221900079,213283399,280883710,202829888,49222331,
   12407343,16894343,11124277,284531786,9144747,8517609,52532511,109445778,130272171,33871729,
   89130524,46477211,270918914,190457392,71789418,41475939,82398103,21200914,126420888,297045335,
   285673716,312737423,148776597,207919838,305355093,190970536,89414721,183604578,308184917,57675854,
   115910410,191598276,253808710,138985300,153518820,101520492,220942110,275386592,25162227] = true := by decide +kernel
  exact checks_good ok l u p

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma band6 {x : ℕ} (l : 24000 ≤ x) (u : x < 30383)
    (p : x.gcd trial = 1 ∧ ¬61 ∣ x) : ∃ r, good x r := by
  have ok : checks 24000 6383
    [317410090,846022562,696046487,807969664,307270777,914668017,169239289,406557751,703061162,353603367,
   538870269,330700618,791946721,508359542,119249385,169525829,858942503,245538264,667489418,188292776,
   96788835,318729491,211748062,237074848,219813241,893141033,138579058,581646238,14914504,297368114,
   321809536,560714096,686917386,567603730,512937528,760052821,534416251,875437603,500449179,905235389,
   357863033,255570956,433618328,597289753,231729177,124800996,243871402,205653491,6165085,764294414,
   777521414,768796575,832125820,764887597,858252222,524937592,284840326,109972651,630892490,440886457,
   856070809,259382115,778225683,657822494,514836708,308273172,472202796,798570388,698130993,798723983,
   740541492,355284313,623122831,145995208,732057038,414475285,764816351,257501720,706027001,552429468,
   849563239,778900541,365580204,429893972,567212782,750828051,230948747,257112891,144059786,398955218,
   658700409,433240081,533140151,650237090,360092132,668788898,816844987,724420276,632553238,767934059,
   529452699,469722247,484712566,733436212,865044667,436829157,467370968,617917880,834852661,632987795,
   633331782,225316428,749639298,83922043,102080291,671438278,103398800,548235530,395910604,608223274,
   289924054,546597262,589231102,473386005,88435045,475591615,184136598,314927843,42716593,714145240,
   100380927,648223086,415826070,395432991,809265233,386111408,772613084,124732979,391329562,604647486,
   564718790,672587940,335199987,469657619,268260717,696498602,330286162,426853160,415149788,374297904,
   641060915,367308578,312339571,31676085,134713027,268932355,629831915,820927047,481808190,444032383,
   555904234,119982613,14978393,21898582,809273861,74584689,581469073,498727340,163990678,201478451,
   634347959,821743932,532225472,460583783,260965261,85854502,808643036,748299099,735359925,529351521,
   539848462,525388516,682822891,314462699,537716593,693348268,161113046,654992498,697522569,179843034,
   245657446,22904384,106018995,140351797,434611209,784389427,20423866,725272420,297046588,104900042,
   681745657,756432627,529472318,174216930,182897858,830834853,389567689,481632125,620615736,219764829,
   148912612,278413371,289062030,59701833,417320055,768933438,585861720,80371526,335937601,138511046,
   806052315,204631442,258997924,124412536,638623755,277996704,726242363,194713803,725866292,193211197,
   378282052,703615519,568643679,26795701,477620421,328013076,404579178,27500,798936584,389387173,
   449438402,558885526,363585029,687659989,727557243,684016124,375259673,682339425,386200651,73053583,
   48409685,773046030,117824056,91619847,349873424,784034822,336557878,167493630,503247288,115037829,
   26455369,200508350,76002362,475850064,632353782,405062665,61710375,618185730,549978514,527313787,
   650292742,502241021,751724323,16209219,750745489,469399110,152812613,494872302,773520274,604293692,
   629857750,431190693,334269612,582061365,792240516,525298643,793002223,271840497,221692597,319688454,
   188973574,370215310,409533442,476564151,608019239,623293355,133599443,668259786,208409822,332034699,
   300632369,743105695,311745461,257985338,221518898,665213779,577401554,753290872,623573138,671347364,
   289349791,732475656,734678583,13938173,194997668,243436367,686044430,232281434,278240813,483416190,
   390586222,623152021,343659438,565116182,259000358,44128393,17263699,627735899,327831172,69620241,
   308362930,632471076,30860531,522439074,218933870,224713585,368267798,201842420,658218010,273729068,
   98803403,550212700,260548345,757247452,605889389,126647501,397934389,101010499,145953421,665975455,
   81472486,553700046,494040103,765922274,746096293,758033409,503435070,202676806,761185830,265109647,
   60725924,436621867,758309467,755508277,758533483,650952029,283877089,115012571,343825388,435084822,
   84102844,451186106,338022208,401515962,488977689,126996033,402704866,27680975,636218979,209825970,
   586240533,596746973,648053725,661810255,474580010,144419982,383649870,497925057,211775765,364097933,
   36009564,572507667,169873693,678462597,268053030,649817302,355931693,525446051,21820930,131341138,
   563229808,344205029,380602150,721403489,244888153,746621346,602282417,73898392,624936444,469421101,
   7524450,32665308,539954756,589693099,139471249,101245931,13353562,131677014,416878428,656936178,
   388341105,708323808,667029269,705179302,246260970,427374586,62522391,442756375,281907851,305608953,
   482210765,157559708,328717361,509180362,741413420,296943949,74330417,691442030,31512301,369766499,
   422182838,553257989,458669842,176838653,271045739,620661629,692446386,411775007,143352572,670264772,
   610874159,99407103,112975877,243284958,453405797,554562507,244100136,153794207,106853407,363519158,
   347870766,395306508,396594352,142629070,514817805,189449770,191382452,266677839,77660075,148812475,
   9114713,639431241,417226644,404647137,141663210,715806477,560192257,458460201,610411877,394635471,
   323158719,368138174,359162218,28447265,646933999,190253659,690576473,96358893,419049399,86535510,
   524738270,531540222,314887937,591030712,666945238,421471045,658684387,43175005,122933378,698094870,
   12263953,602632802,630214829,679674328,78246706,249045443,667211439,47544924,528464436,237807871,
   152043484,644506618,625657255,230572809,315923686,112662620,34541477,125545713,211645384,683658900,
   142783187,487754378,83983021,566422375,665783649,11832850,690091989,257230036,281357426,498040237,
   420221030,606992609,256399539,202197398,8446028,183472922,73296465,547285556,417581508,24281748,
   201316928,65598906,236266727,534564542,570107064,304505646,144632529,244460560,661019364,188728636,
   41739717,394498454,362742316,373068794,502447175,549318956,431416974,63580977,30517422,210543163,
   66234434,136424676,468764507,647728045,488366080,563992786,441281444,689462615,97894154,446688696,
   468759692,187864680,56347806,594640692,116553811,376008381,616594581,143224152,208229890,251813161,
   321772203,501262134,356827389,116376255,564331948,451704264,367528511,578399623,290082539,211800731,
   236360392,213101631,648902474,607150421,345062200,110520246,49756513,426426876,99013825,351079132,
   479185896,368237028,217508025,162980944,612100073,288659515,259807469,587515158,645526771,175461399,
   193802448,298823307,296100480,613583026,354819041,478638812,594193960,290975830,516244134,467908061,
   54845199,380213631,322494906,599049332,142006,451574092,45199077,376298672,151504865,209307138,
   655716334,277837351,367101257,450522076,586845696,406201642,639634742,67274458,279583302,254136912,
   468998687,307823641,32396923,279069821,487931920,447174301,453162224,270484711,514390571,524924879,
   385269626,95867405,574580289,524627588,597609053,201768229,643220578,405950393,609864581,629553594,
   95397879,155042921,426526142,394798537,154386907,508866880,612336120,51985595,46501476,513904989,
   274650315,518564732,238100739,241020601,338247723,650492762,123831588,439922057,263898383,426945702,
   110559585,118082330,71458485,599591416,141585947,147198246,138920249,417745572,247512914,554953995,
   559871889,578724373,504559662,420069702,350666699,628337305,365820096,233829577,407385369,89221954,
   511380055,306130823,100237532,540899400,275789403,398902670,7499827,507109622,56495754,220480909,
   409289930,477773893,242601347,515433945,418148903,490961481,358376441,87159331,354621756,218867922,
   417720760,53226349,346959948,556878337,332702843,327126857,175505121,401239158,314106930,512299066,
   165294942,31197532,426532071,438876947,573764485,310856503,560278921,235940675,427317449,278329106,
   487193475,81888075,620420783,182269049,92523092,527096405,145886297,366784306,169332218,496481419,
   450539902,104113838,56356781,491809853,101234775,60781935,391266996,374164561,147608210,535026885,
   257245208,191663972,412669551,79690125,91730187,497860676,38335615,2940659,163369554,524086991,
   263534256,614104598,293965261,509474257,399440298,344036388,566574970,325692410,590858641,464290560,
   187656639,497884364,316373014,367685772,355682820,284251664,69359326,52767569,125787708,541580641,
   264541265,74461484,276051119,555733315,286720379,271609785,562055398,13447167,502260408,520283985,
   240820293,524740608,267396142,137575284,600233839,123918364,61829505,560871235,552497159,292309631,
   350767098,341075052,34007471,34363927,60970302,375599181,551413951,40451024,100525071,543606222,
   457842459,206397423,152632337,174190033,529623297,493547560,106419236,40869858,578921514,559497752,
   294554839,94318251,48719147,251904628,192075054,188107730,275813352,15123181,204665169,489590991,
   372182387,529493410,284094042,215924033,251736865,330975759,239738951,28692983,139948098,182621816,
   425084120,194190959,271219437,428969823,574023676,72187917,566688281,8743945,120762994,345786916,
   90845387,459475999,356119416,323579704,18110637,106516892,97363730,334374174,467364895,25582863,
   301366130,551523785,116159203,487623205,361031050,203066530,308600613,129567206,215339838,410382094,
   290532628,165616550,103222373,1615068,192791376,562994345,449691580] = true := by decide +kernel
  exact checks_good ok l u p

private lemma repeated_check {x i : ℕ} (px : x.Prime) (lx : 47 ≤ x) (ux : x ≤ 30382)
    (hi : i < 5575220) (dp : x^2 ∣ 6246400*i+3516249) (nd : ¬3 ∣ 6246400*i+3516249) :
    ¬ x^2+x+1 ∣ 2*(3190551*i+1796038) ∧
    (x^3 ∣ 6246400*i+3516249 → ¬ x^3+x^2+x+1 ∣ 2*(3190551*i+1796038)) := by
  have p : x.gcd trial = 1 ∧ ¬61 ∣ x := by
    refine ⟨no_small px lx,fun d => ?_⟩
    have h := dvd_trans d (dvd_trans (dvd_pow_self x (show (2 : ℕ) ≠ 0 by decide)) dp)
    have e := dvd_mul_of_dvd_left (by decide : 61 ∣ 6246400) i
    clear * - h e; omega
  obtain ⟨r,h⟩ : ∃ r, good x r := by
    by_cases h0 : x < 155
    · exact band0 (by omega) h0 p
    by_cases h1 : x < 1500
    · exact band1 (by omega) h1 p
    by_cases h2 : x < 6200
    · exact band2 (by omega) h2 p
    by_cases h3 : x < 12000
    · exact band3 (by omega) h3 p
    by_cases h4 : x < 18000
    · exact band4 (by omega) h4 p
    by_cases h5 : x < 24000
    · exact band5 (by omega) h5 p
    exact band6 (by omega) (by omega) p
  obtain ⟨hc,hr,d,ok⟩ := h
  rw [pow_two] at dp
  have a := (Nat.modEq_zero_iff_dvd.mpr dp).trans (Nat.modEq_zero_iff_dvd.mpr d).symm
  have eq : i%(x*x) = r%(x*x) := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) a)
  rw [Nat.mod_eq_of_lt hr] at eq
  have v := Nat.mod_add_div i (x*x)
  rw [eq] at v
  have z : i/(x*x) ≤ 5575220/(x*x) := Nat.div_le_div_right hi.le
  simpa only [v] using ok (i/(x*x)) (List.mem_range.mpr (Nat.lt_succ_of_le z))
    (by rw [v]; exact hi) (by rw [v]; exact nd)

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

private lemma successor_pair {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (hp : 47 ≤ p) (hq : 47 ≤ q) : ((p+1)*(q+1))%3 = 0 ∨ ((p+1)*(q+1))%3 = 1 := by
  have hr {x : ℕ} (px : x.Prime) (lx : 47 ≤ x) : (x+1)%3 = 0 ∨ (x+1)%3 = 2 := by
    have nd : ¬3 ∣ x := fun d => (px.eq_one_or_self_of_dvd 3 d).elim (by decide) (by omega)
    omega
  rw [Nat.mul_mod]
  rcases hr pp hp with h|h <;> rcases hr pq hq with i|i <;> rw [h,i] <;> decide

private lemma product_pow_sigma {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (i j k l : ℕ) :
    σ 1 (p^i*q^j*r^k*s^l) = σ 1 (p^i) * σ 1 (q^j) * σ 1 (r^k) * σ 1 (s^l) := by
  have c₁ := ((Nat.coprime_primes pp pq).mpr hpq.ne).pow_left i |>.pow_right j
  have c₂ := (((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).pow_left i |>.pow_right k).mul_left
    (((Nat.coprime_primes pq pr).mpr hqr.ne).pow_left j |>.pow_right k)
  have c₃ := ((((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).pow_left i |>.pow_right l).mul_left
    (((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne).pow_left j |>.pow_right l)).mul_left
    (((Nat.coprime_primes pr ps).mpr hrs.ne).pow_left k |>.pow_right l)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,
    isMultiplicative_sigma.map_mul_of_coprime c₂,isMultiplicative_sigma.map_mul_of_coprime c₁]

private lemma high_factor {x i : ℕ} (hx : 47 ≤ x) (e : i ≠ 0) : 47 ≤ x^i :=
  hx.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < x) (show 1 ≤ i by omega))

private lemma any_small {x i : ℕ} (hx : 47 ≤ x) (e : x^i < 47) : i = 0 :=
  Classical.byContradiction fun d => e.not_ge (high_factor hx d)

private lemma no_repeat {x i T : ℕ} (px : x.Prime) (lx : 47 ≤ x) (ub : x^i ≤ 30382)
    (dt : x^(1+i) ∣ T) (ds : σ 1 (x^(1+i)) ∣ σ 1 T)
    (eq : 56217600*σ 1 T = 2*28714959*T+18) (lt : 28714959*T < 10^21)
    (nd : ¬3 ∣ T) (even : 2 ∣ σ 1 T) : i = 0 := by
  by_contra h
  have hi : i ≤ 2 := by
    by_contra! bad
    exact (show ¬47^3 ≤ 30382 by decide) (((Nat.pow_le_pow_left lx 3).trans
      (Nat.pow_le_pow_right px.pos bad)).trans ub)
  have choices : i = 1 ∨ i = 2 := by clear * - hi h; omega
  have ux : x ≤ 30382 := (Nat.le_self_pow h x).trans ub
  obtain ⟨W,hW⟩ := even
  have norm : 3190551*T+1 = 6246400*W := by rw [hW] at eq; linarith only [eq]
  obtain ⟨k,hk,hT,he⟩ := parameter norm lt (by decide) (by decide)
    (v := 3516249) (w := 1796038) (by decide) (by decide) (K := 5575220) (by decide)
  have dp := dvd_trans (pow_dvd_pow x (show 2 ≤ 1+i by clear * - hi h; omega)) dt
  rw [hT] at dp nd
  have test := repeated_check px lx ux hk dp nd
  rw [← hT,← he,← hW] at test
  rcases choices with rfl|rfl
  · rw [show σ 1 (x^(1+1)) = x^2+x+1 by rw [sigma_one_apply_prime_pow px]; norm_num [sum_range_succ]; ring] at ds
    exact test.1 ds
  · rw [show σ 1 (x^(1+2)) = x^3+x^2+x+1 by rw [sigma_one_apply_prime_pow px]; norm_num [sum_range_succ]; ring] at ds
    exact test.2 dt ds

private lemma simple_gap {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 47 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ht : 56217600*σ 1 (p*q*r*s) = 2*28714959*(p*q*r*s)+18) : False := by
  rw [product_sigma pp pq pr ps hpq hqr hrs,mul_assoc ((p+1)*(q+1)) (r+1) (s+1)] at ht
  have R : ((p+1)*(q+1)*((r+1)*(s+1)))%3 = 0 ∨ ((p+1)*(q+1)*((r+1)*(s+1)))%3 = 1 := by
    rw [Nat.mul_mod]
    rcases successor_pair pp pq hp (by omega) with h|h <;>
      rcases successor_pair pr ps (by omega) (by omega) with v|v <;> rw [h,v] <;> decide
  have u := congrArg (fun a : ℕ => a%27) ht
  change (56217600*((p+1)*(q+1)*((r+1)*(s+1))))%27 = (2*28714959*(p*q*r*s)+18)%27 at u
  rw [Nat.add_mod,Nat.mul_mod (2*28714959),Nat.mul_mod 56217600,
    show 56217600%27 = 9 by decide,show 2*28714959%27 = 0 by decide,
    zero_mul,Nat.zero_mod,zero_add,← Nat.mul_mod_mod] at u
  clear * - u R; omega

private lemma gap841 {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 47 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (cop : Nat.Coprime B (p*q*r*s)) (lt : B*841*(p*q*r*s) < 10^21)
    (eq : 47335219200*σ 1 (p*q*r*s) = 2*(B*841*(p*q*r*s))+t)
    (pt : 0 < t) : 19 ≤ t := by
  rw [product_sigma pp pq pr ps hpq hqr hrs] at eq
  by_contra! ht
  obtain ⟨a,ha⟩ := plus_two pp hp
  obtain ⟨b,hb⟩ := plus_two pq (by omega)
  obtain ⟨c,hc⟩ := plus_two pr (by omega)
  obtain ⟨d,hd⟩ := plus_two ps (by omega)
  rw [ha,hb,hc,hd] at eq
  unfold B at eq
  have td : 18 ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (by decide : 18 ∣ (2*(27*7*169*29*31*841)))
      (p*q*r*s))).mpr
    rw [mul_assoc 2,← eq]; exact dvd_mul_of_dvd_left (by decide) _
  have te : t = 18 := by clear * - td pt ht; omega
  rw [te] at eq
  have norm : 2683253391*(p*q*r*s)+1 = 42075750400*(a*b*c*d) := by linarith only [eq]
  obtain ⟨i,hi,hT,_⟩ := parameter norm lt (by decide) (by decide) (v := 18219750289)
    (w := 1161909325) (by decide) (by decide) (K := 1) (by decide)
  have dv : 13 ∣ p*q*r*s := by rw [hT,show i = 0 by omega]; decide
  exact (show ¬Nat.Coprime 13 13 by decide)
    ((cop.coprime_dvd_left (by decide : 13 ∣ B)).coprime_dvd_right dv)

private lemma parts (a b c d : ℕ) :
    a ∣ a*b*c*d ∧ b ∣ a*b*c*d ∧ c ∣ a*b*c*d ∧ d ∣ a*b*c*d :=
  ⟨⟨b*c*d,by ring⟩,⟨a*c*d,by ring⟩,⟨a*b*d,by ring⟩,dvd_mul_left _ _⟩

private lemma gap1 {p q r s i j k l t T : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 47 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hu : p^i*q^j*r^k*s^l ≤ 30382) (e : T = p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l))
    (cop : Nat.Coprime B T) (lt : B*T < 10^21) (eq : 56217600*σ 1 T = 2*(B*T)+t)
    (pt : 0 < t) : 19 ≤ t := by
  by_contra! ht
  have te : t = 18 := by clear * - eq pt ht; unfold B at eq; omega
  rw [te,← mul_assoc] at eq
  have nd : ¬3 ∣ T := fun d => (show ¬Nat.Coprime 3 3 by decide)
    ((cop.coprime_dvd_left (by decide : 3 ∣ B)).coprime_dvd_right d)
  have pos : 0 < p^i*q^j*r^k*s^l := by
    have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; positivity
  have some : i = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0 := by
    by_contra! bad
    have hi := high_factor hp bad.1
    have hj := high_factor (hp.trans hpq.le) bad.2.1
    have hk := high_factor (hp.trans (hpq.le.trans hqr.le)) bad.2.2.1
    have hl := high_factor (hp.trans (hpq.le.trans (hqr.le.trans hrs.le))) bad.2.2.2
    exact (show ¬47*47*47*47 ≤ 30382 by decide)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hi hj) hk) hl).trans hu)
  obtain ⟨u₁,u₂,u₃,u₄⟩ := parts (p^i) (q^j) (r^k) (s^l)
  obtain ⟨d₁,d₂,d₃,d₄⟩ := parts (p^(1+i)) (q^(1+j)) (r^(1+k)) (s^(1+l))
  rw [← e] at d₁ d₂ d₃ d₄
  obtain ⟨w₁,w₂,w₃,w₄⟩ := parts (σ 1 (p^(1+i))) (σ 1 (q^(1+j))) (σ 1 (r^(1+k))) (σ 1 (s^(1+l)))
  rw [← product_pow_sigma pp pq pr ps hpq hqr hrs,← e] at w₁ w₂ w₃ w₄
  have ev : 2 ∣ σ 1 T := by
    rcases some with h|h|h|h
    · rw [h,add_zero,pow_one,sigma_prime pp] at w₁
      exact dvd_trans (plus_two pp (by omega)) w₁
    · rw [h,add_zero,pow_one,sigma_prime pq] at w₂
      exact dvd_trans (plus_two pq (by omega)) w₂
    · rw [h,add_zero,pow_one,sigma_prime pr] at w₃
      exact dvd_trans (plus_two pr (by omega)) w₃
    · rw [h,add_zero,pow_one,sigma_prime ps] at w₄
      exact dvd_trans (plus_two ps (by omega)) w₄
  have zero0 := no_repeat pp (by omega) ((Nat.le_of_dvd pos u₁).trans hu) d₁ w₁ eq lt nd ev
  have zero1 := no_repeat pq (by omega) ((Nat.le_of_dvd pos u₂).trans hu) d₂ w₂ eq lt nd ev
  have zero2 := no_repeat pr (by omega) ((Nat.le_of_dvd pos u₃).trans hu) d₃ w₃ eq lt nd ev
  have zero3 := no_repeat ps (by omega) ((Nat.le_of_dvd pos u₄).trans hu) d₄ w₄ eq lt nd ev
  rw [zero0,zero1,zero2,zero3,add_zero,pow_one,pow_one,pow_one,pow_one] at e
  rw [e] at eq
  exact simple_gap pp pq pr ps hp hpq hqr hrs eq

private lemma gap {p q r s i j k l t T u d : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 47 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hd : BaseMultiplier d) (mu : d*u ≤ 30382) (hu : u = p^i*q^j*r^k*s^l)
    (e : T = p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)) (cop : Nat.Coprime B T)
    (lt : B*d*T < 10^21) (eq : σ 1 (B*d*T) = 2*(B*d*T)+t) (pt : 0 < t) : 19 ≤ t := by
  have c : Nat.Coprime (B*d) T := cop.mul_left ((cop.pow_left 2).coprime_dvd_left (by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  rw [isMultiplicative_sigma.map_mul_of_coprime c] at eq
  have bound (g : ℕ) (hg : 19 ≤ g) (hb : g ∣ B) (hs : g ∣ σ 1 (B*d)) : 19 ≤ t := by
    have dw := dvd_mul_of_dvd_left hs (σ 1 T)
    rw [eq] at dw
    have db : g ∣ 2*(B*d*T) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _) _
    exact hg.trans (Nat.le_of_dvd pt ((Nat.dvd_add_iff_right db).mpr dw))
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [sigma_1,mul_one] at eq
    rw [mul_one] at lt
    exact gap1 pp pq pr ps hp hpq hqr hrs (by rw [← hu]; omega) e cop lt eq pt
  · exact bound 27 (by decide) (by decide) (by rw [sigma_7]; decide)
  · exact bound 39 (by decide) (by decide) (by rw [sigma_29]; decide)
  · exact bound 27 (by decide) (by decide) (by rw [sigma_31]; decide)
  · have pos : 0 < u := by
      have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; rw [hu]; positivity
    have small : u < 47 := by clear * - mu; omega
    obtain ⟨a,b,c,d⟩ := parts (p^i) (q^j) (r^k) (s^l)
    rw [← hu] at a b c d
    have e₁ := any_small hp ((Nat.le_of_dvd pos a).trans_lt small)
    have e₂ := any_small (hp.trans hpq.le) ((Nat.le_of_dvd pos b).trans_lt small)
    have e₃ := any_small (hp.trans (hpq.le.trans hqr.le)) ((Nat.le_of_dvd pos c).trans_lt small)
    have e₄ := any_small (hp.trans (hpq.le.trans (hqr.le.trans hrs.le)))
      ((Nat.le_of_dvd pos d).trans_lt small)
    rw [e₁,e₂,e₃,e₄,add_zero,pow_one,pow_one,pow_one,pow_one] at e
    rw [e] at cop lt eq
    rw [sigma_841] at eq
    exact gap841 pp pq pr ps hp hpq hqr hrs cop lt eq pt
  · exact bound 117 (by decide) (by decide) (by rw [sigma_899]; decide)
  · exact bound 117 (by decide) (by decide) (by rw [sigma_961]; decide)

private lemma cost {p q r s n d u t : ℕ} (ps : s.Prime) (ls : 47 ≤ s) (pos : 0 < n)
    (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*(d*u))
    (prim : ∀ a ∈ n.properDivisors, a.Deficient) (hd : BaseMultiplier d) :
    t ≤ 25000000*u*p*q*r*s ∨ d = 899 ∧ t ≤ 25000000*31*u*p*q*r*s := by
  have from_power (x e : ℕ) (px : x.Prime) (he : 0 < e) (h : x^e ∣ B*d)
      (cost : 2*B*d ≤ 25000000*x^e) : t ≤ 25000000*u*p*q*r*s := by
    have dh : x^e ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*(p*q*r*s*u) by ring]
      exact dvd_mul_of_dvd_left h _
    exact bound_by_power pos prim eq eqm px he dh (by
      rw [← mul_assoc (2*B),mul_right_comm 25000000]; exact Nat.mul_le_mul_right u cost)
  rcases hd with h|h|h|h|h|h|h
  · have ds : s^1 ∣ n := by
      rw [pow_one,eqm]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact .inl (bound_by_power pos prim eq eqm ps (by decide) ds (by
      rw [h,one_mul,pow_one,mul_right_comm 25000000]; exact Nat.mul_le_mul_right u (by unfold B; omega)))
  · exact .inl (from_power 7 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
  · exact .inl (from_power 29 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
  · exact .inl (from_power 31 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
  · exact .inl (from_power 29 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
  · have dv : 31^2 ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*(p*q*r*s*u) by ring,h]
      exact dvd_mul_of_dvd_left (by decide) _
    exact .inr ⟨h,bound_by_power pos prim eq eqm (by decide : Nat.Prime 31)
      (by decide) dv (by
          rw [h,← mul_assoc (2*B),mul_right_comm (25000000*31)]
          exact Nat.mul_le_mul_right u (by decide))⟩
  · exact .inl (from_power 31 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))

set_option maxHeartbeats 800000 in
private lemma no_weird {n p q r s a b f i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^3*(7^f*(13^2*(29^a*(31^b*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  have h47 := lower pp pq pr ps hp hf ha hb hi hj e prim
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l from hl)
  let d := 7^x*29^y*31^z
  let u := p^i*q^j*r^k*s^l
  let T := p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)
  have eqT : n = B*d*T := by rw [e]; unfold B d T; rw [pow_add 7,pow_add 29,pow_add 31]; ring
  have eT : T = p*q*r*s*u := by unfold T u; simp only [pow_add,pow_one]; ring
  have eqm : n = B*p*q*r*s*(d*u) := by rw [eqT,eT]; ring
  have pu : 0 < u := by
    have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; unfold u; positivity
  have hd : BaseMultiplier d ∧ d*u ≤ 30382 := classify pp pq pr ps hp hpq hqr hrs pu eqm lt prim
  have pd : 0 < d := by unfold d; positivity
  have ub := (Nat.le_mul_of_pos_left u pd).trans hd.2
  have cop : Nat.Coprime B T := by
    have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_B pp (by omega))).symm
    have c₂ := (pq.coprime_iff_not_dvd.mpr (coprime_B pq (by omega))).symm
    have c₃ := (pr.coprime_iff_not_dvd.mpr (coprime_B pr (by omega))).symm
    have c₄ := (ps.coprime_iff_not_dvd.mpr (coprime_B ps (by omega))).symm
    exact (((c₁.pow_right (1+i)).mul_right (c₂.pow_right (1+j))).mul_right
      (c₃.pow_right (1+k))).mul_right (c₄.pow_right (1+l))
  have div : B*p*q*r*s ∣ n := ⟨d*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h47)
    (h47.trans hpq.le)) ((h47.trans hpq.le).trans hqr.le)
  have bound : s ≤ 350000000 := by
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
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h47) h.le)
      (h.le.trans hqr.le)) (h.le.trans (hqr.le.trans hrs.le))
    exact (show 10^21 ≤ B*47*57000000*57000000*57000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have low : 19 ≤ t := by
    rw [eqT] at eq lt
    exact gap pp pq pr ps h47 hpq hqr hrs (i := i) (j := j) (k := k) (l := l) hd.1 hd.2 rfl rfl cop lt eq
      (by clear * - ab t; unfold t; omega)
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
    have cov := reach pp pq pr ps h47 hpq hqr hrs bp coprime_B base_interval
      le_rfl lp lqq bound
    have mul : Covers (B*p*q*r*s*u).divisors 19 (25000000*p*q*r*s*u) := by
      by_cases h : u = 1
      · simpa only [h,mul_one] using cov
      have np : ¬ u ∣ B := fun du => h ((Nat.coprime_self _).mp ((cop.coprime_dvd_left du).coprime_dvd_right
        (by rw [eT]; exact dvd_mul_left _ _)))
      have dc : B ∣ B*p*q*r*s := ⟨p*q*r*s,by ring⟩
      exact repeat_dilate (G := 25000000) dc (Nat.le_mul_of_pos_right _ (show 0 < p*q*r*s by
          have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; positivity) |>.trans
          (by simp only [mul_assoc]; exact le_rfl))
        (by have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; positivity)
        pu np (by omega) base_interval cov
    have dv : B*p*q*r*s*u ∣ n := ⟨d,by rw [eqm]; ring⟩
    rcases cost ps (by omega) pos eq eqm prim hd.1 with v|⟨he,v⟩
    · have up : t ≤ 25000000*p*q*r*s*u := by convert v using 1; ring
      exact (mul t low up).mono (Nat.divisors_subset_of_dvd pos.ne' dv)
    have dd : B*p*q*r*s*u*31 ∣ n := ⟨29,by rw [eqm,he]; ring⟩
    have db : 27*7*169 ∣ B*p*q*r*s*u := ⟨29*31*p*q*r*s*u,by unfold B; ring⟩
    have room : 1000 ≤ 25000000*p*q*r*s*u := (show 1000 ≤ 25000000 by decide).trans
      ((Nat.le_mul_of_pos_right _ (show 0 < p*q*r*s*u by
        have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; positivity)).trans
        (by simp only [mul_assoc]; exact le_rfl))
    have cov31 := repeat_dilate db room
      (by have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; positivity)
      (by decide : 0 < 31) (by decide) (by decide) small_interval mul
    have up : t ≤ 25000000*p*q*r*s*u*31 := by convert v using 1; ring
    exact (cov31 t low up).mono (Nat.divisors_subset_of_dvd pos.ne' dd)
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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

