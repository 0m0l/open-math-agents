import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1

/- The 41,67 branch of @AndrewRegnier's reduction.

AM-GM bounds the multiplier by 5890. Repeating 41 leaves six smooth cases
or a repeated tail prime. In the latter case the divisor sum of the
prefix with two squares and modular inverses exclude excess 2.
Dilating divisor subsets covers the larger excesses.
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

private def seed : List ℕ := [1,3,5,9,15,25,27,41,45,67,75,81,123,135]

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

private def B : ℕ := 81*25*41*67

private def more : List ℕ :=
  [201,205,225,335,369,405,603,615,675,
   1005,1025,1107,1675,1809,1845,2025,2747,3015,
   3075,3321,5025,5427,5535,8241,9045,9225,13735,
   15075,16605,24723,27135,27675,41205,45225,68675,74169,
   83025,123615,135675,206025,222507,370845,618075,1112535,1854225]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 5150000) (low : 23 ≤ t ∨ (t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 5150000 ≤ chain 23 629 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^7 ||| 2^11 ||| 2^22) &&& (2^630-1)) = 2^630-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 629) (hl : 23 ≤ u ∨ (u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 630 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((yes|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 629
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 23 629 := fun u l r => hseed u r (.inl l)
  exact (grow 23 629 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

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

private lemma sigma_base : σ 1 B = 10712856 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*41) 67),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25) 41),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 25),
    sigma_prime (by decide : Nat.Prime 41),sigma_prime (by decide : Nat.Prime 67),
    show 81 = 3^4 by rfl,show 25 = 5^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 73 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 81 = 3^4 by rfl,show 25 = 5^2 by rfl]
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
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
private lemma sigma_exps (a b c : ℕ) :
    σ 1 (3^4*5^a*41^b*67^c) = 121 * σ 1 (5^a) * σ 1 (41^b) * σ 1 (67^c) := by
  have h₁ := ((by decide : Nat.Coprime (3^4) 5).pow_right a)
  have h₂ := ((by decide : Nat.Coprime (3^4) 41).mul_left
    ((by decide : Nat.Coprime 5 41).pow_left a)).pow_right b
  have h₃ := (((by decide : Nat.Coprime (3^4) 67).mul_left
    ((by decide : Nat.Coprime 5 67).pow_left a)).mul_left
    ((by decide : Nat.Coprime 41 67).pow_left b)).pow_right c
  rw [isMultiplicative_sigma.map_mul_of_coprime h₃,
      isMultiplicative_sigma.map_mul_of_coprime h₂,
      isMultiplicative_sigma.map_mul_of_coprime h₁,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  norm_num [sum_range_succ]

private lemma sigma_m41 : σ 1 (B*41) = 439482164 := by
  have h := sigma_exps 2 2 1
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at h
  rw [show B*41 = 3^4*5^2*41^2*67^1 by rfl,h]
  norm_num [sum_range_succ]

private lemma sigma_m205 : σ 1 (B*205) = 2211587664 := by
  have h := sigma_exps 3 2 1
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at h
  rw [show B*205 = 3^4*5^3*41^2*67^1 by rfl,h]
  norm_num [sum_range_succ]

private lemma sigma_m1025 : σ 1 (B*1025) = 11072115164 := by
  have h := sigma_exps 4 2 1
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at h
  rw [show B*1025 = 3^4*5^4*41^2*67^1 by rfl,h]
  norm_num [sum_range_succ]

private lemma sigma_m5125 : σ 1 (B*5125) = 55374752664 := by
  have h := sigma_exps 5 2 1
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at h
  rw [show B*5125 = 3^4*5^5*41^2*67^1 by rfl,h]
  norm_num [sum_range_succ]

private lemma sigma_m1681 : σ 1 (B*1681) = 18019023792 := by
  have h := sigma_exps 2 3 1
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at h
  rw [show B*1681 = 3^4*5^2*41^3*67^1 by rfl,h]
  norm_num [sum_range_succ]

private lemma sigma_m2747 : σ 1 (B*2747) = 29451767961 := by
  have h := sigma_exps 2 2 2
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at h
  rw [show B*2747 = 3^4*5^2*41^2*67^2 by rfl,h]
  norm_num [sum_range_succ]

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

private lemma quint (a b c d x : ℕ) : 3125*(a*b*c*d*x) ≤ (a+b+c+d+x)^5 := by
  have h (s : ℕ) : 3125*s^4*x ≤ 256*(s+x)^5 := by
    have g (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 3125*u^4*v ≤ 256*(u+v)^5 := by
      rw [← sub_nonneg, show 256*(u+v)^5-3125*u^4*v =
        (u-4*v)^2*(256*u^3 + 203*u^2*v + 88*u*v^2 + 16*v^3) by ring]
      positivity
    exact_mod_cast g s x (by positivity) (by positivity)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
  calc
    256*(3125*(a*b*c*d*x)) = 3125*(256*(a*b*c*d))*x := by ring
    _ ≤ 3125*(a+b+c+d)^4*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (quad a b c d))
    _ ≤ 256*(a+b+c+d+x)^5 := h _

private lemma amgm {p q r s z a : ℕ}
    (h : a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) < p*q*r*s*z) :
    (5*a)^5 < p*q*r*s*z := by
  let t := p*q*r*s*z
  let u := p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z
  have ag : 3125*t^4 ≤ u^5 := by
    unfold u t
    convert quint (p*q*r*s) (p*q*r*z) (p*q*s*z) (p*r*s*z) (q*r*s*z) using 1
    ring
  have lt : (5*a)^5*t^4 < t*t^4 := by
    calc
      (5*a)^5*t^4 = a^5*(3125*t^4) := by ring
      _ ≤ a^5*u^5 := Nat.mul_le_mul_left _ ag
      _ = (a*u)^5 := by rw [mul_pow]
      _ < t^5 := Nat.pow_lt_pow_left h (by decide)
      _ = t*t^4 := by ring
  exact Nat.lt_of_mul_lt_mul_right lt

-- For a deficient product C*p*q*r*s*z the reciprocal sum is less than
-- the relative shortfall of the prefix divisor sum from 2*C.
private lemma mass {C a L p q r s z n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 73 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(5*a)^5*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*z*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have pz' := pz.pos
  have d := proper prim (show C*p*q*r*s*z ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  have c₅ := (pz.coprime_iff_not_dvd.mpr (extend pz ps hsz (extend pz pr (by omega)
    (extend pz pq (by omega) (extend pz pp (by omega) (cp pz (by omega))))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₅,sigma_prime pz,
    isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at d
  have lower : a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) < p*q*r*s*z := by
    suffices 2*C*(a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z)) < 2*C*(p*q*r*s*z) from
      Nat.lt_of_mul_lt_mul_left this
    have ex : p*q*r*s*z+(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) ≤ (p+1)*(q+1)*(r+1)*(s+1)*(z+1) := by
      clear * - p q r s z
      ring_nf
      omega
    have h := Nat.mul_le_mul weight ex
    have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
    linarith only [h,v]
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s*z = C*(p*q*r*s*z) by ring] at lt
  exact lt.not_ge (limit.trans aux)


private lemma factor_three {p q r s z m k b : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (pk : k.Prime) (hk : k < 73) (h₃ : 3 ∣ k+1) (split : B = k*b)
    (cop : k.Coprime b) (hm : ¬ k ∣ m) : 3 ∣ σ 1 (B*p*q*r*s*z*m) := by
  have c {x : ℕ} (px : x.Prime) (lk : k < x) : k.Coprime x :=
    (px.coprime_iff_not_dvd.mpr fun d => lk.not_ge (Nat.le_of_dvd pk.pos d)).symm
  have co : k.Coprime (b*p*q*r*s*z*m) :=
    (((((cop.mul_right (c pp (by omega))).mul_right (c pq (by omega))).mul_right
      (c pr (by omega))).mul_right (c ps (by omega))).mul_right (c pz (by omega))).mul_right (pk.coprime_iff_not_dvd.mpr hm)
  rw [split,show k*b*p*q*r*s*z*m = k*(b*p*q*r*s*z*m) by ring,
    isMultiplicative_sigma.map_mul_of_coprime co,sigma_prime pk]
  exact dvd_mul_of_dvd_left h₃ _


private def Factors (tail : List ℕ) (m : ℕ) :=
  ∀ d : ℕ, d.Prime → d ∣ m → d = 5 ∨ d = 41 ∨ d = 67 ∨ d ∈ tail

private lemma Factors.mul {s : List ℕ} {a b : ℕ} (x : Factors s a) (y : Factors s b) : Factors s (a*b) := by
  intro d pd dv
  exact (pd.dvd_mul.mp dv).elim (x _ pd) (y _ pd)

private lemma smooth_pow {s : List ℕ} {q : ℕ} (pq : q.Prime)
    (hq : q = 5 ∨ q = 41 ∨ q = 67 ∨ q ∈ s) (e : ℕ) : Factors s (q^e) := by
  intro d pd dv
  have e := (pq.eq_one_or_self_of_dvd d (pd.dvd_of_dvd_pow dv)).resolve_left pd.ne_one
  exact e.symm ▸ hq

private def smoothCase (m : ℕ) : Prop :=
  m = 41 ∨ m = 205 ∨ m = 1025 ∨ m = 5125 ∨ m = 1681 ∨ m = 2747

private def tails : List ℕ := [73,79,83,89,97,101,103,107,109,113,127,131,137,139]

private lemma special {m : ℕ} {s : List ℕ} (ms : m ≤ 5890) (hm : 41 ∣ m)
    (cm : Factors s m) (l : ∀ x ∈ s, 73 ≤ x) :
    smoothCase m ∨ ∃ x ∈ tails, x ∈ s ∧ m = 41*x := by
  obtain ⟨k,rfl⟩ := hm
  let ds : List ℕ := [2,3,7,11,13,17,19,23,29,31,37,43,47,53,59,61,71]
  have primes : ∀ d ∈ ds, Nat.Prime d ∧ d ≠ 5 ∧ d ≠ 41 ∧ d ≠ 67 ∧ d < 73 := by decide +kernel
  have check : ∀ k ∈ List.range 144, (∀ d ∈ ds, ¬d ∣ k) →
      (41*k = 41 ∨ 41*k = 205 ∨ 41*k = 1025 ∨ 41*k = 5125 ∨ 41*k = 1681 ∨ 41*k = 2747) ∨ k ∈ tails := by decide +kernel
  have good : ∀ d ∈ ds, ¬d ∣ k := by
    intro d h dd
    obtain ⟨pd,u,v,w,sm⟩ := primes d h
    rcases cm d pd (dvd_mul_of_dvd_right dd 41) with e|e|e|e
    · exact u e
    · exact v e
    · exact w e
    exact sm.not_ge (l d e)
  rcases check k (List.mem_range.mpr (by omega)) good with e|e
  · exact Or.inl e
  have facts : ∀ i ∈ tails, Nat.Prime i ∧ 73 ≤ i := by decide +kernel
  have h := cm k (facts _ e).1 (dvd_mul_left _ _)
  exact Or.inr ⟨k,e,by have := (facts _ e).2; rcases h with h|h|h|h <;> first | exact h | omega,rfl⟩

private lemma mod_three {p : ℕ} (pp : p.Prime) (hp : 7 ≤ p) : (p+1)%3 = 0 ∨ (p+1)%3 = 2 := by
  have h : ¬3 ∣ p := fun d => (pp.eq_one_or_self_of_dvd 3 d).elim (by decide) (by omega)
  omega

private lemma inverse_bound {A D y i : ℕ} (h : A*i % D = 1) (d : D ∣ A*y+1)
    (l : y + i < D) (b : 0 < i) : False := by
  have he : A*i = 1 + D*(A*i/D) := by
    simpa only [h] using (Nat.mod_add_div (A*i) D).symm
  have v := dvd_mul_of_dvd_right d i
  rw [show i*(A*y+1) = A*i*y+i by ring,he,add_mul,one_mul,add_right_comm] at v
  have w := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_right D (A*i/D)) y)).mpr v
  exact l.not_ge (Nat.le_of_dvd (by omega) w)

private lemma rare {x y : ℕ} (mem : x ∈ tails) (lt : 228069675*x^2*y < 10^21)
    (d : 439482164*(1+x+x^2) ∣ 2*(228069675*x^2*y)+2) : False := by
  let inv : List ℕ := [483843678415,254100145821,2156162312957,937335634139,
    1616087415759,1444953166827,2610752893417]
  have cases : ∀ x ∈ tails, 73 ≤ x ∧ (3 ∣ 219741082*(1+x+x^2) ∨
      ∃ i ∈ inv, 0 < i ∧ 1000000000+i < 219741082*(1+x+x^2) ∧
      228069675*x^2*i % (219741082*(1+x+x^2)) = 1) := by decide +kernel
  have dvd : 219741082*(1+x+x^2) ∣ 228069675*x^2*y+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [← mul_assoc,mul_add 2 _ 1,mul_one]
    exact d
  obtain ⟨low,h⟩ := cases x mem
  rcases h with h|⟨i,_,pos,le,eq⟩
  · have multiple : 3 ∣ 228069675*x^2*y := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 228069675) _) _
    have := h.trans dvd
    omega
  have high : y ≤ 1000000000 := by
    have a := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 228069675 (Nat.pow_le_pow_left low 2))
    exact (by omega)
  exact inverse_bound eq dvd (by omega) pos

private lemma twice {n p q r s z t m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (hm : smoothCase m) (eqm : n = B*p*q*r*s*z*m) (eq : σ 1 n = 2*n+t) :
    t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
  have c {x : ℕ} (px : x.Prime) (lx : 73 ≤ x) : ¬ x ∣ B*m := by
    rw [px.dvd_mul]
    refine not_or.mpr ⟨coprime_B px lx,?_⟩
    have n₁ : ¬x ∣ 67 := fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
    have n₂ : ¬x ∣ 5 := fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
    have n₃ : ¬x ∣ 41 := fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n₃
    · exact fun d => (px.dvd_mul.mp (show x ∣ 5*41 from d)).elim n₂ n₃
    · exact fun d => (px.dvd_mul.mp (show x ∣ 5^2*41 from d)).elim
        (fun e => n₂ (px.dvd_of_dvd_pow e)) n₃
    · exact fun d => (px.dvd_mul.mp (show x ∣ 5^3*41 from d)).elim
        (fun e => n₂ (px.dvd_of_dvd_pow e)) n₃
    · exact fun d => n₃ (px.dvd_of_dvd_pow (show x ∣ 41^2 from d))
    · exact fun d => (px.dvd_mul.mp (show x ∣ 41*67 from d)).elim n₃ n₁
  have c₁ := (pp.coprime_iff_not_dvd.mpr (c pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (c pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (c pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (c ps (by omega)))))).symm
  have c₅ := (pz.coprime_iff_not_dvd.mpr (extend pz ps hsz (extend pz pr (by omega)
    (extend pz pq (by omega) (extend pz pp (by omega) (c pz (by omega))))))).symm
  let S := σ 1 (B*m)
  have shape : S = 439482164 ∨ S = 2211587664 ∨ S = 11072115164 ∨ S = 55374752664 ∨ S = 18019023792 ∨ S = 29451767961 := by
    unfold S
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [sigma_m41,sigma_m205,sigma_m1025,sigma_m5125,sigma_m1681,sigma_m2747] <;> decide
  have vs : σ 1 n = S*(p+1)*(q+1)*(r+1)*(s+1)*(z+1) := by
    rw [eqm,show B*p*q*r*s*z*m = B*m*p*q*r*s*z by ring,
      isMultiplicative_sigma.map_mul_of_coprime c₅,sigma_prime pz,
      isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
      isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
      isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
      isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp]
  have un : ¬11 ∣ n := by
    rw [eqm]
    have x {a : ℕ} (pa : a.Prime) (la : 73 ≤ a) : ¬11 ∣ a :=
      fun d => (pa.eq_one_or_self_of_dvd 11 d).elim (by decide) (by omega)
    have l : Nat.Prime 11 := by decide
    simp only [l.dvd_mul,not_or]
    exact ⟨⟨⟨⟨⟨⟨by decide,x pp hp⟩,x pq (by omega)⟩,x pr (by omega)⟩,x ps (by omega)⟩,x pz (by omega)⟩,by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide⟩
  have eleven : ¬11 ∣ t := by
    intro ht
    have d : 11 ∣ σ 1 n := by
      rw [vs]
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by rcases shape with e|e|e|e|e|e <;> rw [e] <;> decide : 11 ∣ S) _
    rw [eq] at d
    exact un (((by decide : Nat.Prime 11).dvd_mul.mp ((Nat.dvd_add_iff_left ht).mpr d)).resolve_left (by decide))
  have two : 2 ∣ σ 1 n := by
    rw [vs]
    have e : 2 ∣ z+1 := by have := pz.eq_two_or_odd; omega
    exact dvd_mul_of_dvd_right e _
  have tn : 3 ∣ n := by
    rw [eqm]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 3 ∣ B) _
  have three : σ 1 n % 3 ≠ 2 := by
    have vp := mod_three pp (by omega)
    have vq := mod_three pq (by omega)
    have vr := mod_three pr (by omega)
    have vw := mod_three ps (by omega)
    have vz := mod_three pz (by omega)
    have a : S % 3 = 0 ∨ S % 3 = 2 := by rcases shape with e|e|e|e|e|e <;> rw [e] <;> decide
    rw [vs,Nat.mul_mod,Nat.mul_mod (S*(p+1)*(q+1)*(r+1)) (s+1),Nat.mul_mod (S*(p+1)*(q+1)) (r+1),
      Nat.mul_mod (S*(p+1)) (q+1),Nat.mul_mod S (p+1)]
    rcases a with a|a <;> rcases vp with vp|vp <;> rcases vq with vq|vq <;>
      rcases vr with vr|vr <;> rcases vw with vw|vw <;>
      rcases vz with vz|vz <;> rw [a,vp,vq,vr,vw,vz] <;> decide
  clear * - two tn three eleven eq
  omega

private lemma coprime_x {x y : ℕ} (px : x.Prime) (py : y.Prime) (ly : 73 ≤ y)
    (ne : x ≠ y) : Nat.Coprime (B*41*x^2) y := by
  have a := (py.coprime_iff_not_dvd.mpr (coprime_B py ly)).symm
  have b : Nat.Coprime 41 y := (py.coprime_iff_not_dvd.mpr
    (fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega))).symm
  have c : Nat.Coprime x y := px.coprime_iff_not_dvd.mpr (fun d =>
    ne ((py.eq_one_or_self_of_dvd x d).resolve_left px.ne_one))
  exact (a.mul_left b).mul_left (c.pow_left 2)

private lemma square_gap {n t x y : ℕ} (lt : n < 10^21) (eq : σ 1 n = 2*n+t)
    (not11 : ¬11 ∣ n) (px : x.Prime) (lx : 73 ≤ x) (mem : x ∈ tails)
    (form : n = B*41*x^2*y) (co : Nat.Coprime (B*41*x^2) y) :
    t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
  have bx : Nat.Coprime (B*41) (x^2) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply px.coprime_iff_not_dvd.mpr
    rw [px.dvd_mul]
    exact not_or.mpr ⟨coprime_B px lx,fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)⟩
  have vs : 439482164*(1+x+x^2) ∣ 2*n+t := by
    rw [← eq,form,isMultiplicative_sigma.map_mul_of_coprime co,
      isMultiplicative_sigma.map_mul_of_coprime bx,sigma_m41,sigma_one_apply_prime_pow px]
    norm_num [sum_range_succ]
  have even : 2 ∣ 2*n+t := (dvd_mul_of_dvd_left (by decide : 2 ∣ 439482164) _).trans vs
  have eleven : ¬11 ∣ t := by
    intro d
    have a : 11 ∣ 2*n+t := (dvd_mul_of_dvd_left (by decide : 11 ∣ 439482164) _).trans vs
    exact not11 (((by decide : Nat.Prime 11).dvd_mul.mp
      ((Nat.dvd_add_iff_left d).mpr a)).resolve_left (by decide))
  have e : t ≠ 2 := by
    intro h
    rw [h,form] at vs
    rw [form] at lt
    exact rare mem lt vs
  clear * - e even eleven
  omega

private lemma with_tail {n p q r s z t m x : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (eqm : n = B*p*q*r*s*z*m) (eq : σ 1 n = 2*n+t) (lt : n < 10^21)
    (co : ∃ u, n = 81*u ∧ Factors [p,q,r,s,z] u)
    (mem : x ∈ tails) (h : x ∈ [p,q,r,s,z]) (mval : m = 41*x) :
    t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
  have not11 : ¬11 ∣ n := by
    obtain ⟨u,rfl,cu⟩ := co
    intro d
    have du := ((by decide : Nat.Prime 11).dvd_mul.mp d).resolve_left (by decide)
    have := cu _ (by decide : Nat.Prime 11) du
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with e | e | e | e | e | e | e | e <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rw [mval] at eqm
  rcases h with rfl | rfl | rfl | rfl | rfl
  · refine square_gap lt eq not11 pp (by omega) mem (y := q*r*s*z) (by rw [eqm]; ring) ?_
    exact ((((coprime_x pp pq (by omega) (by omega)).mul_right
      (coprime_x pp pr (by omega) (by omega))).mul_right
      (coprime_x pp ps (by omega) (by omega))).mul_right
      (coprime_x pp pz (by omega) (by omega)))
  · refine square_gap lt eq not11 pq (by omega) mem (y := p*r*s*z) (by rw [eqm]; ring) ?_
    exact ((((coprime_x pq pp (by omega) (by omega)).mul_right
      (coprime_x pq pr (by omega) (by omega))).mul_right
      (coprime_x pq ps (by omega) (by omega))).mul_right
      (coprime_x pq pz (by omega) (by omega)))
  · refine square_gap lt eq not11 pr (by omega) mem (y := p*q*s*z) (by rw [eqm]; ring) ?_
    exact ((((coprime_x pr pp (by omega) (by omega)).mul_right
      (coprime_x pr pq (by omega) (by omega))).mul_right
      (coprime_x pr ps (by omega) (by omega))).mul_right
      (coprime_x pr pz (by omega) (by omega)))
  · refine square_gap lt eq not11 ps (by omega) mem (y := p*q*r*z) (by rw [eqm]; ring) ?_
    exact ((((coprime_x ps pp (by omega) (by omega)).mul_right
      (coprime_x ps pq (by omega) (by omega))).mul_right
      (coprime_x ps pr (by omega) (by omega))).mul_right
      (coprime_x ps pz (by omega) (by omega)))
  · refine square_gap lt eq not11 pz (by omega) mem (y := p*q*r*s) (by rw [eqm]; ring) ?_
    exact ((((coprime_x pz pp (by omega) (by omega)).mul_right
      (coprime_x pz pq (by omega) (by omega))).mul_right
      (coprime_x pz pr (by omega) (by omega))).mul_right
      (coprime_x pz ps (by omega) (by omega)))

private lemma reach {p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (small : q ≤ 10000) (smallS : z ≤ 25000000) (t : ℕ) (ht : t ≤ 5150000*p*q*r*s*z) (dv : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    Reaches (B*p*q*r*s*z).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  have poz := pz.pos
  by_cases low : t ≤ 5150000
  · exact (base_interval t low (.inr dv)).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have nz := extend pz ps hsz (extend pz pr (by omega) (extend pz pq (by omega)
    (extend pz pp (by omega) (coprime_B pz (by omega)))))
  have a : Covers B.divisors 23 5150000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (5150000*p) poq
  have lower := Nat.mul_le_mul_left (5150000*p) (show 73 ≤ q by omega)
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (5150000*p*q) por
  have e := dilate (by positivity) ps ns (by omega) d
  have ls := Nat.le_mul_of_pos_right (5150000*p*q*r) pos'
  exact dilate (by positivity) pz nz (by omega) e t (by omega) ht
private def pieces : List ℕ := [201,205,225,335,369,405,603,615,675]
private def extra : List ℕ := [1005,1025]

private lemma short_interval {p : ℕ} (np : 700 < p) (mp : p ≤ 5890) :
    ∃ D : Finset ℕ, (∀ d ∈ D, d < p ∧ d ∣ B) ∧ Covers D 23 (p+23) := by
  have cert : ((mask seed ||| 2^2 ||| 2^7 ||| 2^11 ||| 2^22) &&& (2^630-1)) = 2^630-1 := by
    decide +kernel
  have h : Covers seed.toFinset 23 629 := by
    intro u hu lu
    apply mask_sound _ (by decide)
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 630 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((yes|e)|e)|e)|e <;> first | exact yes | omega
  have first : Covers (pieces ++ seed).toFinset 23 4100 := fun t l u =>
    grow 23 629 seed pieces (by decide +kernel) h (by decide) t l (u.trans (by decide +kernel))
  by_cases small : p ≤ 4000
  · refine ⟨(pieces ++ seed).toFinset,?_,fun t l u => first t l (by omega)⟩
    intro d hd
    have inv : ∀ i ∈ pieces ++ seed, i < 700 ∧ i ∣ B := by decide +kernel
    have e := inv d (List.mem_toFinset.mp hd)
    exact ⟨e.1.trans np,e.2⟩
  refine ⟨(extra ++ (pieces ++ seed)).toFinset,?_,?_⟩
  · intro d hd
    have inv : ∀ i ∈ extra ++ (pieces ++ seed), i < 4000 ∧ i ∣ B := by decide +kernel
    have e := inv d (List.mem_toFinset.mp hd)
    exact ⟨by omega,e.2⟩
  intro t l u
  apply grow 23 4100 (pieces ++ seed) extra (by decide +kernel) first (by decide) t l
  have bound : 5913 ≤ chain 23 4100 extra := by decide
  omega

-- After dilation by m every summand in the scaled subset is ≥ m.
-- The summands for the remainder all lie strictly below it.
private lemma rescale {b p H t : ℕ} (bp : 0 < b) (np : 700 < p) (mp : p ≤ 5890)
    (db : B ∣ b) (room : 23*p + 23 ≤ H) (cov : Covers b.divisors 23 H)
    (h : H < t) (high : t ≤ H*p) : Reaches (b*p).divisors t := by
  have pos : 0 < p := by omega
  obtain ⟨D,bounds,covD⟩ := short_interval np mp
  have sb : D ⊆ (b*p).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(bounds d hd).2.trans (db.trans (dvd_mul_right b p)),
      (Nat.mul_pos bp pos).ne'⟩
  let j := (t-23)/p
  have jlo : 23 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 23).trans high)
  let i := 23 + (t-23)%p
  have ihi : i ≤ p+23 := by
    have := Nat.mod_lt (t-23) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-23) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := covD i (by unfold i; omega) ihi
  obtain ⟨V,hV,eV⟩ := cov j jlo jhi
  have disj : Disjoint U (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h₂
    have lo := (bounds _ (hU h₁)).1
    have rp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hV hr)).1 bp
    exact lo.not_ge (Nat.le_mul_of_pos_right p rp)
  refine ⟨U ∪ V.image (p * ·),union_subset (hU.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      eU,← mul_sum,eV,eq]

private lemma bound_by_power {u n t m p q r s z k e : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*z*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ u*k^e) : t ≤ u*p*q*r*s*z := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s*z) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ u*k^e*(p*q*r*s*z) := Nat.mul_le_mul_right _ cost
    _ = u*p*q*r*s*z*k^e := by ring


private def Restricted (w n h : ℕ) := (∃ k e : ℕ, k.Prime ∧ 0 < e ∧ w ≤ k^e ∧ k^e ∣ n) ∨ n ∣ h

private lemma Restricted.mul {w n m a b : ℕ} (u : Restricted w n a) (v : Restricted w m b) :
    Restricted w (n*m) (a*b) := by
  rcases u with ⟨k,e,hk,he,large,d⟩|hn
  · exact .inl ⟨k,e,hk,he,large,dvd_mul_of_dvd_left d _⟩
  rcases v with ⟨k,e,hk,he,large,d⟩|hm
  · exact .inl ⟨k,e,hk,he,large,dvd_mul_of_dvd_right d _⟩
  exact .inr (Nat.mul_dvd_mul hn hm)

private lemma restricted_power {w p e : ℕ} (pp : p.Prime) (hp : w ≤ p^(e+1)) (a : ℕ) :
    Restricted w (p^a) (p^e) := by
  by_cases h : e+1 ≤ a
  · exact .inl ⟨p,e+1,pp,by omega,hp,Nat.pow_dvd_pow _ h⟩
  exact .inr (Nat.pow_dvd_pow _ (by omega))

private lemma limited {p : ℕ} (pp : p.Prime) (hp : 41 ≤ p) (a : ℕ) :
    Restricted 1681 (p^a) p := by
  simpa only [pow_one] using restricted_power (e := 1) pp (Nat.pow_le_pow_left hp 2) a

set_option maxHeartbeats 600000 in
private lemma no_weird {n p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (div : B*p*q*r*s*z ∣ n) (co : ∃ u, n = 81*u ∧ Factors [p,q,r,s,z] u)
    (repeatBound : Restricted 1681 n (B*p*q*r*s*z*25))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have pz' := pz.pos
  have smallP : q ≤ 10000 := by
    by_contra! bad
    have u : 10001 ≤ q := bad
    have v := u.trans hqr.le
    have w := v.trans hrs.le
    have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B hp) u) v) w) (w.trans hsz.le)
    exact (show ¬B*73*10001*10001*10001*10001 < 10^21 by decide)
      (b.trans_lt (le.trans_lt lt))
  have small : z ≤ 25000000 := by
    have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
      (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le))
      (((hp.trans hpq.le).trans hqr.le).trans hrs.le)
    have h := (Nat.mul_le_mul_right z bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  obtain ⟨m,eqm⟩ := div
  have ms : m ≤ 5890 := mass (a := 25) pp pq pr ps pz hp hpq hqr hrs hsz bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have dv : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
    by_cases hit : 41 ∣ m
    · have alt := co
      obtain ⟨u,eu,cu⟩ := co
      have d : m ∣ u := by
        apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 81)
        rw [← eu,eqm]
        refine Nat.mul_dvd_mul ?_ (dvd_refl _)
        simp only [mul_assoc]
        exact dvd_mul_of_dvd_left (by decide : 81 ∣ B) _
      have slots : ∀ i ∈ [p,q,r,s,z], 73 ≤ i := by simp; omega
      rcases special ms hit (fun k pk hk => cu k pk (hk.trans d)) slots with hm|⟨x,hx,v,a⟩
      · exact twice pp pq pr ps pz hp hpq hqr hrs hsz hm eqm eq
      exact with_tail pp pq pr ps pz hp hpq hqr hrs hsz eqm eq lt alt hx v a
    have v := factor_three pp pq pr ps pz hp hpq hqr hrs hsz (by decide : Nat.Prime 41)
      (by decide) (by decide) (b := B/41) (by decide) (by decide) hit
    rw [← eqm,eq,add_comm] at v
    have d : 3 ∣ n := by
      rw [eqm]
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 3 ∣ B) _
    have z := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d 2)).mpr v
    clear * - z
    omega
  have bot : 0 < B*p*q*r*s*z := by positivity
  have ds : z^1 ∣ n := by
    rw [pow_one,eqm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have strict : t < n := by
    have v := excess_bound pos pz (by decide : 0 < 1) ds prim
    rw [eq,pow_one] at v
    have low := Nat.mul_le_mul_left (n/z) (show 3 ≤ z by omega)
    have g : n/z*z ≤ n := Nat.div_mul_le_self n z
    clear * - v low g pos
    omega
  have reached : Reaches n.divisors t := by
    by_cases st : t ≤ 5150000*p*q*r*s*z
    · exact (reach pp pq pr ps pz hp hpq hqr hrs hsz smallP small t st dv).mono
        (Nat.divisors_subset_of_dvd pos.ne' ⟨m,eqm⟩)
    have lm : 700 < m := by
      by_contra! ls
      apply st
      rcases repeatBound with ⟨k,e,pk,ep,large,d⟩|d
      · exact bound_by_power pos prim eq eqm pk ep d (by unfold B; omega)
      · rw [eqm] at d
        have l := Nat.le_of_dvd (by decide : 0 < 25) (Nat.dvd_of_mul_dvd_mul_left bot d)
        exact bound_by_power pos prim eq eqm pz (by decide) ds (by unfold B; rw [pow_one]; omega)
    have v : t ≤ 5150000*m*p*q*r*s*z := bound_by_power pos prim eq eqm pz (by decide) ds
      (by
          rw [pow_one,show 5150000*m*z=5150000*z*m by ring]
          exact Nat.mul_le_mul_right _ (by unfold B; omega))
    rw [eqm]
    have b : B ∣ B*p*q*r*s*z := by simp only [mul_assoc]; exact dvd_mul_right _ _
    have room : 23*m + 23 ≤ 5150000*p*q*r*s*z := by
      have w := Nat.le_mul_of_pos_right 5150000 (show 0 < p*q*r*s*z by positivity)
      simp only [mul_assoc] at w ⊢
      omega
    refine rescale bot lm ms b room ?_ (not_le.mp st) ?_
    · exact fun i hl hi => reach pp pq pr ps pz hp hpq hqr hrs hsz smallP small i hi (by omega)
    · rw [show 5150000*p*q*r*s*z*m = 5150000*m*p*q*r*s*z by ring]
      exact v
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨p,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by intro e; simp [e] at len)
  simp only [List.length_cons,Nat.succ.injEq] at len
  obtain ⟨⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,⟨z,o⟩,rfl⟩ := List.length_eq_four.mp len
  rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,hs,_,ps,_,hl,hz,_,pz,_,ho,_⟩
  cases slots
  rename_i h₁ slots
  cases slots
  rename_i h₂ slots
  cases slots
  rename_i h₃ slots
  cases slots
  rename_i h₄ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,
    ← h₁.2.2.2 rfl]
  refine no_weird pp pq pr ps pz hp (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · unfold B
    simp only [mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h₂.2.2.1)
      (Nat.mul_dvd_mul (dvd_pow_self 41 (Nat.ne_of_gt h₃.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self 67 (Nat.ne_of_gt h₄.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self p hi.ne')
      (Nat.mul_dvd_mul (dvd_pow_self q hj.ne')
      (Nat.mul_dvd_mul (dvd_pow_self r hk.ne') (Nat.mul_dvd_mul (dvd_pow_self s hl.ne') (dvd_pow_self z ho.ne'))))))))
  · refine ⟨_,rfl,?_⟩
    exact (smooth_pow (by decide : Nat.Prime 5) (by simp) _).mul
      ((smooth_pow (by decide : Nat.Prime 41) (by simp) _).mul
      ((smooth_pow (by decide : Nat.Prime 67) (by simp) _).mul
      ((smooth_pow pp (by simp) _).mul ((smooth_pow pq (by simp) _).mul
      ((smooth_pow pr (by simp) _).mul ((smooth_pow ps (by simp) _).mul
        (smooth_pow pz (by simp) _)))))))
  · have h : Restricted 1681 (3^4) (3^4) := Or.inr (dvd_refl _)
    rw [show B*p*q*r*s*z*25 = 3^4*(5^4*(41*(67*(p*(q*(r*(s*z))))))) by unfold B; ring]
    exact h.mul ((restricted_power (e := 4) (by decide : Nat.Prime 5) (by decide) _).mul
      ((limited (by decide : Nat.Prime 41) (by decide) _).mul
      ((limited (by decide : Nat.Prime 67) (by decide) _).mul
      ((limited pp (by omega) _).mul ((limited pq (by omega) _).mul
      ((limited pr (by omega) _).mul ((limited ps (by omega) _).mul (limited pz (by omega) _))))))))
