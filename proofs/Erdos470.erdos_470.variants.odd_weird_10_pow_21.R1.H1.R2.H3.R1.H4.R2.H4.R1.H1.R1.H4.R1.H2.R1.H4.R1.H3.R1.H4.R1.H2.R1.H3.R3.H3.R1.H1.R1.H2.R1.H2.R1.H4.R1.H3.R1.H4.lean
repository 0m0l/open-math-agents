import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

/- The 37,43 branch of @AndrewRegnier's reduction.

AM-GM bounds the extra multiplier by 77. It can be 1, 5, 25, 37 or 43.
The third and fifth powers of 5 have divisor sum divisible by 3.
For the fourth power, if the excess
were 2, the five tail primes would give a product in a fixed residue
class and two simultaneous divisibility conditions on the divisor
sum. The finite sieve below excludes all such products.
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
  [1,3,5,9,15,25,27,37,43,45,
   75,81,111,125,129,135,185]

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

private def B : ℕ := 81*125*37*43

private def more : List ℕ :=
  [215,225,333,375,387,405,555,645,
   675,925,999,1075,1125,1161,1591,1665,
   1935,2025,2775,2997,3225,3375,3483,4625,
   4773,4995,5375,5805,7955,8325,9675,10125,
   13875,14319,14985,16125,17415,23865,24975,29025,
   39775,41625,42957,48375,71595,74925,87075,119325,
   124875,128871,145125,198875,214785,357975,374625,435375,
   596625,644355,1073925,1789875,3221775,5369625]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 12000000) (low : 23 ≤ t ∨ (t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 12000000 ≤ chain 23 744 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^7 ||| 2^11 ||| 2^22) &&& (2^745-1)) = 2^745-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 744) (hl : 23 ≤ u ∨ (u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 745 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((yes|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 744
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 23 744 := fun u l r => hseed u r (.inl l)
  exact (grow 23 744 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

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

private lemma sigma_base : σ 1 B = 31560672 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*125*37) 43),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*125) 37),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 125),
    sigma_prime (by decide : Nat.Prime 37),sigma_prime (by decide : Nat.Prime 43),
    show 81 = 3^4 by rfl,show 125 = 5^3 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 127 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 81 = 3^4 by rfl,show 125 = 5^3 by rfl]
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
    σ 1 (3^4*5^a*37^b*43^c) = 121 * σ 1 (5^a) * σ 1 (37^b) * σ 1 (43^c) := by
  have h₁ := ((by decide : Nat.Coprime (3^4) 5).pow_right a)
  have h₂ := ((by decide : Nat.Coprime (3^4) 37).mul_left
    ((by decide : Nat.Coprime 5 37).pow_left a)).pow_right b
  have h₃ := (((by decide : Nat.Coprime (3^4) 43).mul_left
    ((by decide : Nat.Coprime 5 43).pow_left a)).mul_left
    ((by decide : Nat.Coprime 37 43).pow_left b)).pow_right c
  rw [isMultiplicative_sigma.map_mul_of_coprime h₃,
      isMultiplicative_sigma.map_mul_of_coprime h₂,
      isMultiplicative_sigma.map_mul_of_coprime h₁,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  norm_num [sum_range_succ]

private lemma sigma_m5 : σ 1 (B*5) = 158005672 := by
  have h := sigma_exps 4 1 1
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 43)] at h
  rw [show B*5 = 3^4*5^4*37^1*43^1 by rfl,h]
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
    (ps : s.Prime) (pz : z.Prime) (hp : 127 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 127 ≤ x → ¬x ∣ C)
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


private def Factors (tail : List ℕ) (m : ℕ) :=
  ∀ d : ℕ, d.Prime → d ∣ m → d = 5 ∨ d = 37 ∨ d = 43 ∨ d ∈ tail

private lemma Factors.mul {s : List ℕ} {a b : ℕ} (x : Factors s a) (y : Factors s b) : Factors s (a*b) := by
  intro d pd dv
  exact (pd.dvd_mul.mp dv).elim (x _ pd) (y _ pd)

private lemma smooth_pow {s : List ℕ} {q : ℕ} (pq : q.Prime)
    (hq : q = 5 ∨ q = 37 ∨ q = 43 ∨ q ∈ s) (e : ℕ) : Factors s (q^e) := by
  intro d pd dv
  have e := (pq.eq_one_or_self_of_dvd d (pd.dvd_of_dvd_pow dv)).resolve_left pd.ne_one
  exact e.symm ▸ hq

private lemma five_cases {p q r s z a : ℕ} (hp : 127 ≤ p) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hsz : s < z) (la : a ≤ 77)
    (cm : Factors [p,q,r,s,z] a) : (a = 1 ∨ a = 37 ∨ a = 43) ∨ a = 25 ∨ a = 5 := by
  let ds : List ℕ := [2,3,7,11,13,17,19,23,29,31,41,47,53,59,61,67,71,73]
  have check : ∀ k ∈ List.range 78, (∀ d ∈ ds, ¬d ∣ k) → (k = 1 ∨ k = 37 ∨ k = 43) ∨ k = 25 ∨ k = 5 := by decide +kernel
  have primes : ∀ d ∈ ds, Nat.Prime d ∧ d ≠ 5 ∧ d ≠ 37 ∧ d ≠ 43 ∧ d < 127 := by decide +kernel
  apply check a (List.mem_range.mpr (by omega))
  intro d h dd
  obtain ⟨pd,u,v,w,y⟩ := primes d h
  have e := cm _ pd dd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e|e|e|e|e|e <;> omega

private def primes : List ℕ :=
  [127,131,137,139,149,151,157,163,167,173,179,181,
   191,193,197,199,211,223,227,229,233,239,241,251,
   257,263,269,271,277,281,283,293,307,311,313,317,
   331,337,347,349,353,359,367,373,379,383,389,397,
   401,409,419,421,431,433,439,443,449,457,461,463,
   467,479,487,491,499,503,509,521,523,541,547,557,
   563,569,571,577,587,593,599]

private def L : ℕ := 999466813565069135376627020306760944527850870383150178899739095680764931698712036755463713810675882205056964596402645442183671215071519858487855333692835793846997890800936011451319069392015585725949

private lemma smallPrime {x : ℕ} (px : x.Prime) (hx : 127 ≤ x) (mx : x ≤ 600) :
    x ∈ primes ∧ x ∣ L := by
  have h : ∀ i ∈ List.range 601, 127 ≤ i → Nat.Prime i → i ∈ primes ∧ i ∣ L := by
    decide +kernel
  exact h x (List.mem_range.mpr (by omega)) hx px

-- When both small factors divide P, their product divides gcd(P,L).
-- Only then test the successor divisibilities against the full sum.
private def good (i : ℕ) :=
  let P := 2528090752*i+1003513017
  let S := 2*(80544375*P)+2
  16129 ≤ Nat.gcd P L → ∀ p ∈ primes, p ∣ P → 158005672*(p+1) ∣ S →
    ∀ q ∈ primes, p < q → q ∣ P → ¬158005672*(q+1) ∣ S

private instance (i : ℕ) : Decidable (good i) := by unfold good; infer_instance

private lemma sieve {i : ℕ} (hi : i < 4912) : good i := by
  have cert : ∀ a ∈ List.range 82, ∀ b ∈ List.range 60, good (60*a+b) := by
    decide +kernel
  simpa only [Nat.div_add_mod] using cert (i/60) (List.mem_range.mpr (by omega))
    (i%60) (List.mem_range.mpr (by omega))

private lemma obstruction {P p q : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 127 ≤ p)
    (hpq : p < q) (mq : q ≤ 600) (dp : p ∣ P) (dq : q ∣ P)
    (sp : 158005672*(p+1) ∣ 2*(80544375*P)+2) (sq : 158005672*(q+1) ∣ 2*(80544375*P)+2)
    (d : 2528090752 ∣ 80544375*P+1) (lt : 80544375*P < 10^21) : False := by
  have form : ∃ i < 4912, P = 2528090752*i+1003513017 := by
    clear * - d lt
    have e := dvd_mul_of_dvd_right d 1524577735
    rw [show 1524577735*(80544375*P+1) = P+1524577735+2528090752*(48572687*P) by ring] at e
    obtain ⟨k,hk⟩ := (Nat.dvd_add_iff_left (dvd_mul_right 2528090752 (48572687*P))).mpr e
    clear * - hk lt
    exact ⟨k-1, by omega, by omega⟩
  obtain ⟨i,hi,rfl⟩ := form
  obtain ⟨p₁,p₂⟩ := smallPrime pp hp (by omega)
  obtain ⟨q₁,q₂⟩ := smallPrime pq (by omega) mq
  have c : p.Coprime q := pp.coprime_iff_not_dvd.mpr (fun dvd =>
    hpq.ne ((pq.eq_one_or_self_of_dvd p dvd).resolve_left pp.ne_one))
  refine sieve hi ?_ p p₁ dp sp q q₁ hpq dq sq
  have dvd := Nat.dvd_gcd (c.mul_dvd_of_dvd_of_dvd dp dq) (c.mul_dvd_of_dvd_of_dvd p₂ q₂)
  exact (Nat.mul_le_mul hp (show 127 ≤ q by omega)).trans (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (by positivity)) dvd)

private lemma fourth {n p q r s z t : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 127 ≤ p) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hsz : s < z) (eq : σ 1 n = 2*n+t)
    (form : n = B*5*p*q*r*s*z) (lt : n < 10^21) :
    t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
  have c {x : ℕ} (px : x.Prime) (lx : 127 ≤ x) : ¬ x ∣ B*5 := by
    rw [px.dvd_mul]
    exact not_or.mpr ⟨coprime_B px lx, fun h => (Nat.le_of_dvd (by decide) h).not_gt (by omega)⟩
  have c₁ := (pp.coprime_iff_not_dvd.mpr (c pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (c pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (c pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (c ps (by omega)))))).symm
  have c₅ := (pz.coprime_iff_not_dvd.mpr (extend pz ps hsz (extend pz pr (by omega)
    (extend pz pq (by omega) (extend pz pp (by omega) (c pz (by omega))))))).symm
  have vs : σ 1 n = 158005672*(p+1)*(q+1)*(r+1)*(s+1)*(z+1) := by
    rw [form,isMultiplicative_sigma.map_mul_of_coprime c₅,sigma_prime pz,
      isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
      isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
      isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
      isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_m5]
  have un : ¬11 ∣ n := by
    rw [form]
    have x {a : ℕ} (pa : a.Prime) (la : 127 ≤ a) : ¬11 ∣ a :=
      fun d => (pa.eq_one_or_self_of_dvd 11 d).elim (by decide) (by omega)
    have l : Nat.Prime 11 := by decide
    simp only [l.dvd_mul,not_or]
    exact ⟨⟨⟨⟨⟨⟨by decide,by decide⟩,x pp hp⟩,x pq (by omega)⟩,x pr (by omega)⟩,
      x ps (by omega)⟩,x pz (by omega)⟩
  have eleven : ¬11 ∣ t := by
    intro ht
    have d : 11 ∣ σ 1 n := by
      rw [vs]; simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 11 ∣ 158005672) _
    rw [eq] at d
    exact un (((by decide : Nat.Prime 11).dvd_mul.mp ((Nat.dvd_add_iff_left ht).mpr d)).resolve_left (by decide))
  have two : 2 ∣ σ 1 n := by
    rw [vs]; simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 2 ∣ 158005672) _
  have e : t ≠ 2 := by
    intro h
    have mq : q ≤ 600 := by
      by_contra! bad
      have a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (B*5) hp) (show 601 ≤ q from bad)) (by omega : 601 ≤ r))
        (by omega : 601 ≤ s)) (by omega : 601 ≤ z)
      rw [form] at lt
      exact (show ¬ B*5*127*601*601*601*601 < 10^21 by decide) (a.trans_lt lt)
    have nprod : n = 80544375*(p*q*r*s*z) := by rw [form]; unfold B; ring
    have evenNext {x : ℕ} (px : x.Prime) (lx : 127 ≤ x) : 2 ∣ x+1 := by
      have := px.eq_two_or_odd
      omega
    have d : 2*2528090752 ∣ σ 1 n := by
      rw [vs,show 2*2528090752 = 158005672*2*2*2*2*2 by rfl]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (dvd_refl 158005672) (evenNext pp hp)) (evenNext pq (by omega)))
        (evenNext pr (by omega))) (evenNext ps (by omega))) (evenNext pz (by omega))
    have sp : 158005672*(p+1) ∣ σ 1 n := by
      rw [vs]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
    have sq : 158005672*(q+1) ∣ σ 1 n := by
      rw [vs,mul_right_comm 158005672 (p+1) (q+1)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
    rw [eq,h,nprod] at d sp sq
    rw [nprod] at lt
    refine obstruction pp pq hp hpq mq (by simp only [mul_assoc]; exact dvd_mul_right _ _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
      sp sq ?_ lt
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [mul_add,mul_one]
    exact d
  clear * - eq eleven two e
  omega

private lemma reach {p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 127 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (small : q ≤ 10000) (smallS : z ≤ 25000000) (t : ℕ) (ht : t ≤ 12000000*p*q*r*s*z) (dv : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    Reaches (B*p*q*r*s*z).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  have poz := pz.pos
  by_cases low : t ≤ 12000000
  · exact (base_interval t low (.inr dv)).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have nz := extend pz ps hsz (extend pz pr (by omega) (extend pz pq (by omega)
    (extend pz pp (by omega) (coprime_B pz (by omega)))))
  have a : Covers B.divisors 23 12000000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (12000000*p) poq
  have lower := Nat.mul_le_mul_left (12000000*p) (show 127 ≤ q by omega)
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (12000000*p*q) por
  have e := dilate (by positivity) ps ns (by omega) d
  have ls := Nat.le_mul_of_pos_right (12000000*p*q*r) pos'
  exact dilate (by positivity) pz nz (by omega) e t (by omega) ht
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


private lemma no_weird {n p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 127 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (div : B*p*q*r*s*z ∣ n) (co : ∃ u, n = 81*u ∧ Factors [p,q,r,s,z] u)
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
    exact (show ¬B*127*10001*10001*10001*10001 < 10^21 by decide)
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
  have ms : m ≤ 77 := mass (a := 48) pp pq pr ps pz hp hpq hqr hrs hsz bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have bot : 0 < B*p*q*r*s*z := by positivity
  have options : (m = 1 ∨ m = 37 ∨ m = 43) ∨ m = 25 ∨ m = 5 := by
    obtain ⟨u,eu,cu⟩ := co
    have d : m ∣ u := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 81)
      rw [← eu,eqm]
      refine Nat.mul_dvd_mul ?_ (dvd_refl _)
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 81 ∣ B) _
    exact five_cases hp hpq hqr hrs hsz ms (fun k pk hk => cu k pk (hk.trans d))
  have sm : m ≤ 43 := by omega
  have dv : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
    let D := 81*37*43*p*q*r*s*z
    have c {x : ℕ} (px : x.Prime) (l : 127 ≤ x) : Nat.Coprime 5 x :=
      (px.coprime_iff_not_dvd.mpr (fun dv => (Nat.le_of_dvd (by decide) dv).not_gt (by omega))).symm
    have cn : Nat.Coprime 5 D :=
      (((((by decide : Nat.Coprime 5 (81*37*43)).mul_right (c pp hp)).mul_right
        (c pq (by omega))).mul_right (c pr (by omega))).mul_right (c ps (by omega))).mul_right
        (c pz (by omega))
    have d₀ : 3 ∣ n := by rw [eqm]; simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide : 3 ∣ B) _
    have three (d₁ : 3 ∣ σ 1 n) : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
      rw [eq] at d₁
      clear * - d₀ d₁
      omega
    rcases options with h|h|h
    · have mc : Nat.Coprime 5 m := by rcases h with h|h|h <;> rw [h] <;> decide
      apply three
      rw [show n = 5^3*(D*m) by rw [eqm]; unfold B D; ring,
        isMultiplicative_sigma.map_mul_of_coprime ((cn.mul_right mc).pow_left 3),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      apply dvd_mul_of_dvd_left
      norm_num [sum_range_succ]
    · apply three
      rw [show n = 5^5*D by rw [eqm,h]; unfold B D; ring,
        isMultiplicative_sigma.map_mul_of_coprime (cn.pow_left 5),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      apply dvd_mul_of_dvd_left
      norm_num [sum_range_succ]
    exact fourth pp pq pr ps pz hp hpq hqr hrs hsz eq (by rw [eqm,h];ring) lt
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
  have up : t ≤ 12000000*p*q*r*s*z :=
    bound_by_power pos prim eq eqm pz (by decide) ds (by unfold B; rw [pow_one]; omega)
  have reached := (reach pp pq pr ps pz hp hpq hqr hrs hsz smallP small t up dv).mono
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  refine no_weird pp pq pr ps pz hp (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · unfold B
    simp only [mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h₂.2.2.1)
      (Nat.mul_dvd_mul (dvd_pow_self 37 (Nat.ne_of_gt h₃.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self 43 (Nat.ne_of_gt h₄.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self p hi.ne')
      (Nat.mul_dvd_mul (dvd_pow_self q hj.ne')
      (Nat.mul_dvd_mul (dvd_pow_self r hk.ne') (Nat.mul_dvd_mul (dvd_pow_self s hl.ne') (dvd_pow_self z ho.ne'))))))))
  · refine ⟨_,rfl,?_⟩
    exact (smooth_pow (by decide : Nat.Prime 5) (by simp) _).mul
      ((smooth_pow (by decide : Nat.Prime 37) (by simp) _).mul
      ((smooth_pow (by decide : Nat.Prime 43) (by simp) _).mul
      ((smooth_pow pp (by simp) _).mul ((smooth_pow pq (by simp) _).mul
      ((smooth_pow pr (by simp) _).mul ((smooth_pow ps (by simp) _).mul
        (smooth_pow pz (by simp) _)))))))
