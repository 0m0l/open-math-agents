import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

/- The 1171, 1373 branch

Every relevant abundance is a sum of distinct divisors. The starting interval
comes from the small divisors of the fixed prefix. Two independent dilations
extend it to cover all possible abundances, even with repeated prime factors.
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

private def seed : List ℕ := [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155,1171,1373,3513]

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

private def B : ℕ := 1155 * 1171 * 1373

private def more : List ℕ :=
  [4119,5855,6865,8197,9611,12881,15103,17565,20595,24591,28833,38643,40985,
   45309,48055,64405,75515,90167,105721,122955,144165,193215,226545,270501,317163,
   450835,528605,1352505,1585815,1607783,4823349,8038915,11254481,17685613,24116745,
   33763443,53056839,56272405,88428065,123799291,168817215,265284195,371397873,618996455]

private lemma seed_bits (t : ℕ) (ht : t ≤ 7203) (low : 1158 ≤ t ∨ (t%3 = 0 ∧ t%4 = 2)) :
    (mask seed).testBit t = true := by
  have cert : ((mask seed ||| 2^2 ||| 2^1147 ||| 2^1150 ||| 2^1151 ||| 2^1152 |||
      2^1153 ||| 2^1154 ||| 2^1157) &&& (2^7204-1)) = 2^7204-1 := by decide +kernel
  have bit := congrArg (fun n : ℕ => n.testBit t) cert
  have h : t < 7204 := by omega
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
  rcases bit with (((((((yes|e)|e)|e)|e)|e)|e)|e)|e <;> first | exact yes | omega

set_option maxRecDepth 4000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 1500000000)
    (low : 1158 ≤ t ∨ (t%3 = 0 ∧ t%4 = 2)) : Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    have cert : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
    exact fun d h => Nat.mem_divisors.mpr ⟨cert d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 7203) (hl : 1158 ≤ u ∨ (u%3 = 0 ∧ u%4 = 2)) :
      Reaches seed.toFinset u :=
    mask_sound seed (List.nodup_append.mp hd).2.1 u (seed_bits u hu hl)
  by_cases small : t ≤ 7203
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 1158 7203 := fun u l r => hseed u r (.inl l)
  exact (grow 1158 7203 seed more hd h (by decide) t (by omega)
    (ht.trans (by decide +kernel))).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 1158*p + 1158 ≤ H) (cov : Covers b.divisors 1158 H) :
    Covers (b*p).divisors 1158 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-1158)/p
  have jlo : 1158 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 1158).trans high)
  let i := 1158 + (t-1158)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-1158) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-1158) p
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

private lemma reach_excess {x y : ℕ} (hx : 1375 ≤ x) (hxy : x < y)
    (px : x.Prime) (py : y.Prime) (bound : B*x*y < 10^21)
    (t : ℕ) (ht : t ≤ 1500000000*x*y) (rules : t%3 = 0 ∧ t%4 = 2) :
    Reaches (B*x*y).divisors t := by
  have bp : 0 < B := by decide
  have hxx : B*x*x < 10^21 :=
    (Nat.mul_le_mul_left (B*x) hxy.le).trans_lt bound
  have sx : x < 1000000 := by
    by_contra! bad
    exact (by decide : ¬B*1000000*1000000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left B bad) bad).trans_lt hxx)
  have sy : y < 400000000 := by
    by_contra! bad
    exact (by decide : ¬B*1375*400000000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul_left B hx) bad).trans_lt bound)
  have small {q : ℕ} (hq : 1375 ≤ q) (pq : q.Prime) : ¬ q ∣ B := by
    unfold B
    simp only [pq.dvd_mul]
    rintro ((h|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have ny : ¬ y ∣ B*x := by
    rw [py.dvd_mul]
    exact not_or.mpr ⟨small (by omega) py, fun d => hxy.not_ge (Nat.le_of_dvd px.pos d)⟩
  by_cases low : t ≤ 1500000000
  · exact (base_interval t low (.inr rules)).mono
      (Nat.divisors_subset_of_dvd (Nat.mul_pos (Nat.mul_pos bp px.pos) py.pos).ne'
        (dvd_trans (dvd_mul_right B x) (dvd_mul_right _ y)))
  have base : Covers B.divisors 1158 1500000000 := fun u l r => base_interval u r (.inl l)
  have xcov := dilate bp px (small hx px) (by omega) base
  exact dilate (Nat.mul_pos bp px.pos) py ny (by omega) xcov t (by omega) ht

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

private lemma sigma_core : σ 1 1155 = 2304 := by
  rw [show 1155 = 3*5*7*11 by rfl,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3*5*7) 11),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3*5) 7),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 5)]
  have prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  rw [prime (by decide : Nat.Prime 3),prime (by decide : Nat.Prime 5),
    prime (by decide : Nat.Prime 7),prime (by decide : Nat.Prime 11)]
  rfl

private lemma arithmetic {n s q : ℕ} (a : 1155 ∣ n) (odd : n%2 = 1)
    (ab : n < s) (eq : s+n = 2304*q) :
    (s-n)%3 = 0 ∧ (s-n)%4 = 2 := by omega

set_option maxHeartbeats 500000 in
private lemma residue {n : ℕ} (a : 1155 ∣ n) (co : Nat.Coprime 1155 (n/1155))
    (odd : Odd n) (ab : n.Abundant) :
    let t := (∑ i ∈ n.properDivisors, i) - n
    t%3 = 0 ∧ t%4 = 2 := by
  have s : σ 1 n = 2304 * σ 1 (n/1155) := by
    calc
      _ = σ 1 (1155*(n/1155)) := by rw [Nat.mul_div_cancel' a]
      _ = _ := by
        rw [isMultiplicative_sigma.map_mul_of_coprime co,sigma_core]
  conv_lhs at s => rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rw [Nat.odd_iff] at odd
  exact arithmetic a odd ab s

private lemma no_weird {n x y : ℕ} (hx : 1375 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (div : B*x*y ∣ n) (odd : Odd n) (co : Nat.Coprime 1155 (n/1155))
    (cases : n = B*x*y ∨ ∃ p : ℕ, p.Prime ∧ 1171 ≤ p ∧ p^2 ∣ n)
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  have le := Nat.le_of_dvd pos div
  have pre : B ∣ n := dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) div
  have core : 1155 ∣ n := dvd_trans (by decide : 1155 ∣ B) pre
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold t
    omega
  have upper : t ≤ 1500000000*x*y := by
    rcases cases with same | ⟨p,pp,hp,hpow⟩
    · have a := excess_bound pos (by norm_num : Nat.Prime 1171) (e := 1) (by decide)
        (dvd_trans (by decide : 1171^1 ∣ B) pre) prim
      rw [eq] at a
      have aux : n = 1856989365 * (x*y) := by rw [same,mul_assoc B x y]; rfl
      rw [mul_assoc 1500000000]
      omega
    · have a := excess_bound pos pp (e := 2) (by decide) hpow prim
      rw [eq] at a
      have q : n / p^2 < 800000000000000 := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        exact (lt.trans (by decide : 10^21 < 800000000000000*1171^2)).trans_le
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2))
      have bot := Nat.mul_le_mul (Nat.mul_le_mul_left 1500000000 hx) (hx.trans hxy.le)
      omega
  obtain ⟨S,hS,hs⟩ := reach_excess hx hxy px py (le.trans_lt lt) t upper
    (residue core co odd weird.1)
  have sub : S ⊆ n.properDivisors := by
    intro d hd
    have d₀ := (Nat.mem_divisors.mp (hS hd)).1.trans div
    have d₁ := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [hs] at d₁
    have small : 1500000000*x*y < B*x*y := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (by decide) px.pos) py.pos
    exact Nat.mem_properDivisors.mpr ⟨d₀,(d₁.trans upper).trans_lt (small.trans_le le)⟩
  apply weird.2
  refine ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have add := sum_sdiff sub (f := fun i : ℕ => i)
  rw [hs] at add
  unfold t at add
  omega

private lemma finish {x y a b i j : ℕ} (hx : 1375 ≤ x) (hxy : x < y) (px : x.Prime)
    (py : y.Prime) (ox : Odd x) (oy : Odd y) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    let n := 1155 * (1171^a * 1373^b * x^i * y^j)
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n lt w prim
  have d₁ : 1171 ∣ 1171^a := dvd_pow_self _ (by omega)
  have d₂ : 1373 ∣ 1373^b := dvd_pow_self _ (by omega)
  have dx : x ∣ x^i := dvd_pow_self _ (by omega)
  have dy : y ∣ y^j := dvd_pow_self _ (by omega)
  have div : B*x*y ∣ n := by
    unfold B n
    simp only [mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul d₁
      (Nat.mul_dvd_mul d₂ (Nat.mul_dvd_mul dx dy)))
  have odd : Odd n := (by decide : Odd 1155).mul
    (((((by decide : Odd 1171).pow).mul (by decide : Odd 1373).pow).mul ox.pow).mul oy.pow)
  have cop : Nat.Coprime 1155 (n/1155) := by
    have cq {q : ℕ} (pq : q.Prime) (lq : 1155 < q) : Nat.Coprime 1155 q :=
      (pq.coprime_iff_not_dvd.mpr fun h => lq.not_ge (Nat.le_of_dvd (by decide) h)).symm
    unfold n
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 1155)]
    exact ((((by decide : Nat.Coprime 1155 1171).pow_right a).mul_right
      ((by decide : Nat.Coprime 1155 1373).pow_right b)).mul_right
      ((cq px (by omega)).pow_right i)).mul_right ((cq py (by omega)).pow_right j)
  refine no_weird hx hxy px py div odd cop ?_ lt w prim
  by_cases ha' : 2 ≤ a
  · exact .inr ⟨1171,by norm_num,by decide,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ ha') _) _) _) _⟩
  by_cases hb' : 2 ≤ b
  · exact .inr ⟨1373,by norm_num,by decide,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ hb') _) _) _) _⟩
  by_cases hi' : 2 ≤ i
  · exact .inr ⟨x,px,by omega,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ hi') _) _) _⟩
  by_cases hj' : 2 ≤ j
  · exact .inr ⟨y,py,by omega,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow _ hj') _) _⟩
  left
  unfold n B
  rw [show a = 1 by omega,show b = 1 by omega,show i = 1 by omega,show j = 1 by omega]
  simp only [pow_one,mul_assoc]

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨x,i⟩,⟨y,j⟩,rfl⟩ := List.length_eq_two.mp len
  rcases tail with ⟨hx,_,px,ox,hi,hy,_,py,oy,hj,_⟩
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
  rename_i h₆ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,← h₅.2.1,← h₆.2.1,
    ← h₁.2.2.2 rfl,← h₂.2.2.2 rfl,← h₃.2.2.2 rfl,← h₄.2.2.2 rfl,pow_one]
  have final := finish hx (by omega : x < y) px py ox oy h₅.2.2.1 h₆.2.2.1 hi hj
  simpa only [show 1155 = 3*5*7*11 by rfl,mul_assoc] using final
