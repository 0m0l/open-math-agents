import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

/- The 11,29,37 branch of @AndrewRegnier's reduction.

Write n = B*p*q*r*s*m with four distinct tail primes. Deficiency of
proper divisors bounds m by AM–GM. To close gaps in a subset-sum
interval we sieve by the prefix divisor sum, then use the congruences
from one repeated prime power or from the least prime of a simple tail.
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

private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 27*p + 27 ≤ H) (cov : Covers b.divisors 27 H) :
    Covers (b*p).divisors 27 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-27)/p
  have jlo : 27 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 27).trans high)
  let i := 27 + (t-27)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-27) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-27) p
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

private def trial : ℕ := 1922760350154212639070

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 61 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59],
        0 < (y : ℕ) ∧ y < 61 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

private lemma parameter {P W C M v A w e K : ℕ}
    (eq : A*P+e = M*W) (lt : C*P < 10^21)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K+v)) : ∃ i < K, P = M*i+v ∧ W = A*i+w := by
  have d : A*P+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have g : A*v+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨w,cong⟩
  have j : P%M = v%M := Nat.ModEq.cancel_left_of_coprime cm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (d.trans g.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_add_div P M
  rw [j,add_comm] at h
  refine ⟨P/M,?_,h.symm,?_⟩
  · by_contra! l
    have low := (Nat.add_le_add_right (Nat.mul_le_mul_left M l) v).trans h.le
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


-- The multiplier p need not be coprime to b. The remainder i is below
-- 2p, so only p itself can collide with a scaled divisor. If it was
-- used, move it into the quotient before choosing the scaled subset.
private lemma rescale {b p H : ℕ} (bp : 0 < b) (lp : 27 ≤ p)
    (room : 27*p + 27 ≤ H) (cov : Covers b.divisors 27 H) :
    Covers (b*p).divisors 27 (H*p) := by
  intro t low high
  have pos : 0 < p := by omega
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-27)/p
  have jlo : 27 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 27).trans high)
  let i := 27 + (t-27)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-27) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-27) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  have lt : i < 2*p := by
    have := Nat.mod_lt (t-27) pos
    unfold i
    omega
  obtain ⟨T,hT,small,miss,k,kl,ku,eqk⟩ : ∃ T ⊆ b.divisors, (∑ d ∈ T, d) < 2*p ∧ p ∉ T ∧
      ∃ k, 27 ≤ k ∧ k ≤ H ∧ (∑ d ∈ T, d) + p*k = t := by
    by_cases used : p ∈ U
    · have e := sum_erase_add _ (fun d : ℕ => d) used
      have bound : j+1 ≤ H := by
        apply Nat.le_of_mul_le_mul_left _ pos
        rw [Nat.mul_succ,mul_comm p H]
        omega
      exact ⟨U.erase p,(erase_subset p U).trans hU,by omega,notMem_erase _ _,
        j+1,by omega,bound,by rw [Nat.mul_succ]; omega⟩
    · exact ⟨U,hU,by omega,used,j,jlo,jhi,by rw [eU]; exact eq⟩
  obtain ⟨V,hV,eV⟩ := cov k kl ku
  have disj : Disjoint T (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h₂
    have h := (single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h₁).trans_lt small
    rw [mul_comm 2] at h
    have rpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hV hr)).1 bp
    have := Nat.lt_of_mul_lt_mul_left h
    rw [show r = 1 by omega,mul_one] at h₁
    exact miss h₁
  refine ⟨T ∪ V.image (p * ·),union_subset (hT.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      ← mul_sum,eV,eqk]

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => geom p n + p^(n+1)

private lemma geom_eq (p n : ℕ) : geom p n = ∑ i ∈ range (n+1), p^i := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom,ih,← sum_range_succ]

private def B : ℕ := 9*49*11*29*37

private def seed : List ℕ := [1,3,7,9,11,21,29,33,37,49,63,77]

private def more : List ℕ :=
  [87,99,111,147,203,231,259,261,319,333,407,441,
   539,609,693,777,957,1073,1221,1421,1617,1813,1827,2233,
   2331,2849,2871,3219,3663,4263,4851,5439,6699,7511,8547,9657,
   11803,12789,15631,16317,19943,20097,22533,25641,35409,46893,52577,59829,
   67599,82621,106227,140679,157731,179487,247863,473193,578347,743589,1735041]

private lemma base_interval (t : ℕ) (ht : t ≤ 4850000) (low : 27 ≤ t ∨ (t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 26)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 4850000 ≤ chain 27 313 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^5 ||| 2^6 ||| 2^26) &&& (2^314-1)) = 2^314-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 313) (hl : 27 ≤ u ∨ (u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 26)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 314 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((yes|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 313
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 27 313 := fun u l r => hseed u r (.inl l)
  exact (grow 27 313 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

private def factor (a b c d : ℕ) := 7^a*11^b*29^c*37^d

private def total (a b c d : ℕ) :=
  13*geom 7 (2+a)*geom 11 (1+b)*geom 29 (1+c)*geom 37 (1+d)

private lemma prefix_sigma (a b c d : ℕ) : σ 1 (B*factor a b c d) = total a b c d := by
  have h₁ := (show Nat.Coprime 9 7 by decide).pow_right (2+a)
  have h₂ := ((show Nat.Coprime 9 11 by decide).mul_left
    ((show Nat.Coprime 7 11 by decide).pow_left (2+a))).pow_right (1+b)
  have h₃ := (((show Nat.Coprime 9 29 by decide).mul_left
    ((show Nat.Coprime 7 29 by decide).pow_left (2+a))).mul_left
    ((show Nat.Coprime 11 29 by decide).pow_left (1+b))).pow_right (1+c)
  have h₄ := ((((show Nat.Coprime 9 37 by decide).mul_left
    ((show Nat.Coprime 7 37 by decide).pow_left (2+a))).mul_left
    ((show Nat.Coprime 11 37 by decide).pow_left (1+b))).mul_left
    ((show Nat.Coprime 29 37 by decide).pow_left (1+c))).pow_right (1+d)
  rw [show B*factor a b c d = 9*7^(2+a)*11^(1+b)*29^(1+c)*37^(1+d) by unfold B factor; ring,
    isMultiplicative_sigma.map_mul_of_coprime h₄,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37),show 9 = 3^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  unfold total
  simp only [geom_eq]
  rw [show (∑ i ∈ range (2+1), 3^i : ℕ) = 13 by decide]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 61 ≤ p) : ¬p ∣ B := by
  unfold B
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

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
    (ps : s.Prime) (hp : 61 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 61 ≤ x → ¬x ∣ C)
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
    (ps : s.Prime) (hp : 61 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 61 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have lower := low pp pq pr ps hp hpq hqr hrs bp cp weight (by omega) eq prim
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 61 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 61 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 27 H) (hl : 4850000 ≤ H)
    (lp : p ≤ 150000) (lqq : q ≤ 10000000) (size : r ≤ 500000000) (small : s ≤ 900000000) : Covers (C*p*q*r*s).divisors 27 (H*p*q*r*s) := by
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
  have lr := Nat.mul_le_mul lq ((hp.trans hpq.le).trans hqr.le)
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

private lemma parts (a b c d : ℕ) :
    a ∣ a*b*c*d ∧ b ∣ a*b*c*d ∧ c ∣ a*b*c*d ∧ d ∣ a*b*c*d :=
  ⟨⟨b*c*d,by ring⟩,⟨a*c*d,by ring⟩,⟨a*b*d,by ring⟩,dvd_mul_left _ _⟩

private def Exceptional (C S t : ℕ) : Prop :=
    (t = 6 ∧ C = 1056639969 ∧ S = 2065315200) ∨
    (t = 6 ∧ C = 7396479783 ∧ S = 14462369688) ∨
    (t = 6 ∧ C = 200912542677 ∧ S = 394985077890) ∨
    (t = 6 ∧ C = 1446540117561 ∧ S = 2829481824000) ∨
    (t = 6 ∧ C = 888634213929 ∧ S = 1737001219200) ∨
    (t = 6 ∧ C = 127853436249 ∧ S = 251968454400) ∨
    (t = 6 ∧ C = 48496130991 ∧ S = 95470440000) ∨
    (t = 2 ∧ C = 1406387798739 ∧ S = 2771825108000) ∨
    (t = 6 ∧ C = 1406387798739 ∧ S = 2771825108000) ∨
    (t = 26 ∧ C = 1406387798739 ∧ S = 2771825108000) ∨
    (t = 6 ∧ C = 894974053743 ∧ S = 1764409101936) ∨
    (t = 6 ∧ C = 339472916937 ∧ S = 668531756100)

private instance (C S t : ℕ) : Decidable (Exceptional C S t) := by
  unfold Exceptional; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma exceptions {a b c d t : ℕ} (m : factor a b c d ≤ 400425)
    (g : Nat.gcd (2*(B*factor a b c d)) (total a b c d) ∣ t) (gap : t ∈ [2,5,6,26]) :
    Exceptional (B*factor a b c d) (total a b c d) t := by
  have cert : ∀ x ∈ List.range 7, ∀ y ∈ List.range 6, ∀ z ∈ List.range 4, ∀ w ∈ List.range 4,
      factor x y z w ≤ 400425 → ∀ v ∈ [2,5,6,26], Nat.gcd (2*(B*factor x y z w)) (total x y z w) ∣ v →
      Exceptional (B*factor x y z w) (total x y z w) v := by decide +kernel
  obtain ⟨a₁,b₁,c₁,d₁⟩ := parts (7^a) (11^b) (29^c) (37^d)
  have pos : 0 < factor a b c d := by unfold factor; positivity
  have ma : a < 7 := by
    by_contra! e
    exact (show ¬7^7 ≤ (400425 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos a₁).trans m))
  have mb : b < 6 := by
    by_contra! e
    exact (show ¬11^6 ≤ (400425 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos b₁).trans m))
  have mc : c < 4 := by
    by_contra! e
    exact (show ¬29^4 ≤ (400425 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos c₁).trans m))
  have md : d < 4 := by
    by_contra! e
    exact (show ¬37^4 ≤ (400425 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos d₁).trans m))
  exact cert a (List.mem_range.mpr ma) b (List.mem_range.mpr mb)
    c (List.mem_range.mpr mc) d (List.mem_range.mpr md) m t gap g

private def good (C S t e x v : ℕ) :=
  let A := 2*C*x^e
  let M := S*geom x e
  Nat.gcd M A ∣ t → v < M / M.gcd A ∧ M ∣ A*v+t ∧ 10^21 ≤ C*(x^e*v)

private instance (C S t e x v : ℕ) : Decidable (good C S t e x v) := by
  unfold good; infer_instance

private def checks (C S t e a : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, rs =>
    let x := a+n
    if x.gcd trial = 1 then
      match rs with
      | [] => false
      | r::rs => decide (good C S t e x r) && checks C S t e a n rs
    else checks C S t e a n rs

private lemma checks_good {C S t e a n x : ℕ} {rs : List ℕ} (h : checks C S t e a n rs = true)
    (left : a ≤ x) (right : x < a+n) (prime : x.gcd trial = 1) : ∃ r, good C S t e x r := by
  induction n generalizing rs with
  | zero => omega
  | succ n ih =>
    rw [checks.eq_def] at h
    dsimp only at h
    by_cases v : (a+n).gcd trial = 1
    · rw [if_pos v] at h
      cases rs with
      | nil => contradiction
      | cons r rs =>
        change (decide (good C S t e (a+n) r) && checks C S t e a n rs) = true at h
        obtain ⟨gg,more⟩ := Bool.and_eq_true_iff.mp h
        by_cases e : x = a+n
        · exact ⟨r,e.symm ▸ of_decide_eq_true gg⟩
        · exact ih more (by omega)
    · rw [if_neg v] at h
      have ne : x ≠ a+n := fun e => v (e ▸ prime)
      exact ih h (by omega)

private lemma force {x e T C S t : ℕ} {n : ℕ} {rs : List ℕ}
    (px : x.Prime) (lx : 61 ≤ x) (ux : x < 61+n) (ps : 0 < S)
    (dt : x^e ∣ T) (ds : σ 1 (x^e) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cert : checks C S t e 61 n rs = true) : False := by
  obtain ⟨v,ok⟩ := checks_good cert lx ux (no_small px lx)
  rw [sigma_one_apply_prime_pow px,← geom_eq] at ds
  obtain ⟨Y,hY⟩ := dt
  obtain ⟨W,hW⟩ := ds
  let A := 2*C*x^e
  let M := S*geom x e
  have hm : 0 < M := by
    have g : 0 < geom x e := by
      cases e with
      | zero => rw [geom]; decide
      | succ k => rw [geom]; have := px.pos; positivity
    exact Nat.mul_pos ps g
  have norm : A*Y+t = M*W := by
    unfold A M
    rw [hW,hY] at eq
    linarith only [eq]
  have cg : Nat.gcd M A ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M A) Y)).mpr
    rw [norm]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  obtain ⟨vr,d,hb⟩ : v < M / M.gcd A ∧ M ∣ A*v+t ∧ 10^21 ≤ C*(x^e*v) := ok cg
  have n₁ : A*Y+t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,norm⟩
  have n₂ : A*v+t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr d
  have j : Y%(M / M.gcd A) = v%(M / M.gcd A) := Nat.ModEq.cancel_left_div_gcd hm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (n₁.trans n₂.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_le Y (M / M.gcd A)
  rw [j] at h
  rw [hY] at lt
  exact lt.not_ge (hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))

set_option maxRecDepth 8000 in
private lemma test203 : checks 1056639969 2065315200 6 2 61 1912
  [0,1266755209781813,0,239536753230533,0,1087026990265237,0,830780433988253,
   0,1023153767833797,0,0,0,0,931669282346957,0,
   0,294218171104853,0,0,0,0,0,0,
   0,0,0,0,0,899554030694893,1003188029609173,0,
   578839661468957,0,0,604415554964917,0,0,834273751330277,0,
   0,0,555894421920277,0,0,0,0,457763402515517,
   0,821190937760693,0,603327423442573,579430213207357,0,0,0,
   0,691907131590253,217753534616613,0,0,302863680121277,0,0,
   0,0,0,0,0,0,148280500948717,0,
   425766640970197,0,0,0,0,544135110578997,0,360516646321853,
   0,0,213797187474733,447896764297637,0,187202640772613,0,0,
   44240879098253,0,0,521572824658997,1433732103173,0,0,0,
   0,113257809887597,491353748730717,0,0,201857266308237,0,119723958868533,
   0,432990990366277,0,350907949238813,0,0,0,132291438202373,
   0,251686632950157,0,211100391739573,0,0,0,0,
   0,138586678279213,0,0,0,0,0,25381566190277,
   0,0,0,165610377858317,0,2974128925893,0,228165154501357,
   0,256977149477973,0,292771945819293,0,54705982414653,0,37618773932877,
   0,237428177390333,0,0,0,111826010350637,0,230180488339053,
   0,126185708240997,0,0,0,0,3488043882357,0,
   19119129384997,0,181930773703853,0,0,189595354920237,0,0,
   0,21533987836733,0,155939220277813,0,0,138676124271397,0,
   0,47255446210773,0,11625174448557,0,0,0,0,
   3999277760717,0,0,0,0,24588051699837,88920925598277,0,
   0,0,14963542678677,0,0,0,0,55338701817293,
   61119454526773,68958853751757,0,0,0,21171279819293,8809700584917,0,
   13673599072853,0,49201970139613,0,0,0,0,0,
   3286806870133,0,0,0,0,11468220473117,0,0,
   0,0,14999769894557,0,0,0,0,0,
   0,28677725474253,0,16761746342437,0,21502883668333,0,0,
   0,0,19911413767837,20823942557413,0,10352495560253,0,0,
   14927033450997,0,0,0,13021418217957,0,0,0,
   0,7112265070997,2412505531117,0,0,0,0,0,
   0,1875901713333,0,2859471356477,0,0,0,2664605016613,
   0,1807980652653,1647712261717,0,0,939784320493,0,0] = true := by decide +kernel

set_option maxRecDepth 8000 in
private lemma test1421 : checks 7396479783 14462369688 6 2 61 221
  [153484802771499,0,0,0,0,34667863501883,125369634539139,0,
   99018030141307,0,0,95849657606063,0,0,0,56603829868819,
   0,0,0,0,51164565137663,33274149549887,0,0,
   0,0,0,0,19758442213155,0,26034009811371,0,
   0,0,7036660411119,0,5635485972219,512272350087,0,0,
   4088581514911,0,0] = true := by decide +kernel

private lemma no_repeat {C S t u x i T : ℕ} (px : x.Prime) (lx : 61 ≤ x) (ub : x^i ≤ u)
    (dt : x^(1+i) ∣ T) (ds : σ 1 (x^(1+i)) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cs : (C = 1056639969 ∧ S = 2065315200 ∧ t = 6 ∧ u ≤ 1972) ∨
        (C = 7396479783 ∧ S = 14462369688 ∧ t = 6 ∧ u ≤ 281) ∨ u < 61) : i = 0 := by
  by_contra h
  have ux := (Nat.le_self_pow h x).trans ub
  have b : u ≤ 1972 := by clear * - cs; omega
  have hi : i ≤ 1 := by
    by_contra! bad
    exact (show ¬61^2 ≤ 1972 by decide) (((Nat.pow_le_pow_left lx 2).trans
      (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans b))
  have : i = 1 := by omega
  subst i
  rcases cs with ⟨rfl,rfl,rfl,b⟩|⟨rfl,rfl,rfl,b⟩|b
  · exact force px lx (by omega) (by decide) dt ds eq lt test203
  · exact force px lx (by omega) (by decide) dt ds eq lt test1421
  · omega

private def Sieve (M v A w K : ℕ) := ∀ p ∈ List.range 201,
  61 ≤ p → Nat.gcd p trial = 1 → ∀ i ∈ List.range K, p ∣ M*i+v → ¬ p+1 ∣ 2*(A*i+w)

private instance (M v A w K : ℕ) : Decidable (Sieve M v A w K) := by
  unfold Sieve; infer_instance

set_option maxRecDepth 8000 in
private lemma pass203 : Sieve 5507507200 2118336413 352213323 135470782 172 := by decide +kernel

private lemma pass1421 : Sieve 38566319168 11490726971 2465493261 734586824 4 := by decide +kernel

private lemma obstruct {p q r s C S t M v A w e K : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 61 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21)
    (a : K = 0 ∨ S*201^4 ≤ 2*C*200^4)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K+v)) (cert : K = 0 ∨ Sieve M v A w K)
    {g : ℕ} (hg : 0 < g) (te : t = g*e) (ca : 2*C = g*A) (sm : 16*S = g*M) : False := by
  have aux (x m : ℕ) (hx : m ≤ x) : m*(x+1) ≤ (m+1)*x := by nlinarith
  have up : K ≠ 0 → p ≤ 200 := by
    intro ne
    replace a := a.resolve_left ne
    by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 200 bad.le) (aux q 200 (by omega)))
      (Nat.mul_le_mul (aux r 200 (by omega)) (aux s 200 (by omega)))
    linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) a,eq,ht]
  obtain ⟨x,hx⟩ := plus_two pp (by omega)
  obtain ⟨y,hy⟩ := plus_two pq (by omega)
  obtain ⟨z,hz⟩ := plus_two pr (by omega)
  obtain ⟨u,hu⟩ := plus_two ps (by omega)
  rw [hx,hy,hz,hu,ca,te] at eq
  have norm : A*(p*q*r*s)+e = M*(x*y*z*u) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [eq,congrArg (· * (x*y*z*u)) sm]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt cm mp cong vr limit
  have ne : K ≠ 0 := by omega
  apply cert.resolve_left ne p (List.mem_range.mpr (Nat.lt_succ_of_le (up ne))) hp
    (no_small pp hp) i (List.mem_range.mpr hi)
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [hx,← hW]; exact ⟨y*z*u,by ring⟩

private lemma plain {p q r s C S t : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 61 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : Exceptional C S t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21) : False := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 5507507200) (A := 352213323) (v := 2118336413) (w := 135470782) (K := 172) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr pass203)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 38566319168) (A := 2465493261) (v := 11490726971) (w := 734586824) (K := 4) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr pass1421)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 1053293541040) (A := 66970847559) (v := 956543423321) (w := 60819250561) (K := 0) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 7545284864000) (A := 482180039187) (v := 3090344699877) (w := 197487908720) (K := 0) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 4632003251200) (A := 296211404643) (v := 2640032787893) (w := 168827131156) (K := 0) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 671915878400) (A := 42617812083) (v := 624960266053) (w := 39639544226) (K := 0) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 254587840000) (A := 16165376997) (v := 31631899667) (w := 2008507489) (K := 0) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 22174600864000) (A := 1406387798739) (v := 18785727250341) (w := 1191454031455) (K := 0) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 22174600864000) (A := 1406387798739) (v := 12007980023023) (w := 761586496887) (K := 0) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 22174600864000) (A := 1406387798739) (v := 293844750433) (w := 18636622786) (K := 0) (e := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 4705090938496) (A := 298324684581) (v := 1306887597651) (w := 82862761942) (K := 0) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 1782751349600) (A := 113157638979) (v := 197278207381) (w := 12521957240) (K := 0) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)

set_option maxHeartbeats 1100000 in
private lemma gap {p q r s a b c d i j k l t T u : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 61 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (pu : 0 < u) (ms : factor a b c d*u ≤ 400425) (eu : u = p^i*q^j*r^k*s^l)
    (e : T = p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)) (cop : Nat.Coprime (B*factor a b c d) T)
    (lt : B*factor a b c d*T < 10^21) (eq : σ 1 (B*factor a b c d*T) = 2*(B*factor a b c d*T)+t) :
    t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 26 := by
  by_contra! bad
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,prefix_sigma] at eq
  have dg : Nat.gcd (2*(B*factor a b c d)) (total a b c d) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*(B*factor a b c d)) (total a b c d)) T)).mpr
    rw [mul_assoc 2,← eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have h := (Nat.le_mul_of_pos_right _ pu).trans ms
  have cases := exceptions h dg (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  have cs : (B*factor a b c d = 1056639969 ∧ total a b c d = 2065315200 ∧ t = 6 ∧ u ≤ 1972) ∨
       (B*factor a b c d = 7396479783 ∧ total a b c d = 14462369688 ∧ t = 6 ∧ u ≤ 281) ∨ u < 61 := by
    clear * - cases ms
    unfold B at *
    rcases cases with ⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩
    · rw [show factor a b c d = 203 by omega] at ms; omega
    · rw [show factor a b c d = 1421 by omega] at ms; omega
    · rw [show factor a b c d = 38599 by omega] at ms; omega
    · rw [show factor a b c d = 277907 by omega] at ms; omega
    · rw [show factor a b c d = 170723 by omega] at ms; omega
    · rw [show factor a b c d = 24563 by omega] at ms; omega
    · rw [show factor a b c d = 9317 by omega] at ms; omega
    · rw [show factor a b c d = 270193 by omega] at ms; omega
    · rw [show factor a b c d = 270193 by omega] at ms; omega
    · rw [show factor a b c d = 270193 by omega] at ms; omega
    · rw [show factor a b c d = 171941 by omega] at ms; omega
    · rw [show factor a b c d = 65219 by omega] at ms; omega
  obtain ⟨u₁,u₂,u₃,u₄⟩ := parts (p^i) (q^j) (r^k) (s^l)
  rw [← eu] at u₁ u₂ u₃ u₄
  obtain ⟨d₁,d₂,d₃,d₄⟩ := parts (p^(1+i)) (q^(1+j)) (r^(1+k)) (s^(1+l))
  rw [← e] at d₁ d₂ d₃ d₄
  obtain ⟨w₁,w₂,w₃,w₄⟩ := parts (σ 1 (p^(1+i))) (σ 1 (q^(1+j))) (σ 1 (r^(1+k))) (σ 1 (s^(1+l)))
  rw [← product_pow_sigma pp pq pr ps hpq hqr hrs,← e] at w₁ w₂ w₃ w₄
  have zero0 := no_repeat pp (by omega) (Nat.le_of_dvd pu u₁) d₁ w₁ eq lt cs
  have zero1 := no_repeat pq (by omega) (Nat.le_of_dvd pu u₂) d₂ w₂ eq lt cs
  have zero2 := no_repeat pr (by omega) (Nat.le_of_dvd pu u₃) d₃ w₃ eq lt cs
  have zero3 := no_repeat ps (by omega) (Nat.le_of_dvd pu u₄) d₄ w₄ eq lt cs
  rw [zero0,zero1,zero2,zero3,add_zero,pow_one,pow_one,pow_one,pow_one] at e
  rw [e,product_sigma pp pq pr ps hpq hqr hrs,← mul_assoc 2] at eq
  rw [e] at lt
  exact plain pp pq pr ps hp hpq hqr hrs cases eq lt

private lemma tail_coprime {p : ℕ} (pp : p.Prime) (hp : 61 ≤ p) (a b c d : ℕ) :
    Nat.Coprime (B*factor a b c d) p := by
  apply (pp.coprime_iff_not_dvd.mpr ?_).symm
  unfold factor
  simp only [pp.dvd_mul]
  rintro (h|((h|h)|h)|h)
  · exact coprime_B pp hp h
  · have := Nat.le_of_dvd (by decide : 0 < 7) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 29) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 37) (pp.dvd_of_dvd_pow h); omega

private lemma fill {n p q r s m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 61 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ms : m ≤ 400425) (pos : 0 < n) (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (lp : p ≤ 150000) (lqq : q ≤ 10000000)
    (size : r ≤ 500000000) (bound : s ≤ 900000000) (gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 26) :
    Reaches n.divisors t := by
  have div : B*p*q*r*s ∣ n := ⟨m,eqm⟩
  have ds : s^1 ∣ n := by rw [pow_one,eqm]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have bp : 0 < B := by decide
  have ls := ((hp.trans hpq.le).trans hqr.le).trans hrs.le
  by_cases h : t ≤ 4850000
  · apply (base_interval t h (.inr gapfree)).mono
    apply Nat.divisors_subset_of_dvd pos.ne'
    exact dvd_trans (by simp only [mul_assoc]; exact dvd_mul_right _ _) div
  have base : Covers B.divisors 27 4850000 := fun v l e => base_interval v e (.inl l)
  have cov := reach pp pq pr ps hp hpq hqr hrs bp coprime_B base le_rfl lp lqq size bound
  by_cases short : t ≤ 4850000*p*q*r*s
  · exact (cov t (by omega) short).mono (Nat.divisors_subset_of_dvd pos.ne' div)
  have lm : 27 ≤ m := by
    by_contra! l
    apply short
    apply bound_by_power pos prim eq eqm ps (by decide) ds
    rw [pow_one]
    clear * - l ls
    unfold B
    omega
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have room : 27*(m)+27 ≤ 4850000*p*q*r*s := by
    have low : 4850000*61 ≤ 4850000*p*q*r*s := by
      have qrs := Nat.le_mul_of_pos_right (4850000*p) (Nat.mul_pos (Nat.mul_pos pq' pr') ps')
      rw [← mul_assoc,← mul_assoc] at qrs
      exact (Nat.mul_le_mul_left _ hp).trans qrs
    omega
  have high := bound_by_power (H := 4850000*(m)) pos prim eq eqm ps (by decide) ds (by
    rw [pow_one,mul_assoc 4850000,mul_comm (m) s,← mul_assoc 4850000 s (m)]
    exact Nat.mul_le_mul_right (m) (show 2*B ≤ 4850000*s by clear * - ls; unfold B; omega))
  rw [eqm]
  exact rescale (by positivity) lm room cov t (by omega) (by linarith only [high])

set_option maxHeartbeats 1100000 in
private lemma no_weird {n p q r s a b c f i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 61 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^2*(7^a*(11^b*(29^c*(37^f*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l from hl)
  let d := factor w x y z
  let u := p^i*q^j*r^k*s^l
  let T := p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)
  have eqT : n = B*d*T := by rw [e]; unfold B d T factor; ring
  have eT : T = p*q*r*s*u := by unfold T u; simp only [pow_add,pow_one]; ring
  have eqm : n = B*p*q*r*s*(d*u) := by rw [eqT,eT]; ring
  have pu : 0 < u := by
    have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; unfold u; positivity
  have ms : d*u ≤ 400425 := mass (a := 37) pp pq pr ps hp hpq hqr hrs (by decide) coprime_B
    (by have hs : σ 1 B = 10136880 := by exact (prefix_sigma 0 0 0 0).trans (by decide)
        rw [hs]; decide) (by decide) (by decide) eqm lt prim
  have cop : Nat.Coprime (B*d) T := by
    have c₁ := tail_coprime pp hp w x y z
    have c₂ := tail_coprime pq (hp.trans hpq.le) w x y z
    have c₃ := tail_coprime pr ((hp.trans hpq.le).trans hqr.le) w x y z
    have c₄ := tail_coprime ps (((hp.trans hpq.le).trans hqr.le).trans hrs.le) w x y z
    exact (((c₁.pow_right (1+i)).mul_right (c₂.pow_right (1+j))).mul_right
      (c₃.pow_right (1+k))).mul_right (c₄.pow_right (1+l))
  have div : B*p*q*r*s ∣ n := ⟨d*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have bound : s ≤ 900000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h; unfold B at h; omega
  have lp : p ≤ 150000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h.le)
      (h.le.trans hpq.le)) (h.le.trans (hpq.le.trans hqr.le)))
      (h.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (show 10^21 ≤ B*150000*150000*150000*150000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have lqq : q ≤ 10000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp) h.le)
      (h.le.trans hqr.le)) (h.le.trans (hqr.le.trans hrs.le))
    exact (show 10^21 ≤ B*61*10000000*10000000*10000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have size : r ≤ 500000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
      (hp.trans hpq.le)) h.le) (h.le.trans hrs.le)
    exact (show 10^21 ≤ B*61*61*500000000*500000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 26 := by
    rw [eqT] at eq lt
    exact gap pp pq pr ps hp hpq hqr hrs (i := i) (j := j) (k := k) (l := l) (a := w) (b := x) (c := y) (d := z) (u := u) (T := T) pu ms rfl rfl cop lt eq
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
  have reached := fill pp pq pr ps hp hpq hqr hrs ms pos eq eqm prim lp lqq size bound gapfree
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    h₂.2.2.1 h₃.2.2.1 h₄.2.2.1 h₅.2.2.1 hi hj hk hl rfl
