import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/- The 19,23,29 branch of @AndrewRegnier's reduction.

Write n = B*p*q*r*s*m with four distinct tail primes. Deficiency of
proper divisors bounds m by AM–GM. To close gaps in a subset-sum
interval we sieve by the prefix divisor sum, then use the congruences
from one repeated prime power or from the two least primes of a simple tail.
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

private def trial : ℕ := 117288381359406970983270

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 63 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61],
        0 < (y : ℕ) ∧ y < 63 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61].prod by decide]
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
private lemma rescale {b p H : ℕ} (bp : 0 < b) (lp : 19 ≤ p)
    (room : 19*p + 19 ≤ H) (cov : Covers b.divisors 19 H) :
    Covers (b*p).divisors 19 (H*p) := by
  intro t low high
  have pos : 0 < p := by omega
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
  have lt : i < 2*p := by
    have := Nat.mod_lt (t-19) pos
    unfold i
    omega
  obtain ⟨T,hT,small,miss,k,kl,ku,eqk⟩ : ∃ T ⊆ b.divisors, (∑ d ∈ T, d) < 2*p ∧ p ∉ T ∧
      ∃ k, 19 ≤ k ∧ k ≤ H ∧ (∑ d ∈ T, d) + p*k = t := by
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

private def B : ℕ := 27*49*19*23*29

private def seed : List ℕ := [1,3,7,9,19,21,23,27,29,49,57,63,69,87,133]

private def more : List ℕ :=
  [147,161,171,189,203,207,261,399,437,441,483,513,
   551,609,621,667,783,931,1127,1197,1311,1323,1421,1449,
   1653,1827,2001,2793,3059,3381,3591,3857,3933,4263,4347,4669,
   4959,5481,6003,8379,9177,10143,11571,11799,12673,12789,14007,14877,
   18009,21413,25137,26999,27531,30429,32683,34713,38019,38367,42021,64239,
   80997,82593,88711,98049,104139,114057,126063,192717,242991,266133,294147,342171,
   578151,620977,728973,798399,882441,1862931,2395197,5588793]

private lemma base_interval (t : ℕ) (ht : t ≤ 15000000) (low : 19 ≤ t ∨ (t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 18)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 15000000 ≤ chain 19 578 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^5 ||| 2^6 ||| 2^14 ||| 2^15 ||| 2^18) &&& (2^579-1)) = 2^579-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 578) (hl : 19 ≤ u ∨ (u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 14 ∧ u ≠ 15 ∧ u ≠ 18)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 579 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((((yes|e)|e)|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 578
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 19 578 := fun u l r => hseed u r (.inl l)
  exact (grow 19 578 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

private def factor (a b c d : ℕ) := 7^a*19^b*23^c*29^d

private def total (a b c d : ℕ) :=
  40*geom 7 (2+a)*geom 19 (1+b)*geom 23 (1+c)*geom 29 (1+d)

private lemma prefix_sigma (a b c d : ℕ) : σ 1 (B*factor a b c d) = total a b c d := by
  have h₁ := (show Nat.Coprime 27 7 by decide).pow_right (2+a)
  have h₂ := ((show Nat.Coprime 27 19 by decide).mul_left
    ((show Nat.Coprime 7 19 by decide).pow_left (2+a))).pow_right (1+b)
  have h₃ := (((show Nat.Coprime 27 23 by decide).mul_left
    ((show Nat.Coprime 7 23 by decide).pow_left (2+a))).mul_left
    ((show Nat.Coprime 19 23 by decide).pow_left (1+b))).pow_right (1+c)
  have h₄ := ((((show Nat.Coprime 27 29 by decide).mul_left
    ((show Nat.Coprime 7 29 by decide).pow_left (2+a))).mul_left
    ((show Nat.Coprime 19 29 by decide).pow_left (1+b))).mul_left
    ((show Nat.Coprime 23 29 by decide).pow_left (1+c))).pow_right (1+d)
  rw [show B*factor a b c d = 27*7^(2+a)*19^(1+b)*23^(1+c)*29^(1+d) by unfold B factor; ring,
    isMultiplicative_sigma.map_mul_of_coprime h₄,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 23),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),show 27 = 3^3 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  unfold total
  simp only [geom_eq]
  rw [show (∑ i ∈ range (3+1), 3^i : ℕ) = 40 by decide]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 63 ≤ p) : ¬p ∣ B := by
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
    (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 63 ≤ x → ¬x ∣ C)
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
    (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 63 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have lower := low pp pq pr ps hp hpq hqr hrs bp cp weight (by omega) eq prim
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 63 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 19 H) (hl : 15000000 ≤ H)
    (lp : p ≤ 150000) (lqq : q ≤ 10000000) (size : r ≤ 500000000) (small : s ≤ 900000000) : Covers (C*p*q*r*s).divisors 19 (H*p*q*r*s) := by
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
    (t = 18 ∧ C = 117364653 ∧ S = 230400000) ∨
    (t = 6 ∧ C = 3403574937 ∧ S = 6689280000) ∨
    (t = 18 ∧ C = 3403574937 ∧ S = 6689280000) ∨
    (t = 18 ∧ C = 821552571 ∧ S = 1613376000) ∨
    (t = 18 ∧ C = 23825024559 ∧ S = 46841683200) ∨
    (t = 6 ∧ C = 23825024559 ∧ S = 46841683200) ∨
    (t = 18 ∧ C = 98703673173 ∧ S = 193996800000) ∨
    (t = 14 ∧ C = 78282223551 ∧ S = 154132160000) ∨
    (t = 18 ∧ C = 62085901437 ∧ S = 122112000000) ∨
    (t = 18 ∧ C = 64667923803 ∧ S = 127430784000) ∨
    (t = 18 ∧ C = 42368639733 ∧ S = 83404800000) ∨
    (t = 18 ∧ C = 805004154927 ∧ S = 1584702720000) ∨
    (t = 18 ∧ C = 690925712211 ∧ S = 1358462592000) ∨
    (t = 14 ∧ C = 547975564857 ∧ S = 1079310450400) ∨
    (t = 18 ∧ C = 434601310059 ∧ S = 855089280000) ∨
    (t = 18 ∧ C = 452675466621 ∧ S = 892334064960) ∨
    (t = 18 ∧ C = 296580478131 ∧ S = 584042112000) ∨
    (t = 18 ∧ C = 281792531853 ∧ S = 553420800000)

private instance (C S t : ℕ) : Decidable (Exceptional C S t) := by
  unfold Exceptional; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma exceptions {a b c d t : ℕ} (m : factor a b c d ≤ 52034)
    (g : Nat.gcd (2*(B*factor a b c d)) (total a b c d) ∣ t) (gap : t ∈ [2,5,6,14,15,18]) :
    Exceptional (B*factor a b c d) (total a b c d) t := by
  have cert : ∀ x ∈ List.range 6, ∀ y ∈ List.range 4, ∀ z ∈ List.range 4, ∀ w ∈ List.range 4,
      factor x y z w ≤ 52034 → ∀ v ∈ [2,5,6,14,15,18], Nat.gcd (2*(B*factor x y z w)) (total x y z w) ∣ v →
      Exceptional (B*factor x y z w) (total x y z w) v := by decide +kernel
  obtain ⟨a₁,b₁,c₁,d₁⟩ := parts (7^a) (19^b) (23^c) (29^d)
  have pos : 0 < factor a b c d := by unfold factor; positivity
  have ma : a < 6 := by
    by_contra! e
    exact (show ¬7^6 ≤ (52034 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos a₁).trans m))
  have mb : b < 4 := by
    by_contra! e
    exact (show ¬19^4 ≤ (52034 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos b₁).trans m))
  have mc : c < 4 := by
    by_contra! e
    exact (show ¬23^4 ≤ (52034 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos c₁).trans m))
  have md : d < 4 := by
    by_contra! e
    exact (show ¬29^4 ≤ (52034 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos d₁).trans m))
  exact cert a (List.mem_range.mpr ma) b (List.mem_range.mpr mb)
    c (List.mem_range.mpr mc) d (List.mem_range.mpr md) m t gap g

private def qs : List ℕ :=
  [67,71,73,79,83,89,97,101,103,107,109,113,
   127,131,137,139,149,151,157,163,167,173,179,181,
   191,193,197,199,211,223,227,229,233,239,241,251,
   257,263,269,271,277,281,283,293,307,311,313,317,
   331,337,347,349,353,359,367,373,379,383,389,397,
   401,409,419,421,431,433,439,443,449,457,461,463,
   467,479,487,491,499,503,509,521,523,541,547,557,
   563,569,571,577,587,593,599,601,607,613,617,619,
   631,641,643,647,653,659,661,673,677,683,691,701,
   709,719,727,733,739,743,751,757,761,769,773,787,
   797,809,811,821,823,827,829,839,853,857,859,863,
   877,881,883,887,907,911,919,929,937,941,947,953,
   967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,
   1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,
   1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,
   1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,
   1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,
   1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,
   1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,
   1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,
   1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,
   1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,
   1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,
   1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,
   2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,
   2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,
   2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,
   2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,
   2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,
   2477]

private def allQ : ℕ := 67762866768930087044946215568931780878166963372721369297188928063420244715188135580166776938302039023990959340748063411762271890048436361545853663187312094001429192465084019389582628174901485467017616637792517255305706717941905566548193335476061382688127450891095240503945110841388639000698845412144346007747206946254598199165763398784782054114016086949663802987624755838187776220879605502825066939482832194922640738701074360592355258613620223274909353442697635266962832424032756509777267750540102248613487188787034487111469920989524803507299381964083715866795980090312139629924206985467793245408778048554939238818631480210050878812355959379184578160474996834692191329249015831310048284391465091133295101750179425976877292683658837697242902114996947568705809380115717355472901200308894804146360418256516418301331673938616733293103419561997050491388849857044694742442303999522701278224526458861499281531991470065353971101489967686525749717133806974476783052215277629532996529725618433975760233315054978440208283108304307293710118129531

private lemma second_list {q : ℕ} (hq : q.Prime) (m : 63 ≤ q) (v : q ≤ 2500) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 2501, 63 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 2500 ∧ Nat.gcd y trial = 1 := by decide +kernel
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

-- For a fixed excess and prefix, P = M*i+v is the product of the tail
-- primes, and W = A*i+w is the product of their successors divided by the appropriate power of two.
-- Combine p ∣ P and p+1 ∣ 2W modulo p(p+1) before testing q.
private def safe (M v A w K p i : ℕ) : Prop :=
  let P := M*i+v
  let W := A*i+w
  i < K → ¬3 ∣ P → p*p ≤ Nat.gcd P allQ →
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
  (∀ i ∈ List.range 521, 63 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst) ∧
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

private lemma no_pair {p q i M v A w K J : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 63 ≤ p)
    (mp : p ≤ 520) (hpq : p < q) (mq : q ≤ 2500)
    {rows : List (ℕ × ℕ)} (hc : checked M v A w K J rows) (hi : i < K)
    (avoid : ¬3 ∣ M*i+v) (dp : p ∣ M*i+v) (dq : q ∣ M*i+v)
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

private def rows7_18 : List (ℕ × ℕ) :=
  [(67,367),(71,0),(73,1866),(79,1301),(83,0),(89,0),(97,0),(101,0),
   (103,5181),(107,0),(109,4071),(113,0),(127,5013),(131,0),(137,0),(139,0),
   (149,0),(151,0),(157,8394),(163,6749),(167,0),(173,0),(179,0),(181,0),
   (191,0),(193,9087),(197,0),(199,6381),(211,21437),(223,0),(227,0),(229,0),
   (233,0),(239,0),(241,17700),(251,0),(257,0),(263,0),(269,0),(271,30117),
   (277,3679),(281,0),(283,21259),(293,0),(307,0),(311,0),(313,10448),(317,0),
   (331,50379),(337,29101),(347,0),(349,0),(353,0),(359,0),(367,0),(373,52438),
   (379,0),(383,0),(389,0),(397,147),(401,0),(409,19131),(419,0),(421,63958),
   (431,0),(433,0),(439,53901),(443,0),(449,0),(457,90086),(461,0),(463,0),
   (467,0),(479,0),(487,101069),(491,0),(499,88781),(503,0),(509,0)]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 15000 in
private lemma sieve7_18 : checked 204800000 35732147 13040517 2275223 41604 19 rows7_18 := by decide +kernel

private def rows203_6 : List (ℕ × ℕ) :=
  [(67,0),(71,0),(73,514),(79,2203),(83,0),(89,0),(97,0),(101,0),
   (103,3383),(107,0),(109,2083),(113,0),(127,4499),(131,0),(137,0),(139,0),
   (149,0),(151,0),(157,3249),(163,10177),(167,0),(173,0),(179,0),(181,0),
   (191,0),(193,14137),(197,0),(199,12843),(211,2513),(223,0),(227,0),(229,0),
   (233,0),(239,0),(241,12379),(251,0),(257,0),(263,0),(269,0),(271,33499),
   (277,37635),(281,0),(283,21435),(293,0),(307,0),(311,0),(313,44619),(317,0),
   (331,27593),(337,54369),(347,0),(349,0),(353,0),(359,0),(367,0),(373,67533),
   (379,0),(383,0),(389,0),(397,76728),(401,0),(409,32973),(419,0),(421,82461),
   (431,0),(433,0),(439,15063),(443,0),(449,0),(457,50016),(461,0),(463,0),
   (467,0),(479,0),(487,34995),(491,0),(499,102443),(503,0),(509,0)]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 15000 in
private lemma sieve203_6 : checked 17838080000 2260037381 1134524979 143741303 17 1 rows203_6 := by decide +kernel

private def rows203_18 : List (ℕ × ℕ) :=
  [(67,0),(71,0),(73,1542),(79,289),(83,0),(89,0),(97,0),(101,554),
   (103,4793),(107,0),(109,254),(113,0),(127,5369),(131,991),(137,0),(139,0),
   (149,2779),(151,0),(157,9747),(163,3799),(167,0),(173,0),(179,0),(181,0),
   (191,1273),(193,4969),(197,0),(199,18629),(211,7539),(223,0),(227,0),(229,0),
   (233,0),(239,8969),(241,7976),(251,0),(257,6149),(263,11221),(269,0),(271,26785),
   (277,35899),(281,6939),(283,24119),(293,0),(307,0),(311,1673),(313,35575),(317,9871),
   (331,27833),(337,49201),(347,0),(349,0),(353,15116),(359,0),(367,0),(373,63097),
   (379,0),(383,7673),(389,23669),(397,72178),(401,4117),(409,15074),(419,0),(421,69721),
   (431,0),(433,0),(439,45189),(443,20819),(449,0),(457,45395),(461,0),(463,0),
   (467,0),(479,36489),(487,104985),(491,37911),(499,57829),(503,0),(509,12964)]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 15000 in
private lemma sieve203_18 : checked 17838080000 6780112143 1134524979 431223909 17 1 rows203_18 := by decide +kernel

private def rows49_18 : List (ℕ × ℕ) :=
  [(67,1903),(71,0),(73,307),(79,245),(83,0),(89,0),(97,0),(101,0),
   (103,389),(107,0),(109,5950),(113,0),(127,1133),(131,0),(137,0),(139,0),
   (149,0),(151,0),(157,11510),(163,10399),(167,0),(173,0),(179,0),(181,0),
   (191,0),(193,17599),(197,0),(199,4685),(211,17525),(223,0),(227,0),(229,0),
   (233,0),(239,0),(241,3090),(251,0),(257,0),(263,0),(269,0),(271,101),
   (277,27791),(281,0),(283,18275),(293,0),(307,0),(311,0),(313,10000),(317,0),
   (331,23609),(337,30120),(347,0),(349,0),(353,0),(359,0),(367,0),(373,58156),
   (379,0),(383,0),(389,0),(397,14738),(401,0),(409,51235),(419,0),(421,85460),
   (431,0),(433,0),(439,77725),(443,0),(449,0),(457,85829),(461,0),(463,0),
   (467,0),(479,0),(487,35661),(491,0),(499,119085),(503,0),(509,0)]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 15000 in
private lemma sieve49_18 : checked 1434112000 356556021 91283619 22695385 849 1 rows49_18 := by decide +kernel

private def rows1421_18 : List (ℕ × ℕ) :=
  [(67,0),(71,0),(73,480),(79,2309),(83,0),(89,0),(97,0),(101,1642),
   (103,2345),(107,0),(109,1314),(113,0),(127,269),(131,2711),(137,0),(139,0),
   (149,1429),(151,0),(157,3039),(163,7681),(167,0),(173,0),(179,0),(181,0),
   (191,5645),(193,4290),(197,0),(199,929),(211,15421),(223,0),(227,0),(229,0),
   (233,0),(239,2709),(241,10224),(251,0),(257,1221),(263,4009),(269,0),(271,6725),
   (277,16937),(281,12755),(283,31131),(293,0),(307,0),(311,8273),(313,43250),(317,14944),
   (331,27703),(337,36938),(347,0),(349,0),(353,14661),(359,0),(367,0),(373,16296),
   (379,0),(383,6541),(389,14734),(397,57343),(401,16830),(409,34864),(419,0),(421,35986),
   (431,0),(433,0),(439,86069),(443,31227),(449,0),(457,10715),(461,0),(463,0),
   (467,0),(479,10829),(487,17105),(491,21047),(499,9979),(503,0),(509,7694)]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 15000 in
private lemma sieve1421_18 : checked 124911155200 17513406649 7941674853 1113477663 1 1 rows1421_18 := by decide +kernel

private lemma obstruct {p q r s C S t M v A w e K J : ℕ} {rows : List (ℕ × ℕ)}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 63 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21)
    (a : S*521^4 ≤ 2*C*520^4) (b : S*(64*2501^3) ≤ 2*C*(63*2500^3) ∨ 1340595711 ≤ C)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K+v)) (cert : K = 0 ∨ checked M v A w K J rows)
    {g : ℕ} (hg : 0 < g) (te : t = g*e) (ca : 2*C = g*A) (sm : 16*S = g*M) : False := by
  have aux (x m : ℕ) (hx : m ≤ x) : m*(x+1) ≤ (m+1)*x := by nlinarith
  have up : p ≤ 520 := by
    by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 520 bad.le) (aux q 520 (by omega)))
      (Nat.mul_le_mul (aux r 520 (by omega)) (aux s 520 (by omega)))
    linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) a,eq,ht]
  have uq : q ≤ 2500 := by
    by_contra! bad
    rcases b with b|b
    · have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 63 hp) (aux q 2500 bad.le))
        (Nat.mul_le_mul (aux r 2500 (by omega)) (aux s 2500 (by omega)))
      linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) b,eq,ht]
    · have h : 2501 ≤ q := bad
      have lr := h.trans hqr.le
      have ls := lr.trans hrs.le
      have low := Nat.mul_le_mul b (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp h) lr) ls)
      exact (show ¬(1340595711 : ℕ)*(63*2501*2501*2501) < 10^21 by decide) (low.trans_lt lt)
  obtain ⟨x,hx⟩ := plus_two pp (by omega)
  obtain ⟨y,hy⟩ := plus_two pq (by omega)
  obtain ⟨z,hz⟩ := plus_two pr (by omega)
  obtain ⟨u,hu⟩ := plus_two ps (by omega)
  rw [hx,hy,hz,hu,ca,te] at eq
  have norm : A*(p*q*r*s)+e = M*(x*y*z*u) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [eq,congrArg (· * (x*y*z*u)) sm]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt cm mp cong vr limit
  have avoid : ¬3 ∣ p*q*r*s := by
    have c (x : ℕ) (px : x.Prime) (hx : 63 ≤ x) : ¬3 ∣ x := by
      intro d
      rcases (Nat.dvd_prime px).mp d with h|h <;> omega
    simp only [(by decide : Nat.Prime 3).dvd_mul]
    exact fun bad => by
      rcases bad with ((b|b)|b)|b
      · exact c p pp hp b
      · exact c q pq (by omega) b
      · exact c r pr (by omega) b
      · exact c s ps (by omega) b
  rw [hP] at avoid
  apply no_pair pp pq hp up hpq uq (cert.resolve_left (by omega)) hi avoid
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [hx,← hW]; exact ⟨y*z*u,by ring⟩
  · rw [hx,hy,← hW]; exact ⟨z*u,by ring⟩

set_option maxHeartbeats 1000000 in
private lemma plain {p q r s C S t : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : Exceptional C S t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21) : False := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 204800000) (A := 13040517) (v := 35732147) (w := 2275223) (K := 41604) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve7_18)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 17838080000) (A := 1134524979) (v := 2260037381) (w := 143741303) (K := 17) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve203_6)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 17838080000) (A := 1134524979) (v := 6780112143) (w := 431223909) (K := 17) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve203_18)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 1434112000) (A := 91283619) (v := 356556021) (w := 22695385) (K := 849) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve49_18)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 124911155200) (A := 7941674853) (v := 17513406649) (w := 1113477663) (K := 1) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve1421_18)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 124911155200) (A := 7941674853) (v := 89111905683) (w := 5665609123) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 172441600000) (A := 10967074797) (v := 92915683867) (w := 5909323822) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 176151040000) (A := 11183174793) (v := 138312822343) (w := 8780966995) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 14) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 108544000000) (A := 6898433493) (v := 56477248643) (w := 3589369690) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 113271808000) (A := 7185324867) (v := 69596763797) (w := 4414826305) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 74137600000) (A := 4707626637) (v := 42744298427) (w := 2714198974) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 1408624640000) (A := 89444906103) (v := 1265811266233) (w := 80376536543) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 1207522304000) (A := 76769523579) (v := 1141657595981) (w := 72582104234) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 1233497657600) (A := 78282223551) (v := 1169899443649) (w := 74246050826) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 14) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 760079360000) (A := 48289034451) (v := 283149686949) (w := 17988943928) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 793185835520) (A := 50297274069) (v := 63706049411) (w := 4039709843) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 519148544000) (A := 32953386459) (v := 147364934061) (w := 9354111995) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 491929600000) (A := 31310281317) (v := 166824499347) (w := 10618027468) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 18) (by decide) rfl (by decide) (by decide)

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
    (px : x.Prime) (lx : 63 ≤ x) (ux : x < 63+n) (ps : 0 < S)
    (dt : x^e ∣ T) (ds : σ 1 (x^e) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cert : checks C S t e 63 n rs = true) : False := by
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 1300000 in
private lemma test7_18_2 : checks 117364653 230400000 18 2 63 7371
  [288425322205123,0,0,0,0,0,0,0,
   6439973665547,0,0,0,83504337338963,0,0,0,
   0,13622329756923,61837781892683,0,0,0,386003950872667,0,
   0,497331649842507,0,0,123981601067963,0,0,389579053839027,
   0,0,0,1802571677443,0,0,328712148658483,0,
   0,0,0,345106610269403,0,575391513836227,0,60961931636427,
   423201713459563,108113164274147,0,0,0,20001846222643,27023789005867,0,
   0,82363059531987,0,227611903965083,546650638897323,0,0,0,
   0,0,37849675627363,0,0,0,203130171337363,0,
   0,295913286482323,0,0,0,227269953425083,0,559498919901987,
   0,402156151485867,209339671485523,0,46265973458307,0,0,54190367666227,
   0,0,0,0,0,0,0,0,
   0,157820755025883,0,0,0,386573393232547,0,0,
   0,115290670298627,0,69700742200603,0,33883675458947,0,0,
   0,0,130766195757683,0,0,399408261362243,0,0,
   0,0,0,0,318914792448907,0,0,0,
   0,332972454243587,0,0,0,401380957404067,0,0,
   225926345720123,0,0,210148207274347,480740155686163,0,0,0,
   321250087098563,434130846218003,0,0,0,187584565983867,0,0,
   427077965898283,0,0,9406248546843,0,0,0,0,
   196001249336827,0,0,0,0,25469529936707,0,0,
   0,0,0,387104075655283,0,0,0,0,
   0,0,215731415094427,130700613649163,0,0,275725598499043,0,
   0,0,0,0,439835609827267,0,260616605259723,0,
   0,0,0,359067508959803,0,0,0,142759899741963,
   0,85272506066947,0,0,0,0,0,0,
   372119102464187,0,206533525262923,0,0,0,0,0,
   0,0,210860169192803,0,0,0,0,0,
   0,0,203990161238787,0,73229784256043,0,0,325523522547107,
   0,235032248037227,0,0,292861187185427,382454350199003,0,201974127165147,
   0,0,30929130849643,0,0,0,0,0,
   0,0,60484438104323,0,0,0,274636613861203,0,
   94985301574827,25107041531747,0,318523666325323,0,0,329711194071387,0,
   265047021051283,0,0,74104950154867,0,0,328038354471563,0,
   0,0,0,0,0,48305570307123,0,299426138483067,
   0,36349057808883,0,0,0,0,0,0,
   317079610763763,313499827085027,0,0,0,0,205482463511507,0,
   0,0,0,304904524204683,0,0,0,303361829485243,
   0,0,0,0,269167884467603,0,0,30849029857627,
   130847761225027,0,0,0,272294579287907,185740283880443,0,0,
   0,47248297127123,0,0,0,159849566826403,0,169332356183163,
   0,0,0,85713760848147,33841325922523,0,0,69843888814867,
   253010755031283,148445121731387,119340688002467,0,0,0,0,158889894271747,
   0,0,174684744910363,0,0,0,0,259838435284323,
   0,0,0,0,194257731629643,0,0,0,
   0,238488703179003,0,0,23159148245427,0,0,35841476376347,
   0,0,0,0,156249604378787,69860662311483,0,77730307434443,
   0,0,0,0,0,0,0,161546428243507,
   160214172442923,0,85592416051667,0,23135983404187,0,0,179262945135187,
   0,0,0,143079840069923,0,0,0,0,
   31938043379803,0,0,109551808639723,0,0,0,0,
   0,148992909359787,69719002570067,0,0,0,77935224475347,0,
   0,17432297634427,0,20416776236003,0,0,123823260591307,0,
   181624087099083,0,0,0,41462628118843,0,0,1022520396707,
   0,0,162073110125827,0,156088368543363,0,48389188772747,0,
   0,0,304510593467,0,168626694718283,0,94415350923867,0,
   175526802899523,0,0,0,0,0,0,124561410334347,
   0,0,0,0,154940240664067,0,0,0,
   0,0,0,0,0,0,0,0,
   0,0,42867218474603,0,0,0,140955223276923,0,
   46870233582243,0,0,0,39524252908187,0,0,0,
   100555854382507,0,9730657798947,0,0,43163121510803,0,0,
   0,0,0,15532017801587,64348918845883,0,0,0,
   21893896528043,0,0,0,0,0,0,0,
   0,0,70965730689147,0,90293274545867,0,42312028641987,0,
   87407570952387,0,0,0,24146509102323,0,50895597357363,0,
   0,0,0,71554391677323,0,0,0,0,
   14674841391987,0,116367185002643,0,39693966473307,0,63272618414147,0,
   34077552176227,0,79455546289403,0,75913123976107,97995221353043,0,0,
   40267282170883,104028635478483,0,0,0,0,0,43118585885803,
   0,0,0,0,84710733948947,0,0,80279367782507,
   75365945558243,0,0,0,0,0,18089868529667,0,
   0,0,0,0,10181212274603,0,22300519958963,0,
   0,0,84069612785763,0,0,0,0,52280800818267,
   0,35175083453587,0,0,56241336539067,0,0,24320753534347,
   0,0,0,0,0,0,0,0,
   0,0,53291294600387,0,57119635291843,0,66514604757707,52885590997747,
   19913987487203,0,0,67066107976827,0,0,62642086024203,23313976513747,
   0,0,33791121271707,0,0,37264190729387,15883479285283,0,
   0,0,45987407926643,0,18562489356523,0,10044865511003,0,
   0,0,28266322269163,0,0,0,0,0,
   0,36547454674587,0,0,41523463437267,0,0,46286375559547,
   0,47092973057763,0,0,0,0,0,0,
   0,0,0,0,46373484570683,0,0,0,
   0,45415167226667,48404668031243,0,0,0,42891192959627,0,
   0,0,32268960865907,0,42365951034443,0,0,0,
   0,24770378562883,0,36124038301043,5740738162107,0,0,0,
   0,0,0,0,0,0,0,0,
   0,28567429020987,0,5945527012083,0,0,25139973359323,0,
   0,16829267904363,0,0,0,138667210363,0,0,
   2328191421747,0,31599900570323,0,19962591277467,0,28499554656387,24809780128083,
   0,0,0,0,5950929534307,1269909223147,0,0,
   5754338876563,0,0,0,0,0,0,0,
   0,13664430977123,0,3168756730043,0,0,0,0,
   9500768780443,0,4987899837907,0,0,4800510182627,2686952042603,0,
   15229795839947,0,0,3436701421507,0,0,195047585243,19836532362187,
   0,0,0,0,0,18499853583923,0,0,
   3316966937603,0,17464760697627,0,7335219738763,0,0,0,
   0,0,0,0,4192173858883,0,14490651901787,0,
   0,0,0,0,1228052693347,0,0,0,
   0,0,1936238471563,0,0,0,7712654667523,0,
   11252118329867,0,789419301283,0,8252693571387,0,1103580212467,0,
   1652888018707,0,3601891015363,0,0,0,0,0,
   310049311203,0,4158154060707,0,6417606220843,0,0,0,
   0,3423673952283,0,7355913449643,0,5527072502307,0,0,
   5156348124003,0,0,0,3659630062227,0,6229010816347,0,
   0,1173792856043,0,0,4183463513787,0,4638470216483,0,
   0,0,0,4666255246723,0,0,0,0,
   2795067342803,3881150954763,0,0,0,788793539963,0,0,
   0,0,571944841667,882256564187,76129503683,0,2080933450187,0,
   932953095667,0,0,1424742704507,0,2126219216947,0,0,
   0,0,0,336457872027,0,0,0,0,
   1349412684723,0,0,0,0,0,0,0,
   0,0,0,0,0,0,562007815403,0,
   532227728227,0,0,681912594427,0,328386766003,664716671147,0,
   0,0,0,138754031643,0,0,0,0,
   0,0,0,0,21506838843,2647716323,0,0,
   0,0,0,0,111143940827,0,127055513363,0,
   0,0,47160912747,0,70274292707,0,0,0,
   14233858467,0] = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 1300000 in
private lemma test7_18_3 : checks 117364653 230400000 18 3 63 24
  [0,1050726267773,1914143054891,0,1010074146569] = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 1300000 in
private lemma test203_6_2 : checks 3403574937 6689280000 6 2 63 194
  [21582177234381,0,0,0,0,20961395149789,0,0,
   0,0,0,0,0,0,20637369235389,20244620057429,
   0,0,0,0,0,0,1089456437021,0,
   6397209469349,0,0,0,10092422951181,0,7406610770261,0,
   0,0,3084720142741,0] = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 1300000 in
private lemma test203_18_2 : checks 3403574937 6689280000 18 2 63 194
  [64746531703143,9824593425903,0,0,15572946346023,5181341289367,17884526930767,13758035068983,
   13041837329343,0,0,0,26344296263,0,28350875066167,29453672012287,
   0,4846996640407,0,0,2016043088583,0,3268369311063,2207659543567,
   4828629368047,0,0,3403637747327,7304051573543,9360190927,4357224950783,0,
   0,617369471967,3553778988223,0] = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 1300000 in
private lemma test49_18_2 : checks 821552571 1613376000 18 2 63 999
  [0,0,26298077415621,0,0,0,0,0,
   73468383420509,0,0,0,288193034789,0,65208576597981,0,
   24833695438469,0,33552137239341,0,48626921113781,0,64465689662101,0,
   35038237303909,0,0,0,0,0,26219541257029,0,
   35253765268101,0,38223927407549,0,0,0,0,10647763515469,
   0,46696919141949,0,20265697904901,0,0,569835615429,0,
   0,0,41814224125461,0,24947227748621,0,0,39786021457149,
   0,0,16508027962541,0,36598952888069,0,0,0,
   0,28010895476389,0,0,0,0,18157173295829,26029009062109,
   0,0,0,1732647433709,0,0,0,0,
   16905492993381,3707502425741,10926710829669,0,20239334419741,0,5390718291381,0,
   0,8571941003501,0,16668260194421,0,0,0,0,
   0,2025488486861,0,0,0,0,11036843718389,0,
   0,0,0,0,0,0,0,0,
   0,0,0,0,239380645629,0,4193045995461,0,
   0,617371038061,0,5302367325429,787489513021,0,0,0,
   0,4145712591949,0,0,0,0,0,0,
   0,0,1848747541549,2427196517189,0,0,0,0,
   0,0,229638949261,0,1136542421909,0,0,0,
   470572445821,0,156233068101,0,0,0,254866875781,0] = true := by decide +kernel

private lemma no_repeat {C S t u x i T : ℕ} (px : x.Prime) (lx : 63 ≤ x) (ub : x^i ≤ u)
    (dt : x^(1+i) ∣ T) (ds : σ 1 (x^(1+i)) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cs : (C = 117364653 ∧ S = 230400000 ∧ t = 18 ∧ u ≤ 7433) ∨
        (C = 3403574937 ∧ S = 6689280000 ∧ (t = 6 ∨ t = 18) ∧ u ≤ 256) ∨
        (C = 821552571 ∧ S = 1613376000 ∧ t = 18 ∧ u ≤ 1061) ∨ u < 63) : i = 0 := by
  by_contra h
  have ux := (Nat.le_self_pow h x).trans ub
  have small (u' : u ≤ 1061) : i = 1 := by
    have hi : i ≤ 1 := by
      by_contra! bad
      exact (show ¬63^2 ≤ 1061 by decide) (((Nat.pow_le_pow_left lx 2).trans
        (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans u'))
    omega
  rcases cs with ⟨rfl,rfl,rfl,b⟩|⟨rfl,rfl,et,b⟩|⟨rfl,rfl,rfl,b⟩|b
  · have hi : i ≤ 2 := by
      by_contra! bad
      exact (show ¬63^3 ≤ 7433 by decide) (((Nat.pow_le_pow_left lx 3).trans
        (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans b))
    have choices : i = 1 ∨ i = 2 := by omega
    rcases choices with rfl|rfl
    · exact force px lx (by omega) (by decide) dt ds eq lt test7_18_2
    have xu : x ≤ 86 := by
      by_contra! e
      exact (show ¬87^2 ≤ 7433 by decide) ((Nat.pow_le_pow_left e 2).trans (ub.trans b))
    exact force px lx (by omega) (by decide) dt ds eq lt test7_18_3
  · have := small (by omega)
    subst i
    rcases et with rfl|rfl
    · exact force px lx (by omega) (by decide) dt ds eq lt test203_6_2
    · exact force px lx (by omega) (by decide) dt ds eq lt test203_18_2
  · have := small b
    subst i
    exact force px lx (by omega) (by decide) dt ds eq lt test49_18_2
  · omega

set_option maxHeartbeats 1100000 in
private lemma gap {p q r s a b c d i j k l t T u : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (pu : 0 < u) (ms : factor a b c d*u ≤ 52034) (eu : u = p^i*q^j*r^k*s^l)
    (e : T = p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)) (cop : Nat.Coprime (B*factor a b c d) T)
    (lt : B*factor a b c d*T < 10^21) (eq : σ 1 (B*factor a b c d*T) = 2*(B*factor a b c d*T)+t) :
    t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 18 := by
  by_contra! bad
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,prefix_sigma] at eq
  have dg : Nat.gcd (2*(B*factor a b c d)) (total a b c d) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*(B*factor a b c d)) (total a b c d)) T)).mpr
    rw [mul_assoc 2,← eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have h := (Nat.le_mul_of_pos_right _ pu).trans ms
  have cases := exceptions h dg (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  have cs : (B*factor a b c d = 117364653 ∧ total a b c d = 230400000 ∧ t = 18 ∧ u ≤ 7433) ∨
        (B*factor a b c d = 3403574937 ∧ total a b c d = 6689280000 ∧ (t = 6 ∨ t = 18) ∧ u ≤ 256) ∨
        (B*factor a b c d = 821552571 ∧ total a b c d = 1613376000 ∧ t = 18 ∧ u ≤ 1061) ∨ u < 63 := by
    clear * - cases ms
    unfold B at *
    rcases cases with ⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩
    · rw [show factor a b c d = 7 by omega] at ms; omega
    · rw [show factor a b c d = 203 by omega] at ms; omega
    · rw [show factor a b c d = 203 by omega] at ms; omega
    · rw [show factor a b c d = 49 by omega] at ms; omega
    · rw [show factor a b c d = 1421 by omega] at ms; omega
    · rw [show factor a b c d = 1421 by omega] at ms; omega
    · rw [show factor a b c d = 5887 by omega] at ms; omega
    · rw [show factor a b c d = 4669 by omega] at ms; omega
    · rw [show factor a b c d = 3703 by omega] at ms; omega
    · rw [show factor a b c d = 3857 by omega] at ms; omega
    · rw [show factor a b c d = 2527 by omega] at ms; omega
    · rw [show factor a b c d = 48013 by omega] at ms; omega
    · rw [show factor a b c d = 41209 by omega] at ms; omega
    · rw [show factor a b c d = 32683 by omega] at ms; omega
    · rw [show factor a b c d = 25921 by omega] at ms; omega
    · rw [show factor a b c d = 26999 by omega] at ms; omega
    · rw [show factor a b c d = 17689 by omega] at ms; omega
    · rw [show factor a b c d = 16807 by omega] at ms; omega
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

private lemma tail_coprime {p : ℕ} (pp : p.Prime) (hp : 63 ≤ p) (a b c d : ℕ) :
    Nat.Coprime (B*factor a b c d) p := by
  apply (pp.coprime_iff_not_dvd.mpr ?_).symm
  unfold factor
  simp only [pp.dvd_mul]
  rintro (h|((h|h)|h)|h)
  · exact coprime_B pp hp h
  · have := Nat.le_of_dvd (by decide : 0 < 7) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 19) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 23) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 29) (pp.dvd_of_dvd_pow h); omega

private lemma fill {n p q r s m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ms : m ≤ 52034) (pos : 0 < n) (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (lp : p ≤ 150000) (lqq : q ≤ 10000000)
    (size : r ≤ 500000000) (bound : s ≤ 900000000) (gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 18) :
    Reaches n.divisors t := by
  have div : B*p*q*r*s ∣ n := ⟨m,eqm⟩
  have ds : s^1 ∣ n := by rw [pow_one,eqm]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have bp : 0 < B := by decide
  have ls := ((hp.trans hpq.le).trans hqr.le).trans hrs.le
  by_cases h : t ≤ 15000000
  · apply (base_interval t h (.inr gapfree)).mono
    apply Nat.divisors_subset_of_dvd pos.ne'
    exact dvd_trans (by simp only [mul_assoc]; exact dvd_mul_right _ _) div
  have base : Covers B.divisors 19 15000000 := fun v l e => base_interval v e (.inl l)
  have cov := reach pp pq pr ps hp hpq hqr hrs bp coprime_B base le_rfl lp lqq size bound
  by_cases short : t ≤ 15000000*p*q*r*s
  · exact (cov t (by omega) short).mono (Nat.divisors_subset_of_dvd pos.ne' div)
  have lm : 19 ≤ m := by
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
  have room : 19*(m)+19 ≤ 15000000*p*q*r*s := by
    have low : 15000000*63 ≤ 15000000*p*q*r*s := by
      have qrs := Nat.le_mul_of_pos_right (15000000*p) (Nat.mul_pos (Nat.mul_pos pq' pr') ps')
      rw [← mul_assoc,← mul_assoc] at qrs
      exact (Nat.mul_le_mul_left _ hp).trans qrs
    omega
  have high := bound_by_power (H := 15000000*(m)) pos prim eq eqm ps (by decide) ds (by
    rw [pow_one,mul_assoc 15000000,mul_comm (m) s,← mul_assoc 15000000 s (m)]
    exact Nat.mul_le_mul_right (m) (show 2*B ≤ 15000000*s by clear * - ls; unfold B; omega))
  rw [eqm]
  exact rescale (by positivity) lm room cov t (by omega) (by linarith only [high])

set_option maxHeartbeats 1100000 in
private lemma no_weird {n p q r s a b c f i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^3*(7^a*(19^b*(23^c*(29^f*(p^i*(q^j*(r^k*s^l))))))))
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
  have ms : d*u ≤ 52034 := mass (a := 46) pp pq pr ps hp hpq hqr hrs (by decide) coprime_B
    (by have hs : σ 1 B = 32832000 := by exact (prefix_sigma 0 0 0 0).trans (by decide)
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
    exact (show 10^21 ≤ B*63*10000000*10000000*10000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have size : r ≤ 500000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
      (hp.trans hpq.le)) h.le) (h.le.trans hrs.le)
    exact (show 10^21 ≤ B*63*63*500000000*500000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 18 := by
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
