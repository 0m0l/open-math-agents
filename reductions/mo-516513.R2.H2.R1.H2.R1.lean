import OMAReductions.R_mo_516513_R2_H2_R1

/-!
# Odd primitive abundance: 3 and 5 absent

Credit: @WahajAB, following @Draconna's interval ideas in mo-516513.R2.
The exact bitset proof is adapted from Hiphex's mo-516513.R2.H1.R1.
The six-prime bases admit repeated prime factors via p-free digit lists.
When 7 is present Euler masks force a smooth base at rank fifteen.
When 7 is absent a nine-prime base works through rank twenty-seven;
the interval extension uses 53 gap-free weights after the initial seed.
-/

namespace FiveFreeMath
namespace EightHalf
open Finset
/- Bitset test adapted from Hiphex, reductions/mo-516513.R2.H1.R1.lean
   (blob 291ec17cae4a609d974f33ecfd09fc766c533cf2). Here applied
   to repeated-prime p-free digit lists as well as full seeds. -/
theorem bit_rep {l : List ℕ} (hd : l.Nodup) {x : ℕ}
    (hx : (l.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ).testBit x = true) :
    ∃ s ⊆ l.toFinset, ∑ d ∈ s,d=x := by
  induction l generalizing x with
  | nil =>
    have hx0 : x=0 := by
      cases x with
      | zero => rfl
      | succ x => simp [Nat.testBit_succ] at hx
    subst x
    exact ⟨∅, empty_subset _, by simp⟩
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at hx
    have htail := (List.nodup_cons.mp hd).2
    rcases hx with hx | hx
    · obtain ⟨s,hs,hv⟩ := ih htail hx
      exact ⟨s,hs.trans (by simp),hv⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at hx
      have hax : a ≤ x := of_decide_eq_true hx.1
      obtain ⟨s,hs,hv⟩ := ih htail hx.2
      have ha : a ∉ s := fun hm => (List.nodup_cons.mp hd).1 (List.mem_toFinset.mp (hs hm))
      refine ⟨insert a s, ?_, ?_⟩
      · simpa using (insert_subset_insert a hs)
      · rw [sum_insert ha,hv]
        omega

theorem band (m p L w : ℕ) (l : List ℕ) (hn : 0 < m)
    (hd : l.Nodup) (hm : ∀ x ∈ l, x ∣ m ∧ ¬p ∣ x)
    (test : (((l.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ) >>> L) &&&
      ((1 <<< w) - 1)) = ((1 <<< w)-1)) :
    ∀ t, L ≤ t → t < L+w →
      ∃ s⊆m.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i=t := by
  intro x hlo hhi
  have hbit := congrArg (fun s : ℕ => s.testBit (x-L)) test
  rw [Nat.testBit_and,Nat.testBit_shiftRight, Nat.add_sub_of_le hlo,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] at hbit
  simp [show x-L < w by omega] at hbit
  obtain ⟨s,hs,hv⟩ := bit_rep hd hbit
  exact ⟨s,fun d h => Nat.mem_divisors.mpr ⟨(hm d (List.mem_toFinset.mp (hs h))).1,hn.ne'⟩,
    fun d h => (hm d (List.mem_toFinset.mp (hs h))).2,hv⟩

theorem select {p : ℕ} (hp : p.Prime) (l : List (ℕ × ℕ × List ℕ))
    (h : p ∣ (l.map Prod.fst).prod) (hpr : ∀ r ∈ l, r.1.Prime) :
    ∃ r ∈ l, r.1 = p := by
  induction l with
  | nil => exact False.elim <| hp.not_dvd_one (by simpa using h)
  | cons r l ih =>
    rw [List.map_cons,List.prod_cons,hp.dvd_mul] at h
    rcases h with h | h
    · exact ⟨r,List.mem_cons_self,((hpr r List.mem_cons_self).dvd_iff_eq hp.ne_one).mp h⟩
    · obtain ⟨s,hs,he⟩ := ih h (fun a ha => hpr a (List.mem_cons_of_mem _ ha))
      exact ⟨s,List.mem_cons_of_mem _ hs, he⟩

private theorem paste {b m p t : ℕ} (hm : b ∣ m) (h₀ : 0 < m) (hp : 0 < p)
    (s : Finset ℕ) (hs : s ⊆ m.divisors)
    (digit : ∃ r ⊆ Nat.divisors b, (∀ i ∈ r, ¬p ∣ i) ∧ ∑ i ∈ r, i=t) :
    ∃ u⊆(m*p).divisors, ∑ i ∈ u,i = p*(∑ i ∈ s,i)+t := by
  obtain ⟨r,hr,hp',hr'⟩ := digit
  have hd : Disjoint (s.image (p*·)) r := by
    apply disjoint_left.mpr
    intro i hi hir
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact hp' _ hir (dvd_mul_right _ _)
  refine ⟨s.image (p*·) ∪ r,union_subset ?_ ?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rw [mul_comm m]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hs hv)).1,
      (Nat.mul_pos hp h₀).ne'⟩
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hr hi)).1.trans
      (hm.trans (dvd_mul_right _ _)),(Nat.mul_pos h₀ hp).ne'⟩
  · rw [sum_union hd,hr',sum_image,← mul_sum]
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e

theorem extend {L m p b c : ℕ} (hm : b ∣ m) (h₀ : 0 < m) (hp : 0 < p)
    (old : ∀ t : ℕ, L ≤ t → t ≤ (m+1)/2 → ∃ s⊆m.divisors, ∑ i ∈ s,i=t)
    (digits : ∀ k : ℕ, c ≤ k → k < c+p →
      ∃ s⊆b.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i=k)
    (overlap : L*p+c ≤ (m+1)/2+1) :
    ∀ t : ℕ, L ≤ t → t ≤ (m*p+1)/2 → ∃ s⊆(m*p).divisors, ∑ i ∈ s,i=t := by
  intro t ht ht'
  by_cases small : t ≤ (m+1)/2
  · obtain ⟨s,hs,he⟩ := old t ht small
    refine ⟨s,?_,he⟩
    intro i hi
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hi)).1.trans (dvd_mul_right _ _),
      (Nat.mul_pos h₀ hp).ne'⟩
  have hc : c ≤ t := by omega
  have hu : L ≤ (t-c)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hv : (t-c)/p ≤ (m+1)/2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have hk := Nat.mul_le_mul_right p (show m ≤ 2*((m+1)/2) by omega)
    linarith only [show 2*t ≤ m*p+1 by omega, hk, Nat.sub_le t c, hp]
  obtain ⟨s,hs,he⟩ := old _ hu hv
  have ha := digits (c+(t-c)%p) (Nat.le_add_right _ _)
    (Nat.add_lt_add_left (Nat.mod_lt _ hp) c)
  obtain ⟨r,hr,eh⟩ := paste hm h₀ hp s hs ha
  rw [he] at eh
  exact ⟨r,hr,by have hl := Nat.mod_add_div (t-c) p; omega⟩

theorem repeated {b L K : ℕ}
    (seed : ∀ t : ℕ, L ≤ t → t ≤ (b+1)/2 → ∃ s⊆b.divisors, ∑ i ∈ s,i=t)
    (digits : ∀ p : ℕ, p.Prime → p ∣ b → ∃ c : ℕ, L*p+c ≤ (b+1)/2+1 ∧
      ∀ k : ℕ, c ≤ k → k < c+p → ∃ s⊆b.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i=k)
    (hl : 1 ≤ L) (overlap : L*K+L ≤ (b+1)/2+1)
    (n : ℕ) (hn : 0 < n) (hbn : b ∣ n) (hsm : ∀ p ∈ n.primeFactors, p ≤ K) :
    ∀ t : ℕ, L ≤ t → t ≤ (n+1)/2 → ∃ s⊆n.divisors, ∑ i ∈ s,i=t := by
  have dig (p : ℕ) (hp : p.Prime) (hpk : p ≤ K) :
      ∃ c : ℕ, L*p+c ≤ (b+1)/2+1 ∧
      ∀ k : ℕ, c ≤ k → k < c+p → ∃ s⊆b.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i=k := by
    by_cases h : p ∣ b
    · exact digits p hp h
    have hv := Nat.mul_le_mul_left L hpk
    have hu := Nat.le_mul_of_pos_left p hl
    refine ⟨L,by omega,?_⟩
    intro k kl ku
    obtain ⟨s,hs,he⟩ := seed k kl (by omega)
    exact ⟨s,hs,fun i hi hd => h (hd.trans (Nat.mem_divisors.mp (hs hi)).1),he⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r,rfl⟩ := hbn
    by_cases he : r = 1
    · rw [he,mul_one]
      exact seed
    have hp := Nat.minFac_prime he
    obtain ⟨u,hu⟩ := Nat.minFac_dvd r
    let m := b * u
    have heq : b*r=m*r.minFac := by
      calc b*r = b*(r.minFac*u) := congrArg (b*·) hu
           _ = m*r.minFac := by rw [mul_comm r.minFac,←mul_assoc]
    rw [heq] at hn hsm ⊢
    have hm : 0 < m := Nat.pos_of_mul_pos_right hn
    have hd : b ∣ m := dvd_mul_right _ _
    have ht : m < m*r.minFac := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hh := ih m (ht.trans_eq heq.symm) hm hd (by
      intro p h
      exact hsm p ((Nat.prime_of_mem_primeFactors h).mem_primeFactors
        ((Nat.dvd_of_mem_primeFactors h).trans (dvd_mul_right _ _)) hn.ne'))
    obtain ⟨c,hc,hdig⟩ := dig r.minFac hp
      (hsm _ (hp.mem_primeFactors (dvd_mul_left _ _) hn.ne'))
    have le := Nat.le_of_dvd hm hd
    exact extend hd hm hp.pos hh hdig (by omega)

theorem certificate (b L K : ℕ) (seed : List ℕ) (ds : List (ℕ × ℕ × List ℕ))
    (hb : 0 < b) (hl : 1 ≤ L) (ho : L*K+L ≤ (b+1)/2+1)
    (hs : seed.Nodup ∧ (∀ x ∈ seed, x ∣ b ∧ ¬0 ∣ x) ∧
      (((seed.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ) >>> L) &&&
      ((1 <<< ((b+1)/2-L+1)) - 1)) = ((1 <<< ((b+1)/2-L+1))-1))
    (hp : (ds.map Prod.fst).prod = b)
    (hw : ∀ r ∈ ds, r.1.Prime ∧ L*r.1+r.2.1 ≤ (b+1)/2+1 ∧ r.2.2.Nodup ∧
      (∀ x ∈ r.2.2, x ∣ b ∧ ¬r.1 ∣ x) ∧
      (((r.2.2.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ) >>> r.2.1) &&&
      ((1 <<< r.1) - 1)) = ((1 <<< r.1)-1)) :
    ∀ n : ℕ, 0 < n → b ∣ n → (∀ p ∈ n.primeFactors, p ≤ K) →
    ∀ t : ℕ, L ≤ t → t ≤ (n+1)/2 → ∃ s⊆n.divisors, ∑ i ∈ s,i=t := by
  refine repeated ?_ ?_ hl ho
  · intro t ht hu
    obtain ⟨s,hs',-,he⟩ := band b 0 L _ seed hb hs.1 hs.2.1 hs.2.2 t ht (by omega)
    exact ⟨s,hs',he⟩
  · intro p hpd hd
    obtain ⟨r,hr,rfl⟩ := select hpd ds (by rw [hp]; exact hd) (fun r h => (hw r h).1)
    obtain ⟨-,h₁,h₂,h₃,h₄⟩ := hw r hr
    exact ⟨r.2.1,h₁,band b _ _ _ _ hb h₂ h₃ h₄⟩

theorem fill (L U : ℕ) (seed tail : List ℕ)
    (valid : ∀ t, L ≤ t → t ≤ U → ∃ s⊆seed.toFinset, ∑d ∈ s,d=t)
    (hd : (tail++seed).Nodup)
    (h : (tail.foldr (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1)))
      (U,true)).2 = true) :
    ∀ t, L ≤ t → t ≤ (tail.foldr
      (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1))) (U,true)).1 →
      ∃ s⊆(tail++seed).toFinset, ∑d ∈ s,d=t := by
  induction tail with
  | nil => simpa using valid
  | cons d xs ih =>
    rw [List.cons_append,List.nodup_cons] at hd
    rw [List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    intro t hl hu
    rw [List.foldr_cons] at hu
    specialize ih hd.2 h.1
    let W := (xs.foldr (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1))) (U,true)).1
    have ho : L+d ≤ W+1 := h.2
    change t ≤ W+d at hu
    by_cases he : t ≤ W
    · obtain ⟨s,hs,hsum⟩ := ih t hl he
      exact ⟨s,hs.trans (by simp),hsum⟩
    · obtain ⟨s,hs,hsum⟩ := ih (t-d) (by omega) (show t-d ≤ W by omega)
      have hdn : d ∉ s := fun h' => hd.1 (List.mem_toFinset.mp (hs h'))
      refine ⟨insert d s,?_,?_⟩
      · simpa using insert_subset_insert d hs
      · rw [sum_insert hdn,hsum]
        omega

theorem fill_seed (b L U : ℕ) (seed tail : List ℕ) (hb : 0 < b)
    (test : (((seed.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ) >>> L) &&&
      ((1 <<< (U-L+1)) - 1)) = ((1 <<< (U-L+1))-1))
    (hd : (tail++seed).Nodup) (hm : ∀ d ∈ tail++seed,d ∣ b)
    (ht : (tail.foldr (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1)))
      (U,true)).2 = true)
    (hu : (b+1)/2 ≤ (tail.foldr (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1)))
      (U,true)).1) :
    ∀ t, L ≤ t → t ≤ (b+1)/2 → ∃ s⊆b.divisors, ∑d ∈ s,d=t := by
  have valid : ∀ t, L ≤ t → t ≤ U → ∃ s⊆seed.toFinset, ∑d ∈ s,d=t := by
    intro x hlo hhi
    have hbit := congrArg (fun s : ℕ => s.testBit (x-L)) test
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_sub_of_le hlo,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] at hbit
    simp [show x-L < U-L+1 by omega] at hbit
    exact bit_rep (List.nodup_append.mp hd).2.1 hbit
  intro t hl h
  obtain ⟨s,hs,eh⟩ := fill L U seed tail valid hd ht t hl (h.trans hu)
  exact ⟨s,fun i hi => Nat.mem_divisors.mpr
    ⟨hm i (List.mem_toFinset.mp (hs hi)),hb.ne'⟩,eh⟩

theorem cert_suffix (b L K : ℕ) (ds : List (ℕ × ℕ × List ℕ))
    (hl : 1 ≤ L) (ho : L*K+L ≤ (b+1)/2+1)
    (hb : 0 < b)
    (hs : ∀ t, L ≤ t → t ≤ (b+1)/2 → ∃ s⊆b.divisors, ∑d ∈ s,d=t)
    (hp : (ds.map Prod.fst).prod = b)
    (hw : ∀ r ∈ ds, r.1.Prime ∧ L*r.1+r.2.1 ≤ (b+1)/2+1 ∧ r.2.2.Nodup ∧
      (∀ x ∈ r.2.2, x ∣ b ∧ ¬r.1 ∣ x) ∧
      (((r.2.2.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ) >>> r.2.1) &&&
      ((1 <<< r.1) - 1)) = ((1 <<< r.1)-1)) :
    ∀ n : ℕ, 0 < n → b ∣ n → (∀ p ∈ n.primeFactors, p ≤ K) →
    ∀ t : ℕ, L ≤ t → t ≤ (n+1)/2 → ∃ s⊆n.divisors, ∑ i ∈ s,i=t := by
  refine repeated hs ?_ hl ho
  intro p hpd hd
  obtain ⟨r,hr,rfl⟩ := select hpd ds (by rw [hp]; exact hd) (fun r h => (hw r h).1)
  obtain ⟨-,h₁,h₂,h₃,h₄⟩ := hw r hr
  exact ⟨r.2.1,h₁,band b _ _ _ _ hb h₂ h₃ h₄⟩

theorem seed27 : ∀ t : ℕ, 40 ≤ t → t ≤ (1448810778701+1)/2 →
    ∃ s⊆Nat.divisors 1448810778701, ∑ d ∈ s,d=t :=
  fill_seed 1448810778701 40 104 [1,11,13,17,19,23,29,31] [131710070791,111446982977,85224163453,76253198879,62991772987,49958992369,46735831571,39157048073,35336848261,10131543907,7747651223,6932108989,6555704881,5865630683,5726524817,4845520999,4541726579,4485482287,4248711961,3842999413,3705398411,3595063967,3559731643,3315356473,3212440751,2459780609,1263130583,595973171,349363583,177181213,89604229,43556227,23184311,11615669,5830201,2956811,1431859,765049,392863,198679,99671,47027,26381,13243,6479,3289,1517,943,533,253,143,41,37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem base27 : ∀n : ℕ, 0 < n → 1448810778701 ∣ n → (∀ p ∈ n.primeFactors, p ≤ 3009) →
    ∀ t : ℕ, 40 ≤ t → t ≤ (n+1)/2 → ∃ s⊆n.divisors, ∑ i ∈ s,i=t :=
  cert_suffix 1448810778701 40 3009 [(11,40,[1,13,17,19,23,29,31]),(13,57,[1,11,17,19,23,29,31]),(17,59,[1,11,13,19,23,29,31,37]),(19,51,[1,11,13,17,23,29,31]),(23,53,[1,11,13,17,19,29,31,37]),(29,47,[1,11,13,17,19,23,31,37,41]),(31,46,[1,11,13,17,19,23,29,37,41]),(37,40,[1,11,13,17,19,23,29,31]),(41,40,[1,11,13,17,19,23,29,31])]
    (by decide) (by decide) (by decide) seed27
    (by decide +kernel) (by decide +kernel)

end EightHalf

namespace QuasiMask
open Finset

private theorem euler {n : ℕ} (hn : n ≠ 0)
    (ha : n < ∑ d ∈ n.properDivisors,d) :
    2 * (∏ p ∈ n.primeFactors,(p-1)) < ∏ p ∈ n.primeFactors,p := by
  have hd : 0 < ∏ p ∈ n.primeFactors,(p-1) := prod_pos
    (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have he : 2*n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  suffices (2*(∏ p ∈ n.primeFactors,(p-1)))*n < (∏ p ∈ n.primeFactors,p)*n from
    Nat.lt_of_mul_lt_mul_right this
  calc
    _ = 2*n*(∏ p ∈ n.primeFactors,(p-1)) := by ring
    _ < (∑ d ∈ n.divisors,d)*(∏ p ∈ n.primeFactors,(p-1)) := Nat.mul_lt_mul_of_pos_right he hd
    _ ≤ _ := by
      rw [Nat.sum_divisors hn]
      have ht : ∀ p ∈ n.primeFactors,
          (∑ i ∈ range (n.factorization p+1),p^i)*(p-1) ≤ p*p^(n.factorization p) := by
        intro p hp
        have hl := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        have hh := geom_sum_mul_add (p-1) (n.factorization p+1)
        rw [Nat.sub_add_cancel hl,pow_succ'] at hh
        omega
      have hz := prod_le_prod (f:=fun p => (∑ i ∈ range (n.factorization p+1), p^i)*(p-1))
        (fun _ _ => Nat.zero_le _) ht
      rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at hz
      exact hz

private theorem compare_short {r t lo : ℕ} {ps qs : List ℕ}
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
      let v := p+1+j.val; v ≠ r → v ≠ t → ¬Nat.Prime v)
      (lo::ps))
    (hs : List.Pairwise (· < ·) qs) (hp : ∀ q ∈ qs, lo < q ∧ q.Prime ∧ q ≠ r ∧ q ≠ t)
    (hl : qs.length ≤ ps.length) :
    qs.prod*(ps.map (·-1)).prod ≤ ps.prod*(qs.map (·-1)).prod := by
  induction ps generalizing lo qs with
  | nil =>
    have he : qs=[] := by simpa using hl
    simp [he]
  | cons p ps ih =>
    obtain ⟨⟨hp',hc'⟩,ht⟩ := List.isChain_cons_cons.mp hc
    cases qs with
    | nil =>
      have it := ih ht (qs:=[]) (by simp) (by simp) (by simp)
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one] at it ⊢
      exact Nat.mul_le_mul (Nat.sub_le _ _) it
    | cons q qs =>
      obtain ⟨hq,hq'⟩ := hp q (by simp)
      have he : p ≤ q := by
        by_contra! h
        have hbad := hc' ⟨q-lo-1,by omega⟩
        change lo+1+(q-lo-1) ≠ r → lo+1+(q-lo-1) ≠ t → ¬Nat.Prime (lo+1+(q-lo-1)) at hbad
        rw [show lo+1+(q-lo-1) = q by omega] at hbad
        exact hbad hq'.2.1 hq'.2.2 hq'.1
      obtain ⟨hs',ht'⟩ := List.pairwise_cons.mp hs
      have it := ih ht ht' (fun b hb =>
        ⟨lt_of_le_of_lt he (hs' b hb),(hp b (List.mem_cons_of_mem q hb)).2⟩)
        (Nat.le_of_succ_le_succ hl)
      have hm : q*(p-1) ≤ p*(q-1) := by
        have hu := Nat.sub_add_cancel hp'.le
        have hv := Nat.sub_add_cancel (hp'.le.trans he)
        linarith only [congrArg (q*·) hu,congrArg (p*·) hv, he]
      simp only [List.prod_cons,List.map_cons]
      calc
        _ = q*(p-1)*(qs.prod*(ps.map (·-1)).prod) := by ring
        _ ≤ p*(q-1)*(ps.prod*(qs.map (·-1)).prod) := Nat.mul_le_mul hm it
        _ = _ := by ring

theorem comparison {lo r t : ℕ} (s : Finset ℕ) (q : List ℕ)
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
      let v := p+1+j.val; v ≠ r → v ≠ t → ¬Nat.Prime v) (lo::q))
    (hl : s.card ≤ q.length)
    (hv : ∀ p ∈ s, lo < p ∧ p.Prime ∧ p≠r ∧ p≠t) :
    (∏ p ∈ s,p)*(q.map (·-1)).prod ≤ q.prod*(∏ p ∈ s,(p-1)) := by
  let ps := s.sort (· ≤ ·)
  have nd : ps.Nodup := Finset.sort_nodup _ _
  have h₁ : ps.toFinset=s := by simp [ps]
  have h₂ : (∏ p ∈ s,p) = ps.prod := by
    simpa only [h₁,List.map_id,id_eq] using List.prod_toFinset id nd
  have h₃ := List.prod_toFinset (fun p => p-1) nd
  rw [h₁] at h₃
  rw [h₂,h₃]
  exact compare_short hc (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _))
    (fun p h => hv p (by simpa [ps] using h)) (by simpa [ps] using hl)

theorem force {n lo r k : ℕ} (hn : 0 < n) (ha : n < ∑ i ∈ n.properDivisors,i)
    (hu : ∀ p ∈ n.primeFactors, lo < p ∧ p≠r)
    (hr : n.primeFactors.card ≤ k) (t : ℕ) (q : List ℕ)
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
      let v := p+1+j.val; v ≠ r → v ≠ t → ¬Nat.Prime v) (lo::q))
    (hl : k ≤ q.length) (ht : 0 < (q.map (·-1)).prod)
    (hf : q.prod ≤ 2*(q.map (·-1)).prod) : t ∣ n := by
  by_contra! h
  have hm := comparison n.primeFactors q hc (hr.trans hl) (by
    intro p hp
    exact ⟨(hu p hp).1,Nat.prime_of_mem_primeFactors hp,(hu p hp).2,
      fun e => h (e ▸ Nat.dvd_of_mem_primeFactors hp)⟩)
  have he := Nat.mul_lt_mul_of_pos_right (euler hn.ne' ha) ht
  have hh := Nat.mul_le_mul_right (∏ p ∈ n.primeFactors,(p-1)) hf
  linarith only [he,hm,hh]

theorem cap {n lo r k : ℕ} (hn : 0 < n) (ha : n < ∑ i ∈ n.properDivisors,i)
    (hu : ∀ p ∈ n.primeFactors, lo < p ∧ p≠r)
    (hr : n.primeFactors.card ≤ k) (q : List ℕ) (T : ℕ)
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
      let v := p+1+j.val; v ≠ r → v ≠ r → ¬Nat.Prime v) (lo::q))
    (hl : k-1 ≤ q.length) (ht : 0 < (q.map (·-1)).prod)
    (hf : q.prod*T ≤ 2*(q.map (·-1)).prod*(T-1)) (hT : 1 < T) :
    ∀p ∈ n.primeFactors,p < T := by
  intro p hp
  by_contra! h
  let s := n.primeFactors.erase p
  have hs : s.card ≤ q.length := by
    dsimp [s];rw [Finset.card_erase_of_mem hp];omega
  have hm := comparison s q hc hs (by
    intro x hx
    have h₀ := (Finset.mem_erase.mp hx).2
    exact ⟨(hu x h₀).1,Nat.prime_of_mem_primeFactors h₀,(hu x h₀).2,(hu x h₀).2⟩)
  have he := euler hn.ne' ha
  rw [← Finset.prod_erase_mul _ (fun i : ℕ => i-1) hp,
    ← Finset.prod_erase_mul _ (fun i : ℕ => i) hp] at he
  let U := ∏ x ∈ s,x
  let V := ∏ x ∈ s,(x-1)
  let W := (q.map (·-1)).prod
  change 2*(V*(p-1)) < U*p at he
  change U*W ≤ q.prod*V at hm
  have hq : q.prod*p ≤ 2*W*(p-1) := by
    have h₁ : p*(T-1) ≤ T*(p-1) := by
      linarith only [h,congrArg (p*·) (Nat.sub_add_cancel hT.le),
        congrArg (T*·) (Nat.sub_add_cancel (hT.le.trans h))]
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < T by omega)
    change q.prod*T ≤ 2*W*(T-1) at hf
    linarith only [Nat.mul_le_mul_right p hf,Nat.mul_le_mul_left (2*W) h₁]
  change 0 < W at ht
  linarith only [Nat.mul_lt_mul_of_pos_right he ht,Nat.mul_le_mul_right p hm,
    Nat.mul_le_mul_right V hq]

theorem avoid {n r : ℕ} (ho : Odd n) (h₃ : ¬3 ∣ n) (hh : ¬r ∣ n) :
    ∀ p ∈ n.primeFactors, 3 < p ∧ p≠r := by
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hl := (Nat.prime_of_mem_primeFactors hp).two_le
  have h₂ : p≠2 := by
    rintro rfl
    have h := Nat.mod_eq_zero_of_dvd hd
    have h' := Nat.odd_iff.mp ho
    omega
  have h₃' : p≠3 := fun e => h₃ (e ▸ hd)
  exact ⟨by omega,fun e => hh (e ▸ hd)⟩

theorem forces {n lo r k : ℕ} (hn : 0 < n) (ha : n < ∑ i ∈ n.properDivisors,i)
    (hu : ∀ p ∈ n.primeFactors, lo < p ∧ p≠r)
    (hr : n.primeFactors.card ≤ k) (rows : List (ℕ × List ℕ)) (b : ℕ)
    (he : (rows.map Prod.fst).prod=b) (hd : (rows.map Prod.fst).Nodup)
    (ht : ∀ x ∈ rows, x.1.Prime ∧
      List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
        let v := p+1+j.val; v ≠ r → v ≠ x.1 → ¬Nat.Prime v) (lo::x.2) ∧
      k ≤ x.2.length ∧ 0 < (x.2.map (·-1)).prod ∧
      x.2.prod ≤ 2*(x.2.map (·-1)).prod) : b ∣ n := by
  have hs : (rows.map Prod.fst).toFinset ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨hp,hc,hk,hp',hf⟩ := ht x hx
    exact hp.mem_primeFactors (force hn ha hu hr _ _ hc hk hp' hf) hn.ne'
  rw [←he]
  have hmm := Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hs
  rw [List.prod_toFinset _ hd, show (rows.map Prod.fst).map (fun i => i)=rows.map Prod.fst
    from List.map_id _] at hmm
  exact hmm.trans (Nat.prod_primeFactors_dvd _)

theorem bound15 {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬3 ∣ n) (hmiss : ¬ 5 ∣ n) (hr : n.primeFactors.card ≤ 15) :
    7436429 ∣ n ∧ (∀ p ∈ n.primeFactors,p < 307) := by
  have hu := avoid ho h₃ hmiss
  exact ⟨forces ho.pos ha hu hr [(7,[11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]),(11,[7,13,17,19,23,29,31,37,41,43,47,53,59,61,67]),(13,[7,11,17,19,23,29,31,37,41,43,47,53,59,61,67]),(17,[7,11,13,19,23,29,31,37,41,43,47,53,59,61,67]),(19,[7,11,13,17,23,29,31,37,41,43,47,53,59,61,67]),(23,[7,11,13,17,19,29,31,37,41,43,47,53,59,61,67])] 7436429
    (by decide +kernel) (by decide +kernel) (by decide +kernel),
    cap ho.pos ha hu hr [7,11,13,17,19,23,29,31,37,41,43,47,53,59] 307
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem base15 : ∀ n : ℕ, 0 < n → 7436429 ∣ n → (∀ p ∈ n.primeFactors, p ≤ 3009) →
    ∀ t : ℕ, 94 ≤ t → t ≤ (n+1)/2 → ∃ s⊆n.divisors, ∑ i ∈ s,i=t :=
  EightHalf.certificate 7436429 94 3009 [1,7,11,13,17,19,23,77,91,119,133,143,161,187,209,221,247,253,299,323,391,437,1001,1309,1463,1547,1729,1771,2093,2261,2431,2717,2737,3059,3289,3553,4199,4301,4807,5083,5681,7429,17017,19019,23023,24871,29393,30107,33649,35581,39767,46189,52003,55913,62491,81719,96577,323323,391391,437437,572033,676039,1062347]
    [(7,28,[1,11,13,17,19,23]),(11,114,[1,7,13,17,19,23,91,119]),(13,124,[1,7,11,17,19,23,77,119,133]),(17,107,[1,7,11,13,19,23,77,91]),(19,94,[1,7,11,13,17,23,77,91]),(23,101,[1,7,11,13,17,19,77,91])]
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem low15 {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬3 ∣ n) (hmiss : ¬ 5 ∣ n) (hr : n.primeFactors.card ≤ 15) :
    ∃ s⊆n.divisors, ∑ d ∈ s,d=(n+1)/2 := by
  obtain ⟨hb,hk⟩ := bound15 ho ha h₃ hmiss hr
  have hl := Nat.le_of_dvd ho.pos hb
  exact base15 n ho.pos hb (fun x hx => le_trans (hk x hx).le (by decide)) _ (by omega) le_rfl
theorem avoid357 {n : ℕ} (ho : Odd n) (h₃ : ¬3 ∣ n)
    (h₅ : ¬5 ∣ n) (h₇ : ¬7 ∣ n) :
    ∀ p ∈ n.primeFactors, 5 < p ∧ p≠7 := by
  intro p hp
  have h := avoid ho h₃ h₇ p hp
  have h5 : p≠5 := fun e => h₅ (e ▸ Nat.dvd_of_mem_primeFactors hp)
  have h4 : p≠4 := by
    intro h4
    have h₀ : Nat.Prime 4 := h4 ▸ Nat.prime_of_mem_primeFactors hp
    exact (by decide : ¬ Nat.Prime 4) h₀
  exact ⟨by omega,h.2⟩

set_option maxHeartbeats 600000 in
theorem bound27 {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬3 ∣ n) (h₅ : ¬5 ∣ n) (h₇ : ¬7 ∣ n) (hr : n.primeFactors.card ≤ 27) :
    1448810778701 ∣ n ∧ (∀ p ∈ n.primeFactors,p < 237) := by
  have hu := avoid357 ho h₃ h₅ h₇
  exact ⟨forces ho.pos ha hu hr
    [(11,[13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),
     (13,[11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),
     (17,[11,13,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),
     (19,[11,13,17,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),
     (23,[11,13,17,19,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),
     (29,[11,13,17,19,23,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),
     (31,[11,13,17,19,23,29,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),
     (37,[11,13,17,19,23,29,31,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),
     (41,[11,13,17,19,23,29,31,37,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131])] 1448810778701
    (by decide +kernel) (by decide +kernel) (by decide +kernel),
    cap ho.pos ha hu hr [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] 237
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem low27 {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬3 ∣ n) (h₅ : ¬5 ∣ n) (h₇ : ¬7 ∣ n) (hr : n.primeFactors.card ≤ 27) :
    ∃ s⊆n.divisors, ∑ d ∈ s,d=(n+1)/2 := by
  obtain ⟨hb,hk⟩ := bound27 ho ha h₃ h₅ h₇ hr
  have hl := Nat.le_of_dvd ho.pos hb
  exact EightHalf.base27 n ho.pos hb (fun x hx => le_trans (hk x hx).le (by decide)) _ (by omega) le_rfl
end QuasiMask

end FiveFreeMath

namespace OMA.R_mo_516513_R2_H2_R1_H2_R1
open OMA.S_mo_516513
open FiveFreeMath

/-- Seven present, outside the certified six-prime smooth region. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    16 ≤ n.primeFactors.card → ¬ 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
    ¬ (7436429 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ 3009) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- Seven absent, outside the certified nine-prime smooth region. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    28 ≤ n.primeFactors.card → ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n →
    ¬ (1448810778701 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ 3009) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → OMA.R_mo_516513_R2_H2_R1.H2 := by
  intro h₁ h₂ n ho ha hp _ h₃ h₅
  by_cases h₇ : 7 ∣ n
  · by_cases low : n.primeFactors.card ≤ 15
    · exact QuasiMask.low15 ho ha h₃ h₅ low
    by_cases hs : 7436429 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ 3009
    · have hl := Nat.le_of_dvd ho.pos hs.1
      exact QuasiMask.base15 n ho.pos hs.1 hs.2 _ (by omega) le_rfl
    exact h₁ n ho ha hp (Nat.lt_of_not_ge low) h₃ h₅ h₇ hs
  · by_cases low : n.primeFactors.card ≤ 27
    · exact QuasiMask.low27 ho ha h₃ h₅ h₇ low
    by_cases hs : 1448810778701 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ 3009
    · have hl := Nat.le_of_dvd ho.pos hs.1
      exact EightHalf.base27 n ho.pos hs.1 hs.2 _ (by omega) le_rfl
    exact h₂ n ho ha hp (Nat.lt_of_not_ge low) h₃ h₅ h₇ hs

end OMA.R_mo_516513_R2_H2_R1_H2_R1
