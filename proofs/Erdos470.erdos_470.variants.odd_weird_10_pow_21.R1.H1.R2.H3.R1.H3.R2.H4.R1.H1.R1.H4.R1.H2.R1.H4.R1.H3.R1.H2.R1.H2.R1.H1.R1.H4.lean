import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Use the given closures at 29, 31 and 37 and at cutoff 39 with 5² dividing n.
If 5 occurs just once, sigma(n)-2n is divisible by 3 and is less than n/3 by
deficiency of n/3. Subsets of the divisors of 3^9·5 cover the needed multiples
of 3. Expand in base p to carry this property to n·p^i for each new prime. -/
namespace Tail25
open Finset ArithmeticFunction

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private lemma join {n m p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (dv : n ∣ m) (ha : Rep n a) (hb : Rep m b) : Rep (m*p) (a+b*p) := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (hs _ hi))
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hs i hi).trans (dv.trans (Nat.dvd_mul_right _ _))
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mul_dvd_mul_right (ht j hj) p
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private def Window (b v : ℕ) : Prop := ∀ t, t ≤ v →
    ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 98415 ∧ i ≤ b) ∧ ∑ i ∈ s, i = 3*t

private lemma start : Window 5 3 := by
  have cert : ∀ t : Fin 4, ∃ s ∈ ({1,3,5} : Finset ℕ).powerset, ∑ i ∈ s, i = 3*t.val :=
    by decide +kernel
  intro t ht
  obtain ⟨s,hm,he⟩ := cert ⟨t,by omega⟩
  refine ⟨s,fun i hi => ?_,he⟩
  have h := mem_powerset.mp hm hi
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide

private lemma add {b v : ℕ} (h : Window b v) (d : ℕ) (ord : b < 3*d)
    (dvd : 3*d ∣ 98415) (fits : d ≤ v+1) : Window (3*d) (v+d) := by
  intro t ht
  by_cases small : t ≤ v
  · obtain ⟨s,hs,he⟩ := h t small
    exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans ord.le⟩,he⟩
  obtain ⟨s,hs,he⟩ := h (t-d) (by omega)
  refine ⟨insert (3*d) s,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨dvd,le_rfl⟩
    · exact ⟨(hs i hi).1,(hs i hi).2.trans ord.le⟩
  rw [sum_insert (fun hm => ord.not_ge (hs _ hm).2),he]
  omega

private def Covers (n : ℕ) : Prop := ∀ t, 9*t ≤ n → Rep n (3*t)

private lemma base : Covers 98415 := by
  have h1 := add start 3 (by decide) (by decide) (by decide)
  have h2 := add h1 5 (by decide) (by decide) (by decide)
  have h3 := add h2 9 (by decide) (by decide) (by decide)
  have h4 := add h3 15 (by decide) (by decide) (by decide)
  have h5 := add h4 27 (by decide) (by decide) (by decide)
  have h6 := add h5 45 (by decide) (by decide) (by decide)
  have h7 := add h6 81 (by decide) (by decide) (by decide)
  have h8 := add h7 135 (by decide) (by decide) (by decide)
  have h9 := add h8 243 (by decide) (by decide) (by decide)
  have h10 := add h9 405 (by decide) (by decide) (by decide)
  have h11 := add h10 729 (by decide) (by decide) (by decide)
  have h12 := add h11 1215 (by decide) (by decide) (by decide)
  have h13 := add h12 2187 (by decide) (by decide) (by decide)
  have h14 := add h13 3645 (by decide) (by decide) (by decide)
  have h15 := add h14 6561 (by decide) (by decide) (by decide)
  intro t ht
  obtain ⟨s,hs,he⟩ := h15 t (by omega)
  exact ⟨s,fun i hi => (hs i hi).1,he⟩

private lemma lift {n p : ℕ} (h : Covers n) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (bound : 9*p ≤ n) (i : ℕ) : Covers (n*p^i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t ht
    have q : 9*(t/p) ≤ n*p^i := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self t p)).trans ht
    have rem := h (t%p) ((Nat.mul_le_mul_left _ (Nat.mod_lt t hp).le).trans bound)
    have both := join hp fresh (Nat.dvd_mul_right n (p^i)) rem (ih _ q)
    rw [show 3*(t%p)+3*(t/p)*p = 3*t by
      rw [mul_assoc,← mul_add,mul_comm (t/p),Nat.mod_add_div]] at both
    exact both

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private lemma base_sigma : sigma 1 98415 = 177144 ∧ sigma 1 32805 = 59046 := by
  have a : sigma 1 (3^9) = 29524 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have b : sigma 1 (3^8) = 9841 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have c : sigma 1 5 = 6 := by decide +kernel
  constructor
  · rw [show 98415 = 3^9*5 by decide,
       isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3^9) 5 = 1),a,c]
    decide
  rw [show 32805 = 3^8*5 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3^8) 5 = 1),b,c]
  decide

private lemma finish {d : ℕ} (pos : 0 < d) (cop : Nat.Coprime 98415 d)
    (cover : Covers (98415*d)) (hw : (98415*d).Weird)
    (prim : ∀ k ∈ (98415*d).properDivisors, k.Deficient) : False := by
  have hn := Nat.mul_pos (by decide : 0 < 98415) pos
  have hd := proper_bound hn prim (Nat.mul_pos (by decide : 0 < 32805) pos)
    (show 1 < 3 by decide) (dvd_of_eq (by ring))
  have cop' := Nat.Coprime.of_dvd_left (show 32805 ∣ 98415 by decide) cop
  rw [isMultiplicative_sigma.map_mul_of_coprime cop'.gcd_eq_one,base_sigma.2] at hd
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 (98415*d) = 2*(98415*d)+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,base_sigma.1] at eq
  have hx : 3 ∣ x := by omega
  obtain ⟨y,rfl⟩ := hx
  exact contradict_weird hw hn he (by omega) (cover y (by omega))

private lemma avoids {p : ℕ} (pp : p.Prime) (lo : 39 ≤ p) : ¬ p ∣ 98415 := by
  rw [show 98415 = 3^9*5 by decide,pp.dvd_mul]
  exact not_or_intro (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h))
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

set_option maxHeartbeats 1400000 in
private lemma linear {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 98415*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (98415*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (98415*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have ge {a i : ℕ} (ha : 0 < a) (hi : 0 < i) : a ≤ a^i := by
    simpa using Nat.pow_le_pow_right ha (show 1 ≤ i from hi)
  have gp := ge pp.pos hi
  have gq := ge qp.pos hj
  have gr := ge rp.pos hk
  have gs := ge sp.pos hl
  have gt := ge tp.pos hm
  have gu := ge up.pos ho
  have small := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 98415) (gp)) (gq)) (gr)) (gs)) (gt)) (gu)) size
  have slim : s < 10935 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 98415) (show 39 ≤ p by omega)) (show 39 ≤ q by omega)) (show 39 ≤ r by omega)) (show 10935 ≤ s by omega)) (show 10935 ≤ t by omega)) (show 10935 ≤ u by omega)
    exact (show ¬98415*39^3*10935^3 < 10^21 by decide) (low.trans_lt small)
  have ulim : u < 150000000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 98415) (show 39 ≤ p by omega)) (show 39 ≤ q by omega)) (show 39 ≤ r by omega)) (show 39 ≤ s by omega)) (show 39 ≤ t by omega)) (show 150000000 ≤ u by omega)
    exact (show ¬98415*39^5*150000000 < 10^21 by decide) (low.trans_lt small)
  have h1 := Nat.mul_le_mul (le_refl 98415) ((show 39 ≤ p by omega).trans gp)
  have h2 := Nat.mul_le_mul h1 ((show 39 ≤ q by omega).trans gq)
  have h3 := Nat.mul_le_mul h2 ((show 39 ≤ r by omega).trans gr)
  have h4 := Nat.mul_le_mul h3 ((show 39 ≤ s by omega).trans gs)
  have h5 := Nat.mul_le_mul h4 ((show 39 ≤ t by omega).trans gt)
  have fp : ¬ p ∣ 98415 :=
    avoids pp (by omega)
  have fq : ¬ q ∣ 98415*p^i :=
    prime_step qp (avoids qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 98415*p^i*q^j :=
    prime_step rp (prime_step rp (avoids rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 98415*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 98415*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 98415*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c1 := lift base pp.pos fp (by omega) i
  have c2 := lift c1 qp.pos fq (le_trans (by omega) h1) j
  have c3 := lift c2 rp.pos fr (le_trans (by omega) h2) k
  have c4 := lift c3 sp.pos fs (le_trans (by omega) h3) l
  have c5 := lift c4 tp.pos ft (le_trans (by omega) h4) m
  have c6 := lift c5 up.pos fu (le_trans (by omega) h5) o
  have cp : Nat.Coprime 98415 (p^i*q^j*r^k*s^l*t^m*u^o) := by
    simp only [Nat.coprime_mul_iff_right]
    exact And.intro (And.intro (And.intro (And.intro (And.intro ((pp.coprime_iff_not_dvd.mpr fp).symm.pow_right _) ((qp.coprime_iff_not_dvd.mpr (avoids qp (by omega))).symm.pow_right _)) ((rp.coprime_iff_not_dvd.mpr (avoids rp (by omega))).symm.pow_right _)) ((sp.coprime_iff_not_dvd.mpr (avoids sp (by omega))).symm.pow_right _)) ((tp.coprime_iff_not_dvd.mpr (avoids tp (by omega))).symm.pow_right _)) ((up.coprime_iff_not_dvd.mpr (avoids up (by omega))).symm.pow_right _)
  have pos : 0 < p^i*q^j*r^k*s^l*t^m*u^o :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos i) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)) (pow_pos up.pos o)
  simp only [mul_assoc] at hw prim c6 cp pos
  exact finish pos cp c6 hw prim

private lemma primes {p : ℕ} (pp : p.Prime) (lo : 25 ≤ p) :
    p = 29 ∨ p = 31 ∨ p = 37 ∨ 39 ≤ p := by
  by_cases big : 39 ≤ p
  · exact .inr (.inr (.inr big))
  have h : ∀ i : Fin 39, 25 ≤ i.val → i.val.Prime →
      i.val = 29 ∨ i.val = 31 ∨ i.val = 37 := by decide +kernel
  have c := h ⟨p,by omega⟩ lo pp
  simp only at c
  omega

end Tail25

open Tail25 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro cases xs ys ⟨hxs,hys,len⟩ sorted
  obtain ⟨c31sq,c39,c29,c31,c37⟩ := cases
  obtain ⟨⟨p,i⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨q,j⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  simp only [List.foldr] at hys
  obtain ⟨lo,bp,pp,op,hi,pq,rest⟩ := hys
  dsimp only
  intro size hw prim
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨pa,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨pb,rfl,hb,_⟩,rfl,rfl⟩,rfl⟩ := hxs
  obtain rfl : 9 = ea := ha trivial
  change 1 ≤ eb at hb
  rcases primes pp lo with rfl|rfl|rfl|hp
  · exact c29 [(3,9),(5,eb),(29,i)] ((q,j) :: ys₄)
      ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,hb,by simp⟩
        (.cons ⟨pp,rfl,hi,by simp⟩ .nil)),⟨pq,rest⟩,by simp [len₄]⟩ sorted size hw prim
  · by_cases es : 2 ≤ eb
    · exact c31sq [(3,9),(5,eb),(31,i)] ((q,j) :: ys₄)
        ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,es,by simp⟩
          (.cons ⟨pp,rfl,hi,by simp⟩ .nil)),⟨pq,rest⟩,by simp [len₄]⟩ sorted size hw prim
    exact c31 [(3,9),(5,eb),(31,i)] ((q,j) :: ys₄)
      ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,hb,by simp⟩
        (.cons ⟨pp,rfl,hi,by simp⟩ .nil)),⟨pq,rest⟩,by simp [len₄]⟩ sorted size hw prim
  · exact c37 [(3,9),(5,eb),(37,i)] ((q,j) :: ys₄)
      ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,hb,by simp⟩
        (.cons ⟨pp,rfl,hi,by simp⟩ .nil)),⟨pq,rest⟩,by simp [len₄]⟩ sorted size hw prim
  by_cases he : 2 ≤ eb
  · exact c39 [(3,9),(5,eb)] ((p,i) :: (q,j) :: ys₄)
      ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,he,by simp⟩ .nil),
       ⟨hp,bp,pp,op,hi,pq,rest⟩,by simp [len₄]⟩ sorted size hw prim
  obtain rfl : 1 = eb := by omega
  obtain ⟨⟨r,k⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,o⟩,rfl⟩ := List.length_eq_three.mp len₃
  obtain ⟨_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl,st,_,tp,_,hm,tu,_,up,_,ho,_⟩ := rest
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw prim
  exact linear pp qp rp sp tp up hp pq qr rs st tu hi hj hk hl hm ho size hw prim
