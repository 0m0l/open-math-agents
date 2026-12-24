import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Sort the eight prime factors. The supplied closures treat a third prime at
least 25 and the high tail after 23. When 5 occurs once, lift multiples of 3
by base-p digits. Higher powers leave 17, 19 and 23 by deficiency. Starting
with 3^8·25, the divisor-sum interval lifts over these primes and the five
remaining primes. The cutoff after 23 gives a stronger three-prime estimate.
Deficiency after dividing by 3 bounds the excess. AM-GM on
four reciprocals bounds the extra powers. Only excesses 2 and 22 need a
search, and reducing modulo 3 and 5 leaves two prefixes. Check the final prime via a remainder
or the exact quotient for its square. -/
namespace Tail8
open Finset ArithmeticFunction

private lemma sorted {n : ℕ} (odd : Odd n) (h3 : 3 ∣ n) (card : n.primeFactors.card = 8)
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (e3 : n.factorization 3 = 8) :
    ∃ w p q r s t v z i j k l m : ℕ,
    w.Prime ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
    11 ≤ w ∧ w+2 ≤ p ∧ p+2 ≤ q ∧ q+2 ≤ r ∧ r+2 ≤ s ∧ s+2 ≤ t ∧
    0 < v ∧ 0 < z ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧ 0 < m ∧
    n = 3^8*5^v*w^z*p^i*q^j*r^k*s^l*t^m := by
  have hn : n ≠ 0 := by intro h; rw [h] at odd; simp at odd
  have pf := Nat.prod_primeFactors_pow_factorization hn
  have sorted := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have size : (n.primeFactors.sort (· ≤ ·)).length = 8 := by rw [Finset.length_sort,card]
  have conv := List.prod_toFinset (fun p => p^n.factorization p) (n.primeFactors.sort_nodup (· ≤ ·))
  rw [Finset.sort_toFinset] at conv
  rw [conv] at pf
  have three := (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn⟩)
  have five := (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn⟩)
  have info : ∀ p ∈ n.primeFactors.sort (· ≤ ·), p.Prime ∧ Odd p ∧ 0 < n.factorization p ∧ p ≠ 7 := by
    intro p hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort (· ≤ ·)).mp hp)
    refine ⟨pp,odd.of_dvd_nat hd,Nat.pos_of_ne_zero ?_,fun hh => h7 (hh ▸ hd)⟩
    rw [ne_eq,Nat.factorization_eq_zero_iff]; exact not_or_intro (not_not_intro pp) (not_or_intro (not_not_intro hd) hn)
  generalize n.primeFactors.sort (· ≤ ·) = xs at info pf size sorted three five
  obtain ⟨a,xs7,rfl,len7⟩ := List.length_eq_succ_iff.mp size
  obtain ⟨b,xs6,rfl,len6⟩ := List.length_eq_succ_iff.mp len7
  obtain ⟨w,xs5,rfl,len5⟩ := List.length_eq_succ_iff.mp len6
  obtain ⟨p,xs4,rfl,len4⟩ := List.length_eq_succ_iff.mp len5
  obtain ⟨q,xs3,rfl,len3⟩ := List.length_eq_succ_iff.mp len4
  obtain ⟨r,s,t,rfl⟩ := List.length_eq_three.mp len3
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at sorted
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at info three five
  obtain ⟨⟨ap,oa,ha,ua⟩,⟨bp,ob,hb,ub⟩,⟨wp,ow,hw,uw⟩,⟨pp,op,hp,up⟩,⟨qp,oq,hq,uq⟩,⟨rp,or,hr,ur⟩,⟨sp,os,hs,us⟩,⟨tp,ot,ht,ut⟩⟩ := info
  have la := ap.two_le
  simp only [Nat.odd_iff] at oa ob ow op oq or os ot
  have A : a = 3 := by omega
  have B : b = 5 := by omega
  subst a b
  have W : 11 ≤ w := by
    by_contra! h
    have hh : w = 9 := by omega
    rw [hh] at wp
    exact (by decide : ¬ Nat.Prime 9) wp
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc,e3] at pf
  exact ⟨w,p,q,r,s,t,n.factorization 5,n.factorization w,n.factorization p,n.factorization q,n.factorization r,n.factorization s,n.factorization t,
    wp,pp,qp,rp,sp,tp,W,by omega,by omega,by omega,by omega,by omega,hb,hw,hp,hq,hr,hs,ht,pf⟩

private lemma split_prime {w : ℕ} (wp : w.Prime) (lo : 11 ≤ w) :
    w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ 25 ≤ w := by
  by_cases h : w < 25
  · have ck : ∀ x : Fin 25, x.val.Prime → 11 ≤ x.val →
        x.val = 11 ∨ x.val = 13 ∨ x.val = 17 ∨ x.val = 19 ∨ x.val = 23 := by decide +kernel
    have d := ck ⟨w,h⟩ wp lo
    simp only at d; omega
  omega

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private def Span (P : ℕ → Prop) (l u : ℕ) : Prop :=
  ∀ t, l ≤ t → t ≤ u → P t

private lemma zero (n : ℕ) : Rep n 0 := ⟨∅,by simp,by simp⟩

private lemma enlarge {n m a : ℕ} (h : Rep n a) (d : n ∣ m) : Rep m a := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun i hi => (hs i hi).trans d, he⟩

private lemma join {n p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (ha : Rep n a) (hb : Rep n b) : Rep (n*p) (a+b*p) := by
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
    · exact (hs i hi).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mul_dvd_mul_right (ht j hj) p
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private lemma reachable_sound {ds : List ℕ} {t : ℕ} (nd : ds.Nodup)
    (h : reachable ds t = true) : ∃ s : Finset ℕ, (∀ i ∈ s, i ∈ ds) ∧ ∑ i ∈ s, i = t := by
  induction ds generalizing t with
  | nil => simp [reachable] at h; exact ⟨∅, by simp, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nd
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      exact ⟨s,fun i hi => List.mem_cons_of_mem _ (hs i hi),he⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      refine ⟨insert d s, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs i hi)
      · rw [sum_insert (fun hm => hd (hs d hm)), he, Nat.add_sub_of_le hle]

private def initial : List ℕ := [1,3,5,9,15,25,27,45]

private def Window (b u : ℕ) : Prop := ∀ t, 23 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 164025 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 45 107 := by
  have cert : ∀ t : Fin 108, 23 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 164025 ∧ i ≤ 45 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 164025 ∧ 140000 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 164025 ∧ d + 22 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 164024 140000 := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (hi.trans h.2)
    exact ⟨s, fun i hi => ⟨(hs i hi).1, by have := (hs i hi).2; omega⟩, he⟩
  | cons d ds ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbd,hd,hdu⟩,hc⟩ := h
    apply ih _ hc
    intro t lo hi
    by_cases ht : t ≤ u
    · obtain ⟨s,hs,he⟩ := w t lo ht
      exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := w (t-d) (by omega) (by omega)
    refine ⟨insert d s,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hd,le_rfl⟩
      · exact ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩
    · rw [sum_insert (fun hm => hbd.not_ge (hs d hm).2),he]
      omega

private lemma initial_span : Window 164024 140000 :=
  extend (ds := [75,81,135,225,243,405,675,729,1215,2025,2187,
   3645,6075,6561,10935,18225,32805,54675]) start (by decide)

private lemma low : Span (Rep 164025) 23 140000 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma small {x : ℕ} (hx : x < 23) (even : 2 ∣ x)
    (h2 : x ≠ 2) (h22 : x ≠ 22) : Rep 164025 x := by
  have check : ∀ t : Fin 23, 2 ∣ t.val → t.val ≠ 2 → t.val ≠ 22 →
      reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 164025 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (check ⟨x,hx⟩ even h2 h22)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- Consecutive translates touch whenever the step fits in the width. -/
private lemma sweep {P : ℕ → Prop} {l u d a b : ℕ} (ab : a ≤ b) (width : l+d ≤ u+1)
    (hit : ∀ k, a ≤ k → k ≤ b → ∀ t, l ≤ t → t ≤ u → P (t+k*d)) :
    Span P (l+a*d) (u+b*d) := by
  induction b, ab using Nat.le_induction with
  | base =>
    intro t lo hi
    have h := hit a le_rfl le_rfl (t-a*d) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : a*d ≤ t)] at h
  | succ k hk ih =>
    intro t lo hi
    by_cases ht : t ≤ u+k*d
    · exact ih (fun i ha hb => hit i ha (by omega)) t lo ht
    rw [Nat.succ_mul] at hi
    have h := hit (k+1) (by omega) le_rfl (t-(k*d+d)) (by omega) (by omega)
    rwa [Nat.succ_mul,Nat.sub_add_cancel (by omega : k*d+d ≤ t)] at h

private lemma lift {n p u : ℕ} (h : Span (Rep n) 23 u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 23+23*p ≤ u) : Span (Rep (n*p)) 23 (u*(p+1)) := by
  intro t lo hi
  by_cases small : t ≤ u
  · exact enlarge (h t lo small) (Nat.dvd_mul_right n p)
  rw [mul_add,mul_one,add_comm] at hi
  exact sweep (d := p) (by omega : 23 ≤ u) (by omega : 23+p ≤ u+1)
    (fun k hk hk' x hx hx' => join hp fresh (h x hx hx') (h k hk hk')) t (by omega) hi

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma fresh {p n q : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q := by
  rw [pp.dvd_mul]
  exact not_or_intro h (Nat.not_dvd_of_pos_of_lt hq qp)

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma sigma_mul {n p s t F S : ℕ} (hn : sigma 1 n = s) (hp : sigma 1 p = t)
    (cop : Nat.Coprime n p) (factor : F = n*p) (value : S = s*t) : sigma 1 F = S := by
  rw [factor,isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,hn,hp,value]

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private structure Profile (B S : ℕ) : Prop where
  value : sigma 1 B = S
  pos : 0 < B
  free : ∀ {p : ℕ}, p.Prime → 25 ≤ p → ¬p ∣ B

private lemma prefix_profile {w B S a b : ℕ} (wp : w.Prime) (hw : w ≤ 23)
    (eb : B = 3^8*5^a*w^b) (es : S = 9841*(∑ i ∈ range (a+1), 5^i)*(∑ i ∈ range (b+1), w^i))
    (cop : Nat.Coprime (3^8*5^a) (w^b)) : Profile B S := by
  rw [eb]
  refine ⟨?_,Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos wp.pos _),?_⟩
  · have h : sigma 1 (3^8) = 9841 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
      decide +kernel
    have hc := Nat.Coprime.pow_right a (show Nat.Coprime (3^8) 5 by decide)
    rw [isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one,h,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5),sigma_one_apply_prime_pow wp,es]
  intro p pp hp
  simp only [pp.dvd_mul,not_or]
  exact ⟨⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h),
    fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (pp.dvd_of_dvd_pow h)⟩,
    fun h => Nat.not_dvd_of_pos_of_lt wp.pos (by omega) (pp.dvd_of_dvd_pow h)⟩

private lemma profile11_2_1 : Profile 1804275 3660852 :=
  prefix_profile (w := 11) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile13_2_1 : Profile 2132325 4270994 :=
  prefix_profile (w := 13) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile17_2_1 : Profile 2788425 5491278 :=
  prefix_profile (w := 17) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile19_2_1 : Profile 3116475 6101420 :=
  prefix_profile (w := 19) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile23_2_1 : Profile 3772575 7321704 :=
  prefix_profile (w := 23) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile17_2_2 : Profile 47403225 93656797 :=
  prefix_profile (w := 17) (a := 2) (b := 2) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile23_2_2 : Profile 86769225 168704263 :=
  prefix_profile (w := 23) (a := 2) (b := 2) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma amgm2 (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  have aux (x y : ℕ) (h : y ≤ x) : 4*x*y ≤ (x+y)^2 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+z+y)^2 = 4*(y+z)*y+z^2 by ring]
    omega
  rcases le_total a b with h | h
  · simpa only [mul_assoc,mul_comm,mul_left_comm,add_comm] using aux b a h
  exact aux a b h

private lemma amgm4 (a b c d : ℕ) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 4^2*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 4^2*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (amgm2 _ _) (amgm2 _ _))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (amgm2 _ _) _
    _ = _ := by ring

private lemma product_bound {p q r s B S L : ℕ}
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) (pos : 0 < p*q*r*s) :
    L^4 ≤ p*q*r*s := by
  let A := p*q*r+p*q*s+p*r*s+q*r*s
  let U := p*q*r*s
  have h : S*A < (2*B-S)*U := by
    have h₁ : S*(U+A) ≤ S*(p+1)*(q+1)*(r+1)*(s+1) := by
      rw [show S*(p+1)*(q+1)*(r+1)*(s+1) =
        S*((U+A)+(p*q+p*r+p*s+q*r+q*s+r*s+p+q+r+s+1)) by unfold U A; ring]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    have h₂ := h₁.trans_lt hd
    rw [mul_add] at h₂
    rw [Nat.sub_mul]
    have hu : 2*B*U = 2*B*p*q*r*s := by simp only [U,mul_assoc]
    omega
  have ha : 4^4*U^3 ≤ A^4 := by
    simpa only [pow_succ,pow_zero,mul_one,mul_assoc,mul_left_comm,mul_comm,U,A]
      using amgm4 (p*q*r) (p*q*s) (p*r*s) (q*r*s)
  have vd : 0 < 2*B-S := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) h)
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos vd 4) (pow_pos pos 3))
  calc
    _ = ((2*B-S)*L)^4 * U^3 := by unfold U; ring
    _ ≤ (4*S)^4 * U^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left coef _)
    _ = S^4 * (4^4*U^3) := by ring
    _ ≤ S^4 * A^4 := Nat.mul_le_mul_left _ ha
    _ = (S*A)^4 := by ring
    _ ≤ ((2*B-S)*U)^4 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold U; ring

private lemma tail_volume {p q r s t n B S L : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 25 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (profile : Profile B S) (coef : (2*B-S)*L ≤ 4*S)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient) (div : B*p*q*r*s*t ∣ n) :
    L^5 ≤ p*q*r*s*t := by
  have fp : ¬ p ∣ B :=
    profile.free pp (by omega)
  have fq : ¬ q ∣ B*p :=
    fresh qp (profile.free qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ B*p*q :=
    fresh rp (fresh rp (profile.free rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p*q*r :=
    fresh sp (fresh sp (fresh sp (profile.free sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have bpos : 0 < B := profile.pos
  have h := proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bpos) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) tp.one_lt div
  rw [append_prime sp fs,
    append_prime rp fr,
    append_prime qp fq,
    append_prime pp fp,profile.value] at h
  rw [show 2*(B*p*q*r*s) = 2*B*p*q*r*s by ring] at h
  have bound := product_bound h coef (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pp.pos) (qp.pos)) (rp.pos)) (sp.pos))
  have lt : L ≤ t := by
    by_contra! ht
    have small : p*q*r*s ≤ t^4 := by
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    exact (Nat.pow_lt_pow_left ht (by decide : 4 ≠ 0)).not_ge (bound.trans small)
  rw [pow_succ]
  exact Nat.mul_le_mul bound lt

private lemma amgm3 (a b c : ℕ) (pos : 0 < a+b+c) : 3^3*(a*b*c) ≤ (a+b+c)^3 := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4^4) pos)
  calc
    _ = 4^4*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
    _ ≤ _ := (amgm4 (3*a) (3*b) (3*c) (a+b+c)).trans (le_of_eq (by ring))

private lemma cube {q r s S B L : ℕ} (qp : 0 < q) (rp : 0 < r) (sp : 0 < s)
    (hd : S*((q+1)*(r+1)*(s+1)) < 2*B*(q*r*s))
    (coef : (2*B-S)*L ≤ 3*S) :
    L^3 ≤ q*r*s := by
  let A := q*r+q*s+r*s
  let V := q*r*s
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos qp rp) sp
  have h : L*A < 3*V := by
    rw [show (q+1)*(r+1)*(s+1) = V+A+(q+r+s+1) by unfold V A; ring] at hd
    change S*(V+A+(q+r+s+1)) < 2*B*V at hd
    have h' : S*A < (2*B-S)*V := by
      rw [Nat.sub_mul]
      rw [mul_add,mul_add] at hd
      omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*B-S))
    calc
      _ = ((2*B-S)*L)*A := by ring
      _ ≤ (3*S)*A := Nat.mul_le_mul_right _ coef
      _ = 3*(S*A) := by ring
      _ < 3*((2*B-S)*V) := Nat.mul_lt_mul_of_pos_left h' (by decide)
      _ = _ := by ring
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos qp rp) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (q*r) (q*s) (r*s) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
  calc
    _ = L^3*(3^3*V^2) := by unfold V; ring
    _ ≤ L^3*A^3 := Nat.mul_le_mul_left _ ha
    _ = (L*A)^3 := by ring
    _ ≤ (3*V)^3 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold V; ring

private def weight (p i : ℕ) := if i = 1 then p+1 else p*p+p+1

private lemma sigma_step {n p i : ℕ} (pp : p.Prime) (fresh : ¬p ∣ n) (hi : 0 < i) (hu : i ≤ 2) :
    sigma 1 (n*p^i) = sigma 1 n * weight p i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (pp.coprime_pow_of_not_dvd fresh).gcd_eq_one,
      sigma_one_apply_prime_pow pp]
  congr 1
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;>
    simp [weight,Finset.sum_range_succ] <;> ring

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private lemma next_bound {n B S w p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pw : w < p)
    (lo : 17 ≤ w) (base : B = 164025*w) (profile : Profile B S)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient) (div : B*p*q ∣ n) :
    S*(p+1) < 2*(B*p) := by
  have h := proper_bound pos prim (Nat.mul_pos profile.pos pp.pos) qp.one_lt div
  have fr : ¬ p ∣ B := by
    rw [base,show 164025 = 3^8*5^2 by decide]
    simp only [pp.dvd_mul,not_or]
    exact ⟨⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h),
      fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (pp.dvd_of_dvd_pow h)⟩,
      Nat.not_dvd_of_pos_of_lt (by omega) pw⟩
  rwa [append_prime pp fr,profile.value] at h

private lemma grow {w : ℕ} (wp : w.Prime) (hw : 17 ≤ w) (uw : w ≤ 23) : Span (Rep (164025*w)) 23 2520000 := by
  have fr : ¬ w ∣ 164025 := by
    rw [show 164025 = 3^8*5^2 by decide]
    simp only [wp.dvd_mul,not_or]
    exact ⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (wp.dvd_of_dvd_pow h),
      fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (wp.dvd_of_dvd_pow h)⟩
  exact fun x hx h => lift low wp.pos fr (by omega) x hx (by omega)

private lemma carry {n p v : ℕ} (h : Span (Rep n) 23 v ∧ 7800000000 ≤ v)
    (hp : 0 < p) (small : p < 310000000) (fresh : ¬ p ∣ n) :
    Span (Rep (n*p)) 23 (v*(p+1)) ∧ 7800000000 ≤ v*(p+1) := by
  exact ⟨lift h.1 hp fresh (by omega),h.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

private lemma represent {p q r s t n B S : ℕ} (profile : Profile B S) (bp : 2788425 ≤ B)
    (dvd : 164025 ∣ B) (seed : Span (Rep B) 23 2520000) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pos : 0 < n) (div : B*p*q*r*s*t ∣ n) (size : n < 10^21)
    (hw : n.Weird) (even : 2 ∣ sigma 1 n) (avoid : sigma 1 n ≠ 2*n+2) (avoid₂ : sigma 1 n ≠ 2*n+22)
    (ub : sigma 1 n < 2*n+2520000*(p*q*r*s*t)) : False := by
  have sm := (Nat.le_of_dvd pos div).trans_lt size
  have cap : t < 310000000 := by
    by_contra! ht
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (bp) (show 33 ≤ p by omega)) (show 33 ≤ q by omega)) (show 33 ≤ r by omega)) (show 33 ≤ s by omega)) (ht)
    exact (show ¬2788425*33^4*310000000 < 10^21 by decide) (h.trans_lt sm)
  have pcap : p < 4000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (bp) (show 4000 ≤ p by omega)) (show 4000 ≤ q by omega)) (show 4000 ≤ r by omega)) (show 4000 ≤ s by omega)) (show 4000 ≤ t by omega)
    exact (show ¬2788425*4000^5 < 10^21 by decide) (h.trans_lt sm)
  have qcap : q < 10000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (bp) (show 33 ≤ p by omega)) (show 10000 ≤ q by omega)) (show 10000 ≤ r by omega)) (show 10000 ≤ s by omega)) (show 10000 ≤ t by omega)
    exact (show ¬2788425*33*10000^4 < 10^21 by decide) (h.trans_lt sm)
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 n = 2*n+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]; omega
  have hx : x < 2520000*(p*q*r*s*t) := by omega
  have xlt : x < n := by
    apply hx.trans_le
    apply le_trans _ (Nat.le_of_dvd pos div)
    simpa only [mul_assoc] using Nat.mul_le_mul_right (p*q*r*s*t) (show 2520000 ≤ B by omega)
  apply contradict_weird hw pos he xlt
  apply enlarge _ div
  by_cases xs : x < 23
  · apply enlarge (small xs (by omega) (by omega) (by omega))
    repeat apply dvd_mul_of_dvd_left
    exact dvd
  have fp : ¬ p ∣ B :=
    profile.free pp (by omega)
  have fq : ¬ q ∣ B*p :=
    fresh qp (profile.free qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ B*p*q :=
    fresh rp (fresh rp (profile.free rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p*q*r :=
    fresh sp (fresh sp (fresh sp (profile.free sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ B*p*q*r*s :=
    fresh tp (fresh tp (fresh tp (fresh tp (profile.free tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have h₁ := lift seed pp.pos fp (by omega)
  have h₂ := lift h₁ qp.pos fq (by omega)
  have rc : r < 50000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (bp) (show 33 ≤ p by omega)) (show 33 ≤ q by omega)) (show 50000 ≤ r by omega)) (show 50000 ≤ s by omega)) (show 50000 ≤ t by omega)
    exact (show ¬2788425*33^2*50000^3 < 10^21 by decide) (h.trans_lt sm)
  have big : 7800000000 ≤ 2520000*(p+1)*(q+1)*(r+1) :=
    le_trans (show 7800000000 ≤ 2520000*33*33*33 by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega))
  have h₃ := And.intro (lift h₂ rp.pos fr (by
    have le : 2520000*33*33 ≤ 2520000*(p+1)*(q+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    omega)) big
  have h₄ := carry h₃ sp.pos (by omega) fs
  have h₅ := carry h₄ tp.pos cap ft
  apply h₅.1 x (by omega)
  apply hx.le.trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2520000) (Nat.le_succ p)) (Nat.le_succ q)) (Nat.le_succ r)) (Nat.le_succ s)) (Nat.le_succ t)

namespace Digits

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
    ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 32805 ∧ i ≤ b) ∧ ∑ i ∈ s, i = 3*t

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
    (dvd : 3*d ∣ 32805) (fits : d ≤ v+1) : Window (3*d) (v+d) := by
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

private lemma base : Covers 32805 := by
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
  intro t ht
  obtain ⟨s,hs,he⟩ := h14 t (by omega)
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

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private lemma base_sigma : sigma 1 32805 = 59046 ∧ sigma 1 10935 = 19680 := by
  have a : sigma 1 (3^8) = 9841 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have b : sigma 1 (3^7) = 3280 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have c : sigma 1 5 = 6 := by decide +kernel
  constructor
  · rw [show 32805 = 3^8*5 by decide,
       isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3^8) 5 = 1),a,c]
    decide
  rw [show 10935 = 3^7*5 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3^7) 5 = 1),b,c]
  decide

private lemma finish {d : ℕ} (pos : 0 < d) (cop : Nat.Coprime 32805 d)
    (cover : Covers (32805*d)) (hw : (32805*d).Weird)
    (prim : ∀ k ∈ (32805*d).properDivisors, k.Deficient) : False := by
  have hn := Nat.mul_pos (by decide : 0 < 32805) pos
  have hd := proper_bound hn prim (Nat.mul_pos (by decide : 0 < 10935) pos)
    (show 1 < 3 by decide) (dvd_of_eq (by ring))
  have cop' := Nat.Coprime.of_dvd_left (show 10935 ∣ 32805 by decide) cop
  rw [isMultiplicative_sigma.map_mul_of_coprime cop'.gcd_eq_one,base_sigma.2] at hd
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 (32805*d) = 2*(32805*d)+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,base_sigma.1] at eq
  have hx : 3 ∣ x := by omega
  obtain ⟨y,rfl⟩ := hx
  exact contradict_weird hw hn he (by omega) (cover y (by omega))

private lemma avoids {p : ℕ} (pp : p.Prime) (lo : 11 ≤ p) : ¬ p ∣ 32805 := by
  rw [show 32805 = 3^8*5 by decide,pp.dvd_mul]
  exact not_or_intro (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h))
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

set_option maxHeartbeats 1400000 in
private lemma linear {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 32805*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (32805*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (32805*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have ge {a i : ℕ} (ha : 0 < a) (hi : 0 < i) : a ≤ a^i := by
    simpa using Nat.pow_le_pow_right ha (show 1 ≤ i from hi)
  have gp := ge pp.pos hi
  have gq := ge qp.pos hj
  have gr := ge rp.pos hk
  have gs := ge sp.pos hl
  have gt := ge tp.pos hm
  have gu := ge up.pos ho
  have small := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 32805) (gp)) (gq)) (gr)) (gs)) (gt)) (gu)) size
  have strong : 300 ≤ p*q ∧ 19 ≤ q := by
    have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < 32805 by decide) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)) (pow_pos up.pos o)
    have div : 32805*p*q*r ∣ 32805*p^i*q^j*r^k*s^l*t^m*u^o := by
      iterate 3 apply dvd_mul_of_dvd_left
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (dvd_pow_self p (by omega)))
        (dvd_pow_self q (by omega))) (dvd_pow_self r (by omega))
    have h := proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (show 0 < 32805 by decide) pp.pos) qp.pos) rp.one_lt div
    rw [append_prime qp (fresh qp (avoids qp (by omega)) pp.pos (by omega)),
      append_prime pp (avoids pp (by omega)),base_sigma.1] at h
    by_cases sm : p < 17
    · have cases : p = 11 ∨ p = 13 := by
        by_contra! hh
        have d : p = 12 ∨ p = 14 ∨ p = 15 ∨ p = 16 := by omega
        rcases d with rfl|rfl|rfl|rfl
        · exact (by decide : ¬Nat.Prime 12) pp
        · exact (by decide : ¬Nat.Prime 14) pp
        · exact (by decide : ¬Nat.Prime 15) pp
        exact (by decide : ¬Nat.Prime 16) pp
      rcases cases with rfl|rfl <;> omega
    exact ⟨le_trans (by decide : 300 ≤ 17*19) (Nat.mul_le_mul (by omega) (by omega)),by omega⟩
  have hpq : 300 ≤ p^i*q^j := strong.1.trans (Nat.mul_le_mul gp gq)
  have bpq := Nat.mul_le_mul_left 32805 hpq
  rw [← mul_assoc] at bpq
  have plim : p < 3000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 32805) (show 3000 ≤ p by omega)) (show 3000 ≤ q by omega)) (show 3000 ≤ r by omega)) (show 3000 ≤ s by omega)) (show 3000 ≤ t by omega)) (show 3000 ≤ u by omega)
    exact (show ¬32805*3000^6 < 10^21 by decide) (low.trans_lt small)
  have rlim : r < 5000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 32805) (show 11 ≤ p by omega)) (show 13 ≤ q by omega)) (show 5000 ≤ r by omega)) (show 5000 ≤ s by omega)) (show 5000 ≤ t by omega)) (show 5000 ≤ u by omega)
    exact (show ¬32805*11*13*5000^4 < 10^21 by decide) (low.trans_lt small)
  have tlim : t < 1000000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 32805) (show 11 ≤ p by omega)) (show 13 ≤ q by omega)) (show 21 ≤ r by omega)) (show 23 ≤ s by omega)) (show 1000000 ≤ t by omega)) (show 1000000 ≤ u by omega)
    exact (show ¬32805*11*13*21*23*1000000^2 < 10^21 by decide) (low.trans_lt small)
  have ulim : u < 10000000000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 32805 strong.1) (show 21 ≤ r by omega)) (show 23 ≤ s by omega)) (show 25 ≤ t by omega)) (show 10000000000 ≤ u by omega)
    rw [← mul_assoc 32805 p q] at low
    exact (show ¬32805*300*21*23*25*10000000000 < 10^21 by decide) (low.trans_lt small)
  have h1 := Nat.mul_le_mul (le_refl 32805) ((show 11 ≤ p by omega).trans gp)
  have h2 := bpq
  have h3 := Nat.mul_le_mul h2 ((show 21 ≤ r by omega).trans gr)
  have h4 := Nat.mul_le_mul h3 ((show 23 ≤ s by omega).trans gs)
  have h5 := Nat.mul_le_mul h4 ((show 25 ≤ t by omega).trans gt)
  have fp : ¬ p ∣ 32805 :=
    avoids pp (by omega)
  have fq : ¬ q ∣ 32805*p^i :=
    prime_step qp (avoids qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 32805*p^i*q^j :=
    prime_step rp (prime_step rp (avoids rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 32805*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 32805*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 32805*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c1 := lift base pp.pos fp (by omega) i
  have c2 := lift c1 qp.pos fq (le_trans (by omega) h1) j
  have c3 := lift c2 rp.pos fr (le_trans (by omega) h2) k
  have c4 := lift c3 sp.pos fs (le_trans (by omega) h3) l
  have c5 := lift c4 tp.pos ft (le_trans (by omega) h4) m
  have c6 := lift c5 up.pos fu (le_trans (by omega) h5) o
  have cp : Nat.Coprime 32805 (p^i*q^j*r^k*s^l*t^m*u^o) := by
    simp only [Nat.coprime_mul_iff_right]
    exact And.intro (And.intro (And.intro (And.intro (And.intro ((pp.coprime_iff_not_dvd.mpr fp).symm.pow_right _) ((qp.coprime_iff_not_dvd.mpr (avoids qp (by omega))).symm.pow_right _)) ((rp.coprime_iff_not_dvd.mpr (avoids rp (by omega))).symm.pow_right _)) ((sp.coprime_iff_not_dvd.mpr (avoids sp (by omega))).symm.pow_right _)) ((tp.coprime_iff_not_dvd.mpr (avoids tp (by omega))).symm.pow_right _)) ((up.coprime_iff_not_dvd.mpr (avoids up (by omega))).symm.pow_right _)
  have pos : 0 < p^i*q^j*r^k*s^l*t^m*u^o :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos i) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)) (pow_pos up.pos o)
  simp only [mul_assoc] at hw prim c6 cp pos
  exact finish pos cp c6 hw prim

end Digits

private lemma weaken {p A B V W m : ℕ} (pm : p ≤ m) (pp : 0 < p)
    (hd : A*(p+1)*W < B*p*V) : A*(m+1)*W < B*m*V := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
  calc
    _ = A*W*((m+1)*p) := by ring
    _ ≤ A*W*((p+1)*m) := by
      apply Nat.mul_le_mul_left
      rw [add_mul,add_mul,one_mul,one_mul,mul_comm m p]
      omega
    _ = A*(p+1)*W*m := by ring
    _ < B*p*V*m := Nat.mul_lt_mul_of_pos_right hd (pp.trans_le pm)
    _ = _ := by ring

private lemma low23 {p q r s t M n : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (upper : p < 45) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (ef : n = 3772575*p*q*r*s*t*M) (size : n < 10^21) : M < 434 := by
  have profile := profile23_2_1
  have fp : ¬ p ∣ 3772575 :=
    profile.free pp (by omega)
  have fq : ¬ q ∣ 3772575*p :=
    fresh qp (profile.free qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 3772575*p*q :=
    fresh rp (fresh rp (profile.free rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 3772575*p*q*r :=
    fresh sp (fresh sp (fresh sp (profile.free sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have h := proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos profile.pos pp.pos) qp.pos) rp.pos) sp.pos) tp.one_lt ⟨M,ef⟩
  rw [append_prime sp fs,append_prime rp fr,append_prime qp fq,append_prime pp fp,profile.value] at h
  have defic : 7321704*(45+1)*((q+1)*(r+1)*(s+1)) < 2*3772575*45*(q*r*s) := by
    apply weaken (show p ≤ 45 by omega) pp.pos
    simpa only [← mul_assoc] using h
  have b := cube (L := 369) (B := 3772575*45) (S := 7321704*(45+1)) qp.pos rp.pos sp.pos defic (by decide)
  have bt : 369 ≤ t := by
    by_contra! ht
    have small : q*r*s ≤ t^3 := by
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (Nat.pow_lt_pow_left ht (by decide : 3 ≠ 0)).not_ge (b.trans small)
  by_contra! bad
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3772575 hp) b) bt) bad
  simp only [← mul_assoc] at low
  exact (show ¬3772575*33*369^3*369*434 < 10^21 by decide) (low.trans_lt (ef ▸ size))

private lemma even_tail {p q r s t i j k l m : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (h : p^i*q^j*r^k*s^l*t^m < 1481) :
    2 ∣ sigma 1 (p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)) := by
  have fp : ¬ q ∣ p^(i+1) := fun hh =>
    Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (qp.dvd_of_dvd_pow hh)
  have fr : ¬ r ∣ p^(i+1)*q^(j+1) :=
    prime_step rp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (rp.dvd_of_dvd_pow hh)) qp.pos (by omega)
  have fs : ¬ s ∣ p^(i+1)*q^(j+1)*r^(k+1) :=
    prime_step sp (prime_step sp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (sp.dvd_of_dvd_pow hh)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1) :=
    prime_step tp (prime_step tp (prime_step tp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (tp.dvd_of_dvd_pow hh)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime (tp.coprime_pow_of_not_dvd ft).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (sp.coprime_pow_of_not_dvd fs).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (rp.coprime_pow_of_not_dvd fr).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (qp.coprime_pow_of_not_dvd fp).gcd_eq_one]
  have d {a : ℕ} (ap : a.Prime) (ha : 33 ≤ a) : 2 ∣ sigma 1 (a^(0+1)) := by
    rw [pow_one,sigma_one_apply,ap.divisors,Finset.sum_insert (by have := ap.one_lt; simp; omega),Finset.sum_singleton]
    have h := ap.eq_two_or_odd.resolve_left (by omega)
    omega
  iterate 2 apply dvd_mul_of_dvd_left
  by_cases c : k = 0
  · exact dvd_mul_of_dvd_right (c.symm ▸ d rp (by omega)) _
  apply dvd_mul_of_dvd_left
  by_cases e : j = 0
  · exact dvd_mul_of_dvd_right (e.symm ▸ d qp (by omega)) _
  by_cases f : i = 0
  · exact dvd_mul_of_dvd_left (f.symm ▸ d pp hp) _
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (hp.trans (Nat.le_self_pow (by omega : i ≠ 0) p))
      ((show 33 ≤ q by omega).trans (Nat.le_self_pow e q)))
    ((show 33 ≤ r by omega).trans (Nat.le_self_pow c r))) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  exact False.elim ((show ¬33*33*33*1*1 < 1481 by decide) (low.trans_lt h))

private def allowed (i a : ℕ) : Bool :=
  a.gcd (Nat.factorial 32) == 1 && weight a i % 3 != 0 && weight a i % 5 != 0

private def lin : List ℕ :=
  [37,43,61,67,73,97,103,127,151,157,163,181,193,211,223,241,
   271,277,283,307,313,331,337,367,373,397,421,433,457,463,487,523,
   541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,757,
   787,811,823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,
   1093,1117,1123,1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,1327,1381,1423,
   1447,1453,1471,1483,1531,1543,1567,1591,1597,1621,1627,1657,1663,1681,1693,1723,
   1741,1747,1753,1777,1783,1801,1831,1861,1867,1873,1927,1933,1951,1987,1993,2011,
   2017,2053,2083,2113,2131,2137,2143,2161,2173,2203,2221,2251,2257,2281,2287,2293,
   2311,2341,2347,2371,2377,2383,2437,2467,2473,2491,2503,2521,2551,2557,2593,2617,
   2623,2647,2671,2677,2683]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma lin_list : lin = (List.range' 33 (2700-33)).filter (allowed 1) := by
  decide +kernel

private def sqrs : List ℕ :=
  [41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,
   191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,
   383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,
   569,587,593,599,617,641,647,653,659,677,683,701,719,743,761,773,
   797,809,821,827,839,857,863]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma sqrs_list : sqrs = (List.range' 33 (880-33)).filter (allowed 2) := by
  decide +kernel

set_option maxRecDepth 16000 in
private def hi : List ℕ :=
  [2701,2707,2713,2731,2767,2773,2791,2797,2803,2833,2851,2857,2881,2887,2911,2917,
   2923,2953,2971,3001,3037,3061,3067,3121,3127,3163,3181,3187,3217,3253,3271,3301,
   3307,3313,3331,3337,3343,3361,3373,3391,3397,3403,3433,3457,3463,3481,3511,3517,
   3541,3547,3571,3583,3607,3613,3631,3637,3643,3673,3691,3697,3721,3727,3733,3763,
   3793,3811,3823,3847,3853,3877,3901,3907,3931,3943,3967,4003,4021,4027,4033,4051,
   4057,4087,4093,4111,4141,4153,4171,4177,4183,4201,4231,4243,4261,4273,4297,4327,
   4357,4363,4387,4423,4441,4447,4453,4483,4507,4513,4561,4567,4591,4597,4603,4621,
   4633,4651,4657,4663,4687,4717,4723,4747,4783,4801,4813,4831,4861,4891,4897,4903,
   4933,4951,4957,4987,4993,5011,5023,5041,5077,5101,5107,5113,5143,5167,5197,5227,
   5233,5251,5281,5293,5311,5323,5347,5353,5371,5407,5413,5431,5437,5443,5461,5503,
   5521,5527,5557,5563,5581,5587,5617,5623,5641,5647,5653,5671,5683,5701,5737,5743,
   5767,5791,5821,5827,5851,5857,5881,5893,5917,5923,5953,5977,6007,6031,6037,6043,
   6067,6073,6091,6121,6133,6151,6157,6163,6211,6217,6241,6247,6271,6277,6283,6301,
   6313,6337,6343,6361,6367,6373,6397,6421,6427,6451,6481,6493,6547,6553,6571,6577,
   6607,6637,6661,6667,6673,6691,6697,6703,6733,6751,6763,6781,6793,6823,6841,6847,
   6871,6883,6901,6907,6943,6961,6967,6991,6997,7003,7027,7057,7081,7093,7141,7171,
   7177,7207,7213,7237,7243,7261,7297,7303,7321,7333,7351,7363,7387,7393,7411,7417,
   7477,7507,7537,7561,7573,7591,7597,7603,7621,7663,7681,7687,7717,7723,7741,7747,
   7753,7783,7807,7831,7867,7873,7897,7921,7927,7933,7951,7957,7963,7993,8011,8017,
   8023,8053,8077,8083,8101,8131,8137,8161,8167,8191,8221,8233,8251,8263,8287,8293,
   8311,8317,8353,8377,8383,8413,8431,8443,8461,8467,8473,8521,8527,8557,8563,8581,
   8611,8623,8641,8647,8677,8707,8713,8731,8737,8761,8791,8803,8821,8851,8863,8881,
   8887,8893,8917,8923,8941,8971,8977,9001,9007,9013,9043,9067,9073,9091,9103,9127,
   9133,9151,9157,9181,9187,9211,9241,9271,9277,9283,9301,9307,9313,9337,9343,9391,
   9397,9403,9421,9433,9463,9487,9511,9523,9547,9553,9577,9601,9613,9631,9643,9661,
   9697,9721,9727,9733,9781,9787,9811,9817,9847,9853,9871,9883,9901,9907,9931,9943,
   9967,9973,9991,10027,10033,10057,10093,10111,10117,10123,10141,10147,10177,10201,10207,10243,
   10267,10273,10291,10303,10321,10333,10357,10363,10441,10453,10471,10477,10501,10513,10531,10537,
   10561,10567,10573,10597,10627,10651,10657,10663,10687,10711,10723,10753,10771,10783,10807,10831,
   10837,10861,10867,10873,10891,10903,10921,10951,10957,10981,10987,10993,11023,11041,11047,11071,
   11083,11113,11131,11161,11173,11197,11227,11233,11251,11257,11287,11311,11317,11353,11371,11383,
   11413,11437,11443,11461,11467,11491,11497,11503,11521,11527,11551,11581,11587,11593,11617,11623,
   11653,11677,11701,11731,11743,11773,11797,11821,11827,11833,11857,11863,11881,11887,11911,11923,
   11941,11953,11971,12007,12013,12031,12037,12043,12073,12091,12097,12127,12157,12163,12193,12211,
   12241,12247,12253,12277,12283,12301,12343,12361,12367,12373,12391,12403,12421,12433,12451,12457,
   12487,12511,12517,12541,12547,12553,12577,12583,12601,12613,12637,12643,12667,12697,12703,12721,
   12751,12757,12763,12781,12823,12841,12853,12871,12877,12907,12913,12931,12967,12973,12997,13003,
   13033,13063,13081,13093,13147,13171,13177,13183,13201,13207,13213,13231,13261,13267,13291,13297,
   13303,13327,13333,13381,13393,13411,13417,13441,13477,13483,13513,13537,13561,13567,13591,13597,
   13603,13621,13627,13633,13681,13687,13693,13711,13723,13747,13771,13801,13807,13831,13837,13843,
   13861,13873,13903,13921,13933,13963,13987,14011,14017,14023,14071,14083,14101,14107,14137,14143,
   14173,14197,14221,14227,14233,14251,14257,14281,14293,14317,14323,14341,14347,14401,14407,14431,
   14437,14461,14473,14491,14503,14527,14533,14551,14557,14563,14593,14617,14647,14653,14683,14701,
   14713,14731,14737,14767,14797,14803,14821,14827,14851,14857,14863,14887,14893,14923,14941,14947,
   14983,15007,15013,15031,15061,15073,15091,15121,15133,15151,15163,15187,15193,15217,15241,15247,
   15271,15277,15307,15313,15331,15343,15361,15373,15391,15397,15403,15427,15451,15481,15493,15511,
   15517,15541,15553,15577,15583,15601,15607,15643,15661,15667,15703,15721,15727,15733,15781,15787,
   15811,15817,15823,15853,15871,15877,15901,15907,15913,15931,15937,15943,15973,15991,16021,16033,
   16057,16063,16087,16111,16117,16141,16147,16171,16183,16231,16243,16267,16273,16297,16333,16351,
   16363,16381,16411,16417,16441,16447,16453,16477,16483,16531,16543,16561,16567,16573,16591,16603,
   16633,16651,16657,16693,16717,16741,16747,16801,16831,16837,16843,16867,16873,16897,16903,16921,
   16927,16963,16981,16987,16993,17011,17041,17047,17053,17071,17077,17107,17113,17131,17137,17161,
   17167,17191,17203,17257,17263,17287,17293,17317,17341,17377,17383,17401,17431,17443,17467,17473,
   17491,17497,17533,17551,17557,17581,17587,17593,17617,17623,17653,17671,17683,17707,17713,17737,
   17761,17767,17791,17821,17827,17851,17863,17881,17911,17923,17947,17971,17977,18001,18013,18043,
   18061,18091,18097,18103,18121,18127,18133,18157,18163,18181,18211,18217,18223,18247,18253,18283,
   18301,18307,18313,18367,18391,18397,18427,18433,18451,18457,18463,18481,18493,18511,18517,18523,
   18541,18553,18583,18637,18643,18661,18673,18691,18703,18721,18727,18757,18787,18793,18841,18847,
   18871,18877,18901,18913,18961,18973,19027,19051,19081,19087,19093,19141,19147,19153,19177,19183,
   19207,19213,19231,19237,19267,19273,19291,19303,19321,19333,19351,19381,19387,19417,19423,19441,
   19447,19471,19477,19483,19501,19507,19531,19543,19597,19603,19651,19681,19687,19693,19717,19753,
   19777,19783,19801,19813,19837,19843,19861,19867,19891,19897,19927,19951,19963,19993,20011,20017,
   20023,20047,20071,20101,20107,20113,20131,20143,20161,20173,20191,20203,20221,20227,20233,20257,
   20287,20323,20341,20347,20353,20407,20413,20431,20437,20443,20467,20473,20497,20521,20533,20551,
   20557,20563,20593,20611,20617,20623,20641,20701,20707,20731,20737,20743,20773,20803,20821,20827,
   20833,20857,20887,20941,20947,20971,20983,21001,21013,21031,21037,21061,21067,21103,21121,21127,
   21157,21163,21181,21187,21193,21211,21247,21253,21271,21277,21283,21313,21331,21361,21391,21397,
   21433,21457,21481,21487,21493,21517,21523,21577,21583,21601,21613,21631,21661,21667,21673,21691,
   21727,21733,21751,21757,21787,21817,21823,21841,21871,21877,21883,21937,21943,21961,21991,21997,
   22003,22027,22051,22063,22081,22093,22111,22123,22147,22153,22171,22177,22201,22207,22213,22237,
   22261,22273,22291,22303,22327,22357,22381,22387,22411,22441,22447,22453,22483,22501,22507,22513,
   22531,22543,22567,22573,22597,22621,22651,22657,22663,22681,22717,22741,22753,22777,22783,22801,
   22807,22837,22843,22861,22873,22903,22921,22927,22951,22963,22987,22993,23011,23017,23041,23053,
   23071,23077,23083,23131,23143,23167,23173,23197,23203,23227,23251,23263,23293,23311,23323,23347,
   23371,23377,23383,23407,23431,23473,23497,23521,23533,23557,23563,23581,23587,23593,23623,23641,
   23671,23677,23701,23707,23743,23761,23767,23773,23791,23797,23827,23833,23857,23887,23893,23911,
   23917,23923,23941,23971,23977,24001,24007,24043,24061,24067,24091,24097,24103,24121,24133,24151,
   24163,24181,24217,24223,24247,24253,24307,24313,24337,24373,24391,24421,24433,24457,24481,24487,
   24511,24517,24523,24547,24553,24571,24601,24613,24631,24637,24691,24697,24721,24727,24733,24751,
   24763,24781,24793,24811,24823,24841,24847,24877,24883,24901,24907,24931,24943,24961,24967,24991]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma hi_list : hi = (List.range' 2700 (25000-2700)).filter (allowed 1) := by
  decide +kernel

private def primes : List (ℕ × ℕ) := (lin.map fun p => (p,1)) ++ (sqrs.map fun p => (p,2))

private def groups : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(37,181,[(37,1),(43,1),(61,1),(67,1),(73,1),(97,1),(103,1),(127,1),(151,1),(157,1),(163,1),(181,1)]),
   (193,367,[(193,1),(211,1),(223,1),(241,1),(271,1),(277,1),(283,1),(307,1),(313,1),(331,1),(337,1),(367,1)]),
   (373,577,[(373,1),(397,1),(421,1),(433,1),(457,1),(463,1),(487,1),(523,1),(541,1),(547,1),(571,1),(577,1)]),
   (601,757,[(601,1),(607,1),(613,1),(631,1),(643,1),(661,1),(673,1),(691,1),(727,1),(733,1),(751,1),(757,1)]),
   (787,1021,[(787,1),(811,1),(823,1),(853,1),(877,1),(883,1),(907,1),(937,1),(967,1),(991,1),(997,1),(1021,1)]),
   (1033,1231,[(1033,1),(1051,1),(1063,1),(1087,1),(1093,1),(1117,1),(1123,1),(1153,1),(1171,1),(1201,1),(1213,1),(1231,1)]),
   (1237,1483,[(1237,1),(1291,1),(1297,1),(1303,1),(1321,1),(1327,1),(1381,1),(1423,1),(1447,1),(1453,1),(1471,1),(1483,1)]),
   (1531,1723,[(1531,1),(1543,1),(1567,1),(1591,1),(1597,1),(1621,1),(1627,1),(1657,1),(1663,1),(1681,1),(1693,1),(1723,1)]),
   (1741,1933,[(1741,1),(1747,1),(1753,1),(1777,1),(1783,1),(1801,1),(1831,1),(1861,1),(1867,1),(1873,1),(1927,1),(1933,1)]),
   (1951,2161,[(1951,1),(1987,1),(1993,1),(2011,1),(2017,1),(2053,1),(2083,1),(2113,1),(2131,1),(2137,1),(2143,1),(2161,1)]),
   (2173,2371,[(2173,1),(2203,1),(2221,1),(2251,1),(2257,1),(2281,1),(2287,1),(2293,1),(2311,1),(2341,1),(2347,1),(2371,1)]),
   (2377,2617,[(2377,1),(2383,1),(2437,1),(2467,1),(2473,1),(2491,1),(2503,1),(2521,1),(2551,1),(2557,1),(2593,1),(2617,1)]),
   (2623,2683,[(2623,1),(2647,1),(2671,1),(2677,1),(2683,1)]),
   (41,137,[(41,2),(47,2),(53,2),(59,2),(71,2),(83,2),(89,2),(101,2),(107,2),(113,2),(131,2),(137,2)]),
   (149,263,[(149,2),(167,2),(173,2),(179,2),(191,2),(197,2),(227,2),(233,2),(239,2),(251,2),(257,2),(263,2)]),
   (269,419,[(269,2),(281,2),(293,2),(311,2),(317,2),(347,2),(353,2),(359,2),(383,2),(389,2),(401,2),(419,2)]),
   (431,563,[(431,2),(443,2),(449,2),(461,2),(467,2),(479,2),(491,2),(503,2),(509,2),(521,2),(557,2),(563,2)]),
   (569,701,[(569,2),(587,2),(593,2),(599,2),(617,2),(641,2),(647,2),(653,2),(659,2),(677,2),(683,2),(701,2)]),
   (719,863,[(719,2),(743,2),(761,2),(773,2),(797,2),(809,2),(821,2),(827,2),(839,2),(857,2),(863,2)])]

set_option maxRecDepth 6000 in
private lemma grouped {p i : ℕ} (mem : (p,i) ∈ primes) :
    ∃ g ∈ groups, 33 ≤ g.1 ∧ g.1 ≤ p ∧ p ≤ g.2.1 ∧ (p,i) ∈ g.2.2 := by
  have cover : groups.flatMap (fun g => g.2.2) = primes := by decide +kernel
  have bounds : groups.all (fun g => g.2.2.all (fun x => decide (33 ≤ g.1 ∧ g.1 ≤ x.1 ∧ x.1 ≤ g.2.1))) = true := by decide +kernel
  rw [← cover] at mem
  obtain ⟨g,hg,hp⟩ := List.mem_flatMap.mp mem
  simp only [List.all_eq_true, decide_eq_true_eq] at bounds
  obtain ⟨a,b,c⟩ := bounds g hg (p,i) hp
  exact ⟨g,hg,a,b,c,hp⟩

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (T%(M-T) != 2%(M-T) && T%(M-T) != 22%(M-T) &&
     let t := T/(M-T)+1
     let lhs := T*(t*t+t+1)
     let rhs := M*(t*t)
     lhs != rhs+2 && lhs != rhs+22)

private def row (v T M : ℕ) : Bool :=
  groups.all fun g => decide (g.2.1 ≤ v) || decide (2*M ≤ (M-T)*g.1) ||
    g.2.2.all fun (s,l) => decide (s ≤ v) || last (T * weight s l) (M*s^l)

private def wideRow (v T M : ℕ) : Bool :=
  hi.all fun s => decide (s ≤ v) || last (T * weight s 1) (M*s^1)

private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (M ≤ T) || decide (2*10^21*(M-T)^2 ≤ M*T^2) ||
    (row v T M && (decide (2*10^21 ≤ M*2700^2) || decide (T*2700^2 ≤ M*2699^2) || wideRow v T M))
  | k+1, v, T, M => groups.all fun g =>
    decide (g.2.1 ≤ v) || decide (T*g.1^(k+3) ≤ M*(g.1-1)^(k+3)) || decide (2*10^21 ≤ M*g.1^(k+3)) ||
    g.2.2.all fun (p,i) => decide (p ≤ v) ||
    decide (T*weight p i*p^(k+2) ≤ M*p^i*(p-1)^(k+2)) || decide (2*10^21 ≤ M*p^i*p^(k+2)) ||
    walk k p (T*weight p i) (M*p^i)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert0 : walk 3 32 93656797 94806450 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert1 : walk 3 32 168704263 173538450 = true := by decide +kernel

private lemma candidate {p i : ℕ} (pp : p.Prime) (lo : 33 ≤ p) (lim : p < 25000)
    (sq : i = 2 → p < 880) (hi' : 0 < i) (ui : i ≤ 2)
    (h3 : ¬3 ∣ weight p i) (h5 : ¬5 ∣ weight p i) :
    (p < 2700 → (p,i) ∈ primes) ∧ (2700 ≤ p → p ∈ hi ∧ i = 1) := by
  have cop := (pp.coprime_factorial_of_lt (show 32 < p by omega)).gcd_eq_one
  have good : allowed i p = true := by
    simp [allowed,cop,show weight p i % 3 ≠ 0 from fun h => h3 (Nat.dvd_of_mod_eq_zero h),
      show weight p i % 5 ≠ 0 from fun h => h5 (Nat.dvd_of_mod_eq_zero h)]
  constructor
  · intro small
    rw [primes,List.mem_append,lin_list,sqrs_list]
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · exact .inl (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨List.mem_range'.mpr ⟨p-33,by omega,by omega⟩,good⟩,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨List.mem_range'.mpr ⟨p-33,by omega,by omega⟩,good⟩,rfl⟩)
  intro large
  have ii : i = 1 := by omega
  subst i
  rw [hi_list]
  exact ⟨List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-2700,by omega,by omega⟩,good⟩,rfl⟩

private lemma single_ratio {p a i : ℕ} (hp : 0 < p) (ha : a ≤ p) (hi : 0 < i) (ui : i ≤ 2) :
    weight p i*(a-1) ≤ a*p^i := by
  have H : weight p i*(p-1) ≤ p*p^i := by
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;>
      simp only [weight,if_true,show (2:ℕ) ≠ 1 by decide,if_false,pow_one,sq,Nat.mul_sub,mul_one] <;>
      simp only [add_mul,one_mul,← mul_assoc] <;> omega
  have h : p*(a-1) ≤ (p-1)*a := by rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]; omega
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = weight p i*(p*(a-1)) := by ring
    _ ≤ weight p i*((p-1)*a) := Nat.mul_le_mul_left _ h
    _ = weight p i*(p-1)*a := by rw [mul_assoc]
    _ ≤ p*p^i*a := Nat.mul_le_mul_right _ H
    _ = _ := by ring

private lemma advance {k v p i T M W V : ℕ} (h : walk (k+1) v T M = true)
    (ord : v < p) (mem : (p,i) ∈ primes) (lo : 33 ≤ p) (ip : 0 < i) (iu : i ≤ 2)
    (ab : M*p^i*V < T*weight p i*W) (size : M*p^i*V < 2*10^21)
    (ratio : W*(p-1)^(k+2) ≤ p^(k+2)*V) (low : p^(k+2) ≤ V) :
    walk k p (T*weight p i) (M*p^i) = true := by
  have hi : M*p^i*(p-1)^(k+2) < T*weight p i*p^(k+2) := by
    have pos : 0 < (p-1)^(k+2) := pow_pos (by omega) _
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le V)
    calc
      M*p^i*(p-1)^(k+2)*V = M*p^i*V*(p-1)^(k+2) := by ring
      _ < T*weight p i*W*(p-1)^(k+2) := Nat.mul_lt_mul_of_pos_right ab pos
      _ ≤ T*weight p i*p^(k+2)*V := by simpa only [mul_assoc] using Nat.mul_le_mul_left (T*weight p i) ratio
  have lo : M*p^i*p^(k+2) < 2*10^21 := (Nat.mul_le_mul_left _ low).trans_lt size
  obtain ⟨g,hg,lb,lg,ug,hpg⟩ := grouped mem
  have big : M*g.1^(k+3) < 2*10^21 := by
    have v' := (Nat.pow_le_pow_left lg (k+2)).trans low
    rw [show k+3 = 1+(k+2) by omega,pow_add,pow_one,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left M (lg.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) ip))) v').trans_lt size
  have sm : M*(g.1-1)^(k+3) < T*g.1^(k+3) := by
    have comp : (g.1-1)*p ≤ g.1*(p-1) := by
      rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
      omega
    have h1 := Nat.pow_le_pow_left comp (k+2)
    rw [mul_pow,mul_pow] at h1
    have h2 : W*(g.1-1)^(k+2) ≤ g.1^(k+2)*V := by
      apply le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) (k+2))
      calc
        _ = W*((g.1-1)^(k+2)*p^(k+2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
        _ = g.1^(k+2)*(W*(p-1)^(k+2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ratio
        _ = _ := by ring
    have h3 := single_ratio (by omega : 0 < p) lg ip iu
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p^i*V))
    calc
      _ = M*p^i*V*(g.1-1)^(k+3) := by ring
      _ < T*weight p i*W*(g.1-1)^(k+3) := Nat.mul_lt_mul_of_pos_right ab (pow_pos (by omega) _)
      _ = T*((weight p i*(g.1-1))*(W*(g.1-1)^(k+2))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h2)
      _ = _ := by ring
  have skip : ¬g.2.1 ≤ v := by omega
  rw [walk,List.all_eq_true] at h
  have h' := h g hg
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,skip,sm.not_ge,big.not_ge,false_or] at h'
  simpa only [ord.not_ge,hi.not_ge,lo.not_ge,false_or] using h' (p,i) hpg

private lemma step {a p i V W D E : ℕ} (h : W*D ≤ E*V) (hp : 0 < p) (ha : a ≤ p)
    (hi : 0 < i) (ui : i ≤ 2) : W*weight p i*(D*(a-1)) ≤ E*a*(V*p^i) := by
  rw [mul_mul_mul_comm W,mul_mul_mul_comm E]
  exact Nat.mul_le_mul h (single_ratio hp ha hi ui)

private lemma terminal {T M t i x : ℕ} (hx : x = 2 ∨ x = 22)
    (hh : 22 < T) (ht : 0 < t) (hi : 0 < i) (ui : i ≤ 2)
    (eq : T*weight t i = M*t^i+x) (hd : T < M) (chk : last T M = true) : False := by
  simp only [last,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at chk
  obtain ⟨⟨a,b⟩,c,d⟩ := chk.resolve_left hd.not_ge
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
  · simp only [weight,if_true,pow_one,mul_add,mul_one] at eq
    have he : T = (M-T)*t+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rcases hx with rfl|rfl
    · exact a hr
    exact b hr
  simp only [weight,show (2:ℕ) ≠ 1 by decide,if_false,sq] at eq
  have hd' : 0 < M-T := by omega
  have he : (M-T)*t*t+x = T*t+T := by
    rw [mul_assoc,Nat.sub_mul]
    simp only [mul_add,mul_one] at eq
    omega
  have lo : T/(M-T) < t := by
    apply (Nat.div_lt_iff_lt_mul hd').mpr
    rw [mul_comm]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le t)
    omega
  have hi : t ≤ T/(M-T)+1 := by
    by_contra! bad
    have h := (Nat.div_lt_iff_lt_mul hd').mp (show T/(M-T) < t-1 by omega)
    rw [mul_comm,Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t (show T+(M-T) ≤ (M-T)*t by omega)
    rw [add_mul] at h'
    omega
  have et : T/(M-T)+1 = t := by omega
  rw [et] at c d
  rcases hx with rfl|rfl
  · exact c eq
  exact d eq

private lemma terminal_row {T M s t l m x : ℕ} (hx : x = 2 ∨ x = 22)
    (eq : T*weight s l*weight t m = M*s^l*t^m+x) (hd : T*weight s l < M*s^l)
    (size : M*s^l*t^m < 2*10^21) (st : s+2 ≤ t) (sp : 33 ≤ s)
    (hl : 0 < l) (ul : l ≤ 2) (hm : 0 < m) (um : m ≤ 2)
    (hh : 22 < T*weight s l)
    (row_s : (s < 2700 → (s,l) ∈ primes) ∧ (2700 ≤ s → s ∈ hi ∧ l = 1))
    {r : ℕ} (rs : r+2 ≤ s) (h : walk 0 r T M = true) : False := by
  have hs : 0 < s := by omega
  have ht : 0 < t := by omega
  have le : s^l ≤ weight s l := by
    rcases (show l = 1 ∨ l = 2 by omega) with rfl|rfl <;>
      simp only [weight,if_true,show (2:ℕ) ≠ 1 by decide,if_false,pow_one,sq] <;> omega
  have lt : T < M := by
    by_contra! bad
    exact hd.not_ge (Nat.mul_le_mul bad le)
  have hsm : M*s^2 < 2*10^21 := by
    rw [sq,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left M (by simpa using Nat.pow_le_pow_right hs hl))
      (le_trans (show s ≤ t by omega) (by simpa using Nat.pow_le_pow_right ht hm))).trans_lt size
  have bad : M*T^2 < 2*10^21*(M-T)^2 := by
    have ht : T < (M-T)*s := by
      rw [Nat.sub_mul]
      rcases (show l = 1 ∨ l = 2 by omega) with rfl|rfl
      · simp only [weight,if_true,pow_one,mul_add,mul_one] at hd; omega
      simp only [weight,show (2:ℕ) ≠ 1 by decide,if_false,sq,mul_add,mul_one,← mul_assoc] at hd
      have hh : T*s+T < M*s := by
        apply lt_of_mul_lt_mul_right _ (Nat.zero_le s)
        rw [add_mul]; omega
      omega
    calc
      _ ≤ M*((M-T)*s)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht.le _)
      _ = M*s^2*(M-T)^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hsm (pow_pos (by omega) _)
  simp only [walk,row,wideRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    lt.not_ge,bad.not_ge,false_or] at h
  apply terminal hx hh ht hm um eq hd
  have guard : (M-T)*s < 2*M := by
    have h1 := single_ratio hs (le_refl s) hl ul
    have h2 := single_ratio ht (show s ≤ t by omega) hm um
    have h : M*(s-1)^2 < T*s^2 := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s^l*t^m))
      calc
        M*(s-1)^2*(s^l*t^m) = M*s^l*t^m*(s-1)^2 := by ring
        _ < T*weight s l*weight t m*(s-1)^2 := by
          apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) _); omega
        _ = T*((weight s l*(s-1))*(weight t m*(s-1))) := by ring
        _ ≤ T*((s*s^l)*(s*t^m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = _ := by ring
    rw [Nat.sub_mul]
    have h' : M*s < T*s+2*M := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le s)
      have heq : (s-1)^2+2*s = s*s+1 := by
        obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
        rw [hz,Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
      have he := congrArg (M*·) heq
      rw [mul_add,mul_add,mul_one] at he
      rw [sq s] at h
      rw [add_mul,mul_assoc T s s,mul_assoc M s s,show 2*M*s = M*(2*s) by ring]
      omega
    omega
  by_cases small : s < 2700
  · obtain ⟨g,hg,_,lg,ug,msg⟩ := grouped (row_s.1 small)
    have hg' := h.1 g hg
    have low : (M-T)*g.1 < 2*M := (Nat.mul_le_mul_left _ lg).trans_lt guard
    exact ((hg'.resolve_left (not_or_intro (by omega) low.not_ge)) (s,l) msg).resolve_left (by omega)
  have hi : M*2700^2 < 2*10^21 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2700 ≤ s by omega) _)).trans_lt hsm
  have ratio : M*2699^2 < T*2700^2 := by
    have h1 := single_ratio hs (show 2700 ≤ s by omega) hl ul
    have h2 := single_ratio ht (show 2700 ≤ t by omega) hm um
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s^l*t^m))
    calc
      M*2699^2*(s^l*t^m) = M*s^l*t^m*2699^2 := by ring
      _ < T*weight s l*weight t m*2699^2 := by
        apply Nat.mul_lt_mul_of_pos_right _ (by decide); omega
      _ = T*((weight s l*(2700-1))*(weight t m*(2700-1))) := by rw [show (2700:ℕ)-1=2699 by decide]; ring
      _ ≤ T*((2700*s^l)*(2700*t^m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = _ := by ring
  obtain ⟨mem,rfl⟩ := row_s.2 (by omega)
  exact (h.2.resolve_left (not_or_intro hi.not_ge ratio.not_ge) s mem).resolve_left (by omega)

set_option maxHeartbeats 2400000 in
private lemma avoid {p q r s t i j k l m B S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ui : i ≤ 2) (uj : j ≤ 2) (uk : k ≤ 2) (ul : l ≤ 2) (um : m ≤ 2)
    (hb : 15 ∣ B) (low : 47403225 ≤ B) (cert : walk 3 32 S (2*B) = true)
    {x : ℕ} (hx : x = 2 ∨ x = 22)
    (hd : S*weight p i*weight q j*weight r k*weight s l < 2*B*p^i*q^j*r^k*s^l)
    (hh : 22 < S*weight p i*weight q j*weight r k*weight s l)
    (size : 2*B*p^i*q^j*r^k*s^l*t^m < 2*10^21) (eq : S*weight p i*weight q j*weight r k*weight s l*weight t m = 2*B*p^i*q^j*r^k*s^l*t^m+x) : False := by
  have ab : 2*B*p^i*q^j*r^k*s^l*t^m < S*weight p i*weight q j*weight r k*weight s l*weight t m := by rw [eq]; omega
  have gp : p ≤ p^i := by simpa using Nat.pow_le_pow_right pp.pos hi
  have gq : q ≤ q^j := by simpa using Nat.pow_le_pow_right qp.pos hj
  have gr : r ≤ r^k := by simpa using Nat.pow_le_pow_right rp.pos hk
  have gs : s ≤ s^l := by simpa using Nat.pow_le_pow_right sp.pos hl
  have gt : t ≤ t^m := by simpa using Nat.pow_le_pow_right tp.pos hm
  have rlim : r < 2700 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 2700 ≤ r^k by exact le_trans (by omega : 2700 ≤ r) gr)) (show 2700 ≤ s^l by exact le_trans (by omega : 2700 ≤ s) gs)) (show 2700 ≤ t^m by exact le_trans (by omega : 2700 ≤ t) gt)
    exact (show ¬2*47403225*33^2*2700^3 < 2*10^21 by decide) (h.trans_lt size)
  have slim : s < 25000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 33 ≤ r^k by exact le_trans (by omega : 33 ≤ r) gr)) (show 25000 ≤ s^l by exact le_trans (by omega : 25000 ≤ s) gs)) (show 25000 ≤ t^m by exact le_trans (by omega : 25000 ≤ t) gt)
    exact (show ¬2*47403225*33^3*25000^2 < 2*10^21 by decide) (h.trans_lt size)
  have sqi : i = 2 → p < 880 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 880^2 ≤ p^i by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 33 ≤ r^k by exact le_trans (by omega : 33 ≤ r) gr)) (show 880 ≤ s^l by exact le_trans (by omega : 880 ≤ s) gs)) (show 880 ≤ t^m by exact le_trans (by omega : 880 ≤ t) gt)
    exact (show ¬2*47403225*33^2*880^4 < 2*10^21 by decide) (h.trans_lt size)
  have sqj : j = 2 → q < 880 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 880^2 ≤ q^j by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 33 ≤ r^k by exact le_trans (by omega : 33 ≤ r) gr)) (show 880 ≤ s^l by exact le_trans (by omega : 880 ≤ s) gs)) (show 880 ≤ t^m by exact le_trans (by omega : 880 ≤ t) gt)
    exact (show ¬2*47403225*33^2*880^4 < 2*10^21 by decide) (h.trans_lt size)
  have sqk : k = 2 → r < 880 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 880^2 ≤ r^k by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 880 ≤ s^l by exact le_trans (by omega : 880 ≤ s) gs)) (show 880 ≤ t^m by exact le_trans (by omega : 880 ≤ t) gt)
    exact (show ¬2*47403225*33^2*880^4 < 2*10^21 by decide) (h.trans_lt size)
  have sql : l = 2 → s < 880 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 33 ≤ r^k by exact le_trans (by omega : 33 ≤ r) gr)) (show 880^2 ≤ s^l by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 880 ≤ t^m by exact le_trans (by omega : 880 ≤ t) gt)
    exact (show ¬2*47403225*33^3*880^3 < 2*10^21 by decide) (h.trans_lt size)
  have h3 : ¬3 ∣ S*weight p i*weight q j*weight r k*weight s l*weight t m := by
    have d3 : 3 ∣ B := dvd_trans (by decide) hb
    rw [eq,Nat.dvd_add_right (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right d3 2)]
    rcases hx with rfl|rfl <;> decide
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at h3
  obtain ⟨⟨⟨⟨⟨_,p3⟩,q3⟩,r3⟩,s3⟩,_⟩ := h3
  have h5 : ¬5 ∣ S*weight p i*weight q j*weight r k*weight s l*weight t m := by
    have d5 : 5 ∣ B := dvd_trans (by decide) hb
    rw [eq,Nat.dvd_add_right (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right d5 2)]
    rcases hx with rfl|rfl <;> decide
  simp only [(show Nat.Prime 5 by decide).dvd_mul,not_or] at h5
  obtain ⟨⟨⟨⟨⟨_,p5⟩,q5⟩,r5⟩,s5⟩,_⟩ := h5
  have mp := candidate pp (by omega) (by omega) sqi hi ui p3 p5
  have mq := candidate qp (by omega) (by omega) sqj hj uj q3 q5
  have mr := candidate rp (by omega) (by omega) sqk hk uk r3 r5
  have ms := candidate sp (by omega) (by omega) sql hl ul s3 s5
  have a1 : walk 2 p (S*weight p i) (2*B*p^i) = true := by
    apply advance (W := weight q j*weight r k*weight s l*weight t m) (V := q^j*r^k*s^l*t^m) cert (by omega) (mp.1 (by omega)) (by omega) hi ui
    · simpa only [← mul_assoc] using ab
    · simpa only [← mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) qp.pos (by omega : p ≤ q) hj uj
      have b2 := step b1 rp.pos (by omega : p ≤ r) hk uk
      have b3 := step b2 sp.pos (by omega : p ≤ s) hl ul
      have b4 := step b3 tp.pos (by omega : p ≤ t) hm um
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 2+2 = 4 by decide] using b4
    · change p^4 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show p ≤ q by omega).trans gq) ((show p ≤ r by omega).trans gr)) ((show p ≤ s by omega).trans gs)) ((show p ≤ t by omega).trans gt)
  have a2 : walk 1 q (S*weight p i*weight q j) (2*B*p^i*q^j) = true := by
    apply advance (W := weight r k*weight s l*weight t m) (V := r^k*s^l*t^m) a1 (by omega) (mq.1 (by omega)) (by omega) hj uj
    · simpa only [← mul_assoc] using ab
    · simpa only [← mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) rp.pos (by omega : q ≤ r) hk uk
      have b2 := step b1 sp.pos (by omega : q ≤ s) hl ul
      have b3 := step b2 tp.pos (by omega : q ≤ t) hm um
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 1+2 = 3 by decide] using b3
    · change q^3 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((show q ≤ r by omega).trans gr) ((show q ≤ s by omega).trans gs)) ((show q ≤ t by omega).trans gt)
  have a3 : walk 0 r (S*weight p i*weight q j*weight r k) (2*B*p^i*q^j*r^k) = true := by
    apply advance (W := weight s l*weight t m) (V := s^l*t^m) a2 (by omega) (mr.1 (by omega)) (by omega) hk uk
    · simpa only [← mul_assoc] using ab
    · simpa only [← mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) sp.pos (by omega : r ≤ s) hl ul
      have b2 := step b1 tp.pos (by omega : r ≤ t) hm um
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 0+2 = 2 by decide] using b2
    · change r^2 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul ((show r ≤ s by omega).trans gs) ((show r ≤ t by omega).trans gt)
  exact terminal_row hx eq hd size st (by omega) hl ul hm um hh ms rs a3

private lemma end_case {p q r s t i j k l m B S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ui : i ≤ 2) (uj : j ≤ 2) (uk : k ≤ 2) (ul : l ≤ 2) (um : m ≤ 2)
    (profile : Profile B S) (dv : 15 ∣ B) (low : 47403225 ≤ B) (ss : 22 < S) (cert : walk 3 32 S (2*B) = true)
    {x : ℕ} (hx : x = 2 ∨ x = 22)
    (size : B*p^i*q^j*r^k*s^l*t^m < 10^21) (prim : ∀ d ∈ (B*p^i*q^j*r^k*s^l*t^m).properDivisors, d.Deficient)
    (eq : sigma 1 (B*p^i*q^j*r^k*s^l*t^m) = 2*(B*p^i*q^j*r^k*s^l*t^m)+x) : False := by
  have bp : 0 < B := profile.pos
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bp) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)
  have hd := proper_bound (Nat.mul_pos pos (pow_pos tp.pos m)) prim pos
    (show 1 < t^m by exact lt_of_lt_of_le tp.one_lt (by simpa using Nat.pow_le_pow_right tp.pos hm)) (dvd_refl _)
  have fp : ¬ p ∣ B :=
    profile.free pp (by omega)
  have fq : ¬ q ∣ B*p^i :=
    prime_step qp (profile.free qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ B*p^i*q^j :=
    prime_step rp (prime_step rp (profile.free rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (profile.free sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ B*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (profile.free tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  rw [sigma_step sp fs hl ul,
      sigma_step rp fr hk uk,
      sigma_step qp fq hj uj,
      sigma_step pp fp hi ui,profile.value] at hd
  rw [sigma_step tp ft hm um,
      sigma_step sp fs hl ul,
      sigma_step rp fr hk uk,
      sigma_step qp fq hj uj,
      sigma_step pp fp hi ui,profile.value] at eq
  have sm := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc] at hd sm eq
  have hh : 22 < S*weight p i*weight q j*weight r k*weight s l := by
    apply ss.trans_le
    iterate 4 apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold weight; split <;> omega))
    exact le_rfl
  exact avoid pp qp rp sp tp hp pq qr rs st hi hj hk hl hm ui uj uk ul um dv low cert hx hd hh sm eq

private lemma excess_bound {d : ℕ} (hd : 0 < d) (cop : Nat.Coprime (3^8) d)
    (prim : ∀ f ∈ (3^8*d).properDivisors, f.Deficient) :
    sigma 1 (3^8*d) = 9841*sigma 1 d ∧ 4920*sigma 1 (3^8*d) < 9841*(3^8*d) := by
  have a : sigma 1 (3^8) = 9841 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have b : sigma 1 (3^7) = 3280 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have low := proper_bound (Nat.mul_pos (by decide : 0 < 3^8) hd) prim
    (Nat.mul_pos (by decide : 0 < 3^7) hd) (show 1 < 3 by decide) (dvd_of_eq (by ring))
  have cop' := Nat.Coprime.of_dvd_left (show 3^7 ∣ 3^8 by decide) cop
  rw [isMultiplicative_sigma.map_mul_of_coprime cop'.gcd_eq_one,b] at low
  rw [isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,a]
  constructor
  · rfl
  omega

private lemma cop_tail {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    {z : ℕ} (hz : 0 < z) (zl : z ≤ 23) (i j k l m : ℕ) :
    Nat.Coprime z (p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)) := by
  simp only [Nat.coprime_mul_iff_right]
  exact And.intro (And.intro (And.intro (And.intro ((pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _) ((qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((sp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((tp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)

set_option synthInstance.maxSize 4096 in
private lemma cases_of_small {w a b : ℕ} (cases : w = 17 ∨ w = 19 ∨ w = 23)
    (wp : w.Prime) (lim : 5^a*w^b < 1481)
    (lim17 : w = 17 → 5^a*w^b < 327) (lim23 : w = 23 → 5^a*w^b < 434)
    (nc5 : ¬3 ∣ sigma 1 (5^(a+2))) (ncw : ¬3 ∣ sigma 1 (w^(b+1)))
    (nw : ¬5 ∣ sigma 1 (w^(b+1))) :
    (w = 17 ∧ a = 0 ∧ b = 1) ∨
      (w = 23 ∧ a = 0 ∧ b = 1) := by
  rw [sigma_one_apply_prime_pow wp] at ncw nw
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at nc5
  have w0 : 0 < w := wp.pos
  have asmall : a < 5 := by
    by_contra! bad
    exact (show ¬ 5^5 < 1481 by decide) ((Nat.pow_le_pow_right (by decide) bad).trans_lt
      ((Nat.le_mul_of_pos_right _ (pow_pos w0 b)).trans_lt lim))
  have bsmall : b < 3 := by
    by_contra! bad
    have hu := Nat.le_mul_of_pos_left (w^b) (pow_pos (show 0 < 5 by decide) a)
    exact (show ¬ 17^3 < 1481 by decide) ((Nat.pow_le_pow_left (show 17 ≤ w by omega) _).trans_lt
      ((Nat.pow_le_pow_right w0 bad).trans_lt (hu.trans_lt lim)))
  have check : ∀ W : Fin 24, ∀ A : Fin 5, ∀ C : Fin 3,
      let w := W.val
      let a := A.val
      let b := C.val
      (w = 17 ∨ w = 19 ∨ w = 23) → 5^a*w^b < 1481 →
      (w = 17 → 5^a*w^b < 327) → (w = 23 → 5^a*w^b < 434) →
      (¬3 ∣ (∑ i ∈ range (a+2+1), 5^i : ℕ)) → (¬3 ∣ (∑ i ∈ range (b+1+1), w^i : ℕ)) →
      (¬5 ∣ (∑ i ∈ range (b+1+1), w^i : ℕ)) →
      (w = 17 ∧ a = 0 ∧ b = 1) ∨
      (w = 23 ∧ a = 0 ∧ b = 1) := by
    dsimp only
    decide +kernel
  exact check ⟨w,by omega⟩ ⟨a,asmall⟩ ⟨b,bsmall⟩ cases lim lim17 lim23 nc5 ncw nw

private lemma cap_bound {B S L K p q r s t M n : ℕ}
    (profile : Profile B S) (coef : (2*B-S)*L ≤ 4*S) (large : 10^21 ≤ B*L^5*K)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (ef : n = B*p*q*r*s*t*M) (size : n < 10^21) : M < K := by
  have vol := tail_volume pp qp rp sp tp (by omega) pq qr rs st profile coef pos prim ⟨M,ef⟩
  by_contra! bad
  have le := Nat.mul_le_mul (Nat.mul_le_mul_left B vol) bad
  simp only [← mul_assoc] at le
  exact (large.trans le).not_gt (ef ▸ size)

private lemma extra_bound {p q r s t i j k l m : ℕ}
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (h : p^i*q^j*r^k*s^l*t^m < p*p) : i+j+k+l+m ≤ 1 := by
  have pos : 0 < p := by omega
  by_contra! big
  have low := Nat.pow_le_pow_right pos (show 2 ≤ i+j+k+l+m from big)
  simp only [pow_add,sq] at low
  exact h.not_ge (low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (le_refl (p^i)) (Nat.pow_le_pow_left (by omega : p ≤ q) j)) (Nat.pow_le_pow_left (by omega : p ≤ r) k))
    (Nat.pow_le_pow_left (by omega : p ≤ s) l)) (Nat.pow_le_pow_left (by omega : p ≤ t) m)))

set_option maxHeartbeats 4600000 in
private lemma nonlinear {w p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (wp : w.Prime) (pw : w < p) (cases : w = 17 ∨ w = 19 ∨ w = 23) (cutoff : w = 23 → p < 45) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (a b i j k l m : ℕ) {n : ℕ}
    (shape : n = 3^8*(5^(a+2)*(w^(b+1)*(p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)))))
    (size : n < 10^21) (hw : n.Weird) (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let R := p^i*q^j*r^k*s^l*t^m
  let V := p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)
  let M := 5^a*w^b*R
  let d := 5^(a+2)*(w^(b+1)*V)
  have es : n = 3^8*d := shape
  have ef : n = 164025*w*p*q*r*s*t*M := by
    rw [shape]
    unfold M R
    simp only [pow_add,pow_one]
    ring
  have rp' : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos i) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  have vp : 0 < V := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos (i+1)) (pow_pos qp.pos (j+1))) (pow_pos rp.pos (k+1))) (pow_pos sp.pos (l+1))) (pow_pos tp.pos (m+1))
  have dp : 0 < d := Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (pow_pos wp.pos _) vp)
  have pos : 0 < n := es.symm ▸ Nat.mul_pos (show 0 < 3^8 by decide) dp
  have div : 164025*w*p*q*r*s*t ∣ n := ⟨M,ef⟩
  have wm : 17 ≤ w := by omega
  have wx : w ≤ 23 := by omega
  have d2 : 164025*w*p*q ∣ n := by
    refine dvd_trans ?_ div
    iterate 3 apply dvd_mul_of_dvd_left
    exact dvd_refl _
  have hp : 33 ≤ p := by
    rcases cases with rfl|rfl|rfl
    · have h := next_bound pp qp pw wm rfl profile17_2_1 pos prim d2
      omega
    · have h := next_bound pp qp pw wm rfl profile19_2_1 pos prim d2
      omega
    · have h := next_bound pp qp pw wm rfl profile23_2_1 pos prim d2
      omega
  have lim17 : w = 17 → M < 327 := by
    intro e; subst w
    exact cap_bound (L := 256) profile17_2_1 (by decide) (by decide)
      pp qp rp sp tp hp pq qr rs st pos prim ef size
  have lim19 : w = 19 → M < 1481 := by
    intro e; subst w
    exact cap_bound (L := 185) profile19_2_1 (by decide) (by decide)
      pp qp rp sp tp hp pq qr rs st pos prim ef size
  have lim23 : w = 23 → M < 434 := by
    intro e; subst w
    exact low23 pp qp rp sp tp hp (by omega) pq qr rs st pos prim ef size
  have cap : M < 1481 := by
    rcases cases with hh|hh|hh
    · exact (lim17 hh).trans (by decide)
    · exact lim19 hh
    exact (lim23 hh).trans (by decide)
  have lower : w = 19 → 47 ≤ p := by
    intro h
    subst w
    have h := next_bound pp qp pw wm rfl profile19_2_1 pos prim d2
    omega
  have cop3 : Nat.Coprime (3^8) d := by
    refine Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),?_⟩)
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (wp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm,
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m⟩
  have bd := excess_bound dp cop3 (es ▸ prim)
  rw [← es] at bd
  have hm : R ≤ M := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos (by decide) _) (pow_pos wp.pos _))
  have ex : i+j+k+l+m ≤ 1 := by
    apply extra_bound hp pq qr rs st
    rcases cases with h|h|h
    · exact lt_of_lt_of_le (hm.trans_lt (lim17 h))
        (le_trans (by decide : 327 ≤ 33*33) (Nat.mul_le_mul hp hp))
    · exact lt_of_lt_of_le (hm.trans_lt cap)
        (le_trans (by decide : 1481 ≤ 47*47) (Nat.mul_le_mul (lower h) (lower h)))
    exact lt_of_lt_of_le (hm.trans_lt (lim23 h))
      (le_trans (by decide : 434 ≤ 33*33) (Nat.mul_le_mul hp hp))
  have exps : i+1 ≤ 2 ∧ j+1 ≤ 2 ∧ k+1 ≤ 2 ∧ l+1 ≤ 2 ∧ m+1 ≤ 2 := by
    clear * - ex
    omega
  obtain ⟨ui,uj,uk,ul,um⟩ := exps
  have ev : 2 ∣ sigma 1 V := even_tail (i := i) (j := j) (k := k) (l := l) (m := m) pp qp rp sp tp hp pq qr rs st (hm.trans_lt cap)
  have cop5 : Nat.Coprime (5^(a+2)) (w^(b+1)*V) := by
    exact Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (wp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm,
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m⟩)
  have copw : Nat.Coprime (w^(b+1)) V := Nat.Coprime.pow_left _
    (cop_tail pp qp rp sp tp hp pq qr rs st wp.pos wx i j k l m)
  have even : 2 ∣ sigma 1 n := by
    rw [bd.1]
    unfold d
    rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime copw.gcd_eq_one]
    iterate 3 apply dvd_mul_of_dvd_right
    exact ev
  have ub : sigma 1 n < 2*n+2520000*(p*q*r*s*t) := by
    have low : n ≤ 164025*23*1481*(p*q*r*s*t) := by
      rw [ef,show 164025*23*1481*(p*q*r*s*t) = 164025*23*p*q*r*s*t*1481 by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ wx)))))) cap.le
    have ratio := bd.2
    clear * - low ratio
    omega
  suffices avoid : ∀ x : ℕ, x = 2 ∨ x = 22 → sigma 1 n = 2*n+x → False from
    (by
      have run := fun {S : ℕ} (profile : Profile (164025*w) S) => represent profile (by omega) (Nat.dvd_mul_right _ _) (grow wp wm wx) pp qp rp sp tp hp pq qr rs st pos div size hw even (avoid 2 (.inl rfl)) (avoid 22 (.inr rfl)) ub
      rcases cases with rfl|rfl|rfl
      · exact run profile17_2_1
      · exact run profile19_2_1
      exact run profile23_2_1)
  intro x hx eq
  have nc : ¬ 3 ∣ sigma 1 n := by
    rw [eq,Nat.dvd_add_right (show 3 ∣ 2*n by rw [es]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _)]
    rcases hx with rfl|rfl <;> decide
  rw [bd.1] at nc
  unfold d at nc
  rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime copw.gcd_eq_one] at nc
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at nc
  have lim : 5^a*w^b < 1481 := (Nat.le_mul_of_pos_right _ rp').trans_lt cap
  have nw : ¬ 5 ∣ sigma 1 (w^(b+1)) := by
    have bad : ¬ 5 ∣ sigma 1 n := by
      have h5 : 5 ∣ 164025*w*p*q := by
        iterate 3 apply dvd_mul_of_dvd_left
        decide
      rw [eq,Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_trans h5 d2) 2)]
      rcases hx with rfl|rfl <;> decide
    rw [bd.1] at bad
    unfold d at bad
    rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime copw.gcd_eq_one] at bad
    intro hh
    exact bad (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hh _) _) _)
  have small := cases_of_small cases wp lim
    (fun e => (Nat.le_mul_of_pos_right _ rp').trans_lt (lim17 e))
    (fun e => (Nat.le_mul_of_pos_right _ rp').trans_lt (lim23 e)) nc.2.1 nc.2.2.1 nw
  rcases small with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have en : n = 47403225*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      profile17_2_2 (by decide) (by decide) (by decide) cert0 hx size prim eq
  · have en : n = 86769225*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      profile23_2_2 (by decide) (by decide) (by decide) cert1 hx size prim eq

private lemma shift {j k : ℕ} (h : j ≤ k) : ∃ l, k = l+j := ⟨k-j,by omega⟩

end Tail8

open Tail8 in
set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro ⟨high,fixed⟩ n size odd ab prim h3 card h5 h7 e3
  by_contra contra
  obtain ⟨w,p,q,r,s,t,v,z,i,j,k,l,m,wp,pp,qp,rp,sp,tp,lo,pw,pq,qr,rs,st,hv,hz,hi,hj,hk,hl,hm,shape⟩ :=
    sorted odd h3 card h5 h7 e3
  have ordered : (∀ x ∈ ([(3,8),(5,v),(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] : List (ℕ × ℕ)), x.1.Prime) ∧
      ([(3,8),(5,v),(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · exact ⟨Nat.prime_three,by decide,wp,pp,qp,rp,sp,tp⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ h => h.elim,List.Pairwise.nil⟩ <;> omega
  have tail : ∀ p : ℕ, p.Prime → 11 ≤ p → Odd p :=
    fun p hp lo => Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hw : n.Weird := ⟨ab,contra⟩
  have first : w < 25 := by
    by_contra! hh
    refine high [(3,8),(5,v)] [(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,hv,by intro h; contradiction⟩ .nil)
    · simp only [List.foldr]
      exact ⟨hh,by omega,wp,tail _ wp lo,hz,pw,by omega,pp,tail _ pp (by omega),hi,
        pq,by omega,qp,tail _ qp (by omega),hj,qr,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,st,by omega,tp,tail _ tp (by omega),hm,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  by_cases eq : v = 1
  · subst v
    rw [shape] at size hw prim
    exact Digits.linear wp pp qp rp sp tp lo pw pq qr rs st hz hi hj hk hl hm size hw prim
  have v2 : 2 ≤ v := by omega
  by_cases done : w = 23 ∧ 45 ≤ p
  · obtain ⟨rfl,hp⟩ := done
    refine fixed [(3,8),(5,v),(23,z)] [(p,i),(q,j),(r,k),(s,l),(t,m)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,v2,by intro h; contradiction⟩ (.cons ⟨wp,rfl,hz,by intro h; contradiction⟩ .nil))
    · simp only [List.foldr]
      exact ⟨hp,by omega,pp,tail _ pp (by omega),hi,
        pq,by omega,qp,tail _ qp (by omega),hj,qr,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,st,by omega,tp,tail _ tp (by omega),hm,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  have dv : 164025*w*p ∣ n := by
    rw [shape]
    iterate 4 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 v2))
      (dvd_pow_self w (by omega))) (dvd_pow_self p (by omega))
  have pos : 0 < n := Nat.pos_of_ne_zero (by intro h; rw [h] at odd; simp at odd)
  have cases : w = 17 ∨ w = 19 ∨ w = 23 := by
    rcases split_prime wp lo with rfl|rfl|h|h|h|h
    · have b := proper_bound pos prim profile11_2_1.pos pp.one_lt dv
      rw [profile11_2_1.value] at b; omega
    · have b := proper_bound pos prim profile13_2_1.pos pp.one_lt dv
      rw [profile13_2_1.value] at b; omega
    all_goals omega
  obtain ⟨a,rfl⟩ := shift v2
  obtain ⟨b,rfl⟩ := shift hz
  obtain ⟨c,rfl⟩ := shift hi
  obtain ⟨d,rfl⟩ := shift hj
  obtain ⟨e,rfl⟩ := shift hk
  obtain ⟨f,rfl⟩ := shift hl
  obtain ⟨g,rfl⟩ := shift hm
  refine nonlinear pp qp rp sp tp wp (by omega) cases (by omega) pq qr rs st a b c d e f g ?_ size hw prim
  simp only [shape,mul_assoc]
