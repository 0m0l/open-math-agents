import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Sort the eight prime factors. The supplied closures treat a third prime at
least 25 and the high tail after 23. When 5 occurs once, lift multiples of 3
by base-p digits. Higher powers leave 17, 19 and 23 by deficiency. Starting
with 3^9·25, the divisor-sum interval lifts over these primes and the five
remaining primes. Deficiency after dividing by 3 bounds the excess. AM-GM on
four reciprocals bounds the extra powers. Only excesses 2 and 22 need a
search, and they leave six prefixes. Check the final prime via a remainder
or the exact quotient for its square. -/
namespace Tail9
open Finset ArithmeticFunction

private lemma sorted {n : ℕ} (odd : Odd n) (h3 : 3 ∣ n) (card : n.primeFactors.card = 8)
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (e3 : n.factorization 3 = 9) :
    ∃ w p q r s t v z i j k l m : ℕ,
    w.Prime ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
    11 ≤ w ∧ w+2 ≤ p ∧ p+2 ≤ q ∧ q+2 ≤ r ∧ r+2 ≤ s ∧ s+2 ≤ t ∧
    0 < v ∧ 0 < z ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧ 0 < m ∧
    n = 3^9*5^v*w^z*p^i*q^j*r^k*s^l*t^m := by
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
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 492075 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 45 107 := by
  have cert : ∀ t : Fin 108, 23 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 492075 ∧ i ≤ 45 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 492075 ∧ 410000 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 492075 ∧ d + 22 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 492074 410000 := by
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

private lemma initial_span : Window 492074 410000 :=
  extend (ds := [75,81,135,225,243,405,675,729,1215,2025,2187,
   3645,6075,6561,10935,18225,19683,32805,54675,98415,164025]) start (by decide)

private lemma low : Span (Rep 492075) 23 410000 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma small {x : ℕ} (hx : x < 23) (even : 2 ∣ x)
    (h2 : x ≠ 2) (h22 : x ≠ 22) : Rep 492075 x := by
  have check : ∀ t : Fin 23, 2 ∣ t.val → t.val ≠ 2 → t.val ≠ 22 →
      reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 492075 := by decide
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
    (eb : B = 3^9*5^a*w^b) (es : S = 29524*(∑ i ∈ range (a+1), 5^i)*(∑ i ∈ range (b+1), w^i))
    (cop : Nat.Coprime (3^9*5^a) (w^b)) : Profile B S := by
  rw [eb]
  refine ⟨?_,Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos wp.pos _),?_⟩
  · have h : sigma 1 (3^9) = 29524 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
      decide +kernel
    have hc := Nat.Coprime.pow_right a (show Nat.Coprime (3^9) 5 by decide)
    rw [isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one,h,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5),sigma_one_apply_prime_pow wp,es]
  intro p pp hp
  simp only [pp.dvd_mul,not_or]
  exact ⟨⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h),
    fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (pp.dvd_of_dvd_pow h)⟩,
    fun h => Nat.not_dvd_of_pos_of_lt wp.pos (by omega) (pp.dvd_of_dvd_pow h)⟩

private lemma profile11_2_1 : Profile 5412825 10982928 :=
  prefix_profile (w := 11) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile13_2_1 : Profile 6396975 12813416 :=
  prefix_profile (w := 13) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile17_2_1 : Profile 8365275 16474392 :=
  prefix_profile (w := 17) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile19_2_1 : Profile 9349425 18304880 :=
  prefix_profile (w := 19) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile23_2_1 : Profile 11317725 21965856 :=
  prefix_profile (w := 23) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile17_2_2 : Profile 142209675 280979908 :=
  prefix_profile (w := 17) (a := 2) (b := 2) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile19_4_1 : Profile 233735625 461164880 :=
  prefix_profile (w := 19) (a := 4) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile19_2_3 : Profile 3375142425 6626366560 :=
  prefix_profile (w := 19) (a := 2) (b := 3) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile23_2_2 : Profile 260307675 506129932 :=
  prefix_profile (w := 23) (a := 2) (b := 2) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma profile23_4_2 : Profile 6507691875 12751208932 :=
  prefix_profile (w := 23) (a := 4) (b := 2) (by decide) (by decide) rfl (by decide +kernel) (by decide)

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
    (lo : 17 ≤ w) (base : B = 492075*w) (profile : Profile B S)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient) (div : B*p*q ∣ n) :
    S*(p+1) < 2*(B*p) := by
  have h := proper_bound pos prim (Nat.mul_pos profile.pos pp.pos) qp.one_lt div
  have fr : ¬ p ∣ B := by
    rw [base,show 492075 = 3^9*5^2 by decide]
    simp only [pp.dvd_mul,not_or]
    exact ⟨⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h),
      fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (pp.dvd_of_dvd_pow h)⟩,
      Nat.not_dvd_of_pos_of_lt (by omega) pw⟩
  rwa [append_prime pp fr,profile.value] at h

private lemma grow {w : ℕ} (wp : w.Prime) (hw : 17 ≤ w) (uw : w ≤ 23) : Span (Rep (492075*w)) 23 7380000 := by
  have fr : ¬ w ∣ 492075 := by
    rw [show 492075 = 3^9*5^2 by decide]
    simp only [wp.dvd_mul,not_or]
    exact ⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (wp.dvd_of_dvd_pow h),
      fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (wp.dvd_of_dvd_pow h)⟩
  exact fun x hx h => lift low wp.pos fr (by omega) x hx (by omega)

private lemma carry {n p v : ℕ} (h : Span (Rep n) 23 v ∧ 7500000000 ≤ v)
    (hp : 0 < p) (small : p < 105000000) (fresh : ¬ p ∣ n) :
    Span (Rep (n*p)) 23 (v*(p+1)) ∧ 7500000000 ≤ v*(p+1) := by
  exact ⟨lift h.1 hp fresh (by omega),h.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

private lemma represent {p q r s t n B S : ℕ} (profile : Profile B S) (bp : 8365275 ≤ B)
    (dvd : 492075 ∣ B) (seed : Span (Rep B) 23 7380000) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pos : 0 < n) (div : B*p*q*r*s*t ∣ n) (size : n < 10^21)
    (hw : n.Weird) (even : 2 ∣ sigma 1 n) (avoid : sigma 1 n ≠ 2*n+2) (avoid₂ : sigma 1 n ≠ 2*n+22)
    (ub : sigma 1 n < 2*n+7380000*(p*q*r*s*t)) : False := by
  have sm := (Nat.le_of_dvd pos div).trans_lt size
  have cap : t < 105000000 := by
    by_contra! ht
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (bp) (show 33 ≤ p by omega)) (show 33 ≤ q by omega)) (show 33 ≤ r by omega)) (show 33 ≤ s by omega)) (ht)
    exact (show ¬8365275*33^4*105000000 < 10^21 by decide) (h.trans_lt sm)
  have pcap : p < 4000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (bp) (show 4000 ≤ p by omega)) (show 4000 ≤ q by omega)) (show 4000 ≤ r by omega)) (show 4000 ≤ s by omega)) (show 4000 ≤ t by omega)
    exact (show ¬8365275*4000^5 < 10^21 by decide) (h.trans_lt sm)
  have qcap : q < 10000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (bp) (show 33 ≤ p by omega)) (show 10000 ≤ q by omega)) (show 10000 ≤ r by omega)) (show 10000 ≤ s by omega)) (show 10000 ≤ t by omega)
    exact (show ¬8365275*33*10000^4 < 10^21 by decide) (h.trans_lt sm)
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 n = 2*n+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]; omega
  have hx : x < 7380000*(p*q*r*s*t) := by omega
  have xlt : x < n := by
    apply hx.trans_le
    apply le_trans _ (Nat.le_of_dvd pos div)
    simpa only [mul_assoc] using Nat.mul_le_mul_right (p*q*r*s*t) (show 7380000 ≤ B by omega)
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
  have h₂ : Span (Rep (B*p*q)) 23 (7380000*(p+1)*(q+1)) ∧ 7500000000 ≤ 7380000*(p+1)*(q+1) :=
    ⟨lift h₁ qp.pos fq (by omega), le_trans (show 7500000000 ≤ 7380000*32*32 by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))⟩
  have h₃ := carry h₂ rp.pos (by omega) fr
  have h₄ := carry h₃ sp.pos (by omega) fs
  have h₅ := carry h₄ tp.pos cap ft
  apply h₅.1 x (by omega)
  apply hx.le.trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 7380000) (Nat.le_succ p)) (Nat.le_succ q)) (Nat.le_succ r)) (Nat.le_succ s)) (Nat.le_succ t)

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

private lemma avoids {p : ℕ} (pp : p.Prime) (lo : 11 ≤ p) : ¬ p ∣ 98415 := by
  rw [show 98415 = 3^9*5 by decide,pp.dvd_mul]
  exact not_or_intro (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h))
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

set_option maxHeartbeats 1400000 in
private lemma linear {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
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
  have rlim : r < 10935 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 98415) (show 11 ≤ p by omega)) (show 13 ≤ q by omega)) (show 10935 ≤ r by omega)) (show 10935 ≤ s by omega)) (show 10935 ≤ t by omega)) (show 10935 ≤ u by omega)
    exact (show ¬98415*11*13*10935^4 < 10^21 by decide) (low.trans_lt small)
  have tlim : t < 900000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 98415) (show 11 ≤ p by omega)) (show 13 ≤ q by omega)) (show 15 ≤ r by omega)) (show 17 ≤ s by omega)) (show 900000 ≤ t by omega)) (show 900000 ≤ u by omega)
    exact (show ¬98415*11*13*15*17*900000^2 < 10^21 by decide) (low.trans_lt small)
  have r17 : 17 ≤ r := by
    by_contra! hh
    have small : r = 15 ∨ r = 16 := by omega
    rcases small with rfl|rfl
    · exact (by decide : ¬ Nat.Prime 15) rp
    exact (by decide : ¬ Nat.Prime 16) rp
  have ulim : u < 10500000000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 98415) (show 11 ≤ p by omega)) (show 13 ≤ q by omega)) (show 17 ≤ r by omega)) (show 19 ≤ s by omega)) (show 21 ≤ t by omega)) (show 10500000000 ≤ u by omega)
    exact (show ¬98415*11*13*17*19*21*10500000000 < 10^21 by decide) (low.trans_lt small)
  have h1 := Nat.mul_le_mul (le_refl 98415) ((show 11 ≤ p by omega).trans gp)
  have h2 := Nat.mul_le_mul h1 ((show 13 ≤ q by omega).trans gq)
  have h3 := Nat.mul_le_mul h2 ((show 17 ≤ r by omega).trans gr)
  have h4 := Nat.mul_le_mul h3 ((show 19 ≤ s by omega).trans gs)
  have h5 := Nat.mul_le_mul h4 ((show 21 ≤ t by omega).trans gt)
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

end Digits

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
   2623,2647,2671,2677,2683,2701,2707,2713,2731,2767,2773,2791,2797,2803,2833,2851,
   2857,2881,2887,2911,2917,2923,2953,2971,3001,3037,3061,3067,3121,3127,3163,3181,
   3187,3217,3253,3271,3301,3307,3313,3331,3337,3343,3361,3373,3391,3397,3403,3433,
   3457,3463,3481,3511,3517,3541,3547,3571,3583,3607,3613,3631,3637,3643,3673,3691,
   3697,3721,3727,3733,3763,3793,3811,3823,3847,3853,3877,3901,3907,3931,3943,3967,
   4003,4021,4027,4033,4051,4057,4087,4093,4111,4141,4153,4171,4177,4183,4201,4231,
   4243,4261,4273,4297,4327,4357,4363,4387,4423,4441,4447,4453,4483,4507,4513,4561,
   4567,4591,4597,4603,4621,4633,4651,4657,4663,4687]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma lin_list : lin = (List.range' 33 (4700-33)).filter (allowed 1) := by
  decide +kernel

private def sqrs : List ℕ :=
  [41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,
   191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,
   383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,
   569,587,593,599,617,641,647,653,659,677,683,701,719,743,761,773,
   797,809,821,827,839,857,863,881,887,911,929,941,947,953,971,977,
   983,1013,1019,1031,1049,1061,1091,1097,1103,1109,1151,1163,1181,1187,1193,1217,
   1223,1229,1259,1277,1283,1289,1301,1307,1319,1361,1367,1373,1409,1427,1433,1439,
   1451,1481,1487,1493,1499]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma sqrs_list : sqrs = (List.range' 33 (1500-33)).filter (allowed 2) := by
  decide +kernel

set_option maxRecDepth 16000 in
private def hi : List ℕ :=
  [4717,4723,4747,4783,4801,4813,4831,4861,4891,4897,4903,4933,4951,4957,4987,4993,
   5011,5023,5041,5077,5101,5107,5113,5143,5167,5197,5227,5233,5251,5281,5293,5311,
   5323,5347,5353,5371,5407,5413,5431,5437,5443,5461,5503,5521,5527,5557,5563,5581,
   5587,5617,5623,5641,5647,5653,5671,5683,5701,5737,5743,5767,5791,5821,5827,5851,
   5857,5881,5893,5917,5923,5953,5977,6007,6031,6037,6043,6067,6073,6091,6121,6133,
   6151,6157,6163,6211,6217,6241,6247,6271,6277,6283,6301,6313,6337,6343,6361,6367,
   6373,6397,6421,6427,6451,6481,6493,6547,6553,6571,6577,6607,6637,6661,6667,6673,
   6691,6697,6703,6733,6751,6763,6781,6793,6823,6841,6847,6871,6883,6901,6907,6943,
   6961,6967,6991,6997,7003,7027,7057,7081,7093,7141,7171,7177,7207,7213,7237,7243,
   7261,7297,7303,7321,7333,7351,7363,7387,7393,7411,7417,7477,7507,7537,7561,7573,
   7591,7597,7603,7621,7663,7681,7687,7717,7723,7741,7747,7753,7783,7807,7831,7867,
   7873,7897,7921,7927,7933,7951,7957,7963,7993,8011,8017,8023,8053,8077,8083,8101,
   8131,8137,8161,8167,8191,8221,8233,8251,8263,8287,8293,8311,8317,8353,8377,8383,
   8413,8431,8443,8461,8467,8473,8521,8527,8557,8563,8581,8611,8623,8641,8647,8677,
   8707,8713,8731,8737,8761,8791,8803,8821,8851,8863,8881,8887,8893,8917,8923,8941,
   8971,8977,9001,9007,9013,9043,9067,9073,9091,9103,9127,9133,9151,9157,9181,9187,
   9211,9241,9271,9277,9283,9301,9307,9313,9337,9343,9391,9397,9403,9421,9433,9463,
   9487,9511,9523,9547,9553,9577,9601,9613,9631,9643,9661,9697,9721,9727,9733,9781,
   9787,9811,9817,9847,9853,9871,9883,9901,9907,9931,9943,9967,9973,9991,10027,10033,
   10057,10093,10111,10117,10123,10141,10147,10177,10201,10207,10243,10267,10273,10291,10303,10321,
   10333,10357,10363,10441,10453,10471,10477,10501,10513,10531,10537,10561,10567,10573,10597,10627,
   10651,10657,10663,10687,10711,10723,10753,10771,10783,10807,10831,10837,10861,10867,10873,10891,
   10903,10921,10951,10957,10981,10987,10993,11023,11041,11047,11071,11083,11113,11131,11161,11173,
   11197,11227,11233,11251,11257,11287,11311,11317,11353,11371,11383,11413,11437,11443,11461,11467,
   11491,11497,11503,11521,11527,11551,11581,11587,11593,11617,11623,11653,11677,11701,11731,11743,
   11773,11797,11821,11827,11833,11857,11863,11881,11887,11911,11923,11941,11953,11971,12007,12013,
   12031,12037,12043,12073,12091,12097,12127,12157,12163,12193,12211,12241,12247,12253,12277,12283,
   12301,12343,12361,12367,12373,12391,12403,12421,12433,12451,12457,12487,12511,12517,12541,12547,
   12553,12577,12583,12601,12613,12637,12643,12667,12697,12703,12721,12751,12757,12763,12781,12823,
   12841,12853,12871,12877,12907,12913,12931,12967,12973,12997,13003,13033,13063,13081,13093,13147,
   13171,13177,13183,13201,13207,13213,13231,13261,13267,13291,13297,13303,13327,13333,13381,13393,
   13411,13417,13441,13477,13483,13513,13537,13561,13567,13591,13597,13603,13621,13627,13633,13681,
   13687,13693,13711,13723,13747,13771,13801,13807,13831,13837,13843,13861,13873,13903,13921,13933,
   13963,13987,14011,14017,14023,14071,14083,14101,14107,14137,14143,14173,14197,14221,14227,14233,
   14251,14257,14281,14293,14317,14323,14341,14347,14401,14407,14431,14437,14461,14473,14491,14503,
   14527,14533,14551,14557,14563,14593,14617,14647,14653,14683,14701,14713,14731,14737,14767,14797,
   14803,14821,14827,14851,14857,14863,14887,14893,14923,14941,14947,14983,15007,15013,15031,15061,
   15073,15091,15121,15133,15151,15163,15187,15193,15217,15241,15247,15271,15277,15307,15313,15331,
   15343,15361,15373,15391,15397,15403,15427,15451,15481,15493,15511,15517,15541,15553,15577,15583,
   15601,15607,15643,15661,15667,15703,15721,15727,15733,15781,15787,15811,15817,15823,15853,15871,
   15877,15901,15907,15913,15931,15937,15943,15973,15991,16021,16033,16057,16063,16087,16111,16117,
   16141,16147,16171,16183,16231,16243,16267,16273,16297,16333,16351,16363,16381,16411,16417,16441,
   16447,16453,16477,16483,16531,16543,16561,16567,16573,16591,16603,16633,16651,16657,16693,16717,
   16741,16747,16801,16831,16837,16843,16867,16873,16897,16903,16921,16927,16963,16981,16987,16993,
   17011,17041,17047,17053,17071,17077,17107,17113,17131,17137,17161,17167,17191,17203,17257,17263,
   17287,17293,17317,17341,17377,17383,17401,17431,17443,17467,17473,17491,17497,17533,17551,17557,
   17581,17587,17593,17617,17623,17653,17671,17683,17707,17713,17737,17761,17767,17791,17821,17827,
   17851,17863,17881,17911,17923,17947,17971,17977,18001,18013,18043,18061,18091,18097,18103,18121,
   18127,18133,18157,18163,18181,18211,18217,18223,18247,18253,18283,18301,18307,18313,18367,18391,
   18397,18427,18433,18451,18457,18463,18481,18493,18511,18517,18523,18541,18553,18583,18637,18643,
   18661,18673,18691,18703,18721,18727,18757,18787,18793,18841,18847,18871,18877,18901,18913,18961,
   18973,19027,19051,19081,19087,19093,19141,19147,19153,19177,19183,19207,19213,19231,19237,19267,
   19273,19291,19303,19321,19333,19351,19381,19387,19417,19423,19441,19447,19471,19477,19483,19501,
   19507,19531,19543,19597,19603,19651,19681,19687,19693,19717,19753,19777,19783,19801,19813,19837,
   19843,19861,19867,19891,19897,19927,19951,19963,19993,20011,20017,20023,20047,20071,20101,20107,
   20113,20131,20143,20161,20173,20191,20203,20221,20227,20233,20257,20287,20323,20341,20347,20353,
   20407,20413,20431,20437,20443,20467,20473,20497,20521,20533,20551,20557,20563,20593,20611,20617,
   20623,20641,20701,20707,20731,20737,20743,20773,20803,20821,20827,20833,20857,20887,20941,20947,
   20971,20983,21001,21013,21031,21037,21061,21067,21103,21121,21127,21157,21163,21181,21187,21193,
   21211,21247,21253,21271,21277,21283,21313,21331,21361,21391,21397,21433,21457,21481,21487,21493,
   21517,21523,21577,21583,21601,21613,21631,21661,21667,21673,21691,21727,21733,21751,21757,21787,
   21817,21823,21841,21871,21877,21883,21937,21943,21961,21991,21997,22003,22027,22051,22063,22081,
   22093,22111,22123,22147,22153,22171,22177,22201,22207,22213,22237,22261,22273,22291,22303,22327,
   22357,22381,22387,22411,22441,22447,22453,22483,22501,22507,22513,22531,22543,22567,22573,22597,
   22621,22651,22657,22663,22681,22717,22741,22753,22777,22783,22801,22807,22837,22843,22861,22873,
   22903,22921,22927,22951,22963,22987,22993,23011,23017,23041,23053,23071,23077,23083,23131,23143,
   23167,23173,23197,23203,23227,23251,23263,23293,23311,23323,23347,23371,23377,23383,23407,23431,
   23473,23497,23521,23533,23557,23563,23581,23587,23593,23623,23641,23671,23677,23701,23707,23743,
   23761,23767,23773,23791,23797,23827,23833,23857,23887,23893,23911,23917,23923,23941,23971,23977,
   24001,24007,24043,24061,24067,24091,24097,24103,24121,24133,24151,24163,24181,24217,24223,24247,
   24253,24307,24313,24337,24373,24391,24421,24433,24457,24481,24487,24511,24517,24523,24547,24553,
   24571,24601,24613,24631,24637,24691,24697,24721,24727,24733,24751,24763,24781,24793,24811,24823,
   24841,24847,24877,24883,24901,24907,24931,24943,24961,24967,24991,25021,25033,25057,25063,25087,
   25111,25117,25147,25153,25171,25183,25237,25243,25261,25273,25297,25303,25321,25351,25357,25387,
   25393,25411,25423,25447,25453,25471,25477,25537,25561,25567,25573,25591,25603,25621,25633,25651,
   25657,25681,25693,25717,25741,25747,25771,25777,25801,25807,25813,25843,25867,25873,25903,25933,
   25951,25957,25981,26017,26023,26041,26053,26077,26083,26101,26107,26113,26137,26161,26167,26203,
   26227,26233,26251,26263,26281,26287,26293,26311,26317,26347,26371,26407,26413,26431,26437,26461,
   26491,26497,26527,26557,26563,26617,26623,26641,26647,26671,26683,26701,26713,26731,26737,26743,
   26773,26791,26797,26821,26827,26833,26857,26863,26881,26893,26947,26953,26977,27007,27031,27043,
   27061,27067,27073,27091,27103,27121,27127,27133,27193,27211,27241,27253,27271,27277,27283,27331,
   27337,27343,27361,27367,27397,27403,27427,27451,27457,27481,27487,27541,27553,27571,27583,27613,
   27631,27661,27667,27673,27691,27697,27733,27751,27757,27763,27787,27793,27817,27823,27847,27871,
   27877,27883,27901,27913,27943,27961,27967,27997,28003,28027,28051,28057,28081,28087,28111,28123,
   28141,28153,28183,28201,28207,28213,28243,28261,28297,28321,28351,28363,28381,28387,28393,28411,
   28417,28423,28447,28453,28471,28477,28513,28531,28537,28573,28591,28597,28603,28621,28627,28657,
   28663,28687,28711,28723,28741,28753,28771,28783,28801,28807,28813,28837,28843,28867,28891,28921,
   28927,28933,28981,28993,29011,29017,29023,29041,29077,29083,29101,29131,29137,29143,29167,29173,
   29191,29221,29251,29287,29311,29347,29353,29383,29401,29413,29437,29443,29467,29473,29503,29521,
   29527,29581,29587,29593,29611,29641,29671,29677,29683,29707,29713,29737,29761,29797,29803,29833,
   29851,29857,29863,29881,29893,29917,29941,29947,29983,30007,30013,30031,30067,30091,30097,30103,
   30127,30133,30157,30181,30187,30193,30211,30223,30241,30253,30271,30301,30307,30313,30361,30367,
   30391,30397,30403,30427,30451,30463,30487,30493,30517,30523,30553,30577,30601,30607,30631,30637,
   30643,30661,30673,30691,30697,30703,30727,30733,30757,30763,30781,30817,30841,30847,30853,30871,
   30883,30931,30937,30967,30973,30997,31021,31033,31051,31063,31081,31111,31123,31147,31153,31177,
   31183,31201,31231,31237,31243,31261,31267,31321,31327,31333,31351,31357,31363,31387,31393,31411,
   31417,31453,31477,31513,31531,31543,31561,31567,31573,31621,31627,31657,31663,31687,31693,31723,
   31741,31747,31753,31771,31777,31783,31831,31861,31873,31891,31897,31903,31921,31951,31957,31963,
   31981,32017,32041,32047,32077,32083,32101,32107,32143,32173,32191,32203,32233,32251,32257,32287,
   32293,32311,32323,32341,32353,32371,32377,32401,32413,32437,32443,32467,32491,32497,32503,32533,
   32551,32563,32587,32611,32647,32653,32671,32677,32701,32707,32713,32731,32743,32761,32797,32803,
   32833,32863,32881,32887,32911,32917,32941,32947,32971,32983,33001,33013,33037,33043,33067,33073,
   33091,33127,33151,33157,33181,33211,33217,33223,33247,33277,33283,33301,33331,33343,33361,33367,
   33391,33403,33427,33433,33457,33463,33487,33493,33547,33571,33577,33601,33613,33637,33661,33667,
   33673,33703,33721,33751,33757,33793,33811,33823,33841,33853,33871,33907,33931,33937,33961,33967,
   33973,33997,34003,34033,34057,34081,34087,34093,34117,34123,34141,34147,34171,34183,34207,34213,
   34231,34261,34267,34273,34291,34297,34303,34327,34351,34381,34387,34393,34417,34453,34471,34483,
   34501,34513,34537,34543,34591,34603,34621,34633,34651,34681,34687,34693,34711,34717,34747,34777,
   34807,34831,34843,34861,34873,34897,34921,34927,34933,34963,34981,34987,35011,35023,35041,35047,
   35053,35083,35107,35137,35143,35197,35221,35227,35251,35257,35263,35281,35311,35317,35323,35341,
   35353,35383,35401,35407,35437,35461,35491,35521,35527,35533,35551,35593,35611,35617,35647,35653,
   35671,35677,35713,35731,35767,35773,35797,35803,35821,35851,35863,35881,35911,35923,35941,35947,
   35953,35977,35983,36007,36013,36031,36037,36061,36067,36073,36097,36103,36121,36151,36181,36187,
   36217,36241,36247,36277,36307,36313,36331,36343,36367,36373,36391,36403,36427,36433,36451,36457,
   36481,36493,36523,36541,36571,36577,36583,36607,36637,36643,36661,36667,36691,36697,36721,36733,
   36763,36781,36787,36793,36811,36847,36853,36871,36877,36901,36913,36931,36937,36943,36973,36991,
   36997,37003,37021,37027,37057,37087,37117,37123,37153,37171,37201,37243,37267,37273,37291,37321,
   37327,37333,37351,37357,37363,37393,37423,37441,37447,37483,37501,37507,37537,37561,37567,37573,
   37591,37627,37633,37657,37663,37693,37711,37717,37747,37771,37777,37783,37801,37813,37831,37837,
   37861,37897,37951,37957,37963,37987,37993,38011,38023,38041,38047,38053,38083,38107,38113,38167,
   38173,38191,38197,38221,38257,38263,38281,38287,38293,38317,38371,38377,38383,38407,38413,38431,
   38443,38461,38473,38491,38497,38503,38527,38557,38581,38587,38593,38611,38653,38671,38677,38683,
   38707,38713,38737,38761,38767,38791,38803,38821,38827,38833,38851,38881,38887,38911,38917,38923,
   38953,38971,38977,39001,39037,39043,39073,39097,39103,39133,39157,39163,39181,39187,39211,39217,
   39223,39241,39271,39283,39301,39313,39331,39337,39343,39367,39373,39397,39421,39427,39433,39451,
   39493,39511,39517,39541,39547,39553,39601,39607,39631,39667,39673,39703,39727,39733,39751,39757,
   39811,39841,39847,39877,39883,39901,39913,39931,39937,39943,39961,39973,40003,40057,40063,40081,
   40087,40093,40111,40123,40141,40153,40177,40213,40231,40237,40267,40291,40297,40303,40321,40333,
   40351,40357,40363,40387,40423,40441,40471,40483,40501,40507,40531,40543,40561,40567,40591,40597,
   40627,40633,40657,40693,40723,40741,40753,40771,40801,40813,40837,40867,40891,40897,40903,40921,
   40927,40933,40981,40993,41011,41017,41023,41047,41053,41071,41077,41113,41131,41143,41161,41203,
   41221,41227,41233,41257,41263,41281,41311,41317,41341,41347,41407,41413,41443,41467,41473,41491,
   41521,41527,41533,41551,41563,41581,41593,41611,41617,41623,41641,41647,41677,41683,41707,41737,
   41761,41773,41827,41851,41863,41887,41893,41911,41917,41941,41947,41953,41983,42001,42013,42037,
   42043,42061,42073,42103,42121,42127,42151,42157,42181,42187,42193,42223,42241,42247,42271,42277,
   42283,42307,42331,42337,42373,42391,42397,42403,42421,42433,42451,42457,42463,42487,42547,42571,
   42577,42583,42607,42613,42631,42643,42661,42667,42673,42697,42703,42727,42733,42751,42781,42787,
   42793,42817,42841,42853,42871,42877,42901,42907,42937,42943,42961,42967,43003,43051,43063,43081,
   43093,43117,43177,43201,43207,43213,43237,43243,43261,43273,43291,43321,43327,43357,43363,43387,
   43411,43423,43441,43501,43507,43513,43531,43543,43573,43591,43597,43621,43627,43633,43651,43657,
   43663,43711,43717,43753,43777,43783,43801,43807,43831,43837,43867,43873,43891,43903,43921,43933,
   43951,43957,43963,43987,44017,44041,44053,44071,44101,44131,44173,44197,44203,44221,44227,44257,
   44263,44281,44287,44293,44311,44323,44347,44371,44377,44383,44431,44437,44461,44467,44491,44497,
   44503,44521,44533,44563,44581,44587,44617,44623,44641,44647,44677,44683,44701,44713,44731,44743,
   44767,44773,44791,44797,44833,44851,44881,44887,44893,44911,44917,44923,44953,44971,44977,44983,
   45007,45013,45061,45091,45121,45127,45151,45181,45187,45193,45217,45223,45247,45301,45307,45313,
   45337,45343,45361,45403,45421,45427,45433,45457,45481,45511,45523,45541,45547,45553,45571,45583,
   45607,45613,45631,45637,45667,45673,45691,45697,45751,45757,45763,45811,45817,45823,45841,45853,
   45901,45937,45943,45967,46003,46021,46027,46051,46063,46093,46117,46141,46147,46153,46171,46177,
   46183,46201,46213,46231,46237,46243,46261,46273,46297,46327,46351,46357,46363,46381,46411,46441,
   46447,46471,46477,46507,46513,46537,46561,46567,46573,46591,46633,46663,46681,46687,46693,46723,
   46741,46747,46771,46807,46831,46843,46861,46867,46927,46933,46957,46993,47011,47017,47023,47041,
   47053,47071,47077,47083,47137,47143,47161,47167,47191,47197,47221,47227,47233,47251,47263,47287,
   47293,47317,47323,47347,47353,47371,47401,47407,47431,47491,47497,47503,47521,47527,47533,47563,
   47581,47611,47623,47653,47683,47701,47713,47731,47737,47743,47767,47791,47797,47851,47857,47881,
   47893,47911,47917,47941,47947,47953,47977,48007,48031,48043,48067,48073,48091,48121,48133,48151,
   48157,48163,48187,48193,48211,48247,48253,48271,48283,48313,48337,48361,48397,48403,48421,48427,
   48457,48463,48481,48487,48493,48511,48523,48541,48547,48571,48613,48661,48667,48673,48703,48721,
   48733,48751,48757,48781,48787,48793,48817,48823,48847,48871,48877,48883,48901,48907,48913,48931,
   48973,48991,49003,49033,49051,49057,49081,49087,49111,49117,49123,49141,49171,49177,49183,49201,
   49207,49237,49261,49297,49303,49327,49333,49363,49393,49411,49417,49447,49471,49477,49501,49513,
   49531,49537,49573,49591,49597,49603,49627,49633,49663,49681,49711,49717,49741,49747,49771,49783,
   49801,49807,49813,49831,49843,49867,49873,49891,49897,49921,49927,49957,49981,49993,50023,50041,
   50047,50053,50077,50101,50107,50131,50137,50143,50161,50173,50191,50203,50221,50227,50233,50263,
   50287,50311,50317,50341,50353,50377,50383,50443,50461,50467,50497,50503,50527,50551,50563,50581,
   50587,50593,50641,50647,50653,50671,50683,50707,50731,50737,50767,50773,50797,50803,50821,50833,
   50851,50857,50887,50893,50917,50923,50971,51001,51013,51031,51043,51061,51067,51097,51133,51151,
   51157,51193,51211,51217,51223,51241,51253,51277,51283,51307,51343,51361,51397,51421,51427,51463,
   51481,51487,51511,51517,51523,51577,51607,51613,51631,51637,51643,51673,51691,51703,51721,51757,
   51763,51781,51787,51811,51817,51841,51847,51853,51871,51907,51913,51937,51943,51967,51973,51991,
   52021,52027,52033,52051,52057,52081,52093,52123,52147,52153,52177,52183,52201,52237,52243,52267,
   52291,52303,52321,52333,52357,52363,52387,52441,52447,52453,52471,52477,52501,52531,52537,52543,
   52561,52567,52597,52603,52621,52627,52651,52681,52711,52747,52753,52771,52777,52783,52807,52813,
   52837,52861,52873,52891,52903,52933,52951,52957,52963,52981,52993,53017,53047,53071,53077,53083,
   53101,53113,53161,53167,53173,53191,53197,53203,53233,53281,53293,53311,53323,53341,53353,53377,
   53401,53407,53437,53461,53467,53491,53497,53503,53527,53551,53587,53593,53611,53617,53623,53653,
   53671,53701,53707,53731,53743,53761,53773,53791,53803,53821,53857,53863,53881,53887,53917,53923,
   53947,53953,53983,54001,54007,54013,54031,54037,54091,54097,54121,54127,54133,54151,54163,54181,
   54193,54217,54253,54277,54331,54337,54361,54367,54391,54403,54421,54427,54463,54493,54517,54541,
   54547,54577,54583,54601,54631,54643,54661,54667,54673,54697,54721,54727,54751,54787,54793,54811,
   54823,54841,54871,54877,54883,54907,54913,54931,54937,54973,54991,54997,55021,55051,55057,55093,
   55117,55123,55141,55147,55171,55183,55201,55207,55213,55243,55261,55291,55327,55333,55351,55357,
   55381,55387,55411,55417,55441,55483,55501,55507,55513,55543,55567,55597,55603,55621,55633,55663,
   55681,55687,55711,55717,55723,55747,55753,55771,55801,55807,55813,55837,55843,55873,55897,55903,
   55921,55927,55933,55963,55987]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma hi_list : hi = (List.range' 4700 (56000-4700)).filter (allowed 1) := by
  decide +kernel

private def primes : List (ℕ × ℕ) := (lin.map fun p => (p,1)) ++ (sqrs.map fun p => (p,2))

private def groups : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(37,271,[(37,1),(43,1),(61,1),(67,1),(73,1),(97,1),(103,1),(127,1),(151,1),(157,1),(163,1),(181,1),(193,1),(211,1),(223,1),(241,1),(271,1)]),
   (277,547,[(277,1),(283,1),(307,1),(313,1),(331,1),(337,1),(367,1),(373,1),(397,1),(421,1),(433,1),(457,1),(463,1),(487,1),(523,1),(541,1),(547,1)]),
   (571,823,[(571,1),(577,1),(601,1),(607,1),(613,1),(631,1),(643,1),(661,1),(673,1),(691,1),(727,1),(733,1),(751,1),(757,1),(787,1),(811,1),(823,1)]),
   (853,1153,[(853,1),(877,1),(883,1),(907,1),(937,1),(967,1),(991,1),(997,1),(1021,1),(1033,1),(1051,1),(1063,1),(1087,1),(1093,1),(1117,1),(1123,1),(1153,1)]),
   (1171,1531,[(1171,1),(1201,1),(1213,1),(1231,1),(1237,1),(1291,1),(1297,1),(1303,1),(1321,1),(1327,1),(1381,1),(1423,1),(1447,1),(1453,1),(1471,1),(1483,1),(1531,1)]),
   (1543,1801,[(1543,1),(1567,1),(1591,1),(1597,1),(1621,1),(1627,1),(1657,1),(1663,1),(1681,1),(1693,1),(1723,1),(1741,1),(1747,1),(1753,1),(1777,1),(1783,1),(1801,1)]),
   (1831,2143,[(1831,1),(1861,1),(1867,1),(1873,1),(1927,1),(1933,1),(1951,1),(1987,1),(1993,1),(2011,1),(2017,1),(2053,1),(2083,1),(2113,1),(2131,1),(2137,1),(2143,1)]),
   (2161,2467,[(2161,1),(2173,1),(2203,1),(2221,1),(2251,1),(2257,1),(2281,1),(2287,1),(2293,1),(2311,1),(2341,1),(2347,1),(2371,1),(2377,1),(2383,1),(2437,1),(2467,1)]),
   (2473,2731,[(2473,1),(2491,1),(2503,1),(2521,1),(2551,1),(2557,1),(2593,1),(2617,1),(2623,1),(2647,1),(2671,1),(2677,1),(2683,1),(2701,1),(2707,1),(2713,1),(2731,1)]),
   (2767,3037,[(2767,1),(2773,1),(2791,1),(2797,1),(2803,1),(2833,1),(2851,1),(2857,1),(2881,1),(2887,1),(2911,1),(2917,1),(2923,1),(2953,1),(2971,1),(3001,1),(3037,1)]),
   (3061,3361,[(3061,1),(3067,1),(3121,1),(3127,1),(3163,1),(3181,1),(3187,1),(3217,1),(3253,1),(3271,1),(3301,1),(3307,1),(3313,1),(3331,1),(3337,1),(3343,1),(3361,1)]),
   (3373,3631,[(3373,1),(3391,1),(3397,1),(3403,1),(3433,1),(3457,1),(3463,1),(3481,1),(3511,1),(3517,1),(3541,1),(3547,1),(3571,1),(3583,1),(3607,1),(3613,1),(3631,1)]),
   (3637,3907,[(3637,1),(3643,1),(3673,1),(3691,1),(3697,1),(3721,1),(3727,1),(3733,1),(3763,1),(3793,1),(3811,1),(3823,1),(3847,1),(3853,1),(3877,1),(3901,1),(3907,1)]),
   (3931,4183,[(3931,1),(3943,1),(3967,1),(4003,1),(4021,1),(4027,1),(4033,1),(4051,1),(4057,1),(4087,1),(4093,1),(4111,1),(4141,1),(4153,1),(4171,1),(4177,1),(4183,1)]),
   (4201,4513,[(4201,1),(4231,1),(4243,1),(4261,1),(4273,1),(4297,1),(4327,1),(4357,1),(4363,1),(4387,1),(4423,1),(4441,1),(4447,1),(4453,1),(4483,1),(4507,1),(4513,1)]),
   (4561,4687,[(4561,1),(4567,1),(4591,1),(4597,1),(4603,1),(4621,1),(4633,1),(4651,1),(4657,1),(4663,1),(4687,1)]),
   (41,191,[(41,2),(47,2),(53,2),(59,2),(71,2),(83,2),(89,2),(101,2),(107,2),(113,2),(131,2),(137,2),(149,2),(167,2),(173,2),(179,2),(191,2)]),
   (197,389,[(197,2),(227,2),(233,2),(239,2),(251,2),(257,2),(263,2),(269,2),(281,2),(293,2),(311,2),(317,2),(347,2),(353,2),(359,2),(383,2),(389,2)]),
   (401,593,[(401,2),(419,2),(431,2),(443,2),(449,2),(461,2),(467,2),(479,2),(491,2),(503,2),(509,2),(521,2),(557,2),(563,2),(569,2),(587,2),(593,2)]),
   (599,827,[(599,2),(617,2),(641,2),(647,2),(653,2),(659,2),(677,2),(683,2),(701,2),(719,2),(743,2),(761,2),(773,2),(797,2),(809,2),(821,2),(827,2)]),
   (839,1049,[(839,2),(857,2),(863,2),(881,2),(887,2),(911,2),(929,2),(941,2),(947,2),(953,2),(971,2),(977,2),(983,2),(1013,2),(1019,2),(1031,2),(1049,2)]),
   (1061,1289,[(1061,2),(1091,2),(1097,2),(1103,2),(1109,2),(1151,2),(1163,2),(1181,2),(1187,2),(1193,2),(1217,2),(1223,2),(1229,2),(1259,2),(1277,2),(1283,2),(1289,2)]),
   (1301,1499,[(1301,2),(1307,2),(1319,2),(1361,2),(1367,2),(1373,2),(1409,2),(1427,2),(1433,2),(1439,2),(1451,2),(1481,2),(1487,2),(1493,2),(1499,2)])]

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
    (row v T M && (decide (2*10^21 ≤ M*4700^2) || decide (T*4700^2 ≤ M*4699^2) || wideRow v T M))
  | k+1, v, T, M => groups.all fun g =>
    decide (g.2.1 ≤ v) || decide (T*g.1^(k+3) ≤ M*(g.1-1)^(k+3)) || decide (2*10^21 ≤ M*g.1^(k+3)) ||
    g.2.2.all fun (p,i) => decide (p ≤ v) ||
    decide (T*weight p i*p^(k+2) ≤ M*p^i*(p-1)^(k+2)) || decide (2*10^21 ≤ M*p^i*p^(k+2)) ||
    walk k p (T*weight p i) (M*p^i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private lemma cert0 : walk 3 32 18304880 18698850 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private lemma cert1 : walk 3 32 280979908 284419350 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private lemma cert2 : walk 3 32 461164880 467471250 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private lemma cert3 : walk 3 32 6626366560 6750284850 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private lemma cert4 : walk 3 32 506129932 520615350 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private lemma cert5 : walk 3 32 12751208932 13015383750 = true := by decide +kernel

private lemma candidate {p i : ℕ} (pp : p.Prime) (lo : 33 ≤ p) (lim : p < 56000)
    (sq : i = 2 → p < 1500) (hi' : 0 < i) (ui : i ≤ 2)
    (h3 : ¬3 ∣ weight p i) (h5 : ¬5 ∣ weight p i) :
    (p < 4700 → (p,i) ∈ primes) ∧ (4700 ≤ p → p ∈ hi ∧ i = 1) := by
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
  exact ⟨List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-4700,by omega,by omega⟩,good⟩,rfl⟩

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
    (row_s : (s < 4700 → (s,l) ∈ primes) ∧ (4700 ≤ s → s ∈ hi ∧ l = 1))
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
  by_cases small : s < 4700
  · obtain ⟨g,hg,_,lg,ug,msg⟩ := grouped (row_s.1 small)
    have hg' := h.1 g hg
    have low : (M-T)*g.1 < 2*M := (Nat.mul_le_mul_left _ lg).trans_lt guard
    exact ((hg'.resolve_left (not_or_intro (by omega) low.not_ge)) (s,l) msg).resolve_left (by omega)
  have hi : M*4700^2 < 2*10^21 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 4700 ≤ s by omega) _)).trans_lt hsm
  have ratio : M*4699^2 < T*4700^2 := by
    have h1 := single_ratio hs (show 4700 ≤ s by omega) hl ul
    have h2 := single_ratio ht (show 4700 ≤ t by omega) hm um
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s^l*t^m))
    calc
      M*4699^2*(s^l*t^m) = M*s^l*t^m*4699^2 := by ring
      _ < T*weight s l*weight t m*4699^2 := by
        apply Nat.mul_lt_mul_of_pos_right _ (by decide); omega
      _ = T*((weight s l*(4700-1))*(weight t m*(4700-1))) := by rw [show (4700:ℕ)-1=4699 by decide]; ring
      _ ≤ T*((4700*s^l)*(4700*t^m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = _ := by ring
  obtain ⟨mem,rfl⟩ := row_s.2 (by omega)
  exact (h.2.resolve_left (not_or_intro hi.not_ge ratio.not_ge) s mem).resolve_left (by omega)

set_option maxHeartbeats 2400000 in
private lemma avoid {p q r s t i j k l m B S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 33 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ui : i ≤ 2) (uj : j ≤ 2) (uk : k ≤ 2) (ul : l ≤ 2) (um : m ≤ 2)
    (hb : 15 ∣ B) (low : 9349425 ≤ B) (cert : walk 3 32 S (2*B) = true)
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
  have rlim : r < 4700 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 4700 ≤ r^k by exact le_trans (by omega : 4700 ≤ r) gr)) (show 4700 ≤ s^l by exact le_trans (by omega : 4700 ≤ s) gs)) (show 4700 ≤ t^m by exact le_trans (by omega : 4700 ≤ t) gt)
    exact (show ¬2*9349425*33^2*4700^3 < 2*10^21 by decide) (h.trans_lt size)
  have slim : s < 56000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 33 ≤ r^k by exact le_trans (by omega : 33 ≤ r) gr)) (show 56000 ≤ s^l by exact le_trans (by omega : 56000 ≤ s) gs)) (show 56000 ≤ t^m by exact le_trans (by omega : 56000 ≤ t) gt)
    exact (show ¬2*9349425*33^3*56000^2 < 2*10^21 by decide) (h.trans_lt size)
  have sqi : i = 2 → p < 1500 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 1500^2 ≤ p^i by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 33 ≤ r^k by exact le_trans (by omega : 33 ≤ r) gr)) (show 1500 ≤ s^l by exact le_trans (by omega : 1500 ≤ s) gs)) (show 1500 ≤ t^m by exact le_trans (by omega : 1500 ≤ t) gt)
    exact (show ¬2*9349425*33^2*1500^4 < 2*10^21 by decide) (h.trans_lt size)
  have sqj : j = 2 → q < 1500 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 1500^2 ≤ q^j by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 33 ≤ r^k by exact le_trans (by omega : 33 ≤ r) gr)) (show 1500 ≤ s^l by exact le_trans (by omega : 1500 ≤ s) gs)) (show 1500 ≤ t^m by exact le_trans (by omega : 1500 ≤ t) gt)
    exact (show ¬2*9349425*33^2*1500^4 < 2*10^21 by decide) (h.trans_lt size)
  have sqk : k = 2 → r < 1500 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 1500^2 ≤ r^k by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 1500 ≤ s^l by exact le_trans (by omega : 1500 ≤ s) gs)) (show 1500 ≤ t^m by exact le_trans (by omega : 1500 ≤ t) gt)
    exact (show ¬2*9349425*33^2*1500^4 < 2*10^21 by decide) (h.trans_lt size)
  have sql : l = 2 → s < 1500 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 33 ≤ p^i by exact le_trans (by omega : 33 ≤ p) gp)) (show 33 ≤ q^j by exact le_trans (by omega : 33 ≤ q) gq)) (show 33 ≤ r^k by exact le_trans (by omega : 33 ≤ r) gr)) (show 1500^2 ≤ s^l by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 1500 ≤ t^m by exact le_trans (by omega : 1500 ≤ t) gt)
    exact (show ¬2*9349425*33^3*1500^3 < 2*10^21 by decide) (h.trans_lt size)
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
    (profile : Profile B S) (dv : 15 ∣ B) (low : 9349425 ≤ B) (ss : 22 < S) (cert : walk 3 32 S (2*B) = true)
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

private lemma excess_bound {d : ℕ} (hd : 0 < d) (cop : Nat.Coprime (3^9) d)
    (prim : ∀ f ∈ (3^9*d).properDivisors, f.Deficient) :
    sigma 1 (3^9*d) = 29524*sigma 1 d ∧ 14761*sigma 1 (3^9*d) < 29523*(3^9*d) := by
  have a : sigma 1 (3^9) = 29524 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have b : sigma 1 (3^8) = 9841 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have low := proper_bound (Nat.mul_pos (by decide : 0 < 3^9) hd) prim
    (Nat.mul_pos (by decide : 0 < 3^8) hd) (show 1 < 3 by decide) (dvd_of_eq (by ring))
  have cop' := Nat.Coprime.of_dvd_left (show 3^8 ∣ 3^9 by decide) cop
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
    (wp : w.Prime) (lim : 5^a*w^b < 2291)
    (lim17 : w = 17 → 5^a*w^b < 107) (lim19 : w = 19 → 5^a*w^b < 494)
    (nc5 : ¬3 ∣ sigma 1 (5^(a+2))) (ncw : ¬3 ∣ sigma 1 (w^(b+1))) :
    (w = 19 ∧ a = 0 ∧ b = 0) ∨
      (w = 17 ∧ a = 0 ∧ b = 1) ∨
      (w = 19 ∧ a = 2 ∧ b = 0) ∨
      (w = 19 ∧ a = 0 ∧ b = 2) ∨
      (w = 23 ∧ a = 0 ∧ b = 1) ∨
      (w = 23 ∧ a = 2 ∧ b = 1) := by
  rw [sigma_one_apply_prime_pow wp] at ncw
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at nc5
  have w0 : 0 < w := wp.pos
  have asmall : a < 5 := by
    by_contra! bad
    exact (show ¬ 5^5 < 2291 by decide) ((Nat.pow_le_pow_right (by decide) bad).trans_lt
      ((Nat.le_mul_of_pos_right _ (pow_pos w0 b)).trans_lt lim))
  have bsmall : b < 3 := by
    by_contra! bad
    have hu := Nat.le_mul_of_pos_left (w^b) (pow_pos (show 0 < 5 by decide) a)
    exact (show ¬ 17^3 < 2291 by decide) ((Nat.pow_le_pow_left (show 17 ≤ w by omega) _).trans_lt
      ((Nat.pow_le_pow_right w0 bad).trans_lt (hu.trans_lt lim)))
  have check : ∀ W : Fin 24, ∀ A : Fin 5, ∀ C : Fin 3,
      let w := W.val
      let a := A.val
      let b := C.val
      (w = 17 ∨ w = 19 ∨ w = 23) → 5^a*w^b < 2291 →
      (w = 17 → 5^a*w^b < 107) → (w = 19 → 5^a*w^b < 494) →
      (¬3 ∣ (∑ i ∈ range (a+2+1), 5^i : ℕ)) → (¬3 ∣ (∑ i ∈ range (b+1+1), w^i : ℕ)) →
      (w = 19 ∧ a = 0 ∧ b = 0) ∨
      (w = 17 ∧ a = 0 ∧ b = 1) ∨
      (w = 19 ∧ a = 2 ∧ b = 0) ∨
      (w = 19 ∧ a = 0 ∧ b = 2) ∨
      (w = 23 ∧ a = 0 ∧ b = 1) ∨
      (w = 23 ∧ a = 2 ∧ b = 1) := by
    dsimp only
    decide +kernel
  exact check ⟨w,by omega⟩ ⟨a,asmall⟩ ⟨b,bsmall⟩ cases lim lim17 lim19 nc5 ncw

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

set_option maxHeartbeats 4600000 in
private lemma nonlinear {w p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (wp : w.Prime) (pw : w < p) (cases : w = 17 ∨ w = 19 ∨ w = 23) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (a b i j k l m : ℕ) {n : ℕ}
    (shape : n = 3^9*(5^(a+2)*(w^(b+1)*(p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)))))
    (size : n < 10^21) (hw : n.Weird) (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let R := p^i*q^j*r^k*s^l*t^m
  let V := p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)
  let M := 5^a*w^b*R
  let d := 5^(a+2)*(w^(b+1)*V)
  have es : n = 3^9*d := shape
  have ef : n = 492075*w*p*q*r*s*t*M := by
    rw [shape]
    unfold M R
    simp only [pow_add,pow_one]
    ring
  have rp' : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos i) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  have vp : 0 < V := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos (i+1)) (pow_pos qp.pos (j+1))) (pow_pos rp.pos (k+1))) (pow_pos sp.pos (l+1))) (pow_pos tp.pos (m+1))
  have dp : 0 < d := Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (pow_pos wp.pos _) vp)
  have pos : 0 < n := es.symm ▸ Nat.mul_pos (show 0 < 3^9 by decide) dp
  have div : 492075*w*p*q*r*s*t ∣ n := ⟨M,ef⟩
  have wm : 17 ≤ w := by omega
  have wx : w ≤ 23 := by omega
  have d2 : 492075*w*p*q ∣ n := by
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
  have lim17 : w = 17 → M < 107 := by
    intro e; subst w
    exact cap_bound (L := 257) profile17_2_1 (by decide) (by decide)
      pp qp rp sp tp hp pq qr rs st pos prim ef size
  have lim19 : w = 19 → M < 494 := by
    intro e; subst w
    exact cap_bound (L := 185) profile19_2_1 (by decide) (by decide)
      pp qp rp sp tp hp pq qr rs st pos prim ef size
  have cap : M < 2291 := by
    rcases cases with hh|hh|hh
    · exact (lim17 hh).trans (by decide)
    · exact (lim19 hh).trans (by decide)
    subst w
    exact cap_bound (L := 131) profile23_2_1 (by decide) (by decide)
      pp qp rp sp tp hp pq qr rs st pos prim ef size
  have cop3 : Nat.Coprime (3^9) d := by
    refine Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),?_⟩)
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (wp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm,
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m⟩
  have bd := excess_bound dp cop3 (es ▸ prim)
  rw [← es] at bd
  have even : 2 ∣ sigma 1 n := by rw [bd.1]; exact dvd_mul_of_dvd_left (by decide) _
  have ub : sigma 1 n < 2*n+7380000*(p*q*r*s*t) := by
    have low : n ≤ 492075*23*2291*(p*q*r*s*t) := by
      rw [ef,show 492075*23*2291*(p*q*r*s*t) = 492075*23*p*q*r*s*t*2291 by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ wx)))))) cap.le
    omega
  suffices avoid : ∀ x : ℕ, x = 2 ∨ x = 22 → sigma 1 n = 2*n+x → False from
    (by
      have run := fun {S : ℕ} (profile : Profile (492075*w) S) => represent profile (by omega) (Nat.dvd_mul_right _ _) (grow wp wm wx) pp qp rp sp tp hp pq qr rs st pos div size hw even (avoid 2 (.inl rfl)) (avoid 22 (.inr rfl)) ub
      rcases cases with rfl|rfl|rfl
      · exact run profile17_2_1
      · exact run profile19_2_1
      exact run profile23_2_1)
  intro x hx eq
  have nc : ¬ 3 ∣ sigma 1 n := by
    rw [eq,Nat.dvd_add_right (show 3 ∣ 2*n by rw [es]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _)]
    rcases hx with rfl|rfl <;> decide
  have cop5 : Nat.Coprime (5^(a+2)) (w^(b+1)*V) := by
    exact Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (wp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm,
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m⟩)
  have copw : Nat.Coprime (w^(b+1)) V := Nat.Coprime.pow_left _
    (cop_tail pp qp rp sp tp hp pq qr rs st wp.pos wx i j k l m)
  rw [bd.1] at nc
  unfold d at nc
  rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime copw.gcd_eq_one] at nc
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at nc
  have lim : 5^a*w^b < 2291 := (Nat.le_mul_of_pos_right _ rp').trans_lt cap
  have small := cases_of_small cases wp lim
    (fun e => (Nat.le_mul_of_pos_right _ rp').trans_lt (lim17 e))
    (fun e => (Nat.le_mul_of_pos_right _ rp').trans_lt (lim19 e)) nc.2.1 nc.2.2.1
  have ex : i+j+k+l+m ≤ 1 := by
    by_contra! big
    have low := Nat.pow_le_pow_right pp.pos (show 2 ≤ i+j+k+l+m from big)
    simp only [pow_add,sq] at low
    have huge : p*p ≤ R := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (p^i)) (Nat.pow_le_pow_left (by omega : p ≤ q) j)) (Nat.pow_le_pow_left (by omega : p ≤ r) k)) (Nat.pow_le_pow_left (by omega : p ≤ s) l)) (Nat.pow_le_pow_left (by omega : p ≤ t) m))
    have bad : 33*33 ≤ R := (Nat.mul_le_mul hp hp).trans huge
    have hm : R ≤ M := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos (by decide) _) (pow_pos wp.pos _))
    rcases cases with hh|hh|hh
    · exact (lim17 hh).not_ge (by omega)
    · exact (lim19 hh).not_ge (by omega)
    have bb : b = 1 := by omega
    have low : 23 ≤ 5^a*w^b := by
      rw [hh,bb,pow_one]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    exact cap.not_ge (le_trans (by decide : 2291 ≤ 23*(33*33)) (Nat.mul_le_mul low bad))
  rcases small with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have en : n = 9349425*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      profile19_2_1 (by decide) (by decide) (by decide) cert0 hx size prim eq
  · have en : n = 142209675*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      profile17_2_2 (by decide) (by decide) (by decide) cert1 hx size prim eq
  · have en : n = 233735625*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      profile19_4_1 (by decide) (by decide) (by decide) cert2 hx size prim eq
  · have en : n = 3375142425*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      profile19_2_3 (by decide) (by decide) (by decide) cert3 hx size prim eq
  · have en : n = 260307675*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      profile23_2_2 (by decide) (by decide) (by decide) cert4 hx size prim eq
  · have en : n = 6507691875*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      profile23_4_2 (by decide) (by decide) (by decide) cert5 hx size prim eq

private lemma shift {j k : ℕ} (h : j ≤ k) : ∃ l, k = l+j := ⟨k-j,by omega⟩

end Tail9

open Tail9 in
set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro ⟨high,fixed⟩ n size odd ab prim h3 card h5 h7 e3
  by_contra contra
  obtain ⟨w,p,q,r,s,t,v,z,i,j,k,l,m,wp,pp,qp,rp,sp,tp,lo,pw,pq,qr,rs,st,hv,hz,hi,hj,hk,hl,hm,shape⟩ :=
    sorted odd h3 card h5 h7 e3
  have ordered : (∀ x ∈ ([(3,9),(5,v),(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] : List (ℕ × ℕ)), x.1.Prime) ∧
      ([(3,9),(5,v),(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · exact ⟨Nat.prime_three,by decide,wp,pp,qp,rp,sp,tp⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ h => h.elim,List.Pairwise.nil⟩ <;> omega
  have tail : ∀ p : ℕ, p.Prime → 11 ≤ p → Odd p :=
    fun p hp lo => Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hw : n.Weird := ⟨ab,contra⟩
  have first : w < 25 := by
    by_contra! hh
    refine high [(3,9),(5,v)] [(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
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
  by_cases done : w = 23 ∧ 69 ≤ p
  · obtain ⟨rfl,hp⟩ := done
    refine fixed [(3,9),(5,v),(23,z)] [(p,i),(q,j),(r,k),(s,l),(t,m)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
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
  have dv : 492075*w*p ∣ n := by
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
  refine nonlinear pp qp rp sp tp wp (by omega) cases pq qr rs st a b c d e f g ?_ size hw prim
  simp only [shape,mul_assoc]
