import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! Factor n into its eight ordered prime powers and use the eight supplied
closures. For the remaining third primes 13 and 17, lift intervals of
subset sums by base-prime digits. Prefix deficiency and AM-GM bound
intermediate carries. Small missing excesses require the prefix
3²·5ᵉ·17²·37ʲ. Check it by the terminal deficit and a finite quotient test. -/

namespace EightSq
open Finset ArithmeticFunction

set_option maxHeartbeats 1000000 in
private lemma sorted {n : ℕ} (odd : Odd n) (h3 : 3 ∣ n) (card : n.primeFactors.card = 8)
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (e3 : n.factorization 3 = 2) :
    ∃ w p q r s t v z i j k l m : ℕ,
    w.Prime ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
    11 ≤ w ∧ w+2 ≤ p ∧ p+2 ≤ q ∧ q+2 ≤ r ∧ r+2 ≤ s ∧ s+2 ≤ t ∧
    0 < v ∧ 0 < z ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧ 0 < m ∧
    n = 3^2*5^v*w^z*p^i*q^j*r^k*s^l*t^m := by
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

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private lemma enlarge {n m a : ℕ} (h : Rep n a) (d : n ∣ m) : Rep m a := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun i hi => (hs i hi).trans d, he⟩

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

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private def Span (L n : ℕ) : Prop := ∀ t, L ≤ t → 5*t ≤ 4*n → Rep n t

private def Window (L n b u : ℕ) : Prop := ∀ t, L ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

private def certificate (L n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, u => decide (4*n ≤ 5*u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ n ∧ d + (L-1) ≤ u) && certificate L n ds d (u+d)

private lemma extend {ds : List ℕ} {L n b u : ℕ} (w : Window L n b u)
    (h : certificate L n ds b u = true) : Span L n := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (by omega)
    exact ⟨s,fun i hi => (hs i hi).1,he⟩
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

private lemma five_digit (t : ℕ) : ∃ d ≤ 12, d%5 = t%5 ∧ Rep 9 d := by
  have cert : ∀ i : Fin 5, ∃ v : Fin 13, v.val%5 = i.val ∧ reachable [1,3,9] v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%5,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ([1,3,9] : List ℕ), i ∣ 9 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := [1,3,9]) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

/-- For a repeated prime, reserve a set of digits free of that prime. -/
private lemma repeat_power {L n m p : ℕ} (seed : Span L m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(L*p+83) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 83, d%p = t%p ∧ Rep n d) (i : ℕ) : Span L (m*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    by_cases small : 5*t ≤ 4*(m*p^i)
    · exact enlarge (ih t lo small) (Nat.dvd_mul_right _ _)
    have big := wide.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hp i)))
    obtain ⟨d,hd,he,rep⟩ := digit t
    have le : d ≤ t := by omega
    have dl : p ∣ t-d := (Nat.modEq_iff_dvd' le).mp he
    have lower : L ≤ (t-d)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have upper : 5*((t-d)/p) ≤ 4*(m*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,Nat.div_mul_cancel dl,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi
    have r := join hp fresh (div.trans (Nat.dvd_mul_right _ _)) rep (ih _ lower upper)
    rwa [Nat.div_mul_cancel dl,Nat.add_sub_of_le le] at r

private lemma grow {L B p : ℕ} (seed : Span L B)
    (low : ∀ y, y < L → Rep B y ∨ (0 < y ∧ Rep B (y-1))) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(2*p+L) ≤ 4*B) (i : ℕ) : Span L (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    have hrem := Nat.mod_lt (t-L) hp
    have hu : 5*((t-L)/p) ≤ 4*(B*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : L+(t-L)%p+(t-L)/p*p = t := by
      rw [add_assoc,mul_comm ((t-L)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have d := Nat.dvd_mul_right B (p^i)
    have near : Rep (B*p^i) ((t-L)/p) ∨ (0 < (t-L)/p ∧ Rep (B*p^i) ((t-L)/p-1)) := by
      by_cases big : L ≤ (t-L)/p
      · exact Or.inl (ih _ big hu)
      rcases low _ (by omega : (t-L)/p < L) with h|⟨h,k⟩
      · exact Or.inl (enlarge h d)
      exact Or.inr ⟨h,enlarge k d⟩
    rcases near with k|⟨g,k⟩
    · exact eq ▸ join hp fresh d (seed (L+(t-L)%p) (by omega) (by omega)) k
    · have eq' : L+(t-L)%p+p+((t-L)/p-1)*p = t := by
        rw [Nat.sub_mul,one_mul]
        have := Nat.le_mul_of_pos_left p g
        omega
      exact eq' ▸ join hp fresh d (seed (L+(t-L)%p+p) (by omega) (by omega)) k

private def weight (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => weight p i + p^(i+1)

private lemma expansion (p i : ℕ) : weight p i = ∑ j ∈ range (i+1), p^j := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [sum_range_succ,weight,ih]

private lemma sigma_step {n p : ℕ} (pp : p.Prime) (fresh : ¬p ∣ n) (i : ℕ) :
    sigma 1 (n*p^i) = sigma 1 n * weight p i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (pp.coprime_pow_of_not_dvd fresh).gcd_eq_one,
      sigma_one_apply_prime_pow pp,expansion]

private lemma exact_ratio (p i : ℕ) : weight p i*p+1 = weight p i+p*p^i := by
  induction i with
  | zero => simp [weight,add_comm]
  | succ i ih =>
    rw [weight,add_mul,add_right_comm,ih,mul_comm p (p^i),← pow_succ,mul_comm p (p^(i+1))]

private lemma single_ratio {p a i : ℕ} (hp : 0 < p) (ha : a ≤ p) :
    weight p i*(a-1) ≤ a*p^i := by
  have H : weight p i*(p-1) ≤ p*p^i := by
    have eq := exact_ratio p i
    rw [Nat.mul_sub,mul_one]; omega
  have h : p*(a-1) ≤ (p-1)*a := by rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]; omega
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = weight p i*(p*(a-1)) := by ring
    _ ≤ weight p i*((p-1)*a) := Nat.mul_le_mul_left _ h
    _ = weight p i*(p-1)*a := by rw [mul_assoc]
    _ ≤ p*p^i*a := Nat.mul_le_mul_right _ H
    _ = _ := by ring

private lemma scale {p a i T M B C : ℕ} (h : T*B ≤ C*M) (pp : 0 < p) (hp : a ≤ p) :
    (T*weight p i)*(B*(a-1)) ≤ (C*a)*(M*p^i) := by
  simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul h (single_ratio (i := i) pp hp)

private lemma avoids (e : ℕ) {p : ℕ} (pp : p.Prime) (hp : 11 ≤ p) : ¬p ∣ 9*5^e := by
  rw [pp.dvd_mul]
  have h : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hd : ¬p ∣ 3^2 := fun d => h (pp.dvd_of_dvd_pow d)
  exact not_or_intro hd
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (pp.dvd_of_dvd_pow h))

private lemma sigma_calc {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) :
    sigma 1 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) = 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
  have fp : ¬ p ∣ 9*5^e :=
    avoids e pp (by omega)
  have fq : ¬ q ∣ 9*5^e*p^i :=
    prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 9*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 9*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 9*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  rw [sigma_step up fu o,
      sigma_step tp ft m,
      sigma_step sp fs l,
      sigma_step rp fr k,
      sigma_step qp fq j,
      sigma_step pp fp i,
      sigma_step (show Nat.Prime 5 by decide) (by decide : ¬5 ∣ 9) e]
  have h : sigma 1 9 = 13 := by
    rw [sigma_one_apply]; decide +kernel
  rw [h]

private lemma transport {T M A B C D : ℕ} (hp : 0 < A) (h : T*A ≤ B*M) (hc : B*C ≤ D*A) :
    T*C ≤ D*M := by
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm T,mul_right_comm D]
  apply le_trans (Nat.mul_le_mul_right C h)
  rw [mul_right_comm B]
  exact Nat.mul_le_mul_right _ hc

private lemma upper {e p q r s t u i j k l m o : ℕ}
    (hp : 13 ≤ p) (hq : 17 ≤ q) (hr : 19 ≤ r) (hs : 21 ≤ s) (ht : 23 ≤ t) (hu : 25 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤ 8*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 25) (i := o) (scale (a := 23) (i := m) (scale (a := 21) (i := l) (scale (a := 19) (i := k) (scale (a := 17) (i := j) (scale (a := 13) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (by omega)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*145981440 ≤ 3295690125*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 145981440) g (by decide)

private lemma qbound {e p q r s t u i j k l m o : ℕ} (hp : 13 ≤ p)
    (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) (ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o) : q < 410 := by
  by_contra! z
  have g := scale (a := 410) (i := o) (scale (a := 410) (i := m) (scale (a := 410) (i := l) (scale (a := 410) (i := k) (scale (a := 410) (i := j) (scale (a := 13) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (by omega)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*549360939890352 ≤ 9789848984500000*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  exact ab.not_ge (by simpa only [← mul_assoc,mul_one] using transport (C := 1) (D := 18) (by decide : 0 < 549360939890352) g (by decide))

private lemma linearBound13 {p q r s t u i j k l m o : ℕ} (hp : 13 ≤ p)
    (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) (ab : 90*p^i*q^j*r^k*s^l*t^m*u^o < 78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o) : q < 120 := by
  by_contra! z
  have g := scale (a := 120) (i := o) (scale (a := 120) (i := m) (scale (a := 120) (i := l) (scale (a := 120) (i := k) (scale (a := 120) (i := j) (scale (a := 13) (i := i) (show 78*1 ≤ 78*1 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*286362439188 ≤ 25231564800000*(p^i*q^j*r^k*s^l*t^m*u^o) at g
  exact ab.not_ge (by simpa only [← mul_assoc,mul_one] using transport (C := 1) (D := 90) (by decide : 0 < 286362439188) g (by decide))

private lemma linearBound17 {p q r s t u i j k l m o : ℕ} (hp : 17 ≤ p)
    (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) (ab : 90*p^i*q^j*r^k*s^l*t^m*u^o < 78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o) : q < 70 := by
  by_contra! z
  have g := scale (a := 70) (i := o) (scale (a := 70) (i := m) (scale (a := 70) (i := l) (scale (a := 70) (i := k) (scale (a := 70) (i := j) (scale (a := 17) (i := i) (show 78*1 ≤ 78*1 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*25024501584 ≤ 2228608200000*(p^i*q^j*r^k*s^l*t^m*u^o) at g
  exact ab.not_ge (by simpa only [← mul_assoc,mul_one] using transport (C := 1) (D := 90) (by decide : 0 < 25024501584) g (by decide))

private lemma fourth {r s t u k l m o F L d : ℕ} (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (preBound : L ≤ F)
    (size : F*r^k*s^l*t^m*u^o < 2*10^21) (test : 2*10^21 ≤ L*d*d*d*d) : r < d := by
  by_contra! bad
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul preBound
    (bad.trans (Nat.le_self_pow hk.ne' r))) ((by omega : d ≤ s).trans (Nat.le_self_pow hl.ne' s)))
    ((by omega : d ≤ t).trans (Nat.le_self_pow hm.ne' t))) ((by omega : d ≤ u).trans (Nat.le_self_pow ho.ne' u))
  exact test.not_gt (h.trans_lt size)

private lemma first_weight (d : ℕ) : weight d 1 = d+1 := by
  change 1+d^1 = d+1
  rw [pow_one,add_comm]

private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))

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

private lemma amgm3 (a b c : ℕ) (pos : 0 < a+b+c) : 3^3*(a*b*c) ≤ (a+b+c)^3 := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4^4) pos)
  calc
    _ = 4^4*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
    _ ≤ _ := (amgm4 (3*a) (3*b) (3*c) (a+b+c)).trans (le_of_eq (by ring))

private lemma volume {r s t T M : ℕ} (pr : 0 < r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (h : T*((r+1)*(s+1)*(t+1)) < M*(r*s*t)) :
    T < M ∧ T/(M-T) < r ∧ (3*T/(M-T))^3 ≤ r*s*t := by
  have f : T*(r+1) < M*r := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s*t))
    rw [mul_assoc T,mul_assoc M]
    apply lt_of_le_of_lt _ (by simpa only [mul_assoc] using h :
      T*((r+1)*((s+1)*(t+1))) < M*(r*(s*t)))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
  have lt : T < M := by
    by_contra! bad
    exact f.not_ge (Nat.mul_le_mul bad (by omega))
  have gp : 0 < M-T := by omega
  refine ⟨lt,(Nat.div_lt_iff_lt_mul gp).mpr ?_,?_⟩
  · rw [mul_comm,Nat.sub_mul]
    rw [mul_add,mul_one] at f
    omega
  let L := 3*T/(M-T)
  let A := r*s+r*t+s*t
  let V := r*s*t
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos pr (by omega)) (by omega)
  have small : L*A ≤ 3*V := by
    rw [show (r+1)*(s+1)*(t+1) = V+A+(r+s+t+1) by unfold V A; ring] at h
    rw [mul_add,mul_add] at h
    have k : T*A ≤ (M-T)*V := by rw [Nat.sub_mul]; change T*V+T*A+_ < M*V at h; omega
    apply le_of_mul_le_mul_left _ gp
    rw [← mul_assoc, mul_comm (M-T) L]
    have h' := Nat.mul_le_mul_right A (Nat.div_mul_le_self (3*T) (M-T))
    rw [mul_assoc 3 T A] at h'
    exact h'.trans ((Nat.mul_le_mul_left 3 k).trans (by rw [mul_left_comm]))
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos pr (by omega)) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (r*s) (r*t) (s*t) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  have b : L^3 ≤ V := by
    apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
    calc
      _ = L^3*(3^3*V^2) := by ring
      _ ≤ L^3*A^3 := Nat.mul_le_mul_left _ ha
      _ = (L*A)^3 := by ring
      _ ≤ (3*V)^3 := Nat.pow_le_pow_left small _
      _ = _ := by ring
  exact b

private lemma weight_zero (d : ℕ) : weight d 0 = 1 := rfl

private lemma strict {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)

    (ho : 0 < o) (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    {a b c d f g : ℕ} (ha : a ≤ e) (hb : b ≤ i) (hc : c ≤ j) (hd : d ≤ k) (hf : f ≤ l) (hg : g ≤ m) :
    13*weight 5 a*weight p b*weight q c*weight r d*weight s f*weight t g < 18*5^a*p^b*q^c*r^d*s^f*t^g := by
  have p0 := pp.pos
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have F : 0 < 9*5^a*p^b*q^c*r^d*s^f*t^g := by positivity
  have dv : 9*5^a*p^b*q^c*r^d*s^f*t^g ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 ha)) (pow_dvd_pow p hb)) (pow_dvd_pow q hc))
      (pow_dvd_pow r hd)) (pow_dvd_pow s hf)) (pow_dvd_pow t hg)
  have lt : 9*5^a*p^b*q^c*r^d*s^f*t^g < 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
    have v := Nat.mul_lt_mul_of_pos_left (up.one_lt.trans_le (Nat.le_self_pow ho.ne' u)) F
    rw [mul_one] at v
    exact v.trans_le (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) dv))
  have h := prim _ (Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt⟩)
  have sig := sigma_calc (e := a) (i := b) (j := c) (k := d) (l := f) (m := g) (o := 0)
    pp qp rp sp tp up hp pq qr rs st tu
  rw [pow_zero,mul_one,weight_zero,mul_one,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at sig
  unfold Nat.Deficient at h
  rw [← sig]
  have r' := Nat.add_lt_add_right h (9*5^a*p^b*q^c*r^d*s^f*t^g)
  simpa only [← two_mul,← mul_assoc,show 2*9 = 18 by decide] using r'

private lemma pair {s t T M L : ℕ} (hs : 0 < s) (st : s+2 ≤ t)
    (d : T*(s+1)*(t+1) < M*s*t) (h : M*L ≤ T*(L+2)) : L^2 ≤ s*t := by
  have g : T*(s+t) ≤ (M-T)*(s*t) := by
    rw [Nat.sub_mul,← mul_assoc,Nat.le_sub_iff_add_le]
    · nlinarith only [d,Nat.zero_le T]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (drop (drop d)).le)
  have pos : 0 < M-T := Nat.sub_pos_of_lt (drop (drop d))
  have low : L*(s+t) ≤ 2*(s*t) := by
    have k : (M-T)*L ≤ 2*T := by rw [Nat.sub_mul,Nat.sub_le_iff_le_add]; nlinarith only [h]
    apply le_of_mul_le_mul_left _ pos
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ k).trans
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left 2 g
  have b : L^2 ≤ s*t := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hs) (by omega : 0 < t))
    calc
      _ ≤ L^2*(s+t)^2 := Nat.mul_le_mul_left _ (amgm2 s t)
      _ = (L*(s+t))^2 := (mul_pow _ _ _).symm
      _ ≤ (2*(s*t))^2 := Nat.pow_le_pow_left low _
      _ = _ := by ring
  exact b

private lemma carry {u o F T : ℕ} (up : 1 < u) (wide : 2000 ≤ F)
    (ab : 2*F*u^o < T*weight u o) (gap : T+6 ≤ 2*F) :
    5*(2*u+193) ≤ 4*F := by
  have h : 2*F*(u-1) < T*u := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (u^o))
    rw [mul_right_comm,mul_assoc T]
    exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < u-1)).trans_le (by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (single_ratio (by omega : 0 < u) le_rfl))
  rw [Nat.mul_sub,mul_one] at h
  have h' := Nat.mul_le_mul_right u gap
  rw [add_mul] at h'
  omega

private def ok (p t : ℕ) : Prop :=
  (193 ≤ t ∧ t ≤ 433) ∨ (t < 192 ∧ 6 ∣ t) ∨ (122 ≤ t ∧ t < 192) ∨ (p = 13 ∧ t = 192)

private def digit45 (x : ℕ) : Bool :=
  decide (x ≤ 78 ∧ (x ≤ 33 ∨ 45 ≤ x) ∧ x%45 ≠ 2 ∧ x%45 ≠ 7 ∧ x%45 ≠ 11 ∧
    x%45 ≠ 22 ∧ x%45 ≠ 26 ∧ x%45 ≠ 31)

private def pair45 (p t : ℕ) : Prop :=
  ∃ j : Fin 7, digit45 (t/p-j.val) = true ∧ digit45 (t-(t/p-j.val)*p) = true

private lemma pairRep {p t : ℕ} (pc : p = 13 ∨ p = 17) (h : pair45 p t) : Rep (45*p) t := by
  let ds : List ℕ := [1,3,5,9,15,45]
  have cert : ∀ i : Fin 79, digit45 i.val = true → reachable ds i.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 45 := by decide
  have rep {v : ℕ} (h : digit45 v = true) : Rep 45 v := by
    have a := h
    simp only [digit45,decide_eq_true_eq] at a
    obtain ⟨s,hs,e⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨v,by omega⟩ h)
    exact ⟨s,fun j hj => sound j (hs j hj),e⟩
  obtain ⟨j,r,s⟩ := h
  have fresh : ¬ p ∣ 45 := by rcases pc with rfl|rfl <;> decide
  have g := join (by omega : 0 < p) fresh (dvd_refl _) (rep s) (rep r)
  rwa [Nat.sub_add_cancel ((Nat.mul_le_mul_right p (Nat.sub_le _ _)).trans (Nat.div_mul_le_self t p))] at g

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private lemma box {p : ℕ} (pc : p = 13 ∨ p = 17) (t : ℕ) (h : 5*t ≤ 4*(45*p)) :
    (Rep (45*p) t ∨ (0 < t ∧ Rep (45*p) (t-1))) ∧ (ok p t → Rep (45*p) t) := by
  have cert : ∀ v : Fin (45*p), 5*v.val ≤ 4*(45*p) →
      (pair45 p v.val ∨ (0 < v.val ∧ pair45 p (v.val-1))) ∧ (ok p v.val → pair45 p v.val) := by
    unfold pair45 ok
    rcases pc with rfl|rfl <;> decide +kernel
  obtain ⟨a,b⟩ := cert ⟨t,by omega⟩ h
  refine ⟨?_,fun e => pairRep pc (b e)⟩
  rcases a with g|⟨a,g⟩
  · exact Or.inl (pairRep pc g)
  exact Or.inr ⟨a,pairRep pc g⟩

private lemma combineDigit {p B d v t : ℕ} (pc : p = 13 ∨ p = 17) (dv : 45 ∣ B)
    (rep : Rep 45 d) (z : Rep 45 (d+p) ∨ Rep 45 (d+p-1))
    (ih : Rep B v ∨ (0 < v ∧ Rep B (v-1))) (eq : d+v*p = t) :
    Rep (B*p) t ∨ (0 < t ∧ Rep (B*p) (t-1)) := by
  have hp : 0 < p := by omega
  have fr : ¬p ∣ 45 := by rcases pc with rfl|rfl <;> decide
  rcases ih with h|⟨a,h⟩
  · exact Or.inl (eq ▸ join hp fr dv rep h)
  have := Nat.le_mul_of_pos_left p a
  rcases z with r|r
  · have g := join hp fr dv r h
    rw [Nat.sub_mul,one_mul,show d+p+(v*p-p) = t by omega] at g
    exact Or.inl g
  have g := join hp fr dv r h
  rw [Nat.sub_mul,one_mul,show d+p-1+(v*p-p) = t-1 by omega] at g
  exact Or.inr ⟨by omega,g⟩

private lemma neighbor {p : ℕ} (pc : p = 13 ∨ p = 17) (t : ℕ) :
    ∃ d ≤ 60, d%p = t%p ∧ Rep 45 d ∧ (Rep 45 (d+p) ∨ Rep 45 (d+p-1)) := by
  let ds : List ℕ := [1,3,5,9,15,45]
  have cert : ∀ i : Fin p, ∃ v : Fin 61, v.val%p = i.val ∧ reachable ds v.val = true ∧
      (reachable ds (v.val+p) = true ∨ reachable ds (v.val+p-1) = true) := by
    rcases pc with rfl|rfl <;> decide +kernel
  obtain ⟨v,h,r,k⟩ := cert ⟨t%p,Nat.mod_lt _ (by omega)⟩
  have rep {a : ℕ} (x : reachable ds a = true) : Rep 45 a := by
    have sound : ∀ j ∈ ds, j ∣ 45 := by decide
    obtain ⟨s,hs,e⟩ := reachable_sound (ds := ds) (by decide) x
    exact ⟨s,fun j hj => sound j (hs j hj),e⟩
  exact ⟨v.val,by omega,h,rep r,k.imp rep rep⟩

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
private lemma nearest {p : ℕ} (pc : p = 13 ∨ p = 17) (i : ℕ) :
    ∀ t, 5*t ≤ 4*(45*p^(i+1)) → Rep (45*p^(i+1)) t ∨ (0 < t ∧ Rep (45*p^(i+1)) (t-1)) := by
  induction i with
  | zero =>
    intro t h
    rw [pow_one] at h ⊢
    exact (box pc t h).1
  | succ i ih =>
    intro t h
    by_cases ht : t ≤ 60
    · have dv : 45*p ∣ 45*p^(i+1+1) := Nat.mul_dvd_mul (dvd_refl _) (dvd_pow_self _ (by omega))
      rcases (box pc t (by omega)).1 with h|⟨a,h⟩
      · exact Or.inl (enlarge h dv)
      exact Or.inr ⟨a,enlarge h dv⟩
    rw [pow_succ p (i+1),← mul_assoc 45] at h ⊢
    obtain ⟨d,hd,he,rep,z⟩ := neighbor pc t
    have dv := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp he
    apply combineDigit pc (Nat.dvd_mul_right _ _) rep z (ih ((t-d)/p) _)
    · rw [Nat.div_mul_cancel dv]; omega
    apply le_of_mul_le_mul_right _ (by omega : 0 < p)
    rw [mul_assoc,Nat.div_mul_cancel dv,mul_assoc 4]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans h

private lemma firstGrow {B p : ℕ}
    (near : ∀ t, 5*t ≤ 4*B → Rep B t ∨ (0 < t ∧ Rep B (t-1)))
    (seed : ∀ x, 193 ≤ x → x < 193+2*p → Rep B x) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(2*p+193) ≤ 4*B) (i : ℕ) : Span 193 (B*p^(i+1)) := by
  induction i with
  | zero =>
    rw [pow_one]
    intro t lo hi
    have hr := Nat.mod_lt (t-193) hp
    have hu : 5*((t-193)/p) ≤ 4*B := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : 193+(t-193)%p+(t-193)/p*p = t := by
      rw [add_assoc,mul_comm ((t-193)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    rcases near _ hu with h|⟨h,d⟩
    · exact eq ▸ join hp fresh (dvd_refl B) (seed (193+(t-193)%p) (by omega) (by omega)) h
    have eq' : 193+(t-193)%p+p+((t-193)/p-1)*p = t := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left p h
      omega
    exact eq' ▸ join hp fresh (dvd_refl B) (seed (193+(t-193)%p+p) (by omega) (by omega)) d
  | succ i ih =>
    rw [pow_succ p (i+1),← mul_assoc]
    intro t lo hi
    have hr := Nat.mod_lt (t-193) hp
    have hu : 5*((t-193)/p) ≤ 4*(B*p^(i+1)) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : 193+(t-193)%p+(t-193)/p*p = t := by
      rw [add_assoc,mul_comm ((t-193)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have y : Rep (B*p^(i+1)) ((t-193)/p) ∨ (0 < (t-193)/p ∧ Rep (B*p^(i+1)) ((t-193)/p-1)) := by
      by_cases a : 193 ≤ (t-193)/p
      · exact Or.inl (ih _ a hu)
      rcases near ((t-193)/p) (by omega) with h|⟨h,d⟩
      · exact Or.inl (enlarge h (Nat.dvd_mul_right _ _))
      exact Or.inr ⟨h,enlarge d (Nat.dvd_mul_right _ _)⟩
    rcases y with h|⟨h,d⟩
    · exact eq ▸ join hp fresh (Nat.dvd_mul_right _ _) (seed (193+(t-193)%p) (by omega) (by omega)) h
    have eq' : 193+(t-193)%p+p+((t-193)/p-1)*p = t := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left p h
      omega
    exact eq' ▸ join hp fresh (Nat.dvd_mul_right _ _) (seed (193+(t-193)%p+p) (by omega) (by omega)) d

set_option maxHeartbeats 2500000 in
private lemma linearSeed {p : ℕ} (pc : p = 13 ∨ p = 17) (t : ℕ)
    (ok : (193 ≤ t ∧ t ≤ 433) ∨ (t < 192 ∧ 6 ∣ t) ∨ (122 ≤ t ∧ t < 192) ∨
      (p = 13 ∧ t = 192)) : Rep (45*p) t := by
  exact (box pc t (by omega)).2 ok

private lemma linear {p q i j : ℕ} (pc : p = 13 ∨ p = 17)
    (hq : 17 ≤ q) (qlim : q < 120) (qt : p = 17 → q < 70)
    (hi : 0 < i) (hj : 0 < j) (fq : ¬q ∣ 45*p^i) :
    Span 193 (45*p^i*q^j) ∧
    (∀ y, y < 193 → Rep (45*p^i*q^j) y ∨ (0 < y ∧ Rep (45*p^i*q^j) (y-1))) ∧
    (∀ y, y < 193 → 6 ∣ y → Rep (45*p^i*q^j) y) := by
  have dv : 45*p ∣ 45*p^i := Nat.mul_dvd_mul (dvd_refl 45) (dvd_pow_self p hi.ne')
  have d := Nat.dvd_mul_right (45*p^i) (q^j)
  have g := Nat.mul_le_mul_left 45 (Nat.le_self_pow hi.ne' p)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  change 45*p ≤ 45*p^(i+1) at g
  refine ⟨?_,?_,?_⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    refine firstGrow (nearest pc i) ?_ (by omega) fq (by omega) j
    intro t lo ub
    exact enlarge (linearSeed pc t (by omega)) dv
  · intro t lo
    rcases nearest pc i t (by omega) with h|⟨a,h⟩
    · exact Or.inl (enlarge h d)
    exact Or.inr ⟨a,enlarge h d⟩
  intro y hy h6
  by_cases edge : p = 17 ∧ y = 192
  · have low := linearSeed pc (192-q) (by omega)
    rw [edge.2]
    have step : Rep (45*p^(i+1)*q) 192 := by
      have r : Rep (45*p^(i+1)) 1 := ⟨{1},by simp,by simp⟩
      have v := join (by omega : 0 < q) fq (dvd_refl _) (enlarge low dv) r
      rw [one_mul,Nat.sub_add_cancel (by omega : q ≤ 192)] at v
      exact v
    exact enlarge step (Nat.mul_dvd_mul (dvd_refl _) (dvd_pow_self q hj.ne'))
  exact enlarge (linearSeed pc y (by omega)) (dv.trans d)

private lemma seed13 : Span 12 2925 := by
  let ds : List ℕ := [1,3,5,9,13,15,25]
  have cert : ∀ t : Fin 60, 12 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 2925 ∧ i ≤ 25 := by decide
  apply extend (ds := [39,45,65,75,117,195,225,325,585,975]) (b := 25) (u := 59) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma seed17 : Span 12 3825 := by
  let ds : List ℕ := [1,3,5,9,17,15,25]
  have cert : ∀ t : Fin 64, 12 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 3825 ∧ i ≤ 25 := by decide
  apply extend (ds := [45,51,75,85,153,225,255,425,765,1275]) (b := 25) (u := 63) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma strong {e p i : ℕ} (pc : p = 13 ∨ p = 17) (he : 2 ≤ e) (hi : 0 < i) :
    Span 12 (9*5^e*p^i) := by
  have digits : ∀ t, ∃ d ≤ 83, d%p = t%p ∧ Rep 45 d := by
    intro t
    obtain ⟨d,hd,h,r,_⟩ := neighbor pc t
    exact ⟨d,by omega,h,r⟩
  have fd : ∀ t, ∃ d ≤ 83, d%5 = t%5 ∧ Rep 9 d := by
    intro t
    obtain ⟨d,hd,h,r⟩ := five_digit t
    exact ⟨d,by omega,h,r⟩
  have initial : Span 12 (225*p) := by rcases pc with rfl|rfl; exact seed13; exact seed17
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have b : 9 ∣ 225*p := dvd_mul_of_dvd_left (by decide) _
  have c := repeat_power initial (by decide) (by decide) b (by omega) fd a
  have g := Nat.le_mul_of_pos_right (225*p) (by positivity : 0 < 5^a)
  rw [show 9*5^(2+a)*p^(j+1) = 225*p*5^a*p^j by rw [pow_add,pow_succ]; ring]
  exact repeat_power c (by omega) (by rcases pc with rfl|rfl <;> decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by omega) digits j

private lemma low {n x : ℕ} (dv : 45 ∣ n) (small : x < 12) :
    (Rep n x ∨ (0 < x ∧ Rep n (x-1))) ∧ (¬(x = 2 ∨ x = 7 ∨ x = 11) → Rep n x) := by
  let ds : List ℕ := [1,3,5,9,15]
  have sound : ∀ i ∈ ds, i ∣ 45 := by decide
  have cert : ∀ a : Fin 12, (reachable ds a.val = true ∨
      (0 < a.val ∧ reachable ds (a.val-1) = true)) ∧
      (¬(a.val = 2 ∨ a.val = 7 ∨ a.val = 11) → reachable ds a.val = true) := by decide +kernel
  have rep {u : ℕ} (hu : reachable ds u = true) : Rep n u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) hu
    exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩
  obtain ⟨k,g⟩ := cert ⟨x,small⟩
  refine ⟨?_,fun h6 => rep (g h6)⟩
  rcases k with k|⟨a,k⟩
  · exact .inl (rep k)
  · exact .inr ⟨a,rep k⟩

private lemma middle {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (ho : 0 < o)
    (pc : p = 13 ∨ p = 17) (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) :
    370000 ≤ 9*5^e*p^i*q^j*r^k ∧ 27000000 ≤ 9*5^e*p^i*q^j*r^k*s^l := by
  have d := strict pp qp rp sp tp up hp pq qr rs st tu ho prim he hi hj hk hl (Nat.zero_le _)
  simp only [weight_zero,pow_zero,mul_one,first_weight,pow_one] at d
  have g := Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he))
    (Nat.le_self_pow hi.ne' p)
  have w := Nat.mul_le_mul (Nat.le_self_pow hj.ne' q) (Nat.le_self_pow hk.ne' r)
  have k := Nat.mul_le_mul w (Nat.le_self_pow hl.ne' s)
  have bound : 370000 ≤ 45*p*(q*r) ∧ 27000000 ≤ 45*p*(q*r*s) := by
    rcases pc with rfl|rfl
    · change 1092*(q+1)*(r+1)*(s+1) < 1170*q*r*s at d
      have a := pair (L := 28) qp.pos qr (drop d) (by decide)
      have b := (volume qp.pos qr rs (by simpa only [← mul_assoc] using d :
        1092*((q+1)*(r+1)*(s+1)) < 1170*(q*r*s))).2.2
      omega
    · change 1404*(q+1)*(r+1)*(s+1) < 1530*q*r*s at d
      have a := pair (L := 22) qp.pos qr (drop d) (by decide)
      have b := (volume qp.pos qr rs (by simpa only [← mul_assoc] using d :
        1404*((q+1)*(r+1)*(s+1)) < 1530*(q*r*s))).2.2
      omega
  constructor
  · simpa only [← mul_assoc] using bound.1.trans (Nat.mul_le_mul g w)
  simpa only [← mul_assoc] using bound.2.trans (Nat.mul_le_mul g k)

private lemma secondCarry {e p q r s t u i j k l m o : ℕ}
    (hp : 13 ≤ p) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (hq : 17 ≤ q) (ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o) (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) :
    5*(2*r+193) ≤ 4*(9*5^e*p^i*q^j) := by
  have gb := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have gp := hp.trans (Nat.le_self_pow hi.ne' p)
  have gq := hq.trans (Nat.le_self_pow hj.ne' q)
  have F := Nat.mul_le_mul (Nat.mul_le_mul gb gp) gq
  by_cases large : 49725 ≤ 9*5^e*p^i*q^j
  · have ub : r < 18000 := fourth rs st tu hk hl hm ho (Nat.mul_le_mul_left 2 large)
      (by simpa only [← mul_assoc] using Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)) (by decide)
    omega
  have ee : e = 1 := by
    by_contra! z
    exact large (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9
      (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ e))) gp) gq)
  by_contra! z
  have rlo : 3800 ≤ r := by omega
  subst e
  change 90*p^i*q^j*r^k*s^l*t^m*u^o < 78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o at ab
  have g := scale (a := 3800) (i := o) (scale (a := 3800) (i := m) (scale (a := 3800) (i := l) (scale (a := 3800) (i := k) (scale (a := 17) (i := j) (scale (a := 13) (i := i) (show 78*1 ≤ 78*1 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*39992486135961792 ≤ 3594357436800000000*(p^i*q^j*r^k*s^l*t^m*u^o) at g
  exact ab.not_ge (by simpa only [← mul_assoc,mul_one] using transport (C := 1) (D := 90) (by decide : 0 < 39992486135961792) g (by decide))

private lemma lastCarry {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (pc : p = 13 ∨ p = 17) (extra : p = 17 → 2 ≤ e → 2 ≤ i → 29 ≤ q) (ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o) (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    (wide : 2000 ≤ 9*5^e*p^i*q^j*r^k*s^l*t^m) : 5*(2*u+193) ≤ 4*(9*5^e*p^i*q^j*r^k*s^l*t^m) := by
  have d := strict pp qp rp sp tp up hp pq qr rs st tu ho prim (le_refl e) (le_refl i) (le_refl j) (le_refl k) (le_refl l) (le_refl m)
  by_cases small : e = 1 ∨ (i = 1 ∧ p = 17) ∨ p = 13
  · apply carry (T := 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) (o := o) up.one_lt wide
    · simpa only [← mul_assoc,show 2*9 = 18 by decide] using ab
    have step {a b d : ℕ} (h : a < b) (ha : d ∣ a) (hb : d ∣ b) (hd : 6 ≤ d) : a+6 ≤ b := by
      have g := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
      omega
    simp only [← mul_assoc]
    rcases small with h|⟨h,w⟩|w
    · apply step d _ _ (le_refl 6)
      · iterate 5 apply dvd_mul_of_dvd_left
        rw [h]; decide
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    · apply step d _ _ (le_refl 6)
      · iterate 4 apply dvd_mul_of_dvd_left
        rw [h,w]; apply dvd_mul_of_dvd_right; decide
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    · apply step d _ _ (by decide : 6 ≤ 13)
      · iterate 6 apply dvd_mul_of_dvd_left
        exact dvd_refl _
      iterate 4 apply dvd_mul_of_dvd_left
      rw [w]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _
  have ge : 2 ≤ e := by omega
  have gi : 2 ≤ i := by omega
  have cp : p = 17 := by omega
  have lo := extra cp ge gi
  have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) ge))
    ((Nat.pow_le_pow_left (by omega : 17 ≤ p) 2).trans (Nat.pow_le_pow_right pp.pos gi))) (lo.trans (Nat.le_self_pow hj.ne' _)))
    ((by omega : 31 ≤ r).trans (Nat.le_self_pow hk.ne' _)))
    ((by omega : 33 ≤ s).trans (Nat.le_self_pow hl.ne' _)))
    ((by omega : 35 ≤ t).trans (Nat.le_self_pow hm.ne' _))
  have lim := (Nat.mul_le_mul g (Nat.le_self_pow ho.ne' _)).trans_lt size
  omega

set_option maxHeartbeats 2500000 in
private lemma cover {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (pc : p = 13 ∨ p = 17) (extra : p = 17 → 2 ≤ e → 2 ≤ i → 29 ≤ q) (hq : 17 ≤ q) (ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) :
    ∀ x, 5*x ≤ 4*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) → (e = 1 → 6 ∣ x) → ¬ Rep (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) x →
      2 ≤ e ∧ (x = 2 ∨ x = 7 ∨ x = 11) := by
  have fq : ¬ q ∣ 9*5^e*p^i := prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 9*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 9*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 9*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have h13 : 13 ≤ p := by omega
  obtain ⟨g3,g4⟩ := middle pp qp rp sp tp up hp pq qr rs st tu he hi hj hk hl ho pc prim
  have g5 := g4.trans (Nat.le_mul_of_pos_right _ (pow_pos tp.pos m))
  have wide := lastCarry pp qp rp sp tp up hp pq qr rs st tu he hi hj hk hl hm ho pc extra ab size prim (by omega)
  have rwide := secondCarry h13 rs st tu he hi hj hk hl hm ho hq ab size
  have us : s < 140000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g3
      (z.trans (Nat.le_self_pow hl.ne' s))) ((by omega : 140000 ≤ t).trans (Nat.le_self_pow hm.ne' t)))
      ((by omega : 140000 ≤ u).trans (Nat.le_self_pow ho.ne' u))
    exact (show ¬370000*140000*140000*140000 < 10^21 by decide) (g.trans_lt size)
  have ut : t < 6500000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul g4 (z.trans (Nat.le_self_pow hm.ne' t)))
      ((by omega : 6500000 ≤ u).trans (Nat.le_self_pow ho.ne' u))
    exact (show ¬27000000*6500000*6500000 < 10^21 by decide) (g.trans_lt size)
  intro x hi' h6 miss
  have top {L : ℕ} (hL : L ≤ 193) (xlo : L ≤ x) (c2 : Span L (9*5^e*p^i*q^j))
      (near : ∀ y, y < L → Rep (9*5^e*p^i*q^j) y ∨ (0 < y ∧ Rep (9*5^e*p^i*q^j) (y-1))) : False := by
    have lower {n y : ℕ} (d : 9*5^e*p^i*q^j ∣ n) (h : y < L) : Rep n y ∨ (0 < y ∧ Rep n (y-1)) := by
      rcases near y h with k|⟨a,k⟩
      · exact .inl (enlarge k d)
      exact .inr ⟨a,enlarge k d⟩
    have d3 := Nat.dvd_mul_right (9*5^e*p^i*q^j) (r^k)
    have d4 := dvd_mul_of_dvd_left d3 (s^l)
    have d5 := dvd_mul_of_dvd_left d4 (t^m)
    have c3 := grow c2 near rp.pos fr (by omega) k
    have c4 := grow c3 (fun _ => lower d3) sp.pos fs (by omega) l
    have c5 := grow c4 (fun _ => lower d4) tp.pos ft (by omega) m
    exact miss (grow c5 (fun _ => lower d5) up.pos fu (by omega) o x xlo hi')
  by_cases ee : e = 1
  · subst e
    have lim := linearBound13 h13 qr rs st tu ab
    have strong : p = 17 → q < 70 := fun h => linearBound17 (by omega) qr rs st tu ab
    obtain ⟨c2,near,all⟩ := linear pc hq lim strong hi hj fq
    by_cases h : 193 ≤ x
    · exact (top le_rfl h c2 near).elim
    have k := all x (by omega) (h6 rfl)
    exact (miss (enlarge k (by
      iterate 4 apply dvd_mul_of_dvd_left
      exact dvd_refl _))).elim
  have ge : 2 ≤ e := by omega
  have d : 45 ∣ 9*5^e*p^i := dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 he)) _
  have ql := qbound h13 qr rs st tu ab
  have g := Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) ge))
    (h13.trans (Nat.le_self_pow hi.ne' p))
  have c2 := grow (strong pc ge hi) (fun _ h => (low d h).1) qp.pos fq (by omega) j
  by_cases h : 12 ≤ x
  · exact (top (by decide : 12 ≤ 193) h c2 (fun _ h => (low (dvd_mul_of_dvd_left d _) h).1)).elim
  refine ⟨ge,?_⟩
  by_contra no
  apply miss
  exact (low (by
    iterate 5 apply dvd_mul_of_dvd_left
    exact d) (by omega)).2 no

private lemma positive (p i : ℕ) : 0 < weight p i := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [weight]; omega

private lemma bounds {e p q r s t u i j k l m o : ℕ}
    (hp : 17 ≤ p) (hq : 37 ≤ q) (hr : 41 ≤ r) (hs : 43 ≤ s) (ht : 45 ≤ t) (hu : 47 ≤ u)
    (he : 2 ≤ e) (hi : 2 ≤ i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) :
    e ≤ 15 ∧ j ≤ 7 ∧ k ≤ 7 ∧ l ≤ 7 ∧ m ≤ 7 ∧ o ≤ 7 := by
  have base := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have gp := (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) hi)
  have gq := hq.trans (Nat.le_self_pow (by omega : j ≠ 0) q)
  have gr := hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r)
  have gs := hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s)
  have gt := ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t)
  have gu := hu.trans (Nat.le_self_pow (by omega : o ≠ 0) u)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 16 ≤ e))) (gp)) (gq)) (gr)) (gs)) (gt)) (gu)
    exact (show ¬9*5^16*17^2*37*41*43*45*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (show 37^8 ≤ q^j from (Nat.pow_le_pow_left hq 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gr)) (gs)) (gt)) (gu)
    exact (show ¬225*17^2*37^8*41*43*45*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (show 41^8 ≤ r^k from (Nat.pow_le_pow_left hr 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gs)) (gt)) (gu)
    exact (show ¬225*17^2*37*41^8*43*45*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (show 43^8 ≤ s^l from (Nat.pow_le_pow_left hs 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gt)) (gu)
    exact (show ¬225*17^2*37*41*43^8*45*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (gs)) (show 45^8 ≤ t^m from (Nat.pow_le_pow_left ht 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gu)
    exact (show ¬225*17^2*37*41*43*45^8*47 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (gq)) (gr)) (gs)) (gt)) (show 47^8 ≤ u^o from (Nat.pow_le_pow_left hu 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (show ¬225*17^2*37*41*43*45*47^8 < 10^21 by decide) (h.trans_lt size)

private lemma div_data {e p q r s t u i j k l m o : ℕ}
    (he : 2 ≤ e) (hp : p = 17) (hi : 0 < i) :
    3 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧ 5 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o ∧
    17 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
  refine ⟨?_,?_,?_⟩
  · iterate 7 apply dvd_mul_of_dvd_left
    decide
  · iterate 6 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
  · iterate 5 apply dvd_mul_of_dvd_left
    subst p
    exact dvd_mul_of_dvd_right (dvd_pow_self 17 (by omega)) _

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (T%(M-T) != 2%(M-T) && T%(M-T) != 7%(M-T) && T%(M-T) != 11%(M-T) && T%(M-T) != 22%(M-T) &&
     let u := T/(M-T)+1
     decide (2*10^21 ≤ M*u^2) || (List.range' 2 6).all fun i =>
       let a := T*weight u i
       let b := M*u^i
       a != b+2 && a != b+7 && a != b+11 && a != b+22)

private lemma terminal {T M u i x : ℕ} (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22)
    (hh : 22 < T) (hu : 0 < u) (hi : 0 < i) (ui : i ≤ 7)
    (size : M*u^i < 2*10^21) (eq : T*weight u i = M*u^i+x) (chk : last T M = true) : False := by
  have hle : T < M := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (u^i) bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [weight,mul_add] at eq
    simp only [Nat.succ_eq_add_one] at eq h
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  simp only [last,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true] at chk
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,f⟩,d⟩ := chk.resolve_left hle.not_ge
  by_cases simple : i = 1
  · subst i
    simp [weight,mul_add] at eq
    have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rcases hx with rfl|rfl|rfl|rfl
    · exact a hr
    · exact b hr
    · exact c hr
    · exact f hr
  have pos : 0 < M-T := by omega
  have lo : T/(M-T) < u := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [mul_comm]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [show 2+j = j+2 by omega] at eq
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (u^(j+1)))
    rw [mul_assoc (M-T),mul_comm u,← pow_succ,Nat.sub_mul]
    rw [weight,weight,mul_add,mul_add] at eq
    rw [show j+1+1 = j+2 by omega] at *
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  have ub : u ≤ T/(M-T)+1 := by
    have h : M*(u-1) ≤ T*u := by
      apply le_of_mul_le_mul_right _ (pow_pos hu i)
      rw [mul_right_comm M,mul_assoc T]
      exact (Nat.mul_le_mul_right _ (show M*u^i ≤ T*weight u i by omega)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (single_ratio hu (le_refl u)))
    have hh' : (M-T)*(u-1) ≤ T := by
      rw [Nat.sub_mul,Nat.mul_sub T,mul_one]
      omega
    have h' := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact hh' : (u-1)*(M-T) ≤ T)
    omega
  have et : T/(M-T)+1 = u := by omega
  rw [et] at d
  have sz := (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hu (by omega : 2 ≤ i))).trans_lt size
  have mem : i ∈ List.range' 2 6 := by simp; omega
  obtain ⟨⟨⟨a',b'⟩,c'⟩,f'⟩ := d.resolve_left sz.not_ge i mem
  rcases hx with rfl|rfl|rfl|rfl
  · exact a' eq
  · exact b' eq
  · exact c' eq
  · exact f' eq

private def viable (T : ℕ) : Bool := T%3 != 0 && T%5 != 0 && T%17 != 0

private lemma viable_of_dvd {T W M x : ℕ} (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22)
    (eq : W = M+x) (m3 : 3 ∣ M) (m5 : 5 ∣ M) (m17 : 17 ∣ M)
    (div : T ∣ W) : viable T = true := by
  simp only [viable,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro h <;> have := dvd_trans (Nat.dvd_of_mod_eq_zero h) div <;> omega

private def powers (p : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 1 7).filter fun i => viable (weight p i)).map fun i => (p,i)

private def pairs (hi : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 41 (hi-41)).filter (fun p => decide (Nat.Prime p))).flatMap powers

private lemma member {p i cap : ℕ} (pp : p.Prime) (lo : 41 ≤ p) (hi : p < cap)
    (ip : 0 < i) (iu : i ≤ 7) (h : viable (weight p i) = true) : (p,i) ∈ pairs cap := by
  exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨by simp; omega,
    decide_eq_true pp⟩,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp; omega,h⟩,rfl⟩⟩

private def useful (T M : ℕ) : Bool := 22 % Nat.gcd T M == 0 || 7 % Nat.gcd T M == 0

private def residues : List ℕ :=
  [1,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
    103,107,109,113,121,127,131,137,139,143,149,151,157,163,167,169,173,179,181,187,191,193,197,199,209]

private def simple : List ℕ :=
  [1,13,31,37,43,61,67,73,97,103,121,127,151,157,163,181,187,193]

private def allowed (k v T M p : ℕ) : Bool :=
  decide (v+2 ≤ p) && decide (M*p^(k+2) < 2*10^21) &&
    decide (M*(p-1)^(k+2) < T*p^(k+2)) && p.gcd (Nat.factorial 36) == 1

private def visit (b k v T M : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  if k = 2 then
    (pairs 63).all fun (p,i) => f p i
  else
    !useful T M ||
    let cap := min ((k+2)*M/(M-T)) (Nat.sqrt (2*10^21/M))
    let lo := max (v+2) (T/(M-T)+1)
    decide (2*10^21 ≤ M*lo^(k+2)) ||
    let off := lo / 210
    (List.range' off (cap/210+1-off)).all fun block =>
      let rs := if 2*10^21 ≤ M*(210*block)^2*(210*block)^(k+1) then simple else residues
      rs.all fun r =>
        let p := 210*block+r
        (k == 1 && p/10%80 != b%80) || !allowed k v T M p ||
        if 2*10^21 ≤ M*p^2*p^(k+1) then !viable (weight p 1) || f p 1
        else (powers p).all fun (_,i) => decide (2*10^21 ≤ M*p^i*p^(k+1)) || f p i

private def walk (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (2*10^21 ≤ M*(v+2)) || !viable T || last T M
  | k+1, v, T, M =>
    !viable T || decide (T*(v+2)^(k+2) ≤ M*(v+1)^(k+2)) || decide (2*10^21 ≤ M*(v+2)^(k+2)) ||
      visit b k v T M fun p i => decide (p < v+2) || walk b k p (T*weight p i) (M*p^i)

private def heads := ((List.range' 37 1).filter (fun p => decide (Nat.Prime p))).flatMap powers

private def verify (b : ℕ) : Bool :=
  (List.range' 2 14).all fun e => (List.range' 2 1).all fun i =>
    let T := 13*weight 5 e*weight 17 i
    let M := 18*5^e*17^i
    !viable T || heads.all fun (q,j) =>
      walk b 3 q (T*weight q j) (M*q^j)

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 8000 in
private theorem checked (b : ℕ) (h : b < 80) : verify b = true := by
  have block0 : verify 0 = true := by decide +kernel
  have block1 : verify 1 = true := by decide +kernel
  have block2 : verify 2 = true := by decide +kernel
  have block3 : verify 3 = true := by decide +kernel
  have block4 : verify 4 = true := by decide +kernel
  have block5 : verify 5 = true := by decide +kernel
  have block6 : verify 6 = true := by decide +kernel
  have block7 : verify 7 = true := by decide +kernel
  have block8 : verify 8 = true := by decide +kernel
  have block9 : verify 9 = true := by decide +kernel
  have block10 : verify 10 = true := by decide +kernel
  have block11 : verify 11 = true := by decide +kernel
  have block12 : verify 12 = true := by decide +kernel
  have block13 : verify 13 = true := by decide +kernel
  have block14 : verify 14 = true := by decide +kernel
  have block15 : verify 15 = true := by decide +kernel
  have block16 : verify 16 = true := by decide +kernel
  have block17 : verify 17 = true := by decide +kernel
  have block18 : verify 18 = true := by decide +kernel
  have block19 : verify 19 = true := by decide +kernel
  have block20 : verify 20 = true := by decide +kernel
  have block21 : verify 21 = true := by decide +kernel
  have block22 : verify 22 = true := by decide +kernel
  have block23 : verify 23 = true := by decide +kernel
  have block24 : verify 24 = true := by decide +kernel
  have block25 : verify 25 = true := by decide +kernel
  have block26 : verify 26 = true := by decide +kernel
  have block27 : verify 27 = true := by decide +kernel
  have block28 : verify 28 = true := by decide +kernel
  have block29 : verify 29 = true := by decide +kernel
  have block30 : verify 30 = true := by decide +kernel
  have block31 : verify 31 = true := by decide +kernel
  have block32 : verify 32 = true := by decide +kernel
  have block33 : verify 33 = true := by decide +kernel
  have block34 : verify 34 = true := by decide +kernel
  have block35 : verify 35 = true := by decide +kernel
  have block36 : verify 36 = true := by decide +kernel
  have block37 : verify 37 = true := by decide +kernel
  have block38 : verify 38 = true := by decide +kernel
  have block39 : verify 39 = true := by decide +kernel
  have block40 : verify 40 = true := by decide +kernel
  have block41 : verify 41 = true := by decide +kernel
  have block42 : verify 42 = true := by decide +kernel
  have block43 : verify 43 = true := by decide +kernel
  have block44 : verify 44 = true := by decide +kernel
  have block45 : verify 45 = true := by decide +kernel
  have block46 : verify 46 = true := by decide +kernel
  have block47 : verify 47 = true := by decide +kernel
  have block48 : verify 48 = true := by decide +kernel
  have block49 : verify 49 = true := by decide +kernel
  have block50 : verify 50 = true := by decide +kernel
  have block51 : verify 51 = true := by decide +kernel
  have block52 : verify 52 = true := by decide +kernel
  have block53 : verify 53 = true := by decide +kernel
  have block54 : verify 54 = true := by decide +kernel
  have block55 : verify 55 = true := by decide +kernel
  have block56 : verify 56 = true := by decide +kernel
  have block57 : verify 57 = true := by decide +kernel
  have block58 : verify 58 = true := by decide +kernel
  have block59 : verify 59 = true := by decide +kernel
  have block60 : verify 60 = true := by decide +kernel
  have block61 : verify 61 = true := by decide +kernel
  have block62 : verify 62 = true := by decide +kernel
  have block63 : verify 63 = true := by decide +kernel
  have block64 : verify 64 = true := by decide +kernel
  have block65 : verify 65 = true := by decide +kernel
  have block66 : verify 66 = true := by decide +kernel
  have block67 : verify 67 = true := by decide +kernel
  have block68 : verify 68 = true := by decide +kernel
  have block69 : verify 69 = true := by decide +kernel
  have block70 : verify 70 = true := by decide +kernel
  have block71 : verify 71 = true := by decide +kernel
  have block72 : verify 72 = true := by decide +kernel
  have block73 : verify 73 = true := by decide +kernel
  have block74 : verify 74 = true := by decide +kernel
  have block75 : verify 75 = true := by decide +kernel
  have block76 : verify 76 = true := by decide +kernel
  have block77 : verify 77 = true := by decide +kernel
  have block78 : verify 78 = true := by decide +kernel
  have block79 : verify 79 = true := by decide +kernel
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79

private lemma advance {b k v p i T M W N : ℕ} (h : walk b (k+1) v T M = true)
    (ok : viable T = true) (gap : v+2 ≤ p) (mem : ∀ f, visit b k v T M f = true → f p i = true)
    (ab : M*N < T*W) (sz : M*N < 2*10^21)
    (ratio : W*(v+1)^(k+2) ≤ (v+2)^(k+2)*N) (low : (v+2)^(k+2) ≤ N) :
    walk b k p (T*weight p i) (M*p^i) = true := by
  simp only [walk,ok,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at h
  have strict : M*(v+1)^(k+2) < T*(v+2)^(k+2) := by
    have h' := Nat.mul_lt_mul_of_pos_right ab (pow_pos (Nat.succ_pos v) (k+2))
    have g := (show M*N*(v+1)^(k+2) < T*((v+2)^(k+2)*N) by
      rw [mul_assoc T] at h'
      exact h'.trans_le (Nat.mul_le_mul_left _ ratio))
    rw [mul_right_comm M,← mul_assoc T] at g
    exact lt_of_mul_lt_mul_right g (Nat.zero_le N)
  have go := h.resolve_left (not_or_intro strict.not_ge ((Nat.mul_le_mul_left _ low).trans_lt sz).not_ge)
  simpa only [gap.not_gt,decide_false,Bool.false_or] using mem _ go

private lemma larger {p i : ℕ} (hi : 0 < i) : p^i < weight p i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [weight]
  exact Nat.lt_add_of_pos_left (positive p i)

private lemma estimate {k p M T : ℕ} (hk : k ≤ 1) (pos : 0 < p) (lt : T < M)
    (h : M*(p-1)^(k+2) < T*p^(k+2)) : p ≤ (k+2)*M/(M-T) := by
  have bin : p^(k+2) ≤ (p-1)^(k+2) + (k+2)*p^(k+1) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    interval_cases k <;> simp only [Nat.succ_sub_one,Nat.succ_eq_add_one] <;> ring_nf <;> omega
  have b := Nat.mul_le_mul_left M bin
  rw [mul_add,← mul_assoc M (k+2),mul_comm M (k+2)] at b
  apply (Nat.le_div_iff_mul_le (by omega : 0 < M-T)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos pos (k+1))
  rw [mul_comm p (M-T),mul_assoc,mul_comm p,← pow_succ,show k+1+1 = k+2 by omega,Nat.sub_mul]
  omega

set_option maxHeartbeats 1300000 in
private lemma wheel_member {b k T M s t m W N x : ℕ} (hk : k ≤ 1) (group : k = 1 → t/10%80 = b%80) (tp : t.Prime) (ht : 37 ≤ t)
    (st : s+2 ≤ t) (hm : 0 < m) (um : m ≤ 7)
    (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22) (hh : 22 < T)
    (lt : N < W) (floor : t^(k+1) ≤ N) (ratio : W*(t-1)^(k+1) ≤ t^(k+1)*N)
    (size : M*t^m*N < 2*10^21)
    (eq : T*weight t m*W = M*t^m*N+x) (ok : viable (weight t m) = true) :
    ∀ f, visit b k s T M f = true → f t m = true := by
  have strict : T*weight t m < M*t^m := by
    by_contra! bad
    have k' := Nat.mul_le_mul_left (T*weight t m) (show N+1 ≤ W from lt)
    have k'' := Nat.mul_le_mul_right N bad
    rw [mul_add,mul_one] at k'
    have h := Nat.le_mul_of_pos_right T (positive t m)
    omega
  have low : T < M := lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left T
    (larger (p := t) hm).le).trans_lt strict) (Nat.zero_le _)
  have lower : T/(M-T) < t := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M-T)).mpr
    rw [mul_comm]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [weight,mul_add] at strict
    have pre : t^j ≤ weight t j := by
      by_cases z : j = 0
      · subst j; exact le_rfl
      exact (larger (by omega)).le
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^j))
    rw [mul_assoc,mul_comm t,← pow_succ,Nat.sub_mul]
    exact Nat.lt_sub_of_add_lt ((Nat.add_le_add_right (Nat.mul_le_mul_left T pre) _).trans_lt strict)
  have a : M*(t-1)^(k+2) < T*t^(k+2) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^m*N))
    have ab : M*(t^m*N) < T*(weight t m*W) := by
      rw [← mul_assoc,← mul_assoc,eq];omega
    have c := Nat.mul_lt_mul_of_pos_right ab (pow_pos (by omega : 0 < t-1) (k+2) : 0 < (t-1)^(k+2))
    have d := Nat.mul_le_mul (single_ratio (i := m) tp.pos (le_refl t)) ratio
    rw [mul_right_comm M]
    refine c.trans_le ?_
    rw [mul_assoc T, mul_assoc T]
    apply Nat.mul_le_mul_left
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using d
  have bound := estimate hk tp.pos low a
  have cop := tp.coprime_iff_not_dvd.mpr (show ¬t ∣ 210 from by
    intro h
    have z := Nat.le_of_dvd (by decide : 0 < 210) h
    have cert : ∀ k : Fin 211, 37 ≤ k.val → k.val.Prime → ¬k.val ∣ 210 := by decide +kernel
    exact cert ⟨t,by omega⟩ ht tp h)
  have res : t%210 ∈ residues := by
    have cert : ∀ k : Fin 210, Nat.gcd k.val 210 = 1 → k.val ∈ residues := by decide +kernel
    apply cert ⟨t%210,Nat.mod_lt t (by decide)⟩
    change Nat.gcd (t%210) 210 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact cop
  have useful' : useful T M = true := by
    have a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left T M) (weight t m)) W
    have b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right T M) (t^m)) N
    rw [eq] at a
    have dx := (Nat.dvd_add_right b).mp a
    simp only [useful,Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (dvd_trans dx (by decide))
    · exact Or.inr dx
    · exact Or.inl (dvd_trans dx (by decide))
    · exact Or.inl dx
  have sz := (Nat.mul_le_mul_left (M*t^m) floor).trans_lt size
  have sh : M*t^(k+2) < 2*10^21 := by
    have h := (Nat.mul_le_mul_right (t^(k+1)) (Nat.mul_le_mul_left M (Nat.le_self_pow hm.ne' t))).trans_lt sz
    rwa [mul_assoc,mul_comm t,← pow_succ] at h
  have short : t ≤ (2*10^21/M).sqrt := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp.pos (by omega : 2 ≤ k+2))).trans sh.le
  have accept : allowed k s T M t = true := by
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨st,sh⟩,a⟩,(tp.coprime_factorial_of_lt (by omega : 36 < t)).gcd_eq_one⟩
  have ne : k ≠ 2 := by omega
  have off : max (s+2) (T/(M-T)+1) / 210 ≤ t/210 :=
    Nat.div_le_div_right (max_le st lower)
  have endpt := Nat.div_le_div_right (c := 210) (le_min bound short)
  have lop : M*(max (s+2) (T/(M-T)+1))^(k+2) < 2*10^21 :=
    (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (max_le st lower) (k+2))).trans_lt sh
  intro f h
  simp only [visit,ne,if_false,useful',lop.not_ge,decide_false,Bool.not_true,Bool.false_or,List.all_eq_true] at h
  have mem {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) : b ∈ List.range' a (c+1-a) := by
    simp; omega
  have rmem : t%210 ∈ (if 2*10^21 ≤ M*(210*(t/210))^2*(210*(t/210))^(k+1) then simple else residues) := by
    split
    next big =>
      have one : m = 1 := by
        by_contra bad
        have bl : 210*(t/210) ≤ t := by omega
        have left : (210*(t/210))^2 ≤ t^m :=
          (Nat.pow_le_pow_left bl 2).trans (Nat.pow_le_pow_right tp.pos (by omega))
        exact big.not_gt ((Nat.mul_le_mul (Nat.mul_le_mul_left M left)
          (Nat.pow_le_pow_left bl (k+1))).trans_lt sz)
      subst m
      simp only [viable,weight,zero_add,pow_one,Bool.and_eq_true,bne_iff_ne] at ok
      have cert : ∀ a : Fin 210, a.val ∈ residues → (1+a.val)%3 ≠ 0 → (1+a.val)%5 ≠ 0 → a.val ∈ simple := by decide +kernel
      have simplify {p : ℕ} (hp : p ∣ 210) : (1+t%210)%p = (1+t)%p := by
        rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hp,← Nat.add_mod]
      exact cert ⟨t%210,by omega⟩ res
        ((simplify (by decide : 3 ∣ 210)).trans_ne ok.1.1)
        ((simplify (by decide : 5 ∣ 210)).trans_ne ok.1.2)
    next => exact res
  have z := h (t/210) (mem off endpt) (t%210) rmem
  rw [show 210*(t/210)+t%210 = t by omega,accept] at z
  have dead : (k == 1 && t/10%80 != b%80) = false := by
    by_cases he : k = 1
    · simp [he,group he]
    · simp [he]
  simp only [dead,Bool.not_true,Bool.false_or] at z
  split at z
  next big =>
    have one : m = 1 := by
      by_contra bad
      exact big.not_gt ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M
        (Nat.pow_le_pow_right tp.pos (by omega : 2 ≤ m)))).trans_lt sz)
    subst m
    simpa only [ok,Bool.not_true,Bool.false_or] using z
  next =>
    rw [List.all_eq_true] at z
    have el := z (t,m) (List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨by simp;omega,ok⟩,rfl⟩)
    simpa only [sz.not_ge,decide_false,Bool.false_or] using el

set_option maxHeartbeats 3600000 in
private lemma exceptions {e p q r s t u i j k l m o : ℕ} {x : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hq : 37 ≤ q) (hr : 41 ≤ r) (hs : 43 ≤ s) (ht : 45 ≤ t)
    (pclass : p = 17) (qs : q ≤ 37) (small : r < 63) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (ue : e ≤ 15) (ui : i = 2) (uj : j ≤ 7) (uk : k ≤ 7) (ul : l ≤ 7) (um : m ≤ 7) (uo : o ≤ 7)
    (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22)
    (size : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 2*10^21)
    (eq : 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o = 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o+x) : False := by
  obtain ⟨m3,m5,m17⟩ := div_data (q := q) (r := r) (s := s) (t := t) (u := u) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) he pclass hi
  have good : ∀ T, T ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o → viable T = true := fun _ => viable_of_dvd hx eq m3 m5 m17
  have memq : (q,j) ∈ heads := by
    have v : viable (weight q j) = true := by
      apply good
      iterate 4 apply dvd_mul_of_dvd_left
      exact Nat.dvd_mul_left _ _
    exact List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr ⟨by simp; omega,
      decide_eq_true qp⟩,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨by simp; omega,v⟩,rfl⟩⟩
  have memr : (r,k) ∈ pairs 63 := by
    apply member rp (by omega) (by omega) hk uk (good _ ?_)
    iterate 3 apply dvd_mul_of_dvd_left
    exact Nat.dvd_mul_left _ _
  have hh3 : 22 < 13*weight 5 e*weight p i*weight q j*weight r k := by
    have h5 : 22 < 13*weight 5 e := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
      have h := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 1 ≤ z+1)
      rw [Nat.succ_eq_add_one,weight]; omega
    apply h5.trans_le
    iterate 3 apply le_trans _ (Nat.le_mul_of_pos_right _ (positive _ _))
    exact le_rfl
  have hh0 := hh3.trans_le (Nat.le_mul_of_pos_right _ (positive s l))
  have mems : ∀ f, visit (s/10%80) 1 r (13*weight 5 e*weight p i*weight q j*weight r k) (18*5^e*p^i*q^j*r^k) f = true → f s l = true := by
    refine wheel_member (W := weight t m*weight u o) (N := t^m*u^o) (by decide) (by intro; omega) sp (by omega) rs hl ul hx hh3 ?_ ?_ ?_ ?_ ?_ (good _ ?_)
    · exact Nat.mul_lt_mul_of_lt_of_lt (larger hm) (larger ho)
    · rw [pow_two]
      exact Nat.mul_le_mul ((by omega : s ≤ t).trans (Nat.le_self_pow hm.ne' t))
        ((by omega : s ≤ u).trans (Nat.le_self_pow ho.ne' u))
    · have h := Nat.mul_le_mul (single_ratio (i := m) tp.pos (by omega : s ≤ t))
        (single_ratio (i := o) (by omega : 0 < u) (by omega : s ≤ u))
      simpa only [show 1+1 = (2:ℕ) by decide,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
    · simp only [← mul_assoc]; exact size
    · simp only [← mul_assoc]; exact eq
    · iterate 2 apply dvd_mul_of_dvd_left
      exact Nat.dvd_mul_left _ _
  have memt : ∀ f, visit (s/10%80) 0 s (13*weight 5 e*weight p i*weight q j*weight r k*weight s l) (18*5^e*p^i*q^j*r^k*s^l) f = true → f t m = true := by
    refine wheel_member (by decide) (by omega) tp (by omega) st hm um hx hh0 (larger ho) ?_ ?_ size eq (good _ ?_)
    · rw [pow_one]; exact (by omega : t ≤ u).trans (Nat.le_self_pow ho.ne' u)
    · rw [pow_one,pow_one]; exact single_ratio (by omega) (by omega)
    · exact dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have row2 : walk (s/10%80) 3 q (13*weight 5 e*weight p i*weight q j) (18*5^e*p^i*q^j) = true := by
    have alive : viable (13*weight 5 e*weight p i) = true := by
      apply good
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    rw [pclass] at alive ⊢
    let b := s/10%80
    have row := checked b (by unfold b; omega)
    simp only [verify,List.all_eq_true] at row
    have test := row e (by simp;omega) i (by simp;omega)
    simp only [alive,Bool.not_true,Bool.false_or,List.all_eq_true] at test
    exact test (q,j) memq
  have row3 : walk (s/10%80) 2 r (13*weight 5 e*weight p i*weight q j*weight r k) (18*5^e*p^i*q^j*r^k) = true := by
    have ab : (18*5^e*p^i*q^j)*(r^k*s^l*t^m*u^o) < (13*weight 5 e*weight p i*weight q j)*(weight r k*weight s l*weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (18*5^e*p^i*q^j)*(r^k*s^l*t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row2 (good _ ?_) qr ?_ ab sz ?_ ?_
    · iterate 4 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · intro f hf
      simp only [visit,if_true,List.all_eq_true] at hf
      exact hf (r,k) memr
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := k) rp.pos (by omega : q+2 ≤ r))) (single_ratio (i := l) sp.pos (by omega : q+2 ≤ s))) (single_ratio (i := m) tp.pos (by omega : q+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : q+2 ≤ u))
      simpa only [show q+2-1 = q+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show q+2 ≤ r by omega).trans (Nat.le_self_pow (by omega : k ≠ 0) r))) ((show q+2 ≤ s by omega).trans (Nat.le_self_pow (by omega : l ≠ 0) s))) ((show q+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show q+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have row4 : walk (s/10%80) 1 s (13*weight 5 e*weight p i*weight q j*weight r k*weight s l) (18*5^e*p^i*q^j*r^k*s^l) = true := by
    have ab : (18*5^e*p^i*q^j*r^k)*(s^l*t^m*u^o) < (13*weight 5 e*weight p i*weight q j*weight r k)*(weight s l*weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (18*5^e*p^i*q^j*r^k)*(s^l*t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row3 (good _ ?_) rs mems ab sz ?_ ?_
    · iterate 3 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := l) sp.pos (by omega : r+2 ≤ s))) (single_ratio (i := m) tp.pos (by omega : r+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : r+2 ≤ u))
      simpa only [show r+2-1 = r+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show r+2 ≤ s by omega).trans (Nat.le_self_pow (by omega : l ≠ 0) s))) ((show r+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show r+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have row5 : walk (s/10%80) 0 t (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) (18*5^e*p^i*q^j*r^k*s^l*t^m) = true := by
    have ab : (18*5^e*p^i*q^j*r^k*s^l)*(t^m*u^o) < (13*weight 5 e*weight p i*weight q j*weight r k*weight s l)*(weight t m*weight u o) := by
      simp only [← mul_assoc]
      rw [eq]
      exact Nat.lt_add_of_pos_right (by omega)
    have sz : (18*5^e*p^i*q^j*r^k*s^l)*(t^m*u^o) < 2*10^21 := by
      simp only [← mul_assoc]; exact size
    refine advance row4 (good _ ?_) st memt ab sz ?_ ?_
    · iterate 2 apply dvd_mul_of_dvd_left
      exact dvd_refl _
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (show 1*1 ≤ 1*1 from le_rfl) (single_ratio (i := m) tp.pos (by omega : s+2 ≤ t))) (single_ratio (i := o) (by omega : 0 < u) (by omega : s+2 ≤ u))
      simpa only [show s+2-1 = s+1 by omega,pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
    · have h := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1) ((show s+2 ≤ t by omega).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((show s+2 ≤ u by omega).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
      simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have hh := hh0.trans_le (Nat.le_mul_of_pos_right _ (positive t m))
  have ok : viable (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) = true := good _ (Nat.dvd_mul_right _ _)
  have sz : 18*5^e*p^i*q^j*r^k*s^l*t^m*(t+2) < 2*10^21 :=
    (Nat.mul_le_mul_left _ (tu.trans (Nat.le_self_pow (by omega : o ≠ 0) u))).trans_lt size
  simp only [walk,ok,sz.not_ge,decide_false,Bool.false_or,Bool.not_true] at row5
  exact terminal hx hh (by omega : 0 < u) ho uo size eq row5

private lemma weird_excess {n : ℕ} (hw : n.Weird) : ∃ x, 0 < x ∧ sigma 1 n = 2*n+x := by
  have h := hw.1
  unfold Nat.Abundant at h
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact ⟨(∑ j ∈ n.properDivisors, j)-n,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma close {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (pc : p = 13 ∨ p = 17)
    (h23 : ¬(p = 17 ∧ q = 23)) (h29 : ¬(2 ≤ e ∧ p = 17 ∧ q = 29))
    (h4 : ¬(2 ≤ e ∧ p = 17 ∧ 4 ≤ i ∧ 31 ≤ q)) (h31 : ¬(2 ≤ e ∧ p = 17 ∧ i = 2 ∧ q = 31))
    (h39 : ¬(2 ≤ e ∧ p = 17 ∧ i = 2 ∧ 39 ≤ q)) (h37 : ¬(2 ≤ e ∧ p = 17 ∧ i = 2 ∧ q = 37 ∧ 63 ≤ r))
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have h13 : 13 ≤ p := by omega
  have hq : 17 ≤ q := by
    by_contra! h
    have test : ∀ a : Fin 17, 15 ≤ a.val → ¬a.val.Prime := by decide
    exact test ⟨q,h⟩ (by change 15 ≤ q; omega) qp
  have extra (cp : p = 17) (ge : 2 ≤ e) (gi : 2 ≤ i) : 31 ≤ q := by
    have d := strict pp qp rp sp tp up hp pq qr rs st tu ho prim ge gi hj (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    rw [cp] at d
    simp only [weight_zero,pow_zero,mul_one,first_weight q,pow_one] at d
    change 123721*(q+1) < 130050*q at d
    by_contra! z
    have tab : ∀ a : Fin 31, a.val.Prime → 20 ≤ a.val → a.val = 23 ∨ a.val = 29 := by decide +kernel
    have eq : q = 23 ∨ q = 29 := tab ⟨q,z⟩ qp (by change 20 ≤ q; omega)
    omega
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig := sigma_calc (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  simp only [← mul_assoc,show 2*9 = 18 by decide] at eq'
  have ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by omega
  have bound : sigma 1 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) * 3 ≤ 8*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
    rw [sig]; exact upper h13 hq (by omega) (by omega) (by omega) (by omega)
  have miss : ¬ Rep (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq bound
    exact contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  have h6 (ee : e = 1) : 6 ∣ x := by
    have a : 6 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
      iterate 7 apply dvd_mul_of_dvd_left
      decide
    have b : 6 ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
      iterate 6 apply dvd_mul_of_dvd_left
      rw [ee]; decide
    rw [eq'] at b
    exact (Nat.dvd_add_right a).mp b
  obtain ⟨ge,ex⟩ := cover pp qp rp sp tp up hp pq qr rs st tu he hi hj hk hl hm ho pc (fun a b c => (by omega : 29 ≤ 31).trans (extra a b c)) hq
    ab size prim x (by omega) h6 miss
  have cp : p = 17 := by
    rcases pc with pc|pc
    · have a : 13 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
        iterate 5 apply dvd_mul_of_dvd_left
        rw [pc]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _
      have b : 13 ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
        iterate 7 apply dvd_mul_of_dvd_left
        exact dvd_refl _
      rw [eq'] at b
      have k := (Nat.dvd_add_right a).mp b
      omega
    exact pc
  have alt : ¬(i = 1 ∨ i = 3) := by
    intro hi'
    have a : 3 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
      iterate 7 apply dvd_mul_of_dvd_left
      decide
    have b : 3 ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
      iterate 5 apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      rw [cp]
      rcases hi' with h|h <;> rw [h] <;> decide
    rw [eq'] at b
    have k := (Nat.dvd_add_right a).mp b
    omega
  have lo := extra cp ge (by omega)
  have ii : i = 2 := by omega
  have cq : q = 37 := by
    have z : q < 39 := by omega
    have tab : ∀ a : Fin 39, a.val.Prime → 32 ≤ a.val → a.val = 37 := by decide +kernel
    exact tab ⟨q,z⟩ qp (by change 32 ≤ q; omega)
  have hr : 41 ≤ r := by
    by_contra! h
    have test : ∀ a : Fin 41, 39 ≤ a.val → ¬a.val.Prime := by decide +kernel
    exact test ⟨r,h⟩ (by change 39 ≤ r; omega) rp
  have hr' : r < 63 := by omega
  obtain ⟨ue,uj,uk,ul,um,uo⟩ := bounds cp.ge cq.ge hr (by omega) (by omega) (by omega)
    ge ii.ge hj hk hl hm ho size
  exact exceptions (x := x) qp rp sp tp cq.ge hr (by omega) (by omega) cp cq.le hr' qr rs st tu ge hi hj hk hl hm ho
    ue ii uj uk ul um uo (by omega) (by simpa only [← mul_assoc,show 2*9 = 18 by decide] using Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)) eq'

end EightSq

open EightSq

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3.H1 := by
  intro ⟨c11,c19,c23,c29,c4,c31,c39,c37⟩ n size odd ab prim h3 card h5 h7 e3
  by_contra contra
  obtain ⟨p,q,r,s,t,u,e,i,j,k,l,m,o,pp,qp,rp,sp,tp,up,hp,pq,qr,rs,st,tu,he,hi,hj,hk,hl,hm,ho,shape⟩ :=
    sorted odd h3 card h5 h7 e3
  have ordered : (∀ x ∈ ([(3,2),(5,e),(p,i),(q,j),(r,k),(s,l),(t,m),(u,o)] : List (ℕ × ℕ)), x.1.Prime) ∧
      ([(3,2),(5,e),(p,i),(q,j),(r,k),(s,l),(t,m),(u,o)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · exact ⟨Nat.prime_three,by decide,pp,qp,rp,sp,tp,up⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ h => h.elim,List.Pairwise.nil⟩ <;> omega
  have tail : ∀ p : ℕ, p.Prime → 11 ≤ p → Odd p :=
    fun p hp lo => Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hw : n.Weird := ⟨ab,contra⟩
  by_cases h11 : p = 11
  · refine c11 [(3,2),(5,e),(p,i)] [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,he,by simp⟩
        (.cons ⟨pp,by change 11 = p; omega,hi,by simp⟩ .nil))
    · simp only [List.foldr]
      exact ⟨by omega,by omega,qp,tail _ qp (by omega),hj,
        qr,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,
        st,by omega,tp,tail _ tp (by omega),hm,
        tu,by omega,up,tail _ up (by omega),ho,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  by_cases h19 : 19 ≤ p
  · refine c19 [(3,2),(5,e)] [(p,i),(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,he,by simp⟩ .nil)
    · simp only [List.foldr]
      exact ⟨by omega,by omega,pp,tail _ pp (by omega),hi,
        pq,by omega,qp,tail _ qp (by omega),hj,
        qr,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,
        st,by omega,tp,tail _ tp (by omega),hm,
        tu,by omega,up,tail _ up (by omega),ho,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  by_cases h23 : p = 17 ∧ q = 23
  · refine c23 [(3,2),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,he,by simp⟩
        (.cons ⟨pp,by change 17 = p; omega,hi,by simp⟩
        (.cons ⟨qp,by change 23 = q; omega,hj,by simp⟩ .nil)))
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,
        st,by omega,tp,tail _ tp (by omega),hm,
        tu,by omega,up,tail _ up (by omega),ho,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  by_cases h29 : 2 ≤ e ∧ p = 17 ∧ q = 29
  · refine c29 [(3,2),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,by change 2 ≤ e; omega,by simp⟩
        (.cons ⟨pp,by change 17 = p; omega,hi,by simp⟩
        (.cons ⟨qp,by change 29 = q; omega,hj,by simp⟩ .nil)))
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,
        st,by omega,tp,tail _ tp (by omega),hm,
        tu,by omega,up,tail _ up (by omega),ho,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  by_cases h4 : 2 ≤ e ∧ p = 17 ∧ 4 ≤ i ∧ 31 ≤ q
  · refine c4 [(3,2),(5,e),(p,i)] [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,by change 2 ≤ e; omega,by simp⟩
        (.cons ⟨pp,by change 17 = p; omega,by change 4 ≤ i; omega,by simp⟩ .nil))
    · simp only [List.foldr]
      exact ⟨by omega,by omega,qp,tail _ qp (by omega),hj,
        qr,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,
        st,by omega,tp,tail _ tp (by omega),hm,
        tu,by omega,up,tail _ up (by omega),ho,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  by_cases h31 : 2 ≤ e ∧ p = 17 ∧ i = 2 ∧ q = 31
  · refine c31 [(3,2),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,by change 2 ≤ e; omega,by simp⟩
        (.cons ⟨pp,by change 17 = p; omega,by change 2 ≤ i; omega,fun _ => by change 2 = i; omega⟩
        (.cons ⟨qp,by change 31 = q; omega,hj,by simp⟩ .nil)))
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,
        st,by omega,tp,tail _ tp (by omega),hm,
        tu,by omega,up,tail _ up (by omega),ho,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  by_cases h39 : 2 ≤ e ∧ p = 17 ∧ i = 2 ∧ 39 ≤ q
  · refine c39 [(3,2),(5,e),(p,i)] [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,by change 2 ≤ e; omega,by simp⟩
        (.cons ⟨pp,by change 17 = p; omega,by change 2 ≤ i; omega,fun _ => by change 2 = i; omega⟩ .nil))
    · simp only [List.foldr]
      exact ⟨by omega,by omega,qp,tail _ qp (by omega),hj,
        qr,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,
        st,by omega,tp,tail _ tp (by omega),hm,
        tu,by omega,up,tail _ up (by omega),ho,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  by_cases h37 : 2 ≤ e ∧ p = 17 ∧ i = 2 ∧ q = 37 ∧ 63 ≤ r
  · refine c37 [(3,2),(5,e),(p,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,by change 2 ≤ e; omega,by simp⟩
        (.cons ⟨pp,by change 17 = p; omega,by change 2 ≤ i; omega,fun _ => by change 2 = i; omega⟩
        (.cons ⟨qp,by change 37 = q; omega,hj,by simp⟩ .nil)))
    · simp only [List.foldr]
      exact ⟨by omega,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,
        st,by omega,tp,tail _ tp (by omega),hm,
        tu,by omega,up,tail _ up (by omega),ho,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  have pc : p = 13 ∨ p = 17 := by
    have test : ∀ x : Fin 19, x.val.Prime → 11 ≤ x.val → x.val ≠ 11 → x.val = 13 ∨ x.val = 17 := by decide +kernel
    exact test ⟨p,by omega⟩ pp hp h11
  rw [shape] at size hw prim
  exact close pp qp rp sp tp up hp pq qr rs st tu he hi hj hk hl hm ho pc h23 h29 h4 h31 h39 h37 size hw prim
