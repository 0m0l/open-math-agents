import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- For 3^9·5·29 we lift multiples of three through prime powers by base-p digits.
For larger exponents on 5 we instead lift the interval starting at 23 for the
base 3^9·5²·29. Deficiency of n/3 bounds the excess, and four-term AM-GM on
the reciprocals bounds the available extra powers. The two exceptional even
excesses, 2 and 22, force 29² and even exponent on 5. A second application of
AM-GM rules out repeated tail primes. A filtered search on the first four
of the five remaining primes then tests the last linear equation by remainders. -/
namespace Tail29
open Finset ArithmeticFunction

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

private def initial : List ℕ := [1,3,5,9,15,25,27,29]

private def Window (b u : ℕ) : Prop := ∀ t, 23 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 14270175 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 29 90 := by
  have cert : ∀ t : Fin 91, 23 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 14270175 ∧ i ≤ 29 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 14270175 ∧ 11000000 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 14270175 ∧ d + 22 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 14270174 11000000 := by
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

private lemma initial_span : Window 14270174 11000000 :=
  extend (ds := [45,75,81,87,135,145,225,243,261,405,435,675,
   725,729,783,1215,1305,2025,2175,2187,2349,3645,3915,6075,
   6525,6561,7047,10935,11745,18225,19575,19683,21141,32805,35235,54675,
   58725,63423,98415,105705,164025,176175,190269,317115,492075,528525,570807,951345,
   1585575,2854035,4756725]) start (by decide)

private lemma low : Span (Rep 14270175) 23 11000000 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma small {x : ℕ} (hx : x < 23) (even : 2 ∣ x)
    (h2 : x ≠ 2) (h22 : x ≠ 22) : Rep 14270175 x := by
  have check : ∀ t : Fin 23, 2 ∣ t.val → t.val ≠ 2 → t.val ≠ 22 →
      reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 14270175 := by decide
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

private def Profile (B S : ℕ) : Prop :=
  (B = 14270175 ∧ S = 27457320) ∨
  (B = 413835075 ∧ S = 797177524) ∨
  (B = 10345876875 ∧ S = 20083730524)

private lemma normal {B S : ℕ} (h : Profile B S) : sigma 1 B = S := by
  have a : sigma 1 (3^9) = 29524 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have b : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide +kernel
  have c : sigma 1 (5^4) = 781 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide +kernel
  have d : sigma 1 29 = 30 := by decide +kernel
  have f : sigma 1 (29^2) = 871 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
    decide +kernel
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sigma_mul (sigma_mul (F := 492075) (S := 915244) a b (by decide) rfl rfl) d (by decide) rfl rfl
  · exact sigma_mul (sigma_mul (F := 492075) (S := 915244) a b (by decide) rfl rfl) f (by decide) rfl rfl
  · exact sigma_mul (sigma_mul (F := 12301875) (S := 23058244) a c (by decide) rfl rfl) f (by decide) rfl rfl

private lemma prime_free {p B S : ℕ} (pp : p.Prime) (hp : 31 ≤ p) (h : Profile B S) : ¬ p ∣ B := by
  have aux {a b : ℕ} : ¬ p ∣ 3^9*5^a*29^b := by
    simp only [pp.dvd_mul,not_or]
    exact ⟨⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h),
      fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (pp.dvd_of_dvd_pow h)⟩,
      fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 29) (by omega) (pp.dvd_of_dvd_pow h)⟩
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact aux (a := 2) (b := 1)
  · exact aux (a := 2) (b := 2)
  · exact aux (a := 4) (b := 2)

private lemma step {a p V W D E : ℕ} (h : W*D ≤ E*V) (ha : a ≤ p) :
    W*(p+1)*(D*a) ≤ E*(a+1)*(V*p) := by
  have H : (p+1)*a ≤ (a+1)*p := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm p]
    simpa only [one_mul] using Nat.add_le_add_left ha (a*p)
  rw [mul_mul_mul_comm W, mul_mul_mul_comm E]
  exact Nat.mul_le_mul h H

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
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (profile : Profile B S) (coef : (2*B-S)*L ≤ 4*S)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient) (div : B*p*q*r*s*t ∣ n) :
    L^5 ≤ p*q*r*s*t := by
  have fp : ¬ p ∣ B :=
    prime_free pp (by omega) profile
  have fq : ¬ q ∣ B*p :=
    fresh qp (prime_free qp (by omega) profile) pp.pos (by omega)
  have fr : ¬ r ∣ B*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have bpos : 0 < B := by unfold Profile at profile; omega
  have h := proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bpos) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) tp.one_lt div
  rw [append_prime sp fs,
    append_prime rp fr,
    append_prime qp fq,
    append_prime pp fp,normal profile] at h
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

private lemma total_sigma {p q r s t B S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (profile : Profile B S) : sigma 1 (B*p*q*r*s*t) = S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
  have fp : ¬ p ∣ B :=
    prime_free pp (by omega) profile
  have fq : ¬ q ∣ B*p :=
    fresh qp (prime_free qp (by omega) profile) pp.pos (by omega)
  have fr : ¬ r ∣ B*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ B*p*q*r*s :=
    fresh tp (fresh tp (fresh tp (fresh tp (prime_free tp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  rw [append_prime tp ft,
    append_prime sp fs,
    append_prime rp fr,
    append_prime qp fq,
    append_prime pp fp,normal profile]

private def allowed (a : ℕ) : Bool :=
  a.gcd (Nat.factorial 30) == 1 && (a+1)%3 != 0 && (a+1)%5 != 0 && (a+1)%29 != 0

private def primes : List ℕ :=
  [31,37,43,61,67,73,97,103,127,151,157,163,181,193,211,223,241,
   271,277,283,307,313,331,337,367,373,397,421,433,457,487,523,541,547,
   571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,823,853,
   877,883,907,937,961,967,991,997,1021,1033,1051,1063,1087,1093,1117,1123,1147,
   1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,1327,1381]

private def more : List ℕ :=
  [1423,1447,1453,1471,1483,1531,1543,1567,1591,1597,1621,1627,1657,1663,1693,1723,1741,
   1747,1753,1777,1783,1801,1831,1861,1867,1873,1891,1927,1933,1951,1987,1993,2011,2017,
   2053,2077,2083,2113,2131,2137,2143,2161,2173,2221,2251,2257,2263,2281,2287,2293,2311,
   2341,2347,2371,2383,2437,2467,2473,2491,2503,2521,2557,2593,2617,2623,2647,2671,2677,
   2683,2701,2707,2713,2731,2767,2773,2791,2797,2803,2833,2851,2857,2881,2887,2911,2917,
   2923,2953,2971,3001,3007,3037,3061,3067,3121,3127,3163,3181,3187,3193,3217,3253,3271,
   3301,3307,3313,3331,3337,3343,3361,3373,3391,3397,3403,3433,3457,3463,3481,3511,3517,
   3541,3547,3571,3583,3607,3613,3631,3637,3643,3673,3691,3697,3721,3727,3733,3763,3793,
   3811,3823,3847,3853,3877,3901,3907,3931,3937,3967,4003,4021,4027,4033,4051,4057,4087,
   4093,4111,4141,4153,4171,4177,4183,4201,4231,4243,4261,4273,4297,4327,4357,4363,4387,
   4423,4441,4447,4453,4483,4507,4513,4561,4567,4591,4597,4603,4621,4633,4651,4657,4663,
   4681,4687,4717,4723,4747,4783,4801,4831,4861,4867,4891,4897,4903,4933,4951,4957,4993,
   5011,5023,5041,5053,5077,5101,5107,5113,5143,5167,5197,5227,5233,5251,5281,5293,5311,
   5323,5347,5353,5371,5407,5413,5431,5437,5443,5461,5503,5521,5527,5557,5563,5581,5587,
   5611,5617,5623,5641,5647,5653,5671,5701,5737,5743,5767,5791,5821,5827,5851,5881,5893,
   5917,5923,5953,5977,5983,6007,6037,6043,6067,6073,6091,6121,6133,6151,6157,6163,6211,
   6217,6241,6247,6271,6277,6283,6301,6313,6337,6343,6361,6367,6373,6397,6421,6427,6451,
   6481,6493,6541,6547,6571,6577,6607,6637,6661,6667,6673,6691,6697,6703,6733,6751,6763,
   6781,6793,6823,6841,6847,6871,6883,6907,6913,6943,6961,6967,6991,6997,7003,7027,7057,
   7081,7093,7141,7171,7177,7207,7213,7237,7243,7261,7297,7303,7321,7333,7351,7363,7387,
   7393,7411,7417,7471,7477,7507,7537,7561,7573,7591,7603,7621,7663,7681,7687,7717,7723,
   7741,7747,7753,7783,7807,7831,7867,7873,7897,7921,7927,7933,7951,7957,7963,7993,8011,
   8017,8023,8053,8077,8083,8101,8131,8137,8161,8167,8191,8221,8233,8251,8263,8287,8311,
   8317,8353,8377,8383,8401,8413,8431,8443,8461,8473,8521,8527,8557,8563,8581,8587,8611,
   8623,8647,8677,8707,8713,8731,8737,8761,8773,8791,8803,8821,8851,8863,8881,8887,8893,
   8917,8923,8941,8971,8977,9001,9007,9013,9043,9067,9073,9091]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private lemma prime_list : primes = (List.range' 31 (1400-31)).filter allowed := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 24000 in
private lemma more_list : more = (List.range' 1400 (9100-1400)).filter allowed := by
  decide +kernel

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) || (T%(M-T) != 2%(M-T) && T%(M-T) != 22%(M-T))

private def row (v T M : ℕ) (l : List ℕ) : Bool :=
  l.all fun s => decide (s ≤ v) || last (T*(s+1)) (M*s)

private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (M ≤ T) || decide (2*10^21*(M-T)^2 ≤ M*T^2) ||
    (row v T M primes && (decide (2*10^21 ≤ M*1400^2) || row v T M more))
  | k+1, v, T, M => primes.all fun p => decide (p ≤ v) ||
    decide (T*(p+1)^(k+3) ≤ M*p^(k+3)) || decide (2*10^21 ≤ M*p^(k+3)) ||
    walk k p (T*(p+1)) (M*p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 23000000 in
private lemma certificate₁ : walk 3 30 797177524 827670150 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 23000000 in
private lemma certificate₂ : walk 3 30 20083730524 20691753750 = true := by decide +kernel

private lemma candidate {x : ℕ} (xp : x.Prime) (lo : 31 ≤ x) (hi : x < 9100)
    (h3 : ¬ 3 ∣ x+1) (h5 : ¬ 5 ∣ x+1) (h29 : ¬ 29 ∣ x+1) :
    (x < 1400 → x ∈ primes) ∧ (1400 ≤ x → x ∈ more) := by
  have cop := (xp.coprime_factorial_of_lt (show 30 < x by omega)).gcd_eq_one
  have c₃ : (x+1)%3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have c₅ : (x+1)%5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
  have c₁₇ : (x+1)%29 ≠ 0 := fun h => h29 (Nat.dvd_of_mod_eq_zero h)
  have good : allowed x = true := by simp [allowed,cop,c₃,c₅,c₁₇]
  rw [prime_list,more_list,List.mem_filter,List.mem_filter]
  constructor
  · exact fun h => ⟨List.mem_range'.mpr ⟨x-31,by omega,by omega⟩,good⟩
  exact fun h => ⟨List.mem_range'.mpr ⟨x-1400,by omega,by omega⟩,good⟩

private lemma advance {k v p T M W V : ℕ} (h : walk (k+1) v T M = true)
    (ord : v < p) (mem : p ∈ primes) (ab : M*V < T*W) (size : M*V < 2*10^21)
    (ratio : W*p^(k+3) ≤ (p+1)^(k+3)*V) (low : p^(k+3) ≤ V) :
    walk k p (T*(p+1)) (M*p) = true := by
  have hi : M*p^(k+3) < T*(p+1)^(k+3) := by
    have pos : 0 < p^(k+3) := pow_pos (by omega) _
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le V)
    calc
      M*p^(k+3)*V = M*V*p^(k+3) := by ring
      _ < T*W*p^(k+3) := Nat.mul_lt_mul_of_pos_right ab pos
      _ ≤ T*(p+1)^(k+3)*V := by simpa only [mul_assoc] using Nat.mul_le_mul_left T ratio
  have lo : M*p^(k+3) < 2*10^21 := (Nat.mul_le_mul_left M low).trans_lt size
  rw [walk,List.all_eq_true] at h
  simpa only [Bool.or_eq_true,decide_eq_true_eq,ord.not_ge,hi.not_ge,lo.not_ge,false_or] using h p mem

private lemma terminal {T M s x : ℕ} (hx : x = 2 ∨ x = 22) (eq : T*(s+1) = M*s+x) (hd : T < M)
    (chk : last T M = true) : False := by
  have ht := Nat.mul_le_mul_right s hd.le
  have he : T = (M-T)*s+x := by rw [Nat.sub_mul]; rw [mul_add,mul_one] at eq; omega
  have hr : T%(M-T) = x%(M-T) := by
    conv_lhs => lhs; rw [he]
    rw [Nat.mul_add_mod_self_left]
  simp only [last,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at chk
  have both := chk.resolve_left hd.not_ge
  rcases hx with rfl|rfl
  · exact both.1 hr
  exact both.2 hr
private lemma terminal_row {T M s t x : ℕ} (hx : x = 2 ∨ x = 22) (eq : T*(s+1)*(t+1) = M*s*t+x)
    (hd : T*(s+1) < M*s) (size : M*s*t < 2*10^21) (st : s+2 ≤ t)
    (row_s : (s < 1400 → s ∈ primes) ∧ (1400 ≤ s → s ∈ more))
    {r : ℕ} (rs : r+2 ≤ s) (h : walk 0 r T M = true) : False := by
  have hm : T < M := by
    by_contra! bad
    exact hd.not_ge (Nat.mul_le_mul bad (Nat.le_succ s))
  have hsm : M*s^2 < 2*10^21 := by
    rw [sq,← mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega : s ≤ t)).trans_lt size
  have bad : M*T^2 < 2*10^21*(M-T)^2 := by
    have ht : T < (M-T)*s := by rw [Nat.sub_mul]; rw [mul_add,mul_one] at hd; omega
    calc
      _ ≤ M*((M-T)*s)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht.le _)
      _ = M*s^2*(M-T)^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hsm (pow_pos (by omega) _)
  simp only [walk,row,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    hm.not_ge,bad.not_ge,false_or] at h
  apply terminal hx eq hd
  by_cases small : s < 1400
  · exact (h.1 s (row_s.1 small)).resolve_left (by omega)
  have hi : M*1400^2 < 2*10^21 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 1400 ≤ s by omega) _)).trans_lt hsm
  exact (h.2.resolve_left hi.not_ge s (row_s.2 (by omega))).resolve_left (by omega)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 8000 in
private lemma avoid {p q r s t B S v x : ℕ} (hx : x = 2 ∨ x = 22) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (_tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hb : 413835075 ∣ B) (bpos : 0 < B) (vp : v < p) (cert : walk 3 v S (2*B) = true)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (size : 2*B*p*q*r*s*t < 2*10^21) (eq : S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) = 2*B*p*q*r*s*t+x) : False := by
  have ab : 2*B*p*q*r*s*t < S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by rw [eq]; omega
  have low := Nat.le_of_dvd bpos hb
  have rlim : r < 1400 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 31 ≤ p by omega)) (show 31 ≤ q by omega)) (show 1400 ≤ r by omega)) (show 1400 ≤ s by omega)) (show 1400 ≤ t by omega)
    exact (show ¬2*413835075*31*31*1400^3 < 2*10^21 by decide) (h.trans_lt size)
  have slim : s < 9100 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 31 ≤ p by omega)) (show 31 ≤ q by omega)) (show 31 ≤ r by omega)) (show 9100 ≤ s by omega)) (show 9100 ≤ t by omega)
    exact (show ¬2*413835075*31^3*9100^2 < 2*10^21 by decide) (h.trans_lt size)
  have h3 : ¬3 ∣ S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
    have d3 : 3 ∣ B := dvd_trans (by decide) hb
    rw [eq,Nat.dvd_add_right (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right d3 2)]
    rcases hx with rfl|rfl <;> decide
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at h3
  obtain ⟨⟨⟨⟨⟨_,p3⟩,q3⟩,r3⟩,s3⟩,_⟩ := h3
  have h5 : ¬5 ∣ S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
    have d5 : 5 ∣ B := dvd_trans (by decide) hb
    rw [eq,Nat.dvd_add_right (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right d5 2)]
    rcases hx with rfl|rfl <;> decide
  simp only [(show Nat.Prime 5 by decide).dvd_mul,not_or] at h5
  obtain ⟨⟨⟨⟨⟨_,p5⟩,q5⟩,r5⟩,s5⟩,_⟩ := h5
  have h29 : ¬29 ∣ S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
    have d29 : 29 ∣ B := dvd_trans (by decide) hb
    rw [eq,Nat.dvd_add_right (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right d29 2)]
    rcases hx with rfl|rfl <;> decide
  simp only [(show Nat.Prime 29 by decide).dvd_mul,not_or] at h29
  obtain ⟨⟨⟨⟨⟨_,p29⟩,q29⟩,r29⟩,s29⟩,_⟩ := h29
  have mp := candidate pp (by omega) (by omega) p3 p5 p29
  have mq := candidate qp (by omega) (by omega) q3 q5 q29
  have mr := candidate rp (by omega) (by omega) r3 r5 r29
  have ms := candidate sp (by omega) (by omega) s3 s5 s29
  have a1 : walk 2 p (S*(p+1)) (2*B*p) = true := by
    apply advance (v := v) (T := S) (M := 2*B)
      (V := p*q*r*s*t) (W := (p+1)*(q+1)*(r+1)*(s+1)*(t+1)) cert (by omega) (mp.1 (by omega))
    · simpa only [mul_assoc] using ab
    · simpa only [mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) (show p ≤ p by omega)
      have b2 := step b1 (show p ≤ q by omega)
      have b3 := step b2 (show p ≤ r by omega)
      have b4 := step b3 (show p ≤ s by omega)
      have b5 := step b4 (show p ≤ t by omega)
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 2+3 = 5 by decide] using b5
    · change p^5 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl p) (by omega : p ≤ q)) (by omega : p ≤ r)) (by omega : p ≤ s)) (by omega : p ≤ t)
  have a2 : walk 1 q (S*(p+1)*(q+1)) (2*B*p*q) = true := by
    apply advance (v := p) (T := S*(p+1)) (M := 2*B*p)
      (V := q*r*s*t) (W := (q+1)*(r+1)*(s+1)*(t+1)) a1 (by omega) (mq.1 (by omega))
    · simpa only [mul_assoc] using ab
    · simpa only [mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) (show q ≤ q by omega)
      have b2 := step b1 (show q ≤ r by omega)
      have b3 := step b2 (show q ≤ s by omega)
      have b4 := step b3 (show q ≤ t by omega)
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 1+3 = 4 by decide] using b4
    · change q^4 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl q) (by omega : q ≤ r)) (by omega : q ≤ s)) (by omega : q ≤ t)
  have a3 : walk 0 r (S*(p+1)*(q+1)*(r+1)) (2*B*p*q*r) = true := by
    apply advance (v := q) (T := S*(p+1)*(q+1)) (M := 2*B*p*q)
      (V := r*s*t) (W := (r+1)*(s+1)*(t+1)) a2 (by omega) (mr.1 (by omega))
    · simpa only [mul_assoc] using ab
    · simpa only [mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) (show r ≤ r by omega)
      have b2 := step b1 (show r ≤ s by omega)
      have b3 := step b2 (show r ≤ t by omega)
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 0+3 = 3 by decide] using b3
    · change r^3 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl r) (by omega : r ≤ s)) (by omega : r ≤ t)
  exact terminal_row hx eq hd size st ms rs a3

private lemma carry {n p v : ℕ} (h : Span (Rep n) 23 v ∧ 2000000000 ≤ v)
    (hp : 0 < p) (small : p < 80000000) (fresh : ¬ p ∣ n) :
    Span (Rep (n*p)) 23 (v*(p+1)) ∧ 2000000000 ≤ v*(p+1) := by
  exact ⟨lift h.1 hp fresh (by omega),h.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

private lemma represent {p q r s t n : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pos : 0 < n) (div : 14270175*p*q*r*s*t ∣ n) (size : n < 10^21)
    (hw : n.Weird) (even : 2 ∣ sigma 1 n) (avoid : sigma 1 n ≠ 2*n+2) (avoid₂ : sigma 1 n ≠ 2*n+22)
    (ub : sigma 1 n < 2*n+11000000*(p*q*r*s*t)) : False := by
  have sm := (Nat.le_of_dvd pos div).trans_lt size
  have cap : t < 80000000 := by
    by_contra! ht
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 14270175) (show 31 ≤ p by omega)) (show 31 ≤ q by omega)) (show 31 ≤ r by omega)) (show 31 ≤ s by omega)) (ht)
    exact (show ¬14270175*31^4*80000000 < 10^21 by decide) (h.trans_lt sm)
  have pcap : p < 4000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 14270175) (show 4000 ≤ p by omega)) (show 4000 ≤ q by omega)) (show 4000 ≤ r by omega)) (show 4000 ≤ s by omega)) (show 4000 ≤ t by omega)
    exact (show ¬14270175*4000^5 < 10^21 by decide) (h.trans_lt sm)
  have qcap : q < 10000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 14270175) (show 31 ≤ p by omega)) (show 10000 ≤ q by omega)) (show 10000 ≤ r by omega)) (show 10000 ≤ s by omega)) (show 10000 ≤ t by omega)
    exact (show ¬14270175*31*10000^4 < 10^21 by decide) (h.trans_lt sm)
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 n = 2*n+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]; omega
  have hx : x < 11000000*(p*q*r*s*t) := by omega
  have xlt : x < n := by
    apply hx.trans_le
    apply le_trans _ (Nat.le_of_dvd pos div)
    simpa only [mul_assoc] using Nat.mul_le_mul_right (p*q*r*s*t) (show 11000000 ≤ 14270175 by decide)
  apply contradict_weird hw pos he xlt
  apply enlarge _ div
  by_cases xs : x < 23
  · apply enlarge (small xs (by omega) (by omega) (by omega))
    repeat apply dvd_mul_of_dvd_left
    exact dvd_refl _
  have profile : Profile 14270175 27457320 := .inl ⟨rfl,rfl⟩
  have fp : ¬ p ∣ 14270175 :=
    prime_free pp (by omega) profile
  have fq : ¬ q ∣ 14270175*p :=
    fresh qp (prime_free qp (by omega) profile) pp.pos (by omega)
  have fr : ¬ r ∣ 14270175*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 14270175*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 14270175*p*q*r*s :=
    fresh tp (fresh tp (fresh tp (fresh tp (prime_free tp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have h₁ := lift low pp.pos fp (by omega)
  have h₂ : Span (Rep (14270175*p*q)) 23 (11000000*(p+1)*(q+1)) ∧ 2000000000 ≤ 11000000*(p+1)*(q+1) :=
    ⟨lift h₁ qp.pos fq (by omega), le_trans (show 2000000000 ≤ 11000000*32*32 by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))⟩
  have h₃ := carry h₂ rp.pos (by omega) fr
  have h₄ := carry h₃ sp.pos (by omega) fs
  have h₅ := carry h₄ tp.pos cap ft
  apply h₅.1 x (by omega)
  apply hx.le.trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 11000000) (Nat.le_succ p)) (Nat.le_succ q)) (Nat.le_succ r)) (Nat.le_succ s)) (Nat.le_succ t)

private lemma no_repeat {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    {n z : ℕ} (hn : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hz : p ≤ z) (dv : 413835075*p*q*r*s*t*z ∣ n) (size : n < 10^21) : False := by
  have prof : Profile 413835075 797177524 := .inr (.inl ⟨rfl,rfl⟩)
  have pos : 0 < 413835075*p*q*r*s*t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < 413835075 by decide) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)
  have hd := proper_bound hn prim pos (by omega : 1 < z) dv
  rw [total_sigma pp qp rp sp tp hp pq qr rs st prof] at hd
  have slim := (Nat.le_of_dvd hn dv).trans_lt size
  have bound := tail_volume (L := 104) pp qp rp sp tp hp pq qr rs st prof (by decide) hn prim
    ((Nat.dvd_mul_right _ z).trans dv)
  have hu : p < 200 := by
    by_contra! huge
    have small := Nat.mul_le_mul (Nat.mul_le_mul_left 413835075 bound) (show 200 ≤ z by omega)
    simp only [← mul_assoc] at small
    exact (show ¬413835075*104^5*200 < 10^21 by decide) (small.trans_lt slim)
  let M := 2*413835075*p
  let T := 797177524*(p+1)
  let L := (4*T)/(M-T)
  have checked : ∀ x : Fin 200, 31 ≤ x.val →
      10^21 ≤ 413835075*x.val*((4*(797177524*(x.val+1)))/(2*413835075*x.val-797177524*(x.val+1)))^4*x.val := by
    decide +kernel
  have big : 10^21 ≤ 413835075*p*L^4*p := checked ⟨p,hu⟩ hp
  have coef : (M-T)*L ≤ 4*T := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hd' : T*(q+1)*(r+1)*(s+1)*(t+1) < 2*(413835075*p)*q*r*s*t := by
    simpa only [T,mul_assoc] using hd
  have coef' : (2*(413835075*p)-T)*L ≤ 4*T := by simpa only [M,mul_assoc] using coef
  have tail := product_bound hd' coef' (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (qp.pos) (rp.pos)) (sp.pos)) (tp.pos))
  have big' := big.trans (Nat.mul_le_mul (Nat.mul_le_mul_left (413835075*p) tail) hz)
  simp only [← mul_assoc] at big'
  exact slim.not_ge big'

private lemma end_case {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    {B S x : ℕ} (prof : Profile B S) (dv : 413835075 ∣ B)
    (cert : walk 3 30 S (2*B) = true) (hx : x = 2 ∨ x = 22)
    (size : B*p*q*r*s*t < 10^21) (prim : ∀ d ∈ (B*p*q*r*s*t).properDivisors, d.Deficient)
    (he : sigma 1 (B*p*q*r*s*t) = 2*(B*p*q*r*s*t)+x) : False := by
  have bp : 0 < B := by unfold Profile at prof; omega
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bp) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)
  have hd := proper_bound (Nat.mul_pos pos tp.pos) prim pos tp.one_lt (dvd_refl _)
  have fp : ¬ p ∣ B :=
    prime_free pp (by omega) prof
  have fq : ¬ q ∣ B*p :=
    fresh qp (prime_free qp (by omega) prof) pp.pos (by omega)
  have fr : ¬ r ∣ B*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) prof) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) prof) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  rw [append_prime sp fs,append_prime rp fr,append_prime qp fq,append_prime pp fp,normal prof] at hd
  rw [total_sigma pp qp rp sp tp hp pq qr rs st prof] at he
  have sm := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc] at hd sm he
  exact avoid hx pp qp rp sp tp hp pq qr rs st dv bp (by omega) cert hd sm he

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
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    {z : ℕ} (hz : 0 < z) (zl : z ≤ 29) (i j k l m : ℕ) :
    Nat.Coprime z (p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)) := by
  simp only [Nat.coprime_mul_iff_right]
  exact And.intro (And.intro (And.intro (And.intro ((pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _) ((qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((sp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((tp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)

set_option maxHeartbeats 2000000 in
private lemma nonlinear {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (a b i j k l m : ℕ) {n : ℕ}
    (shape : n = 3^9*(5^(a+2)*(29^(b+1)*(p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)))))
    (size : n < 10^21) (hw : n.Weird) (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let R := p^i*q^j*r^k*s^l*t^m
  let V := p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)
  let M := 5^a*29^b*R
  let d := 5^(a+2)*(29^(b+1)*V)
  have es : n = 3^9*d := shape
  have ef : n = 14270175*p*q*r*s*t*M := by
    rw [shape]
    unfold M R
    simp only [pow_add,pow_one]
    ring
  have rp' : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos i) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  have vp : 0 < V := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos (i+1)) (pow_pos qp.pos (j+1))) (pow_pos rp.pos (k+1))) (pow_pos sp.pos (l+1))) (pow_pos tp.pos (m+1))
  have dp : 0 < d := Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (pow_pos (by decide) _) vp)
  have pos : 0 < n := es.symm ▸ Nat.mul_pos (show 0 < 3^9 by decide) dp
  have div : 14270175*p*q*r*s*t ∣ n := ⟨M,ef⟩
  have volume := tail_volume (L := 101) pp qp rp sp tp hp pq qr rs st
    (show Profile 14270175 27457320 from .inl ⟨rfl,rfl⟩) (by decide) pos prim div
  have cap : M < 7000 := by
    by_contra! bad
    have le := Nat.mul_le_mul (Nat.mul_le_mul_left 14270175 volume) bad
    simp only [← mul_assoc] at le
    exact (show ¬14270175*101^5*7000 < 10^21 by decide) (le.trans_lt (ef ▸ size))
  have cop3 : Nat.Coprime (3^9) d := by
    refine Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),?_⟩)
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m⟩
  have bd := excess_bound dp cop3 (es ▸ prim)
  rw [← es] at bd
  have even : 2 ∣ sigma 1 n := by rw [bd.1]; exact dvd_mul_of_dvd_left (by decide) _
  have ub : sigma 1 n < 2*n+11000000*(p*q*r*s*t) := by
    have low : n ≤ 14270175*7000*(p*q*r*s*t) := by
      rw [ef,show 14270175*7000*(p*q*r*s*t) = 14270175*p*q*r*s*t*7000 by ring]
      exact Nat.mul_le_mul_left _ cap.le
    omega
  suffices avoid : ∀ x : ℕ, x = 2 ∨ x = 22 → sigma 1 n = 2*n+x → False from
    represent pp qp rp sp tp hp pq qr rs st pos div size hw even (avoid 2 (.inl rfl)) (avoid 22 (.inr rfl)) ub
  intro x hx eq
  have nc : ¬ 3 ∣ sigma 1 n := by
    rw [eq,Nat.dvd_add_right (show 3 ∣ 2*n by rw [es]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _)]
    rcases hx with rfl|rfl <;> decide
  have cop5 : Nat.Coprime (5^(a+2)) (29^(b+1)*V) := by
    exact Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m⟩)
  have cop29 : Nat.Coprime (29^(b+1)) V := Nat.Coprime.pow_left _
    (cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m)
  rw [bd.1] at nc
  unfold d at nc
  rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime cop29.gcd_eq_one] at nc
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at nc
  have lim : 5^a*29^b < 7000 := (Nat.le_mul_of_pos_right _ rp').trans_lt cap
  have bsmall : b < 3 := by
    by_contra! bad
    have hu := Nat.le_mul_of_pos_left (29^b) (pow_pos (show 0 < 5 by decide) a)
    exact (show ¬29^3 < 7000 by decide) ((Nat.pow_le_pow_right (by decide) bad).trans_lt (hu.trans_lt lim))
  have bone : b = 1 := by
    have hn := nc.2.2.1
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 29)] at hn
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl|rfl|rfl
    · exact (hn (by decide +kernel)).elim
    · rfl
    exact (hn (by decide +kernel)).elim
  subst b
  have asmall : a < 4 := by
    by_contra! bad
    exact (show ¬5^4*29 < 7000 by decide) ((Nat.mul_le_mul_right 29 (Nat.pow_le_pow_right (by decide) bad)).trans_lt lim)
  have ac : a = 0 ∨ a = 2 := by
    have hn := nc.2.1
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at hn
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact (hn (by decide +kernel)).elim
    · exact .inr rfl
    exact (hn (by decide +kernel)).elim
  have dv : 413835075*p*q*r*s*t*R ∣ n := by
    refine ⟨5^a,?_⟩
    rw [ef]
    unfold M
    ring
  have only : R = 1 := by
    by_contra bad
    have low : p ≤ R := by
      by_cases big : 0 < i+j+k+l+m
      · have low := Nat.pow_le_pow_right pp.pos (show 1 ≤ i+j+k+l+m from big)
        rw [pow_one] at low
        simp only [pow_add] at low
        exact low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (p^i)) (Nat.pow_le_pow_left (by omega : p ≤ q) j)) (Nat.pow_le_pow_left (by omega : p ≤ r) k)) (Nat.pow_le_pow_left (by omega : p ≤ s) l)) (Nat.pow_le_pow_left (by omega : p ≤ t) m))
      · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 0 := by omega
        exact (bad (by simp [R])).elim
    exact (no_repeat pp qp rp sp tp hp pq qr rs st pos prim low dv size).elim
  rcases ac with aa|aa
  · have en : n = 413835075*p*q*r*s*t := by rw [ef]; unfold M; rw [aa,only]; ring
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st (show Profile 413835075 797177524 from .inr (.inl ⟨rfl,rfl⟩))
      (dvd_refl _) certificate₁ hx size prim eq
  have en : n = 10345876875*p*q*r*s*t := by rw [ef]; unfold M; rw [aa,only]; ring
  rw [en] at size prim eq
  exact end_case pp qp rp sp tp hp pq qr rs st (show Profile 10345876875 20083730524 from .inr (.inr ⟨rfl,rfl⟩))
    (by decide) certificate₂ hx size prim eq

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

private lemma avoids {p : ℕ} (pp : p.Prime) (lo : 25 ≤ p) : ¬ p ∣ 98415 := by
  rw [show 98415 = 3^9*5 by decide,pp.dvd_mul]
  exact not_or_intro (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h))
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

set_option maxHeartbeats 1400000 in
private lemma linear {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 25 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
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
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 98415) (show 25 ≤ p by omega)) (show 25 ≤ q by omega)) (show 25 ≤ r by omega)) (show 10935 ≤ s by omega)) (show 10935 ≤ t by omega)) (show 10935 ≤ u by omega)
    exact (show ¬98415*25^3*10935^3 < 10^21 by decide) (low.trans_lt small)
  have ulim : u < 1100000000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 98415) (show 25 ≤ p by omega)) (show 25 ≤ q by omega)) (show 25 ≤ r by omega)) (show 25 ≤ s by omega)) (show 25 ≤ t by omega)) (show 1100000000 ≤ u by omega)
    exact (show ¬98415*25^5*1100000000 < 10^21 by decide) (low.trans_lt small)
  have h1 := Nat.mul_le_mul (le_refl 98415) ((show 25 ≤ p by omega).trans gp)
  have h2 := Nat.mul_le_mul h1 ((show 25 ≤ q by omega).trans gq)
  have h3 := Nat.mul_le_mul h2 ((show 25 ≤ r by omega).trans gr)
  have h4 := Nat.mul_le_mul h3 ((show 25 ≤ s by omega).trans gs)
  have h5 := Nat.mul_le_mul h4 ((show 25 ≤ t by omega).trans gt)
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

private lemma shift {j k : ℕ} (h : j ≤ k) : ∃ l, k = l+j := ⟨k-j,by omega⟩

end Tail29

open Tail29 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro _ xs ys ⟨hxs,hys,len⟩ sorted
  dsimp only
  intro size hw prim
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨pa,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨pb,rfl,hb,_⟩,
    ⟨⟨p,i⟩,_,⟨pp,rfl,hi,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 9 = ea := ha trivial
  change 1 ≤ eb at hb
  obtain ⟨⟨q,j⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨r,k⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,o⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr] at hys
  obtain ⟨pq,_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl,st,_,tp,_,hm,tu,_,up,_,ho,_⟩ := hys
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw prim
  by_cases he : eb = 1
  · subst eb
    exact Digits.linear (p := 29) pp qp rp sp tp up (by decide) pq qr rs st tu hi hj hk hl hm ho size hw prim
  obtain ⟨a,rfl⟩ := shift (show 2 ≤ eb by omega)
  obtain ⟨b,rfl⟩ := shift hi
  obtain ⟨c,rfl⟩ := shift hj
  obtain ⟨d,rfl⟩ := shift hk
  obtain ⟨e,rfl⟩ := shift hl
  obtain ⟨f,rfl⟩ := shift hm
  obtain ⟨g,rfl⟩ := shift ho
  refine nonlinear qp rp sp tp up pq qr rs st tu a b c d e f g ?_ size hw prim
  simp only [mul_assoc]
