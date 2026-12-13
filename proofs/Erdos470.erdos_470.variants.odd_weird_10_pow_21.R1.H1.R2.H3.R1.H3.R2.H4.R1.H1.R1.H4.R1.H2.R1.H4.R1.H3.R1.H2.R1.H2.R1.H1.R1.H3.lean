import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- For 3^9·5·37 we lift multiples of three through prime powers by base-p digits.
For higher exponents on 5, lift the interval from 23 for the base 3^9·5²·37.
Deficiency of n/3 bounds the excess, and AM-GM applied to four reciprocals bounds
the remaining extra powers. The only possible exceptional excesses are 2 and 22.
They leave four prefixes, with at most one prime squared in the tail. A filtered
search tests the final prime by a remainder or, for a square, an exact quotient. -/
namespace Tail37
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

private def initial : List ℕ := [1,3,5,9,15,25,27,37]

private def Window (b u : ℕ) : Prop := ∀ t, 23 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 18206775 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 37 90 := by
  have cert : ∀ t : Fin 91, 23 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 18206775 ∧ i ≤ 37 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 18206775 ∧ 16000000 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 18206775 ∧ d + 22 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 18206774 16000000 := by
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

private lemma initial_span : Window 18206774 16000000 :=
  extend (ds := [45,75,81,111,135,185,225,243,333,405,555,675,
   729,925,999,1215,1665,2025,2187,2775,2997,3645,4995,6075,
   6561,8325,8991,10935,14985,18225,19683,24975,26973,32805,44955,54675,
   74925,80919,98415,134865,164025,224775,242757,404595,492075,674325,728271,1213785,
   2022975,3641355,6068925]) start (by decide)

private lemma low : Span (Rep 18206775) 23 16000000 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma small {x : ℕ} (hx : x < 23) (even : 2 ∣ x)
    (h2 : x ≠ 2) (h22 : x ≠ 22) : Rep 18206775 x := by
  have check : ∀ t : Fin 23, 2 ∣ t.val → t.val ≠ 2 → t.val ≠ 22 →
      reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 18206775 := by decide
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
  (B = 18206775 ∧ S = 34779272) ∨
  (B = 455169375 ∧ S = 876213272) ∨
  (B = 11379234375 ∧ S = 21912063272) ∨
  (B = 24925074975 ∧ S = 47647602640)

private lemma normal {B S : ℕ} (h : Profile B S) : sigma 1 B = S := by
  have a : sigma 1 (3^9) = 29524 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have f5_2 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide +kernel
  have f5_4 : sigma 1 (5^4) = 781 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide +kernel
  have f5_6 : sigma 1 (5^6) = 19531 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide +kernel
  have f37_1 : sigma 1 (37^1) = 38 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
    decide +kernel
  have f37_3 : sigma 1 (37^3) = 52060 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
    decide +kernel
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sigma_mul (sigma_mul (F := 492075) (S := 915244) a f5_2 (by decide) rfl rfl) f37_1 (by decide) rfl rfl
  · exact sigma_mul (sigma_mul (F := 12301875) (S := 23058244) a f5_4 (by decide) rfl rfl) f37_1 (by decide) rfl rfl
  · exact sigma_mul (sigma_mul (F := 307546875) (S := 576633244) a f5_6 (by decide) rfl rfl) f37_1 (by decide) rfl rfl
  · exact sigma_mul (sigma_mul (F := 492075) (S := 915244) a f5_2 (by decide) rfl rfl) f37_3 (by decide) rfl rfl

private lemma prime_free {p B S : ℕ} (pp : p.Prime) (hp : 39 ≤ p) (h : Profile B S) : ¬ p ∣ B := by
  have aux {a b : ℕ} : ¬ p ∣ 3^9*5^a*37^b := by
    simp only [pp.dvd_mul,not_or]
    exact ⟨⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h),
      fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (pp.dvd_of_dvd_pow h)⟩,
      fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 37) (by omega) (pp.dvd_of_dvd_pow h)⟩
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact aux (a := 2) (b := 1)
  · exact aux (a := 4) (b := 1)
  · exact aux (a := 6) (b := 1)
  · exact aux (a := 2) (b := 3)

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
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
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
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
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

private lemma carry {n p v : ℕ} (h : Span (Rep n) 23 v ∧ 2000000000 ≤ v)
    (hp : 0 < p) (small : p < 80000000) (fresh : ¬ p ∣ n) :
    Span (Rep (n*p)) 23 (v*(p+1)) ∧ 2000000000 ≤ v*(p+1) := by
  exact ⟨lift h.1 hp fresh (by omega),h.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

private lemma represent {p q r s t n : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pos : 0 < n) (div : 18206775*p*q*r*s*t ∣ n) (size : n < 10^21)
    (hw : n.Weird) (even : 2 ∣ sigma 1 n) (avoid : sigma 1 n ≠ 2*n+2) (avoid₂ : sigma 1 n ≠ 2*n+22)
    (ub : sigma 1 n < 2*n+16000000*(p*q*r*s*t)) : False := by
  have sm := (Nat.le_of_dvd pos div).trans_lt size
  have cap : t < 80000000 := by
    by_contra! ht
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 18206775) (show 39 ≤ p by omega)) (show 39 ≤ q by omega)) (show 39 ≤ r by omega)) (show 39 ≤ s by omega)) (ht)
    exact (show ¬18206775*39^4*80000000 < 10^21 by decide) (h.trans_lt sm)
  have pcap : p < 4000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 18206775) (show 4000 ≤ p by omega)) (show 4000 ≤ q by omega)) (show 4000 ≤ r by omega)) (show 4000 ≤ s by omega)) (show 4000 ≤ t by omega)
    exact (show ¬18206775*4000^5 < 10^21 by decide) (h.trans_lt sm)
  have qcap : q < 10000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 18206775) (show 39 ≤ p by omega)) (show 10000 ≤ q by omega)) (show 10000 ≤ r by omega)) (show 10000 ≤ s by omega)) (show 10000 ≤ t by omega)
    exact (show ¬18206775*39*10000^4 < 10^21 by decide) (h.trans_lt sm)
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 n = 2*n+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]; omega
  have hx : x < 16000000*(p*q*r*s*t) := by omega
  have xlt : x < n := by
    apply hx.trans_le
    apply le_trans _ (Nat.le_of_dvd pos div)
    simpa only [mul_assoc] using Nat.mul_le_mul_right (p*q*r*s*t) (show 16000000 ≤ 18206775 by decide)
  apply contradict_weird hw pos he xlt
  apply enlarge _ div
  by_cases xs : x < 23
  · apply enlarge (small xs (by omega) (by omega) (by omega))
    repeat apply dvd_mul_of_dvd_left
    exact dvd_refl _
  have profile : Profile 18206775 34779272 := .inl ⟨rfl,rfl⟩
  have fp : ¬ p ∣ 18206775 :=
    prime_free pp (by omega) profile
  have fq : ¬ q ∣ 18206775*p :=
    fresh qp (prime_free qp (by omega) profile) pp.pos (by omega)
  have fr : ¬ r ∣ 18206775*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 18206775*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 18206775*p*q*r*s :=
    fresh tp (fresh tp (fresh tp (fresh tp (prime_free tp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have h₁ := lift low pp.pos fp (by omega)
  have h₂ : Span (Rep (18206775*p*q)) 23 (16000000*(p+1)*(q+1)) ∧ 2000000000 ≤ 16000000*(p+1)*(q+1) :=
    ⟨lift h₁ qp.pos fq (by omega), le_trans (show 2000000000 ≤ 16000000*32*32 by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))⟩
  have h₃ := carry h₂ rp.pos (by omega) fr
  have h₄ := carry h₃ sp.pos (by omega) fs
  have h₅ := carry h₄ tp.pos cap ft
  apply h₅.1 x (by omega)
  apply hx.le.trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 16000000) (Nat.le_succ p)) (Nat.le_succ q)) (Nat.le_succ r)) (Nat.le_succ s)) (Nat.le_succ t)

private lemma no_two {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    {n z : ℕ} (hn : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hz : p*p ≤ z) (dv : 18206775*p*q*r*s*t*z ∣ n) (size : n < 10^21) : False := by
  have prof : Profile 18206775 34779272 := .inl ⟨rfl,rfl⟩
  have pos : 0 < 18206775*p*q*r*s*t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < 18206775 by decide) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)
  have hd := proper_bound hn prim pos (lt_of_lt_of_le (show 1 < p*p by exact lt_of_lt_of_le pp.one_lt (Nat.le_mul_of_pos_right _ pp.pos)) hz) dv
  rw [total_sigma pp qp rp sp tp hp pq qr rs st prof] at hd
  have slim := (Nat.le_of_dvd hn dv).trans_lt size
  have bound := tail_volume (L := 85) pp qp rp sp tp hp pq qr rs st prof (by decide) hn prim
    ((Nat.dvd_mul_right _ z).trans dv)
  have hu : p < 200 := by
    by_contra! huge
    have small := Nat.mul_le_mul (Nat.mul_le_mul_left 18206775 bound) ((show 200*200 ≤ p*p by exact Nat.mul_le_mul huge huge).trans hz)
    simp only [← mul_assoc] at small
    exact (show ¬18206775*85^5*(200*200) < 10^21 by decide) (small.trans_lt slim)
  let M := 2*18206775*p
  let T := 34779272*(p+1)
  let L := (4*T)/(M-T)
  have checked : ∀ x : Fin 200, 39 ≤ x.val →
      10^21 ≤ 18206775*x.val*((4*(34779272*(x.val+1)))/(2*18206775*x.val-34779272*(x.val+1)))^4*(x.val*x.val) := by
    decide +kernel
  have big : 10^21 ≤ 18206775*p*L^4*(p*p) := checked ⟨p,hu⟩ hp
  have coef : (M-T)*L ≤ 4*T := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hd' : T*(q+1)*(r+1)*(s+1)*(t+1) < 2*(18206775*p)*q*r*s*t := by
    simpa only [T,mul_assoc] using hd
  have coef' : (2*(18206775*p)-T)*L ≤ 4*T := by simpa only [M,mul_assoc] using coef
  have tail := product_bound hd' coef' (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (qp.pos) (rp.pos)) (sp.pos)) (tp.pos))
  have big' := big.trans (Nat.mul_le_mul (Nat.mul_le_mul_left (18206775*p) tail) hz)
  simp only [← mul_assoc] at big'
  exact slim.not_ge big'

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

private def allowed (i a : ℕ) : Bool :=
  a.gcd (Nat.factorial 38) == 1 && weight a i % 3 != 0 && weight a i % 5 != 0 && weight a i % 37 != 0

private def lin : List ℕ :=
  [43,61,67,97,103,127,151,157,163,181,193,211,223,241,271,277,
   283,307,313,331,337,367,373,397,421,433,457,463,487,523,541,547,
   571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,811,
   823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,1093,1117,
   1123,1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,1327,1381,1423,1447,1453,
   1471,1483,1531,1543,1567,1597,1621,1657,1663,1681,1693,1723,1741,1747,1753,1777,
   1783,1801,1831,1861,1867,1873,1927,1933,1951,1987,1993,2011,2017,2053,2083,2113,
   2131,2137,2143,2161,2173,2203,2221,2251,2281,2287,2311,2341,2347,2371,2377,2383,
   2437,2467,2473,2491,2503,2521,2551,2557,2593,2617,2623,2647,2671,2677,2683,2707,
   2713,2731,2767,2773,2791,2797,2803,2833,2851,2857,2881,2887,2911,2917,2953,2971,
   3001,3037,3061,3067,3121,3127,3163,3187,3217,3253,3271,3301,3307,3313,3331,3337,
   3343,3361,3373,3391,3397]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma lin_list : lin = (List.range' 39 (3400-39)).filter (allowed 1) := by
  decide +kernel

private def sqrs : List ℕ :=
  [41,53,59,71,83,89,101,107,113,131,149,167,173,179,191,197,
   227,233,239,251,257,263,281,293,311,317,347,353,383,389,401,419,
   431,443,449,461,467,479,503,509,521,557,563,569,587,593,599,617,
   641,647,653,659,677,683,701,719,743,761,773,797,809,821,827,839,
   857,863,881,887,911,929,941,947,953,971,977,983]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma sqrs_list : sqrs = (List.range' 39 (1000-39)).filter (allowed 2) := by
  decide +kernel

private def hi : List ℕ :=
  [3433,3457,3463,3481,3511,3517,3541,3547,3571,3583,3607,3613,3631,3637,3643,3673,
   3691,3697,3721,3727,3733,3763,3793,3823,3853,3877,3901,3907,3931,3943,3967,4003,
   4021,4027,4051,4057,4087,4093,4111,4141,4153,4171,4177,4183,4201,4231,4243,4261,
   4273,4297,4327,4357,4363,4387,4423,4441,4447,4453,4483,4507,4561,4567,4591,4597,
   4603,4621,4633,4651,4657,4663,4687,4717,4723,4747,4783,4801,4813,4831,4861,4891,
   4897,4903,4933,4951,4987,4993,5011,5023,5041,5077,5101,5107,5113,5167,5197,5227,
   5233,5251,5281,5293,5311,5323,5347,5353,5371,5407,5413,5431,5437,5443,5461,5503,
   5521,5527,5557,5563,5581,5617,5641,5647,5653,5671,5683,5701,5737,5743,5767,5791,
   5821,5827,5851,5857,5881,5893,5917,5923,5953,5977,6007,6037,6043,6073,6091,6121,
   6133,6151,6157,6163,6211,6217,6241,6247,6271,6277,6283,6301,6313,6337,6343,6361,
   6367,6373,6397,6421,6427,6451,6481,6493,6547,6553,6571,6577,6607,6637,6661,6667,
   6673,6691,6703,6751,6763,6781,6793,6823,6841,6847,6871,6883,6901,6907,6943,6961,
   6967,6991,6997,7003,7027,7057,7081,7093,7171,7207,7213,7237,7243,7261,7297,7303,
   7321,7333,7351,7387,7393,7411,7417,7477,7507,7537,7561,7573,7591,7597,7603,7663,
   7681,7687,7717,7723,7741,7747,7753,7783,7831,7867,7873,7897,7921,7927,7933,7951,
   7957,7963,7993,8011,8017,8023,8053,8077,8083,8101,8131,8137,8161,8167,8191,8221,
   8233,8263,8293,8311,8317,8353,8377,8383,8413,8431,8443,8461,8467,8521,8527,8557,
   8563,8581,8611,8623,8641,8647,8677,8707,8713,8737,8761,8791,8803,8821,8851,8863,
   8881,8887,8893,8923,8941,8971,8977,9001,9007,9013,9043,9067,9073,9091,9103,9127,
   9133,9151,9157,9181,9187,9211,9241,9271,9277,9283,9301,9307,9313,9337,9343,9391,
   9403,9421,9433,9463,9487,9511,9523,9547,9553,9577,9601,9613,9631,9643,9661,9697,
   9721,9727,9733,9781,9787,9811,9817,9847,9853,9871,9883,9901,9907,9931,9943,9967,
   9973,9991,10033,10057,10093,10111,10117,10123,10141,10147,10177,10201,10207,10243,10267,10273,
   10291,10303,10321,10333,10357,10363,10441,10453,10477,10501,10513,10531,10537,10561,10567,10573,
   10597,10627,10651,10657,10663,10687,10711,10723,10753,10771,10783,10807,10831,10837,10861,10867,
   10873,10891,10903,10921,10957,10981,10987,10993,11023,11041,11047,11071,11083,11113,11131,11161,
   11197,11227,11233,11251,11257,11287,11311,11317,11353,11371,11383,11413,11437,11443,11461,11467,
   11491,11497,11503,11521,11527,11551,11587,11593,11623,11653,11677,11701,11731,11743,11773,11797,
   11821,11827,11833,11857,11863,11881,11887,11911,11923,11941,11953,11971,12007,12013,12031,12037,
   12043,12073,12091,12097,12127,12157,12163,12193,12211,12241,12253,12277,12301,12343,12361,12367,
   12373,12391,12403,12421,12433,12451,12457,12487,12511,12517,12541,12547,12553,12577,12583,12601,
   12613,12637,12643,12667,12697,12703,12721,12751,12757,12763,12781,12823,12841,12853,12871,12877,
   12907,12931,12967,12973,12997,13003,13033,13063,13081,13093,13147,13177,13183,13201,13207,13213,
   13231,13261,13267,13291,13297,13303,13327,13333,13381,13411,13417,13441,13477,13483,13513,13537,
   13561,13567,13591,13597,13603,13621,13627,13633,13681,13687,13693,13711,13723,13747,13771,13807,
   13831,13843,13861,13873,13903,13921,13933,13963,13987,14011,14017,14071,14083,14101,14107,14137,
   14143,14173,14197,14221,14227,14233,14251,14257,14293,14317,14323,14341,14347,14401,14407,14431,
   14437,14461,14473,14491,14527,14533,14551,14557,14563,14593,14617,14647,14653,14683,14701,14713,
   14731,14737,14767,14797,14803,14821,14827,14851,14857,14863,14887,14893,14923,14941,14983,15007,
   15013,15031,15061,15073,15091,15121,15151,15163,15187,15193,15217,15241,15247,15271,15277,15307,
   15313,15331,15343,15361,15373,15397,15403,15427,15451,15481,15493,15511,15517,15541,15553,15583,
   15601,15607,15643,15661,15667,15703,15721,15727,15733,15781,15787,15811,15817,15823,15853,15871,
   15877,15901,15907,15913,15931,15937,15943,15973,15991,16033,16063,16087,16111,16117,16141,16147,
   16171,16183,16231,16267,16273,16297,16333,16351,16363,16381,16411,16417,16441,16447,16453,16477,
   16483,16531,16543,16561,16567,16573,16591,16603,16633,16651,16657,16693,16717,16741,16747,16801,
   16831,16837,16843,16867,16873,16897,16903,16921,16927,16963,16981,16987,16993,17011,17041,17047,
   17053,17071,17077,17107,17113,17137,17161,17191,17203,17257,17263,17287,17293,17317,17341,17377,
   17383,17401,17431,17443,17467,17473,17491,17497,17533,17551,17557,17581,17587,17593,17617,17623,
   17653,17671,17683,17707,17713,17737,17761,17767,17791,17821,17827,17851,17863,17881,17911,17923,
   17947,17971,17977,18001,18013,18043,18061,18091,18097,18103,18121,18127,18133,18157,18163,18181,
   18211,18217,18223,18247,18253,18283,18301,18307,18313,18367,18391,18397,18427,18433,18451,18457,
   18481,18493,18511,18517,18523,18541,18553,18583,18637,18643,18661,18673,18691,18703,18727,18757,
   18787,18793,18841,18847,18871,18877,18901,18913,18961,18973,19027,19051,19081,19087,19093,19141,
   19147,19153,19177,19183,19207,19213,19231,19237,19267,19273,19291,19303,19321,19333,19381,19417,
   19423,19441,19447,19471,19477,19483,19501,19507,19531,19543,19597,19603,19651,19681,19687,19693,
   19717,19753,19777,19783,19801,19813,19837,19843,19861,19867,19891,19897,19927,19951,19963,19993,
   20011,20023,20047,20071,20101,20107,20113,20131,20143,20161,20173,20191,20203,20221,20227,20233,
   20257,20287,20323,20341,20347,20353,20407,20413,20431,20437,20443,20467,20473,20521,20533,20551,
   20557,20563,20593,20611,20617,20623,20641,20701,20707,20731,20737,20743,20773,20803,20821,20827,
   20833,20857,20887,20947,20971,20983,21001,21013,21031,21037,21061,21067,21103,21121,21157,21181,
   21187,21193,21211,21247,21253,21271,21277,21283,21313,21331,21361,21391,21397,21433,21457,21481,
   21487,21493,21517,21523,21577,21583,21601,21613,21631,21661,21667,21673,21691,21727,21733,21751,
   21757,21787,21817,21823,21841,21871,21877,21883,21937,21943,21961,21991,21997,22003,22027,22063,
   22081,22093,22111,22123,22147,22153,22171,22177,22201,22207,22213,22261,22291,22303,22327,22357,
   22381,22387,22411,22441,22447,22453,22483,22501,22507,22513,22531,22543,22567,22573,22597,22621,
   22651,22657,22663,22741,22753,22777,22783,22801,22807,22837,22843,22861,22873,22921,22927,22951,
   22963,22987,22993,23011,23017,23041,23053,23071,23077,23083,23131,23143,23167,23173,23197,23203,
   23227,23251,23263,23293,23311,23323,23371,23377,23407,23431,23473,23497,23521,23533,23557,23563,
   23581,23587,23593,23623,23641,23671,23677,23701,23707,23743,23761,23767,23773,23797,23833,23857,
   23887,23893,23911,23917,23923,23941,23971,23977,24001,24007,24043,24061,24067,24091,24097,24103,
   24121,24133,24151,24163,24181,24217,24223,24247,24253,24307,24313,24337,24373,24391,24421,24433,
   24481,24487,24511,24517,24523,24547,24553,24571,24601,24613,24631,24637,24691,24697,24721,24727,
   24733,24751,24763,24781,24793,24811,24823,24841,24847,24877,24883,24907,24931,24943,24961,24967,
   24991,25021,25033,25057,25063,25087,25111,25117,25147,25153,25171,25183,25237,25243,25261,25273,
   25297,25303,25321,25351,25357,25387,25393,25411,25423,25447,25453,25471,25477,25537,25561,25573,
   25591,25621,25633,25651,25657,25681,25693,25717,25741,25747,25771,25777,25801,25807,25813,25843,
   25867,25873,25903,25933,25951,25957,25981,26017,26023,26041,26053,26077,26083,26101,26107,26113,
   26137,26161,26167,26203,26227,26251,26263,26281,26287,26293,26311,26317,26347,26371,26407,26413,
   26431,26437,26461,26497,26527,26557,26563,26617,26623,26641,26647,26671,26683,26701,26731,26737,
   26743,26773,26791,26797,26821,26827,26833,26857,26863,26881,26893,26947,26953,26977,27007,27031,
   27043,27061,27067,27073,27091,27103,27127,27133,27193,27211,27241,27253,27271,27277,27283,27331,
   27337,27361,27367,27397,27403,27427,27451,27457,27481,27487,27541,27553,27571,27583,27613,27631,
   27661,27667,27673,27691,27697,27733,27751,27757,27763,27793,27817,27847,27871,27877,27883,27901,
   27913,27943,27961,27967,27997,28003,28027,28051,28057,28081,28087,28111,28123,28141,28153,28183,
   28201,28207,28213,28243,28261,28297,28321,28351,28363,28381,28387,28393,28411,28417,28423,28447,
   28471,28477,28513,28531,28537,28573,28591,28597,28603,28621,28627,28657,28663,28687,28723,28741,
   28753,28771,28783,28801,28807,28813,28837,28843,28867,28891,28921,28927,28981,28993,29011,29017,
   29023,29041,29077,29083,29101,29131,29137,29143,29167,29173,29191,29221,29251,29287,29311,29347,
   29353,29383,29401,29413,29437,29443,29467,29473,29503,29521,29527,29581,29587,29593,29611,29641,
   29671,29677,29683,29707,29713,29737,29761,29797,29803,29833,29851,29857,29863,29881,29893,29917,
   29941,29947,29983,30013,30031,30067,30091,30097,30103,30127,30133,30157,30181,30187,30193,30211,
   30223,30241,30253,30271,30301,30307,30313,30361,30367,30391,30397,30403,30427,30463,30493,30517,
   30523,30553,30577,30601,30607,30631,30637,30643,30661,30691,30697,30703,30727,30733,30757,30763,
   30781,30817,30841,30847,30853,30871,30883,30937,30967,30973,30997]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma hi_list : hi = (List.range' 3400 (31000-3400)).filter (allowed 1) := by
  decide +kernel

private def primes : List (ℕ × ℕ) := (lin.map fun p => (p,1)) ++ (sqrs.map fun p => (p,2))

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (T%(M-T) != 2%(M-T) && T%(M-T) != 22%(M-T) &&
     let t := T/(M-T)+1
     let lhs := T*(t*t+t+1)
     let rhs := M*(t*t)
     lhs != rhs+2 && lhs != rhs+22)

private def row (v T M : ℕ) : Bool :=
  primes.all fun (s,l) => decide (s ≤ v) || last (T * weight s l) (M*s^l)

private def wideRow (v T M : ℕ) : Bool :=
  hi.all fun s => decide (s ≤ v) || last (T * weight s 1) (M*s^1)

private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (M ≤ T) || decide (2*10^21*(M-T)^2 ≤ M*T^2) ||
    (row v T M && (decide (2*10^21 ≤ M*3400^2) || decide (T*3400^2 ≤ M*3399^2) || wideRow v T M))
  | k+1, v, T, M => primes.all fun (p,i) => decide (p ≤ v) ||
    decide (T*weight p i*p^(k+2) ≤ M*p^i*(p-1)^(k+2)) || decide (2*10^21 ≤ M*p^i*p^(k+2)) ||
    walk k p (T*weight p i) (M*p^i)

set_option maxHeartbeats 21000000 in
set_option maxRecDepth 12000 in
private lemma cert0 : walk 3 38 34779272 36413550 = true := by decide +kernel

set_option maxHeartbeats 21000000 in
set_option maxRecDepth 12000 in
private lemma cert1 : walk 3 38 876213272 910338750 = true := by decide +kernel

set_option maxHeartbeats 21000000 in
set_option maxRecDepth 12000 in
private lemma cert2 : walk 3 38 21912063272 22758468750 = true := by decide +kernel

set_option maxHeartbeats 21000000 in
set_option maxRecDepth 12000 in
private lemma cert3 : walk 3 38 47647602640 49850149950 = true := by decide +kernel

private lemma candidate {p i : ℕ} (pp : p.Prime) (lo : 39 ≤ p) (lim : p < 31000)
    (sq : i = 2 → p < 1000) (hi' : 0 < i) (ui : i ≤ 2)
    (h3 : ¬3 ∣ weight p i) (h5 : ¬5 ∣ weight p i) (h37 : ¬37 ∣ weight p i) :
    (p < 3400 → (p,i) ∈ primes) ∧ (3400 ≤ p → p ∈ hi ∧ i = 1) := by
  have cop := (pp.coprime_factorial_of_lt (show 38 < p by omega)).gcd_eq_one
  have good : allowed i p = true := by
    simp [allowed,cop,show weight p i % 3 ≠ 0 from fun h => h3 (Nat.dvd_of_mod_eq_zero h),
      show weight p i % 5 ≠ 0 from fun h => h5 (Nat.dvd_of_mod_eq_zero h),
      show weight p i % 37 ≠ 0 from fun h => h37 (Nat.dvd_of_mod_eq_zero h)]
  constructor
  · intro small
    rw [primes,List.mem_append,lin_list,sqrs_list]
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · exact .inl (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨List.mem_range'.mpr ⟨p-39,by omega,by omega⟩,good⟩,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨List.mem_range'.mpr ⟨p-39,by omega,by omega⟩,good⟩,rfl⟩)
  intro large
  have ii : i = 1 := by omega
  subst i
  rw [hi_list]
  exact ⟨List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-3400,by omega,by omega⟩,good⟩,rfl⟩

private lemma advance {k v p i T M W V : ℕ} (h : walk (k+1) v T M = true)
    (ord : v < p) (mem : (p,i) ∈ primes) (lo : 39 ≤ p)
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
  rw [walk,List.all_eq_true] at h
  simpa only [Bool.or_eq_true,decide_eq_true_eq,ord.not_ge,hi.not_ge,lo.not_ge,false_or] using h (p,i) mem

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
    (size : M*s^l*t^m < 2*10^21) (st : s+2 ≤ t) (sp : 39 ≤ s)
    (hl : 0 < l) (ul : l ≤ 2) (hm : 0 < m) (um : m ≤ 2)
    (hh : 22 < T*weight s l)
    (row_s : (s < 3400 → (s,l) ∈ primes) ∧ (3400 ≤ s → s ∈ hi ∧ l = 1))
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
  by_cases small : s < 3400
  · exact (h.1 (s,l) (row_s.1 small)).resolve_left (by omega)
  have hi : M*3400^2 < 2*10^21 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 3400 ≤ s by omega) _)).trans_lt hsm
  have ratio : M*3399^2 < T*3400^2 := by
    have h1 := single_ratio hs (show 3400 ≤ s by omega) hl ul
    have h2 := single_ratio ht (show 3400 ≤ t by omega) hm um
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s^l*t^m))
    calc
      M*3399^2*(s^l*t^m) = M*s^l*t^m*3399^2 := by ring
      _ < T*weight s l*weight t m*3399^2 := by
        apply Nat.mul_lt_mul_of_pos_right _ (by decide); omega
      _ = T*((weight s l*(3400-1))*(weight t m*(3400-1))) := by rw [show (3400:ℕ)-1=3399 by decide]; ring
      _ ≤ T*((3400*s^l)*(3400*t^m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = _ := by ring
  obtain ⟨mem,rfl⟩ := row_s.2 (by omega)
  exact (h.2.resolve_left (not_or_intro hi.not_ge ratio.not_ge) s mem).resolve_left (by omega)

set_option maxHeartbeats 2400000 in
private lemma avoid {p q r s t i j k l m B S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ui : i ≤ 2) (uj : j ≤ 2) (uk : k ≤ 2) (ul : l ≤ 2) (um : m ≤ 2)
    (hb : 18206775 ∣ B) (bpos : 0 < B) (cert : walk 3 38 S (2*B) = true)
    {x : ℕ} (hx : x = 2 ∨ x = 22)
    (hd : S*weight p i*weight q j*weight r k*weight s l < 2*B*p^i*q^j*r^k*s^l)
    (hh : 22 < S*weight p i*weight q j*weight r k*weight s l)
    (size : 2*B*p^i*q^j*r^k*s^l*t^m < 2*10^21) (eq : S*weight p i*weight q j*weight r k*weight s l*weight t m = 2*B*p^i*q^j*r^k*s^l*t^m+x) : False := by
  have ab : 2*B*p^i*q^j*r^k*s^l*t^m < S*weight p i*weight q j*weight r k*weight s l*weight t m := by rw [eq]; omega
  have low := Nat.le_of_dvd bpos hb
  have gp : p ≤ p^i := by simpa using Nat.pow_le_pow_right pp.pos hi
  have gq : q ≤ q^j := by simpa using Nat.pow_le_pow_right qp.pos hj
  have gr : r ≤ r^k := by simpa using Nat.pow_le_pow_right rp.pos hk
  have gs : s ≤ s^l := by simpa using Nat.pow_le_pow_right sp.pos hl
  have gt : t ≤ t^m := by simpa using Nat.pow_le_pow_right tp.pos hm
  have rlim : r < 3400 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 39 ≤ p^i by exact le_trans (by omega : 39 ≤ p) gp)) (show 39 ≤ q^j by exact le_trans (by omega : 39 ≤ q) gq)) (show 3400 ≤ r^k by exact le_trans (by omega : 3400 ≤ r) gr)) (show 3400 ≤ s^l by exact le_trans (by omega : 3400 ≤ s) gs)) (show 3400 ≤ t^m by exact le_trans (by omega : 3400 ≤ t) gt)
    exact (show ¬2*18206775*39^2*3400^3 < 2*10^21 by decide) (h.trans_lt size)
  have slim : s < 31000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 39 ≤ p^i by exact le_trans (by omega : 39 ≤ p) gp)) (show 39 ≤ q^j by exact le_trans (by omega : 39 ≤ q) gq)) (show 39 ≤ r^k by exact le_trans (by omega : 39 ≤ r) gr)) (show 31000 ≤ s^l by exact le_trans (by omega : 31000 ≤ s) gs)) (show 31000 ≤ t^m by exact le_trans (by omega : 31000 ≤ t) gt)
    exact (show ¬2*18206775*39^3*31000^2 < 2*10^21 by decide) (h.trans_lt size)
  have sqi : i = 2 → p < 1000 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 1000^2 ≤ p^i by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 39 ≤ q^j by exact le_trans (by omega : 39 ≤ q) gq)) (show 39 ≤ r^k by exact le_trans (by omega : 39 ≤ r) gr)) (show 1000 ≤ s^l by exact le_trans (by omega : 1000 ≤ s) gs)) (show 1000 ≤ t^m by exact le_trans (by omega : 1000 ≤ t) gt)
    exact (show ¬2*18206775*39^2*1000^4 < 2*10^21 by decide) (h.trans_lt size)
  have sqj : j = 2 → q < 1000 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 39 ≤ p^i by exact le_trans (by omega : 39 ≤ p) gp)) (show 1000^2 ≤ q^j by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 39 ≤ r^k by exact le_trans (by omega : 39 ≤ r) gr)) (show 1000 ≤ s^l by exact le_trans (by omega : 1000 ≤ s) gs)) (show 1000 ≤ t^m by exact le_trans (by omega : 1000 ≤ t) gt)
    exact (show ¬2*18206775*39^2*1000^4 < 2*10^21 by decide) (h.trans_lt size)
  have sqk : k = 2 → r < 1000 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 39 ≤ p^i by exact le_trans (by omega : 39 ≤ p) gp)) (show 39 ≤ q^j by exact le_trans (by omega : 39 ≤ q) gq)) (show 1000^2 ≤ r^k by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 1000 ≤ s^l by exact le_trans (by omega : 1000 ≤ s) gs)) (show 1000 ≤ t^m by exact le_trans (by omega : 1000 ≤ t) gt)
    exact (show ¬2*18206775*39^2*1000^4 < 2*10^21 by decide) (h.trans_lt size)
  have sql : l = 2 → s < 1000 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 low) (show 39 ≤ p^i by exact le_trans (by omega : 39 ≤ p) gp)) (show 39 ≤ q^j by exact le_trans (by omega : 39 ≤ q) gq)) (show 39 ≤ r^k by exact le_trans (by omega : 39 ≤ r) gr)) (show 1000^2 ≤ s^l by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 1000 ≤ t^m by exact le_trans (by omega : 1000 ≤ t) gt)
    exact (show ¬2*18206775*39^3*1000^3 < 2*10^21 by decide) (h.trans_lt size)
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
  have h37 : ¬37 ∣ S*weight p i*weight q j*weight r k*weight s l*weight t m := by
    have d37 : 37 ∣ B := dvd_trans (by decide) hb
    rw [eq,Nat.dvd_add_right (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right d37 2)]
    rcases hx with rfl|rfl <;> decide
  simp only [(show Nat.Prime 37 by decide).dvd_mul,not_or] at h37
  obtain ⟨⟨⟨⟨⟨_,p37⟩,q37⟩,r37⟩,s37⟩,_⟩ := h37
  have mp := candidate pp (by omega) (by omega) sqi hi ui p3 p5 p37
  have mq := candidate qp (by omega) (by omega) sqj hj uj q3 q5 q37
  have mr := candidate rp (by omega) (by omega) sqk hk uk r3 r5 r37
  have ms := candidate sp (by omega) (by omega) sql hl ul s3 s5 s37
  have a1 : walk 2 p (S*weight p i) (2*B*p^i) = true := by
    apply advance (W := weight q j*weight r k*weight s l*weight t m) (V := q^j*r^k*s^l*t^m) cert (by omega) (mp.1 (by omega)) (by omega)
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
    apply advance (W := weight r k*weight s l*weight t m) (V := r^k*s^l*t^m) a1 (by omega) (mq.1 (by omega)) (by omega)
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
    apply advance (W := weight s l*weight t m) (V := s^l*t^m) a2 (by omega) (mr.1 (by omega)) (by omega)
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
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ui : i ≤ 2) (uj : j ≤ 2) (uk : k ≤ 2) (ul : l ≤ 2) (um : m ≤ 2)
    (profile : Profile B S) (dv : 18206775 ∣ B) (cert : walk 3 38 S (2*B) = true)
    {x : ℕ} (hx : x = 2 ∨ x = 22)
    (size : B*p^i*q^j*r^k*s^l*t^m < 10^21) (prim : ∀ d ∈ (B*p^i*q^j*r^k*s^l*t^m).properDivisors, d.Deficient)
    (eq : sigma 1 (B*p^i*q^j*r^k*s^l*t^m) = 2*(B*p^i*q^j*r^k*s^l*t^m)+x) : False := by
  have bp : 0 < B := by unfold Profile at profile; omega
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bp) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)
  have hd := proper_bound (Nat.mul_pos pos (pow_pos tp.pos m)) prim pos
    (show 1 < t^m by exact lt_of_lt_of_le tp.one_lt (by simpa using Nat.pow_le_pow_right tp.pos hm)) (dvd_refl _)
  have fp : ¬ p ∣ B :=
    prime_free pp (by omega) profile
  have fq : ¬ q ∣ B*p^i :=
    prime_step qp (prime_free qp (by omega) profile) pp.pos (by omega)
  have fr : ¬ r ∣ B*p^i*q^j :=
    prime_step rp (prime_step rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ B*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (prime_free tp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  rw [sigma_step sp fs hl ul,
      sigma_step rp fr hk uk,
      sigma_step qp fq hj uj,
      sigma_step pp fp hi ui,normal profile] at hd
  rw [sigma_step tp ft hm um,
      sigma_step sp fs hl ul,
      sigma_step rp fr hk uk,
      sigma_step qp fq hj uj,
      sigma_step pp fp hi ui,normal profile] at eq
  have sm := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc] at hd sm eq
  have hh : 22 < S*weight p i*weight q j*weight r k*weight s l := by
    have ss : 22 < S := by unfold Profile at profile; omega
    apply ss.trans_le
    iterate 4 apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold weight; split <;> omega))
    exact le_rfl
  exact avoid pp qp rp sp tp hp pq qr rs st hi hj hk hl hm ui uj uk ul um dv bp cert hx hd hh sm eq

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
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    {z : ℕ} (hz : 0 < z) (zl : z ≤ 37) (i j k l m : ℕ) :
    Nat.Coprime z (p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)) := by
  simp only [Nat.coprime_mul_iff_right]
  exact And.intro (And.intro (And.intro (And.intro ((pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _) ((qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((sp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((tp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)

set_option maxHeartbeats 2000000 in
private lemma nonlinear {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 39 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (a b i j k l m : ℕ) {n : ℕ}
    (shape : n = 3^9*(5^(a+2)*(37^(b+1)*(p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)))))
    (size : n < 10^21) (hw : n.Weird) (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let R := p^i*q^j*r^k*s^l*t^m
  let V := p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)
  let M := 5^a*37^b*R
  let d := 5^(a+2)*(37^(b+1)*V)
  have es : n = 3^9*d := shape
  have ef : n = 18206775*p*q*r*s*t*M := by
    rw [shape]
    unfold M R
    simp only [pow_add,pow_one]
    ring
  have rp' : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos i) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  have vp : 0 < V := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos (i+1)) (pow_pos qp.pos (j+1))) (pow_pos rp.pos (k+1))) (pow_pos sp.pos (l+1))) (pow_pos tp.pos (m+1))
  have dp : 0 < d := Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (pow_pos (by decide) _) vp)
  have pos : 0 < n := es.symm ▸ Nat.mul_pos (show 0 < 3^9 by decide) dp
  have div : 18206775*p*q*r*s*t ∣ n := ⟨M,ef⟩
  have volume := tail_volume (L := 85) pp qp rp sp tp hp pq qr rs st
    (show Profile 18206775 34779272 from .inl ⟨rfl,rfl⟩) (by decide) pos prim div
  have cap : M < 12379 := by
    by_contra! bad
    have le := Nat.mul_le_mul (Nat.mul_le_mul_left 18206775 volume) bad
    simp only [← mul_assoc] at le
    exact (show ¬18206775*85^5*12379 < 10^21 by decide) (le.trans_lt (ef ▸ size))
  have cop3 : Nat.Coprime (3^9) d := by
    refine Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),?_⟩)
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m⟩
  have bd := excess_bound dp cop3 (es ▸ prim)
  rw [← es] at bd
  have even : 2 ∣ sigma 1 n := by rw [bd.1]; exact dvd_mul_of_dvd_left (by decide) _
  have ub : sigma 1 n < 2*n+16000000*(p*q*r*s*t) := by
    have low : n ≤ 18206775*12379*(p*q*r*s*t) := by
      rw [ef,show 18206775*12379*(p*q*r*s*t) = 18206775*p*q*r*s*t*12379 by ring]
      exact Nat.mul_le_mul_left _ cap.le
    omega
  suffices avoid : ∀ x : ℕ, x = 2 ∨ x = 22 → sigma 1 n = 2*n+x → False from
    represent pp qp rp sp tp hp pq qr rs st pos div size hw even (avoid 2 (.inl rfl)) (avoid 22 (.inr rfl)) ub
  intro x hx eq
  have nc : ¬ 3 ∣ sigma 1 n := by
    rw [eq,Nat.dvd_add_right (show 3 ∣ 2*n by rw [es]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _)]
    rcases hx with rfl|rfl <;> decide
  have cop5 : Nat.Coprime (5^(a+2)) (37^(b+1)*V) := by
    exact Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m⟩)
  have cop37 : Nat.Coprime (37^(b+1)) V := Nat.Coprime.pow_left _
    (cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by decide) i j k l m)
  rw [bd.1] at nc
  unfold d at nc
  rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime cop37.gcd_eq_one] at nc
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at nc
  have lim : 5^a*37^b < 12379 := (Nat.le_mul_of_pos_right _ rp').trans_lt cap
  have bsmall : b < 3 := by
    by_contra! bad
    have hu := Nat.le_mul_of_pos_left (37^b) (pow_pos (show 0 < 5 by decide) a)
    exact (show ¬37^3 < 12379 by decide) ((Nat.pow_le_pow_right (by decide) bad).trans_lt (hu.trans_lt lim))
  have bc : b = 0 ∨ b = 2 := by
    have hn := nc.2.2.1
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 37)] at hn
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl|rfl|rfl
    · exact .inl rfl
    · exact (hn (by decide +kernel)).elim
    exact .inr rfl
  have asmall : a < 6 := by
    by_contra! bad
    exact (show ¬5^6 < 12379 by decide) ((Nat.pow_le_pow_right (by decide) bad).trans_lt
      ((Nat.le_mul_of_pos_right _ (pow_pos (show 0 < 37 by decide) b)).trans_lt lim))
  have ac : a = 0 ∨ a = 2 ∨ a = 4 := by
    have hn := nc.2.1
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at hn
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact (hn (by decide +kernel)).elim
    · exact .inr (.inl rfl)
    · exact (hn (by decide +kernel)).elim
    · exact .inr (.inr rfl)
    exact (hn (by decide +kernel)).elim
  have dv : 18206775*p*q*r*s*t*R ∣ n := by
    refine ⟨5^a*37^b,?_⟩
    rw [ef]
    unfold M
    ring
  have ex : i+j+k+l+m ≤ 1 := by
    by_contra! big
    have low := Nat.pow_le_pow_right pp.pos (show 2 ≤ i+j+k+l+m from big)
    simp only [pow_add,sq] at low
    have huge : p*p ≤ R := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (p^i)) (Nat.pow_le_pow_left (by omega : p ≤ q) j)) (Nat.pow_le_pow_left (by omega : p ≤ r) k)) (Nat.pow_le_pow_left (by omega : p ≤ s) l)) (Nat.pow_le_pow_left (by omega : p ≤ t) m))
    exact no_two pp qp rp sp tp hp pq qr rs st pos prim huge dv size
  rcases bc with bb|bb
  · rcases ac with aa|aa|aa
    · have en : n = 18206775*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
        rw [shape,aa,bb]
        simp only [← mul_assoc]
        rfl
      rw [en] at size prim eq
      exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (show Profile 18206775 34779272 from .inl ⟨rfl,rfl⟩) (by decide) cert0 hx size prim eq
    · have en : n = 455169375*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
        rw [shape,aa,bb]
        simp only [← mul_assoc]
        rfl
      rw [en] at size prim eq
      exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (show Profile 455169375 876213272 from .inr (.inl ⟨rfl,rfl⟩)) (by decide) cert1 hx size prim eq
    · have en : n = 11379234375*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
        rw [shape,aa,bb]
        simp only [← mul_assoc]
        rfl
      rw [en] at size prim eq
      exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (show Profile 11379234375 21912063272 from .inr (.inr (.inl ⟨rfl,rfl⟩))) (by decide) cert2 hx size prim eq
  have aa : a = 0 := by
    by_contra bad
    rw [bb] at lim
    have v := Nat.pow_le_pow_right (show 0 < 5 by decide) (show 2 ≤ a by omega)
    exact (show ¬5^2*37^2 < 12379 by decide) ((Nat.mul_le_mul_right _ v).trans_lt lim)
  have en : n = 24925074975*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
    rw [shape,aa,bb]
    simp only [← mul_assoc]
    rfl
  rw [en] at size prim eq
  exact end_case pp qp rp sp tp hp pq qr rs st (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (show Profile 24925074975 47647602640 from .inr (.inr (.inr ⟨rfl,rfl⟩))) (by decide) cert3 hx size prim eq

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

end Tail37

open Tail37 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
    exact Digits.linear (p := 37) pp qp rp sp tp up (by decide) pq qr rs st tu hi hj hk hl hm ho size hw prim
  obtain ⟨a,rfl⟩ := shift (show 2 ≤ eb by omega)
  obtain ⟨b,rfl⟩ := shift hi
  obtain ⟨c,rfl⟩ := shift hj
  obtain ⟨d,rfl⟩ := shift hk
  obtain ⟨e,rfl⟩ := shift hl
  obtain ⟨f,rfl⟩ := shift hm
  obtain ⟨g,rfl⟩ := shift ho
  refine nonlinear qp rp sp tp up pq qr rs st tu a b c d e f g ?_ size hw prim
  simp only [mul_assoc]
