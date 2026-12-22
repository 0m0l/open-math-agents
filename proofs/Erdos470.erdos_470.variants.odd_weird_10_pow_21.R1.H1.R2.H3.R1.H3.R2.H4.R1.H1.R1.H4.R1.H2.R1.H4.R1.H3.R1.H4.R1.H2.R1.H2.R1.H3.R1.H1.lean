import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Use the six supplied closures, then treat the residual prime ranges.
For B = 81·5^e·289, e ≥ 4 is impossible by applying threefold AM-GM to
the pair products of the second, third and fourth new primes. Fourfold
AM-GM on the triple products of the first four new primes permits at
most a single square when e = 2. Translated intervals cover the excess
except at 2. Congruences and a pruned finite residue check rule this out. -/
namespace Tail109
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

private def initial : List ℕ := [1,3,5,9,15,17,25,27]

private def Window (b u : ℕ) : Prop := ∀ t, 12 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 585225 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 27 90 := by
  have cert : ∀ t : Fin 91, 12 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 585225 ∧ i ≤ 27 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 585225 ∧ 560000 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 585225 ∧ d + 11 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 585224 560000 := by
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

private lemma initial_span : Window 585224 560000 :=
  extend (ds := [45,51,75,81,85,135,153,225,255,289,405,425,459,675,765,867,1275,1377,
   1445,2025,2295,2601,3825,4335,6885,7225,7803,11475,13005,21675,23409,34425,39015,65025,117045,195075]) start (by decide)

private lemma low : Span (Rep 585225) 12 560000 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma small {x : ℕ} (hx : x < 12) (even : 2 ∣ x)
    (h2 : x ≠ 2) : Rep 585225 x := by
  have check : ∀ t : Fin 12, 2 ∣ t.val → t.val ≠ 2 →
      reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 585225 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (check ⟨x,hx⟩ even h2)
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

private lemma lift {n p u : ℕ} (h : Span (Rep n) 12 u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 12+12*p ≤ u) : Span (Rep (n*p)) 12 (u*(p+1)) := by
  intro t lo hi
  by_cases small : t ≤ u
  · exact enlarge (h t lo small) (Nat.dvd_mul_right n p)
  rw [mul_add,mul_one,add_comm] at hi
  exact sweep (d := p) (by omega : 12 ≤ u) (by omega : 12+p ≤ u+1)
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

private lemma sum81 : sigma 1 81 = 121 := by
  rw [sigma_one_apply, show Nat.divisors 81 = {1,3,9,27,81} by decide +kernel]
  decide +kernel

private lemma sum25 : sigma 1 25 = 31 := by
  rw [sigma_one_apply, show Nat.divisors 25 = {1,5,25} by decide +kernel]
  decide +kernel

private lemma sum289 : sigma 1 289 = 307 := by
  rw [sigma_one_apply, show Nat.divisors 289 = {1,17,289} by decide +kernel]
  decide +kernel

private def Profile (B S : ℕ) : Prop :=
  (B = 585225 ∧ S = 1151557) ∨ (B = 2926125 ∧ S = 5794932) ∨
  (B = 14630625 ∧ S = 29011807)

private lemma normal {B S : ℕ} (h : Profile B S) : sigma 1 B = S := by
  have h₁ : sigma 1 23409 = 37147 := sigma_mul sum81 sum289 (by decide) rfl rfl
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sigma_mul h₁ sum25 (by decide) rfl rfl
  · have hs : sigma 1 125 = 156 := by
      rw [sigma_one_apply,show Nat.divisors 125 = {1,5,25,125} by decide +kernel]
      decide +kernel
    exact sigma_mul h₁ hs (by decide) rfl rfl
  · have hs : sigma 1 625 = 781 := by
      rw [sigma_one_apply,show Nat.divisors 625 = {1,5,25,125,625} by decide +kernel]
      decide +kernel
    exact sigma_mul h₁ hs (by decide) rfl rfl

private lemma prime_free {p B S : ℕ} (pp : p.Prime) (hp : 109 ≤ p) (h : Profile B S) : ¬ p ∣ B := by
  have h₁ : ¬ p ∣ 81 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₂ : ¬ p ∣ 17 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₃ : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have aux (e : ℕ) : ¬ p ∣ 81*17^2*5^e := by
    rw [pp.dvd_mul,pp.dvd_mul]
    exact not_or_intro (not_or_intro h₁ (fun hx => h₂ (pp.dvd_of_dvd_pow hx)))
      (fun hx => h₃ (pp.dvd_of_dvd_pow hx))
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact aux 2
  · exact aux 3
  · exact aux 4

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
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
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
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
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

private lemma carry {n p v : ℕ} (h : Span (Rep n) 12 v ∧ 200000000 ≤ v)
    (hp : 0 < p) (small : p < 13000000) (fresh : ¬ p ∣ n) :
    Span (Rep (n*p)) 12 (v*(p+1)) ∧ 200000000 ≤ v*(p+1) := by
  exact ⟨lift h.1 hp fresh (by omega),h.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

private lemma represent {p q r s t n : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pos : 0 < n) (div : 585225*p*q*r*s*t ∣ n) (size : n < 10^21)
    (hw : n.Weird) (even : 2 ∣ sigma 1 n) (avoid : sigma 1 n ≠ 2*n+2)
    (ub : sigma 1 n < 2*n+560000*(p*q*r*s*t)) : False := by
  have sm := (Nat.le_of_dvd pos div).trans_lt size
  have cap : t < 13000000 := by
    by_contra! ht
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 585225) (show 109 ≤ p by omega)) (show 109 ≤ q by omega)) (show 109 ≤ r by omega)) (show 109 ≤ s by omega)) (ht)
    exact (show ¬585225*109^4*13000000 < 10^21 by decide) (h.trans_lt sm)
  have qcap : q < 4000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 585225) (show 109 ≤ p by omega)) (show 4000 ≤ q by omega)) (show 4000 ≤ r by omega)) (show 4000 ≤ s by omega)) (show 4000 ≤ t by omega)
    exact (show ¬585225*109*4000^4 < 10^21 by decide) (h.trans_lt sm)
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 n = 2*n+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]; omega
  have hx : x < 560000*(p*q*r*s*t) := by omega
  have xlt : x < n := by
    apply hx.trans_le
    apply le_trans _ (Nat.le_of_dvd pos div)
    simpa only [mul_assoc] using Nat.mul_le_mul_right (p*q*r*s*t) (show 560000 ≤ 585225 by decide)
  apply contradict_weird hw pos he xlt
  apply enlarge _ div
  by_cases xs : x < 12
  · apply enlarge (small xs (by omega) (by omega))
    repeat apply dvd_mul_of_dvd_left
    exact dvd_refl _
  have profile : Profile 585225 1151557 := .inl ⟨rfl,rfl⟩
  have fp : ¬ p ∣ 585225 :=
    prime_free pp (by omega) profile
  have fq : ¬ q ∣ 585225*p :=
    fresh qp (prime_free qp (by omega) profile) pp.pos (by omega)
  have fr : ¬ r ∣ 585225*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 585225*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 585225*p*q*r*s :=
    fresh tp (fresh tp (fresh tp (fresh tp (prime_free tp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have h₁ := lift low pp.pos fp (by omega)
  have h₂ : Span (Rep (585225*p*q)) 12 (560000*(p+1)*(q+1)) ∧
      200000000 ≤ 560000*(p+1)*(q+1) := by
    refine ⟨lift h₁ qp.pos fq (by omega),?_⟩
    exact le_trans (show 200000000 ≤ 560000*110*110 by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
  have h₃ := carry h₂ rp.pos (by omega) fr
  have h₄ := carry h₃ sp.pos (by omega) fs
  have h₅ := carry h₄ tp.pos cap ft
  apply h₅.1 x (by omega)
  apply hx.le.trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 560000) (Nat.le_succ p)) (Nat.le_succ q)) (Nat.le_succ r)) (Nat.le_succ s)) (Nat.le_succ t)

private lemma amgm3 (a b c : ℕ) (pos : 0 < a+b+c) : 3^3*(a*b*c) ≤ (a+b+c)^3 := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4^4) pos)
  calc
    _ = 4^4*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
    _ ≤ _ := (amgm4 (3*a) (3*b) (3*c) (a+b+c)).trans (le_of_eq (by ring))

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

private lemma cube {q r s : ℕ} (qp : 0 < q) (rp : 0 < r) (sp : 0 < s)
    (hd : 5309160681*((q+1)*(r+1)*(s+1)) < 5325547500*(q*r*s)) :
    970^3 ≤ q*r*s := by
  let A := q*r+q*s+r*s
  let V := q*r*s
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos qp rp) sp
  have h : 970*A < 3*V := by
    rw [show (q+1)*(r+1)*(s+1) = V+A+(q+r+s+1) by unfold V A; ring] at hd
    change 5309160681*(V+A+(q+r+s+1)) < 5325547500*V at hd
    omega
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos qp rp) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (q*r) (q*s) (r*s) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
  calc
    _ = 970^3*(3^3*V^2) := by unfold V; ring
    _ ≤ 970^3*A^3 := Nat.mul_le_mul_left _ ha
    _ = (970*A)^3 := by ring
    _ ≤ (3*V)^3 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold V; ring

private lemma force_five {p q r s t n : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pm : p < 183) (pos : 0 < n) (size : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (dv : 14630625*p*q*r*s*t ∣ n) : False := by
  have profile : Profile 14630625 29011807 := .inr (.inr ⟨rfl,rfl⟩)
  have fp : ¬ p ∣ 14630625 :=
    prime_free pp (by omega) profile
  have fq : ¬ q ∣ 14630625*p :=
    fresh qp (prime_free qp (by omega) profile) pp.pos (by omega)
  have fr : ¬ r ∣ 14630625*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 14630625*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have hd := proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) tp.one_lt dv
  rw [append_prime sp fs,
    append_prime rp fr,
    append_prime qp fq,
    append_prime pp fp,normal profile] at hd
  have h : 29011807*(p+1)*((q+1)*(r+1)*(s+1)) < 29261250*p*(q*r*s) := by
    simpa only [← mul_assoc,show 2*14630625 = 29261250 by decide] using hd
  have prod := cube qp.pos rp.pos sp.pos (weaken (show p ≤ 182 by omega) pp.pos h)
  have lt : 970 ≤ t := by
    by_contra! ht
    have small : q*r*s ≤ t^3 := by
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (Nat.pow_lt_pow_left ht (by decide : 3 ≠ 0)).not_ge (prod.trans small)
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14630625 hp) prod) lt
  rw [← mul_assoc,← mul_assoc] at low
  exact (show ¬14630625*109*970^3*970 < 10^21 by decide)
    ((low.trans (Nat.le_of_dvd pos dv)).trans_lt size)

private lemma lower {p q r s : ℕ} (hp : 139 ≤ p) (pm : p < 165)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (hd : 1151557*(p+1)*(q+1)*(r+1)*(s+1) < 1170450*p*q*r*s) : 194^2 ≤ q*r := by
  have h₁ : 1151557*(p+1)*((q+1)*(r+1)) < 1170450*p*(q*r) := by
    rw [← mul_assoc,← mul_assoc]
    by_contra! bad
    exact hd.not_ge (Nat.mul_le_mul bad (Nat.le_succ s))
  have h : 191158462*((q+1)*(r+1)) < 193124250*(q*r) :=
    weaken (show p ≤ 165 by omega) (by omega) h₁
  have h₂ : 97*(q+r) < q*r := by
    rw [show (q+1)*(r+1) = q*r+q+r+1 by ring] at h
    omega
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < q by omega) (show 0 < r by omega))
  calc
    _ = 97^2*(4*q*r) := by ring
    _ ≤ 97^2*(q+r)^2 := Nat.mul_le_mul_left _ (amgm2 q r)
    _ = (97*(q+r))^2 := by ring
    _ ≤ (q*r)^2 := Nat.pow_le_pow_left h₂.le _
    _ = _ := by ring

private def allowed (a : ℕ) : Bool :=
  a.gcd (Nat.factorial 137) == 1 && (a+1)%3 != 0 && (a+1)%5 != 0 && (a+1)%17 != 0

private def primes : List ℕ :=
  [151,157,163,181,193,211,223,241,277,283,307,313,331,337,367,397,421,433,
   457,463,487,523,541,547,571,601,607,613,631,643,661,673,691,727,733,751,
   757,787,811,823,853,877,907,937,967,991,997,1021,1033,1051,1063,1093,1117,1123,
   1153,1171,1201,1213,1231,1237,1297,1303,1321,1327,1381,1423,1447,1453,1471,1483,1531,1543,
   1567,1621,1627,1657,1663,1693,1723,1741,1747,1753,1777,1783,1831,1861,1867,1873,1933,1951,
   1987,1993,2011,2017,2053,2083,2113,2131,2137,2143,2161,2203,2221,2251,2281,2287,2293,2341,
   2347,2371,2377,2383,2437,2467,2473,2503,2521,2551,2557,2593,2647,2671,2677,2683,2707,2713,
   2731,2767,2791,2797,2803,2833,2851,2857,2887,2917,2953,2971,3001,3037,3061,3067,3121,3163,
   3181,3187,3217,3253,3271,3301,3307,3313,3343,3361,3373,3391,3457,3463,3511,3517,3541,3547,
   3571,3583,3607,3613,3631,3643,3673,3691,3697,3727,3733,3793,3823,3847,3853,3877,3907,3931,
   3967,4003,4021,4027,4051,4057,4093,4111,4153,4177,4201,4231,4243,4261,4273,4297,4327,4357,
   4363,4423,4441,4447,4483,4507,4513,4561,4567,4591,4597,4603,4621,4651,4663,4723,4783,4801,
   4813,4831,4903,4933,4951,4957,4987,4993]

private def more : List ℕ :=
  [5011,5023,5077,5101,5107,5113,5197,5227,5233,5281,5323,5347,5407,5413,5431,5437,5443,5503,
   5521,5527,5557,5563,5581,5623,5641,5647,5653,5683,5701,5737,5743,5791,5821,5827,5851,5857,
   5923,5953,6007,6037,6043,6067,6073,6091,6121,6133,6151,6163,6211,6217,6247,6271,6277,6301,
   6337,6343,6361,6367,6373,6397,6421,6427,6451,6481,6547,6553,6571,6577,6607,6637,6661,6673,
   6691,6703,6733,6763,6781,6793,6823,6841,6871,6883,6907,6961,6967,6991,6997,7027,7057,7177,
   7213,7237,7243,7297,7321,7333,7351,7393,7417,7477,7507,7537,7561,7573,7591,7603,7621,7681,
   7687,7723,7741,7753,7867,7873,7927,7933,7951,7963,7993,8011,8017,8053,8101,8161,8167,8191,
   8221,8233,8263,8287,8293,8311,8317,8353,8377,8443,8461,8467,8521,8527,8563,8581,8623,8641,
   8647,8677,8707,8713,8731,8761,8803,8821,8863,8887,8893,8923,8971,9001,9007,9013,9067,9091,
   9103,9127,9133,9151,9157,9181,9187,9241,9277,9283,9337,9343,9391,9397,9403,9421,9433,9463,
   9511,9547,9601,9613,9631,9643,9661,9697,9721,9733,9781,9787,9811,9817,9871,9883,9901,9907,
   9931,9967,9973,10093,10111,10141,10177,10243,10273,10303,10321,10333,10357,10453,10477,10501,10513,10531,
   10567,10597,10627,10651,10657,10663,10687,10711,10723,10753,10771,10831,10837,10861,10867,10891,10903,10957,
   10987,10993,11047,11071,11113,11131,11161,11173,11197,11251,11257,11311,11317,11353,11383,11437,11443,11467,
   11497,11503,11527,11551,11587,11617,11677,11701,11731,11743,11821,11827,11833,11863,11887,11923,11941,11953,
   11971,12007,12037,12043,12073,12097,12157,12163,12211,12241,12253,12277,12301,12343,12373,12391,12421,12433,
   12451,12457,12487,12517,12541,12547,12553,12577,12583,12601,12637,12697,12703,12721,12757,12763,12781,12823,
   12841,12853,12907,12967,12973,13003,13033,13063,13093,13147,13171,13177,13183,13267,13291,13297,13381,13411,
   13417,13441,13477,13513,13537,13567,13591,13597,13627,13681,13687,13693,13711,13723,13807,13831,13873,13903,
   13921,13933,13963,14011,14071,14083,14107,14173,14197,14221,14251,14281,14293,14323,14341,14401,14407,14431,
   14437,14461,14503,14533,14557,14563,14593,14683,14713,14731,14737,14767,14797,14821,14827,14851,14887,14923,
   14947,14983,15013,15031,15073,15091,15121,15187,15193,15217,15241,15271,15277,15307,15313,15331,15361,15373,
   15391,15427,15451,15493,15511,15541,15583,15601,15607,15643,15661,15667,15727,15733,15787,15817,15823,15901,
   15907,15913,15937,15973,15991,16033,16057,16063,16087,16111,16141,16231,16267,16273,16333,16363,16381,16411,
   16417,16447,16453,16477,16561,16567,16573,16603,16633,16651,16657,16741,16747,16831,16843,16903,16921,16927,
   16963,16981,16987,16993,17011,17041,17047,17053,17077,17107,17137,17167,17191,17257,17293,17317,17341,17377,
   17383,17401,17431,17443,17467,17491,17497,17551,17581,17623,17683,17707,17737,17761,17791,17827,17851,17863,
   17881,17911,17923,17971,17977,18013,18043,18061,18097,18127,18133,18181,18211,18217,18253,18301,18307,18313,
   18367,18397,18433,18451,18457,18481,18493]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 11000 in
private lemma prime_list : primes = (List.range' 139 (5000-139)).filter allowed := by
  decide +kernel

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 43000 in
private lemma more_list : more = (List.range' 5000 (18500-5000)).filter allowed := by
  decide +kernel

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) || T%(M-T) != 2%(M-T)

private def row (v T M : ℕ) (l : List ℕ) : Bool :=
  l.all fun s => decide (s ≤ v) || last (T*(s+1)) (M*s)

private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (M ≤ T) || decide (2*10^21*(M-T)^2 ≤ M*T^2) ||
    (row v T M primes && (decide (2*10^21 ≤ M*5000^2) || row v T M more))
  | k+1, v, T, M => primes.all fun p => decide (p ≤ v) ||
    decide (T*(p+1)^(k+3) ≤ M*p^(k+3)) || decide (2*10^21 ≤ M*p^(k+3)) ||
    walk k p (T*(p+1)) (M*p)

private def residueRows : Bool :=
  primes.all fun p => decide (165 ≤ p) || walk 2 p (1151557*(p+1)) (1170450*p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma certificate₁ : residueRows = true := by decide +kernel

private lemma candidate {x : ℕ} (xp : x.Prime) (lo : 139 ≤ x) (hi : x < 18500)
    (h3 : ¬ 3 ∣ x+1) (h5 : ¬ 5 ∣ x+1) (h17 : ¬ 17 ∣ x+1) :
    (x < 5000 → x ∈ primes) ∧ (5000 ≤ x → x ∈ more) := by
  have cop := (xp.coprime_factorial_of_lt (show 137 < x by omega)).gcd_eq_one
  have c₃ : (x+1)%3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have c₅ : (x+1)%5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
  have c₁₇ : (x+1)%17 ≠ 0 := fun h => h17 (Nat.dvd_of_mod_eq_zero h)
  have good : allowed x = true := by simp [allowed,cop,c₃,c₅,c₁₇]
  rw [prime_list,more_list,List.mem_filter,List.mem_filter]
  constructor
  · exact fun h => ⟨List.mem_range'.mpr ⟨x-139,by omega,by omega⟩,good⟩
  exact fun h => ⟨List.mem_range'.mpr ⟨x-5000,by omega,by omega⟩,good⟩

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

private lemma terminal {T M s : ℕ} (eq : T*(s+1) = M*s+2) (hd : T < M)
    (chk : last T M = true) : False := by
  have ht := Nat.mul_le_mul_right s hd.le
  have he : T = (M-T)*s+2 := by rw [Nat.sub_mul]; rw [mul_add,mul_one] at eq; omega
  have hr : T%(M-T) = 2%(M-T) := by
    conv_lhs => lhs; rw [he]
    rw [Nat.mul_add_mod_self_left]
  simp only [last,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at chk
  exact chk.resolve_left hd.not_ge hr
private lemma terminal_row {T M s t : ℕ} (eq : T*(s+1)*(t+1) = M*s*t+2)
    (hd : T*(s+1) < M*s) (size : M*s*t < 2*10^21) (st : s+2 ≤ t)
    (row_s : (s < 5000 → s ∈ primes) ∧ (5000 ≤ s → s ∈ more))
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
  apply terminal eq hd
  by_cases small : s < 5000
  · exact (h.1 s (row_s.1 small)).resolve_left (by omega)
  have hi : M*5000^2 < 2*10^21 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 5000 ≤ s by omega) _)).trans_lt hsm
  exact (h.2.resolve_left hi.not_ge s (row_s.2 (by omega))).resolve_left (by omega)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 8000 in
private lemma avoid (cert : residueRows = true)
    {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (_tp : t.Prime)
    (hp : 139 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (pm : p < 165)
    (hd : 1151557*(p+1)*(q+1)*(r+1)*(s+1) < 1170450*p*q*r*s)
    (size : 1170450*p*q*r*s*t < 2*10^21)
    (eq : 1151557*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) = 1170450*p*q*r*s*t+2) : False := by
  have ab : 1170450*p*q*r*s*t < 1151557*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by rw [eq]; omega
  have rlim : r < 5000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1170450) (show 139 ≤ p by omega)) (show 139 ≤ q by omega)) (show 5000 ≤ r by omega)) (show 5000 ≤ s by omega)) (show 5000 ≤ t by omega)
    exact (show ¬1170450*139*139*5000^3 < 2*10^21 by decide) (h.trans_lt size)
  have slim : s < 18500 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1170450 hp)
      (lower hp pm pq qr hd)) hh) (show 18500 ≤ t by omega)
    rw [← mul_assoc] at h
    exact (show ¬1170450*139*194^2*18500^2 < 2*10^21 by decide) (h.trans_lt size)
  have h3 : ¬3 ∣ 1151557*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    decide
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at h3
  obtain ⟨⟨⟨⟨⟨_,p3⟩,q3⟩,r3⟩,s3⟩,_⟩ := h3
  have h5 : ¬5 ∣ 1151557*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    decide
  simp only [(show Nat.Prime 5 by decide).dvd_mul,not_or] at h5
  obtain ⟨⟨⟨⟨⟨_,p5⟩,q5⟩,r5⟩,s5⟩,_⟩ := h5
  have h17 : ¬17 ∣ 1151557*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    decide
  simp only [(show Nat.Prime 17 by decide).dvd_mul,not_or] at h17
  obtain ⟨⟨⟨⟨⟨_,p17⟩,q17⟩,r17⟩,s17⟩,_⟩ := h17
  have mp := candidate pp (by omega) (by omega) p3 p5 p17
  have mq := candidate qp (by omega) (by omega) q3 q5 q17
  have mr := candidate rp (by omega) (by omega) r3 r5 r17
  have ms := candidate sp (by omega) (by omega) s3 s5 s17
  have a1 : walk 2 p (1151557*(p+1)) (1170450*p) = true := by
    rw [residueRows,List.all_eq_true] at cert
    have c := cert p (mp.1 (by omega))
    simpa only [Bool.or_eq_true,decide_eq_true_eq,pm.not_ge,false_or] using c
  have a2 : walk 1 q (1151557*(p+1)*(q+1)) (1170450*p*q) = true := by
    apply advance (v := p) (T := 1151557*(p+1)) (M := 1170450*p)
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
  have a3 : walk 0 r (1151557*(p+1)*(q+1)*(r+1)) (1170450*p*q*r) = true := by
    apply advance (v := q) (T := 1151557*(p+1)*(q+1)) (M := 1170450*p*q)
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
  exact terminal_row eq hd size st ms rs a3

set_option maxHeartbeats 2300000 in
private lemma squarefree (cert : residueRows = true)
    {p q r s t B S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (profile : Profile B S)
    (cases : (B = 585225 ∧ S = 1151557 ∧ (p = 109 ∨ 139 ≤ p) ∧ p < 165) ∨
      (B = 2926125 ∧ S = 5794932))
    (size : B*p*q*r*s*t < 10^21) (hw : (B*p*q*r*s*t).Weird)
    (prim : ∀ d ∈ (B*p*q*r*s*t).properDivisors, d.Deficient) : False := by
  have dp : 585225 ∣ B := by
    rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have bp : 0 < B := by unfold Profile at profile; omega
  have ds : 585225*p*q*r*s*t ∣ B*p*q*r*s*t := by
    iterate 5 apply Nat.mul_dvd_mul _ (dvd_refl _)
    exact dp
  have total := total_sigma pp qp rp sp tp hp pq qr rs st profile
  apply represent pp qp rp sp tp hp pq qr rs st (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bp) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)) ds size hw
  · rw [total]
    exact dvd_mul_of_dvd_right (show 2 ∣ t+1 by
      have ht := tp.eq_two_or_odd.resolve_left (by omega)
      omega) _
  · rw [total]
    have fp : ¬ p ∣ B :=
    prime_free pp (by omega) profile
    have fq : ¬ q ∣ B*p :=
    fresh qp (prime_free qp (by omega) profile) pp.pos (by omega)
    have fr : ¬ r ∣ B*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
    have fs : ¬ s ∣ B*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
    have hd := proper_bound (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bp) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)) prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bp) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) tp.one_lt (dvd_refl _)
    rw [append_prime sp fs,
    append_prime rp fr,
    append_prime qp fq,
    append_prime pp fp,normal profile] at hd
    intro eq
    have sz := Nat.mul_lt_mul_of_pos_left size (show 0 < 2 by decide)
    simp only [← mul_assoc] at hd sz eq
    rcases cases with ⟨rfl,rfl,ep,pm⟩|⟨rfl,rfl⟩
    · rcases ep with rfl|lo
      · have h₅ : 5 ∣ 1151557*(109+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
          iterate 4 apply dvd_mul_of_dvd_left
          decide
        have hb : 5 ∣ 2*585225*109*q*r*s*t := by
          iterate 5 apply dvd_mul_of_dvd_left
          decide
        rw [eq,Nat.dvd_add_right hb] at h₅
        exact (show ¬5 ∣ 2 by decide) h₅
      exact avoid cert pp qp rp sp tp lo pq qr rs st pm hd sz eq
    · have h₃ : 3 ∣ 5794932*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
        repeat apply dvd_mul_of_dvd_left
        decide
      have hb : 3 ∣ 2*2926125*p*q*r*s*t := by
        iterate 5 apply dvd_mul_of_dvd_left
        decide
      rw [eq,Nat.dvd_add_right hb] at h₃
      exact (show ¬3 ∣ 2 by decide) h₃
  rw [total]
  have hpos : 0 < p*(q*(r*(s*t))) :=
    Nat.mul_pos pp.pos (Nat.mul_pos qp.pos (Nat.mul_pos rp.pos (Nat.mul_pos sp.pos tp.pos)))
  simp only [mul_assoc]
  have h1 := step (show 1*1 ≤ 1*1 by decide) hp
  have h2 := step h1 (show 109 ≤ q by omega)
  have h3 := step h2 (show 109 ≤ r by omega)
  have h4 := step h3 (show 109 ≤ s by omega)
  have h5 := step h4 (show 109 ≤ t by omega)
  have h6 : 109^5*((p+1)*((q+1)*((r+1)*((s+1)*((t+1)))))) ≤ 110^5*(p*(q*(r*(s*(t))))) := by
    simpa only [one_mul,pow_succ,pow_zero,mul_one,mul_assoc,mul_left_comm,mul_comm] using h5
  rcases cases with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩ <;> omega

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

private lemma sigma_powers {p q r s t i j k l m : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (sum : i+j+k+l+m = 6) :
    sigma 1 (585225*p^i*q^j*r^k*s^l*t^m) = 1151557*weight p i*weight q j*weight r k*weight s l*weight t m := by
  have profile : Profile 585225 1151557 := .inl ⟨rfl,rfl⟩
  have fp : ¬ p ∣ 585225 :=
    prime_free pp (by omega) profile
  have fq : ¬ q ∣ 585225*p^i :=
    prime_step qp (prime_free qp (by omega) profile) pp.pos (by omega)
  have fr : ¬ r ∣ 585225*p^i*q^j :=
    prime_step rp (prime_step rp (prime_free rp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 585225*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (prime_free sp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 585225*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (prime_free tp (by omega) profile) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  rw [sigma_step tp ft hm (by omega),
    sigma_step sp fs hl (by omega),
    sigma_step rp fr hk (by omega),
    sigma_step qp fq hj (by omega),
    sigma_step pp fp hi (by omega),normal profile]

private lemma triple_mod {p : ℕ} (pp : p.Prime) (hp : 109 ≤ p) : (p+1)%3 = 0 ∨ (p+1)%3 = 2 := by
  have h : ¬3 ∣ p := by
    rw [Nat.dvd_prime pp]
    omega
  omega

private lemma four_mod {a b c d z : ℕ} (ma : (a+1)%3 = 0 ∨ (a+1)%3 = 2)
    (mb : (b+1)%3 = 0 ∨ (b+1)%3 = 2)
    (mc : (c+1)%3 = 0 ∨ (c+1)%3 = 2)
    (md : (d+1)%3 = 0 ∨ (d+1)%3 = 2) :
    (1151557*((a+1)*(b+1)*(c+1)*(d+1))*(z^2+z+1))%3 ≠ 2 := by
  have h : (z^2+z+1)%3 = 0 ∨ (z^2+z+1)%3 = 1 := by
    rw [Nat.add_mod, Nat.add_mod (z^2),Nat.pow_mod]
    rcases (show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega) with h|h|h <;> rw [h] <;> decide
  have prod : ((a+1)*(b+1)*(c+1)*(d+1))%3 = 0 ∨ ((a+1)*(b+1)*(c+1)*(d+1))%3 = 1 := by
    rw [Nat.mul_mod,Nat.mul_mod ((a+1)*(b+1)),Nat.mul_mod (a+1)]
    rcases ma with ma|ma <;> rcases mb with mb|mb <;> rcases mc with mc|mc <;>
      rcases md with md|md <;> rw [ma,mb,mc,md] <;> decide
  rw [Nat.mul_mod,Nat.mul_mod 1151557]
  rcases prod with hp|hp <;> rcases h with h|h <;> rw [hp,h] <;> decide

private lemma extra {V W z : ℕ} (hz : 109 ≤ z) (ew : 2 ∣ W)
    (md : (1151557*W*(z^2+z+1))%3 ≠ 2)
    (hd : 1151557*W*(z+1) < 2*(585225*V*z)) :
    2 ∣ 1151557*W*(z^2+z+1) ∧
    1151557*W*(z^2+z+1) ≠ 2*(585225*V*z^2)+2 ∧
    1151557*W*(z^2+z+1) < 2*(585225*V*z^2)+560000*(V*z) := by
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ew _) _,?_,?_⟩
  · have h : 3 ∣ 2*(585225*V*z^2) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    omega
  have h₁ : 1151557*W < 2*(585225*V) := by
    by_contra! bad
    rw [← mul_assoc] at hd
    exact hd.not_ge (Nat.mul_le_mul bad (Nat.le_succ z))
  have h₂ : 2*(585225*V) ≤ 560000*(V*z) := by
    have h := Nat.mul_le_mul_left V hz
    omega
  calc
    _ = 1151557*W*(z+1)*z+1151557*W := by ring
    _ ≤ 2*(585225*V*z)*z+1151557*W := Nat.add_le_add_right (Nat.mul_le_mul_right z hd.le) _
    _ < 2*(585225*V*z)*z+560000*(V*z) := Nat.add_lt_add_left (h₁.trans_le h₂) _
    _ = _ := by ring

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8000 in
private lemma repeated {p q r s t i j k l m : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (sum : i+j+k+l+m = 6)
    (size : 585225*p^i*q^j*r^k*s^l*t^m < 10^21) (hw : (585225*p^i*q^j*r^k*s^l*t^m).Weird)
    (prim : ∀ d ∈ (585225*p^i*q^j*r^k*s^l*t^m).properDivisors, d.Deficient) : False := by
  have pos : 0 < 585225*p^i*q^j*r^k*s^l*t^m := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  have many : i = 2 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ m = 1 ∨
      i = 1 ∧ j = 2 ∧ k = 1 ∧ l = 1 ∧ m = 1 ∨
      i = 1 ∧ j = 1 ∧ k = 2 ∧ l = 1 ∧ m = 1 ∨
      i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 2 ∧ m = 1 ∨
      i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ m = 2 := by omega
  have dv : 585225*p*q*r*s*t ∣ 585225*p^i*q^j*r^k*s^l*t^m := by
    have aux {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 585225) (aux hi)) (aux hj)) (aux hk)) (aux hl)) (aux hm)
  have hd : 1151557*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 2*(585225*p*q*r*s*t) := by
    rw [← total_sigma pp qp rp sp tp hp pq qr rs st (show Profile 585225 1151557 from .inl ⟨rfl,rfl⟩)]
    rcases many with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)) pp.one_lt
        (by simp only [sq,pow_one,mul_assoc,mul_left_comm,mul_comm,dvd_refl])
    · exact proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)) qp.one_lt
        (by simp only [sq,pow_one,mul_assoc,mul_left_comm,mul_comm,dvd_refl])
    · exact proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)) rp.one_lt
        (by simp only [sq,pow_one,mul_assoc,mul_left_comm,mul_comm,dvd_refl])
    · exact proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)) sp.one_lt
        (by simp only [sq,pow_one,mul_assoc,mul_left_comm,mul_comm,dvd_refl])
    · exact proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) (tp.pos)) tp.one_lt
        (by simp only [sq,pow_one,mul_assoc,mul_left_comm,mul_comm,dvd_refl])
  have hsig := sigma_powers pp qp rp sp tp hp pq qr rs st hi hj hk hl hm sum
  suffices c : 2 ∣ sigma 1 (585225*p^i*q^j*r^k*s^l*t^m) ∧
      sigma 1 (585225*p^i*q^j*r^k*s^l*t^m) ≠ 2*(585225*p^i*q^j*r^k*s^l*t^m)+2 ∧
      sigma 1 (585225*p^i*q^j*r^k*s^l*t^m) < 2*(585225*p^i*q^j*r^k*s^l*t^m)+560000*(p*q*r*s*t) from
    represent pp qp rp sp tp hp pq qr rs st pos dv size hw c.1 c.2.1 c.2.2
  rw [hsig]
  have mp := triple_mod pp (by omega)
  have mq := triple_mod qp (by omega)
  have mr := triple_mod rp (by omega)
  have ms := triple_mod sp (by omega)
  have mt := triple_mod tp (by omega)
  rcases many with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have hw₁ : 2 ∣ (q+1)*(r+1)*(s+1)*(t+1) := by
      exact dvd_mul_of_dvd_right (show 2 ∣ t+1 by
        have h := tp.eq_two_or_odd.resolve_left (by omega)
        omega) _
    have h := extra (V := q*r*s*t) (show 109 ≤ p by omega) hw₁
      (four_mod mq mr ms mt) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hd)
    simpa only [weight,ite_true,show ¬ (2:ℕ) = 1 by decide,ite_false,
      mul_assoc,mul_comm,mul_left_comm,add_comm,add_assoc,add_left_comm,pow_one,sq] using h
  · have hw₁ : 2 ∣ (p+1)*(r+1)*(s+1)*(t+1) := by
      exact dvd_mul_of_dvd_right (show 2 ∣ t+1 by
        have h := tp.eq_two_or_odd.resolve_left (by omega)
        omega) _
    have h := extra (V := p*r*s*t) (show 109 ≤ q by omega) hw₁
      (four_mod mp mr ms mt) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hd)
    simpa only [weight,ite_true,show ¬ (2:ℕ) = 1 by decide,ite_false,
      mul_assoc,mul_comm,mul_left_comm,add_comm,add_assoc,add_left_comm,pow_one,sq] using h
  · have hw₁ : 2 ∣ (p+1)*(q+1)*(s+1)*(t+1) := by
      exact dvd_mul_of_dvd_right (show 2 ∣ t+1 by
        have h := tp.eq_two_or_odd.resolve_left (by omega)
        omega) _
    have h := extra (V := p*q*s*t) (show 109 ≤ r by omega) hw₁
      (four_mod mp mq ms mt) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hd)
    simpa only [weight,ite_true,show ¬ (2:ℕ) = 1 by decide,ite_false,
      mul_assoc,mul_comm,mul_left_comm,add_comm,add_assoc,add_left_comm,pow_one,sq] using h
  · have hw₁ : 2 ∣ (p+1)*(q+1)*(r+1)*(t+1) := by
      exact dvd_mul_of_dvd_right (show 2 ∣ t+1 by
        have h := tp.eq_two_or_odd.resolve_left (by omega)
        omega) _
    have h := extra (V := p*q*r*t) (show 109 ≤ s by omega) hw₁
      (four_mod mp mq mr mt) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hd)
    simpa only [weight,ite_true,show ¬ (2:ℕ) = 1 by decide,ite_false,
      mul_assoc,mul_comm,mul_left_comm,add_comm,add_assoc,add_left_comm,pow_one,sq] using h
  · have hw₁ : 2 ∣ (p+1)*(q+1)*(r+1)*(s+1) := by
      exact dvd_mul_of_dvd_right (show 2 ∣ s+1 by
        have h := sp.eq_two_or_odd.resolve_left (by omega)
        omega) _
    have h := extra (V := p*q*r*s) (show 109 ≤ t by omega) hw₁
      (four_mod mp mq mr ms) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hd)
    simpa only [weight,ite_true,show ¬ (2:ℕ) = 1 by decide,ite_false,
      mul_assoc,mul_comm,mul_left_comm,add_comm,add_assoc,add_left_comm,pow_one,sq] using h

private lemma bounded (cert : residueRows = true)
    {p q r s t i j k l m : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (cases : p = 109 ∨ 139 ≤ p) (pm : p < 165)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (size : 585225*p^i*q^j*r^k*s^l*t^m < 10^21)
    (hw : (585225*p^i*q^j*r^k*s^l*t^m).Weird)
    (prim : ∀ d ∈ (585225*p^i*q^j*r^k*s^l*t^m).properDivisors, d.Deficient) : False := by
  have pos : 0 < 585225*p^i*q^j*r^k*s^l*t^m := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  have div : 585225*p*q*r*s*t ∣ 585225*p^i*q^j*r^k*s^l*t^m := by
    have aux {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 585225) (aux hi)) (aux hj)) (aux hk)) (aux hl)) (aux hm)
  have vol : 243^5 ≤ p*q*r*s*t := tail_volume pp qp rp sp tp hp pq qr rs st
    (show Profile 585225 1151557 from .inl ⟨rfl,rfl⟩) (by decide) pos prim div
  have cap : i+j+k+l+m < 7 := by
    by_contra! sum
    have lower {a b : ℕ} (ha : 109 ≤ a) (hb : 0 < b) : a*109^(b-1) ≤ a^b := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [Nat.succ_sub_one,pow_succ']
      exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left ha _)
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 585225) (lower (show 109 ≤ p by omega) hi)) (lower (show 109 ≤ q by omega) hj)) (lower (show 109 ≤ r by omega) hk)) (lower (show 109 ≤ s by omega) hl)) (lower (show 109 ≤ t by omega) hm)
    have h₁ : 109^2 ≤ 109^((i-1)+(j-1)+(k-1)+(l-1)+(m-1)) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 109)
        (show 2 ≤ (i-1)+(j-1)+(k-1)+(l-1)+(m-1) by omega)
    have high := Nat.mul_le_mul (Nat.mul_le_mul_left 585225 vol) h₁
    apply (show ¬585225*243^5*109^2 < 10^21 by decide)
    apply high.trans_lt
    apply lt_of_le_of_lt _ (low.trans_lt size)
    simp only [pow_add,mul_assoc,mul_left_comm,mul_comm,le_refl]
  by_cases hsum : i+j+k+l+m = 6
  · exact repeated pp qp rp sp tp hp pq qr rs st hi hj hk hl hm hsum size hw prim
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ m = 1 := by omega
  simp only [pow_one] at size hw prim
  exact squarefree cert pp qp rp sp tp hp pq qr rs st
    (show Profile 585225 1151557 from .inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl,cases,pm⟩) size hw prim

private lemma middle (cert : residueRows = true)
    {p q r s t i j k l m : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 109 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (size : 2926125*p^i*q^j*r^k*s^l*t^m < 10^21)
    (hw : (2926125*p^i*q^j*r^k*s^l*t^m).Weird)
    (prim : ∀ d ∈ (2926125*p^i*q^j*r^k*s^l*t^m).properDivisors, d.Deficient) : False := by
  have pos : 0 < 2926125*p^i*q^j*r^k*s^l*t^m := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  have div : 2926125*p*q*r*s*t ∣ 2926125*p^i*q^j*r^k*s^l*t^m := by
    have aux {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 2926125) (aux hi)) (aux hj)) (aux hk)) (aux hl)) (aux hm)
  have profile : Profile 2926125 5794932 := .inr (.inl ⟨rfl,rfl⟩)
  have vol : 404^5 ≤ p*q*r*s*t := tail_volume pp qp rp sp tp hp pq qr rs st profile (by decide) pos prim div
  have extras : i+j+k+l+m ≤ 5 := by
    by_contra! sum
    have lower {a b : ℕ} (ha : 109 ≤ a) (hb : 0 < b) : a*109^(b-1) ≤ a^b := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [Nat.succ_sub_one,pow_succ']
      exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left ha _)
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2926125) (lower (show 109 ≤ p by omega) hi)) (lower (show 109 ≤ q by omega) hj)) (lower (show 109 ≤ r by omega) hk)) (lower (show 109 ≤ s by omega) hl)) (lower (show 109 ≤ t by omega) hm)
    have h₁ : 109 ≤ 109^((i-1)+(j-1)+(k-1)+(l-1)+(m-1)) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 109)
        (show 1 ≤ (i-1)+(j-1)+(k-1)+(l-1)+(m-1) by omega)
    have high := Nat.mul_le_mul (Nat.mul_le_mul_left (2926125) vol) h₁
    apply (show ¬2926125*404^5*109 < 10^21 by decide)
    apply high.trans_lt
    apply lt_of_le_of_lt _ (low.trans_lt size)
    simp only [pow_add,mul_assoc,mul_left_comm,mul_comm,le_refl]
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ m = 1 := by omega
  simp only [pow_one] at size hw prim
  exact squarefree cert pp qp rp sp tp hp pq qr rs st profile (.inr ⟨rfl,rfl⟩) size hw prim

private lemma snoc {α β : Type} {R : α → β → Prop} {l : List α} {s : List β}
    {a : α} {b : β} (h : List.Forall₂ R l s) (hab : R a b) :
    List.Forall₂ R (l ++ [a]) (s ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih


private lemma gap {p : ℕ} (pp : p.Prime) (hp : 109 ≤ p) (n₁ : p ≠ 113) (n₂ : p ≠ 127)
    (n₃ : p ≠ 131) (n₄ : p ≠ 137) : p = 109 ∨ 139 ≤ p := by
  have h : ∀ i : Fin 139, 109 ≤ i.val → i.val.Prime →
      i.val = 109 ∨ i.val = 113 ∨ i.val = 127 ∨ i.val = 131 ∨ i.val = 137 := by decide +kernel
  by_cases hh : p < 139
  · have z := h ⟨p,hh⟩ hp pp
    simp only at z
    omega
  omega

end Tail109

open Tail109 in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro cases xs ys ⟨hxs,hys,hlen⟩ sorted
  obtain ⟨a113,a127,a131,a137,a165,a183⟩ := cases
  obtain ⟨⟨p,i⟩,ys₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,j⟩,ys₃,rfl,h₃⟩ := List.length_eq_succ_iff.mp h₄
  obtain ⟨⟨r,k⟩,⟨s,l⟩,⟨t,m⟩,rfl⟩ := List.length_eq_three.mp h₃
  simp only [List.foldr] at hys
  obtain ⟨hp,hp',pp,op,hi,pq,rest⟩ := hys
  dsimp only
  intro bound hw prim
  have n₁ : p ≠ 113 := by
    intro e
    have h := a113 (xs ++ [(p,i)]) [(q,j),(r,k),(s,l),(t,m)]
      ⟨snoc hxs (a := (113,1,false)) ⟨pp,e.symm,hi,by simp⟩,⟨by omega,rest⟩,rfl⟩
    rw [List.append_assoc] at h
    exact h sorted bound hw prim
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨pa,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨pb,rfl,hb,_⟩,
    ⟨⟨c,ec⟩,_,⟨pc,rfl,_,hc⟩,rfl,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ea := ha trivial
  change 2 ≤ eb at hb
  obtain rfl : 2 = ec := hc trivial
  by_cases ce : eb = 2
  · subst eb
    by_cases big : 165 ≤ p
    · exact a165 [(3,4),(5,2),(17,2)] [(p,i),(q,j),(r,k),(s,l),(t,m)]
        ⟨by decide,⟨big,hp',pp,op,hi,pq,rest⟩,rfl⟩ sorted bound hw prim
    have n₂ : p ≠ 127 := by
      intro e
      subst p
      exact a127 [(3,4),(5,2),(17,2),(127,i)] [(q,j),(r,k),(s,l),(t,m)]
        ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨pc,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pp,rfl,hi,by simp⟩ .nil))),
          ⟨pq,rest⟩,rfl⟩ sorted bound hw prim
    have n₃ : p ≠ 131 := by
      intro e
      subst p
      exact a131 [(3,4),(5,2),(17,2),(131,i)] [(q,j),(r,k),(s,l),(t,m)]
        ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨pc,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pp,rfl,hi,by simp⟩ .nil))),
          ⟨pq,rest⟩,rfl⟩ sorted bound hw prim
    have n₄ : p ≠ 137 := by
      intro e
      subst p
      exact a137 [(3,4),(5,2),(17,2),(137,i)] [(q,j),(r,k),(s,l),(t,m)]
        ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨pc,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pp,rfl,hi,by simp⟩ .nil))),
          ⟨pq,rest⟩,rfl⟩ sorted bound hw prim
    obtain ⟨_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl,st,_,tp,_,hm,_⟩ := rest
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc] at bound hw prim
    exact bounded certificate₁ pp qp rp sp tp hp pq qr rs st (gap pp hp n₁ n₂ n₃ n₄)
      (by omega) hi hj hk hl hm bound hw prim
  by_cases big : 183 ≤ p
  · exact a183 [(3,4),(5,eb),(17,2)] [(p,i),(q,j),(r,k),(s,l),(t,m)]
      ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,by change 3 ≤ eb; omega,by simp⟩
        (.cons ⟨pc,rfl,le_rfl,fun _ => rfl⟩ .nil)),
        ⟨big,hp',pp,op,hi,pq,rest⟩,rfl⟩ sorted bound hw prim
  obtain ⟨_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl,st,_,tp,_,hm,_⟩ := rest
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at bound hw prim
  rw [show 3^4*5^eb*17^2 = 23409*5^eb by ring] at bound hw prim
  by_cases e : eb = 3
  · subst eb
    exact middle certificate₁ pp qp rp sp tp hp pq qr rs st hi hj hk hl hm bound hw prim
  have pos : 0 < 23409*5^eb*p^i*q^j*r^k*s^l*t^m :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) eb)) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  apply force_five pp qp rp sp tp hp pq qr rs st (by omega) pos bound prim
  have aux {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 23409) (Nat.pow_dvd_pow 5 (show 4 ≤ eb by omega))) (aux hi)) (aux hj)) (aux hk)) (aux hl)) (aux hm)
