import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H2_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- The first proper prefix through t has divisor sum below twice itself.
This gives t ≥ 505 and t ≥ 1056 if r ≤ 270. Either estimate suffices to exclude
all repeated factors after 27225 other than a single extra factor 11.
A proper-divisor sum for the excess comes from a translated interval starting
at 23, with small even values checked separately. Excesses 2 and 22 would
force the 27225 prefix and strong congruence conditions. A pruned search
checks that no eligible fifth prime gives the required remainder. -/
namespace SixPrimes127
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

private def initial : List ℕ := [1,3,5,9,11,15,25,33]

private def Window (b u : ℕ) : Prop := ∀ t, 23 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 27225 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 33 79 := by
  have cert : ∀ t : Fin 80, 23 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 27225 ∧ i ≤ 33 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 27225 ∧ 26351 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 27225 ∧ d + 22 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 27224 26351 := by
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

private lemma initial_span : Window 27224 26351 :=
  extend (ds := [45,55,75,99,121,165,225,275,363,495,605,825,1089,1815,2475,3025,5445,9075]) start (by decide)

private lemma low : Span (Rep 27225) 23 26351 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma small {x : ℕ} (hx : x < 23) (even : 2 ∣ x)
    (h2 : x ≠ 2) (h22 : x ≠ 22) : Rep 27225 x := by
  have check : ∀ t : Fin 23, 2 ∣ t.val → t.val ≠ 2 → t.val ≠ 22 →
      reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 27225 := by decide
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

private lemma sum225 : sigma 1 225 = 403 := by
  rw [sigma_one_apply,show Nat.divisors 225 = {1,3,5,9,15,25,45,75,225} by decide +kernel]
  decide +kernel

private lemma sum121 : sigma 1 121 = 133 := by
  rw [sigma_one_apply,show Nat.divisors 121 = {1,11,121} by decide +kernel]
  decide +kernel

private lemma sum1331 : sigma 1 1331 = 1464 := by
  rw [sigma_one_apply,show Nat.divisors 1331 = {1,11,121,1331} by decide +kernel]
  decide +kernel

private lemma normal : sigma 1 27225 = 53599 :=
  sigma_mul sum225 sum121 (by decide) (by decide) (by decide)

private lemma extra : sigma 1 299475 = 589992 :=
  sigma_mul sum225 sum1331 (by decide) (by decide) (by decide)

private lemma prime_free {p F : ℕ} (pp : p.Prime) (hp : 127 ≤ p) (hF : F = 27225 ∨ F = 299475) :
    ¬ p ∣ F := by
  have h : ¬ p ∣ 27225 := by
    rw [show 27225 = 15*15*121 by decide,pp.dvd_mul,pp.dvd_mul]
    have h₁ := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 15) (show 15 < p by omega)
    have h₂ := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 121) (show 121 < p by omega)
    exact not_or_intro (not_or_intro h₁ h₁) h₂
  rcases hF with rfl|rfl
  · exact h
  · exact fresh pp h (by decide : 0 < 11) (by omega)

private lemma step {a p V W D E : ℕ} (h : W*D ≤ E*V) (ha : a ≤ p) :
    W*(p+1)*(D*a) ≤ E*(a+1)*(V*p) := by
  have H : (p+1)*a ≤ (a+1)*p := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm p]
    simpa only [one_mul] using Nat.add_le_add_left ha (a*p)
  rw [mul_mul_mul_comm W, mul_mul_mul_comm E]
  exact Nat.mul_le_mul h H

private lemma ratio {p q r s t u a b c d e f : ℕ}
    (ha : a ≤ p) (hb : b ≤ q) (hc : c ≤ r) (hd : d ≤ s) (he : e ≤ t) (hf : f ≤ u) :
    (p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1)*(a*b*c*d*e*f) ≤
      (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)*(p*q*r*s*t*u) := by
  have h1 := step (show 1*1 ≤ 1*1 by decide) ha
  have h2 := step h1 hb
  have h3 := step h2 hc
  have h4 := step h3 hd
  have h5 := step h4 he
  have h6 := step h5 hf
  simpa only [one_mul] using h6

private lemma deficient {p q r s t u : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : p = 127) (pq : 129 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (_tu : t+2 ≤ u) {n : ℕ} (pos : 0 < n) (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (dvd : 27225*p*q*r*s*t*u ∣ n) : 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 54450*p*q*r*s*t := by
  have fp : ¬ p ∣ 27225 :=
    prime_free pp (by omega) (.inl rfl)
  have fq : ¬ q ∣ 27225*p :=
    fresh qp (prime_free qp (by omega) (.inl rfl)) pp.pos (by omega)
  have fr : ¬ r ∣ 27225*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) (.inl rfl)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 27225*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) (.inl rfl)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 27225*p*q*r*s :=
    fresh tp (fresh tp (fresh tp (fresh tp (prime_free tp (by omega) (.inl rfl)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have h := proper_bound pos primitive (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos) rp.pos) sp.pos) tp.pos) up.one_lt dvd
  rw [append_prime tp ft,append_prime sp fs,append_prime rp fr,append_prime qp fq,append_prime pp fp,normal] at h
  simpa only [← mul_assoc, show 2*27225 = 54450 by decide] using h

private lemma tail_size {p q r s t u : ℕ} (hp : p = 127) (pq : 129 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hd : 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 54450*p*q*r*s*t) :
    10^21 ≤ 27225*121*p*q*r*s*t*u := by
  have h : 505 ≤ t := by
    by_contra! ht
    have h1 := step (show 1*1 ≤ 1*1 by decide) (show p ≤ 127 by omega)
    have h2 := step h1 (show q ≤ 505 by omega)
    have h3 := step h2 (show r ≤ 505 by omega)
    have h4 := step h3 (show s ≤ 505 by omega)
    have h5 := step h4 (show t ≤ 505 by omega)
    simp only [one_mul] at h5
    have h6 := Nat.mul_le_mul_left 53599 h5
    have h7 := Nat.mul_lt_mul_of_pos_right hd (by decide : 0 < 127*505*505*505*505)
    have h8 := Nat.mul_le_mul_right (p*q*r*s*t)
      (show 54450*(127*505*505*505*505) ≤ 53599*(128*506*506*506*506) by decide)
    apply (lt_irrefl (53599*(128*506*506*506*506)*(p*q*r*s*t)))
    calc
      _ ≤ 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(127*505*505*505*505) := by
        simpa only [← mul_assoc] using h6
      _ < _ := h7.trans_le (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h8)
  by_cases hs : 270 ≤ r
  · exact (show 10^21 ≤ 27225*121*127*129*270*270*505*505 by decide).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (show 127 ≤ p by omega)) (by omega)) hs) (by omega)) h) (by omega))
  have hb : 1056 ≤ t := by
    by_contra! ht
    have h1 := step (show 1*1 ≤ 1*1 by decide) (show p ≤ 127 by omega)
    have h2 := step h1 (show q ≤ 270 by omega)
    have h3 := step h2 (show r ≤ 270 by omega)
    have h4 := step h3 (show s ≤ 1056 by omega)
    have h5 := step h4 (show t ≤ 1056 by omega)
    simp only [one_mul] at h5
    have h6 := Nat.mul_le_mul_left 53599 h5
    have h7 := Nat.mul_lt_mul_of_pos_right hd (by decide : 0 < 127*270*270*1056*1056)
    have h8 := Nat.mul_le_mul_right (p*q*r*s*t)
      (show 54450*(127*270*270*1056*1056) ≤ 53599*(128*271*271*1057*1057) by decide)
    apply (lt_irrefl (53599*(128*271*271*1057*1057)*(p*q*r*s*t)))
    calc
      _ ≤ 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(127*270*270*1056*1056) := by
        simpa only [← mul_assoc] using h6
      _ < _ := h7.trans_le (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h8)
  exact (show 10^21 ≤ 27225*121*127*129*129*129*1056*1056 by decide).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (show 127 ≤ p by omega)) (by omega)) (by omega)) (by omega)) hb) (by omega))

private lemma powers {p q r s t u e i j k l m n : ℕ} (hp : p = 127) (pq : 129 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hs : 10^21 ≤ 27225*121*p*q*r*s*t*u) (bound : 225*11^e*p^i*q^j*r^k*s^l*t^m*u^n < 10^21) :
    e ≤ 3 ∧ i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ m = 1 ∧ n = 1 := by
  have gap : 121 ≤ 11^(e-2)*p^(i-1)*q^(j-1)*r^(k-1)*s^(l-1)*t^(m-1)*u^(n-1) → False := by
    intro h
    have h₁ := Nat.mul_le_mul_left (27225*p*q*r*s*t*u) h
    have h₂ : 27225*121*p*q*r*s*t*u ≤ 225*11^e*p^i*q^j*r^k*s^l*t^m*u^n := by
      conv_rhs =>
        rw [show e = 2+(e-2) by omega,show i = 1+(i-1) by omega,
            show j = 1+(j-1) by omega,
            show k = 1+(k-1) by omega,
            show l = 1+(l-1) by omega,
            show m = 1+(m-1) by omega,
            show n = 1+(n-1) by omega]
        simp only [pow_add,pow_one]
      convert h₁ using 1 <;> ring
    exact (not_lt.mpr (hs.trans h₂)) bound
  by_contra! h
  apply gap
  have h' : 2 ≤ e-2 ∨ 1 ≤ i-1 ∨ 1 ≤ j-1 ∨ 1 ≤ k-1 ∨ 1 ≤ l-1 ∨ 1 ≤ m-1 ∨ 1 ≤ n-1 := by omega
  have H {a b : ℕ} (ha : 0 < a) : 1 ≤ a^b := pow_pos ha b
  rcases h' with h|h|h|h|h|h|h
  · have h₁ : 121 ≤ 11^(e-2) := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < 11) h)
      decide
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁
      (H (by omega : 0 < p)))
      (H (by omega : 0 < q)))
      (H (by omega : 0 < r)))
      (H (by omega : 0 < s)))
      (H (by omega : 0 < t)))
      (H (by omega : 0 < u)))
  · have h₁ : 121 ≤ p^(i-1) := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < p) h)
      rw [pow_one]; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (H (by omega : 0 < 11))
      h₁)
      (H (by omega : 0 < q)))
      (H (by omega : 0 < r)))
      (H (by omega : 0 < s)))
      (H (by omega : 0 < t)))
      (H (by omega : 0 < u)))
  · have h₁ : 121 ≤ q^(j-1) := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < q) h)
      rw [pow_one]; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (H (by omega : 0 < 11))
      (H (by omega : 0 < p)))
      h₁)
      (H (by omega : 0 < r)))
      (H (by omega : 0 < s)))
      (H (by omega : 0 < t)))
      (H (by omega : 0 < u)))
  · have h₁ : 121 ≤ r^(k-1) := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < r) h)
      rw [pow_one]; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (H (by omega : 0 < 11))
      (H (by omega : 0 < p)))
      (H (by omega : 0 < q)))
      h₁)
      (H (by omega : 0 < s)))
      (H (by omega : 0 < t)))
      (H (by omega : 0 < u)))
  · have h₁ : 121 ≤ s^(l-1) := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < s) h)
      rw [pow_one]; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (H (by omega : 0 < 11))
      (H (by omega : 0 < p)))
      (H (by omega : 0 < q)))
      (H (by omega : 0 < r)))
      h₁)
      (H (by omega : 0 < t)))
      (H (by omega : 0 < u)))
  · have h₁ : 121 ≤ t^(m-1) := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < t) h)
      rw [pow_one]; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (H (by omega : 0 < 11))
      (H (by omega : 0 < p)))
      (H (by omega : 0 < q)))
      (H (by omega : 0 < r)))
      (H (by omega : 0 < s)))
      h₁)
      (H (by omega : 0 < u)))
  · have h₁ : 121 ≤ u^(n-1) := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < u) h)
      rw [pow_one]; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (H (by omega : 0 < 11))
      (H (by omega : 0 < p)))
      (H (by omega : 0 < q)))
      (H (by omega : 0 < r)))
      (H (by omega : 0 < s)))
      (H (by omega : 0 < t)))
      h₁)

private def allowed (a : ℕ) : Bool :=
  a.gcd (Nat.factorial 65) == 1 && (a+1)%3 != 0 && (a+1)%5 != 0

private def primes : List ℕ :=
  [151,157,163,181,193,211,223,241,271,277,283,307,313,331,
    337,367,373,397,421,433,457,463,487,523,541,547,571,577,
    601,607,613,631,643,661,673,691,727,733,751,757,787,811,
    823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,
    1093,1117,1123,1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,1327,
    1381,1423,1447,1453,1471,1483,1531,1543,1567,1597,1621,1627,1657,1663,
    1693,1723,1741,1747,1753,1777,1783,1801,1831,1861,1867,1873,1933,1951,
    1987,1993,2011,2017,2053,2083,2113,2131,2137,2143,2161,2203,2221,2251,
    2281,2287,2293,2311,2341,2347,2371,2377,2383,2437,2467,2473,2503,2521,
    2551,2557,2593]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma prime_list : primes = (List.range' 129 (2600-129)).filter allowed := by
  decide +kernel

/-- T is the running divisor sum and M twice the running integer.
The last prime u would give T=(M−T)u+x, so test the residue of T. -/
private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) || (T%(M-T) != 2%(M-T) && T%(M-T) != 22%(M-T))

private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (M ≤ T) || (decide (2*10^21 ≤ M*2600*2600) &&
      primes.all fun t => decide (t ≤ v) || last (T*(t+1)) (M*t))
  | k+1, v, T, M => primes.all fun p => decide (p ≤ v) ||
    decide (T*(p+1)^(k+3) ≤ M*p^(k+3)) || decide (2*10^21 ≤ M*p^(k+3)) ||
    walk k p (T*(p+1)) (M*p)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma certificate_ok : walk 3 127 (53599*128) (54450*127) = true := by decide +kernel

private lemma candidate {x : ℕ} (xp : x.Prime) (lo : 129 ≤ x) (hi : x < 2600)
    (h3 : ¬ 3 ∣ x+1) (h5 : ¬ 5 ∣ x+1) : x ∈ primes := by
  rw [prime_list,List.mem_filter]
  have cop := (xp.coprime_factorial_of_lt (show 65 < x by omega)).gcd_eq_one
  have c₃ : (x+1)%3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have c₅ : (x+1)%5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
  exact ⟨List.mem_range'.mpr ⟨x-129,by omega,by omega⟩, by simp [allowed,cop,c₃,c₅]⟩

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

private lemma terminal {T M u x : ℕ} (eq : T*(u+1) = M*u+x)
    (hd : T < M) (chk : last T M = true) (small : x = 2 ∨ x = 22) : False := by
  have ht := Nat.mul_le_mul_right u hd.le
  have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; rw [mul_add,mul_one] at eq; omega
  have hr : T%(M-T) = x%(M-T) := by
    conv_lhs => lhs; rw [he]
    rw [Nat.mul_add_mod_self_left]
  simp only [last,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at chk
  rcases small with rfl|rfl
  · exact (chk.resolve_left hd.not_ge).1 hr
  · exact (chk.resolve_left hd.not_ge).2 hr

set_option maxHeartbeats 2500000 in
private lemma avoid {p q r s t u x : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (tp : t.Prime)
    (hp : p = 127) (pq : 129 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) (hd : 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 54450*p*q*r*s*t)
    (size : 54450*p*q*r*s*t*u < 2*10^21) (eq : 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) = 54450*p*q*r*s*t*u+x)
    (small : x = 2 ∨ x = 22) : False := by
  have ab : 54450*p*q*r*s*t*u < 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) := by rw [eq]; exact Nat.lt_add_of_pos_right (by rcases small with rfl|rfl <;> decide)
  have lim : s < 2600 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 54450 (show 127 ≤ p by omega)) (show 129 ≤ q by omega)) (show 129 ≤ r by omega))
      hh) (show 2600 ≤ t by omega)) (show 2600 ≤ u by omega)
    exact (show ¬54450*127*129*129*2600*2600*2600 < 2*10^21 by decide) (h.trans_lt size)
  have h3 : ¬3 ∣ 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    omega
  have h5 : ¬5 ∣ 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) := by
    rw [eq,Nat.dvd_add_right (by
      repeat apply dvd_mul_of_dvd_left
      decide)]
    omega
  simp only [Nat.prime_three.dvd_mul,not_or] at h3
  simp only [(show Nat.Prime 5 by decide).dvd_mul,not_or] at h5
  obtain ⟨⟨⟨⟨⟨⟨_,p3⟩,q3⟩,r3⟩,s3⟩,t3⟩,_⟩ := h3
  obtain ⟨⟨⟨⟨⟨⟨_,p5⟩,q5⟩,r5⟩,s5⟩,t5⟩,_⟩ := h5
  have mq := candidate qp (by omega) (by omega) q3 q5
  have mr := candidate rp (by omega) (by omega) r3 r5
  have ms := candidate sp (by omega) (by omega) s3 s5
  have a2 : walk 2 q (53599*(p+1)*(q+1)) (54450*p*q) = true := by
    apply advance (V := q*r*s*t*u) (W := (q+1)*(r+1)*(s+1)*(t+1)*(u+1)) (by simpa only [hp,show 127+1 = 128 by decide] using certificate_ok : walk 3 p (53599*(p+1)) (54450*p) = true) (by omega) mq
    · simpa only [mul_assoc] using ab
    · simpa only [mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) (show q ≤ q by omega)
      have b2 := step b1 (show q ≤ r by omega)
      have b3 := step b2 (show q ≤ s by omega)
      have b4 := step b3 (show q ≤ t by omega)
      have b5 := step b4 (show q ≤ u by omega)
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 2+3 = 5 by decide] using b5
    · change q^5 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl q) (by omega : q ≤ r)) (by omega : q ≤ s)) (by omega : q ≤ t)) (by omega : q ≤ u))
  have a3 : walk 1 r (53599*(p+1)*(q+1)*(r+1)) (54450*p*q*r) = true := by
    apply advance (V := r*s*t*u) (W := (r+1)*(s+1)*(t+1)*(u+1)) a2 (by omega) mr
    · simpa only [mul_assoc] using ab
    · simpa only [mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) (show r ≤ r by omega)
      have b2 := step b1 (show r ≤ s by omega)
      have b3 := step b2 (show r ≤ t by omega)
      have b4 := step b3 (show r ≤ u by omega)
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 1+3 = 4 by decide] using b4
    · change r^4 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl r) (by omega : r ≤ s)) (by omega : r ≤ t)) (by omega : r ≤ u))
  have a4 : walk 0 s (53599*(p+1)*(q+1)*(r+1)*(s+1)) (54450*p*q*r*s) = true := by
    apply advance (V := s*t*u) (W := (s+1)*(t+1)*(u+1)) a3 (by omega) ms
    · simpa only [mul_assoc] using ab
    · simpa only [mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) (show s ≤ s by omega)
      have b2 := step b1 (show s ≤ t by omega)
      have b3 := step b2 (show s ≤ u by omega)
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 0+3 = 3 by decide] using b3
    · change s^3 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (le_refl s) (by omega : s ≤ t)) (by omega : s ≤ u))
  have df : 53599*(p+1)*(q+1)*(r+1)*(s+1) < 54450*p*q*r*s := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le t)
    exact (Nat.mul_le_mul_left _ (Nat.le_succ t)).trans_lt hd
  rw [walk,Bool.or_eq_true,decide_eq_true_eq] at a4
  have a5 := a4.resolve_left df.not_ge
  rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a5
  have th : t < 2600 := by
    by_contra! hh
    have hh' := Nat.mul_le_mul (Nat.mul_le_mul_left (54450*p*q*r*s) hh) (show 2600 ≤ u by omega)
    exact size.not_ge (a5.1.trans hh')
  have mt := candidate tp (by omega) th t3 t5
  have chk := a5.2 t mt
  simp only [Bool.or_eq_true,decide_eq_true_eq] at chk
  exact terminal eq hd (chk.resolve_left (by omega)) small

private lemma capped {p q r s t u F : ℕ} (hp : p = 127) (pq : 129 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) (hF : 27225 ≤ F)
    (size : F*p*q*r*s*t*u < 10^21) : q < 800 ∧ u < 1045000 := by
  constructor
  · by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hF (show 127 ≤ p by omega)) hh) (show 800 ≤ r by omega))
      (show 800 ≤ s by omega)) (show 800 ≤ t by omega)) (show 800 ≤ u by omega)
    exact (show ¬27225*127*800*800*800*800*800 < 10^21 by decide) (h.trans_lt size)
  by_contra! hh
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hF (show 127 ≤ p by omega)) (show 129 ≤ q by omega)) (show 129 ≤ r by omega))
    (show 129 ≤ s by omega)) (show 129 ≤ t by omega)) hh
  exact (show ¬27225*127*129*129*129*129*1045000 < 10^21 by decide) (h.trans_lt size)

private lemma carry {n p v : ℕ} (h : Span (Rep n) 23 v ∧ 25000000 ≤ v)
    (hp : 0 < p) (small : p < 1045000) (fresh : ¬ p ∣ n) :
    Span (Rep (n*p)) 23 (v*(p+1)) ∧ 25000000 ≤ v*(p+1) := by
  exact ⟨lift h.1 hp fresh (by omega),h.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

set_option maxHeartbeats 2200000 in
private lemma impossible {p q r s t u F S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : p = 127) (pq : 129 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) (hF : F = 27225 ∧ S = 53599 ∨ F = 299475 ∧ S = 589992)
    (hd : 53599*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 54450*p*q*r*s*t)
    (size : F*p*q*r*s*t*u < 10^21) (hw : (F*p*q*r*s*t*u).Weird) : False := by
  have free : F = 27225 ∨ F = 299475 := by omega
  have fp : ¬ p ∣ F :=
    prime_free pp (by omega) free
  have fq : ¬ q ∣ F*p :=
    fresh qp (prime_free qp (by omega) free) pp.pos (by omega)
  have fr : ¬ r ∣ F*p*q :=
    fresh rp (fresh rp (prime_free rp (by omega) free) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ F*p*q*r :=
    fresh sp (fresh sp (fresh sp (prime_free sp (by omega) free) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ F*p*q*r*s :=
    fresh tp (fresh tp (fresh tp (fresh tp (prime_free tp (by omega) free) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ F*p*q*r*s*t :=
    fresh up (fresh up (fresh up (fresh up (fresh up (prime_free up (by omega) free) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have sig : sigma 1 F = S := by
    rcases hF with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact normal
    · exact extra
  have total : (∑ a ∈ (F*p*q*r*s*t*u).properDivisors, a) + F*p*q*r*s*t*u = S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime up fu,
      append_prime tp ft,
      append_prime sp fs,
      append_prime rp fr,
      append_prime qp fq,
      append_prime pp fp,sig]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have pos : 0 < x := by omega
  have eq : S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) = 2*(F*p*q*r*s*t*u)+x := by omega
  obtain ⟨qh,uh⟩ := capped hp pq qr rs st tu (by omega) size
  have ub : x < 26351*(p*q*r*s*t*u) := by
    have hr := ratio (show 127 ≤ p by omega) (show 127 ≤ q by omega) (show 127 ≤ r by omega)
      (show 127 ≤ s by omega) (show 127 ≤ t by omega) (show 127 ≤ u by omega)
    have eq' : S*((p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1)) = (2*F)*(p*q*r*s*t*u)+x := by simpa only [mul_assoc] using eq
    rcases hF with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have dF : 27225 ∣ F := by rcases free with rfl|rfl <;> decide
  have hn : 0 < F*p*q*r*s*t*u :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) pp.pos) qp.pos) rp.pos) sp.pos) tp.pos) up.pos
  have xlt : x < F*p*q*r*s*t*u := by
    apply ub.trans_le
    simpa only [mul_assoc] using Nat.mul_le_mul_right (p*q*r*s*t*u) (show 26351 ≤ F by omega)
  apply contradict_weird hw hn he xlt
  by_cases xs : x < 23
  · have x23 : ¬(x = 2 ∨ x = 22) := by
      intro xe
      rcases hF with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · apply avoid pp qp rp sp tp hp pq qr rs st tu hd _ _ xe
        · have hh := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
          simpa only [← mul_assoc,show 2*27225 = 54450 by decide] using hh
        · simpa only [← mul_assoc,show 2*27225 = 54450 by decide] using eq
      · have h3 : 3 ∣ x := by
          apply (Nat.dvd_add_right (show 3 ∣ 2*(299475*p*q*r*s*t*u) by
            apply dvd_mul_of_dvd_right
            repeat apply dvd_mul_of_dvd_left
            decide)).mp
          rw [← eq]
          repeat apply dvd_mul_of_dvd_left
          decide
        omega
    have even : 2 ∣ x := by
      apply (Nat.dvd_add_right (Nat.dvd_mul_right 2 (F*p*q*r*s*t*u))).mp
      rw [← eq]
      exact dvd_mul_of_dvd_right (show 2 ∣ u+1 by
        have hu := up.eq_two_or_odd.resolve_left (by omega)
        omega) _
    apply enlarge (small xs even (fun e => x23 (.inl e)) (fun e => x23 (.inr e)))
    repeat apply dvd_mul_of_dvd_left
    exact dF
  have base : Span (Rep F) 23 26351 := fun a lo hi => enlarge (low a lo hi) dF
  have h₁ : Span (Rep (F*p)) 23 (26351*(p+1)) ∧ 3000000 ≤ 26351*(p+1) := by
    exact ⟨lift base pp.pos fp (by omega),by omega⟩
  have h₂ : Span (Rep (F*p*q)) 23 (26351*(p+1)*(q+1)) ∧ 25000000 ≤ 26351*(p+1)*(q+1) := by
    have hl := Nat.mul_le_mul h₁.2 (show 100 ≤ q+1 by omega)
    exact ⟨lift h₁.1 qp.pos fq (by omega),by omega⟩
  have h₃ := carry h₂ rp.pos (by omega) fr
  have h₄ := carry h₃ sp.pos (by omega) fs
  have h₅ := carry h₄ tp.pos (by omega) ft
  have h₆ := carry h₅ up.pos uh fu
  apply h₆.1 x (by omega)
  apply ub.le.trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 26351) (Nat.le_succ p)) (Nat.le_succ q)) (Nat.le_succ r)) (Nat.le_succ s)) (Nat.le_succ t)) (Nat.le_succ u)

end SixPrimes127

open SixPrimes127 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H2_R1.H3 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨q,j⟩,ys₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,k⟩,ys₃,rfl,h₃⟩ := List.length_eq_succ_iff.mp h₄
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,n⟩,rfl⟩ := List.length_eq_three.mp h₃
  simp only [List.foldr,and_true] at hys
  obtain ⟨pq,_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl,st,_,tp,_,hm,tu,_,up,_,hn⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨_,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨_,rfl,_,hb⟩,
    ⟨⟨c,ec⟩,_,⟨_,rfl,hc,_⟩,⟨⟨p,i⟩,_,⟨pp,rfl,hi,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ea := ha trivial
  obtain rfl : 2 = eb := hb trivial
  change 2 ≤ ec at hc
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  intro bound hw primitive
  have pos : 0 < 225*11^ec*127^i*q^j*r^k*s^l*t^m*u^n :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) ec)) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)) (pow_pos up.pos n)
  have dvd : 27225*127*q*r*s*t*u ∣ 225*11^ec*127^i*q^j*r^k*s^l*t^m*u^n := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by
      simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 225) (Nat.pow_dvd_pow 11 hc)) (one hi)) (one hj)) (one hk)) (one hl)) (one hm)) (one hn)
  have hd := deficient pp qp rp sp tp up (show 127 = 127 from rfl) pq qr rs st tu pos primitive dvd
  have hs := tail_size (show 127 = 127 from rfl) pq qr rs st tu hd
  obtain ⟨he,rfl,rfl,rfl,rfl,rfl,rfl⟩ := powers (show 127 = 127 from rfl) pq qr rs st tu hc hi hj hk hl hm hn hs bound
  simp only [pow_one] at bound hw
  have hex : ec = 2 ∨ ec = 3 := by omega
  rcases hex with rfl|rfl
  · exact impossible (F := 27225) (S := 53599) pp qp rp sp tp up (show 127 = 127 from rfl) pq qr rs st tu (.inl ⟨rfl,rfl⟩) hd bound hw
  · exact impossible (F := 299475) (S := 589992) pp qp rp sp tp up (show 127 = 127 from rfl) pq qr rs st tu (.inr ⟨rfl,rfl⟩) hd bound hw
