import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- For 315 times six primes ≥ 589, size excludes all repeated tail primes.
The divisor sums from a pair of primes p,q contain [7320,306pq]. Transfer
small coefficients between p and q to pass the one gap in the base interval.
Increasing the support preserves a wide interval. Abundance bounds the last
two primes and a finite check on the first five excludes excess below 7320. -/
namespace SixPrimes589
open Finset ArithmeticFunction

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private def Span (P : ℕ → Prop) (l u : ℕ) : Prop :=
  ∀ t, l ≤ t → t ≤ u → P t

private lemma zero (n : ℕ) : Rep n 0 := ⟨∅,by simp,by simp⟩

private lemma one (n : ℕ) : Rep n 1 := ⟨{1},by simp,by simp⟩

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

private def initial : List ℕ := [1,3,5,7,9,15]

private def Window (b u : ℕ) : Prop := ∀ t, 3 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 315 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 15 37 := by
  have cert : ∀ t : Fin 38, 3 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 315 ∧ i ≤ 15 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 315 ∧ 306 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 315 ∧ d + 2 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 314 306 := by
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

private lemma initial_span : Window 314 306 :=
  extend (ds := [21,35,45,63,105]) start (by decide)

private lemma low : Span (Rep 315) 3 306 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma high : Span (Rep 315) 318 621 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span (t-315) (by omega) (by omega)
  refine ⟨insert 315 s, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact dvd_refl _
    · exact (h i hi).1
  · rw [sum_insert (by intro hi; have := (h 315 hi).2; omega), e]
    omega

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

private def Two (p q t : ℕ) : Prop :=
  ∃ x y z, Rep 315 x ∧ Rep 315 y ∧ Rep 315 z ∧ t = x+y*p+z*q

/-- For a remainder in [307,317], move one or six units from the p to the q
coefficient. This lowers the remainder to the first interval. -/
private lemma bridge {p q a b : ℕ} (hp : 589 ≤ p) (pq : p+2 ≤ q) (hq : q ≤ 617)
    (ha : (9 ≤ a ∧ a ≤ 306) ∨ (324 ≤ a ∧ a ≤ 621))
    (hb : (3 ≤ b ∧ b ≤ 300) ∨ (318 ≤ b ∧ b ≤ 615)) :
    ∀ t, 3 ≤ t → t ≤ 621 → Two p q (t+a*p+b*q) := by
  have A : ∀ k, k ≤ 6 → Rep 315 (a-k) := by
    intro k hk
    rcases ha with ha|ha
    · exact low _ (by omega) (by omega)
    · exact high _ (by omega) (by omega)
  have B : ∀ k, k ≤ 6 → Rep 315 (b+k) := by
    intro k hk
    rcases hb with hb|hb
    · exact low _ (by omega) (by omega)
    · exact high _ (by omega) (by omega)
  intro t lo hi
  by_cases h : t ≤ 306 ∨ 318 ≤ t
  · refine ⟨t,a,b,?_,A 0 (by decide),B 0 (by decide),rfl⟩
    exact h.elim (low t lo) (fun h' => high t h' hi)
  by_cases small : q < p+12
  · refine ⟨t-6*(q-p),a-6,b+6,low _ (by omega) (by omega),A 6 (by decide),B 6 (by decide),?_⟩
    have := Nat.mul_le_mul_right p (show 6 ≤ a by omega)
    rw [Nat.add_mul,Nat.sub_mul]
    omega
  refine ⟨t-(q-p),a-1,b+1,low _ (by omega) (by omega),A 1 (by decide),B 1 (by decide),?_⟩
  have := Nat.mul_le_mul_right p (show 1 ≤ a by omega)
  rw [Nat.add_mul,Nat.sub_mul,one_mul,one_mul]
  omega

private lemma band {p q b c : ℕ} (hp : 589 ≤ p) (pq : p+2 ≤ q) (hq : q ≤ 617)
    (bc : (b = 3 ∧ c = 300) ∨ (b = 318 ∧ c = 615)) :
    Span (Two p q) (3+9*p+b*q) (621+621*p+c*q) := by
  have strip : ∀ a, (9 ≤ a ∧ a ≤ 306) ∨ (324 ≤ a ∧ a ≤ 621) →
      Span (Two p q) (3+a*p+b*q) (621+a*p+c*q) := by
    intro a ha
    refine sweep (by omega) (by omega) ?_
    intro z hz hz' t lo hi
    have h := bridge (b := z) hp pq hq ha (by omega) (t-a*p) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : a*p ≤ t)] at h
  have width : 3+b*q+p ≤ 621+c*q+1 := by
    rcases bc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have h₁ := sweep (P := Two p q) (by decide : 9 ≤ 306) width (by
    intro a ha hb t lo hi
    exact strip a (.inl ⟨ha,hb⟩) _ (by omega) (by omega))
  have h₂ := sweep (P := Two p q) (by decide : 324 ≤ 621) width (by
    intro a ha hb t lo hi
    exact strip a (.inr ⟨ha,hb⟩) _ (by omega) (by omega))
  intro t lo hi
  by_cases small : t ≤ 621+c*q+306*p
  · exact h₁ t (by omega) small
  · apply h₂ t _ (by omega)
    rcases bc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private lemma pair_span {p q : ℕ} (hp : 589 ≤ p) (pq : p+2 ≤ q) (ph : p ≤ 607) (qh : q ≤ 617) :
    Span (Two p q) 7320 (7320+2*(p*q)) := by
  have h₁ := band (b := 3) (c := 300) hp pq qh (.inl ⟨rfl,rfl⟩)
  have h₂ := band (b := 318) (c := 615) hp pq qh (.inr ⟨rfl,rfl⟩)
  intro t lo hi
  by_cases small : t ≤ 621+621*p+300*q
  · exact h₁ t (by omega) small
  · have h := Nat.mul_le_mul_right q ph
    have h' := Nat.mul_le_mul_left (607-p) (show 589 ≤ q by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at h'
    exact h₂ t (by omega) (by omega)

private def Plus (P : ℕ → Prop) (d t : ℕ) : Prop :=
  ∃ x y, P x ∧ Rep 315 y ∧ t = x+y*d

private lemma add_range {P : ℕ → Prop} {d l u a b : ℕ} (h : Span P l u) (ha : a ≤ b)
    (w : l+d ≤ u+1) (c : Span (Rep 315) a b) : Span (Plus P d) (l+a*d) (u+b*d) :=
  sweep ha w (fun k hk hk' t hl hu => ⟨t,k,h t hl hu,c k hk hk',rfl⟩)

private lemma initial_cover {p q : ℕ} (hp : 589 ≤ p) (pq : p+2 ≤ q)
    (ph : p ≤ 607) (qh : q ≤ 617) (fp : ¬ p ∣ 315) (fq : ¬ q ∣ 315*p) :
    Span (Rep (315*p*q)) 7320 (306*(p*q)) := by
  have pair := pair_span hp pq ph qh
  intro t lo hi
  have split : Plus (Two p q) (p*q) t := by
    by_cases a : 7320+3*(p*q) ≤ t
    · exact add_range pair (by decide) (by omega : 7320+p*q ≤ 7320+2*(p*q)+1) low t a (by omega)
    by_cases b : 7320+p*q ≤ t
    · exact ⟨t-p*q,1,pair _ (by omega) (by omega),one _,by rw [one_mul]; omega⟩
    exact ⟨t,0,pair t lo (by omega),zero _,by simp⟩
  obtain ⟨u,v,⟨x,y,z,hx,hy,hz,rfl⟩,hv,rfl⟩ := split
  have h₁ := join (by omega : 0 < p) fp hx hy
  have h₂ := join (by omega : 0 < p) fp hz hv
  have h₃ := join (by omega : 0 < q) fq h₁ h₂
  convert h₃ using 1
  ring

private lemma lift {n p u : ℕ} (h : Span (Rep n) 7320 u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 7320+7320*p ≤ u) : Span (Rep (n*p)) 7320 (u*(p+1)) := by
  intro t lo hi
  by_cases small : t ≤ u
  · exact enlarge (h t lo small) (Nat.dvd_mul_right n p)
  rw [mul_add,mul_one,add_comm] at hi
  exact sweep (d := p) (by omega : 7320 ≤ u) (by omega : 7320+p ≤ u+1)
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

private lemma limits {p q r s t u x : ℕ} (hp : 589 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (eq : 624*((p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1)) = 630*(p*q*r*s*t*u)+x) (pos : 0 < x) :
    t < 745 ∧ u < 950 ∧ x < p*q*r*s*t*u := by
  have H : 589 ≤ q := by omega
  have I : 589 ≤ r := by omega
  have J : 589 ≤ s := by omega
  constructor
  · by_contra! hh
    have h := ratio hp H I J hh (show 745 ≤ u by omega)
    omega
  constructor
  · by_contra! hh
    have h := ratio hp H I J (show 589 ≤ t by omega) hh
    omega
  have h := ratio hp H I J (show 589 ≤ t by omega) (show 589 ≤ u by omega)
  omega

private def candidates (b : ℕ) : List ℕ :=
  (List.range' 589 (b-589)).filter fun p => p.gcd (Nat.factorial 27) == 1

private lemma candidate {p b : ℕ} (pp : p.Prime) (hp : 589 ≤ p) (hb : p < b) :
    p ∈ candidates b := by
  have cop : p.gcd (Nat.factorial 27) = 1 :=
    pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
  rw [candidates,List.mem_filter,List.mem_range']
  exact ⟨⟨p-589,by omega,by omega⟩, by simp [cop]⟩

/-- If an additional prime u>t can yield a positive excess,
T − (M−T)t is positive too. Its remainder modulo M−T is independent of u. -/
private def good (p q t T M : ℕ) : Prop :=
  T < M ∧ (T*(t+1) ≤ M*t ∨ (p ≤ 607 ∧ q ≤ 617 ∧ 7320 ≤ T%(M-T)))

private instance (p q t T M : ℕ) : Decidable (good p q t T M) := by
  unfold good
  infer_instance

private def rows (l : List ℕ) : Bool :=
  l.all fun p => l.all fun q => decide (q ≤ p) ||
    l.all fun r => decide (r ≤ q) ||
      l.all fun s => decide (s ≤ r) ||
        l.all fun t => decide (t ≤ s) ||
          decide (good p q t (624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)) (630*p*q*r*s*t))

set_option maxHeartbeats 6000000 in
private lemma checked : rows (candidates 745) = true := by decide +kernel

private lemma table {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 589 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (ht : t < 745) :
    good p q t (624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)) (630*p*q*r*s*t) := by
  have h := checked
  simp only [rows,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have h₁ := h p (candidate pp hp (by omega)) q (candidate qp (by omega) (by omega))
  have h₂ := h₁.resolve_left (by omega) r (candidate rp (by omega) (by omega))
  have h₃ := h₂.resolve_left (by omega) s (candidate sp (by omega) (by omega))
  have h₄ := h₃.resolve_left (by omega) t (candidate tp (by omega) ht)
  exact h₄.resolve_left (by omega)

private lemma remainder_bound {T M t x : ℕ} (eq : T*(t+1) = M*t+x)
    (spec : T < M ∧ 7320 ≤ T%(M-T)) : 7320 ≤ x := by
  have ht := Nat.mul_le_mul_right t spec.1.le
  have ident : T = (M-T)*t+x := by rw [Nat.sub_mul]; rw [mul_add,mul_one] at eq; omega
  apply le_trans spec.2
  conv_lhs => lhs; rw [ident]
  rw [Nat.mul_add_mod_self_left]
  exact Nat.mod_le _ _

private lemma lower {p q t u T M x : ℕ} (h : good p q t T M) (tu : t+2 ≤ u)
    (eq : T*(u+1) = M*u+x) (pos : 0 < x) : p ≤ 607 ∧ q ≤ 617 ∧ 7320 ≤ x := by
  have e : T*(t+1) > M*t := by
    have he' := Nat.mul_le_mul_right (u-t) h.1.le
    have h₁ := Nat.mul_le_mul_left T (show t ≤ u by omega)
    have h₂ := Nat.mul_le_mul_left M (show t ≤ u by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at he'
    rw [Nat.mul_add,Nat.mul_one] at eq ⊢
    omega
  obtain ⟨ph,qh,rem⟩ := h.2.resolve_left e.not_ge
  exact ⟨ph,qh,remainder_bound eq ⟨h.1,rem⟩⟩

private lemma exponents {p q r s t u i j k l m n : ℕ} (hp : 589 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (size : 315*p^i*q^j*r^k*s^l*t^m*u^n < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ m = 1 ∧ n = 1 := by
  by_contra! h
  have total : 7 ≤ i+j+k+l+m+n := by omega
  have h₁ : 315*589^7 ≤ 315*p^i*q^j*r^k*s^l*t^m*u^n := by
    rw [mul_assoc 315,mul_assoc 315,mul_assoc 315,mul_assoc 315,mul_assoc 315]
    apply Nat.mul_le_mul_left
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 589) total)
    simp only [pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (show 589 ≤ p by omega) i)
      (Nat.pow_le_pow_left (show 589 ≤ q by omega) j))
      (Nat.pow_le_pow_left (show 589 ≤ r by omega) k))
      (Nat.pow_le_pow_left (show 589 ≤ s by omega) l))
      (Nat.pow_le_pow_left (show 589 ≤ t by omega) m))
      (Nat.pow_le_pow_left (show 589 ≤ u by omega) n))
  exact (show ¬315*589^7 < 10^21 by decide) (h₁.trans_lt size)

private lemma base : sigma 1 315 = 624 := by
  rw [show 315 = 9*5*7 by decide, append_prime (p := 7) (by decide) (by decide),
    append_prime (p := 5) (by decide) (by decide), sigma_one_apply 9,
    show Nat.divisors 9 = {1,3,9} by decide]
  decide

private lemma carry {n p v : ℕ} (h : Span (Rep n) 7320 v ∧ 10000000 ≤ v)
    (hp : 0 < p) (small : p < 950) (fresh : ¬ p ∣ n) :
    Span (Rep (n*p)) 7320 (v*(p+1)) ∧ 10000000 ≤ v*(p+1) := by
  exact ⟨lift h.1 hp fresh (by omega),h.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

set_option maxHeartbeats 1500000 in
private lemma impossible {p q r s t u : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 589 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hw : (315*p*q*r*s*t*u).Weird) : False := by
  have fp : ¬ p ∣ 315 :=
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have fq : ¬ q ∣ 315*p :=
    fresh qp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 315*p*q :=
    fresh rp (fresh rp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 315*p*q*r :=
    fresh sp (fresh sp (fresh sp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 315*p*q*r*s :=
    fresh tp (fresh tp (fresh tp (fresh tp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 315*p*q*r*s*t :=
    fresh up (fresh up (fresh up (fresh up (fresh up (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have total : (∑ a ∈ (315*p*q*r*s*t*u).properDivisors, a) + 315*p*q*r*s*t*u =
      624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime up fu,
      append_prime tp ft,
      append_prime sp fs,
      append_prime rp fr,
      append_prime qp fq,
      append_prime pp fp,base]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have pos : 0 < x := by omega
  have eq : 624*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) = 630*p*q*r*s*t*u+x := by
    rw [←total,he]
    ring
  obtain ⟨th,uh,upper⟩ := limits hp pq qr rs st tu (x := x) (by simpa only [mul_assoc] using eq) pos
  obtain ⟨ph,qh,lo⟩ := lower (table pp qp rp sp tp hp pq qr rs st th) tu eq pos
  have init : Span (Rep (315*p*q)) 7320 (306*(p*q)) ∧ 10000000 ≤ 306*(p*q) := by
    have := Nat.mul_le_mul hp (show 589 ≤ q by omega)
    exact ⟨initial_cover hp pq ph qh fp fq,by omega⟩
  have h₁ := carry init rp.pos (by omega) fr
  have h₂ := carry h₁ sp.pos (by omega) fs
  have h₃ := carry h₂ tp.pos (by omega) ft
  have h₄ := carry h₃ up.pos uh fu
  have hi : x ≤ 306*(p*q)*(r+1)*(s+1)*(t+1)*(u+1) := by
    apply upper.le.trans
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.le_mul_of_pos_left (p*q) (by decide : 0 < 306)) (Nat.le_succ r))
        (Nat.le_succ s)) (Nat.le_succ t)) (Nat.le_succ u)
  have hn : 0 < 315*p*q*r*s*t*u :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pp.pos) qp.pos) rp.pos) sp.pos) tp.pos) up.pos
  apply contradict_weird hw hn he _ (h₄.1 x lo hi)
  apply upper.trans_le
  simpa only [mul_assoc] using Nat.le_mul_of_pos_left (p*q*r*s*t*u) (by decide : 0 < 315)

end SixPrimes589

open SixPrimes589 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨p,i⟩,ys₅,rfl,h₅⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,j⟩,ys₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp h₅
  obtain ⟨⟨r,k⟩,ys₃,rfl,h₃⟩ := List.length_eq_succ_iff.mp h₄
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,n⟩,rfl⟩ := List.length_eq_three.mp h₃
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,_,pp,_,hi,pq,_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl,st,_,tp,_,hm,tu,_,up,_,hn⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨_,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨_,rfl,_,hb⟩,
    ⟨⟨c,ec⟩,_,⟨_,rfl,_,hc⟩,rfl,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ea := ha trivial
  obtain rfl : 1 = eb := hb trivial
  obtain rfl : 1 = ec := hc trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw _
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := exponents hp pq qr rs st tu hi hj hk hl hm hn bound
  simp only [pow_one] at hw
  exact impossible pp qp rp sp tp up hp pq qr rs st tu hw
