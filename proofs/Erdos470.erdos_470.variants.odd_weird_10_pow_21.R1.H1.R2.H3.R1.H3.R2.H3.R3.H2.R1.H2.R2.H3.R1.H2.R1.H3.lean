import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Write n = 1155 N, where N has prime support p < q < r < s and 1291 ≤ p < 1303. The size
bound allows at most one square. To rule out weirdness, represent the excess
x = σ(n) − 2n by a subset of proper divisors and take its complement.

The interval construction below starts at 30000. A certificate indexed by p,q,r
excludes smaller positive excess for each possible exponent profile. For the
upper endpoint, bounding qx by 2301N lets a separate block of divisors carrying
the repeated prime square cover the excess. -/
namespace PrimeRange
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

private def initial : List ℕ := [1,3,5,7,11,15]

private def Window (b u : ℕ) : Prop := ∀ t, 3 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 1155 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 15 39 := by
  have cert : ∀ t : Fin 40, 3 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 1155 ∧ i ≤ 15 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 1155 ∧ 1146 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 1155 ∧ d + 2 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 1154 1146 := by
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

private lemma initial_span : Window 1154 1146 :=
  extend (ds := [21,33,35,55,77,105,165,231,385]) start (by decide)

private lemma low : Span (Rep 1155) 3 1146 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma high : Span (Rep 1155) 1158 2301 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span (t-1155) (by omega) (by omega)
  refine ⟨insert 1155 s, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact dvd_refl _
    · exact (h i hi).1
  · rw [sum_insert (by intro hi; have := (h 1155 hi).2; omega), e]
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
  ∃ x y z, Rep 1155 x ∧ Rep 1155 y ∧ Rep 1155 z ∧ t = x+y*p+z*q

/-- The only gap in [3,2301] is [1147,1157]. Moving either one or six units
from the p coefficient to the q coefficient puts the remainder below the gap. -/
private lemma bridge {p q a b : ℕ} (hp : 1291 ≤ p) (ph : p < 1303) (pq : p+2 ≤ q) (qh : q < 1650)
    (ha : (9 ≤ a ∧ a ≤ 1146) ∨ (1164 ≤ a ∧ a ≤ 2301)) (hb : 3 ≤ b) (hb' : b ≤ 1140) :
    ∀ t, 3 ≤ t → t ≤ 2301 → Two p q (t+a*p+b*q) := by
  have h : Rep 1155 a ∧ Rep 1155 (a-1) := by
    rcases ha with ha|ha
    · exact ⟨low _ (by omega) ha.2,low _ (by omega) (by omega)⟩
    · exact ⟨high _ (by omega) ha.2,high _ (by omega) (by omega)⟩
  intro t lo hi
  by_cases h' : t ≤ 1146 ∨ 1158 ≤ t
  · refine ⟨t,a,b,?_,h.1,low b hb (by omega),rfl⟩
    exact h'.elim (low t lo) (fun hh => high t hh hi)
  by_cases small : q < p+12
  · have h6 : Rep 1155 (a-6) := by
      rcases ha with ha|ha
      · exact low _ (by omega) (by omega)
      · exact high _ (by omega) (by omega)
    refine ⟨t-6*(q-p),a-6,b+6,low _ (by omega) (by omega),h6,low _ (by omega) (by omega),?_⟩
    rw [Nat.add_mul,Nat.sub_mul]
    have h₆ := Nat.mul_le_mul_right p (show 6 ≤ a by omega)
    omega
  refine ⟨t-(q-p),a-1,b+1,low _ (by omega) (by omega),h.2,low _ (by omega) (by omega),?_⟩
  rw [Nat.succ_mul,Nat.sub_mul,one_mul]
  have h₁ := Nat.mul_le_mul_right p (show 1 ≤ a by omega)
  rw [one_mul] at h₁
  omega

private lemma strip {p q a : ℕ} (hp : 1291 ≤ p) (ph : p < 1303) (pq : p+2 ≤ q) (qh : q < 1650)
    (ha : (9 ≤ a ∧ a ≤ 1146) ∨ (1164 ≤ a ∧ a ≤ 2301)) :
    Span (Two p q) (3+a*p+3*q) (2301+a*p+1140*q) := by
  refine sweep (by decide) (by omega) ?_
  intro b hb hb' t lo hi
  have h := bridge hp ph pq qh ha hb hb' (t-a*p) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : a*p ≤ t)] at h

private lemma pair_span {p q : ℕ} (hp : 1291 ≤ p) (ph : p < 1303) (pq : p+2 ≤ q) (qh : q < 1650) :
    Span (Two p q) 30000 (2970000+1140*q) := by
  have h₁ := sweep (P := Two p q) (l := 3+3*q) (u := 2301+1140*q) (d := p)
    (by decide : 9 ≤ 1146) (by omega) (by
      intro a ha hb t lo hi
      exact strip hp ph pq qh (.inl ⟨ha,hb⟩) _ (by omega) (by omega))
  have h₂ := sweep (P := Two p q) (l := 3+3*q) (u := 2301+1140*q) (d := p)
    (by decide : 1164 ≤ 2301) (by omega) (by
      intro a ha hb t lo hi
      exact strip hp ph pq qh (.inr ⟨ha,hb⟩) _ (by omega) (by omega))
  intro t lo hi
  by_cases small : t ≤ 2301+1140*q+1146*p
  · exact h₁ t (by omega) small
  · exact h₂ t (by omega) (by omega)

private def Plus (P : ℕ → Prop) (d t : ℕ) : Prop :=
  ∃ x y, P x ∧ Rep 1155 y ∧ t = x+y*d

private lemma add_range {P : ℕ → Prop} {d l u a b : ℕ} (h : Span P l u) (ha : a ≤ b)
    (w : l+d ≤ u+1) (c : Span (Rep 1155) a b) : Span (Plus P d) (l+a*d) (u+b*d) :=
  sweep ha w (fun k hk hk' t hl hu => ⟨t,k,h t hl hu,c k hk hk',rfl⟩)

private lemma initial_cover {p q : ℕ} (hp : 1291 ≤ p) (ph : p < 1303) (pq : p+2 ≤ q) (qh : q < 1650) (fq : ¬ q ∣ 1155*p) :
    Span (Rep (1155*p*q)) 30000 (1146*(p*q)) := by
  have pair := pair_span hp ph pq qh
  have bound := Nat.mul_le_mul_right q ph.le
  have fp : ¬ p ∣ 1155 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  intro t lo hi
  have split : Plus (Two p q) (p*q) t := by
    by_cases a : 30000+3*(p*q) ≤ t
    · exact add_range pair (by decide) (by omega : 30000+p*q ≤ 2970000+1140*q+1) low t a (by omega)
    by_cases b : 30000+p*q ≤ t
    · exact ⟨t-p*q,1,pair _ (by omega) (by omega),one _,by rw [one_mul]; omega⟩
    exact ⟨t,0,pair t lo (by omega),zero _,by simp⟩
  obtain ⟨u,v,⟨x,y,z,hx,hy,hz,rfl⟩,hv,rfl⟩ := split
  have h₁ := join (by omega : 0 < p) fp hx hy
  have h₂ := join (by omega : 0 < p) fp hz hv
  have h₃ := join (by omega : 0 < q) fq h₁ h₂
  convert h₃ using 1
  ring

private lemma lift {n p u : ℕ} (h : Span (Rep n) 30000 u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 30000+30000*p ≤ u) : Span (Rep (n*p)) 30000 (u*(p+1)) := by
  intro t lo hi
  by_cases small : t ≤ u
  · exact enlarge (h t lo small) (Nat.dvd_mul_right n p)
  rw [mul_add,mul_one,add_comm] at hi
  exact sweep (d := p) (by omega : 30000 ≤ u) (by omega : 30000+p ≤ u+1)
    (fun k hk hk' x hx hx' => join hp fresh (h x hx hx') (h k hk hk')) t (by omega) hi

/-- Each translated divisor carries two copies of e and is absent from the old sum. -/
private lemma square_attach {n e d x y : ℕ} (hd : 0 < d) (dvd : d ∣ n*e)
    (square : e*e ∣ d) (notSquare : ¬ e*e ∣ 1155*n)
    (hx : Rep (1155*n) x) (hy : Rep 1155 y) : Rep (1155*n*e) (x+y*d) := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨t,ht,hy⟩ := hy
  have dis : Disjoint s (t.image (· * d)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact notSquare ((dvd_mul_of_dvd_right square j).trans (hs _ hi))
  refine ⟨s ∪ t.image (· * d), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hs i hi).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [mul_assoc]
      exact Nat.mul_dvd_mul (ht j hj) dvd
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hd h),
        ← sum_mul,hx,hy]

private lemma square_cover {n e f d : ℕ} (rep : Span (Rep (1155*n)) 30000 (1146*n))
    (h : 100 ≤ n) (he : 0 < e) (small : e ≤ 7*f)
    (prod : n*e = d*f) (square : e*e ∣ d) (notSquare : ¬ e*e ∣ 1155*n)
    (x : ℕ) (lo : 30000 ≤ x) (hi : f*x ≤ 2301*(n*e)) : Rep (1155*n*e) x := by
  have hd : 0 < d := Nat.pos_of_mul_pos_right (prod ▸ Nat.mul_pos (show 0 < n by omega) he)
  have bound : d ≤ 7*n := by
    have hf : 0 < f := by omega
    apply Nat.le_of_mul_le_mul_right _ hf
    rw [← prod,mul_assoc,mul_left_comm 7 n]
    exact Nat.mul_le_mul_left _ small
  have cover : Plus (Rep (1155*n)) d x := by
    rw [prod] at hi
    have top : x ≤ 2301*d := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < f by omega)
      rwa [mul_comm x,mul_assoc 2301]
    by_cases a : 30000+1158*d ≤ x
    · exact add_range rep (by decide) (by omega : 30000+d ≤ 1146*n+1) high x a (by omega)
    by_cases b : 30000+3*d ≤ x
    · exact add_range rep (by decide) (by omega : 30000+d ≤ 1146*n+1) low x b (by omega)
    exact ⟨x,0,rep x lo (by omega),zero _,by simp⟩
  obtain ⟨a,b,ha,hb,rfl⟩ := cover
  exact square_attach hd (by rw [prod]; exact Nat.dvd_mul_right d f) square notSquare ha hb

private lemma exponents {p q r s i j k l : ℕ} (hp : 1291 ≤ p) (hq : 1293 ≤ q) (qr : q < r) (rs : r < s)
    (bound : 1155*p^i*q^j*r^k*s^l < 10^21) : i+j+k+l < 6 := by
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_left hp i)) (Nat.pow_le_pow_left (by omega : 1291 ≤ q) j))
    (Nat.pow_le_pow_left (by omega : 1291 ≤ r) k)) (Nat.pow_le_pow_left (by omega : 1291 ≤ s) l)) bound
  rw [mul_assoc 1155,mul_assoc 1155,mul_assoc 1155,← pow_add,← pow_add,← pow_add] at h
  by_contra! h₀
  have h' := lt_of_le_of_lt (Nat.mul_le_mul_left 1155
    (Nat.pow_le_pow_right (by decide : 0 < 1291) h₀)) h
  norm_num at h'

private def weight (p i : ℕ) := if i = 1 then p+1 else p*p+p+1

private lemma mono {d p i : ℕ} (h : d < p) (hi : 0 < i) (hu : i ≤ 2) :
    d * weight p i ≤ (d+1) * p^i := by
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
  · simp only [weight,if_true,pow_one]
    nlinarith
  · simp only [weight,show (2 : ℕ) ≠ 1 by decide,if_false]
    nlinarith [Nat.mul_le_mul_right p (show d+1 ≤ p from h)]

private lemma ratio {a b c p q r s i j k l : ℕ} (hp : 1291 ≤ p) (ha : a < q) (hb : b < r) (hc : c < s)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hu : i+j+k+l < 6) :
    (1290*a*b*c)*(weight p i*weight q j*weight r k*weight s l) ≤
    (1291*(a+1)*(b+1)*(c+1))*(p^i*q^j*r^k*s^l) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (mono hp hi (by omega)) (mono ha hj (by omega)))
    (mono hb hk (by omega))) (mono hc hl (by omega))
  convert h using 1 <;> ring

/-- After writing q = 1293 + u, the polynomial difference has nonnegative
coefficients. This yields a bound that improves with q. -/
private lemma excess {q N W x : ℕ} (hq : 1293 ≤ q) (eq : 2304*W = 2310*N+x)
    (ratio : 1290*(q-1)*(q-1)*(q-1)*W ≤ 1291*q*q*q*N) : q*x ≤ 2301*N := by
  have pos : 0 < 1290*(q-1)*(q-1)*(q-1) := by
    have h : 0 < q-1 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h) h) h
  have poly : 2304*1291*q^4 ≤ 1290*(q-1)*(q-1)*(q-1)*(2310*q+2301) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show 1293+u-1 = 1292+u by omega]
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [Nat.mul_le_mul_left (2304*q) ratio, Nat.mul_le_mul_right N poly,
    congrArg (fun y => 1290*(q-1)*(q-1)*(q-1)*q*y) eq]

private lemma bounds {p q r s i j k l x : ℕ} (hp : 1291 ≤ p) (hq : 1293 ≤ q) (qr : q < r) (rs : r < s)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hu : i+j+k+l < 6)
    (hx : 0 < x) (eq : 2304*(weight p i*weight q j*weight r k*weight s l) =
      2310*(p^i*q^j*r^k*s^l)+x) :
    q < 1650 ∧ r < 1920 ∧ s < 3600 ∧ q*x ≤ 2301*(p^i*q^j*r^k*s^l) := by
  have hr := hq.trans qr.le
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have f := ratio (a := 1649) (b := 1649) (c := 1649) hp h (h.trans qr.le) (h.trans (qr.trans rs).le)
      hi hj hk hl hu
    norm_num at f
    omega
  · by_contra! h
    have f := ratio (a := 1292) (b := 1919) (c := 1919) hp hq h (h.trans rs.le) hi hj hk hl hu
    norm_num at f
    omega
  · by_contra! h
    have f := ratio (a := 1292) (b := 1292) (c := 3599) hp hq hr h hi hj hk hl hu
    norm_num at f
    omega
  · apply excess hq eq
    have f := ratio (a := q-1) (b := q-1) (c := q-1) hp (by omega : q-1 < q)
      (by omega : q-1 < r) (by omega : q-1 < s) hi hj hk hl hu
    rwa [Nat.sub_add_cancel (show 1 ≤ q by omega)] at f

private def candidates (lo b : ℕ) : List ℕ :=
  (List.range' lo (b-lo)).filter fun p => p.gcd (Nat.factorial 47) == 1

private lemma candidate {p lo b : ℕ} (h : 47 < lo) (pp : p.Prime) (hp : lo ≤ p) (hb : p < b) :
    p ∈ candidates lo b := by
  have cop : p.gcd (Nat.factorial 47) = 1 :=
    pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
  rw [candidates,List.mem_filter,List.mem_range']
  exact ⟨⟨p-lo,by omega,by omega⟩, by simp [cop]⟩

/-- For the prefix before s, write T for the divisor sum and M for twice the
prefix. In the linear case the excess is T − (M − T)s. -/
private def test (T M : ℕ) : Prop := T < M ∧ 30000 ≤ T%(M-T)

/-- With s squared the excess is T + s(T − (M − T)s). Below k this is at least
T, and above k it is negative. Only the boundary s = k needs a check. -/
private def squareTest (T M : ℕ) : Prop :=
  let k := T/(M-T)+1
  30000 ≤ T ∧ (T*(k+1) ≤ (M-T)*k*k ∨ (M-T)*k*k+30000 ≤ T*(k+1))

private def good (p q r : ℕ) : Prop :=
  let T := 2304*(p+1)*(q+1)*(r+1)
  let M := 2310*p*q*r
  test T M ∧ test (2304*(p*p+p+1)*(q+1)*(r+1)) (2310*p^2*q*r) ∧
    test (2304*(p+1)*(q*q+q+1)*(r+1)) (2310*p*q^2*r) ∧
    test (2304*(p+1)*(q+1)*(r*r+r+1)) (2310*p*q*r^2) ∧ squareTest T M

private instance (p q r : ℕ) : Decidable (good p q r) := by
  unfold good test squareTest
  infer_instance

private def cell (p q r : ℕ) : Bool := decide (p < q ∧ q < r → good p q r)

private lemma cell_spec {p q r : ℕ} (h : cell p q r = true) : p < q ∧ q < r → good p q r := by
  exact of_decide_eq_true h

private def row (p : ℕ) : Bool :=
  (candidates 1293 1650).all (fun q => (candidates 1293 1920).all (cell p q))

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 4096 in
private lemma table : (candidates 1291 1303).all row = true := by
  decide +kernel

private lemma rows {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (hp : 1291 ≤ p) (ph : p < 1303) (pq : p+2 ≤ q) (qr : q < r) (qh : q < 1650) (rh : r < 1920) : good p q r := by
  have checkP := List.all_eq_true.mp table p (candidate (by decide) pp hp ph)
  unfold row at checkP
  have checkQ := List.all_eq_true.mp checkP q (candidate (by decide) qp (by omega) qh)
  exact cell_spec (List.all_eq_true.mp checkQ r (candidate (by decide) rp (by omega) rh)) ⟨by omega,qr⟩

private lemma remainder_bound {T M t x : ℕ} (eq : T*(t+1) = M*t+x)
    (spec : T < M ∧ 30000 ≤ T%(M-T)) : 30000 ≤ x := by
  have ht := Nat.mul_le_mul_right t spec.1.le
  have ident : T = (M-T)*t+x := by rw [Nat.sub_mul]; rw [mul_add,mul_one] at eq; omega
  apply le_trans spec.2
  conv_lhs => lhs; rw [ident]
  rw [Nat.mul_add_mod_self_left]
  exact Nat.mod_le _ _

private lemma square_bound {T M s x : ℕ} (gt : T < M) (pos : 0 < x)
    (eq : T*(s*s+s+1) = M*s^2+x) (spec : squareTest T M) : 30000 ≤ x := by
  let A := M-T
  let k := T/A+1
  have hA : 0 < A := Nat.sub_pos_of_lt gt
  have hM : A+T = M := Nat.sub_add_cancel gt.le
  have eq' : T*(s+1) = A*s*s+x := by
    nlinarith only [eq,congrArg (fun z => z*s*s) hM]
  rcases lt_trichotomy s k with lo | hh | hi
  · have h : s*A ≤ T := (Nat.le_div_iff_mul_le hA).mp (by unfold k at lo; omega)
    have hT : 30000 ≤ T := spec.1
    nlinarith only [eq',Nat.mul_le_mul_right s h,hT]
  · subst s
    have hc : T*(k+1) ≤ A*k*k ∨ A*k*k+30000 ≤ T*(k+1) := spec.2
    omega
  · have hk : T < k*A := Nat.lt_mul_of_div_lt (by unfold k; omega) hA
    have tk : T < s*A := hk.trans_le (Nat.mul_le_mul_right A hi.le)
    have hs : T+A ≤ s*A := by nlinarith only [hk,Nat.mul_le_mul_right A (show k+1 ≤ s from hi)]
    nlinarith only [eq',Nat.mul_le_mul_right s hs,tk,pos]

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma lift_full {p q r s : ℕ} (hp : 1291 ≤ p) (ph : p < 1303) (pq : p+2 ≤ q) (qh : q < 1650)
    (qr : q < r) (rs : r < s) (sh : s < 3600)
    (fq : ¬ q ∣ 1155*p) (fr : ¬ r ∣ 1155*p*q) (fs : ¬ s ∣ 1155*p*q*r) :
    Span (Rep (1155*(p*q*r*s))) 30000 (1146*(p*q*r*s)) := by
  have pair := initial_cover hp ph pq qh fq
  have pq₀ := Nat.mul_le_mul_right q hp
  have tr := lift pair (by omega : 0 < r) fr (by omega)
  have w := Nat.le_mul_of_pos_right (1146*(p*q)) (by omega : 0 < r+1)
  have all := lift tr (by omega : 0 < s) fs (by omega)
  rw [← mul_assoc 1155,← mul_assoc 1155,← mul_assoc 1155]
  intro x lo hi
  apply all x lo
  rw [← mul_assoc 1146,← mul_assoc 1146] at hi
  exact hi.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show r ≤ r+1 by omega)) (by omega))

private lemma not_sq {e a n : ℕ} (pos : 0 < e) (eq : 1155*n = a*e) (ha : ¬ e ∣ a) :
    ¬ e*e ∣ 1155*n := by
  rw [eq,Nat.mul_dvd_mul_iff_right pos]
  exact ha

private lemma separate {e p : ℕ} (pp : p.Prime) (he : 1 < e) (hne : e ≠ p) : ¬ e ∣ p := by
  rw [Nat.dvd_prime pp]
  omega

set_option maxHeartbeats 2200000 in
private lemma reps {p q r s x i j k l : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (hp : 1291 ≤ p) (ph : p < 1303) (pq : p+2 ≤ q) (qh : q < 1650) (qr : q < r) (rs : r < s) (sh : s < 3600)
    (fq : ¬ q ∣ 1155*p) (fr : ¬ r ∣ 1155*p*q) (fs : ¬ s ∣ 1155*p*q*r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hu : i+j+k+l < 6)
    (lo : 30000 ≤ x) (hx : q*x ≤ 2301*(p^i*q^j*r^k*s^l)) : Rep (1155*(p^i*q^j*r^k*s^l)) x := by
  have hq : 1293 ≤ q := by omega
  have rep := lift_full hp ph pq qh qr rs sh fq fr fs
  have big : 100 ≤ p*q*r*s := by
    have hpq := Nat.le_mul_of_pos_right p qp.pos
    have h := Nat.le_mul_of_pos_right (p*q) rp.pos
    have h' := Nat.le_mul_of_pos_right (p*q*r) sp.pos
    omega
  have useSquare {d f e : ℕ} (he : 0 < e) (hef : e ≤ 7*f) (hf : f ≤ q)
      (prod : p*q*r*s*e = d*f) (sq : e*e ∣ d) (ns : ¬ e*e ∣ 1155*(p*q*r*s))
      (same : p^i*q^j*r^k*s^l = p*q*r*s*e) : Rep (1155*(p^i*q^j*r^k*s^l)) x := by
    rw [same] at hx ⊢
    rw [← mul_assoc 1155]
    exact square_cover rep big he hef prod sq ns x lo ((Nat.mul_le_mul_right x hf).trans hx)
  by_cases pi : i = 2
  · refine useSquare (d := p*p*(r*s)) pp.pos (by omega : p ≤ 7*q) le_rfl (by ring)
      (Nat.dvd_mul_right _ _) (not_sq (a := 1155*r*s*q) pp.pos (by ring) ?_) ?_
    · rw [pp.dvd_mul,pp.dvd_mul,pp.dvd_mul]
      exact not_or_intro (not_or_intro (not_or_intro (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
        (separate rp pp.one_lt (by omega))) (separate sp pp.one_lt (by omega)))
        (separate qp pp.one_lt (by omega))
    · rw [pi,show j = 1 by omega,show k = 1 by omega,show l = 1 by omega]; ring
  by_cases pj : j = 2
  · refine useSquare (d := q*q*(r*s)) qp.pos (by omega : q ≤ 7*p) (by omega) (by ring)
      (Nat.dvd_mul_right _ _) (not_sq (a := 1155*p*r*s) qp.pos (by ring) ?_) ?_
    · rw [qp.dvd_mul,qp.dvd_mul]
      exact not_or_intro (not_or_intro fq (separate rp qp.one_lt (by omega)))
        (separate sp qp.one_lt (by omega))
    · rw [pj,show i = 1 by omega,show k = 1 by omega,show l = 1 by omega]; ring
  by_cases pk : k = 2
  · refine useSquare (d := r*r*(q*s)) rp.pos (by omega : r ≤ 7*p) (by omega) (by ring)
      (Nat.dvd_mul_right _ _) (not_sq (a := 1155*p*q*s) rp.pos (by ring) ?_) ?_
    · rw [rp.dvd_mul]
      exact not_or_intro fr (separate sp rp.one_lt (by omega))
    · rw [pk,show i = 1 by omega,show j = 1 by omega,show l = 1 by omega]; ring
  by_cases pl : l = 2
  · refine useSquare (d := s*s*(q*r)) sp.pos (by omega : s ≤ 7*p) (by omega) (by ring)
      (Nat.dvd_mul_right _ _) (not_sq sp.pos (by ring) fs) ?_
    rw [pl,show i = 1 by omega,show j = 1 by omega,show k = 1 by omega]; ring
  simp only [show i = 1 by omega,show j = 1 by omega,show k = 1 by omega,show l = 1 by omega,
    pow_one] at hx ⊢
  have h := Nat.mul_le_mul_right x hq
  exact rep x lo (by omega)

private lemma lower {p q r s x i j k l : ℕ} (ok : good p q r) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) (hl : 0 < l) (hu : i+j+k+l < 6) (pos : 0 < x)
    (eq : 2304*weight p i*weight q j*weight r k*weight s l = 2310*p^i*q^j*r^k*s^l+x) :
    30000 ≤ x := by
  obtain ⟨plain,pi,pj,pk,pl⟩ := ok
  by_cases a : i = 2
  · rw [a,show j = 1 by omega,show k = 1 by omega,show l = 1 by omega] at eq
    simp only [pow_one] at eq
    exact remainder_bound (t := s) eq pi
  by_cases b : j = 2
  · rw [b,show i = 1 by omega,show k = 1 by omega,show l = 1 by omega] at eq
    simp only [pow_one] at eq
    exact remainder_bound (t := s) eq pj
  by_cases c : k = 2
  · rw [c,show i = 1 by omega,show j = 1 by omega,show l = 1 by omega] at eq
    simp only [pow_one] at eq
    exact remainder_bound (t := s) eq pk
  rw [show i = 1 by omega,show j = 1 by omega,show k = 1 by omega] at eq
  by_cases d : l = 2
  · rw [d] at eq
    simp only [pow_one] at eq
    exact square_bound (s := s) plain.1 pos eq pl
  rw [show l = 1 by omega] at eq
  simp only [pow_one] at eq
  exact remainder_bound (t := s) eq plain

private lemma base : sigma 1 1155 = 2304 := by
  rw [show 1155 = 3*5*7*11 by decide, append_prime (p := 11) (by decide) (by decide),
    append_prime (p := 7) (by decide) (by decide),append_prime (p := 5) (by decide) (by decide),
    sigma_one_apply 3, Nat.prime_three.divisors]
  decide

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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma impossible {p q r s i j k l : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (hp : 1291 ≤ p) (ph : p < 1303) (pq : p+2 ≤ q) (qr : q < r) (rs : r < s) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (bound : 1155*p^i*q^j*r^k*s^l < 10^21) (hw : Nat.Weird (1155*p^i*q^j*r^k*s^l)) : False := by
  have hq : 1293 ≤ q := by omega
  have fp : ¬ p ∣ 1155 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hu := exponents hp hq qr rs bound
  have fq₀ : ¬ q ∣ 1155 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have fr₀ : ¬ r ∣ 1155 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have fs₀ : ¬ s ∣ 1155 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have fq : ¬ q ∣ 1155*p := fresh qp fq₀ pp.pos (by omega)
  have fr : ¬ r ∣ 1155*p*q := fresh rp (fresh rp fr₀ pp.pos (by omega)) qp.pos qr
  have fs : ¬ s ∣ 1155*p*q*r :=
    fresh sp (fresh sp (fresh sp fs₀ pp.pos (by omega)) qp.pos (by omega)) rp.pos rs
  have fq' : ¬ q ∣ 1155*p^i := prime_step qp fq₀ pp.pos (by omega)
  have fr' : ¬ r ∣ 1155*p^i*q^j := prime_step rp (prime_step rp fr₀ pp.pos (by omega)) qp.pos qr
  have fs' : ¬ s ∣ 1155*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp fs₀ pp.pos (by omega)) qp.pos (by omega)) rp.pos rs
  have total : (∑ a ∈ (1155*p^i*q^j*r^k*s^l).properDivisors, a) + 1155*p^i*q^j*r^k*s^l =
      2304*weight p i*weight q j*weight r k*weight s l := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      sigma_step sp fs' hl (by omega),sigma_step rp fr' hk (by omega),
      sigma_step qp fq' hj (by omega),sigma_step pp fp hi (by omega),base]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have pos : 0 < x := by omega
  have eq : 2304*weight p i*weight q j*weight r k*weight s l = 2310*p^i*q^j*r^k*s^l+x := by
    rw [←total,he]
    ring
  obtain ⟨qh,rh,sh,upper⟩ := bounds hp hq qr rs hi hj hk hl hu pos (by simpa only [mul_assoc] using eq)
  have lo := lower (rows pp qp rp hp ph pq qr qh rh) hi hj hk hl hu pos eq
  have cover := reps pp qp rp sp hp ph pq qh qr rs sh fq fr fs hi hj hk hl hu lo upper
  rw [←mul_assoc 1155,←mul_assoc 1155,←mul_assoc 1155] at cover
  have hn : 0 < 1155*p^i*q^j*r^k*s^l := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) (pow_pos pp.pos _)) (pow_pos qp.pos _)) (pow_pos rp.pos _))
    (pow_pos sp.pos _)
  apply contradict_weird hw hn he _ cover
  rw [mul_assoc 1155,mul_assoc 1155,mul_assoc 1155]
  have hq₁ := Nat.mul_le_mul_right x hq
  omega

end PrimeRange

open PrimeRange in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1.H3 := by
  intro xs ys hmax h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,_,pp,_,hi,hq,_,qp,_,hj,hr,_,rp,_,hk,hs,_,sp,_,hl⟩ := hys
  have ph : p < 1303 := hmax.resolve_left (by decide) (p,i) (by simp)
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨_,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨_,rfl,_,hb⟩,
    ⟨⟨c,ec⟩,_,⟨_,rfl,_,hc⟩,⟨⟨d,ed⟩,_,⟨_,rfl,_,hd⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 1 = ea := ha trivial
  obtain rfl : 1 = eb := hb trivial
  obtain rfl : 1 = ec := hc trivial
  obtain rfl : 1 = ed := hd trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw _
  exact impossible pp qp rp sp hp ph hq (by omega) (by omega) hi hj hk hl bound hw
