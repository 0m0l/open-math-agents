import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Odd weird numbers with initial factors 3,5,7,11 and five primes starting in [1811,1871)

The sum of all divisors of 1155 is 2304. Two intervals of subset sums are separated by a
short gap. Exchanging six units between the coefficients of the first two primes bridges the
gap, since the primes are close. The resulting long interval grows by adding the coefficients
at scales r and pq and then lifting through the final two primes. A small certificate rules
out excesses below the start of this interval using division with remainder.
-/
namespace FivePrimeTail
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

/-- An extra 6(q-p) fits inside the low interval and is larger than the gap. -/
private lemma bridge {p q a b : ℕ} (p₀ : 1811 ≤ p) (pq : p+2 ≤ q) (q₁ : q < 1960)
    (a₀ : 9 ≤ a) (a₁ : a ≤ 1146) (b₀ : 3 ≤ b) (b₁ : b ≤ 1140) :
    ∀ t, 3 ≤ t → t ≤ 2301 → Two p q (t+a*p+b*q) := by
  intro t lo hi
  by_cases h : t ≤ 1146 ∨ 1158 ≤ t
  · refine ⟨t,a,b,?_,low a (by omega) a₁,low b b₀ (by omega),rfl⟩
    exact h.elim (low t lo) (fun h => high t h hi)
  refine ⟨t-6*(q-p),a-6,b+6,low _ (by omega) (by omega),low _ (by omega) (by omega),
    low _ (by omega) (by omega),?_⟩
  rw [Nat.sub_mul,Nat.add_mul]
  have h' := Nat.mul_le_mul_right p (by omega : 6 ≤ a)
  omega

private lemma pair_span {p q : ℕ} (p₀ : 1811 ≤ p) (pq : p+2 ≤ q) (q₁ : q < 1960) :
    Span (Two p q) 30000 4100000 := by
  have first := sweep (P := fun t => Two p q (t+3*q)) (l := 3) (u := 2301) (d := p)
    (by decide : 9 ≤ 1146) (by omega) (fun k ha hb => bridge p₀ pq q₁ ha hb le_rfl (by decide))
  have second := sweep (P := Two p q) (l := 3+1146*p) (u := 2301+1146*p) (d := q)
    (by decide : 3 ≤ 1140) (by omega) (by
      intro k ha hb t lo hi
      have h := bridge p₀ pq q₁ (by decide : 9 ≤ 1146) le_rfl ha hb (t-1146*p) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1146*p ≤ t)] at h)
  intro t lo hi
  by_cases h : 3+1146*p+3*q ≤ t
  · exact second t h (by omega)
  have h' := first (t-3*q) (by omega) (by omega)
  change Two p q (t-3*q+3*q) at h'
  rwa [Nat.sub_add_cancel (by omega : 3*q ≤ t)] at h'

private def Plus (P : ℕ → Prop) (d t : ℕ) : Prop :=
  ∃ x y, P x ∧ Rep 1155 y ∧ t = x+y*d

private lemma add_range {P : ℕ → Prop} {d l u a b : ℕ} (h : Span P l u) (ha : a ≤ b)
    (w : l+d ≤ u+1) (c : Span (Rep 1155) a b) : Span (Plus P d) (l+a*d) (u+b*d) :=
  sweep ha w (fun k hk hk' t hl hu => ⟨t,k,h t hl hu,c k hk hk',rfl⟩)

private lemma triple_span {p q r : ℕ} (p₀ : 1811 ≤ p) (pq : p+2 ≤ q) (q₁ : q < 1960)
    (qr : q < r) (r₁ : r < 2010) : Span (Plus (Two p q) r) 30000 8200000 := by
  have pair := pair_span p₀ pq q₁
  intro t lo hi
  by_cases a : 1158*r+30000 ≤ t
  · exact add_range pair (by decide) (by omega : 30000+r ≤ 4100000+1) high t (by omega) (by omega)
  by_cases b : 3*r+30000 ≤ t
  · exact add_range pair (by decide) (by omega : 30000+r ≤ 4100000+1) low t (by omega) (by omega)
  exact ⟨t,0,pair t lo (by omega),zero _,by simp⟩

private lemma initial_cover {p q r : ℕ} (p₀ : 1811 ≤ p) (pq : p+2 ≤ q) (q₁ : q < 1960)
    (qr : q < r) (r₁ : r < 2010) (fp : ¬ p ∣ 1155) (fq : ¬ q ∣ 1155*p)
    (fr : ¬ r ∣ 1155*p*q) : Span (Rep (1155*p*q*r)) 30000 (1146*(p*q)) := by
  have tri := triple_span p₀ pq q₁ qr r₁
  intro t lo hi
  have vu := Nat.mul_le_mul ((by omega : p ≤ 1960)) q₁.le
  have split : Plus (Plus (Two p q) r) (p*q) t := by
    by_cases a : 30000+3*(p*q) ≤ t
    · exact add_range tri (by decide) (by omega : 30000+p*q ≤ 8200000+1) low t a (by omega)
    by_cases b : 30000+p*q ≤ t
    · exact ⟨t-p*q,1,tri _ (by omega) (by omega),one _,by rw [one_mul]; omega⟩
    exact ⟨t,0,tri t lo (by omega),zero _,by simp⟩
  obtain ⟨u,v,⟨w,h,⟨x,y,z,hx,hy,hz,rfl⟩,hh,rfl⟩,hv,rfl⟩ := split
  have h₁ := join (by omega : 0 < p) fp hx hy
  have h₂ := join (by omega : 0 < p) fp hz hv
  have h₃ := join (by omega : 0 < q) fq h₁ h₂
  have div : 1155 ∣ 1155*p*q := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have h₄ := join (by omega : 0 < r) fr h₃ (enlarge hh div)
  convert h₄ using 1
  ring

private lemma lift {n p u : ℕ} (h : Span (Rep n) 30000 u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 30000+30000*p ≤ u) : Span (Rep (n*p)) 30000 (u*(p+1)) := by
  intro t lo hi
  by_cases small : t ≤ u
  · exact enlarge (h t lo small) (Nat.dvd_mul_right n p)
  rw [mul_add,mul_one,add_comm] at hi
  exact sweep (d := p) (by omega : 30000 ≤ u) (by omega : 30000+p ≤ u+1)
    (fun k hk hk' x hx hx' => join hp fresh (h x hx hx') (h k hk hk')) t (by omega) hi

private lemma exponents {p q r s t i j k l m : ℕ} (hp : 1811 ≤ p) (pq : p < q)
    (qr : q < r) (rs : r < s) (st : s < t) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 0 < l) (hm : 0 < m) (bound : 1155*p^i*q^j*r^k*s^l*t^m < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ m = 1 := by
  have hq := hp.trans pq.le
  have hr := hq.trans qr.le
  have hs := hr.trans rs.le
  have ht := hs.trans st.le
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_left hp i)) (Nat.pow_le_pow_left hq j))
    (Nat.pow_le_pow_left hr k)) (Nat.pow_le_pow_left hs l)) (Nat.pow_le_pow_left ht m)) bound
  rw [mul_assoc 1155,mul_assoc 1155,mul_assoc 1155,mul_assoc 1155,
    ← pow_add,← pow_add,← pow_add,← pow_add] at h
  have upper : i+j+k+l+m < 6 := by
    by_contra! h₀
    have h' := lt_of_le_of_lt (Nat.mul_le_mul_left 1155
      (Nat.pow_le_pow_right (by decide : 0 < 1811) h₀)) h
    norm_num at h'
  omega

private lemma ratio {p q r s t a b c d e : ℕ} (hp : a ≤ p) (hq : b ≤ q) (hr : c ≤ r)
    (hs : d ≤ s) (ht : e ≤ t) :
    (a*b*c*d*e)*((p+1)*(q+1)*(r+1)*(s+1)*(t+1)) ≤
    ((a+1)*(b+1)*(c+1)*(d+1)*(e+1))*(p*q*r*s*t) := by
  have mono {x y : ℕ} (h : x ≤ y) : x*(y+1) ≤ (x+1)*y := by rw [mul_add,add_mul]; simpa
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (mono hp) (mono hq)) (mono hr)) (mono hs)) (mono ht)
  convert h using 1 <;> ring

private lemma bounds {p q r s t x : ℕ} (hp : 1811 ≤ p) (pq : p < q)
    (qr : q < r) (rs : r < s) (st : s < t) (hx : 0 < x)
    (eq : 2304*((p+1)*(q+1)*(r+1)*(s+1)*(t+1)) = 2310*(p*q*r*s*t)+x) :
    q < 1960 ∧ r < 2010 ∧ s < 2120 ∧ x*2010 ≤ 1146*(p*q*r*s*t) := by
  have hq := hp.trans pq.le
  have hr := hq.trans qr.le
  have hs := hr.trans rs.le
  have ht := hs.trans st.le
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have f := ratio hp h (h.trans qr.le) (h.trans (qr.trans rs).le) (h.trans (qr.trans (rs.trans st)).le)
    norm_num at f
    omega
  · by_contra! h
    have f := ratio hp hq h (h.trans rs.le) (h.trans (rs.trans st).le)
    norm_num at f
    omega
  · by_contra! h
    have f := ratio hp hq hr h (h.trans st.le)
    norm_num at f
    omega
  · have f := ratio hp hq hr hs ht
    norm_num at f
    omega

/- In the final linear equation x = T − At, division with remainder gives x ≥ T % A.
All possible primes in the four bounded positions occur in these filtered lists. -/
private def candidates (b : ℕ) : List ℕ :=
  (List.range' 1811 (b-1811)).filter fun p => p.gcd (Nat.factorial 47) == 1

private lemma candidate {p b : ℕ} (pp : p.Prime) (hp : 1811 ≤ p) (hb : p < b) :
    p ∈ candidates b := by
  have cop : p.gcd (Nat.factorial 47) = 1 :=
    pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
  rw [candidates,List.mem_filter,List.mem_range']
  exact ⟨⟨p-1811,by omega,by omega⟩, by simp [cop]⟩

private def check (p q r s : ℕ) : Bool :=
  let T := 2304*(p+1)*(q+1)*(r+1)*(s+1)
  let M := 2310*p*q*r*s
  decide (T < M ∧ 30000 ≤ T%(M-T))

private def row (p : ℕ) : Bool := (candidates 1960).all fun q =>
  (candidates 2010).all fun r => (candidates 2120).all fun s => check p q r s

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private lemma table : (candidates 1871).all row = true := by decide +kernel

private lemma remainder_bound {T M t x : ℕ} (eq : T*(t+1) = M*t+x)
    (spec : T < M ∧ 30000 ≤ T%(M-T)) : 30000 ≤ x := by
  have ht := Nat.mul_le_mul_right t spec.1.le
  have ident : T = (M-T)*t+x := by rw [Nat.sub_mul]; rw [mul_add,mul_one] at eq; omega
  apply le_trans spec.2
  conv_lhs => lhs; rw [ident]
  rw [Nat.mul_add_mod_self_left]
  exact Nat.mod_le _ _

private lemma lower {p q r s t x : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (hp : 1811 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (ph : p < 1871) (qh : q < 1960)
    (rh : r < 2010) (sh : s < 2120)
    (eq : 2304*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) = 2310*p*q*r*s*t+x) : 30000 ≤ x := by
  have checkP := List.all_eq_true.mp table p (candidate pp hp ph)
  have checkQ := List.all_eq_true.mp checkP q (candidate qp (by omega) qh)
  have checkR := List.all_eq_true.mp checkQ r (candidate rp (by omega) rh)
  have ok := List.all_eq_true.mp checkR s (candidate sp (by omega) sh)
  let T := 2304*(p+1)*(q+1)*(r+1)*(s+1)
  let M := 2310*p*q*r*s
  have spec : T < M ∧ 30000 ≤ T%(M-T) := of_decide_eq_true ok
  exact remainder_bound eq spec

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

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

private lemma size_bounds {p q r s t : ℕ} (hp : 1811 ≤ p) (pq : p < q)
    (qr : q < r) (rs : r < s) (bound : 1155*p*q*r*s*t < 10^21) (sh : s < 2120) :
    30000+30000*s ≤ 1146*(p*q) ∧ 30000+30000*t ≤ 1146*(p*q)*(s+1) := by
  have hq := hp.trans pq.le
  have hr := hq.trans qr.le
  have hs := hr.trans rs.le
  have h := lt_of_le_of_lt (Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hp) hq) hr) hs)) bound
  have h₁ := Nat.mul_le_mul_left 1146 (Nat.mul_le_mul hp hq)
  have h₂ := Nat.mul_le_mul h₁ (by omega : 1811 ≤ s+1)
  omega

private lemma upper {p q r s t x : ℕ} (rh : r < 2010) (h : x*2010 ≤ 1146*(p*q*r*s*t)) :
    x ≤ 1146*(p*q)*(s+1)*(t+1) := by
  have h' := Nat.mul_le_mul_left 1146 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left (p*q) rh.le) (by omega : s ≤ s+1)) (by omega : t ≤ t+1))
  apply (Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2010))
  exact (h.trans h').trans_eq (by ring)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma impossible {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (tp : t.Prime) (hp : 1811 ≤ p) (ph : p < 1871) (pq : p+2 ≤ q)
    (qr : q < r) (rs : r < s) (st : s < t)
    (bound : 1155*p*q*r*s*t < 10^21) (hw : Nat.Weird (1155*p*q*r*s*t)) : False := by
  have pq' : p < q := by omega
  have fp : ¬ p ∣ 1155 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have fq : ¬ q ∣ 1155*p := fresh qp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos pq'
  have fr : ¬ r ∣ 1155*p*q := fresh rp (fresh rp
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos (by omega)) qp.pos qr
  have fs : ¬ s ∣ 1155*p*q*r := fresh sp (fresh sp (fresh sp
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos rs
  have ft : ¬ t ∣ 1155*p*q*r*s := fresh tp (fresh tp (fresh tp (fresh tp
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) pp.pos (by omega)) qp.pos (by omega))
    rp.pos (by omega)) sp.pos st
  have total : (∑ i ∈ (1155*p*q*r*s*t).properDivisors, i) + 1155*p*q*r*s*t =
      2304*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime tp ft,append_prime sp fs,append_prime rp fr,append_prime qp fq,
      append_prime pp fp,base]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have hx : 0 < x := by omega
  have eq : 2304*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) = 2310*p*q*r*s*t+x := by
    rw [← total,he]
    ring
  obtain ⟨qh,rh,sh,hx'⟩ := bounds hp pq' qr rs st hx (by simpa only [mul_assoc] using eq)
  have lo := lower pp qp rp sp hp pq' qr rs ph qh rh sh eq
  have hi := upper rh hx'
  have cover := initial_cover hp pq qh qr rh fp fq fr
  obtain ⟨w₁,w₂⟩ := size_bounds hp pq' qr rs bound sh
  have lifted := lift (lift cover sp.pos fs w₁) tp.pos ft w₂
  have pos : 0 < 1155*p*q*r*s*t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) pp.pos) qp.pos) rp.pos) sp.pos) tp.pos
  apply contradict_weird hw pos he _ (lifted x lo hi)
  rw [mul_assoc 1155, mul_assoc 1155, mul_assoc 1155, mul_assoc 1155]
  omega

end FivePrimeTail

open FivePrimeTail in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro xs ys upper h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,⟨t,m⟩,rfl⟩ := List.length_eq_four.mp len
  have ph : p < 1871 := (upper.resolve_left (by decide)) (p,i) (by simp)
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,_,pp,_,hi,hq,_,qp,_,hj,hr,_,rp,_,hk,hs,_,sp,_,hl,ht,_,tp,_,hm⟩ := hys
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
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := exponents (q := q) (r := r) (s := s) (t := t)
    hp (by omega) (by omega) (by omega) (by omega) hi hj hk hl hm bound
  simp only [pow_one] at bound hw
  exact impossible pp qp rp sp tp hp ph hq (by omega) (by omega) (by omega) bound hw

