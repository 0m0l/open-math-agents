import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum band argument.
Size forces all five large primes to occur exactly once. A divisor-sum
ratio bounds the first prime by 2000. Growing a band at two scales then
covers every large enough excess. The missing excess 2 is impossible
modulo 3 because no factor of the divisor sum can be divisible by 3.
-/
open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma sig_def {n d z : ℕ} (hn : 0 < n) (hz : 1 < z)
    (hd : d*z ∣ n) (h : ∀ k ∈ n.properDivisors, k.Deficient) : sig d < 2*d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
  have hlt : d < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
    (Nat.le_of_dvd hn hd)
  have hh := h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
  unfold Nat.Deficient at hh
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)
private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma wide {B K L G S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (gap : 2*L ≤ 2*G*v) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K G S 0 0 ds) : S*v ≤ wt z := by
  suffices ∀ ds p u, testChain B K G S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def coins : List ℕ := [1,3,5,9,13,15,25,27,39,45,65,75,81,117,135,195,225,325,351,405,585,675,975,1053,1755,2025,2925,5265,8775]
private lemma certify : testChain 26325 25 12 26189 0 0 coins := by decide
private lemma scaled : testChain 26325 9 1 26189 0 0 coins := by decide

private lemma expand {t M : ℕ} (tl : 967 ≤ t) (tu : t ≤ 2000)
    (mx : bounded 50000 M) (mp : 0 < M)
    (z : Finset ℕ) (closed : ∀ x, x ∣ 26325*(t*M) → x+2*12 ≤ wt z → x ∈ z)
    (initial : 25+2*12 ≤ wt z) : 26189*(t*M) ≤ wt z := by
  suffices ∀ v, v ∣ M → 26189*(t*v) ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro dv
    have vp := Nat.pos_of_dvd_of_pos dv mp
    have get : 26189*v ≤ wt z := by
      refine chain closed (dvd_trans dv (dvd_mul_left M t)) vp ?_ coins certify
      by_cases one : v = 1
      · simpa [one] using initial
      obtain ⟨p,P,d⟩ := Nat.exists_prime_and_dvd one
      have lim := mx p P (dvd_trans d dv)
      obtain ⟨u,rfl⟩ := d
      have up := Nat.pos_of_mul_pos_left vp
      have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right P.one_lt up
      have sm := ih u ul (dvd_trans (dvd_mul_left _ _) dv)
      have a : 25*p+24 ≤ 26189*t := by omega
      have l := Nat.mul_le_mul_right u a
      rw [add_mul,mul_assoc,mul_assoc] at l
      omega
    have tp : 0 < t*v := Nat.mul_pos (by omega) vp
    have low := Nat.mul_le_mul_right v tl
    refine wide closed (Nat.mul_dvd_mul (dvd_refl t) dv) tp ?_ ?_ coins scaled
    · omega
    · have a : 9*t+24 ≤ 26189 := by omega
      have l := Nat.mul_le_mul_right v a
      rw [add_mul,mul_assoc] at l
      omega
private lemma concludeBand {B K L S M A : ℕ}
    (rel : B*M = A*25) (cop : A.Coprime 25) 
    (mx : ∀ z : Finset ℕ, (∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z) →
      K+2*L ≤ wt z → S*M ≤ wt z)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 12*B+25*L ≤ 25*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*25+E = sig (A*25) → hits b E)
    (hw : (B*M).Weird) (defi : ∀ d ∈ (B*M).properDivisors, d.Deficient) : False := by
  have np := hw.1.pos
  have mp := Nat.pos_of_mul_pos_left np
  have sub : b ⊆ (B*M).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (sb _ hd) M,np.ne'⟩
  classical
  let family := (B*M).divisors.powerset.filter (fun u => band u L)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr sub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ (B*M).divisors := Nat.mem_divisors.mpr ⟨hx,np.ne'⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx np
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := mx z closed (wi.trans (maxz b hmc))
  have abundant : B*M < wt (B*M).properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2*A*25+E = sig (A*25) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 25 = 31 by decide] at val
  have defA := sig_def np (by decide : 1 < 25) (show A*25 ∣ B*M by rw [rel]) defi
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
  have lm := Nat.mul_le_mul_left L (show 1 ≤ M from mp)
  rw [mul_one] at lm
  have rep : ∃ w ⊆ (B*M).divisors, wt w = E := by
    by_cases big : L ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · obtain ⟨w,hw',e⟩ := small E (by omega) (by omega) he
      exact ⟨w,hw'.trans sub,e⟩
  obtain ⟨w,hw',e⟩ := rep
  have sp : w ⊆ (B*M).properDivisors := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    have le : x ≤ wt w := single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le _) hx
    exact ⟨(Nat.mem_divisors.mp (hw' hx)).1,by omega⟩
  apply hw.2
  refine ⟨np,(B*M).properDivisors \ w,sdiff_subset,?_⟩
  have eq := sum_sdiff (f := fun i => i) sp
  unfold wt at e hE
  omega

private def start : Finset ℕ := {1,3,5,9,13,15,25}
private lemma initial : band start 12 := by
  intro i lo hi
  change i+12 ≤ 71 at hi
  have u : i ≤ 59 := by omega
  interval_cases i
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{13},by decide,by decide⟩
  · exact ⟨{1,13},by decide,by decide⟩
  · exact ⟨{15},by decide,by decide⟩
  · exact ⟨{1,15},by decide,by decide⟩
  · exact ⟨{1,3,13},by decide,by decide⟩
  · exact ⟨{3,15},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{1,5,15},by decide,by decide⟩
  · exact ⟨{9,13},by decide,by decide⟩
  · exact ⟨{1,9,13},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{3,25},by decide,by decide⟩
  · exact ⟨{1,3,25},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{1,3,13,15},by decide,by decide⟩
  · exact ⟨{3,5,25},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{3,5,13,15},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{13,25},by decide,by decide⟩
  · exact ⟨{1,13,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{1,3,13,25},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{1,5,15,25},by decide,by decide⟩
  · exact ⟨{9,13,25},by decide,by decide⟩
  · exact ⟨{1,9,13,25},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{1,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,9,13,25},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{13,15,25},by decide,by decide⟩
  · exact ⟨{1,13,15,25},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,13,15,25},by decide,by decide⟩
  · exact ⟨{1,3,13,15,25},by decide,by decide⟩
  · exact ⟨{5,13,15,25},by decide,by decide⟩
  · exact ⟨{1,5,13,15,25},by decide,by decide⟩
private lemma smallH {n E D : ℕ} (odd : Odd n) (mult : 4 ∣ D)
    (pos : 0<E) (lo : E<12) (eq : 2*n+E = D) : E=2 ∨ E=6 ∨ E=10 := by
  obtain ⟨w,hw⟩ := odd
  omega

private lemma noTwo {n D : ℕ} (dv : 3 ∣ n) (v : D%3=0 ∨ D%3=1) (eq : 2*n+2=D) : False := by
  omega


private lemma modStep {y x b : ℕ} (hy : y%3=0 ∨ y%3=b) (X : x.Prime) (hx : 3<x) :
    (y*(1+x))%3 = 0 ∨ (y*(1+x))%3 = (b*2)%3 := by
  have ne : x%3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime X).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  have hx' : (1+x)%3=0 ∨ (1+x)%3=2 := by omega
  rw [Nat.mul_mod]
  rcases hy with a|a <;> rcases hx' with d|d <;> simp [a,d]

private lemma sigBase : sig 26325 = 52514 := by
  change sig (81*25*13) = _
  rw [sig_mul (by decide : Nat.Coprime (81*25) 13),sig_mul (by decide : Nat.Coprime 81 25)]
  rw [show sig 81 = 121 by decide,show sig 25=31 by decide,sig_prime (by norm_num : Nat.Prime 13)]

set_option maxHeartbeats 330000 in
private lemma boxH (t p q r s : ℕ) (T : t.Prime) (P : p.Prime) (Q : q.Prime) (R : r.Prime) (S : s.Prime)
    (ht : 967 ≤ t) (hp : t+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (e a b c f : ℕ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) :
    let n := 26325*t^e*p^a*q^b*r^c*s^f
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  have sum : e+a+b+c+f ≤ 5 := by
    by_contra! h
    have low : 26325*967^6 ≤ n := by
      refine (Nat.mul_le_mul_left 26325 (Nat.pow_le_pow_right (by decide : 0 < 967) h)).trans ?_
      rw [pow_add,pow_add,pow_add,pow_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left ht _)) (Nat.pow_le_pow_left (by clear * - ht hp hq hr hs; omega) _))
        (Nat.pow_le_pow_left (by clear * - ht hp hq hr hs; omega) _)) (Nat.pow_le_pow_left (by clear * - ht hp hq hr hs; omega) _))
        (Nat.pow_le_pow_left (by clear * - ht hp hq hr hs; omega) _)
    clear * - low top; omega
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : e=1 ∧ a=1 ∧ b=1 ∧ c=1 ∧ f=1 := by omega
  let M := p*q*r*s
  have en : n = 26325*(t*M) := by simp only [n,M,pow_one]; ring
  rw [en] at top hw hd
  have smax : s ≤ 50000 := by
    have low : 26325*(967*(967*967*967*s)) ≤ 26325*(t*M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (by clear * - ht hp hq hr hs; omega) (by clear * - ht hp hq hr hs; omega)) (by clear * - ht hp hq hr hs; omega))))
    clear * - low top; omega
  have bd {x : ℕ} (X : x.Prime) (b : x ≤ 50000) : bounded 50000 x := by simpa using bound_pwr X b 1
  have br : bounded 50000 M := bound_prod (bound_prod (bound_prod (bd P (by clear * - ht hp hq hr hs smax; omega)) (bd Q (by clear * - ht hp hq hr hs smax; omega)))
    (bd R (by clear * - ht hp hq hr hs smax; omega))) (bd S smax)
  have CP {x : ℕ} (X : x.Prime) (b : 967 ≤ x) : Nat.Coprime 26325 x := by
    have f {i : ℕ} (hi : 0 < i) (lo : i < 967) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd hi d; omega)).symm
    change Nat.Coprime (81*325) x
    exact (f (i:=81) (by decide) (by decide)).mul_left (f (i:=325) (by decide) (by decide))
  have sigV : sig (26325*(t*M)) = 52514*(1+t)*(1+p)*(1+q)*(1+r)*(1+s) := by
    have cp := (Nat.coprime_primes T P).mpr (show t ≠ p by clear * - ht hp hq hr hs; omega)
    have cq := (Nat.coprime_primes T Q).mpr (show t ≠ q by clear * - ht hp hq hr hs; omega)
    have cr := (Nat.coprime_primes T R).mpr (show t ≠ r by clear * - ht hp hq hr hs; omega)
    have cs := (Nat.coprime_primes T S).mpr (show t ≠ s by clear * - ht hp hq hr hs; omega)
    have pq := (Nat.coprime_primes P Q).mpr (show p ≠ q by clear * - ht hp hq hr hs; omega)
    have pr := (Nat.coprime_primes P R).mpr (show p ≠ r by clear * - ht hp hq hr hs; omega)
    have ps := (Nat.coprime_primes P S).mpr (show p ≠ s by clear * - ht hp hq hr hs; omega)
    have qr := (Nat.coprime_primes Q R).mpr (show q ≠ r by clear * - ht hp hq hr hs; omega)
    have qs := (Nat.coprime_primes Q S).mpr (show q ≠ s by clear * - ht hp hq hr hs; omega)
    have rs := (Nat.coprime_primes R S).mpr (show r ≠ s by clear * - ht hp hq hr hs; omega)
    have cm : Nat.Coprime 26325 (t*M) := (CP T ht).mul_right
      ((((CP P (by clear * - ht hp hq hr hs; omega)).mul_right (CP Q (by clear * - ht hp hq hr hs; omega))).mul_right (CP R (by clear * - ht hp hq hr hs; omega))).mul_right (CP S (by clear * - ht hp hq hr hs; omega)))
    rw [sig_mul cm,sigBase]
    unfold M
    rw [sig_mul (((cp.mul_right cq).mul_right cr).mul_right cs),
      sig_mul ((ps.mul_left qs).mul_left rs),sig_mul (pr.mul_left qr),sig_mul pq,
      sig_prime T,sig_prime P,sig_prime Q,sig_prime R,sig_prime S]
    ring
  have tu : t ≤ 2000 := by
    by_contra! h
    have f {x : ℕ} (l : 2000 ≤ x) : 2000*(1+x) ≤ 2001*x := by omega
    have k := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (f (x:=t) (by clear * - h hp hq hr hs; omega))
      (f (x:=p) (by clear * - h hp hq hr hs; omega))) (f (x:=q) (by clear * - h hp hq hr hs; omega))) (f (x:=r) (by clear * - h hp hq hr hs; omega))) (f (x:=s) (by clear * - h hp hq hr hs; omega))
    have v : 2000^5*((1+t)*(1+p)*(1+q)*(1+r)*(1+s)) ≤ 2001^5*(t*M) := by
      unfold M; convert k using 1 <;> ring
    have ab : 2*(26325*(t*M)) < sig (26325*(t*M)) := by
      have big : 26325*(t*M) < wt (26325*(t*M)).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at big; clear * - big; omega
    rw [sigV] at ab
    have num : 52514*2001^5 ≤ 52650*2000^5 := by decide
    have hi := Nat.mul_le_mul_right (t*M) num
    have contradictionRatio (x y : ℕ) (rate : 2000^5*x ≤ 2001^5*y) (gt : 2*(26325*y) < 52514*x) : False := by
      linarith only [rate,gt]
    rw [show 52514*(1+t)*(1+p)*(1+q)*(1+r)*(1+s) = 52514*((1+t)*(1+p)*(1+q)*(1+r)*(1+s)) by simp only [mul_assoc]] at ab
    exact contradictionRatio _ _ v ab
  have cp {x : ℕ} (X : x.Prime) (lo : 25 < x) : x.Coprime 25 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 25) h; omega)
  have co : (1053*(t*M)).Coprime 25 := Nat.Coprime.mul_left (by decide)
    ((cp T (by clear * - ht hp hq hr hs; omega)).mul_left ((((cp P (by clear * - ht hp hq hr hs; omega)).mul_left (cp Q (by clear * - ht hp hq hr hs; omega))).mul_left
      (cp R (by clear * - ht hp hq hr hs; omega))).mul_left (cp S (by clear * - ht hp hq hr hs; omega))))
  have rel : 26325*(t*M) = 1053*(t*M)*25 := by ring
  have mp : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.pos Q.pos) R.pos) S.pos
  refine concludeBand rel co (expand ht tu br mp) start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos lo eq
  rw [mul_assoc,← rel,sigV] at eq
  have ev : 2 ∣ 1+t := by obtain ⟨w,hw⟩ := T.odd_of_ne_two (by clear * - ht hp hq hr hs; omega); clear * - hw; omega
  have ep : 2 ∣ 1+p := by obtain ⟨w,hw⟩ := P.odd_of_ne_two (by clear * - ht hp hq hr hs; omega); clear * - hw; omega
  have mult : 4 ∣ 52514*(1+t)*(1+p)*(1+q)*(1+r)*(1+s) := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_mul_of_dvd_right ev _) ep) _) _) _
  have oddN : Odd (26325*(t*M)) := (show Odd 26325 by decide).mul ((T.odd_of_ne_two (by clear * - ht hp hq hr hs; omega)).mul
    ((((P.odd_of_ne_two (by clear * - ht hp hq hr hs; omega)).mul (Q.odd_of_ne_two (by clear * - ht hp hq hr hs; omega))).mul (R.odd_of_ne_two (by clear * - ht hp hq hr hs; omega))).mul
      (S.odd_of_ne_two (by clear * - ht hp hq hr hs; omega))))
  rcases smallH oddN mult pos lo eq with rfl|rfl|rfl
  · have v := modStep (modStep (modStep (modStep (modStep
      (by decide : 52514%3=0 ∨ 52514%3=2) T (by clear * - ht hp hq hr hs; omega)) P (by clear * - ht hp hq hr hs; omega)) Q (by clear * - ht hp hq hr hs; omega)) R (by clear * - ht hp hq hr hs; omega)) S (by clear * - ht hp hq hr hs; omega)
    change _ = 0 ∨ _ = 1 at v
    exact False.elim (noTwo (dvd_mul_of_dvd_left (by decide) _) v eq)
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{1,9},by decide,by decide⟩

private lemma caseH :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 4, true), (5, 2, true), (13, 1, true), (1087, 1, false)] 1089 4 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨s,f⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,hr,_,R,_,hc,hs,_,S,_,hf,_⟩
  have eq0 : 4 = e0 := g0 rfl
  have eq1 : 2 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  subst e0 e1 e2
  intro n top hw hd
  have T : Nat.Prime 1087 := by norm_num
  have en : n = 26325*1087^e3*p^a*q^b*r^c*s^f := by simp [n]; ring
  rw [en] at top hw hd
  exact boxH 1087 p q r s T P Q R S (by decide) hp hq hr hs e3 a b c f he3 ha hb hc hf top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := caseH
