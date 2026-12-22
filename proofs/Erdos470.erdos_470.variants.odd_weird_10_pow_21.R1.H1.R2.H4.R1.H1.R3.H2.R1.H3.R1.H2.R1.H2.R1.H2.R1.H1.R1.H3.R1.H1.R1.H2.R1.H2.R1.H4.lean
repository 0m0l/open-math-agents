import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-
Formal verification by Astra 6.3 Medium. Fang established the original odd
weird number bound (arXiv:2207.12906). This leaf extends the team's
divisor-band argument to a composite prefix. An increasing list certifies
how to add scaled divisors at each prime step. Maximality of the band
absorbs overlaps even when a prefix prime occurs with higher multiplicity.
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
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u ∨ (d ≤ 5*K ∧ d < u))) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (init : K*v+2*L ≤ wt z) (aux : 5*K*v+2*L ≤ wt z ∨ 2*L ≤ v)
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
      rcases grow with a|a|⟨l,r⟩
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
      · rcases aux with hu|hu
        · have := Nat.mul_le_mul_right v l; omega
        · have m := Nat.mul_le_mul_right v (show d+1 ≤ u from r)
          rw [add_mul,one_mul] at m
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

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (init : 5*K+2*L ≤ wt z) (step : K*W+2*L ≤ S ∧ 5*K*(2*L)+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (split : ∃ R P, M = R*P ∧ bounded W R ∧ P ≤ W*R) (hp : 0 < M) : S*M ≤ wt z := by
  obtain ⟨R,P,meq,mx,upper⟩ := split
  have seed : S ≤ wt z := by
    have h := chain includeCoin (one_dvd M) (by decide) (by rw [mul_one]; omega)
      (Or.inl (by rw [mul_one]; exact init)) ds cert
    simpa using h
  have run (v u : ℕ) (hv : v ∣ M) (hu : 0 < u) (step' : v ≤ W*u) (prev : S*u ≤ wt z) :
      S*v ≤ wt z := by
    have vp := Nat.pos_of_dvd_of_pos hv hp
    have small : 5*K*v+2*L ≤ wt z ∨ 2*L ≤ v := by
      by_cases h : v ≤ 2*L
      · exact .inl ((Nat.add_le_add_right (Nat.mul_le_mul_left (5*K) h) _).trans (step.2.trans seed))
      · exact .inr (by omega)
    refine chain includeCoin hv vp ?_ small ds cert
    have t := Nat.mul_le_mul_right u step.1
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from hu)
    rw [mul_one] at extra
    have := Nat.mul_le_mul_left K step'
    omega
  have grow (b : ℕ) (db : R*b ∣ M) (start : S*b ≤ wt z) : S*(R*b) ≤ wt z := by
    suffices ∀ v, v ∣ R → S*(v*b) ≤ wt z from this R (dvd_refl _)
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro dv
      have top := dvd_trans (Nat.mul_dvd_mul dv (dvd_refl b)) db
      by_cases one : v = 1
      · simpa [one] using start
      obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd one
      have lim := mx q hq (dvd_trans dq dv)
      obtain ⟨u,rfl⟩ := dq
      have pos := Nat.pos_of_dvd_of_pos top hp
      have up := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
      have ul : u < q*u := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt up
      have sm := ih u ul (dvd_trans (dvd_mul_left _ _) dv)
      apply run _ (u*b) top _ _ sm
      · rw [mul_assoc] at pos; exact Nat.pos_of_mul_pos_left pos
      · rw [mul_assoc]; exact Nat.mul_le_mul_right _ lim
  have dr : R ∣ M := by rw [meq]; exact dvd_mul_right _ _
  have dp : P ∣ M := by rw [meq]; exact dvd_mul_left _ _
  have low : S*R ≤ wt z := by simpa using grow 1 (by simpa using dr) (by simpa using seed)
  have second := run P R dp (Nat.pos_of_dvd_of_pos dr hp) upper low
  rw [meq]
  exact grow P (dvd_of_eq meq.symm) second

private lemma concludeBand {B K L S M W A : ℕ}
    (rel : B*M = A*5) (cop : A.Coprime 5) (d3 : 3 ∣ A)
    (split : ∃ R P, M = R*P ∧ bounded W R ∧ P ≤ W*R) (step : K*W+2*L ≤ S ∧ 5*K*(2*L)+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : 5*K+2*L ≤ wt b)
    (cap : 2*B+5*L ≤ 5*S)
    (small : ∀ E : ℕ, 0 < E → 6 ∣ E → E < L → 2*A*5+E = sig (A*5) → hits b E)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert split mp
  have abundant : B*M < wt (B*M).properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2*A*5+E = sig (A*5) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 5 = 6 by decide] at val
  have defA := sig_def np (by decide : 1 < 5) (show A*5 ∣ B*M by rw [rel]) defi
  have h6 : 6 ∣ E := by omega
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
  have lm := Nat.mul_le_mul_left L (show 1 ≤ M from mp)
  rw [mul_one] at lm
  have rep : ∃ w ⊆ (B*M).divisors, wt w = E := by
    by_cases big : L ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · obtain ⟨w,hw',e⟩ := small E (by omega) h6 (by omega) he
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

private def start : Finset ℕ := {1,3,5,9,15,23,31,37}
set_option maxHeartbeats 1800000 in
private lemma initial : band start 23 := by
  intro i lo hi
  change i+23 ≤ 124 at hi
  have top : i ≤ 101 := by omega
  interval_cases i
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{5,23},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{9,23},by decide,by decide⟩
  · exact ⟨{1,9,23},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{37},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{9,31},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{5,37},by decide,by decide⟩
  · exact ⟨{5,15,23},by decide,by decide⟩
  · exact ⟨{1,5,15,23},by decide,by decide⟩
  · exact ⟨{5,9,31},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{9,15,23},by decide,by decide⟩
  · exact ⟨{1,9,15,23},by decide,by decide⟩
  · exact ⟨{3,15,31},by decide,by decide⟩
  · exact ⟨{3,9,15,23},by decide,by decide⟩
  · exact ⟨{5,15,31},by decide,by decide⟩
  · exact ⟨{15,37},by decide,by decide⟩
  · exact ⟨{1,15,37},by decide,by decide⟩
  · exact ⟨{23,31},by decide,by decide⟩
  · exact ⟨{9,15,31},by decide,by decide⟩
  · exact ⟨{1,9,15,31},by decide,by decide⟩
  · exact ⟨{3,23,31},by decide,by decide⟩
  · exact ⟨{3,9,15,31},by decide,by decide⟩
  · exact ⟨{5,23,31},by decide,by decide⟩
  · exact ⟨{23,37},by decide,by decide⟩
  · exact ⟨{9,15,37},by decide,by decide⟩
  · exact ⟨{3,5,23,31},by decide,by decide⟩
  · exact ⟨{9,23,31},by decide,by decide⟩
  · exact ⟨{1,9,23,31},by decide,by decide⟩
  · exact ⟨{5,23,37},by decide,by decide⟩
  · exact ⟨{3,9,23,31},by decide,by decide⟩
  · exact ⟨{1,3,9,23,31},by decide,by decide⟩
  · exact ⟨{31,37},by decide,by decide⟩
  · exact ⟨{15,23,31},by decide,by decide⟩
  · exact ⟨{1,15,23,31},by decide,by decide⟩
  · exact ⟨{3,31,37},by decide,by decide⟩
  · exact ⟨{3,15,23,31},by decide,by decide⟩
  · exact ⟨{5,31,37},by decide,by decide⟩
  · exact ⟨{5,15,23,31},by decide,by decide⟩
  · exact ⟨{15,23,37},by decide,by decide⟩
  · exact ⟨{1,15,23,37},by decide,by decide⟩
  · exact ⟨{9,31,37},by decide,by decide⟩
  · exact ⟨{9,15,23,31},by decide,by decide⟩
  · exact ⟨{1,9,15,23,31},by decide,by decide⟩
  · exact ⟨{5,15,23,37},by decide,by decide⟩
  · exact ⟨{3,9,15,23,31},by decide,by decide⟩
  · exact ⟨{5,9,31,37},by decide,by decide⟩
  · exact ⟨{15,31,37},by decide,by decide⟩
  · exact ⟨{9,15,23,37},by decide,by decide⟩
  · exact ⟨{1,9,15,23,37},by decide,by decide⟩
  · exact ⟨{3,15,31,37},by decide,by decide⟩
  · exact ⟨{3,9,15,23,37},by decide,by decide⟩
  · exact ⟨{5,15,31,37},by decide,by decide⟩
  · exact ⟨{5,9,15,23,37},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23,37},by decide,by decide⟩
  · exact ⟨{23,31,37},by decide,by decide⟩
  · exact ⟨{9,15,31,37},by decide,by decide⟩
  · exact ⟨{1,9,15,31,37},by decide,by decide⟩
  · exact ⟨{3,23,31,37},by decide,by decide⟩
  · exact ⟨{3,9,15,31,37},by decide,by decide⟩
  · exact ⟨{5,23,31,37},by decide,by decide⟩
  · exact ⟨{5,9,15,31,37},by decide,by decide⟩
  · exact ⟨{1,5,9,15,31,37},by decide,by decide⟩
  · exact ⟨{3,5,23,31,37},by decide,by decide⟩
  · exact ⟨{9,23,31,37},by decide,by decide⟩
  · exact ⟨{1,9,23,31,37},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 23, 31, 37, 45, 69, 93, 111, 115, 155, 185, 207, 279, 333, 345, 465, 529, 555, 713, 851, 1035, 1147, 1395, 1587, 1665, 2139, 2553, 2645, 3441, 3565, 4255, 4761, 5735, 6417, 7659, 7935, 10323, 10695, 12765, 16399, 17205, 19573, 23805, 26381, 32085, 38295, 49197, 51615, 58719, 79143, 81995, 97865, 131905, 147591, 176157, 237429, 245985, 293595, 395715, 606763, 737955, 880785, 1187145, 1820289, 3033815, 5460867, 9101445]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma verified : testChain 27304335 9 23 25146609 0 0 divisorsList := by decide

set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro xs ys ht _
  obtain ⟨s0,ht,hl0⟩ := ht
  obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
  obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain ⟨⟨v4,e4⟩, _, ⟨_,rfl,h4,g4⟩, s5,rfl⟩ := List.forall₂_cons_left_iff.mp s4
  obtain rfl := List.forall₂_nil_left_iff.mp s5
  obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨p4,a4⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, O0, u0, l1, _, P1, O1, u1, l2, _, P2, O2, u2, l3, _, P3, O3, u3, l4, _, P4, O4, u4, _⟩
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 2 = e2 := g2 rfl
  subst e2
  change 1 ≤ e3 at h3
  have v3 : 31^e3 = 31^1*31^(e3-1) := by rw [← pow_add, Nat.add_sub_of_le h3]
  change 1 ≤ e4 at h4
  have v4 : 37^e4 = 37^1*37^(e4-1) := by rw [← pow_add, Nat.add_sub_of_le h4]
  intro n hn hw hd
  let M := 31^(e3-1)*37^(e4-1)*p0^a0*p1^a1*p2^a2*p3^a3*p4^a4
  have en : n = 27304335*M := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,M,v3,v4]
    ring
  rw [en] at hn hw hd
  have pow0 : 39 ≤ p0^a0 := le_trans (by omega : _ ≤ p0) (Nat.le_self_pow u0.ne' p0)
  have c0 : p0.Coprime 5 := P0.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have pow1 : 39 ≤ p1^a1 := le_trans (by omega : _ ≤ p1) (Nat.le_self_pow u1.ne' p1)
  have c1 : p1.Coprime 5 := P1.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have pow2 : 39 ≤ p2^a2 := le_trans (by omega : _ ≤ p2) (Nat.le_self_pow u2.ne' p2)
  have c2 : p2.Coprime 5 := P2.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have pow3 : 39 ≤ p3^a3 := le_trans (by omega : _ ≤ p3) (Nat.le_self_pow u3.ne' p3)
  have c3 : p3.Coprime 5 := P3.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have pow4 : p4 ≤ p4^a4 := le_trans (by omega : _ ≤ p4) (Nat.le_self_pow u4.ne' p4)
  have c4 : p4.Coprime 5 := P4.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have hm : 2313441*p4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 31^(e3-1)) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 37^(e4-1))) pow0) pow1) pow2) pow3) pow4)
  have upper := Nat.mul_le_mul_left 27304335 hm
  rw [← mul_assoc] at upper
  let R := 31^(e3-1)*37^(e4-1)*p0^a0*p1^a1*p2^a2*p3^a3*p4^(a4-1)
  have fac : M = R*p4 := by
    unfold M R
    rw [mul_assoc _ (p4^(a4-1)),← pow_succ,Nat.sub_add_cancel u4]
  have minor : 59319*p3 ≤ 31^(e3-1)*37^(e4-1)*p0^a0*p1^a1*p2^a2*p3^a3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 31^(e3-1)) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 37^(e4-1))) pow0) pow1) pow2) (Nat.le_self_pow u3.ne' p3))
  have lowR : 2313441 ≤ R :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 31^(e3-1)) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 37^(e4-1))) pow0) pow1) pow2) pow3) (Nat.succ_le_of_lt (pow_pos P4.pos (a4-1))))
  have u3' : p3 ≤ 2794062 := by
    by_contra! h
    have both := Nat.mul_le_mul (le_trans (Nat.mul_le_mul_left 59319 (by omega : 2794062 ≤ p3)) minor)
      (le_trans (by omega : 2794062 ≤ p4) pow4)
    change _ ≤ M at both
    omega
  have last : bounded 2794062 (p4^(a4-1)) := by
    by_cases eq : a4 = 1
    · intro p hp dv
      simp [eq,hp.not_dvd_one] at dv
    apply bound_pwr P4
    by_contra! h
    have high : 2794062^2 ≤ p4^a4 := (Nat.pow_le_pow_left (by omega : 2794062 ≤ p4) 2).trans
      (Nat.pow_le_pow_right P4.pos (by omega))
    have both := Nat.mul_le_mul ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 31^(e3-1)) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 37^(e4-1))) pow0) pow1) pow2) pow3)) high
    change _ ≤ M at both
    omega
  have mx : ∃ U V, M = U*V ∧ bounded 2794062 U ∧ V ≤ 2794062*U :=
    ⟨R,p4,fac,(bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 31) (by decide : 31 ≤ 2794062) (e3-1)) (bound_pwr (by decide : Nat.Prime 37) (by decide : 37 ≤ 2794062) (e4-1))) (bound_pwr P0 (by omega : p0 ≤ 2794062) a0)) (bound_pwr P1 (by omega : p1 ≤ 2794062) a1)) (bound_pwr P2 (by omega : p2 ≤ 2794062) a2)) (bound_pwr P3 (by omega : p3 ≤ 2794062) a3)) last),by omega⟩
  have cop : Nat.Coprime (5460867*M) 5 := by
    simp only [M,Nat.coprime_mul_iff_left]
    repeat' first | constructor | exact Nat.Coprime.pow_left _ (by assumption) 
  have rel : 27304335*M = 5460867*M*5 := by ring
  have div : 3 ∣ 5460867*M := dvd_mul_of_dvd_left (by decide) _
  refine concludeBand rel cop div mx (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  have cases : E = 6 ∨ E = 12 ∨ E = 18 := by omega
  rcases cases with rfl|rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{3,15},by decide,by decide⟩
