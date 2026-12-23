import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  have seed : S ≤ wt z := by
    have h := chain includeCoin (one_dvd M) (by decide) (by rw [mul_one]; omega)
      (Or.inl (by rw [mul_one]; exact init)) ds cert
    simpa using h
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    have extra : 5*K*v+2*L ≤ wt z ∨ 2*L ≤ v := by
      by_cases h : v ≤ 2*L
      · exact .inl ((Nat.add_le_add_right (Nat.mul_le_mul_left (5*K) h) _).trans (step.2.trans seed))
      · exact .inr (by omega)
    refine chain includeCoin hv vp ?_ extra ds cert
    by_cases one : v = 1
    · rw [one,mul_one]; omega
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step.1)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma concludeBand {B K L S M W A : ℕ}
    (rel : B*M = A*5) (cop : A.Coprime 5) (d3 : 3 ∣ A)
    (mx : bounded W M) (step : K*W+2*L ≤ S ∧ 5*K*(2*L)+2*L ≤ S)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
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

private def start : Finset ℕ := {1,3,5,9,13,15,27}
set_option maxHeartbeats 1800000 in
private lemma initial : band start 12 := by
  intro i lo hi
  change i+12 ≤ 73 at hi
  have top : i ≤ 61 := by omega
  interval_cases i
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{13},by decide,by decide⟩
  · exact ⟨{5,9},by decide,by decide⟩
  · exact ⟨{15},by decide,by decide⟩
  · exact ⟨{3,13},by decide,by decide⟩
  · exact ⟨{3,5,9},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩
  · exact ⟨{1,5,13},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{3,5,13},by decide,by decide⟩
  · exact ⟨{9,13},by decide,by decide⟩
  · exact ⟨{1,9,13},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{3,9,13},by decide,by decide⟩
  · exact ⟨{1,3,9,13},by decide,by decide⟩
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{13,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{3,27},by decide,by decide⟩
  · exact ⟨{3,13,15},by decide,by decide⟩
  · exact ⟨{5,27},by decide,by decide⟩
  · exact ⟨{5,13,15},by decide,by decide⟩
  · exact ⟨{1,5,13,15},by decide,by decide⟩
  · exact ⟨{3,5,27},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{9,13,15},by decide,by decide⟩
  · exact ⟨{1,9,13,15},by decide,by decide⟩
  · exact ⟨{3,9,27},by decide,by decide⟩
  · exact ⟨{13,27},by decide,by decide⟩
  · exact ⟨{5,9,27},by decide,by decide⟩
  · exact ⟨{15,27},by decide,by decide⟩
  · exact ⟨{3,13,27},by decide,by decide⟩
  · exact ⟨{3,5,9,27},by decide,by decide⟩
  · exact ⟨{5,13,27},by decide,by decide⟩
  · exact ⟨{1,5,13,27},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{3,5,13,27},by decide,by decide⟩
  · exact ⟨{9,13,27},by decide,by decide⟩
  · exact ⟨{1,9,13,27},by decide,by decide⟩
  · exact ⟨{9,15,27},by decide,by decide⟩
  · exact ⟨{3,9,13,27},by decide,by decide⟩
  · exact ⟨{1,3,9,13,27},by decide,by decide⟩
  · exact ⟨{5,9,13,27},by decide,by decide⟩
  · exact ⟨{13,15,27},by decide,by decide⟩
  · exact ⟨{5,9,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,13,27},by decide,by decide⟩
  · exact ⟨{3,13,15,27},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27},by decide,by decide⟩
  · exact ⟨{5,13,15,27},by decide,by decide⟩
  · exact ⟨{1,5,13,15,27},by decide,by decide⟩

private def firstList : List ℕ := [1, 3, 5, 9, 13, 15, 27, 39, 45, 61, 65, 81, 117, 135, 183, 195, 305, 351, 405, 549, 585, 793, 915, 1053, 1647, 1755, 2379, 2745, 3965, 4941, 5265, 7137, 8235, 11895, 21411, 24705, 35685, 64233, 107055]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma verifiedFirst : testChain 321165 9 12 309003 0 0 firstList := by decide

private def divisorsList : List ℕ := [1, 3, 5, 9, 13, 15, 27, 39, 45, 61, 65, 81, 117, 135, 157, 183, 195, 305, 351, 405, 471, 549, 585, 785, 793, 915, 1053, 1413, 1647, 1755, 2041, 2355, 2379, 2745, 3965, 4239, 4941, 5265, 6123, 7065, 7137, 8235, 9577, 10205, 11895, 12717, 18369, 21195, 21411, 24705, 28731, 30615, 35685, 47885, 55107, 63585, 64233, 86193, 91845, 107055, 124501, 143655, 165321, 258579, 275535, 321165, 373503, 430965, 622505, 775737, 826605, 1120509, 1292895, 1867515, 3361527, 3878685, 5602545, 10084581, 16807635]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma verified : testChain 50422905 9 12 49143639 0 0 divisorsList := by decide

set_option maxHeartbeats 2900000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  constructor
  · intro xs ys ht _
    obtain ⟨s0,ht,hl0⟩ := ht
    obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
    obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
    obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
    obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
    obtain rfl := List.forall₂_nil_left_iff.mp s4
    obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
    obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
    obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
    obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
    obtain ⟨⟨p4,a4⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
    obtain ⟨⟨p5,a5⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
    obtain rfl := List.length_eq_zero_iff.mp hl6
    simp only [List.foldr_cons, List.foldr_nil] at ht
    rcases ht with ⟨l0, _, P0, O0, u0, l1, _, P1, O1, u1, l2, _, P2, O2, u2, l3, _, P3, O3, u3, l4, _, P4, O4, u4, l5, _, P5, O5, u5, _⟩
    have eq0 : 4 = e0 := g0 rfl
    subst e0
    have eq1 : 1 = e1 := g1 rfl
    subst e1
    change 1 ≤ e2 at h2
    have v2 : 13^e2 = 13^1*13^(e2-1) := by rw [← pow_add, Nat.add_sub_of_le h2]
    change 1 ≤ e3 at h3
    have v3 : 61^e3 = 61^1*61^(e3-1) := by rw [← pow_add, Nat.add_sub_of_le h3]
    intro n hn hw hd
    let M := 13^(e2-1)*61^(e3-1)*p0^a0*p1^a1*p2^a2*p3^a3*p4^a4*p5^a5
    have en : n = 321165*M := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,M,v2,v3]
      ring
    rw [en] at hn hw hd
    have pow0 : 159 ≤ p0^a0 := le_trans (by omega : _ ≤ p0) (Nat.le_self_pow u0.ne' p0)
    have c0 : p0.Coprime 5 := P0.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow1 : 159 ≤ p1^a1 := le_trans (by omega : _ ≤ p1) (Nat.le_self_pow u1.ne' p1)
    have c1 : p1.Coprime 5 := P1.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow2 : 159 ≤ p2^a2 := le_trans (by omega : _ ≤ p2) (Nat.le_self_pow u2.ne' p2)
    have c2 : p2.Coprime 5 := P2.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow3 : 159 ≤ p3^a3 := le_trans (by omega : _ ≤ p3) (Nat.le_self_pow u3.ne' p3)
    have c3 : p3.Coprime 5 := P3.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow4 : 159 ≤ p4^a4 := le_trans (by omega : _ ≤ p4) (Nat.le_self_pow u4.ne' p4)
    have c4 : p4.Coprime 5 := P4.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow5 : p5 ≤ p5^a5 := le_trans (by omega : _ ≤ p5) (Nat.le_self_pow u5.ne' p5)
    have c5 : p5.Coprime 5 := P5.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have hm : 101621504799*p5 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 13^(e2-1)) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 61^(e3-1))) pow0) pow1) pow2) pow3) pow4) pow5)
    have upper := Nat.mul_le_mul_left 321165 hm
    rw [← mul_assoc] at upper
    have mx : bounded 34331 M := (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 13) (by decide : 13 ≤ 34331) (e2-1)) (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 34331) (e3-1))) (bound_pwr P0 (by omega : p0 ≤ 34331) a0)) (bound_pwr P1 (by omega : p1 ≤ 34331) a1)) (bound_pwr P2 (by omega : p2 ≤ 34331) a2)) (bound_pwr P3 (by omega : p3 ≤ 34331) a3)) (bound_pwr P4 (by omega : p4 ≤ 34331) a4)) (bound_pwr P5 (by omega : p5 ≤ 34331) a5))
    have cop : Nat.Coprime (64233*M) 5 := by
      simp only [M,Nat.coprime_mul_iff_left]
      repeat' first | constructor | exact Nat.Coprime.pow_left _ (by assumption) 
    have rel : 321165*M = 64233*M*5 := by ring
    have div : 3 ∣ 64233*M := dvd_mul_of_dvd_left (by decide) _
    refine concludeBand rel cop div mx (by decide) firstList verifiedFirst start (by decide) initial (by decide) (by decide) ?_ hw hd
    intro E pos h6 lo he
    have cases : E = 6 := by omega
    subst E
    exact ⟨{1,5},by decide,by decide⟩
  · intro xs ys ht _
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
    have eq0 : 4 = e0 := g0 rfl
    subst e0
    have eq1 : 1 = e1 := g1 rfl
    subst e1
    change 1 ≤ e2 at h2
    have v2 : 13^e2 = 13^1*13^(e2-1) := by rw [← pow_add, Nat.add_sub_of_le h2]
    change 1 ≤ e3 at h3
    have v3 : 61^e3 = 61^1*61^(e3-1) := by rw [← pow_add, Nat.add_sub_of_le h3]
    have eq4 : 1 = e4 := g4 rfl
    subst e4
    intro n hn hw hd
    let M := 13^(e2-1)*61^(e3-1)*p0^a0*p1^a1*p2^a2*p3^a3*p4^a4
    have en : n = 50422905*M := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,M,v2,v3]
      ring
    rw [en] at hn hw hd
    have pow0 : 165 ≤ p0^a0 := le_trans (by omega : _ ≤ p0) (Nat.le_self_pow u0.ne' p0)
    have c0 : p0.Coprime 5 := P0.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow1 : 165 ≤ p1^a1 := le_trans (by omega : _ ≤ p1) (Nat.le_self_pow u1.ne' p1)
    have c1 : p1.Coprime 5 := P1.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow2 : 165 ≤ p2^a2 := le_trans (by omega : _ ≤ p2) (Nat.le_self_pow u2.ne' p2)
    have c2 : p2.Coprime 5 := P2.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow3 : 165 ≤ p3^a3 := le_trans (by omega : _ ≤ p3) (Nat.le_self_pow u3.ne' p3)
    have c3 : p3.Coprime 5 := P3.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have pow4 : p4 ≤ p4^a4 := le_trans (by omega : _ ≤ p4) (Nat.le_self_pow u4.ne' p4)
    have c4 : p4.Coprime 5 := P4.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    have hm : 741200625*p4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 13^(e2-1)) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 61^(e3-1))) pow0) pow1) pow2) pow3) pow4)
    have upper := Nat.mul_le_mul_left 50422905 hm
    rw [← mul_assoc] at upper
    have mx : bounded 5460401 M := (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 13) (by decide : 13 ≤ 5460401) (e2-1)) (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 5460401) (e3-1))) (bound_pwr P0 (by omega : p0 ≤ 5460401) a0)) (bound_pwr P1 (by omega : p1 ≤ 5460401) a1)) (bound_pwr P2 (by omega : p2 ≤ 5460401) a2)) (bound_pwr P3 (by omega : p3 ≤ 5460401) a3)) (bound_pwr P4 (by omega : p4 ≤ 5460401) a4))
    have cop : Nat.Coprime (10084581*M) 5 := by
      simp only [M,Nat.coprime_mul_iff_left]
      repeat' first | constructor | exact Nat.Coprime.pow_left _ (by assumption) 
    have rel : 50422905*M = 10084581*M*5 := by ring
    have div : 3 ∣ 10084581*M := dvd_mul_of_dvd_left (by decide) _
    refine concludeBand rel cop div mx (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) ?_ hw hd
    intro E pos h6 lo he
    have cases : E = 6 := by omega
    subst E
    exact ⟨{1,5},by decide,by decide⟩
