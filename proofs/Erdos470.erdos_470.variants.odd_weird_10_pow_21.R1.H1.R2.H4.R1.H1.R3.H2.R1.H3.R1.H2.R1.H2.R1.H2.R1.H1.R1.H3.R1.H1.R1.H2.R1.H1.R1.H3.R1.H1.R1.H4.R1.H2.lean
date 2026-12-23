import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1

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
    (rel : B*M = A*9) (cop : A.Coprime 9)
    (mx : bounded W M) (step : K*W+2*L ≤ S ∧ 5*K*(2*L)+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : 5*K+2*L ≤ wt b)
    (cap : 8*B+9*L ≤ 9*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*9+E = sig (A*9) → hits b E)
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
  have he : 2*A*9+E = sig (A*9) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 9 = 13 by decide] at val
  have defA := sig_def np (by decide : 1 < 9) (show A*9 ∣ B*M by rw [rel]) defi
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

private def start : Finset ℕ := {1,3,5,9,15,25,45,47}
set_option maxHeartbeats 1800000 in
private lemma initial : band start 37 := by
  intro i lo hi
  change i+37 ≤ 150 at hi
  have top : i ≤ 113 := by omega
  interval_cases i
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{1,45},by decide,by decide⟩
  · exact ⟨{47},by decide,by decide⟩
  · exact ⟨{3,45},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{1,5,45},by decide,by decide⟩
  · exact ⟨{5,47},by decide,by decide⟩
  · exact ⟨{3,5,45},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{1,9,45},by decide,by decide⟩
  · exact ⟨{9,47},by decide,by decide⟩
  · exact ⟨{3,9,45},by decide,by decide⟩
  · exact ⟨{1,3,9,45},by decide,by decide⟩
  · exact ⟨{5,9,45},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{1,15,45},by decide,by decide⟩
  · exact ⟨{15,47},by decide,by decide⟩
  · exact ⟨{3,15,45},by decide,by decide⟩
  · exact ⟨{1,3,15,45},by decide,by decide⟩
  · exact ⟨{5,15,45},by decide,by decide⟩
  · exact ⟨{1,5,15,45},by decide,by decide⟩
  · exact ⟨{5,15,47},by decide,by decide⟩
  · exact ⟨{3,5,15,45},by decide,by decide⟩
  · exact ⟨{9,15,45},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{1,25,45},by decide,by decide⟩
  · exact ⟨{25,47},by decide,by decide⟩
  · exact ⟨{3,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,45},by decide,by decide⟩
  · exact ⟨{5,25,45},by decide,by decide⟩
  · exact ⟨{1,5,25,45},by decide,by decide⟩
  · exact ⟨{5,25,47},by decide,by decide⟩
  · exact ⟨{3,5,25,45},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{1,9,25,45},by decide,by decide⟩
  · exact ⟨{9,25,47},by decide,by decide⟩
  · exact ⟨{3,9,25,45},by decide,by decide⟩
  · exact ⟨{1,3,9,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,45},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{1,15,25,45},by decide,by decide⟩
  · exact ⟨{15,25,47},by decide,by decide⟩
  · exact ⟨{3,15,25,45},by decide,by decide⟩
  · exact ⟨{1,3,15,25,45},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{1,5,15,25,45},by decide,by decide⟩
  · exact ⟨{45,47},by decide,by decide⟩
  · exact ⟨{1,45,47},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,45,47},by decide,by decide⟩
  · exact ⟨{9,15,25,47},by decide,by decide⟩
  · exact ⟨{5,45,47},by decide,by decide⟩
  · exact ⟨{1,5,45,47},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,45,47},by decide,by decide⟩
  · exact ⟨{9,45,47},by decide,by decide⟩
  · exact ⟨{1,9,45,47},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,45,47},by decide,by decide⟩
  · exact ⟨{1,3,9,45,47},by decide,by decide⟩
  · exact ⟨{5,9,45,47},by decide,by decide⟩
  · exact ⟨{15,45,47},by decide,by decide⟩
  · exact ⟨{1,15,45,47},by decide,by decide⟩
  · exact ⟨{3,5,9,45,47},by decide,by decide⟩
  · exact ⟨{3,15,45,47},by decide,by decide⟩
  · exact ⟨{1,3,15,45,47},by decide,by decide⟩
  · exact ⟨{5,15,45,47},by decide,by decide⟩
  · exact ⟨{1,5,15,45,47},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 25, 45, 47, 53, 61, 67, 75, 141, 159, 183, 201, 225, 235, 265, 305, 335, 423, 477, 549, 603, 705, 795, 915, 1005, 1175, 1325, 1525, 1675, 2115, 2385, 2491, 2745, 2867, 3015, 3149, 3233, 3525, 3551, 3975, 4087, 4575, 5025, 7473, 8601, 9447, 9699, 10575, 10653, 11925, 12261, 12455, 13725, 14335, 15075, 15745, 16165, 17755, 20435, 22419, 25803, 28341, 29097, 31959, 36783, 37365, 43005, 47235, 48495, 53265, 61305, 62275, 71675, 78725, 80825, 88775, 102175, 112095, 129015, 141705, 145485, 151951, 159795, 166897, 183915, 186825, 192089, 215025, 216611, 236175, 242475, 266325, 306525, 455853, 500691, 560475, 576267, 645075, 649833, 708525, 727425, 759755, 798975, 834485, 919575, 960445, 1083055, 1367559, 1502073, 1728801, 1949499, 2279265, 2503455, 2881335, 3249165, 3798775, 4172425, 4802225, 5415275, 6837795, 7510365, 8644005, 9747495, 10180717, 11396325, 12517275, 14406675, 16245825, 30542151, 34188975, 37551825, 43220025, 48737475, 50903585, 91626453, 152710755, 254517925, 458132265, 763553775]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma verified : testChain 2290661325 10 37 2113271091 0 0 divisorsList := by decide

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro xs ys ht _
  obtain ⟨s0,ht,hl0⟩ := ht
  obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
  obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain ⟨⟨v4,e4⟩, _, ⟨_,rfl,h4,g4⟩, s5,rfl⟩ := List.forall₂_cons_left_iff.mp s4
  obtain ⟨⟨v5,e5⟩, _, ⟨_,rfl,h5,g5⟩, s6,rfl⟩ := List.forall₂_cons_left_iff.mp s5
  obtain rfl := List.forall₂_nil_left_iff.mp s6
  obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, O0, u0, l1, _, P1, O1, u1, l2, _, P2, O2, u2, l3, _, P3, O3, u3, _⟩
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  change 2 ≤ e1 at h1
  have v1 : 5^e1 = 5^2*5^(e1-2) := by rw [← pow_add, Nat.add_sub_of_le h1]
  change 1 ≤ e2 at h2
  have v2 : 47^e2 = 47^1*47^(e2-1) := by rw [← pow_add, Nat.add_sub_of_le h2]
  change 1 ≤ e3 at h3
  have v3 : 53^e3 = 53^1*53^(e3-1) := by rw [← pow_add, Nat.add_sub_of_le h3]
  change 1 ≤ e4 at h4
  have v4 : 61^e4 = 61^1*61^(e4-1) := by rw [← pow_add, Nat.add_sub_of_le h4]
  change 1 ≤ e5 at h5
  have v5 : 67^e5 = 67^1*67^(e5-1) := by rw [← pow_add, Nat.add_sub_of_le h5]
  intro n hn hw hd
  let M := 5^(e1-2)*47^(e2-1)*53^(e3-1)*61^(e4-1)*67^(e5-1)*p0^a0*p1^a1*p2^a2*p3^a3
  have en : n = 2290661325*M := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,M,v1,v2,v3,v4,v5]
    ring
  rw [en] at hn hw hd
  have pow0 : 69 ≤ p0^a0 := le_trans (by omega : _ ≤ p0) (Nat.le_self_pow u0.ne' p0)
  have c0 : p0.Coprime 9 := P0.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega)
  have pow1 : 69 ≤ p1^a1 := le_trans (by omega : _ ≤ p1) (Nat.le_self_pow u1.ne' p1)
  have c1 : p1.Coprime 9 := P1.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega)
  have pow2 : 69 ≤ p2^a2 := le_trans (by omega : _ ≤ p2) (Nat.le_self_pow u2.ne' p2)
  have c2 : p2.Coprime 9 := P2.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega)
  have pow3 : p3 ≤ p3^a3 := le_trans (by omega : _ ≤ p3) (Nat.le_self_pow u3.ne' p3)
  have c3 : p3.Coprime 9 := P3.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega)
  have hm : 328509*p3 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 5^(e1-2)) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 47^(e2-1))) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 53^(e3-1))) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 61^(e4-1))) (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 67^(e5-1))) pow0) pow1) pow2) pow3)
  have upper := Nat.mul_le_mul_left 2290661325 hm
  rw [← mul_assoc] at upper
  have mx : bounded 211327101 M := (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 211327101) (e1-2)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 211327101) (e2-1))) (bound_pwr (by decide : Nat.Prime 53) (by decide : 53 ≤ 211327101) (e3-1))) (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 211327101) (e4-1))) (bound_pwr (by decide : Nat.Prime 67) (by decide : 67 ≤ 211327101) (e5-1))) (bound_pwr P0 (by omega : p0 ≤ 211327101) a0)) (bound_pwr P1 (by omega : p1 ≤ 211327101) a1)) (bound_pwr P2 (by omega : p2 ≤ 211327101) a2)) (bound_pwr P3 (by omega : p3 ≤ 211327101) a3))
  have cop : Nat.Coprime (254517925*M) 9 := by
    simp only [M,Nat.coprime_mul_iff_left]
    repeat' first | constructor | exact Nat.Coprime.pow_left _ (by assumption) 
  have rel : 2290661325*M = 254517925*M*9 := by ring
  refine concludeBand rel cop mx (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  have mOdd : Odd M := (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul ((by decide : Odd (5 : ℕ)).pow (n:=e1-2)) ((by decide : Odd (47 : ℕ)).pow (n:=e2-1))) ((by decide : Odd (53 : ℕ)).pow (n:=e3-1))) ((by decide : Odd (61 : ℕ)).pow (n:=e4-1))) ((by decide : Odd (67 : ℕ)).pow (n:=e5-1))) (O0.pow (n:=a0))) (O1.pow (n:=a1))) (O2.pow (n:=a2))) (O3.pow (n:=a3)))
  obtain ⟨j,hj⟩ := mOdd
  have pp0 : Nat.Prime 5 := by decide
  have oo0 : Odd 5 := by decide
  have cp0 : Nat.Coprime 9 5 := by decide
  have cross0 : Nat.Coprime (9) (5^e1) := by
    apply Nat.Coprime.pow_right
    exact cp0
  have pp1 : Nat.Prime 47 := by decide
  have oo1 : Odd 47 := by decide
  have cp1 : Nat.Coprime 9 47 := by decide
  have pair0_1 := (Nat.coprime_primes pp0 pp1).mpr (by omega)
  have cross1 : Nat.Coprime (9*5^e1) (47^e2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨cp1,(pair0_1.pow_left e1)⟩
  have pp2 : Nat.Prime 53 := by decide
  have oo2 : Odd 53 := by decide
  have cp2 : Nat.Coprime 9 53 := by decide
  have pair0_2 := (Nat.coprime_primes pp0 pp2).mpr (by omega)
  have pair1_2 := (Nat.coprime_primes pp1 pp2).mpr (by omega)
  have cross2 : Nat.Coprime (9*5^e1*47^e2) (53^e3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨cp2,(pair0_2.pow_left e1)⟩,(pair1_2.pow_left e2)⟩
  have pp3 : Nat.Prime 61 := by decide
  have oo3 : Odd 61 := by decide
  have cp3 : Nat.Coprime 9 61 := by decide
  have pair0_3 := (Nat.coprime_primes pp0 pp3).mpr (by omega)
  have pair1_3 := (Nat.coprime_primes pp1 pp3).mpr (by omega)
  have pair2_3 := (Nat.coprime_primes pp2 pp3).mpr (by omega)
  have cross3 : Nat.Coprime (9*5^e1*47^e2*53^e3) (61^e4) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨cp3,(pair0_3.pow_left e1)⟩,(pair1_3.pow_left e2)⟩,(pair2_3.pow_left e3)⟩
  have pp4 : Nat.Prime 67 := by decide
  have oo4 : Odd 67 := by decide
  have cp4 : Nat.Coprime 9 67 := by decide
  have pair0_4 := (Nat.coprime_primes pp0 pp4).mpr (by omega)
  have pair1_4 := (Nat.coprime_primes pp1 pp4).mpr (by omega)
  have pair2_4 := (Nat.coprime_primes pp2 pp4).mpr (by omega)
  have pair3_4 := (Nat.coprime_primes pp3 pp4).mpr (by omega)
  have cross4 : Nat.Coprime (9*5^e1*47^e2*53^e3*61^e4) (67^e5) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨cp4,(pair0_4.pow_left e1)⟩,(pair1_4.pow_left e2)⟩,(pair2_4.pow_left e3)⟩,(pair3_4.pow_left e4)⟩
  have pp5 := P0
  have oo5 := O0
  have cp5 : Nat.Coprime 9 p0 := by
    simp only [show 9 = 3^2 by decide]
    repeat' first | apply And.intro | apply Nat.Coprime.pow_left | exact (pp5.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)).symm
  have pair0_5 := (Nat.coprime_primes pp0 pp5).mpr (by omega)
  have pair1_5 := (Nat.coprime_primes pp1 pp5).mpr (by omega)
  have pair2_5 := (Nat.coprime_primes pp2 pp5).mpr (by omega)
  have pair3_5 := (Nat.coprime_primes pp3 pp5).mpr (by omega)
  have pair4_5 := (Nat.coprime_primes pp4 pp5).mpr (by omega)
  have cross5 : Nat.Coprime (9*5^e1*47^e2*53^e3*61^e4*67^e5) (p0^a0) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨cp5,(pair0_5.pow_left e1)⟩,(pair1_5.pow_left e2)⟩,(pair2_5.pow_left e3)⟩,(pair3_5.pow_left e4)⟩,(pair4_5.pow_left e5)⟩
  have pp6 := P1
  have oo6 := O1
  have cp6 : Nat.Coprime 9 p1 := by
    simp only [show 9 = 3^2 by decide]
    repeat' first | apply And.intro | apply Nat.Coprime.pow_left | exact (pp6.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)).symm
  have pair0_6 := (Nat.coprime_primes pp0 pp6).mpr (by omega)
  have pair1_6 := (Nat.coprime_primes pp1 pp6).mpr (by omega)
  have pair2_6 := (Nat.coprime_primes pp2 pp6).mpr (by omega)
  have pair3_6 := (Nat.coprime_primes pp3 pp6).mpr (by omega)
  have pair4_6 := (Nat.coprime_primes pp4 pp6).mpr (by omega)
  have pair5_6 := (Nat.coprime_primes pp5 pp6).mpr (by omega)
  have cross6 : Nat.Coprime (9*5^e1*47^e2*53^e3*61^e4*67^e5*p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨cp6,(pair0_6.pow_left e1)⟩,(pair1_6.pow_left e2)⟩,(pair2_6.pow_left e3)⟩,(pair3_6.pow_left e4)⟩,(pair4_6.pow_left e5)⟩,(pair5_6.pow_left a0)⟩
  have pp7 := P2
  have oo7 := O2
  have cp7 : Nat.Coprime 9 p2 := by
    simp only [show 9 = 3^2 by decide]
    repeat' first | apply And.intro | apply Nat.Coprime.pow_left | exact (pp7.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)).symm
  have pair0_7 := (Nat.coprime_primes pp0 pp7).mpr (by omega)
  have pair1_7 := (Nat.coprime_primes pp1 pp7).mpr (by omega)
  have pair2_7 := (Nat.coprime_primes pp2 pp7).mpr (by omega)
  have pair3_7 := (Nat.coprime_primes pp3 pp7).mpr (by omega)
  have pair4_7 := (Nat.coprime_primes pp4 pp7).mpr (by omega)
  have pair5_7 := (Nat.coprime_primes pp5 pp7).mpr (by omega)
  have pair6_7 := (Nat.coprime_primes pp6 pp7).mpr (by omega)
  have cross7 : Nat.Coprime (9*5^e1*47^e2*53^e3*61^e4*67^e5*p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨⟨cp7,(pair0_7.pow_left e1)⟩,(pair1_7.pow_left e2)⟩,(pair2_7.pow_left e3)⟩,(pair3_7.pow_left e4)⟩,(pair4_7.pow_left e5)⟩,(pair5_7.pow_left a0)⟩,(pair6_7.pow_left a1)⟩
  have pp8 := P3
  have oo8 := O3
  have cp8 : Nat.Coprime 9 p3 := by
    simp only [show 9 = 3^2 by decide]
    repeat' first | apply And.intro | apply Nat.Coprime.pow_left | exact (pp8.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)).symm
  have pair0_8 := (Nat.coprime_primes pp0 pp8).mpr (by omega)
  have pair1_8 := (Nat.coprime_primes pp1 pp8).mpr (by omega)
  have pair2_8 := (Nat.coprime_primes pp2 pp8).mpr (by omega)
  have pair3_8 := (Nat.coprime_primes pp3 pp8).mpr (by omega)
  have pair4_8 := (Nat.coprime_primes pp4 pp8).mpr (by omega)
  have pair5_8 := (Nat.coprime_primes pp5 pp8).mpr (by omega)
  have pair6_8 := (Nat.coprime_primes pp6 pp8).mpr (by omega)
  have pair7_8 := (Nat.coprime_primes pp7 pp8).mpr (by omega)
  have cross8 : Nat.Coprime (9*5^e1*47^e2*53^e3*61^e4*67^e5*p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨cp8,(pair0_8.pow_left e1)⟩,(pair1_8.pow_left e2)⟩,(pair2_8.pow_left e3)⟩,(pair3_8.pow_left e4)⟩,(pair4_8.pow_left e5)⟩,(pair5_8.pow_left a0)⟩,(pair6_8.pow_left a1)⟩,(pair7_8.pow_left a2)⟩
  have expr : 2290661325*M = 9*5^e1*47^e2*53^e3*61^e4*67^e5*p0^a0*p1^a1*p2^a2*p3^a3 := by
    unfold M; rw [v1, v2, v3, v4, v5]; ring
  rw [mul_assoc,← rel] at he
  conv_rhs at he => rw [expr,sig_mul cross8, sig_mul cross7, sig_mul cross6, sig_mul cross5, sig_mul cross4, sig_mul cross3, sig_mul cross2, sig_mul cross1, sig_mul cross0]
  have total : 2*(2290661325*M)+E = (sig 9*sig (5^e1)*sig (47^e2)*sig (53^e3)*sig (61^e4)*sig (67^e5))*(sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3)) := by simpa only [mul_assoc] using he
  have first : e2 = 1 ∨ e3 = 1 ∨ e2 = 2 := by
    by_contra! no
    have sq0 : 5^2 ≤ 5^e1 := (Nat.pow_le_pow_left (by omega : 5 ≤ 5) 2).trans (Nat.pow_le_pow_right pp0.pos (by omega : 2 ≤ e1))
    have sq1 : 47^3 ≤ 47^e2 := (Nat.pow_le_pow_left (by omega : 47 ≤ 47) 3).trans (Nat.pow_le_pow_right pp1.pos (by omega : 3 ≤ e2))
    have sq2 : 53^2 ≤ 53^e3 := (Nat.pow_le_pow_left (by omega : 53 ≤ 53) 2).trans (Nat.pow_le_pow_right pp2.pos (by omega : 2 ≤ e3))
    have sq3 : 61^1 ≤ 61^e4 := (Nat.pow_le_pow_left (by omega : 61 ≤ 61) 1).trans (Nat.pow_le_pow_right pp3.pos (by omega : 1 ≤ e4))
    have sq4 : 67^1 ≤ 67^e5 := (Nat.pow_le_pow_left (by omega : 67 ≤ 67) 1).trans (Nat.pow_le_pow_right pp4.pos (by omega : 1 ≤ e5))
    have sq5 : 69^1 ≤ p0^a0 := (Nat.pow_le_pow_left (by omega : 69 ≤ p0) 1).trans (Nat.pow_le_pow_right pp5.pos (by omega : 1 ≤ a0))
    have sq6 : 69^1 ≤ p1^a1 := (Nat.pow_le_pow_left (by omega : 69 ≤ p1) 1).trans (Nat.pow_le_pow_right pp6.pos (by omega : 1 ≤ a1))
    have sq7 : 69^1 ≤ p2^a2 := (Nat.pow_le_pow_left (by omega : 69 ≤ p2) 1).trans (Nat.pow_le_pow_right pp7.pos (by omega : 1 ≤ a2))
    have sq8 : 69^1 ≤ p3^a3 := (Nat.pow_le_pow_left (by omega : 69 ≤ p3) 1).trans (Nat.pow_le_pow_right pp8.pos (by omega : 1 ≤ a3))
    have big := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 9) sq0) sq1) sq2) sq3) sq4) sq5) sq6) sq7) sq8)
    rw [← expr] at big
    omega
  have lower : 6 ∣ (sig 9*sig (5^e1)*sig (47^e2)*sig (53^e3)*sig (61^e4)*sig (67^e5)) := by
    have special : e2 ≠ 2 := by
      intro h
      have div61 : 61 ∣ (sig 9*sig (5^e1)*sig (47^e2)*sig (53^e3)*sig (61^e4)*sig (67^e5)) := by
        apply dvd_mul_of_dvd_left
        apply dvd_mul_of_dvd_left
        apply dvd_mul_of_dvd_left
        apply dvd_mul_of_dvd_right
        rw [h]; unfold sig; rw [Nat.sum_divisors_prime_pow pp1]; norm_num [sum_range_succ]
      have l61 := dvd_mul_of_dvd_left div61 (sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3))
      omega
    have first' : e2 = 1 ∨ e3 = 1 := by omega
    rcases first' with h|h
    · rw [h,pow_one,sig_prime pp1]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right; decide
    · rw [h,pow_one,sig_prime pp2]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right; decide
  have last : a0 = 1 ∨ a1 = 1 ∨ a2 = 1 ∨ a3 = 1 := by
    by_contra! no
    have sq0 : 5^2 ≤ 5^e1 := (Nat.pow_le_pow_left (by omega : 5 ≤ 5) 2).trans (Nat.pow_le_pow_right pp0.pos (by omega : 2 ≤ e1))
    have sq1 : 47^1 ≤ 47^e2 := (Nat.pow_le_pow_left (by omega : 47 ≤ 47) 1).trans (Nat.pow_le_pow_right pp1.pos (by omega : 1 ≤ e2))
    have sq2 : 53^1 ≤ 53^e3 := (Nat.pow_le_pow_left (by omega : 53 ≤ 53) 1).trans (Nat.pow_le_pow_right pp2.pos (by omega : 1 ≤ e3))
    have sq3 : 61^1 ≤ 61^e4 := (Nat.pow_le_pow_left (by omega : 61 ≤ 61) 1).trans (Nat.pow_le_pow_right pp3.pos (by omega : 1 ≤ e4))
    have sq4 : 67^1 ≤ 67^e5 := (Nat.pow_le_pow_left (by omega : 67 ≤ 67) 1).trans (Nat.pow_le_pow_right pp4.pos (by omega : 1 ≤ e5))
    have sq5 : 69^2 ≤ p0^a0 := (Nat.pow_le_pow_left (by omega : 69 ≤ p0) 2).trans (Nat.pow_le_pow_right pp5.pos (by omega : 2 ≤ a0))
    have sq6 : 69^2 ≤ p1^a1 := (Nat.pow_le_pow_left (by omega : 69 ≤ p1) 2).trans (Nat.pow_le_pow_right pp6.pos (by omega : 2 ≤ a1))
    have sq7 : 69^2 ≤ p2^a2 := (Nat.pow_le_pow_left (by omega : 69 ≤ p2) 2).trans (Nat.pow_le_pow_right pp7.pos (by omega : 2 ≤ a2))
    have sq8 : 69^2 ≤ p3^a3 := (Nat.pow_le_pow_left (by omega : 69 ≤ p3) 2).trans (Nat.pow_le_pow_right pp8.pos (by omega : 2 ≤ a3))
    have big := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 9) sq0) sq1) sq2) sq3) sq4) sq5) sq6) sq7) sq8)
    rw [← expr] at big
    omega
  have upperEven : 2 ∣ (sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3)) := by
    rcases last with h|h|h|h
    · rw [h,pow_one,sig_prime P0]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      obtain ⟨k,hk⟩ := O0; omega
    · rw [h,pow_one,sig_prime P1]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      obtain ⟨k,hk⟩ := O1; omega
    · rw [h,pow_one,sig_prime P2]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      obtain ⟨k,hk⟩ := O2; omega
    · rw [h,pow_one,sig_prime P3]
      apply dvd_mul_of_dvd_right
      obtain ⟨k,hk⟩ := O3; omega
  have twelve := Nat.mul_dvd_mul lower upperEven
  have cases : E = 6 ∨ E = 18 ∨ E = 30 := by omega
  rcases cases with rfl|rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{3,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
