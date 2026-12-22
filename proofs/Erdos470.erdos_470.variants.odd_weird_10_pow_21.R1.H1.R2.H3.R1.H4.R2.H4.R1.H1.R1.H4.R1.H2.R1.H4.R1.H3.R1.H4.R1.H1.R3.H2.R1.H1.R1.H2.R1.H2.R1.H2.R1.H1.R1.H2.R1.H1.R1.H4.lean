import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-
Formal verification by Astra 6.3 Medium. The odd weird bound is due to
Fang (arXiv:2207.12906). A chain of scaled divisors extends an interval
of attainable subset sums. For a smaller excess, multiplicativity of the
divisor sum forces a congruence. The size bound limits the free exponents.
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
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ (d ≤ 25 ∧ d+3 ≤ u ∧ L = 23) ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (base : 421 ≤ wt z) (init : K*v+2*L ≤ wt z)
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
      rcases grow with a|⟨smallD,early,rfl⟩|a
      · have := Nat.mul_le_mul_right v a; omega
      · by_cases enough : 16 ≤ v
        · have z0 := Nat.mul_le_mul_right v early
          rw [add_mul] at z0
          omega
        · have z0 := Nat.mul_le_mul_right v smallD
          omega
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

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (base : 421 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp base ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma extendLarge {B K L S M W U P : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (base : 421 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (eq : M=U*P) (mx : bounded W U) (last : bounded W P ∨ K*P+2*L ≤ S*U)
    (hp : 0 < M) : S*M ≤ wt z := by
  subst M
  rcases last with cap|cap
  · exact extendChain includeCoin base init step ds cert (bound_prod mx cap) hp
  have up := Nat.pos_of_mul_pos_right hp
  have pp := Nat.pos_of_mul_pos_left hp
  have beginBand : S*U ≤ wt z := extendChain
    (fun x hx => includeCoin x (dvd_trans hx (by rw [← mul_assoc]; exact dvd_mul_right _ _)))
    base init step ds cert mx up
  suffices ∀ v, v ∣ U → S*(v*P) ≤ wt z from this U (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv up
    refine chain includeCoin (Nat.mul_dvd_mul hv (dvd_refl _)) (Nat.mul_pos vp pp) base ?_ ds cert
    by_cases one : v=1
    · simpa [one] using cap.trans beginBand
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have pu := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt pu
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right (u*P) ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u*P from Nat.mul_pos pu pp)
    rw [mul_one] at extra
    rw [mul_assoc p]
    omega

private lemma powFive (a : ℕ) : 4*sig (5^a) ≤ 5*5^a := by
  rw [show sig (5^a) = ∑ v ∈ range (a+1), 5^v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 5)]
  induction a with
  | zero => decide
  | succ k ih => rw [sum_range_succ,pow_succ]; omega

private lemma concludeBand {B K L S M W A C U P : ℕ}
    (rel : B*M = A*C) (cop : A.Coprime C) (cp : 1 < C) (sr : 4*sig C ≤ 5*C)
    (eq : M=U*P) (last : bounded W P ∨ K*P+2*L ≤ S*U)
    (mx : bounded W U) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (base : 421 ≤ wt b) (wi : K+2*L ≤ wt b)
    (cap : B+2*L ≤ 2*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*C+E = sig (A*C) → hits b E)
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
  have full := extendLarge closed (base.trans (maxz b hmc)) (wi.trans (maxz b hmc)) step ds cert eq mx last mp
  have abundant : B*M < wt (B*M).properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2*A*C+E = sig (A*C) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop] at val
  have defA := sig_def np cp (show A*C ∣ B*M by rw [rel]) defi
  have upper : 2*E ≤ B*M := by
    have v1 := Nat.mul_le_mul_right (4*sig C) defA.le
    have v2 := Nat.mul_le_mul_left (2*A) sr
    rw [← mul_assoc, mul_comm (sig A) 4, mul_assoc] at v1
    rw [← mul_assoc (2*A) 5 C,show 2*A*5=10*A by ring,mul_assoc 10 A C] at v2
    rw [mul_assoc] at val
    omega
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc] at hcap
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

private def seed : Finset ℕ := {1,3,5,9,15,23,25,43}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 23 := by
  intro i lo hi
  change i+23 ≤ 124 at hi
  have top : i ≤ 101 := by omega
  interval_cases i
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{5,23},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{3,5,23},by decide,by decide⟩
  · exact ⟨{9,23},by decide,by decide⟩
  · exact ⟨{1,9,23},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{5,9,23},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{1,3,15,23},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{1,43},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{3,43},by decide,by decide⟩
  · exact ⟨{9,15,23},by decide,by decide⟩
  · exact ⟨{23,25},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,23},by decide,by decide⟩
  · exact ⟨{3,23,25},by decide,by decide⟩
  · exact ⟨{9,43},by decide,by decide⟩
  · exact ⟨{5,23,25},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,9,43},by decide,by decide⟩
  · exact ⟨{3,5,23,25},by decide,by decide⟩
  · exact ⟨{9,23,25},by decide,by decide⟩
  · exact ⟨{15,43},by decide,by decide⟩
  · exact ⟨{1,15,43},by decide,by decide⟩
  · exact ⟨{3,9,23,25},by decide,by decide⟩
  · exact ⟨{3,15,43},by decide,by decide⟩
  · exact ⟨{5,9,23,25},by decide,by decide⟩
  · exact ⟨{15,23,25},by decide,by decide⟩
  · exact ⟨{1,15,23,25},by decide,by decide⟩
  · exact ⟨{3,5,9,23,25},by decide,by decide⟩
  · exact ⟨{23,43},by decide,by decide⟩
  · exact ⟨{9,15,43},by decide,by decide⟩
  · exact ⟨{25,43},by decide,by decide⟩
  · exact ⟨{3,23,43},by decide,by decide⟩
  · exact ⟨{3,9,15,43},by decide,by decide⟩
  · exact ⟨{5,23,43},by decide,by decide⟩
  · exact ⟨{9,15,23,25},by decide,by decide⟩
  · exact ⟨{5,25,43},by decide,by decide⟩
  · exact ⟨{3,5,23,43},by decide,by decide⟩
  · exact ⟨{9,23,43},by decide,by decide⟩
  · exact ⟨{1,9,23,43},by decide,by decide⟩
  · exact ⟨{9,25,43},by decide,by decide⟩
  · exact ⟨{3,9,23,43},by decide,by decide⟩
  · exact ⟨{1,3,9,23,43},by decide,by decide⟩
  · exact ⟨{5,9,23,43},by decide,by decide⟩
  · exact ⟨{15,23,43},by decide,by decide⟩
  · exact ⟨{1,15,23,43},by decide,by decide⟩
  · exact ⟨{15,25,43},by decide,by decide⟩
  · exact ⟨{3,15,23,43},by decide,by decide⟩
  · exact ⟨{1,3,15,23,43},by decide,by decide⟩
  · exact ⟨{5,15,23,43},by decide,by decide⟩
  · exact ⟨{1,5,15,23,43},by decide,by decide⟩
  · exact ⟨{5,15,25,43},by decide,by decide⟩
  · exact ⟨{3,5,15,23,43},by decide,by decide⟩
  · exact ⟨{9,15,23,43},by decide,by decide⟩
  · exact ⟨{23,25,43},by decide,by decide⟩
  · exact ⟨{9,15,25,43},by decide,by decide⟩
  · exact ⟨{3,9,15,23,43},by decide,by decide⟩
  · exact ⟨{3,23,25,43},by decide,by decide⟩
  · exact ⟨{5,9,15,23,43},by decide,by decide⟩
  · exact ⟨{5,23,25,43},by decide,by decide⟩
  · exact ⟨{5,9,15,25,43},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,43},by decide,by decide⟩
  · exact ⟨{3,5,23,25,43},by decide,by decide⟩
  · exact ⟨{9,23,25,43},by decide,by decide⟩
  · exact ⟨{1,9,23,25,43},by decide,by decide⟩

private def start : Finset ℕ := insert 115 (insert 75 (insert 69 (insert 47 (insert 45 (seed)))))
private lemma init : band start 23 := by
  refine add_band (d:=115) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  refine add_band (d:=45) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 23, 25, 43, 45, 47, 69, 75, 115, 129, 141, 207, 215, 225, 235, 345, 387, 423, 575, 645, 705, 989, 1035, 1075, 1081, 1175, 1725, 1935, 2021, 2115, 2967, 3225, 3243, 3525, 4945, 5175, 5405, 6063, 8901, 9675, 9729, 10105, 10575, 14835, 16215, 18189, 24725, 27025, 30315, 44505, 46483, 48645, 50525, 74175, 81075, 90945, 139449, 151575, 222525, 232415, 243225, 418347, 454725, 697245, 1162075, 2091735, 3486225]
set_option maxRecDepth 6000 in
private lemma cert : testChain 10458675 43 23 9968589 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f : ℕ) := 10458675*(5^a*23^b*43^c*47^f)
private def F (a b c f : ℕ) := geo 3 2*geo 5 (2+a)*geo 23 (1+b)*geo 43 (1+c)*geo 47 (1+f)
private lemma sigD (a b c f : ℕ) : sig (D a b c f) = F a b c f := by
  rw [show D a b c f = 3^2*5^(2+a)*23^(1+b)*43^(1+c)*47^(1+f) by unfold D; simp only [pow_add]; ring]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*23^(1+b)*43^(1+c)) (47^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 5 47).pow_left _⟩,(by decide : Nat.Coprime 23 47).pow_left _⟩,(by decide : Nat.Coprime 43 47).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*23^(1+b)) (43^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 43).pow_left _,(by decide : Nat.Coprime 5 43).pow_left _⟩,(by decide : Nat.Coprime 23 43).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (23^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 5 23).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 43), pp (by decide : Nat.Prime 47)]
  rfl
private def rejectFactor (E Y F B v p : ℕ) : Bool :=
  decide (1 < p ∧ (p < Y ∨ (v%(p*p) ≠ 0 ∧ (2*B*v+E)%(F*(p+1)) ≠ 0) ∨
    (v%(p*p)=0 ∧ v%(p*p*p) ≠ 0 ∧ (2*B*v+E)%(F*(1+p+p*p)) ≠ 0)))

private def probe (E Y F B A v : ℕ) : Bool :=
  decide (Nat.gcd v A < Y) || rejectFactor E Y F B v (Nat.gcd v A).minFac

private def scan (E Y F B A a step start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => probe E Y F B A (a+step*(start+n)) && scan E Y F B A a step start n

private lemma checked {E Y F B A a step start n : ℕ}
    (h : scan E Y F B A a step start n = true) (j : ℕ) (hj : j < n) :
    probe E Y F B A (a+step*(start+j)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,hs⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : j = n
    · exact e.symm ▸ last
    · exact ih hs (by omega)

private lemma safe {E Y F B A M : ℕ}
    (rough : ∀ p : ℕ, p.Prime → p ∣ M → Y ≤ p)
    (g : Y ≤ Nat.gcd M A) (sigma : 2*B*M+E = F*sig M) :
    probe E Y F B A M = false := by
  have passes (d : ℕ) (dv : d ∣ M) : rejectFactor E Y F B M d.minFac = false := by
    by_contra h
    have h' : rejectFactor E Y F B M d.minFac = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨hh,fail⟩ := of_decide_eq_true h'
    have p := Nat.minFac_prime (show d ≠ 1 by intro e; simp [e] at hh)
    have dm := dvd_trans (Nat.minFac_dvd d) dv
    rcases fail with h|rest
    · exact h.not_ge (rough d.minFac p dm)
    rcases rest with h|h
    · obtain ⟨h1,h2⟩ := h
      have dv2 : ¬ d.minFac * d.minFac ∣ M := fun hd => h1 (Nat.mod_eq_zero_of_dvd hd)
      obtain ⟨t,ht⟩ := dm
      have cop : d.minFac.Coprime t := p.coprime_iff_not_dvd.mpr (fun hd => dv2 (by
        rw [ht]; exact Nat.mul_dvd_mul (dvd_refl _) hd))
      apply h2
      rw [sigma,ht,sig_mul cop,sig_prime p,add_comm 1,← mul_assoc]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    · obtain ⟨h0,h1,h2⟩ := h
      obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero h0
      have cop : d.minFac.Coprime t := p.coprime_iff_not_dvd.mpr (fun hd => h1
        (Nat.mod_eq_zero_of_dvd (by rw [ht]; exact Nat.mul_dvd_mul (dvd_refl _) hd)))
      apply h2
      have ss : sig (d.minFac*d.minFac) = 1+d.minFac+d.minFac*d.minFac := by
        unfold sig; rw [← pow_two, Nat.sum_divisors_prime_pow p]
        simp [sum_range_succ,pow_two]
      rw [sigma,ht,sig_mul (by simpa [pow_two] using cop.pow_left 2),ss,← mul_assoc]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have d := passes (Nat.gcd M A) (Nat.gcd_dvd_left _ _)
  simp [probe,d,not_lt.mpr g]

private def smallFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
private def pa (y A : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (decide (n < y) || decide (A%n = 0) ||
      smallFactors.any (fun d => decide (1 < d ∧ d < n ∧ n%d = 0))) && pa y A n

private lemma pa_sound {y A n : ℕ} (h : pa y A n = true) :
    ∀ p : Fin n, y ≤ p.val → Nat.Prime p.val → p.val ∣ A := by
  induction n with
  | zero => exact fun p => Fin.elim0 p
  | succ n ih =>
    intro p hp pp
    obtain ⟨last,rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : p.val = n
    · rw [← eq] at last
      rcases Bool.or_eq_true_iff.mp last with h|h
      · rcases Bool.or_eq_true_iff.mp h with bad|good
        · exact False.elim (Nat.not_lt_of_ge hp (of_decide_eq_true bad))
        · exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true good)
      · obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
        have ⟨lo,hi,dv⟩ := of_decide_eq_true hd
        rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero dv) with h|h <;> omega
    · exact ih rest ⟨p.val,by omega⟩ hp pp

private def wheel : ℕ := 4711930799906184953162487834760260422020574773409675520188634839616415335845034221205289256705544681972439104097777157991804380284218315038719444943990492579030720635990538452312528339864352999310398481791730017201031090
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 545, 61 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 61 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 545^4)
    (cert : scan E 61 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 545 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 61 ≤ Nat.gcd M wheel := by
    have mp : 0 < M := lt_of_lt_of_le (pow_pos hp.pos _) cap
    exact (rough _ hp dp).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp)
      (Nat.dvd_gcd dp (wheel_ok ⟨p,small⟩ (rough _ hp dp) hp)))
  have check := checked cert _ hn
  rw [zero_add,eq] at check
  rw [← mul_assoc] at sigma
  rw [safe rough g sigma] at check
  exact Bool.false_ne_true check

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan0 : scan 2 61 22131681572 11305827675 wheel 9640786585 11065840786 0 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan1 : scan 22 61 22131681572 11305827675 wheel 6456085361 11065840786 0 8 = true := by decide +kernel

private def opts (a b c f E : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 22) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 3 ∧ E = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 3 ∧ E = 22) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 2) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 22) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 22) ∨ (a = 4 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 2) ∨ (a = 4 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 22)
private instance (a b c f E : ℕ) : Decidable (opts a b c f E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 10, ∀ b : Fin 6, ∀ c : Fin 5, ∀ f : Fin 5, 
    D a b c f*13845841 < 10^21 →
    (Nat.gcd (2*D a b c f) (F a b c f) ∣ 2 → opts a b c f 2) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 7 → opts a b c f 7) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 11 → opts a b c f 11) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 22 → opts a b c f 22) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 61 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 10458675*((5^a*23^b*43^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (10458675*((5^a*23^b*43^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (10458675*((5^a*23^b*43^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 10458675*((5^a*23^b*43^c*47^f)*M) < 10^21 at total
  have hn : 10458675*M < 10^21 := (Nat.mul_le_mul_left 10458675
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*23^b*43^c*47^f))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 61 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 10458675 p0 := by
    rw [show 10458675 = 3^2*5^2*23^1*43^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 61 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 10458675 p1 := by
    rw [show 10458675 = 3^2*5^2*23^1*43^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 61 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 10458675 p2 := by
    rw [show 10458675 = 3^2*5^2*23^1*43^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 61 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 10458675 p3 := by
    rw [show 10458675 = 3^2*5^2*23^1*43^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 10458675 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 231826 := by
    by_contra! h
    have top : 3721*231827*231827 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 231827 ≤ p2^a2)) (by omega : 231827 ≤ p3^a3))
    omega
  have mx : bounded 231826 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 231826) a0) (bound_pwr P1 (by omega : p1 ≤ 231826) a1)) (bound_pwr P2 (by omega : p2 ≤ 231826) a2))
  let U := (5^a*23^b*43^c*47^f)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*23^b*43^c*47^f)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 231826 (p3^a3) ∨ 43*p3^a3+46 ≤ 9968589*U := by
    right
    have us : 226981 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*23^b*43^c*47^f))
    have top : 226981*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 13845841 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f*13845841 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*23^b*43^c*47^f ≤ 6905640 := by unfold D at lt; omega
  have ha : a < 10 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 23^b)) (by positivity : 0 < 43^c)) (by positivity : 0 < 47^f))
    omega
  have hb : b < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 43^c)) (by positivity : 0 < 47^f))
    omega
  have hc : c < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 23^b)) (Nat.pow_le_pow_right (by decide : 0 < 43) h)) (by positivity : 0 < 47^f))
    omega
  have hf : f < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 23^b)) (by positivity : 0 < 43^c)) (Nat.pow_le_pow_right (by decide : 0 < 47) h))
    omega
  have cross : Nat.Coprime (D a b c f) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 10458675)).pow_left a,(cp.of_dvd_left (by decide : 23 ∣ 10458675)).pow_left b⟩),(cp.of_dvd_left (by decide : 43 ∣ 10458675)).pow_left c⟩),(cp.of_dvd_left (by decide : 47 ∣ 10458675)).pow_left f⟩)⟩
  have rel : 10458675*((5^a*23^b*43^c*47^f)*M) = (418347*(23^b*43^c*47^f)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (418347*(23^b*43^c*47^f)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨(by decide : Nat.Coprime 23 5).pow_left _,(by decide : Nat.Coprime 43 5).pow_left _⟩,(by decide : Nat.Coprime 47 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 10458675)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 231826) a) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 231826) b)) (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 231826) c)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 231826) f)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 61 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 10458675] at he
  change 2*(D a b c f*M)+E = sig (D a b c f*M) at he
  rw [sig_mul cross,sigD] at he
  by_cases ne : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
  · clear * - E pos lo ne
    interval_cases E
    · exact ⟨{1},by decide,by decide⟩
    · omega
    · exact ⟨{3},by decide,by decide⟩
    · exact ⟨{1,3},by decide,by decide⟩
    · exact ⟨{5},by decide,by decide⟩
    · exact ⟨{1,5},by decide,by decide⟩
    · omega
    · exact ⟨{3,5},by decide,by decide⟩
    · exact ⟨{9},by decide,by decide⟩
    · exact ⟨{1,9},by decide,by decide⟩
    · omega
    · exact ⟨{3,9},by decide,by decide⟩
    · exact ⟨{1,3,9},by decide,by decide⟩
    · exact ⟨{5,9},by decide,by decide⟩
    · exact ⟨{15},by decide,by decide⟩
    · exact ⟨{1,15},by decide,by decide⟩
    · exact ⟨{3,5,9},by decide,by decide⟩
    · exact ⟨{3,15},by decide,by decide⟩
    · exact ⟨{1,3,15},by decide,by decide⟩
    · exact ⟨{5,15},by decide,by decide⟩
    · exact ⟨{1,5,15},by decide,by decide⟩
    · omega
  have eq : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 := not_not.mp ne
  exfalso
  have dv : Nat.gcd (2*D a b c f) (F a b c f) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (sig M))
  have ⟨v2,v7,v11,v22⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨f,hf⟩ lt
  have ok : opts a b c f E := by
    rcases eq with rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v7 dv
    · exact v11 dv
    · exact v22 dv
  clear * - a b c f E ok M total he P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 11305827675*M+1 = 11065840786*sig M := by
      change 2*(11305827675*M)+2 = 22131681572*sig M at he
      linarith only [he]
    have rem : M % 11065840786 = 9640786585 := by
      have h : 11305827675*M+1 ≡ 0 [MOD 11065840786] := by
        change (11305827675*M+1)%11065840786 = 0%11065840786
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11305827675*9640786585+1 ≡ 0 [MOD 11065840786] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11065840786 11305827675 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 11305827675*M < 10^21 at total
    change 2*(11305827675*M)+2 = 22131681572*sig M at he
    exact impossible rough P0 pdv cap he total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 11305827675*M+11 = 11065840786*sig M := by
      change 2*(11305827675*M)+22 = 22131681572*sig M at he
      linarith only [he]
    have rem : M % 11065840786 = 6456085361 := by
      have h : 11305827675*M+11 ≡ 0 [MOD 11065840786] := by
        change (11305827675*M+11)%11065840786 = 0%11065840786
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11305827675*6456085361+11 ≡ 0 [MOD 11065840786] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11065840786 11305827675 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 11305827675*M < 10^21 at total
    change 2*(11305827675*M)+22 = 22131681572*sig M at he
    exact impossible rough P0 pdv cap he total rem (by decide) (by decide) (by decide) (by decide) scan1
  · have eq : 24974573334075*M+1 = 24444677635378*sig M := by
      change 2*(24974573334075*M)+2 = 48889355270756*sig M at he
      linarith only [he]
    have rem : M % 24444677635378 = 11711584234531 := by
      have h : 24974573334075*M+1 ≡ 0 [MOD 24444677635378] := by
        change (24974573334075*M+1)%24444677635378 = 0%24444677635378
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 24974573334075*11711584234531+1 ≡ 0 [MOD 24444677635378] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 24444677635378 24974573334075 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 24974573334075*M < 10^21 at total
    have lower : 11711584234531 ≤ M := rem ▸ Nat.mod_le M 24444677635378
    exact (not_lt_of_ge (by decide : 10^21 ≤ 24974573334075*11711584234531)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 24974573334075*M+11 = 24444677635378*sig M := by
      change 2*(24974573334075*M)+22 = 48889355270756*sig M at he
      linarith only [he]
    have rem : M % 24444677635378 = 6604038402951 := by
      have h : 24974573334075*M+11 ≡ 0 [MOD 24444677635378] := by
        change (24974573334075*M+11)%24444677635378 = 0%24444677635378
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 24974573334075*6604038402951+11 ≡ 0 [MOD 24444677635378] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 24444677635378 24974573334075 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 24974573334075*M < 10^21 at total
    have lower : 6604038402951 ≤ M := rem ▸ Nat.mod_le M 24444677635378
    exact (not_lt_of_ge (by decide : 10^21 ≤ 24974573334075*6604038402951)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 5980782840075*M+1 = 5854310029282*sig M := by
      change 2*(5980782840075*M)+2 = 11708620058564*sig M at he
      linarith only [he]
    have rem : M % 5854310029282 = 43996295333 := by
      have h : 5980782840075*M+1 ≡ 0 [MOD 5854310029282] := by
        change (5980782840075*M+1)%5854310029282 = 0%5854310029282
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 5980782840075*43996295333+1 ≡ 0 [MOD 5854310029282] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5854310029282 5980782840075 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5980782840075*M < 10^21 at total
    have lower : 43996295333 ≤ M := rem ▸ Nat.mod_le M 5854310029282
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5980782840075*43996295333)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 5980782840075*M+11 = 5854310029282*sig M := by
      change 2*(5980782840075*M)+22 = 11708620058564*sig M at he
      linarith only [he]
    have rem : M % 5854310029282 = 483959248663 := by
      have h : 5980782840075*M+11 ≡ 0 [MOD 5854310029282] := by
        change (5980782840075*M+11)%5854310029282 = 0%5854310029282
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 5980782840075*483959248663+11 ≡ 0 [MOD 5854310029282] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5854310029282 5980782840075 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5980782840075*M < 10^21 at total
    have lower : 483959248663 ≤ M := rem ▸ Nat.mod_le M 5854310029282
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5980782840075*483959248663)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 282645691875*M+1 = 278787795286*sig M := by
      change 2*(282645691875*M)+2 = 557575590572*sig M at he
      linarith only [he]
    have rem : M % 278787795286 = 204425457053 := by
      have h : 282645691875*M+1 ≡ 0 [MOD 278787795286] := by
        change (282645691875*M+1)%278787795286 = 0%278787795286
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 282645691875*204425457053+1 ≡ 0 [MOD 278787795286] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 278787795286 282645691875 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 282645691875*M < 10^21 at total
    have lower : 204425457053 ≤ M := rem ▸ Nat.mod_le M 278787795286
    exact (not_lt_of_ge (by decide : 10^21 ≤ 282645691875*204425457053)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 282645691875*M+11 = 278787795286*sig M := by
      change 2*(282645691875*M)+22 = 557575590572*sig M at he
      linarith only [he]
    have rem : M % 278787795286 = 18377665295 := by
      have h : 282645691875*M+11 ≡ 0 [MOD 278787795286] := by
        change (282645691875*M+11)%278787795286 = 0%278787795286
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 282645691875*18377665295+11 ≡ 0 [MOD 278787795286] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 278787795286 282645691875 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 282645691875*M < 10^21 at total
    have lower : 18377665295 ≤ M := rem ▸ Nat.mod_le M 278787795286
    exact (not_lt_of_ge (by decide : 10^21 ≤ 282645691875*18377665295)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7066142296875*M+1 = 6971836657786*sig M := by
      change 2*(7066142296875*M)+2 = 13943673315572*sig M at he
      linarith only [he]
    have rem : M % 6971836657786 = 5481299035525 := by
      have h : 7066142296875*M+1 ≡ 0 [MOD 6971836657786] := by
        change (7066142296875*M+1)%6971836657786 = 0%6971836657786
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7066142296875*5481299035525+1 ≡ 0 [MOD 6971836657786] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6971836657786 7066142296875 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7066142296875*M < 10^21 at total
    have lower : 5481299035525 ≤ M := rem ▸ Nat.mod_le M 6971836657786
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7066142296875*5481299035525)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7066142296875*M+11 = 6971836657786*sig M := by
      change 2*(7066142296875*M)+22 = 13943673315572*sig M at he
      linarith only [he]
    have rem : M % 6971836657786 = 4519596128487 := by
      have h : 7066142296875*M+11 ≡ 0 [MOD 6971836657786] := by
        change (7066142296875*M+11)%6971836657786 = 0%6971836657786
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7066142296875*4519596128487+11 ≡ 0 [MOD 6971836657786] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6971836657786 7066142296875 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7066142296875*M < 10^21 at total
    have lower : 4519596128487 ≤ M := rem ▸ Nat.mod_le M 6971836657786
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7066142296875*4519596128487)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons,List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, _⟩
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 10458675*((5^a*23^b*43^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
