import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-
Formal verification by Astra 6.3 Medium, adapting the general divisor interval
and multiplicativity argument developed by the team’s first arithmetic worker. The odd weird bound is due to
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

private def seed : Finset ℕ := {1,3,5,9,15,25,41,45}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 37 := by
  intro i lo hi
  change i+37 ≤ 144 at hi
  have top : i ≤ 107 := by omega
  interval_cases i
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{1,41},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{3,41},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{5,41},by decide,by decide⟩
  · exact ⟨{1,5,41},by decide,by decide⟩
  · exact ⟨{3,45},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{9,41},by decide,by decide⟩
  · exact ⟨{1,9,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{3,9,41},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{5,9,41},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{1,15,41},by decide,by decide⟩
  · exact ⟨{3,5,9,41},by decide,by decide⟩
  · exact ⟨{3,15,41},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{5,15,41},by decide,by decide⟩
  · exact ⟨{1,5,15,41},by decide,by decide⟩
  · exact ⟨{3,15,45},by decide,by decide⟩
  · exact ⟨{3,5,15,41},by decide,by decide⟩
  · exact ⟨{9,15,41},by decide,by decide⟩
  · exact ⟨{25,41},by decide,by decide⟩
  · exact ⟨{1,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,41},by decide,by decide⟩
  · exact ⟨{3,25,41},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{5,25,41},by decide,by decide⟩
  · exact ⟨{1,5,25,41},by decide,by decide⟩
  · exact ⟨{3,25,45},by decide,by decide⟩
  · exact ⟨{3,5,25,41},by decide,by decide⟩
  · exact ⟨{9,25,41},by decide,by decide⟩
  · exact ⟨{1,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,45},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,41},by decide,by decide⟩
  · exact ⟨{15,25,41},by decide,by decide⟩
  · exact ⟨{1,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,15,25,41},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{41,45},by decide,by decide⟩
  · exact ⟨{1,41,45},by decide,by decide⟩
  · exact ⟨{3,15,25,45},by decide,by decide⟩
  · exact ⟨{3,41,45},by decide,by decide⟩
  · exact ⟨{9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,41,45},by decide,by decide⟩
  · exact ⟨{1,5,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{9,41,45},by decide,by decide⟩
  · exact ⟨{1,9,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,41,45},by decide,by decide⟩
  · exact ⟨{15,41,45},by decide,by decide⟩
  · exact ⟨{1,15,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,41,45},by decide,by decide⟩
  · exact ⟨{3,15,41,45},by decide,by decide⟩
  · exact ⟨{1,3,15,41,45},by decide,by decide⟩
  · exact ⟨{5,15,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,41,45},by decide,by decide⟩

private def start : Finset ℕ := insert 123 (insert 75 (insert 71 (insert 53 (insert 47 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=123) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=71) (by decide) ?_ (by decide)
  refine add_band (d:=53) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 47, 53, 71, 75, 123, 141, 159, 205, 213, 225, 235, 265, 355, 369, 423, 477, 615, 639, 705, 795, 1025, 1065, 1175, 1325, 1775, 1845, 1927, 2115, 2173, 2385, 2491, 2911, 3075, 3195, 3337, 3525, 3763, 3975, 5325, 5781, 6519, 7473, 8733, 9225, 9635, 10011, 10575, 10865, 11289, 11925, 12455, 14555, 15975, 16685, 17343, 18815, 19557, 22419, 26199, 28905, 30033, 32595, 33867, 37365, 43665, 48175, 50055, 54325, 56445, 62275, 72775, 83425, 86715, 94075, 97785, 102131, 112095, 130995, 136817, 144525, 150165, 154283, 162975, 169335, 176861, 186825, 218325, 250275, 282225, 306393, 410451, 433575, 462849, 488925, 510655, 530583, 560475, 654975, 684085, 750825, 771415, 846675, 884305, 919179, 1231353, 1388547, 1531965, 1591749, 2052255, 2314245, 2553275, 2652915, 3420425, 3857075, 4421525, 4595895, 6156765, 6942735, 7251301, 7659825, 7958745, 10261275, 11571225, 13264575, 21753903, 22979475, 30783825, 34713675, 36256505, 39793725, 65261709, 108769515, 181282525, 326308545, 543847575]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1631542725 45 37 1527255099 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1631542725*(5^a*41^b*47^c*53^f*71^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 41 (1+b)*geo 47 (1+c)*geo 53 (1+f)*geo 71 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*41^(1+b)*47^(1+c)*53^(1+f)*71^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*47^(1+c)*53^(1+f)) (71^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 71).pow_left _,(by decide : Nat.Coprime 5 71).pow_left _⟩,(by decide : Nat.Coprime 41 71).pow_left _⟩,(by decide : Nat.Coprime 47 71).pow_left _⟩,(by decide : Nat.Coprime 53 71).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*47^(1+c)) (53^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 53).pow_left _,(by decide : Nat.Coprime 5 53).pow_left _⟩,(by decide : Nat.Coprime 41 53).pow_left _⟩,(by decide : Nat.Coprime 47 53).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)) (47^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 5 47).pow_left _⟩,(by decide : Nat.Coprime 41 47).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (41^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 41).pow_left _,(by decide : Nat.Coprime 5 41).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 53), pp (by decide : Nat.Prime 71)]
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

private def wheel : ℕ := 44159768317044272188382334777409207932311464552775745543544776074936365729284862784016885685167297653877398203010085977935815725761418091777184651252796897083296030758673487413296623696063666473800020633201352491926021275918043317732020498722592681634947671282330205774247444361830490680490188039793568291153642329150077685441482062892041165983130599370615810846790398530
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 886, 85 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 85 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 886^4)
    (cert : scan E 85 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 886 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 85 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 36 85 3158797824 1631542725 wheel 490419478 701955072 0 873 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan1 : scan 36 85 224318517696 115839533475 wheel 5966796986 49848559488 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan5 : scan 36 85 148529306016 76682508075 wheel 11765070410 33006512448 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan8 : scan 36 85 129585920256 66893251725 wheel 9107212070 28796871168 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan13 : scan 36 85 15895885824 8157713625 wheel 3204801182 3532419072 0 34 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 2 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 6, ∀ b : Fin 3, ∀ c : Fin 3, ∀ f : Fin 3, ∀ u : Fin 3, 
    D a b c f u*52200625 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 7 → opts a b c f u 7) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 11 → opts a b c f u 11) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 22 → opts a b c f u 22) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 36 → opts a b c f u 36) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 85 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 1631542725*((5^a*41^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1631542725*((5^a*41^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1631542725*((5^a*41^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1631542725*((5^a*41^b*47^c*53^f*71^u)*M) < 10^21 at total
  have hn : 1631542725*M < 10^21 := (Nat.mul_le_mul_left 1631542725
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*47^c*53^f*71^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 85 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1631542725 p0 := by
    rw [show 1631542725 = 3^2*5^2*41^1*47^1*53^1*71^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 71) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 85 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1631542725 p1 := by
    rw [show 1631542725 = 3^2*5^2*41^1*47^1*53^1*71^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 71) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 85 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1631542725 p2 := by
    rw [show 1631542725 = 3^2*5^2*41^1*47^1*53^1*71^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 71) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 85 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1631542725 p3 := by
    rw [show 1631542725 = 3^2*5^2*41^1*47^1*53^1*71^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 71) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1631542725 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 33939000 := by
    by_contra! h
    have top : 7225*33939001*33939001 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 33939001 ≤ p2^a2)) (by omega : 33939001 ≤ p3^a3))
    omega
  have mx : bounded 33939000 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 33939000) a0) (bound_pwr P1 (by omega : p1 ≤ 33939000) a1)) (bound_pwr P2 (by omega : p2 ≤ 33939000) a2))
  let U := (5^a*41^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*41^b*47^c*53^f*71^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 33939000 (p3^a3) ∨ 45*p3^a3+74 ≤ 1527255099*U := by
    right
    have us : 614125 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*41^b*47^c*53^f*71^u))
    have top : 614125*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 52200625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*52200625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*47^c*53^f*71^u ≤ 11741 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 71^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 71^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 53^f)) (by positivity : 0 < 71^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (Nat.pow_le_pow_right (by decide : 0 < 53) h)) (by positivity : 0 < 71^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (Nat.pow_le_pow_right (by decide : 0 < 71) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1631542725)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 1631542725)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 1631542725)).pow_left c⟩),(cp.of_dvd_left (by decide : 53 ∣ 1631542725)).pow_left f⟩),(cp.of_dvd_left (by decide : 71 ∣ 1631542725)).pow_left u⟩)⟩
  have rel : 1631542725*((5^a*41^b*47^c*53^f*71^u)*M) = (65261709*(41^b*47^c*53^f*71^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (65261709*(41^b*47^c*53^f*71^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 41 5).pow_left _,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 53 5).pow_left _⟩,(by decide : Nat.Coprime 71 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1631542725)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 33939000) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 33939000) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 33939000) c)) (bound_pwr (by decide : Nat.Prime 53) (by decide : 53 ≤ 33939000) f)) (bound_pwr (by decide : Nat.Prime 71) (by decide : 71 ≤ 33939000) u)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 85 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 85^7 ≤ 85^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 85^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 85 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 85 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 85 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 85 ≤ p3) a3))
    omega
  have divM : 4 ∣ sig M := by
    have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
    have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
      apply Nat.Coprime.pow_right
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
    have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
      apply Nat.Coprime.pow_right
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    clear * - bound P0 u0 l0 P1 u1 l1 P2 u2 l2 P3 u3 l3
    have tw0 (h : a0=1) : 2 ∣ sig (p0^a0) := by
      rw [h,pow_one,sig_prime P0]
      obtain ⟨k,hk⟩ := P0.odd_of_ne_two (by omega)
      omega
    have tw1 (h : a1=1) : 2 ∣ sig (p1^a1) := by
      rw [h,pow_one,sig_prime P1]
      obtain ⟨k,hk⟩ := P1.odd_of_ne_two (by omega)
      omega
    have tw2 (h : a2=1) : 2 ∣ sig (p2^a2) := by
      rw [h,pow_one,sig_prime P2]
      obtain ⟨k,hk⟩ := P2.odd_of_ne_two (by omega)
      omega
    have tw3 (h : a3=1) : 2 ∣ sig (p3^a3) := by
      rw [h,pow_one,sig_prime P3]
      obtain ⟨k,hk⟩ := P3.odd_of_ne_two (by omega)
      omega
    by_cases h0 : a0 = 1
    · by_cases h1 : a1 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
      by_cases h2 : a2 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3))))
      by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3))
      clear tw0 tw1 tw2 tw3
      omega
    by_cases h1 : a1 = 1
    · by_cases h2 : a2 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3))))
      by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3))
      clear tw0 tw1 tw2 tw3
      omega
    by_cases h2 : a2 = 1
    · by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3))
      clear tw0 tw1 tw2 tw3
      omega
    clear tw0 tw1 tw2 tw3
    omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 1631542725] at he
  change 2*(D a b c f u*M)+E = sig (D a b c f u*M) at he
  rw [sig_mul cross,sigD] at he
  by_cases ne : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)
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
    · exact ⟨{3,5,15},by decide,by decide⟩
    · exact ⟨{9,15},by decide,by decide⟩
    · exact ⟨{25},by decide,by decide⟩
    · exact ⟨{1,25},by decide,by decide⟩
    · exact ⟨{3,9,15},by decide,by decide⟩
    · exact ⟨{3,25},by decide,by decide⟩
    · exact ⟨{5,9,15},by decide,by decide⟩
    · exact ⟨{5,25},by decide,by decide⟩
    · exact ⟨{1,5,25},by decide,by decide⟩
    · exact ⟨{3,5,9,15},by decide,by decide⟩
    · exact ⟨{3,5,25},by decide,by decide⟩
    · exact ⟨{9,25},by decide,by decide⟩
    · exact ⟨{1,9,25},by decide,by decide⟩
    · omega
  have eq : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36 := not_not.mp ne
  exfalso
  obtain ⟨V,hV⟩ := divM
  have raw := he
  rw [hV,← mul_assoc (F a b c f u)] at he
  have dv : Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v7,v11,v22,v36⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨f,hf⟩ ⟨u,hu⟩ lt
  have ok : opts a b c f u E := by
    rcases eq with rfl|rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v7 dv
    · exact v11 dv
    · exact v22 dv
    · exact v36 dv
  clear * - a b c f u E ok M total he raw V P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 181282525*M+2 = 701955072*V := by
      change 2*(1631542725*M)+36 = 12635191296*V at he
      linarith only [he]
    have rem : M % 701955072 = 490419478 := by
      have h : 181282525*M+2 ≡ 0 [MOD 701955072] := by
        change (181282525*M+2)%701955072 = 0%701955072
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 181282525*490419478+2 ≡ 0 [MOD 701955072] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 701955072 181282525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1631542725*M < 10^21 at total
    change 2*(1631542725*M)+36 = 3158797824*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 12871059275*M+2 = 49848559488*V := by
      change 2*(115839533475*M)+36 = 897274070784*V at he
      linarith only [he]
    have rem : M % 49848559488 = 5966796986 := by
      have h : 12871059275*M+2 ≡ 0 [MOD 49848559488] := by
        change (12871059275*M+2)%49848559488 = 0%49848559488
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 12871059275*5966796986+2 ≡ 0 [MOD 49848559488] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 49848559488 12871059275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 115839533475*M < 10^21 at total
    change 2*(115839533475*M)+36 = 224318517696*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan1
  · have eq : 913845208525*M+2 = 3539257473024*V := by
      change 2*(8224606876725*M)+36 = 63706634514432*V at he
      linarith only [he]
    have rem : M % 3539257473024 = 2436558422518 := by
      have h : 913845208525*M+2 ≡ 0 [MOD 3539257473024] := by
        change (913845208525*M+2)%3539257473024 = 0%3539257473024
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 913845208525*2436558422518+2 ≡ 0 [MOD 3539257473024] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3539257473024 913845208525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8224606876725*M < 10^21 at total
    have lower : 2436558422518 ≤ M := rem ▸ Nat.mod_le M 3539257473024
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8224606876725*2436558422518)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9607973825*M+2 = 37216617984*V := by
      change 2*(86471764425*M)+36 = 669899123712*V at he
      linarith only [he]
    have rem : M % 37216617984 = 18826162046 := by
      have h : 9607973825*M+2 ≡ 0 [MOD 37216617984] := by
        change (9607973825*M+2)%37216617984 = 0%37216617984
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9607973825*18826162046+2 ≡ 0 [MOD 37216617984] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 37216617984 9607973825 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 86471764425*M < 10^21 at total
    have lower : 18826162046 ≤ M := rem ▸ Nat.mod_le M 37216617984
    exact (not_lt_of_ge (by decide : 10^21 ≤ 86471764425*18826162046)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 682166141575*M+2 = 2642896774336*V := by
      change 2*(6139495274175*M)+36 = 47572141938048*V at he
      linarith only [he]
    have rem : M % 2642896774336 = 1478082309906 := by
      have h : 682166141575*M+2 ≡ 0 [MOD 2642896774336] := by
        change (682166141575*M+2)%2642896774336 = 0%2642896774336
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 682166141575*1478082309906+2 ≡ 0 [MOD 2642896774336] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2642896774336 682166141575 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6139495274175*M < 10^21 at total
    have lower : 1478082309906 ≤ M := rem ▸ Nat.mod_le M 2642896774336
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6139495274175*1478082309906)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8520278675*M+2 = 33006512448*V := by
      change 2*(76682508075*M)+36 = 594117224064*V at he
      linarith only [he]
    have rem : M % 33006512448 = 11765070410 := by
      have h : 8520278675*M+2 ≡ 0 [MOD 33006512448] := by
        change (8520278675*M+2)%33006512448 = 0%33006512448
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8520278675*11765070410+2 ≡ 0 [MOD 33006512448] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 33006512448 8520278675 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 76682508075*M < 10^21 at total
    change 2*(76682508075*M)+36 = 148529306016*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan5
  · have eq : 604939785925*M+2 = 2343920807592*V := by
      change 2*(5444458073325*M)+36 = 42190574536656*V at he
      linarith only [he]
    have rem : M % 2343920807592 = 1358456007190 := by
      have h : 604939785925*M+2 ≡ 0 [MOD 2343920807592] := by
        change (604939785925*M+2)%2343920807592 = 0%2343920807592
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 604939785925*1358456007190+2 ≡ 0 [MOD 2343920807592] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2343920807592 604939785925 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5444458073325*M < 10^21 at total
    have lower : 1358456007190 ≤ M := rem ▸ Nat.mod_le M 2343920807592
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5444458073325*1358456007190)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 451574769775*M+2 = 1749956391456*V := by
      change 2*(4064172927975*M)+36 = 31499215046208*V at he
      linarith only [he]
    have rem : M % 1749956391456 = 280811936290 := by
      have h : 451574769775*M+2 ≡ 0 [MOD 1749956391456] := by
        change (451574769775*M+2)%1749956391456 = 0%1749956391456
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 451574769775*280811936290+2 ≡ 0 [MOD 1749956391456] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1749956391456 451574769775 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4064172927975*M < 10^21 at total
    have lower : 280811936290 ≤ M := rem ▸ Nat.mod_le M 1749956391456
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4064172927975*280811936290)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7432583525*M+2 = 28796871168*V := by
      change 2*(66893251725*M)+36 = 518343681024*V at he
      linarith only [he]
    have rem : M % 28796871168 = 9107212070 := by
      have h : 7432583525*M+2 ≡ 0 [MOD 28796871168] := by
        change (7432583525*M+2)%28796871168 = 0%28796871168
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7432583525*9107212070+2 ≡ 0 [MOD 28796871168] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 28796871168 7432583525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 66893251725*M < 10^21 at total
    change 2*(66893251725*M)+36 = 129585920256*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan8
  · have eq : 527713430275*M+2 = 2044977809472*V := by
      change 2*(4749420872475*M)+36 = 36809600570496*V at he
      linarith only [he]
    have rem : M % 2044977809472 = 568714380010 := by
      have h : 527713430275*M+2 ≡ 0 [MOD 2044977809472] := by
        change (527713430275*M+2)%2044977809472 = 0%2044977809472
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 527713430275*568714380010+2 ≡ 0 [MOD 2044977809472] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2044977809472 527713430275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4749420872475*M < 10^21 at total
    have lower : 568714380010 ≤ M := rem ▸ Nat.mod_le M 2044977809472
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4749420872475*568714380010)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 393926926825*M+2 = 1526767447296*V := by
      change 2*(3545342341425*M)+36 = 27481814051328*V at he
      linarith only [he]
    have rem : M % 1526767447296 = 430525075534 := by
      have h : 393926926825*M+2 ≡ 0 [MOD 1526767447296] := by
        change (393926926825*M+2)%1526767447296 = 0%1526767447296
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 393926926825*430525075534+2 ≡ 0 [MOD 1526767447296] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1526767447296 393926926825 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3545342341425*M < 10^21 at total
    have lower : 430525075534 ≤ M := rem ▸ Nat.mod_le M 1526767447296
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3545342341425*430525075534)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 349331425675*M+2 = 1354052879712*V := by
      change 2*(3143982831075*M)+36 = 24372951834816*V at he
      linarith only [he]
    have rem : M % 1354052879712 = 327860296570 := by
      have h : 349331425675*M+2 ≡ 0 [MOD 1354052879712] := by
        change (349331425675*M+2)%1354052879712 = 0%1354052879712
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 349331425675*327860296570+2 ≡ 0 [MOD 1354052879712] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1354052879712 349331425675 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3143982831075*M < 10^21 at total
    have lower : 327860296570 ≤ M := rem ▸ Nat.mod_le M 1354052879712
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3143982831075*327860296570)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 304735924525*M+2 = 1180688431104*V := by
      change 2*(2742623320725*M)+36 = 21252391759872*V at he
      linarith only [he]
    have rem : M % 1180688431104 = 62460512950 := by
      have h : 304735924525*M+2 ≡ 0 [MOD 1180688431104] := by
        change (304735924525*M+2)%1180688431104 = 0%1180688431104
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 304735924525*62460512950+2 ≡ 0 [MOD 1180688431104] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1180688431104 304735924525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2742623320725*M < 10^21 at total
    have lower : 62460512950 ≤ M := rem ▸ Nat.mod_le M 1180688431104
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2742623320725*62460512950)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 906412625*M+2 = 3532419072*V := by
      change 2*(8157713625*M)+36 = 63583543296*V at he
      linarith only [he]
    have rem : M % 3532419072 = 3204801182 := by
      have h : 906412625*M+2 ≡ 0 [MOD 3532419072] := by
        change (906412625*M+2)%3532419072 = 0%3532419072
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 906412625*3204801182+2 ≡ 0 [MOD 3532419072] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3532419072 906412625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8157713625*M < 10^21 at total
    change 2*(8157713625*M)+36 = 15895885824*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan13
  · have eq : 64355296375*M+2 = 250850815488*V := by
      change 2*(579197667375*M)+36 = 4515314678784*V at he
      linarith only [he]
    have rem : M % 250850815488 = 95423217010 := by
      have h : 64355296375*M+2 ≡ 0 [MOD 250850815488] := by
        change (64355296375*M+2)%250850815488 = 0%250850815488
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 64355296375*95423217010+2 ≡ 0 [MOD 250850815488] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 250850815488 64355296375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 579197667375*M < 10^21 at total
    have lower : 95423217010 ≤ M := rem ▸ Nat.mod_le M 250850815488
    exact (not_lt_of_ge (by decide : 10^21 ≤ 579197667375*95423217010)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 48039869125*M+2 = 187283625984*V := by
      change 2*(432358822125*M)+36 = 3371105267712*V at he
      linarith only [he]
    have rem : M % 187283625984 = 180484141030 := by
      have h : 48039869125*M+2 ≡ 0 [MOD 187283625984] := by
        change (48039869125*M+2)%187283625984 = 0%187283625984
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 48039869125*180484141030+2 ≡ 0 [MOD 187283625984] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 187283625984 48039869125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 432358822125*M < 10^21 at total
    have lower : 180484141030 ≤ M := rem ▸ Nat.mod_le M 187283625984
    exact (not_lt_of_ge (by decide : 10^21 ≤ 432358822125*180484141030)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 42601393375*M+2 = 166097288448*V := by
      change 2*(383412540375*M)+36 = 2989751192064*V at he
      linarith only [he]
    have rem : M % 166097288448 = 38553705154 := by
      have h : 42601393375*M+2 ≡ 0 [MOD 166097288448] := by
        change (42601393375*M+2)%166097288448 = 0%166097288448
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 42601393375*38553705154+2 ≡ 0 [MOD 166097288448] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 166097288448 42601393375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 383412540375*M < 10^21 at total
    have lower : 38553705154 ≤ M := rem ▸ Nat.mod_le M 166097288448
    exact (not_lt_of_ge (by decide : 10^21 ≤ 383412540375*38553705154)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 37162917625*M+2 = 144913287168*V := by
      change 2*(334466258625*M)+36 = 2608439169024*V at he
      linarith only [he]
    have rem : M % 144913287168 = 76135948654 := by
      have h : 37162917625*M+2 ≡ 0 [MOD 144913287168] := by
        change (37162917625*M+2)%144913287168 = 0%144913287168
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 37162917625*76135948654+2 ≡ 0 [MOD 144913287168] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 144913287168 37162917625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 334466258625*M < 10^21 at total
    have lower : 76135948654 ≤ M := rem ▸ Nat.mod_le M 144913287168
    exact (not_lt_of_ge (by decide : 10^21 ≤ 334466258625*76135948654)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1969634634125*M+2 = 7683087799296*V := by
      change 2*(17726711707125*M)+36 = 138295580387328*V at he
      linarith only [he]
    have rem : M % 7683087799296 = 6794031670646 := by
      have h : 1969634634125*M+2 ≡ 0 [MOD 7683087799296] := by
        change (1969634634125*M+2)%7683087799296 = 0%7683087799296
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1969634634125*6794031670646+2 ≡ 0 [MOD 7683087799296] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7683087799296 1969634634125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 17726711707125*M < 10^21 at total
    have lower : 6794031670646 ≤ M := rem ▸ Nat.mod_le M 7683087799296
    exact (not_lt_of_ge (by decide : 10^21 ≤ 17726711707125*6794031670646)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1746657128375*M+2 = 6813943523712*V := by
      change 2*(15719914155375*M)+36 = 122650983426816*V at he
      linarith only [he]
    have rem : M % 6813943523712 = 4171409823602 := by
      have h : 1746657128375*M+2 ≡ 0 [MOD 6813943523712] := by
        change (1746657128375*M+2)%6813943523712 = 0%6813943523712
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1746657128375*4171409823602+2 ≡ 0 [MOD 6813943523712] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6813943523712 1746657128375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 15719914155375*M < 10^21 at total
    have lower : 4171409823602 ≤ M := rem ▸ Nat.mod_le M 6813943523712
    exact (not_lt_of_ge (by decide : 10^21 ≤ 15719914155375*4171409823602)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1523679622625*M+2 = 5941528879104*V := by
      change 2*(13713116603625*M)+36 = 106947519823872*V at he
      linarith only [he]
    have rem : M % 5941528879104 = 812313297854 := by
      have h : 1523679622625*M+2 ≡ 0 [MOD 5941528879104] := by
        change (1523679622625*M+2)%5941528879104 = 0%5941528879104
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1523679622625*812313297854+2 ≡ 0 [MOD 5941528879104] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5941528879104 1523679622625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 13713116603625*M < 10^21 at total
    have lower : 812313297854 ≤ M := rem ▸ Nat.mod_le M 5941528879104
    exact (not_lt_of_ge (by decide : 10^21 ≤ 13713116603625*812313297854)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 22660315625*M+2 = 88446339072*V := by
      change 2*(203942840625*M)+36 = 1592034103296*V at he
      linarith only [he]
    have rem : M % 88446339072 = 32159081294 := by
      have h : 22660315625*M+2 ≡ 0 [MOD 88446339072] := by
        change (22660315625*M+2)%88446339072 = 0%88446339072
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 22660315625*32159081294+2 ≡ 0 [MOD 88446339072] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 88446339072 22660315625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 203942840625*M < 10^21 at total
    have lower : 32159081294 ≤ M := rem ▸ Nat.mod_le M 88446339072
    exact (not_lt_of_ge (by decide : 10^21 ≤ 203942840625*32159081294)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1608882409375*M+2 = 6280918495488*V := by
      change 2*(14479941684375*M)+36 = 113056532918784*V at he
      linarith only [he]
    have rem : M % 6280918495488 = 3131733635650 := by
      have h : 1608882409375*M+2 ≡ 0 [MOD 6280918495488] := by
        change (1608882409375*M+2)%6280918495488 = 0%6280918495488
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1608882409375*3131733635650+2 ≡ 0 [MOD 6280918495488] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6280918495488 1608882409375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14479941684375*M < 10^21 at total
    have lower : 3131733635650 ≤ M := rem ▸ Nat.mod_le M 6280918495488
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14479941684375*3131733635650)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1200996728125*M+2 = 4689293865984*V := by
      change 2*(10808970553125*M)+36 = 84407289587712*V at he
      linarith only [he]
    have rem : M % 4689293865984 = 880249191382 := by
      have h : 1200996728125*M+2 ≡ 0 [MOD 4689293865984] := by
        change (1200996728125*M+2)%4689293865984 = 0%4689293865984
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1200996728125*880249191382+2 ≡ 0 [MOD 4689293865984] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4689293865984 1200996728125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10808970553125*M < 10^21 at total
    have lower : 880249191382 ≤ M := rem ▸ Nat.mod_le M 4689293865984
    exact (not_lt_of_ge (by decide : 10^21 ≤ 10808970553125*880249191382)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1065034834375*M+2 = 4158820568448*V := by
      change 2*(9585313509375*M)+36 = 74858770232064*V at he
      linarith only [he]
    have rem : M % 4158820568448 = 3783960707602 := by
      have h : 1065034834375*M+2 ≡ 0 [MOD 4158820568448] := by
        change (1065034834375*M+2)%4158820568448 = 0%4158820568448
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1065034834375*3783960707602+2 ≡ 0 [MOD 4158820568448] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4158820568448 1065034834375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9585313509375*M < 10^21 at total
    have lower : 3783960707602 ≤ M := rem ▸ Nat.mod_le M 4158820568448
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9585313509375*3783960707602)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 929072940625*M+2 = 3628405767168*V := by
      change 2*(8361656465625*M)+36 = 65311303809024*V at he
      linarith only [he]
    have rem : M % 3628405767168 = 2376607390 := by
      have h : 929072940625*M+2 ≡ 0 [MOD 3628405767168] := by
        change (929072940625*M+2)%3628405767168 = 0%3628405767168
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 929072940625*2376607390+2 ≡ 0 [MOD 3628405767168] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3628405767168 929072940625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8361656465625*M < 10^21 at total
    have lower : 2376607390 ≤ M := rem ▸ Nat.mod_le M 3628405767168
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8361656465625*2376607390)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 113301578125*M+2 = 442254339072*V := by
      change 2*(1019714203125*M)+36 = 7960578103296*V at he
      linarith only [he]
    have rem : M % 442254339072 = 415390841206 := by
      have h : 113301578125*M+2 ≡ 0 [MOD 442254339072] := by
        change (113301578125*M+2)%442254339072 = 0%442254339072
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 113301578125*415390841206+2 ≡ 0 [MOD 442254339072] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 442254339072 113301578125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1019714203125*M < 10^21 at total
    have lower : 415390841206 ≤ M := rem ▸ Nat.mod_le M 442254339072
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1019714203125*415390841206)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 566507890625*M+2 = 2211294339072*V := by
      change 2*(5098571015625*M)+36 = 39803298103296*V at he
      linarith only [he]
    have rem : M % 2211294339072 = 214035812222 := by
      have h : 566507890625*M+2 ≡ 0 [MOD 2211294339072] := by
        change (566507890625*M+2)%2211294339072 = 0%2211294339072
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 566507890625*214035812222+2 ≡ 0 [MOD 2211294339072] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2211294339072 566507890625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5098571015625*M < 10^21 at total
    have lower : 214035812222 ≤ M := rem ▸ Nat.mod_le M 2211294339072
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5098571015625*214035812222)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  simp only [List.foldr_cons,List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, _⟩
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h4
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h5
  intro n hn hw hd
  have en : n = 1631542725*((5^a*41^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
