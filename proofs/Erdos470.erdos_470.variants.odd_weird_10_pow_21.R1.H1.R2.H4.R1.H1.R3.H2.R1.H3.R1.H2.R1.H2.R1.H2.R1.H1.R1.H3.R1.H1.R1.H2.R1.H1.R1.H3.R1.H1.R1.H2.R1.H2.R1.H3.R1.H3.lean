import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1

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

private def start : Finset ℕ := insert 123 (insert 75 (insert 73 (insert 53 (insert 47 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=123) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=73) (by decide) ?_ (by decide)
  refine add_band (d:=53) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 47, 53, 73, 75, 123, 141, 159, 205, 219, 225, 235, 265, 365, 369, 423, 477, 615, 657, 705, 795, 1025, 1095, 1175, 1325, 1825, 1845, 1927, 2115, 2173, 2385, 2491, 2993, 3075, 3285, 3431, 3525, 3869, 3975, 5475, 5781, 6519, 7473, 8979, 9225, 9635, 10293, 10575, 10865, 11607, 11925, 12455, 14965, 16425, 17155, 17343, 19345, 19557, 22419, 26937, 28905, 30879, 32595, 34821, 37365, 44895, 48175, 51465, 54325, 58035, 62275, 74825, 85775, 86715, 96725, 97785, 102131, 112095, 134685, 140671, 144525, 154395, 158629, 162975, 174105, 181843, 186825, 224475, 257325, 290175, 306393, 422013, 433575, 475887, 488925, 510655, 545529, 560475, 673425, 703355, 771975, 793145, 870525, 909215, 919179, 1266039, 1427661, 1531965, 1636587, 2110065, 2379435, 2553275, 2727645, 3516775, 3965725, 4546075, 4595895, 6330195, 7138305, 7455563, 7659825, 8182935, 10550325, 11897175, 13638225, 22366689, 22979475, 31650975, 35691525, 37277815, 40914675, 67100067, 111833445, 186389075, 335500335, 559167225]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1677501675 45 37 1569040533 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1677501675*(5^a*41^b*47^c*53^f*73^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 41 (1+b)*geo 47 (1+c)*geo 53 (1+f)*geo 73 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*41^(1+b)*47^(1+c)*53^(1+f)*73^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*47^(1+c)*53^(1+f)) (73^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 73).pow_left _,(by decide : Nat.Coprime 5 73).pow_left _⟩,(by decide : Nat.Coprime 41 73).pow_left _⟩,(by decide : Nat.Coprime 47 73).pow_left _⟩,(by decide : Nat.Coprime 53 73).pow_left _⟩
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
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 53), pp (by decide : Nat.Prime 73)]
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

private def wheel : ℕ := 56766245909999154400091441926012224773289213139058422933304165161508742805245329915707448790133853419782418315193259458758534875252972455856408219390346984320165402949486629670670006795098829156356118321737951560663486329518529877291223551331677661715809496932640127331686355027207693666969851823115614644577474029113521113839650020493083719061051799947572974249110
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 880, 85 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 85 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 880^4)
    (cert : scan E 85 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 880 := by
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
private lemma scan0 : scan 36 85 3246542208 1677501675 wheel 142833482 721453824 0 827 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan4 : scan 36 85 152655120072 78842578725 wheel 12535421062 33923360016 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan7 : scan 36 85 133185529152 68777568675 wheel 11082115258 29596784256 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan12 : scan 36 85 16337438208 8387508375 wheel 1131692866 3630541824 0 33 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan20 : scan 36 85 81791918208 41937541875 wheel 12123344858 18175981824 0 1 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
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
    (total : 1677501675*((5^a*41^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1677501675*((5^a*41^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1677501675*((5^a*41^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1677501675*((5^a*41^b*47^c*53^f*73^u)*M) < 10^21 at total
  have hn : 1677501675*M < 10^21 := (Nat.mul_le_mul_left 1677501675
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*47^c*53^f*73^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 85 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1677501675 p0 := by
    rw [show 1677501675 = 3^2*5^2*41^1*47^1*53^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 85 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1677501675 p1 := by
    rw [show 1677501675 = 3^2*5^2*41^1*47^1*53^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 85 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1677501675 p2 := by
    rw [show 1677501675 = 3^2*5^2*41^1*47^1*53^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 85 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1677501675 p3 := by
    rw [show 1677501675 = 3^2*5^2*41^1*47^1*53^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1677501675 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 34867565 := by
    by_contra! h
    have top : 7225*34867566*34867566 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 34867566 ≤ p2^a2)) (by omega : 34867566 ≤ p3^a3))
    omega
  have mx : bounded 34867565 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 34867565) a0) (bound_pwr P1 (by omega : p1 ≤ 34867565) a1)) (bound_pwr P2 (by omega : p2 ≤ 34867565) a2))
  let U := (5^a*41^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*41^b*47^c*53^f*73^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 34867565 (p3^a3) ∨ 45*p3^a3+74 ≤ 1569040533*U := by
    right
    have us : 614125 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*41^b*47^c*53^f*73^u))
    have top : 614125*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 52200625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*52200625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*47^c*53^f*73^u ≤ 11419 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 73^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 73^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 53^f)) (by positivity : 0 < 73^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (Nat.pow_le_pow_right (by decide : 0 < 53) h)) (by positivity : 0 < 73^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (Nat.pow_le_pow_right (by decide : 0 < 73) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1677501675)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 1677501675)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 1677501675)).pow_left c⟩),(cp.of_dvd_left (by decide : 53 ∣ 1677501675)).pow_left f⟩),(cp.of_dvd_left (by decide : 73 ∣ 1677501675)).pow_left u⟩)⟩
  have rel : 1677501675*((5^a*41^b*47^c*53^f*73^u)*M) = (67100067*(41^b*47^c*53^f*73^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (67100067*(41^b*47^c*53^f*73^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 41 5).pow_left _,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 53 5).pow_left _⟩,(by decide : Nat.Coprime 73 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1677501675)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 34867565) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 34867565) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 34867565) c)) (bound_pwr (by decide : Nat.Prime 53) (by decide : 53 ≤ 34867565) f)) (bound_pwr (by decide : Nat.Prime 73) (by decide : 73 ≤ 34867565) u)) mx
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
  rw [mul_assoc,← rel,← mul_assoc 1677501675] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 186389075*M+2 = 721453824*V := by
      change 2*(1677501675*M)+36 = 12986168832*V at he
      linarith only [he]
    have rem : M % 721453824 = 142833482 := by
      have h : 186389075*M+2 ≡ 0 [MOD 721453824] := by
        change (186389075*M+2)%721453824 = 0%721453824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 186389075*142833482+2 ≡ 0 [MOD 721453824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 721453824 186389075 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1677501675*M < 10^21 at total
    change 2*(1677501675*M)+36 = 3246542208*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 13606402475*M+2 = 52675878528*V := by
      change 2*(122457622275*M)+36 = 948165813504*V at he
      linarith only [he]
    have rem : M % 52675878528 = 25088436602 := by
      have h : 13606402475*M+2 ≡ 0 [MOD 52675878528] := by
        change (13606402475*M+2)%52675878528 = 0%52675878528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13606402475*25088436602+2 ≡ 0 [MOD 52675878528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 52675878528 13606402475 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 122457622275*M < 10^21 at total
    have lower : 25088436602 ≤ M := rem ▸ Nat.mod_le M 52675878528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 122457622275*25088436602)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9878620975*M+2 = 38250412928*V := by
      change 2*(88907588775*M)+36 = 688507432704*V at he
      linarith only [he]
    have rem : M % 38250412928 = 14557559522 := by
      have h : 9878620975*M+2 ≡ 0 [MOD 38250412928] := by
        change (9878620975*M+2)%38250412928 = 0%38250412928
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9878620975*14557559522+2 ≡ 0 [MOD 38250412928] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 38250412928 9878620975 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 88907588775*M < 10^21 at total
    have lower : 14557559522 ≤ M := rem ▸ Nat.mod_le M 38250412928
    exact (not_lt_of_ge (by decide : 10^21 ≤ 88907588775*14557559522)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 721139331175*M+2 = 2792797041216*V := by
      change 2*(6490253980575*M)+36 = 50270346741888*V at he
      linarith only [he]
    have rem : M % 2792797041216 = 2604782052946 := by
      have h : 721139331175*M+2 ≡ 0 [MOD 2792797041216] := by
        change (721139331175*M+2)%2792797041216 = 0%2792797041216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 721139331175*2604782052946+2 ≡ 0 [MOD 2792797041216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2792797041216 721139331175 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6490253980575*M < 10^21 at total
    have lower : 2604782052946 ≤ M := rem ▸ Nat.mod_le M 2792797041216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6490253980575*2604782052946)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8760286525*M+2 = 33923360016*V := by
      change 2*(78842578725*M)+36 = 610620480288*V at he
      linarith only [he]
    have rem : M % 33923360016 = 12535421062 := by
      have h : 8760286525*M+2 ≡ 0 [MOD 33923360016] := by
        change (8760286525*M+2)%33923360016 = 0%33923360016
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8760286525*12535421062+2 ≡ 0 [MOD 33923360016] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 33923360016 8760286525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 78842578725*M < 10^21 at total
    change 2*(78842578725*M)+36 = 152655120072*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan4
  · have eq : 639500916325*M+2 = 2476863704952*V := by
      change 2*(5755508246925*M)+36 = 44583546689136*V at he
      linarith only [he]
    have rem : M % 2476863704952 = 2346968663950 := by
      have h : 639500916325*M+2 ≡ 0 [MOD 2476863704952] := by
        change (639500916325*M+2)%2476863704952 = 0%2476863704952
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 639500916325*2346968663950+2 ≡ 0 [MOD 2476863704952] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2476863704952 639500916325 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5755508246925*M < 10^21 at total
    have lower : 2346968663950 ≤ M := rem ▸ Nat.mod_le M 2476863704952
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5755508246925*2346968663950)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1392885557475*M+6 = 5395698873656*V := by
      change 2*(4178656672425*M)+36 = 32374193241936*V at he
      linarith only [he]
    have rem : M % 5395698873656 = 5031561523022 := by
      have h : 1392885557475*M+6 ≡ 0 [MOD 5395698873656] := by
        change (1392885557475*M+6)%5395698873656 = 0%5395698873656
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1392885557475*5031561523022+6 ≡ 0 [MOD 5395698873656] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5395698873656 1392885557475 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4178656672425*M < 10^21 at total
    have lower : 5031561523022 ≤ M := rem ▸ Nat.mod_le M 5395698873656
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4178656672425*5031561523022)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7641952075*M+2 = 29596784256*V := by
      change 2*(68777568675*M)+36 = 532742116608*V at he
      linarith only [he]
    have rem : M % 29596784256 = 11082115258 := by
      have h : 7641952075*M+2 ≡ 0 [MOD 29596784256] := by
        change (7641952075*M+2)%29596784256 = 0%29596784256
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7641952075*11082115258+2 ≡ 0 [MOD 29596784256] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 29596784256 7641952075 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 68777568675*M < 10^21 at total
    change 2*(68777568675*M)+36 = 133185529152*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan7
  · have eq : 557862501475*M+2 = 2160965207232*V := by
      change 2*(5020762513275*M)+36 = 38897373730176*V at he
      linarith only [he]
    have rem : M % 2160965207232 = 601428945706 := by
      have h : 557862501475*M+2 ≡ 0 [MOD 2160965207232] := by
        change (557862501475*M+2)%2160965207232 = 0%2160965207232
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 557862501475*601428945706+2 ≡ 0 [MOD 2160965207232] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2160965207232 557862501475 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5020762513275*M < 10^21 at total
    have lower : 601428945706 ≤ M := rem ▸ Nat.mod_le M 2160965207232
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5020762513275*601428945706)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1215070379925*M+6 = 4707532962496*V := by
      change 2*(3645211139775*M)+36 = 28245197774976*V at he
      linarith only [he]
    have rem : M % 4707532962496 = 3700582725586 := by
      have h : 1215070379925*M+6 ≡ 0 [MOD 4707532962496] := by
        change (1215070379925*M+6)%4707532962496 = 0%4707532962496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1215070379925*3700582725586+6 ≡ 0 [MOD 4707532962496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4707532962496 1215070379925 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3645211139775*M < 10^21 at total
    have lower : 3700582725586 ≤ M := rem ▸ Nat.mod_le M 4707532962496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3645211139775*3700582725586)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 359171747525*M+2 = 1391665459704*V := by
      change 2*(3232545727725*M)+36 = 25049978274672*V at he
      linarith only [he]
    have rem : M % 1391665459704 = 1236006485510 := by
      have h : 359171747525*M+2 ≡ 0 [MOD 1391665459704] := by
        change (359171747525*M+2)%1391665459704 = 0%1391665459704
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 359171747525*1236006485510+2 ≡ 0 [MOD 1391665459704] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1391665459704 359171747525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3232545727725*M < 10^21 at total
    have lower : 1236006485510 ≤ M := rem ▸ Nat.mod_le M 1391665459704
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3232545727725*1236006485510)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 313320035075*M+2 = 1213485331968*V := by
      change 2*(2819880315675*M)+36 = 21842735975424*V at he
      linarith only [he]
    have rem : M % 1213485331968 = 1093177734314 := by
      have h : 313320035075*M+2 ≡ 0 [MOD 1213485331968] := by
        change (313320035075*M+2)%1213485331968 = 0%1213485331968
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 313320035075*1093177734314+2 ≡ 0 [MOD 1213485331968] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1213485331968 313320035075 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2819880315675*M < 10^21 at total
    have lower : 1093177734314 ≤ M := rem ▸ Nat.mod_le M 1213485331968
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2819880315675*1093177734314)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 931945375*M+2 = 3630541824*V := by
      change 2*(8387508375*M)+36 = 65349752832*V at he
      linarith only [he]
    have rem : M % 3630541824 = 1131692866 := by
      have h : 931945375*M+2 ≡ 0 [MOD 3630541824] := by
        change (931945375*M+2)%3630541824 = 0%3630541824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 931945375*1131692866+2 ≡ 0 [MOD 3630541824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3630541824 931945375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8387508375*M < 10^21 at total
    change 2*(8387508375*M)+36 = 16337438208*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan12
  · have eq : 68032012375*M+2 = 265078614528*V := by
      change 2*(612288111375*M)+36 = 4771415061504*V at he
      linarith only [he]
    have rem : M % 265078614528 = 246647039794 := by
      have h : 68032012375*M+2 ≡ 0 [MOD 265078614528] := by
        change (68032012375*M+2)%265078614528 = 0%265078614528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 68032012375*246647039794+2 ≡ 0 [MOD 265078614528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 265078614528 68032012375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 612288111375*M < 10^21 at total
    have lower : 246647039794 ≤ M := rem ▸ Nat.mod_le M 265078614528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 612288111375*246647039794)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 49393104875*M+2 = 192485948928*V := by
      change 2*(444537943875*M)+36 = 3464747080704*V at he
      linarith only [he]
    have rem : M % 192485948928 = 10561594490 := by
      have h : 49393104875*M+2 ≡ 0 [MOD 192485948928] := by
        change (49393104875*M+2)%192485948928 = 0%192485948928
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 49393104875*10561594490+2 ≡ 0 [MOD 192485948928] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 192485948928 49393104875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 444537943875*M < 10^21 at total
    have lower : 10561594490 ≤ M := rem ▸ Nat.mod_le M 192485948928
    exact (not_lt_of_ge (by decide : 10^21 ≤ 444537943875*10561594490)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 43801432625*M+2 = 170711102016*V := by
      change 2*(394212893625*M)+36 = 3072799836288*V at he
      linarith only [he]
    have rem : M % 170711102016 = 160743144158 := by
      have h : 43801432625*M+2 ≡ 0 [MOD 170711102016] := by
        change (43801432625*M+2)%170711102016 = 0%170711102016
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 43801432625*160743144158+2 ≡ 0 [MOD 170711102016] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 170711102016 43801432625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 394212893625*M < 10^21 at total
    have lower : 160743144158 ≤ M := rem ▸ Nat.mod_le M 170711102016
    exact (not_lt_of_ge (by decide : 10^21 ≤ 394212893625*160743144158)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 38209760375*M+2 = 148938656256*V := by
      change 2*(343887843375*M)+36 = 2680895812608*V at he
      linarith only [he]
    have rem : M % 148938656256 = 129578068850 := by
      have h : 38209760375*M+2 ≡ 0 [MOD 148938656256] := by
        change (38209760375*M+2)%148938656256 = 0%148938656256
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 38209760375*129578068850+2 ≡ 0 [MOD 148938656256] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 148938656256 38209760375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 343887843375*M < 10^21 at total
    have lower : 129578068850 ≤ M := rem ▸ Nat.mod_le M 148938656256
    exact (not_lt_of_ge (by decide : 10^21 ≤ 343887843375*129578068850)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2025117299875*M+2 = 7896506904832*V := by
      change 2*(18226055698875*M)+36 = 142137124286976*V at he
      linarith only [he]
    have rem : M % 7896506904832 = 7391405053418 := by
      have h : 2025117299875*M+2 ≡ 0 [MOD 7896506904832] := by
        change (2025117299875*M+2)%7896506904832 = 0%7896506904832
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2025117299875*7391405053418+2 ≡ 0 [MOD 7896506904832] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7896506904832 2025117299875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 18226055698875*M < 10^21 at total
    have lower : 7391405053418 ≤ M := rem ▸ Nat.mod_le M 7896506904832
    exact (not_lt_of_ge (by decide : 10^21 ≤ 18226055698875*7391405053418)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1795858737625*M+2 = 7003219732704*V := by
      change 2*(16162728638625*M)+36 = 126057955188672*V at he
      linarith only [he]
    have rem : M % 7003219732704 = 4736444715502 := by
      have h : 1795858737625*M+2 ≡ 0 [MOD 7003219732704] := by
        change (1795858737625*M+2)%7003219732704 = 0%7003219732704
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1795858737625*4736444715502+2 ≡ 0 [MOD 7003219732704] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7003219732704 1795858737625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 16162728638625*M < 10^21 at total
    have lower : 4736444715502 ≤ M := rem ▸ Nat.mod_le M 7003219732704
    exact (not_lt_of_ge (by decide : 10^21 ≤ 16162728638625*4736444715502)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1566600175375*M+2 = 6106571347968*V := by
      change 2*(14099401578375*M)+36 = 109918284263424*V at he
      linarith only [he]
    have rem : M % 6106571347968 = 1956659699746 := by
      have h : 1566600175375*M+2 ≡ 0 [MOD 6106571347968] := by
        change (1566600175375*M+2)%6106571347968 = 0%6106571347968
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1566600175375*1956659699746+2 ≡ 0 [MOD 6106571347968] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6106571347968 1566600175375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14099401578375*M < 10^21 at total
    have lower : 1956659699746 ≤ M := rem ▸ Nat.mod_le M 6106571347968
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14099401578375*1956659699746)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4659726875*M+2 = 18175981824*V := by
      change 2*(41937541875*M)+36 = 327167672832*V at he
      linarith only [he]
    have rem : M % 18175981824 = 12123344858 := by
      have h : 4659726875*M+2 ≡ 0 [MOD 18175981824] := by
        change (4659726875*M+2)%18175981824 = 0%18175981824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4659726875*12123344858+2 ≡ 0 [MOD 18175981824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 18175981824 4659726875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 41937541875*M < 10^21 at total
    change 2*(41937541875*M)+36 = 81791918208*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan20
  · have eq : 340160061875*M+2 = 1327092294528*V := by
      change 2*(3061440556875*M)+36 = 23887661301504*V at he
      linarith only [he]
    have rem : M % 1327092294528 = 276005607818 := by
      have h : 340160061875*M+2 ≡ 0 [MOD 1327092294528] := by
        change (340160061875*M+2)%1327092294528 = 0%1327092294528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 340160061875*276005607818+2 ≡ 0 [MOD 1327092294528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1327092294528 340160061875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3061440556875*M < 10^21 at total
    have lower : 276005607818 ≤ M := rem ▸ Nat.mod_le M 1327092294528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3061440556875*276005607818)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 246965524375*M+2 = 963663628928*V := by
      change 2*(2222689719375*M)+36 = 17345945320704*V at he
      linarith only [he]
    have rem : M % 963663628928 = 363640415282 := by
      have h : 246965524375*M+2 ≡ 0 [MOD 963663628928] := by
        change (246965524375*M+2)%963663628928 = 0%963663628928
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 246965524375*363640415282+2 ≡ 0 [MOD 963663628928] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 963663628928 246965524375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2222689719375*M < 10^21 at total
    have lower : 363640415282 ≤ M := rem ▸ Nat.mod_le M 963663628928
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2222689719375*363640415282)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 219007163125*M+2 = 854649812016*V := by
      change 2*(1971064468125*M)+36 = 15383696616288*V at he
      linarith only [he]
    have rem : M % 854649812016 = 23831934118 := by
      have h : 219007163125*M+2 ≡ 0 [MOD 854649812016] := by
        change (219007163125*M+2)%854649812016 = 0%854649812016
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 219007163125*23831934118+2 ≡ 0 [MOD 854649812016] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 854649812016 219007163125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1971064468125*M < 10^21 at total
    have lower : 23831934118 ≤ M := rem ▸ Nat.mod_le M 854649812016
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1971064468125*23831934118)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 191048801875*M+2 = 745648016256*V := by
      change 2*(1719439216875*M)+36 = 13421664292608*V at he
      linarith only [he]
    have rem : M % 745648016256 = 150031160650 := by
      have h : 191048801875*M+2 ≡ 0 [MOD 745648016256] := by
        change (191048801875*M+2)%745648016256 = 0%745648016256
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 191048801875*150031160650+2 ≡ 0 [MOD 745648016256] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 745648016256 191048801875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1719439216875*M < 10^21 at total
    have lower : 150031160650 ≤ M := rem ▸ Nat.mod_le M 745648016256
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1719439216875*150031160650)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 23298634375*M+2 = 90903181824*V := by
      change 2*(209687709375*M)+36 = 1636257272832*V at he
      linarith only [he]
    have rem : M % 90903181824 = 89501818258 := by
      have h : 23298634375*M+2 ≡ 0 [MOD 90903181824] := by
        change (23298634375*M+2)%90903181824 = 0%90903181824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 23298634375*89501818258+2 ≡ 0 [MOD 90903181824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 90903181824 23298634375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 209687709375*M < 10^21 at total
    have lower : 89501818258 ≤ M := rem ▸ Nat.mod_le M 90903181824
    exact (not_lt_of_ge (by decide : 10^21 ≤ 209687709375*89501818258)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1700800309375*M+2 = 6637160694528*V := by
      change 2*(15307202784375*M)+36 = 119468892501504*V at he
      linarith only [he]
    have rem : M % 6637160694528 = 1070995966210 := by
      have h : 1700800309375*M+2 ≡ 0 [MOD 6637160694528] := by
        change (1700800309375*M+2)%6637160694528 = 0%6637160694528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1700800309375*1070995966210+2 ≡ 0 [MOD 6637160694528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6637160694528 1700800309375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 15307202784375*M < 10^21 at total
    have lower : 1070995966210 ≤ M := rem ▸ Nat.mod_le M 6637160694528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 15307202784375*1070995966210)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1234827621875*M+2 = 4819552028928*V := by
      change 2*(11113448596875*M)+36 = 86751936520704*V at he
      linarith only [he]
    have rem : M % 4819552028928 = 3397059131786 := by
      have h : 1234827621875*M+2 ≡ 0 [MOD 4819552028928] := by
        change (1234827621875*M+2)%4819552028928 = 0%4819552028928
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1234827621875*3397059131786+2 ≡ 0 [MOD 4819552028928] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4819552028928 1234827621875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 11113448596875*M < 10^21 at total
    have lower : 3397059131786 ≤ M := rem ▸ Nat.mod_le M 4819552028928
    exact (not_lt_of_ge (by decide : 10^21 ≤ 11113448596875*3397059131786)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1095035815625*M+2 = 4274343362016*V := by
      change 2*(9855322340625*M)+36 = 76938180516288*V at he
      linarith only [he]
    have rem : M % 4274343362016 = 2589945280430 := by
      have h : 1095035815625*M+2 ≡ 0 [MOD 4274343362016] := by
        change (1095035815625*M+2)%4274343362016 = 0%4274343362016
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1095035815625*2589945280430+2 ≡ 0 [MOD 4274343362016] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4274343362016 1095035815625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9855322340625*M < 10^21 at total
    have lower : 2589945280430 ≤ M := rem ▸ Nat.mod_le M 4274343362016
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9855322340625*2589945280430)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 955244009375*M+2 = 3729194816256*V := by
      change 2*(8597196084375*M)+36 = 67125506692608*V at he
      linarith only [he]
    have rem : M % 3729194816256 = 463455911234 := by
      have h : 955244009375*M+2 ≡ 0 [MOD 3729194816256] := by
        change (955244009375*M+2)%3729194816256 = 0%3729194816256
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 955244009375*463455911234+2 ≡ 0 [MOD 3729194816256] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3729194816256 955244009375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8597196084375*M < 10^21 at total
    have lower : 463455911234 ≤ M := rem ▸ Nat.mod_le M 3729194816256
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8597196084375*463455911234)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 116493171875*M+2 = 454539181824*V := by
      change 2*(1048438546875*M)+36 = 8181705272832*V at he
      linarith only [he]
    have rem : M % 454539181824 = 353692900586 := by
      have h : 116493171875*M+2 ≡ 0 [MOD 454539181824] := by
        change (116493171875*M+2)%454539181824 = 0%454539181824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 116493171875*353692900586+2 ≡ 0 [MOD 454539181824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 454539181824 116493171875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1048438546875*M < 10^21 at total
    have lower : 353692900586 ≤ M := rem ▸ Nat.mod_le M 454539181824
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1048438546875*353692900586)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 582465859375*M+2 = 2272719181824*V := by
      change 2*(5242192734375*M)+36 = 40908945272832*V at he
      linarith only [he]
    have rem : M % 2272719181824 = 959574345826 := by
      have h : 582465859375*M+2 ≡ 0 [MOD 2272719181824] := by
        change (582465859375*M+2)%2272719181824 = 0%2272719181824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 582465859375*959574345826+2 ≡ 0 [MOD 2272719181824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2272719181824 582465859375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5242192734375*M < 10^21 at total
    have lower : 959574345826 ≤ M := rem ▸ Nat.mod_le M 2272719181824
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5242192734375*959574345826)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have en : n = 1677501675*((5^a*41^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
