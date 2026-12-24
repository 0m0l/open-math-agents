import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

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

private def seed : Finset ℕ := {1,3,5,9,15,25,37,45}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 37 := by
  intro i lo hi
  change i+37 ≤ 140 at hi
  have top : i ≤ 103 := by omega
  interval_cases i
  · exact ⟨{37},by decide,by decide⟩
  · exact ⟨{1,37},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{5,37},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{1,3,15,25},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{9,37},by decide,by decide⟩
  · exact ⟨{1,9,37},by decide,by decide⟩
  · exact ⟨{3,45},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{5,9,37},by decide,by decide⟩
  · exact ⟨{15,37},by decide,by decide⟩
  · exact ⟨{1,15,37},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{3,15,37},by decide,by decide⟩
  · exact ⟨{1,3,15,37},by decide,by decide⟩
  · exact ⟨{5,15,37},by decide,by decide⟩
  · exact ⟨{1,5,15,37},by decide,by decide⟩
  · exact ⟨{5,9,45},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{9,15,37},by decide,by decide⟩
  · exact ⟨{25,37},by decide,by decide⟩
  · exact ⟨{1,25,37},by decide,by decide⟩
  · exact ⟨{3,9,15,37},by decide,by decide⟩
  · exact ⟨{3,25,37},by decide,by decide⟩
  · exact ⟨{5,9,15,37},by decide,by decide⟩
  · exact ⟨{5,25,37},by decide,by decide⟩
  · exact ⟨{1,5,25,37},by decide,by decide⟩
  · exact ⟨{9,15,45},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{9,25,37},by decide,by decide⟩
  · exact ⟨{1,9,25,37},by decide,by decide⟩
  · exact ⟨{3,25,45},by decide,by decide⟩
  · exact ⟨{3,9,25,37},by decide,by decide⟩
  · exact ⟨{5,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,37},by decide,by decide⟩
  · exact ⟨{15,25,37},by decide,by decide⟩
  · exact ⟨{1,15,25,37},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{3,15,25,37},by decide,by decide⟩
  · exact ⟨{1,3,15,25,37},by decide,by decide⟩
  · exact ⟨{37,45},by decide,by decide⟩
  · exact ⟨{1,37,45},by decide,by decide⟩
  · exact ⟨{5,9,25,45},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{9,15,25,37},by decide,by decide⟩
  · exact ⟨{5,37,45},by decide,by decide⟩
  · exact ⟨{3,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{9,37,45},by decide,by decide⟩
  · exact ⟨{1,9,37,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,37,45},by decide,by decide⟩
  · exact ⟨{15,37,45},by decide,by decide⟩
  · exact ⟨{1,15,37,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,15,37,45},by decide,by decide⟩
  · exact ⟨{1,3,15,37,45},by decide,by decide⟩
  · exact ⟨{5,15,37,45},by decide,by decide⟩
  · exact ⟨{1,5,15,37,45},by decide,by decide⟩

private def start : Finset ℕ := insert 111 (insert 75 (insert 71 (insert 53 (insert 47 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=111) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=71) (by decide) ?_ (by decide)
  refine add_band (d:=53) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 37, 45, 47, 53, 71, 75, 111, 141, 159, 185, 213, 225, 235, 265, 333, 355, 423, 477, 555, 639, 705, 795, 925, 1065, 1175, 1325, 1665, 1739, 1775, 1961, 2115, 2385, 2491, 2627, 2775, 3195, 3337, 3525, 3763, 3975, 5217, 5325, 5883, 7473, 7881, 8325, 8695, 9805, 10011, 10575, 11289, 11925, 12455, 13135, 15651, 15975, 16685, 17649, 18815, 22419, 23643, 26085, 29415, 30033, 33867, 37365, 39405, 43475, 49025, 50055, 56445, 62275, 65675, 78255, 83425, 88245, 92167, 94075, 112095, 118215, 123469, 130425, 139231, 147075, 150165, 169335, 176861, 186825, 197025, 250275, 276501, 282225, 370407, 391275, 417693, 441225, 460835, 530583, 560475, 591075, 617345, 696155, 750825, 829503, 846675, 884305, 1111221, 1253079, 1382505, 1591749, 1852035, 2088465, 2304175, 2652915, 3086725, 3480775, 4147515, 4421525, 5556105, 6265395, 6543857, 6912525, 7958745, 9260175, 10442325, 13264575, 19631571, 20737575, 27780525, 31326975, 32719285, 39793725, 58894713, 98157855, 163596425, 294473565, 490789275]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1472367825 45 37 1385592111 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1472367825*(5^a*37^b*47^c*53^f*71^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 37 (1+b)*geo 47 (1+c)*geo 53 (1+f)*geo 71 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*37^(1+b)*47^(1+c)*53^(1+f)*71^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*37^(1+b)*47^(1+c)*53^(1+f)) (71^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 71).pow_left _,(by decide : Nat.Coprime 5 71).pow_left _⟩,(by decide : Nat.Coprime 37 71).pow_left _⟩,(by decide : Nat.Coprime 47 71).pow_left _⟩,(by decide : Nat.Coprime 53 71).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*37^(1+b)*47^(1+c)) (53^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 53).pow_left _,(by decide : Nat.Coprime 5 53).pow_left _⟩,(by decide : Nat.Coprime 37 53).pow_left _⟩,(by decide : Nat.Coprime 47 53).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*37^(1+b)) (47^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 5 47).pow_left _⟩,(by decide : Nat.Coprime 37 47).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (37^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 37).pow_left _,(by decide : Nat.Coprime 5 37).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 37), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 53), pp (by decide : Nat.Prime 71)]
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

private def wheel : ℕ := 35526931048976970374003283769438704464415964035889062271491664255270980656501235673506640685688257468223251750905441260023165173716592707597571046594736378875585406409629648685383853433096484251170380799596186891926911450667549111505270079406814315709450116075676191517234037216091886226870480689706283832347725636582199848636841292935213146403922415369054755368540496730971770
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 909, 99 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 99 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 909^4)
    (cert : scan E 99 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 909 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 99 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 36 99 2857959936 1472367825 wheel 655461518 1270204416 0 535 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan3 : scan 36 99 151524801792 78035494725 wheel 8312189974 67344356352 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan5 : scan 36 99 105819727104 54477609525 wheel 9074471414 47030989824 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan8 : scan 36 99 14381991936 7361839125 wheel 2401070518 6391996416 0 21 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 2 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 6, ∀ b : Fin 3, ∀ c : Fin 3, ∀ f : Fin 3, ∀ u : Fin 3, 
    D a b c f u*96059601 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 7 → opts a b c f u 7) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 11 → opts a b c f u 11) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 22 → opts a b c f u 22) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 36 → opts a b c f u 36) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 99 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 1472367825*((5^a*37^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1472367825*((5^a*37^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1472367825*((5^a*37^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1472367825*((5^a*37^b*47^c*53^f*71^u)*M) < 10^21 at total
  have hn : 1472367825*M < 10^21 := (Nat.mul_le_mul_left 1472367825
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*37^b*47^c*53^f*71^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 99 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1472367825 p0 := by
    rw [show 1472367825 = 3^2*5^2*37^1*47^1*53^1*71^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 71) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 99 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1472367825 p1 := by
    rw [show 1472367825 = 3^2*5^2*37^1*47^1*53^1*71^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 71) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 99 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1472367825 p2 := by
    rw [show 1472367825 = 3^2*5^2*37^1*47^1*53^1*71^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 71) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 99 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1472367825 p3 := by
    rw [show 1472367825 = 3^2*5^2*37^1*47^1*53^1*71^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 71) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1472367825 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 30790934 := by
    by_contra! h
    have top : 9801*30790935*30790935 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 30790935 ≤ p2^a2)) (by omega : 30790935 ≤ p3^a3))
    omega
  have mx : bounded 30790934 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 30790934) a0) (bound_pwr P1 (by omega : p1 ≤ 30790934) a1)) (bound_pwr P2 (by omega : p2 ≤ 30790934) a2))
  let U := (5^a*37^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*37^b*47^c*53^f*71^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 30790934 (p3^a3) ∨ 45*p3^a3+74 ≤ 1385592111*U := by
    right
    have us : 970299 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*37^b*47^c*53^f*71^u))
    have top : 970299*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 96059601 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*96059601 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*37^b*47^c*53^f*71^u ≤ 7070 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 37^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 71^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 37) h)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 71^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 37^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 53^f)) (by positivity : 0 < 71^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 37^b)) (by positivity : 0 < 47^c)) (Nat.pow_le_pow_right (by decide : 0 < 53) h)) (by positivity : 0 < 71^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 37^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (Nat.pow_le_pow_right (by decide : 0 < 71) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1472367825)).pow_left a,(cp.of_dvd_left (by decide : 37 ∣ 1472367825)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 1472367825)).pow_left c⟩),(cp.of_dvd_left (by decide : 53 ∣ 1472367825)).pow_left f⟩),(cp.of_dvd_left (by decide : 71 ∣ 1472367825)).pow_left u⟩)⟩
  have rel : 1472367825*((5^a*37^b*47^c*53^f*71^u)*M) = (58894713*(37^b*47^c*53^f*71^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (58894713*(37^b*47^c*53^f*71^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 37 5).pow_left _,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 53 5).pow_left _⟩,(by decide : Nat.Coprime 71 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1472367825)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 30790934) a) (bound_pwr (by decide : Nat.Prime 37) (by decide : 37 ≤ 30790934) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 30790934) c)) (bound_pwr (by decide : Nat.Prime 53) (by decide : 53 ≤ 30790934) f)) (bound_pwr (by decide : Nat.Prime 71) (by decide : 71 ≤ 30790934) u)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 99 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 5 := by
    by_contra! h
    have low : 99^6 ≤ 99^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 99^6 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 99 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 99 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 99 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 99 ≤ p3) a3))
    omega
  have divM : 8 ∣ sig M := by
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
      · by_cases h2 : a2 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3))))
        by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3))
        clear tw0 tw1 tw2 tw3
        omega
      by_cases h2 : a2 = 1
      · by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3))
        clear tw0 tw1 tw2 tw3
        omega
      clear tw0 tw1 tw2 tw3
      omega
    by_cases h1 : a1 = 1
    · by_cases h2 : a2 = 1
      · by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (tw3 h3))
        clear tw0 tw1 tw2 tw3
        omega
      clear tw0 tw1 tw2 tw3
      omega
    clear tw0 tw1 tw2 tw3
    omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 1472367825] at he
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
  have dv : Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ E := by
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 163596425*M+2 = 1270204416*V := by
      change 2*(1472367825*M)+36 = 22863679488*V at he
      linarith only [he]
    have rem : M % 1270204416 = 655461518 := by
      have h : 163596425*M+2 ≡ 0 [MOD 1270204416] := by
        change (163596425*M+2)%1270204416 = 0%1270204416
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 163596425*655461518+2 ≡ 0 [MOD 1270204416] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1270204416 163596425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1472367825*M < 10^21 at total
    change 2*(1472367825*M)+36 = 2857959936*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 11615346175*M+2 = 90202155264*V := by
      change 2*(104538115575*M)+36 = 1623638794752*V at he
      linarith only [he]
    have rem : M % 90202155264 = 50044899586 := by
      have h : 11615346175*M+2 ≡ 0 [MOD 90202155264] := by
        change (11615346175*M+2)%90202155264 = 0%90202155264
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11615346175*50044899586+2 ≡ 0 [MOD 90202155264] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 90202155264 11615346175 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 104538115575*M < 10^21 at total
    have lower : 50044899586 ≤ M := rem ▸ Nat.mod_le M 90202155264
    exact (not_lt_of_ge (by decide : 10^21 ≤ 104538115575*50044899586)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 824689578425*M+2 = 6404370665472*V := by
      change 2*(7422206205825*M)+36 = 115278671978496*V at he
      linarith only [he]
    have rem : M % 6404370665472 = 1142150252270 := by
      have h : 824689578425*M+2 ≡ 0 [MOD 6404370665472] := by
        change (824689578425*M+2)%6404370665472 = 0%6404370665472
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 824689578425*1142150252270+2 ≡ 0 [MOD 6404370665472] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6404370665472 824689578425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7422206205825*M < 10^21 at total
    have lower : 1142150252270 ≤ M := rem ▸ Nat.mod_le M 6404370665472
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7422206205825*1142150252270)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8670610525*M+2 = 67344356352*V := by
      change 2*(78035494725*M)+36 = 1212198414336*V at he
      linarith only [he]
    have rem : M % 67344356352 = 8312189974 := by
      have h : 8670610525*M+2 ≡ 0 [MOD 67344356352] := by
        change (8670610525*M+2)%67344356352 = 0%67344356352
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8670610525*8312189974+2 ≡ 0 [MOD 67344356352] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 67344356352 8670610525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 78035494725*M < 10^21 at total
    change 2*(78035494725*M)+36 = 151524801792*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan3
  · have eq : 1846840041825*M+6 = 14347153917824*V := by
      change 2*(5540520125475*M)+36 = 86082923506944*V at he
      linarith only [he]
    have rem : M % 14347153917824 = 11454348725306 := by
      have h : 1846840041825*M+6 ≡ 0 [MOD 14347153917824] := by
        change (1846840041825*M+6)%14347153917824 = 0%14347153917824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1846840041825*11454348725306+6 ≡ 0 [MOD 14347153917824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 14347153917824 1846840041825 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5540520125475*M < 10^21 at total
    have lower : 11454348725306 ≤ M := rem ▸ Nat.mod_le M 14347153917824
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5540520125475*11454348725306)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 6053067725*M+2 = 47030989824*V := by
      change 2*(54477609525*M)+36 = 846557816832*V at he
      linarith only [he]
    have rem : M % 47030989824 = 9074471414 := by
      have h : 6053067725*M+2 ≡ 0 [MOD 47030989824] := by
        change (6053067725*M+2)%47030989824 = 0%47030989824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6053067725*9074471414+2 ≡ 0 [MOD 47030989824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 47030989824 6053067725 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 54477609525*M < 10^21 at total
    change 2*(54477609525*M)+36 = 105819727104*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan5
  · have eq : 429767808475*M+2 = 3339853485696*V := by
      change 2*(3867910276275*M)+36 = 60117362742528*V at he
      linarith only [he]
    have rem : M % 3339853485696 = 869051106778 := by
      have h : 429767808475*M+2 ≡ 0 [MOD 3339853485696] := by
        change (429767808475*M+2)%3339853485696 = 0%3339853485696
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 429767808475*869051106778+2 ≡ 0 [MOD 3339853485696] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3339853485696 429767808475 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3867910276275*M < 10^21 at total
    have lower : 869051106778 ≤ M := rem ▸ Nat.mod_le M 3339853485696
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3867910276275*869051106778)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 320812589425*M+2 = 2493513404928*V := by
      change 2*(2887313304825*M)+36 = 44883241288704*V at he
      linarith only [he]
    have rem : M % 2493513404928 = 348154528990 := by
      have h : 320812589425*M+2 ≡ 0 [MOD 2493513404928] := by
        change (320812589425*M+2)%2493513404928 = 0%2493513404928
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 320812589425*348154528990+2 ≡ 0 [MOD 2493513404928] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2493513404928 320812589425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2887313304825*M < 10^21 at total
    have lower : 348154528990 ≤ M := rem ▸ Nat.mod_le M 2493513404928
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2887313304825*348154528990)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 817982125*M+2 = 6391996416*V := by
      change 2*(7361839125*M)+36 = 115055935488*V at he
      linarith only [he]
    have rem : M % 6391996416 = 2401070518 := by
      have h : 817982125*M+2 ≡ 0 [MOD 6391996416] := by
        change (817982125*M+2)%6391996416 = 0%6391996416
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 817982125*2401070518+2 ≡ 0 [MOD 6391996416] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6391996416 817982125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7361839125*M < 10^21 at total
    change 2*(7361839125*M)+36 = 14381991936*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan8
  · have eq : 58076730875*M+2 = 453920523264*V := by
      change 2*(522690577875*M)+36 = 8170569418752*V at he
      linarith only [he]
    have rem : M % 453920523264 = 173536758170 := by
      have h : 58076730875*M+2 ≡ 0 [MOD 453920523264] := by
        change (58076730875*M+2)%453920523264 = 0%453920523264
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 58076730875*173536758170+2 ≡ 0 [MOD 453920523264] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 453920523264 58076730875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 522690577875*M < 10^21 at total
    have lower : 173536758170 ≤ M := rem ▸ Nat.mod_le M 453920523264
    exact (not_lt_of_ge (by decide : 10^21 ≤ 522690577875*173536758170)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 43353052625*M+2 = 338894180352*V := by
      change 2*(390177473625*M)+36 = 6100095246336*V at he
      linarith only [he]
    have rem : M % 338894180352 = 76827429278 := by
      have h : 43353052625*M+2 ≡ 0 [MOD 338894180352] := by
        change (43353052625*M+2)%338894180352 = 0%338894180352
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 43353052625*76827429278+2 ≡ 0 [MOD 338894180352] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 338894180352 43353052625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 390177473625*M < 10^21 at total
    have lower : 76827429278 ≤ M := rem ▸ Nat.mod_le M 338894180352
    exact (not_lt_of_ge (by decide : 10^21 ≤ 390177473625*76827429278)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 30265338625*M+2 = 236672077824*V := by
      change 2*(272388047625*M)+36 = 4260097400832*V at he
      linarith only [he]
    have rem : M % 236672077824 = 28819785214 := by
      have h : 30265338625*M+2 ≡ 0 [MOD 236672077824] := by
        change (30265338625*M+2)%236672077824 = 0%236672077824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 30265338625*28819785214+2 ≡ 0 [MOD 236672077824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 236672077824 30265338625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 272388047625*M < 10^21 at total
    have lower : 28819785214 ≤ M := rem ▸ Nat.mod_le M 236672077824
    exact (not_lt_of_ge (by decide : 10^21 ≤ 272388047625*28819785214)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 20449553125*M+2 = 160045756416*V := by
      change 2*(184045978125*M)+36 = 2880823615488*V at he
      linarith only [he]
    have rem : M % 160045756416 = 117138414118 := by
      have h : 20449553125*M+2 ≡ 0 [MOD 160045756416] := by
        change (20449553125*M+2)%160045756416 = 0%160045756416
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 20449553125*117138414118+2 ≡ 0 [MOD 160045756416] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 160045756416 20449553125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 184045978125*M < 10^21 at total
    have lower : 117138414118 ≤ M := rem ▸ Nat.mod_le M 160045756416
    exact (not_lt_of_ge (by decide : 10^21 ≤ 184045978125*117138414118)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1083826315625*M+2 = 8485388900352*V := by
      change 2*(9754436840625*M)+36 = 152737000206336*V at he
      linarith only [he]
    have rem : M % 8485388900352 = 4101607176782 := by
      have h : 1083826315625*M+2 ≡ 0 [MOD 8485388900352] := by
        change (1083826315625*M+2)%8485388900352 = 0%8485388900352
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1083826315625*4101607176782+2 ≡ 0 [MOD 8485388900352] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 8485388900352 1083826315625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9754436840625*M < 10^21 at total
    have lower : 4101607176782 ≤ M := rem ▸ Nat.mod_le M 8485388900352
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9754436840625*4101607176782)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 756633465625*M+2 = 5925904717824*V := by
      change 2*(6809701190625*M)+36 = 106666284920832*V at he
      linarith only [he]
    have rem : M % 5925904717824 = 5395091500462 := by
      have h : 756633465625*M+2 ≡ 0 [MOD 5925904717824] := by
        change (756633465625*M+2)%5925904717824 = 0%5925904717824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 756633465625*5395091500462+2 ≡ 0 [MOD 5925904717824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5925904717824 756633465625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6809701190625*M < 10^21 at total
    have lower : 5395091500462 ≤ M := rem ▸ Nat.mod_le M 5925904717824
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6809701190625*5395091500462)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 102247765625*M+2 = 800269756416*V := by
      change 2*(920229890625*M)+36 = 14404855615488*V at he
      linarith only [he]
    have rem : M % 800269756416 = 134156728430 := by
      have h : 102247765625*M+2 ≡ 0 [MOD 800269756416] := by
        change (102247765625*M+2)%800269756416 = 0%800269756416
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 102247765625*134156728430+2 ≡ 0 [MOD 800269756416] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 800269756416 102247765625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 920229890625*M < 10^21 at total
    have lower : 134156728430 ≤ M := rem ▸ Nat.mod_le M 800269756416
    exact (not_lt_of_ge (by decide : 10^21 ≤ 920229890625*134156728430)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 511238828125*M+2 = 4001389756416*V := by
      change 2*(4601149453125*M)+36 = 72025015615488*V at he
      linarith only [he]
    have rem : M % 4001389756416 = 1617455069206 := by
      have h : 511238828125*M+2 ≡ 0 [MOD 4001389756416] := by
        change (511238828125*M+2)%4001389756416 = 0%4001389756416
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 511238828125*1617455069206+2 ≡ 0 [MOD 4001389756416] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4001389756416 511238828125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4601149453125*M < 10^21 at total
    have lower : 1617455069206 ≤ M := rem ▸ Nat.mod_le M 4001389756416
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4601149453125*1617455069206)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have en : n = 1472367825*((5^a*37^b*47^c*53^f*71^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
