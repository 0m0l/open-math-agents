import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1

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

private def start : Finset ℕ := insert 123 (insert 75 (insert 67 (insert 53 (insert 47 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=123) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=67) (by decide) ?_ (by decide)
  refine add_band (d:=53) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 47, 53, 67, 75, 123, 141, 159, 201, 205, 225, 235, 265, 335, 369, 423, 477, 603, 615, 705, 795, 1005, 1025, 1175, 1325, 1675, 1845, 1927, 2115, 2173, 2385, 2491, 2747, 3015, 3075, 3149, 3525, 3551, 3975, 5025, 5781, 6519, 7473, 8241, 9225, 9447, 9635, 10575, 10653, 10865, 11925, 12455, 13735, 15075, 15745, 17343, 17755, 19557, 22419, 24723, 28341, 28905, 31959, 32595, 37365, 41205, 47235, 48175, 53265, 54325, 62275, 68675, 78725, 86715, 88775, 97785, 102131, 112095, 123615, 129109, 141705, 144525, 145591, 159795, 162975, 166897, 186825, 206025, 236175, 266325, 306393, 387327, 433575, 436773, 488925, 500691, 510655, 560475, 618075, 645545, 708525, 727955, 798975, 834485, 919179, 1161981, 1310319, 1502073, 1531965, 1936635, 2183865, 2503455, 2553275, 3227725, 3639775, 4172425, 4595895, 5809905, 6551595, 6842777, 7510365, 7659825, 9683175, 10919325, 12517275, 20528331, 22979475, 29049525, 32757975, 34213885, 37551825, 61584993, 102641655, 171069425, 307924965, 513208275]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1539624825 45 37 1443684231 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1539624825*(5^a*41^b*47^c*53^f*67^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 41 (1+b)*geo 47 (1+c)*geo 53 (1+f)*geo 67 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*41^(1+b)*47^(1+c)*53^(1+f)*67^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*47^(1+c)*53^(1+f)) (67^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 67).pow_left _,(by decide : Nat.Coprime 5 67).pow_left _⟩,(by decide : Nat.Coprime 41 67).pow_left _⟩,(by decide : Nat.Coprime 47 67).pow_left _⟩,(by decide : Nat.Coprime 53 67).pow_left _⟩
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
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 53), pp (by decide : Nat.Prime 67)]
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

private def wheel : ℕ := 39169714497218269431095130947561967435960269058312086297124216378468556401875673289422977602743393018989252206069946262429068548750377847406362785661230847712883579282943383335594105218408472162260618301649599660338380871739304422828302182366939708610198584427426892521757483148943645233594796791296895074253280745956118906986594589785240514227036841641736224221103083496110
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 899, 85 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 85 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 899^4)
    (cert : scan E 85 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 899 := by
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
private lemma scan0 : scan 36 85 2983309056 1539624825 wheel 366036446 662957568 0 980 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan7 : scan 36 85 122386702464 63124617825 wheel 5711055790 27197044992 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan12 : scan 36 85 15012781056 7698124125 wheel 21881542 3336173568 0 39 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan20 : scan 36 85 75160141056 38490620625 wheel 9675002510 16702253568 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan25 : scan 36 85 375896941056 192453103125 wheel 416613814 83532653568 0 1 = true := by decide +kernel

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
    (total : 1539624825*((5^a*41^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1539624825*((5^a*41^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1539624825*((5^a*41^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1539624825*((5^a*41^b*47^c*53^f*67^u)*M) < 10^21 at total
  have hn : 1539624825*M < 10^21 := (Nat.mul_le_mul_left 1539624825
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*47^c*53^f*67^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 85 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1539624825 p0 := by
    rw [show 1539624825 = 3^2*5^2*41^1*47^1*53^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 85 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1539624825 p1 := by
    rw [show 1539624825 = 3^2*5^2*41^1*47^1*53^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 85 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1539624825 p2 := by
    rw [show 1539624825 = 3^2*5^2*41^1*47^1*53^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 85 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1539624825 p3 := by
    rw [show 1539624825 = 3^2*5^2*41^1*47^1*53^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1539624825 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 32081870 := by
    by_contra! h
    have top : 7225*32081871*32081871 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 32081871 ≤ p2^a2)) (by omega : 32081871 ≤ p3^a3))
    omega
  have mx : bounded 32081870 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 32081870) a0) (bound_pwr P1 (by omega : p1 ≤ 32081870) a1)) (bound_pwr P2 (by omega : p2 ≤ 32081870) a2))
  let U := (5^a*41^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*41^b*47^c*53^f*67^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 32081870 (p3^a3) ∨ 45*p3^a3+74 ≤ 1443684231*U := by
    right
    have us : 614125 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*41^b*47^c*53^f*67^u))
    have top : 614125*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 52200625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*52200625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*47^c*53^f*67^u ≤ 12442 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 67^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 67^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 53^f)) (by positivity : 0 < 67^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (Nat.pow_le_pow_right (by decide : 0 < 53) h)) (by positivity : 0 < 67^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (Nat.pow_le_pow_right (by decide : 0 < 67) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1539624825)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 1539624825)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 1539624825)).pow_left c⟩),(cp.of_dvd_left (by decide : 53 ∣ 1539624825)).pow_left f⟩),(cp.of_dvd_left (by decide : 67 ∣ 1539624825)).pow_left u⟩)⟩
  have rel : 1539624825*((5^a*41^b*47^c*53^f*67^u)*M) = (61584993*(41^b*47^c*53^f*67^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (61584993*(41^b*47^c*53^f*67^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 41 5).pow_left _,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 53 5).pow_left _⟩,(by decide : Nat.Coprime 67 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1539624825)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 32081870) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 32081870) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 32081870) c)) (bound_pwr (by decide : Nat.Prime 53) (by decide : 53 ≤ 32081870) f)) (bound_pwr (by decide : Nat.Prime 67) (by decide : 67 ≤ 32081870) u)) mx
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
  rw [mul_assoc,← rel,← mul_assoc 1539624825] at he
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
  · have eq : 171069425*M+2 = 662957568*V := by
      change 2*(1539624825*M)+36 = 11933236224*V at he
      linarith only [he]
    have rem : M % 662957568 = 366036446 := by
      have h : 171069425*M+2 ≡ 0 [MOD 662957568] := by
        change (171069425*M+2)%662957568 = 0%662957568
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 171069425*366036446+2 ≡ 0 [MOD 662957568] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 662957568 171069425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1539624825*M < 10^21 at total
    change 2*(1539624825*M)+36 = 2983309056*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 11461651475*M+2 = 44427906432*V := by
      change 2*(103154863275*M)+36 = 799702315776*V at he
      linarith only [he]
    have rem : M % 44427906432 = 16798690634 := by
      have h : 11461651475*M+2 ≡ 0 [MOD 44427906432] := by
        change (11461651475*M+2)%44427906432 = 0%44427906432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11461651475*16798690634+2 ≡ 0 [MOD 44427906432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 44427906432 11461651475 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 103154863275*M < 10^21 at total
    have lower : 16798690634 ≤ M := rem ▸ Nat.mod_le M 44427906432
    exact (not_lt_of_ge (by decide : 10^21 ≤ 103154863275*16798690634)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9066679525*M+2 = 35149028096*V := by
      change 2*(81600115725*M)+36 = 632682505728*V at he
      linarith only [he]
    have rem : M % 35149028096 = 22295437862 := by
      have h : 9066679525*M+2 ≡ 0 [MOD 35149028096] := by
        change (9066679525*M+2)%35149028096 = 0%35149028096
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9066679525*22295437862+2 ≡ 0 [MOD 35149028096] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 35149028096 9066679525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 81600115725*M < 10^21 at total
    have lower : 22295437862 ≤ M := rem ▸ Nat.mod_le M 35149028096
    exact (not_lt_of_ge (by decide : 10^21 ≤ 81600115725*22295437862)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 607467528175*M+2 = 2355501779904*V := by
      change 2*(5467207753575*M)+36 = 42399032038272*V at he
      linarith only [he]
    have rem : M % 2355501779904 = 2258642393122 := by
      have h : 607467528175*M+2 ≡ 0 [MOD 2355501779904] := by
        change (607467528175*M+2)%2355501779904 = 0%2355501779904
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 607467528175*2258642393122+2 ≡ 0 [MOD 2355501779904] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2355501779904 607467528175 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5467207753575*M < 10^21 at total
    have lower : 2258642393122 ≤ M := rem ▸ Nat.mod_le M 2355501779904
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5467207753575*2258642393122)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8040262975*M+2 = 31172817312*V := by
      change 2*(72362366775*M)+36 = 561110711616*V at he
      linarith only [he]
    have rem : M % 31172817312 = 19966454722 := by
      have h : 8040262975*M+2 ≡ 0 [MOD 31172817312] := by
        change (8040262975*M+2)%31172817312 = 0%31172817312
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8040262975*19966454722+2 ≡ 0 [MOD 31172817312] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 31172817312 8040262975 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 72362366775*M < 10^21 at total
    have lower : 19966454722 ≤ M := rem ▸ Nat.mod_le M 31172817312
    exact (not_lt_of_ge (by decide : 10^21 ≤ 72362366775*19966454722)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 538697619325*M+2 = 2089037183688*V := by
      change 2*(4848278573925*M)+36 = 37602669306384*V at he
      linarith only [he]
    have rem : M % 2089037183688 = 210050835478 := by
      have h : 538697619325*M+2 ≡ 0 [MOD 2089037183688] := by
        change (538697619325*M+2)%2089037183688 = 0%2089037183688
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 538697619325*210050835478+2 ≡ 0 [MOD 2089037183688] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2089037183688 538697619325 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4848278573925*M < 10^21 at total
    have lower : 210050835478 ≤ M := rem ▸ Nat.mod_le M 2089037183688
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4848278573925*210050835478)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1278401813025*M+6 = 4958209775792*V := by
      change 2*(3835205439075*M)+36 = 29749258654752*V at he
      linarith only [he]
    have rem : M % 4958209775792 = 545704973066 := by
      have h : 1278401813025*M+6 ≡ 0 [MOD 4958209775792] := by
        change (1278401813025*M+6)%4958209775792 = 0%4958209775792
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1278401813025*545704973066+6 ≡ 0 [MOD 4958209775792] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4958209775792 1278401813025 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3835205439075*M < 10^21 at total
    have lower : 545704973066 ≤ M := rem ▸ Nat.mod_le M 4958209775792
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3835205439075*545704973066)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7013846425*M+2 = 27197044992*V := by
      change 2*(63124617825*M)+36 = 489546809856*V at he
      linarith only [he]
    have rem : M % 27197044992 = 5711055790 := by
      have h : 7013846425*M+2 ≡ 0 [MOD 27197044992] := by
        change (7013846425*M+2)%27197044992 = 0%27197044992
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7013846425*5711055790+2 ≡ 0 [MOD 27197044992] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 27197044992 7013846425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 63124617825*M < 10^21 at total
    change 2*(63124617825*M)+36 = 122386702464*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan7
  · have eq : 469927710475*M+2 = 1822601971008*V := by
      change 2*(4229349394275*M)+36 = 32806835478144*V at he
      linarith only [he]
    have rem : M % 1822601971008 = 1785885239098 := by
      have h : 469927710475*M+2 ≡ 0 [MOD 1822601971008] := by
        change (469927710475*M+2)%1822601971008 = 0%1822601971008
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 469927710475*1785885239098+2 ≡ 0 [MOD 1822601971008] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1822601971008 469927710475 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4229349394275*M < 10^21 at total
    have lower : 1785885239098 ≤ M := rem ▸ Nat.mod_le M 1822601971008
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4229349394275*1785885239098)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1115201581575*M+6 = 4325841100672*V := by
      change 2*(3345604744725*M)+36 = 25955046604032*V at he
      linarith only [he]
    have rem : M % 4325841100672 = 190373036982 := by
      have h : 1115201581575*M+6 ≡ 0 [MOD 4325841100672] := by
        change (1115201581575*M+6)%4325841100672 = 0%4325841100672
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1115201581575*190373036982+6 ≡ 0 [MOD 4325841100672] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4325841100672 1115201581575 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3345604744725*M < 10^21 at total
    have lower : 190373036982 ≤ M := rem ▸ Nat.mod_le M 4325841100672
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3345604744725*190373036982)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 329650781975*M+2 = 1278827719728*V := by
      change 2*(2966857037775*M)+36 = 23018898955104*V at he
      linarith only [he]
    have rem : M % 1278827719728 = 1242276620354 := by
      have h : 329650781975*M+2 ≡ 0 [MOD 1278827719728] := by
        change (329650781975*M+2)%1278827719728 = 0%1278827719728
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 329650781975*1242276620354+2 ≡ 0 [MOD 1278827719728] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1278827719728 329650781975 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2966857037775*M < 10^21 at total
    have lower : 1242276620354 ≤ M := rem ▸ Nat.mod_le M 1278827719728
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2966857037775*1242276620354)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 287567703425*M+2 = 1115094629376*V := by
      change 2*(2588109330825*M)+36 = 20071703328768*V at he
      linarith only [he]
    have rem : M % 1115094629376 = 221852401406 := by
      have h : 287567703425*M+2 ≡ 0 [MOD 1115094629376] := by
        change (287567703425*M+2)%1115094629376 = 0%1115094629376
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 287567703425*221852401406+2 ≡ 0 [MOD 1115094629376] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1115094629376 287567703425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2588109330825*M < 10^21 at total
    have lower : 221852401406 ≤ M := rem ▸ Nat.mod_le M 1115094629376
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2588109330825*221852401406)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 855347125*M+2 = 3336173568*V := by
      change 2*(7698124125*M)+36 = 60051124224*V at he
      linarith only [he]
    have rem : M % 3336173568 = 21881542 := by
      have h : 855347125*M+2 ≡ 0 [MOD 3336173568] := by
        change (855347125*M+2)%3336173568 = 0%3336173568
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 855347125*21881542+2 ≡ 0 [MOD 3336173568] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3336173568 855347125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7698124125*M < 10^21 at total
    change 2*(7698124125*M)+36 = 15012781056*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan12
  · have eq : 57308257375*M+2 = 223572690432*V := by
      change 2*(515774316375*M)+36 = 4024308427776*V at he
      linarith only [he]
    have rem : M % 223572690432 = 144669143746 := by
      have h : 57308257375*M+2 ≡ 0 [MOD 223572690432] := by
        change (57308257375*M+2)%223572690432 = 0%223572690432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 57308257375*144669143746+2 ≡ 0 [MOD 223572690432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 223572690432 57308257375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 515774316375*M < 10^21 at total
    have lower : 144669143746 ≤ M := rem ▸ Nat.mod_le M 223572690432
    exact (not_lt_of_ge (by decide : 10^21 ≤ 515774316375*144669143746)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 45333397625*M+2 = 176878980096*V := by
      change 2*(408000578625*M)+36 = 3183821641728*V at he
      linarith only [he]
    have rem : M % 176878980096 = 10808589422 := by
      have h : 45333397625*M+2 ≡ 0 [MOD 176878980096] := by
        change (45333397625*M+2)%176878980096 = 0%176878980096
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 45333397625*10808589422+2 ≡ 0 [MOD 176878980096] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 176878980096 45333397625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 408000578625*M < 10^21 at total
    have lower : 10808589422 ≤ M := rem ▸ Nat.mod_le M 176878980096
    exact (not_lt_of_ge (by decide : 10^21 ≤ 408000578625*10808589422)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 40201314875*M+2 = 156869661312*V := by
      change 2*(361811833875*M)+36 = 2823653903616*V at he
      linarith only [he]
    have rem : M % 156869661312 = 10831199258 := by
      have h : 40201314875*M+2 ≡ 0 [MOD 156869661312] := by
        change (40201314875*M+2)%156869661312 = 0%156869661312
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 40201314875*10831199258+2 ≡ 0 [MOD 156869661312] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 156869661312 40201314875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 361811833875*M < 10^21 at total
    have lower : 10831199258 ≤ M := rem ▸ Nat.mod_le M 156869661312
    exact (not_lt_of_ge (by decide : 10^21 ≤ 361811833875*10831199258)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 35069232125*M+2 = 136862548992*V := by
      change 2*(315623089125*M)+36 = 2463525881856*V at he
      linarith only [he]
    have rem : M % 136862548992 = 30093904214 := by
      have h : 35069232125*M+2 ≡ 0 [MOD 136862548992] := by
        change (35069232125*M+2)%136862548992 = 0%136862548992
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 35069232125*30093904214+2 ≡ 0 [MOD 136862548992] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 136862548992 35069232125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 315623089125*M < 10^21 at total
    have lower : 30093904214 ≤ M := rem ▸ Nat.mod_le M 136862548992
    exact (not_lt_of_ge (by decide : 10^21 ≤ 315623089125*30093904214)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1858669302625*M+2 = 7256249588224*V := by
      change 2*(16728023723625*M)+36 = 130612492588032*V at he
      linarith only [he]
    have rem : M % 7256249588224 = 707882261694 := by
      have h : 1858669302625*M+2 ≡ 0 [MOD 7256249588224] := by
        change (1858669302625*M+2)%7256249588224 = 0%7256249588224
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1858669302625*707882261694+2 ≡ 0 [MOD 7256249588224] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7256249588224 1858669302625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 16728023723625*M < 10^21 at total
    have lower : 707882261694 ≤ M := rem ▸ Nat.mod_le M 7256249588224
    exact (not_lt_of_ge (by decide : 10^21 ≤ 16728023723625*707882261694)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1648253909875*M+2 = 6435391105728*V := by
      change 2*(14834285188875*M)+36 = 115837039903104*V at he
      linarith only [he]
    have rem : M % 6435391105728 = 6081559826314 := by
      have h : 1648253909875*M+2 ≡ 0 [MOD 6435391105728] := by
        change (1648253909875*M+2)%6435391105728 = 0%6435391105728
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1648253909875*6081559826314+2 ≡ 0 [MOD 6435391105728] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6435391105728 1648253909875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14834285188875*M < 10^21 at total
    have lower : 6081559826314 ≤ M := rem ▸ Nat.mod_le M 6435391105728
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14834285188875*6081559826314)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1437838517125*M+2 = 5611443941376*V := by
      change 2*(12940546654125*M)+36 = 101005990944768*V at he
      linarith only [he]
    have rem : M % 5611443941376 = 5073087550822 := by
      have h : 1437838517125*M+2 ≡ 0 [MOD 5611443941376] := by
        change (1437838517125*M+2)%5611443941376 = 0%5611443941376
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1437838517125*5073087550822+2 ≡ 0 [MOD 5611443941376] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5611443941376 1437838517125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 12940546654125*M < 10^21 at total
    have lower : 5073087550822 ≤ M := rem ▸ Nat.mod_le M 5611443941376
    exact (not_lt_of_ge (by decide : 10^21 ≤ 12940546654125*5073087550822)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4276735625*M+2 = 16702253568*V := by
      change 2*(38490620625*M)+36 = 300640564224*V at he
      linarith only [he]
    have rem : M % 16702253568 = 9675002510 := by
      have h : 4276735625*M+2 ≡ 0 [MOD 16702253568] := by
        change (4276735625*M+2)%16702253568 = 0%16702253568
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4276735625*9675002510+2 ≡ 0 [MOD 16702253568] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16702253568 4276735625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 38490620625*M < 10^21 at total
    change 2*(38490620625*M)+36 = 75160141056*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan20
  · have eq : 286541286875*M+2 = 1119296610432*V := by
      change 2*(2578871581875*M)+36 = 20147338987776*V at he
      linarith only [he]
    have rem : M % 1119296610432 = 879369947354 := by
      have h : 286541286875*M+2 ≡ 0 [MOD 1119296610432] := by
        change (286541286875*M+2)%1119296610432 = 0%1119296610432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 286541286875*879369947354+2 ≡ 0 [MOD 1119296610432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1119296610432 286541286875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2578871581875*M < 10^21 at total
    have lower : 879369947354 ≤ M := rem ▸ Nat.mod_le M 1119296610432
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2578871581875*879369947354)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 226666988125*M+2 = 885528740096*V := by
      change 2*(2040002893125*M)+36 = 15939517321728*V at he
      linarith only [he]
    have rem : M % 885528740096 = 3975861270 := by
      have h : 226666988125*M+2 ≡ 0 [MOD 885528740096] := by
        change (226666988125*M+2)%885528740096 = 0%885528740096
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 226666988125*3975861270+2 ≡ 0 [MOD 885528740096] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 885528740096 226666988125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2040002893125*M < 10^21 at total
    have lower : 3975861270 ≤ M := rem ▸ Nat.mod_le M 885528740096
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2040002893125*3975861270)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 201006574375*M+2 = 785353881312*V := by
      change 2*(1809059169375*M)+36 = 14136369863616*V at he
      linarith only [he]
    have rem : M % 785353881312 = 323145700690 := by
      have h : 201006574375*M+2 ≡ 0 [MOD 785353881312] := by
        change (201006574375*M+2)%785353881312 = 0%785353881312
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 201006574375*323145700690+2 ≡ 0 [MOD 785353881312] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 785353881312 201006574375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1809059169375*M < 10^21 at total
    have lower : 323145700690 ≤ M := rem ▸ Nat.mod_le M 785353881312
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1809059169375*323145700690)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 175346160625*M+2 = 685190068992*V := by
      change 2*(1578115445625*M)+36 = 12333421241856*V at he
      linarith only [he]
    have rem : M % 685190068992 = 325891122910 := by
      have h : 175346160625*M+2 ≡ 0 [MOD 685190068992] := by
        change (175346160625*M+2)%685190068992 = 0%685190068992
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 175346160625*325891122910+2 ≡ 0 [MOD 685190068992] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 685190068992 175346160625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1578115445625*M < 10^21 at total
    have lower : 325891122910 ≤ M := rem ▸ Nat.mod_le M 685190068992
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1578115445625*325891122910)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 21383678125*M+2 = 83532653568*V := by
      change 2*(192453103125*M)+36 = 1503587764224*V at he
      linarith only [he]
    have rem : M % 83532653568 = 416613814 := by
      have h : 21383678125*M+2 ≡ 0 [MOD 83532653568] := by
        change (21383678125*M+2)%83532653568 = 0%83532653568
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 21383678125*416613814+2 ≡ 0 [MOD 83532653568] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 83532653568 21383678125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 192453103125*M < 10^21 at total
    change 2*(192453103125*M)+36 = 375896941056*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan25
  · have eq : 1432706434375*M+2 = 5597916210432*V := by
      change 2*(12894357909375*M)+36 = 100762491787776*V at he
      linarith only [he]
    have rem : M % 5597916210432 = 537889768978 := by
      have h : 1432706434375*M+2 ≡ 0 [MOD 5597916210432] := by
        change (1432706434375*M+2)%5597916210432 = 0%5597916210432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1432706434375*537889768978+2 ≡ 0 [MOD 5597916210432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5597916210432 1432706434375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 12894357909375*M < 10^21 at total
    have lower : 537889768978 ≤ M := rem ▸ Nat.mod_le M 5597916210432
    exact (not_lt_of_ge (by decide : 10^21 ≤ 12894357909375*537889768978)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1133334940625*M+2 = 4428777540096*V := by
      change 2*(10200014465625*M)+36 = 79717995721728*V at he
      linarith only [he]
    have rem : M % 4428777540096 = 3930683281310 := by
      have h : 1133334940625*M+2 ≡ 0 [MOD 4428777540096] := by
        change (1133334940625*M+2)%4428777540096 = 0%4428777540096
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1133334940625*3930683281310+2 ≡ 0 [MOD 4428777540096] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4428777540096 1133334940625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10200014465625*M < 10^21 at total
    have lower : 3930683281310 ≤ M := rem ▸ Nat.mod_le M 4428777540096
    exact (not_lt_of_ge (by decide : 10^21 ≤ 10200014465625*3930683281310)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1005032871875*M+2 = 3927774981312*V := by
      change 2*(9045295846875*M)+36 = 70699949663616*V at he
      linarith only [he]
    have rem : M % 3927774981312 = 2978784771434 := by
      have h : 1005032871875*M+2 ≡ 0 [MOD 3927774981312] := by
        change (1005032871875*M+2)%3927774981312 = 0%3927774981312
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1005032871875*2978784771434+2 ≡ 0 [MOD 3927774981312] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3927774981312 1005032871875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9045295846875*M < 10^21 at total
    have lower : 2978784771434 ≤ M := rem ▸ Nat.mod_le M 3927774981312
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9045295846875*2978784771434)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 876730803125*M+2 = 3426827668992*V := by
      change 2*(7890577228125*M)+36 = 61682898041856*V at he
      linarith only [he]
    have rem : M % 3426827668992 = 1687350359750 := by
      have h : 876730803125*M+2 ≡ 0 [MOD 3426827668992] := by
        change (876730803125*M+2)%3426827668992 = 0%3426827668992
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 876730803125*1687350359750+2 ≡ 0 [MOD 3426827668992] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3426827668992 876730803125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7890577228125*M < 10^21 at total
    have lower : 1687350359750 ≤ M := rem ▸ Nat.mod_le M 3426827668992
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7890577228125*1687350359750)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 106918390625*M+2 = 417684653568*V := by
      change 2*(962265515625*M)+36 = 7518323764224*V at he
      linarith only [he]
    have rem : M % 417684653568 = 208795196606 := by
      have h : 106918390625*M+2 ≡ 0 [MOD 417684653568] := by
        change (106918390625*M+2)%417684653568 = 0%417684653568
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 106918390625*208795196606+2 ≡ 0 [MOD 417684653568] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 417684653568 106918390625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 962265515625*M < 10^21 at total
    have lower : 208795196606 ≤ M := rem ▸ Nat.mod_le M 417684653568
    exact (not_lt_of_ge (by decide : 10^21 ≤ 962265515625*208795196606)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 534591953125*M+2 = 2088444653568*V := by
      change 2*(4811327578125*M)+36 = 37592003764224*V at he
      linarith only [he]
    have rem : M % 2088444653568 = 1464478811686 := by
      have h : 534591953125*M+2 ≡ 0 [MOD 2088444653568] := by
        change (534591953125*M+2)%2088444653568 = 0%2088444653568
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 534591953125*1464478811686+2 ≡ 0 [MOD 2088444653568] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2088444653568 534591953125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4811327578125*M < 10^21 at total
    have lower : 1464478811686 ≤ M := rem ▸ Nat.mod_le M 2088444653568
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4811327578125*1464478811686)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have en : n = 1539624825*((5^a*41^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
