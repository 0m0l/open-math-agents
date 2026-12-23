import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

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

private def start : Finset ℕ := insert 123 (insert 75 (insert 67 (insert 61 (insert 53 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=123) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=67) (by decide) ?_ (by decide)
  refine add_band (d:=61) (by decide) ?_ (by decide)
  refine add_band (d:=53) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 53, 61, 67, 75, 123, 159, 183, 201, 205, 225, 265, 305, 335, 369, 477, 549, 603, 615, 795, 915, 1005, 1025, 1325, 1525, 1675, 1845, 2173, 2385, 2501, 2745, 2747, 3015, 3075, 3233, 3551, 3975, 4087, 4575, 5025, 6519, 7503, 8241, 9225, 9699, 10653, 10865, 11925, 12261, 12505, 13725, 13735, 15075, 16165, 17755, 19557, 20435, 22509, 24723, 29097, 31959, 32595, 36783, 37515, 41205, 48495, 53265, 54325, 61305, 62525, 68675, 80825, 88775, 97785, 102175, 112545, 123615, 132553, 145485, 145591, 159795, 162975, 167567, 183915, 187575, 206025, 216611, 242475, 266325, 306525, 397659, 436773, 488925, 502701, 562725, 618075, 649833, 662765, 727425, 727955, 798975, 837835, 919575, 1083055, 1192977, 1310319, 1508103, 1949499, 1988295, 2183865, 2513505, 3249165, 3313825, 3639775, 4189175, 5415275, 5964885, 6551595, 7540515, 8881051, 9747495, 9941475, 10919325, 12567525, 16245825, 26643153, 29824425, 32757975, 37702575, 44405255, 48737475, 79929459, 133215765, 222026275, 399647295, 666078825]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1998236475 45 37 1855204389 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1998236475*(5^a*41^b*53^c*61^f*67^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 41 (1+b)*geo 53 (1+c)*geo 61 (1+f)*geo 67 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*41^(1+b)*53^(1+c)*61^(1+f)*67^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*53^(1+c)*61^(1+f)) (67^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 67).pow_left _,(by decide : Nat.Coprime 5 67).pow_left _⟩,(by decide : Nat.Coprime 41 67).pow_left _⟩,(by decide : Nat.Coprime 53 67).pow_left _⟩,(by decide : Nat.Coprime 61 67).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*53^(1+c)) (61^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 61).pow_left _,(by decide : Nat.Coprime 5 61).pow_left _⟩,(by decide : Nat.Coprime 41 61).pow_left _⟩,(by decide : Nat.Coprime 53 61).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)) (53^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 53).pow_left _,(by decide : Nat.Coprime 5 53).pow_left _⟩,(by decide : Nat.Coprime 41 53).pow_left _⟩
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
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 53), pp (by decide : Nat.Prime 61), pp (by decide : Nat.Prime 67)]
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

private def wheel : ℕ := 119441917873736754279624327669622620301969241768512770400437256821933352749330328753786286198874332289529880150835530805201173704974832847616867321322566900795516719658084998781656977298254261410976595364742312728096616387897376595450190004194312760593065814057759204404624844239838479726294898178933479869263942643734800024833814591057083385099218990
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 842, 73 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 73 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 842^4)
    (cert : scan E 73 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 842 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 73 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 36 73 3853440864 1998236475 wheel 473126506 856320192 0 584 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan5 : scan 36 73 204303725808 105906533175 wheel 7670928130 136202483872 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan15 : scan 36 73 19391508864 9991182375 wheel 4193912930 4309224192 0 23 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan25 : scan 36 73 97081848864 49955911875 wheel 14208426874 21573744192 0 1 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 2 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 22) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 6 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 7, ∀ b : Fin 3, ∀ c : Fin 3, ∀ f : Fin 3, ∀ u : Fin 3, 
    D a b c f u*28398241 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 7 → opts a b c f u 7) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 11 → opts a b c f u 11) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 22 → opts a b c f u 22) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 36 → opts a b c f u 36) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 73 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 1998236475*((5^a*41^b*53^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1998236475*((5^a*41^b*53^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1998236475*((5^a*41^b*53^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1998236475*((5^a*41^b*53^c*61^f*67^u)*M) < 10^21 at total
  have hn : 1998236475*M < 10^21 := (Nat.mul_le_mul_left 1998236475
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*53^c*61^f*67^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 73 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1998236475 p0 := by
    rw [show 1998236475 = 3^2*5^2*41^1*53^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 73 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1998236475 p1 := by
    rw [show 1998236475 = 3^2*5^2*41^1*53^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 73 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1998236475 p2 := by
    rw [show 1998236475 = 3^2*5^2*41^1*53^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 73 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1998236475 p3 := by
    rw [show 1998236475 = 3^2*5^2*41^1*53^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1998236475 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 41226762 := by
    by_contra! h
    have top : 5329*41226763*41226763 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 41226763 ≤ p2^a2)) (by omega : 41226763 ≤ p3^a3))
    omega
  have mx : bounded 41226762 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 41226762) a0) (bound_pwr P1 (by omega : p1 ≤ 41226762) a1)) (bound_pwr P2 (by omega : p2 ≤ 41226762) a2))
  let U := (5^a*41^b*53^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*41^b*53^c*61^f*67^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 41226762 (p3^a3) ∨ 45*p3^a3+74 ≤ 1855204389*U := by
    right
    have us : 389017 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*41^b*53^c*61^f*67^u))
    have top : 389017*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 28398241 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*28398241 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*53^c*61^f*67^u ≤ 17622 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 41^b)) (by positivity : 0 < 53^c)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 53^c)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (Nat.pow_le_pow_right (by decide : 0 < 53) h)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 53^c)) (Nat.pow_le_pow_right (by decide : 0 < 61) h)) (by positivity : 0 < 67^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 53^c)) (by positivity : 0 < 61^f)) (Nat.pow_le_pow_right (by decide : 0 < 67) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1998236475)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 1998236475)).pow_left b⟩),(cp.of_dvd_left (by decide : 53 ∣ 1998236475)).pow_left c⟩),(cp.of_dvd_left (by decide : 61 ∣ 1998236475)).pow_left f⟩),(cp.of_dvd_left (by decide : 67 ∣ 1998236475)).pow_left u⟩)⟩
  have rel : 1998236475*((5^a*41^b*53^c*61^f*67^u)*M) = (79929459*(41^b*53^c*61^f*67^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (79929459*(41^b*53^c*61^f*67^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 41 5).pow_left _,(by decide : Nat.Coprime 53 5).pow_left _⟩,(by decide : Nat.Coprime 61 5).pow_left _⟩,(by decide : Nat.Coprime 67 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1998236475)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 41226762) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 41226762) b)) (bound_pwr (by decide : Nat.Prime 53) (by decide : 53 ≤ 41226762) c)) (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 41226762) f)) (bound_pwr (by decide : Nat.Prime 67) (by decide : 67 ≤ 41226762) u)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 73 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 73^7 ≤ 73^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 73^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 73 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 73 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 73 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 73 ≤ p3) a3))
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
  rw [mul_assoc,← rel,← mul_assoc 1998236475] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 222026275*M+2 = 856320192*V := by
      change 2*(1998236475*M)+36 = 15413763456*V at he
      linarith only [he]
    have rem : M % 856320192 = 473126506 := by
      have h : 222026275*M+2 ≡ 0 [MOD 856320192] := by
        change (222026275*M+2)%856320192 = 0%856320192
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 222026275*473126506+2 ≡ 0 [MOD 856320192] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 856320192 222026275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1998236475*M < 10^21 at total
    change 2*(1998236475*M)+36 = 3853440864*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 14875760425*M+2 = 57386045808*V := by
      change 2*(133881843825*M)+36 = 1032948824544*V at he
      linarith only [he]
    have rem : M % 57386045808 = 36067614574 := by
      have h : 14875760425*M+2 ≡ 0 [MOD 57386045808] := by
        change (14875760425*M+2)%57386045808 = 0%57386045808
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 14875760425*36067614574+2 ≡ 0 [MOD 57386045808] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 57386045808 14875760425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 133881843825*M < 10^21 at total
    have lower : 36067614574 ≤ M := rem ▸ Nat.mod_le M 57386045808
    exact (not_lt_of_ge (by decide : 10^21 ≤ 133881843825*36067614574)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 13543602775*M+2 = 52249343328*V := by
      change 2*(121892424975*M)+36 = 940488179904*V at he
      linarith only [he]
    have rem : M % 52249343328 = 44654597362 := by
      have h : 13543602775*M+2 ≡ 0 [MOD 52249343328] := by
        change (13543602775*M+2)%52249343328 = 0%52249343328
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13543602775*44654597362+2 ≡ 0 [MOD 52249343328] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 52249343328 13543602775 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 121892424975*M < 10^21 at total
    have lower : 44654597362 ≤ M := rem ▸ Nat.mod_le M 52249343328
    exact (not_lt_of_ge (by decide : 10^21 ≤ 121892424975*44654597362)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 907421385925*M+2 = 3501474375672*V := by
      change 2*(8166792473325*M)+36 = 63026538762096*V at he
      linarith only [he]
    have rem : M % 3501474375672 = 3002297221078 := by
      have h : 907421385925*M+2 ≡ 0 [MOD 3501474375672] := by
        change (907421385925*M+2)%3501474375672 = 0%3501474375672
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 907421385925*3002297221078+2 ≡ 0 [MOD 3501474375672] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3501474375672 907421385925 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8166792473325*M < 10^21 at total
    have lower : 3002297221078 ≤ M := rem ▸ Nat.mod_le M 3501474375672
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8166792473325*3002297221078)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 826159769275*M+2 = 3187223754624*V := by
      change 2*(7435437923475*M)+36 = 57370027583232*V at he
      linarith only [he]
    have rem : M % 3187223754624 = 663529758106 := by
      have h : 826159769275*M+2 ≡ 0 [MOD 3187223754624] := by
        change (826159769275*M+2)%3187223754624 = 0%3187223754624
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 826159769275*663529758106+2 ≡ 0 [MOD 3187223754624] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3187223754624 826159769275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7435437923475*M < 10^21 at total
    have lower : 663529758106 ≤ M := rem ▸ Nat.mod_le M 3187223754624
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7435437923475*663529758106)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 35302177725*M+6 = 136202483872*V := by
      change 2*(105906533175*M)+36 = 817214903232*V at he
      linarith only [he]
    have rem : M % 136202483872 = 7670928130 := by
      have h : 35302177725*M+6 ≡ 0 [MOD 136202483872] := by
        change (35302177725*M+6)%136202483872 = 0%136202483872
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 35302177725*7670928130+6 ≡ 0 [MOD 136202483872] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 136202483872 35302177725 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 105906533175*M < 10^21 at total
    change 2*(105906533175*M)+36 = 204303725808*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan5
  · have eq : 788415302525*M+2 = 3042523132376*V := by
      change 2*(7095737722725*M)+36 = 54765416382768*V at he
      linarith only [he]
    have rem : M % 3042523132376 = 1217356926894 := by
      have h : 788415302525*M+2 ≡ 0 [MOD 3042523132376] := by
        change (788415302525*M+2)%3042523132376 = 0%3042523132376
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 788415302525*1217356926894+2 ≡ 0 [MOD 3042523132376] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3042523132376 788415302525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7095737722725*M < 10^21 at total
    have lower : 1217356926894 ≤ M := rem ▸ Nat.mod_le M 3042523132376
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7095737722725*1217356926894)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 717810947075*M+2 = 2770182776816*V := by
      change 2*(6460298523675*M)+36 = 49863289982688*V at he
      linarith only [he]
    have rem : M % 2770182776816 = 1305177474378 := by
      have h : 717810947075*M+2 ≡ 0 [MOD 2770182776816] := by
        change (717810947075*M+2)%2770182776816 = 0%2770182776816
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 717810947075*1305177474378+2 ≡ 0 [MOD 2770182776816] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2770182776816 717810947075 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6460298523675*M < 10^21 at total
    have lower : 1305177474378 ≤ M := rem ▸ Nat.mod_le M 2770182776816
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6460298523675*1305177474378)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9103077275*M+2 = 35129516448*V := by
      change 2*(81927695475*M)+36 = 632331296064*V at he
      linarith only [he]
    have rem : M % 35129516448 = 29888262746 := by
      have h : 9103077275*M+2 ≡ 0 [MOD 35129516448] := by
        change (9103077275*M+2)%35129516448 = 0%35129516448
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9103077275*29888262746+2 ≡ 0 [MOD 35129516448] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 35129516448 9103077275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 81927695475*M < 10^21 at total
    have lower : 29888262746 ≤ M := rem ▸ Nat.mod_le M 35129516448
    exact (not_lt_of_ge (by decide : 10^21 ≤ 81927695475*29888262746)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 609906177425*M+2 = 2354194212552*V := by
      change 2*(5489155596825*M)+36 = 42375495825936*V at he
      linarith only [he]
    have rem : M % 2354194212552 = 554345115326 := by
      have h : 609906177425*M+2 ≡ 0 [MOD 2354194212552] := by
        change (609906177425*M+2)%2354194212552 = 0%2354194212552
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 609906177425*554345115326+2 ≡ 0 [MOD 2354194212552] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2354194212552 609906177425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5489155596825*M < 10^21 at total
    have lower : 554345115326 ≤ M := rem ▸ Nat.mod_le M 2354194212552
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5489155596825*554345115326)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 555287713775*M+2 = 2143467108432*V := by
      change 2*(4997589423975*M)+36 = 38582407951776*V at he
      linarith only [he]
    have rem : M % 2143467108432 = 1369463634434 := by
      have h : 555287713775*M+2 ≡ 0 [MOD 2143467108432] := by
        change (555287713775*M+2)%2143467108432 = 0%2143467108432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 555287713775*1369463634434+2 ≡ 0 [MOD 2143467108432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2143467108432 555287713775 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4997589423975*M < 10^21 at total
    have lower : 1369463634434 ≤ M := rem ▸ Nat.mod_le M 2143467108432
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4997589423975*1369463634434)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4342167860175*M+1 = 16762634265104*V := by
      change 2*(4342167860175*M)+2 = 33525268530208*V at he
      linarith only [he]
    have rem : M % 16762634265104 = 9197606466353 := by
      have h : 4342167860175*M+1 ≡ 0 [MOD 16762634265104] := by
        change (4342167860175*M+1)%16762634265104 = 0%16762634265104
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4342167860175*9197606466353+1 ≡ 0 [MOD 16762634265104] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16762634265104 4342167860175 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4342167860175*M < 10^21 at total
    have lower : 9197606466353 ≤ M := rem ▸ Nat.mod_le M 16762634265104
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4342167860175*9197606466353)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4342167860175*M+11 = 16762634265104*V := by
      change 2*(4342167860175*M)+22 = 33525268530208*V at he
      linarith only [he]
    have rem : M % 16762634265104 = 597865539259 := by
      have h : 4342167860175*M+11 ≡ 0 [MOD 16762634265104] := by
        change (4342167860175*M+11)%16762634265104 = 0%16762634265104
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4342167860175*597865539259+11 ≡ 0 [MOD 16762634265104] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16762634265104 4342167860175 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4342167860175*M < 10^21 at total
    have lower : 597865539259 ≤ M := rem ▸ Nat.mod_le M 16762634265104
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4342167860175*597865539259)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4342167860175*M+18 = 16762634265104*V := by
      change 2*(4342167860175*M)+36 = 33525268530208*V at he
      linarith only [he]
    have rem : M % 16762634265104 = 14693208008418 := by
      have h : 4342167860175*M+18 ≡ 0 [MOD 16762634265104] := by
        change (4342167860175*M+18)%16762634265104 = 0%16762634265104
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4342167860175*14693208008418+18 ≡ 0 [MOD 16762634265104] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16762634265104 4342167860175 = 1)
        (Nat.ModEq.add_right_cancel' 18 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4342167860175*M < 10^21 at total
    have lower : 14693208008418 ≤ M := rem ▸ Nat.mod_le M 16762634265104
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4342167860175*14693208008418)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 373226168275*M+2 = 1440330562944*V := by
      change 2*(3359035514475*M)+36 = 25925950132992*V at he
      linarith only [he]
    have rem : M % 1440330562944 = 107716294090 := by
      have h : 373226168275*M+2 ≡ 0 [MOD 1440330562944] := by
        change (373226168275*M+2)%1440330562944 = 0%1440330562944
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 373226168275*107716294090+2 ≡ 0 [MOD 1440330562944] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1440330562944 373226168275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3359035514475*M < 10^21 at total
    have lower : 107716294090 ≤ M := rem ▸ Nat.mod_le M 1440330562944
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3359035514475*107716294090)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1110131375*M+2 = 4309224192*V := by
      change 2*(9991182375*M)+36 = 77566035456*V at he
      linarith only [he]
    have rem : M % 4309224192 = 4193912930 := by
      have h : 1110131375*M+2 ≡ 0 [MOD 4309224192] := by
        change (1110131375*M+2)%4309224192 = 0%4309224192
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1110131375*4193912930+2 ≡ 0 [MOD 4309224192] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4309224192 1110131375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9991182375*M < 10^21 at total
    change 2*(9991182375*M)+36 = 19391508864*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan15
  · have eq : 74378802125*M+2 = 288781391808*V := by
      change 2*(669409219125*M)+36 = 5198065052544*V at he
      linarith only [he]
    have rem : M % 288781391808 = 111619103030 := by
      have h : 74378802125*M+2 ≡ 0 [MOD 288781391808] := by
        change (74378802125*M+2)%288781391808 = 0%288781391808
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 74378802125*111619103030+2 ≡ 0 [MOD 288781391808] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 288781391808 74378802125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 669409219125*M < 10^21 at total
    have lower : 111619103030 ≤ M := rem ▸ Nat.mod_le M 288781391808
    exact (not_lt_of_ge (by decide : 10^21 ≤ 669409219125*111619103030)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 67718013875*M+2 = 262932179328*V := by
      change 2*(609462124875*M)+36 = 4732779227904*V at he
      linarith only [he]
    have rem : M % 262932179328 = 125564937482 := by
      have h : 67718013875*M+2 ≡ 0 [MOD 262932179328] := by
        change (67718013875*M+2)%262932179328 = 0%262932179328
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 67718013875*125564937482+2 ≡ 0 [MOD 262932179328] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 262932179328 67718013875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 609462124875*M < 10^21 at total
    have lower : 125564937482 ≤ M := rem ▸ Nat.mod_le M 262932179328
    exact (not_lt_of_ge (by decide : 10^21 ≤ 609462124875*125564937482)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 58836962875*M+2 = 228468682624*V := by
      change 2*(529532665875*M)+36 = 4112436287232*V at he
      linarith only [he]
    have rem : M % 228468682624 = 124555783962 := by
      have h : 58836962875*M+2 ≡ 0 [MOD 228468682624] := by
        change (58836962875*M+2)%228468682624 = 0%228468682624
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 58836962875*124555783962+2 ≡ 0 [MOD 228468682624] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 228468682624 58836962875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 529532665875*M < 10^21 at total
    have lower : 124555783962 ≤ M := rem ▸ Nat.mod_le M 228468682624
    exact (not_lt_of_ge (by decide : 10^21 ≤ 529532665875*124555783962)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3589054735375*M+2 = 13940274618816*V := by
      change 2*(32301492618375*M)+36 = 250924943138688*V at he
      linarith only [he]
    have rem : M % 13940274618816 = 8160524445538 := by
      have h : 3589054735375*M+2 ≡ 0 [MOD 13940274618816] := by
        change (3589054735375*M+2)%13940274618816 = 0%13940274618816
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3589054735375*8160524445538+2 ≡ 0 [MOD 13940274618816] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 13940274618816 3589054735375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 32301492618375*M < 10^21 at total
    have lower : 8160524445538 ≤ M := rem ▸ Nat.mod_le M 13940274618816
    exact (not_lt_of_ge (by decide : 10^21 ≤ 32301492618375*8160524445538)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 45515386375*M+2 = 176780792448*V := by
      change 2*(409638477375*M)+36 = 3182054264064*V at he
      linarith only [he]
    have rem : M % 176780792448 = 116578968850 := by
      have h : 45515386375*M+2 ≡ 0 [MOD 176780792448] := by
        change (45515386375*M+2)%176780792448 = 0%176780792448
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 45515386375*116578968850+2 ≡ 0 [MOD 176780792448] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 176780792448 45515386375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 409638477375*M < 10^21 at total
    have lower : 116578968850 ≤ M := rem ▸ Nat.mod_le M 176780792448
    exact (not_lt_of_ge (by decide : 10^21 ≤ 409638477375*116578968850)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3049530887125*M+2 = 11846912811552*V := by
      change 2*(27445777984125*M)+36 = 213244430607936*V at he
      linarith only [he]
    have rem : M % 11846912811552 = 3938333162182 := by
      have h : 3049530887125*M+2 ≡ 0 [MOD 11846912811552] := by
        change (3049530887125*M+2)%11846912811552 = 0%11846912811552
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3049530887125*3938333162182+2 ≡ 0 [MOD 11846912811552] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11846912811552 3049530887125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 27445777984125*M < 10^21 at total
    have lower : 3938333162182 ≤ M := rem ▸ Nat.mod_le M 11846912811552
    exact (not_lt_of_ge (by decide : 10^21 ≤ 27445777984125*3938333162182)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2776438568875*M+2 = 10786479642432*V := by
      change 2*(24987947119875*M)+36 = 194156633563776*V at he
      linarith only [he]
    have rem : M % 10786479642432 = 8266950718330 := by
      have h : 2776438568875*M+2 ≡ 0 [MOD 10786479642432] := by
        change (2776438568875*M+2)%10786479642432 = 0%10786479642432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2776438568875*8266950718330+2 ≡ 0 [MOD 10786479642432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 10786479642432 2776438568875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 24987947119875*M < 10^21 at total
    have lower : 8266950718330 ≤ M := rem ▸ Nat.mod_le M 10786479642432
    exact (not_lt_of_ge (by decide : 10^21 ≤ 24987947119875*8266950718330)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7236946433625*M+6 = 28117967154368*V := by
      change 2*(21710839300875*M)+36 = 168707802926208*V at he
      linarith only [he]
    have rem : M % 28117967154368 = 18403523536586 := by
      have h : 7236946433625*M+6 ≡ 0 [MOD 28117967154368] := by
        change (7236946433625*M+6)%28117967154368 = 0%28117967154368
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7236946433625*18403523536586+6 ≡ 0 [MOD 28117967154368] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 28117967154368 7236946433625 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 21710839300875*M < 10^21 at total
    have lower : 18403523536586 ≤ M := rem ▸ Nat.mod_le M 28117967154368
    exact (not_lt_of_ge (by decide : 10^21 ≤ 21710839300875*18403523536586)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1866130841375*M+2 = 7248115090944*V := by
      change 2*(16795177572375*M)+36 = 130466071636992*V at he
      linarith only [he]
    have rem : M % 7248115090944 = 3134515765826 := by
      have h : 1866130841375*M+2 ≡ 0 [MOD 7248115090944] := by
        change (1866130841375*M+2)%7248115090944 = 0%7248115090944
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1866130841375*3134515765826+2 ≡ 0 [MOD 7248115090944] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7248115090944 1866130841375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 16795177572375*M < 10^21 at total
    have lower : 3134515765826 ≤ M := rem ▸ Nat.mod_le M 7248115090944
    exact (not_lt_of_ge (by decide : 10^21 ≤ 16795177572375*3134515765826)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 5550656875*M+2 = 21573744192*V := by
      change 2*(49955911875*M)+36 = 388327395456*V at he
      linarith only [he]
    have rem : M % 21573744192 = 14208426874 := by
      have h : 5550656875*M+2 ≡ 0 [MOD 21573744192] := by
        change (5550656875*M+2)%21573744192 = 0%21573744192
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 5550656875*14208426874+2 ≡ 0 [MOD 21573744192] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 21573744192 5550656875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 49955911875*M < 10^21 at total
    change 2*(49955911875*M)+36 = 97081848864*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan25
  · have eq : 371894010625*M+2 = 1445758121808*V := by
      change 2*(3347046095625*M)+36 = 26023646192544*V at he
      linarith only [he]
    have rem : M % 1445758121808 = 1068230784526 := by
      have h : 371894010625*M+2 ≡ 0 [MOD 1445758121808] := by
        change (371894010625*M+2)%1445758121808 = 0%1445758121808
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 371894010625*1068230784526+2 ≡ 0 [MOD 1445758121808] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1445758121808 371894010625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3347046095625*M < 10^21 at total
    have lower : 1068230784526 ≤ M := rem ▸ Nat.mod_le M 1445758121808
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3347046095625*1068230784526)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 338590069375*M+2 = 1316346359328*V := by
      change 2*(3047310624375*M)+36 = 23694234467904*V at he
      linarith only [he]
    have rem : M % 1316346359328 = 505806946114 := by
      have h : 338590069375*M+2 ≡ 0 [MOD 1316346359328] := by
        change (338590069375*M+2)%1316346359328 = 0%1316346359328
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 338590069375*505806946114+2 ≡ 0 [MOD 1316346359328] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1316346359328 338590069375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3047310624375*M < 10^21 at total
    have lower : 505806946114 ≤ M := rem ▸ Nat.mod_le M 1316346359328
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3047310624375*505806946114)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 882554443125*M+6 = 3431423867872*V := by
      change 2*(2647663329375*M)+36 = 20588543207232*V at he
      linarith only [he]
    have rem : M % 3431423867872 = 529299709970 := by
      have h : 882554443125*M+6 ≡ 0 [MOD 3431423867872] := by
        change (882554443125*M+6)%3431423867872 = 0%3431423867872
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 882554443125*529299709970+6 ≡ 0 [MOD 3431423867872] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3431423867872 882554443125 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2647663329375*M < 10^21 at total
    have lower : 529299709970 ≤ M := rem ▸ Nat.mod_le M 3431423867872
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2647663329375*529299709970)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 227576931875*M+2 = 885037172448*V := by
      change 2*(2048192386875*M)+36 = 15930669104064*V at he
      linarith only [he]
    have rem : M % 885037172448 = 315684027434 := by
      have h : 227576931875*M+2 ≡ 0 [MOD 885037172448] := by
        change (227576931875*M+2)%885037172448 = 0%885037172448
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 227576931875*315684027434+2 ≡ 0 [MOD 885037172448] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 885037172448 227576931875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2048192386875*M < 10^21 at total
    have lower : 315684027434 ≤ M := rem ▸ Nat.mod_le M 885037172448
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2048192386875*315684027434)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 27753284375*M+2 = 107896344192*V := by
      change 2*(249779559375*M)+36 = 1942134195456*V at he
      linarith only [he]
    have rem : M % 107896344192 = 77634348338 := by
      have h : 27753284375*M+2 ≡ 0 [MOD 107896344192] := by
        change (27753284375*M+2)%107896344192 = 0%107896344192
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 27753284375*77634348338+2 ≡ 0 [MOD 107896344192] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 107896344192 27753284375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 249779559375*M < 10^21 at total
    have lower : 77634348338 ≤ M := rem ▸ Nat.mod_le M 107896344192
    exact (not_lt_of_ge (by decide : 10^21 ≤ 249779559375*77634348338)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1859470053125*M+2 = 7230641771808*V := by
      change 2*(16735230478125*M)+36 = 130151551892544*V at he
      linarith only [he]
    have rem : M % 7230641771808 = 4853770751174 := by
      have h : 1859470053125*M+2 ≡ 0 [MOD 7230641771808] := by
        change (1859470053125*M+2)%7230641771808 = 0%7230641771808
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1859470053125*4853770751174+2 ≡ 0 [MOD 7230641771808] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7230641771808 1859470053125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 16735230478125*M < 10^21 at total
    have lower : 4853770751174 ≤ M := rem ▸ Nat.mod_le M 7230641771808
    exact (not_lt_of_ge (by decide : 10^21 ≤ 16735230478125*4853770751174)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1692950346875*M+2 = 6583417259328*V := by
      change 2*(15236553121875*M)+36 = 118501510667904*V at he
      linarith only [he]
    have rem : M % 6583417259328 = 5599814862554 := by
      have h : 1692950346875*M+2 ≡ 0 [MOD 6583417259328] := by
        change (1692950346875*M+2)%6583417259328 = 0%6583417259328
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1692950346875*5599814862554+2 ≡ 0 [MOD 6583417259328] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6583417259328 1692950346875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 15236553121875*M < 10^21 at total
    have lower : 5599814862554 ≤ M := rem ▸ Nat.mod_le M 6583417259328
    exact (not_lt_of_ge (by decide : 10^21 ≤ 15236553121875*5599814862554)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1470924071875*M+2 = 5720504322624*V := by
      change 2*(13238316646875*M)+36 = 102969077807232*V at he
      linarith only [he]
    have rem : M % 5720504322624 = 2952931217770 := by
      have h : 1470924071875*M+2 ≡ 0 [MOD 5720504322624] := by
        change (1470924071875*M+2)%5720504322624 = 0%5720504322624
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1470924071875*2952931217770+2 ≡ 0 [MOD 5720504322624] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5720504322624 1470924071875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 13238316646875*M < 10^21 at total
    have lower : 2952931217770 ≤ M := rem ▸ Nat.mod_le M 5720504322624
    exact (not_lt_of_ge (by decide : 10^21 ≤ 13238316646875*2952931217770)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1137884659375*M+2 = 4426319072448*V := by
      change 2*(10240961934375*M)+36 = 79673743304064*V at he
      linarith only [he]
    have rem : M % 4426319072448 = 2472794991778 := by
      have h : 1137884659375*M+2 ≡ 0 [MOD 4426319072448] := by
        change (1137884659375*M+2)%4426319072448 = 0%4426319072448
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1137884659375*2472794991778+2 ≡ 0 [MOD 4426319072448] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4426319072448 1137884659375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10240961934375*M < 10^21 at total
    have lower : 2472794991778 ≤ M := rem ▸ Nat.mod_le M 4426319072448
    exact (not_lt_of_ge (by decide : 10^21 ≤ 10240961934375*2472794991778)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 138766421875*M+2 = 539509344192*V := by
      change 2*(1248897796875*M)+36 = 9711168195456*V at he
      linarith only [he]
    have rem : M % 539509344192 = 195967345738 := by
      have h : 138766421875*M+2 ≡ 0 [MOD 539509344192] := by
        change (138766421875*M+2)%539509344192 = 0%539509344192
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 138766421875*195967345738+2 ≡ 0 [MOD 539509344192] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 539509344192 138766421875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1248897796875*M < 10^21 at total
    have lower : 195967345738 ≤ M := rem ▸ Nat.mod_le M 539509344192
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1248897796875*195967345738)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 693832109375*M+2 = 2697574344192*V := by
      change 2*(6244488984375*M)+36 = 48556338195456*V at he
      linarith only [he]
    have rem : M % 2697574344192 = 783147878018 := by
      have h : 693832109375*M+2 ≡ 0 [MOD 2697574344192] := by
        change (693832109375*M+2)%2697574344192 = 0%2697574344192
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 693832109375*783147878018+2 ≡ 0 [MOD 2697574344192] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2697574344192 693832109375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6244488984375*M < 10^21 at total
    have lower : 783147878018 ≤ M := rem ▸ Nat.mod_le M 2697574344192
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6244488984375*783147878018)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3469160546875*M+2 = 13487899344192*V := by
      change 2*(31222444921875*M)+36 = 242782188195456*V at he
      linarith only [he]
    have rem : M % 13487899344192 = 106195078618 := by
      have h : 3469160546875*M+2 ≡ 0 [MOD 13487899344192] := by
        change (3469160546875*M+2)%13487899344192 = 0%13487899344192
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3469160546875*106195078618+2 ≡ 0 [MOD 13487899344192] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 13487899344192 3469160546875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 31222444921875*M < 10^21 at total
    have lower : 106195078618 ≤ M := rem ▸ Nat.mod_le M 13487899344192
    exact (not_lt_of_ge (by decide : 10^21 ≤ 31222444921875*106195078618)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have en : n = 1998236475*((5^a*41^b*53^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
