import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1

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

private def seed : Finset ℕ := {1,3,5,9,15,25,43,45}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 37 := by
  intro i lo hi
  change i+37 ≤ 146 at hi
  have top : i ≤ 109 := by omega
  interval_cases i
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{1,43},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{3,43},by decide,by decide⟩
  · exact ⟨{1,3,43},by decide,by decide⟩
  · exact ⟨{5,43},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{3,5,43},by decide,by decide⟩
  · exact ⟨{9,43},by decide,by decide⟩
  · exact ⟨{1,9,43},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{3,9,43},by decide,by decide⟩
  · exact ⟨{1,3,9,43},by decide,by decide⟩
  · exact ⟨{5,9,43},by decide,by decide⟩
  · exact ⟨{15,43},by decide,by decide⟩
  · exact ⟨{1,15,43},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{3,15,43},by decide,by decide⟩
  · exact ⟨{1,3,15,43},by decide,by decide⟩
  · exact ⟨{5,15,43},by decide,by decide⟩
  · exact ⟨{1,5,15,43},by decide,by decide⟩
  · exact ⟨{5,15,45},by decide,by decide⟩
  · exact ⟨{3,5,15,43},by decide,by decide⟩
  · exact ⟨{9,15,43},by decide,by decide⟩
  · exact ⟨{25,43},by decide,by decide⟩
  · exact ⟨{1,25,43},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{3,25,43},by decide,by decide⟩
  · exact ⟨{5,9,15,43},by decide,by decide⟩
  · exact ⟨{5,25,43},by decide,by decide⟩
  · exact ⟨{1,5,25,43},by decide,by decide⟩
  · exact ⟨{5,25,45},by decide,by decide⟩
  · exact ⟨{3,5,25,43},by decide,by decide⟩
  · exact ⟨{9,25,43},by decide,by decide⟩
  · exact ⟨{1,9,25,43},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{3,9,25,43},by decide,by decide⟩
  · exact ⟨{1,3,9,25,43},by decide,by decide⟩
  · exact ⟨{5,9,25,43},by decide,by decide⟩
  · exact ⟨{15,25,43},by decide,by decide⟩
  · exact ⟨{1,15,25,43},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{3,15,25,43},by decide,by decide⟩
  · exact ⟨{1,3,15,25,43},by decide,by decide⟩
  · exact ⟨{43,45},by decide,by decide⟩
  · exact ⟨{1,43,45},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{3,43,45},by decide,by decide⟩
  · exact ⟨{9,15,25,43},by decide,by decide⟩
  · exact ⟨{5,43,45},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,43},by decide,by decide⟩
  · exact ⟨{3,5,43,45},by decide,by decide⟩
  · exact ⟨{9,43,45},by decide,by decide⟩
  · exact ⟨{1,9,43,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,43,45},by decide,by decide⟩
  · exact ⟨{1,3,9,43,45},by decide,by decide⟩
  · exact ⟨{5,9,43,45},by decide,by decide⟩
  · exact ⟨{15,43,45},by decide,by decide⟩
  · exact ⟨{1,15,43,45},by decide,by decide⟩
  · exact ⟨{3,5,9,43,45},by decide,by decide⟩
  · exact ⟨{3,15,43,45},by decide,by decide⟩
  · exact ⟨{1,3,15,43,45},by decide,by decide⟩
  · exact ⟨{5,15,43,45},by decide,by decide⟩
  · exact ⟨{1,5,15,43,45},by decide,by decide⟩

private def start : Finset ℕ := insert 129 (insert 75 (insert 73 (insert 53 (insert 47 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=129) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=73) (by decide) ?_ (by decide)
  refine add_band (d:=53) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 43, 45, 47, 53, 73, 75, 129, 141, 159, 215, 219, 225, 235, 265, 365, 387, 423, 477, 645, 657, 705, 795, 1075, 1095, 1175, 1325, 1825, 1935, 2021, 2115, 2279, 2385, 2491, 3139, 3225, 3285, 3431, 3525, 3869, 3975, 5475, 6063, 6837, 7473, 9417, 9675, 10105, 10293, 10575, 11395, 11607, 11925, 12455, 15695, 16425, 17155, 18189, 19345, 20511, 22419, 28251, 30315, 30879, 34185, 34821, 37365, 47085, 50525, 51465, 56975, 58035, 62275, 78475, 85775, 90945, 96725, 102555, 107113, 112095, 141255, 147533, 151575, 154395, 166367, 170925, 174105, 181843, 186825, 235425, 257325, 290175, 321339, 442599, 454725, 499101, 512775, 535565, 545529, 560475, 706275, 737665, 771975, 831835, 870525, 909215, 964017, 1327797, 1497303, 1606695, 1636587, 2212995, 2495505, 2677825, 2727645, 3688325, 4159175, 4546075, 4820085, 6638985, 7486515, 7819249, 8033475, 8182935, 11064975, 12477525, 13638225, 23457747, 24100425, 33194925, 37432575, 39096245, 40914675, 70373241, 117288735, 195481225, 351866205, 586443675]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1759331025 45 37 1641808431 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1759331025*(5^a*43^b*47^c*53^f*73^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 43 (1+b)*geo 47 (1+c)*geo 53 (1+f)*geo 73 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*43^(1+b)*47^(1+c)*53^(1+f)*73^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*43^(1+b)*47^(1+c)*53^(1+f)) (73^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 73).pow_left _,(by decide : Nat.Coprime 5 73).pow_left _⟩,(by decide : Nat.Coprime 43 73).pow_left _⟩,(by decide : Nat.Coprime 47 73).pow_left _⟩,(by decide : Nat.Coprime 53 73).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*43^(1+b)*47^(1+c)) (53^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 53).pow_left _,(by decide : Nat.Coprime 5 53).pow_left _⟩,(by decide : Nat.Coprime 43 53).pow_left _⟩,(by decide : Nat.Coprime 47 53).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*43^(1+b)) (47^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 5 47).pow_left _⟩,(by decide : Nat.Coprime 43 47).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (43^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 43).pow_left _,(by decide : Nat.Coprime 5 43).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 43), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 53), pp (by decide : Nat.Prime 73)]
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

private def wheel : ℕ := 64727760444696869327356262173332069296794997878059775294531545224069262035627514157021036248727312907391583027586384787638010120014791853884159885279757108688900117388240170662109471830215312607019519181001085017860303682461265538530471552259609648478688137893546325349699378594307518434401199342207086253794155107313022934822862053013778470993217559803389936430
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 870, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 75 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 870^4)
    (cert : scan E 75 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 870 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 75 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 36 75 3401139456 1759331025 wheel 298377358 755808768 0 752 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan13 : scan 36 75 17115411456 8796655125 wheel 3004891574 3803424768 0 30 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan23 : scan 36 75 85686771456 43983275625 wheel 12606147262 19041504768 0 1 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 2) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 22) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 6 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 7, ∀ b : Fin 3, ∀ c : Fin 3, ∀ f : Fin 3, ∀ u : Fin 3, 
    D a b c f u*31640625 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 7 → opts a b c f u 7) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 11 → opts a b c f u 11) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 22 → opts a b c f u 22) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 36 → opts a b c f u 36) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 75 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 1759331025*((5^a*43^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1759331025*((5^a*43^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1759331025*((5^a*43^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1759331025*((5^a*43^b*47^c*53^f*73^u)*M) < 10^21 at total
  have hn : 1759331025*M < 10^21 := (Nat.mul_le_mul_left 1759331025
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*43^b*47^c*53^f*73^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 75 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1759331025 p0 := by
    rw [show 1759331025 = 3^2*5^2*43^1*47^1*53^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 75 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1759331025 p1 := by
    rw [show 1759331025 = 3^2*5^2*43^1*47^1*53^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 75 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1759331025 p2 := by
    rw [show 1759331025 = 3^2*5^2*43^1*47^1*53^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 75 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1759331025 p3 := by
    rw [show 1759331025 = 3^2*5^2*43^1*47^1*53^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1759331025 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 36484630 := by
    by_contra! h
    have top : 5625*36484631*36484631 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 36484631 ≤ p2^a2)) (by omega : 36484631 ≤ p3^a3))
    omega
  have mx : bounded 36484630 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 36484630) a0) (bound_pwr P1 (by omega : p1 ≤ 36484630) a1)) (bound_pwr P2 (by omega : p2 ≤ 36484630) a2))
  let U := (5^a*43^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*43^b*47^c*53^f*73^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 36484630 (p3^a3) ∨ 45*p3^a3+74 ≤ 1641808431*U := by
    right
    have us : 421875 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*43^b*47^c*53^f*73^u))
    have top : 421875*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 31640625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*31640625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*43^b*47^c*53^f*73^u ≤ 17964 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 73^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 43) h)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 73^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 53^f)) (by positivity : 0 < 73^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (Nat.pow_le_pow_right (by decide : 0 < 53) h)) (by positivity : 0 < 73^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (Nat.pow_le_pow_right (by decide : 0 < 73) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1759331025)).pow_left a,(cp.of_dvd_left (by decide : 43 ∣ 1759331025)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 1759331025)).pow_left c⟩),(cp.of_dvd_left (by decide : 53 ∣ 1759331025)).pow_left f⟩),(cp.of_dvd_left (by decide : 73 ∣ 1759331025)).pow_left u⟩)⟩
  have rel : 1759331025*((5^a*43^b*47^c*53^f*73^u)*M) = (70373241*(43^b*47^c*53^f*73^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (70373241*(43^b*47^c*53^f*73^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 43 5).pow_left _,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 53 5).pow_left _⟩,(by decide : Nat.Coprime 73 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1759331025)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 36484630) a) (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 36484630) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 36484630) c)) (bound_pwr (by decide : Nat.Prime 53) (by decide : 53 ≤ 36484630) f)) (bound_pwr (by decide : Nat.Prime 73) (by decide : 73 ≤ 36484630) u)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 75 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 75^7 ≤ 75^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 75^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 75 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 75 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 75 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 75 ≤ p3) a3))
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
  rw [mul_assoc,← rel,← mul_assoc 1759331025] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 195481225*M+2 = 755808768*V := by
      change 2*(1759331025*M)+36 = 13604557824*V at he
      linarith only [he]
    have rem : M % 755808768 = 298377358 := by
      have h : 195481225*M+2 ≡ 0 [MOD 755808768] := by
        change (195481225*M+2)%755808768 = 0%755808768
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 195481225*298377358+2 ≡ 0 [MOD 755808768] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 755808768 195481225 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1759331025*M < 10^21 at total
    change 2*(1759331025*M)+36 = 3401139456*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 14270129425*M+2 = 55184253696*V := by
      change 2*(128431164825*M)+36 = 993316566528*V at he
      linarith only [he]
    have rem : M % 55184253696 = 16396407070 := by
      have h : 14270129425*M+2 ≡ 0 [MOD 55184253696] := by
        change (14270129425*M+2)%55184253696 = 0%55184253696
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 14270129425*16396407070+2 ≡ 0 [MOD 55184253696] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 55184253696 14270129425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 128431164825*M < 10^21 at total
    have lower : 16396407070 ≤ M := rem ▸ Nat.mod_le M 55184253696
    exact (not_lt_of_ge (by decide : 10^21 ≤ 128431164825*16396407070)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 31081514775*M+6 = 120215583488*V := by
      change 2*(93244544325*M)+36 = 721293500928*V at he
      linarith only [he]
    have rem : M % 120215583488 = 104232768022 := by
      have h : 31081514775*M+6 ≡ 0 [MOD 120215583488] := by
        change (31081514775*M+6)%120215583488 = 0%120215583488
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 31081514775*104232768022+6 ≡ 0 [MOD 120215583488] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 120215583488 31081514775 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 93244544325*M < 10^21 at total
    have lower : 104232768022 ≤ M := rem ▸ Nat.mod_le M 120215583488
    exact (not_lt_of_ge (by decide : 10^21 ≤ 93244544325*104232768022)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 756316859525*M+2 = 2925787376512*V := by
      change 2*(6806851735725*M)+36 = 52664172777216*V at he
      linarith only [he]
    have rem : M % 2925787376512 = 1098055673446 := by
      have h : 756316859525*M+2 ≡ 0 [MOD 2925787376512] := by
        change (756316859525*M+2)%2925787376512 = 0%2925787376512
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 756316859525*1098055673446+2 ≡ 0 [MOD 2925787376512] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2925787376512 756316859525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6806851735725*M < 10^21 at total
    have lower : 1098055673446 ≤ M := rem ▸ Nat.mod_le M 2925787376512
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6806851735725*1098055673446)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9187617575*M+2 = 35538758112*V := by
      change 2*(82688558175*M)+36 = 639697646016*V at he
      linarith only [he]
    have rem : M % 35538758112 = 24687726002 := by
      have h : 9187617575*M+2 ≡ 0 [MOD 35538758112] := by
        change (9187617575*M+2)%35538758112 = 0%35538758112
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9187617575*24687726002+2 ≡ 0 [MOD 35538758112] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 35538758112 9187617575 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 82688558175*M < 10^21 at total
    have lower : 24687726002 ≤ M := rem ▸ Nat.mod_le M 35538758112
    exact (not_lt_of_ge (by decide : 10^21 ≤ 82688558175*24687726002)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 670696082975*M+2 = 2594809595664*V := by
      change 2*(6036264746775*M)+36 = 46706572721952*V at he
      linarith only [he]
    have rem : M % 2594809595664 = 1296983132738 := by
      have h : 670696082975*M+2 ≡ 0 [MOD 2594809595664] := by
        change (670696082975*M+2)%2594809595664 = 0%2594809595664
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 670696082975*1296983132738+2 ≡ 0 [MOD 2594809595664] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2594809595664 670696082975 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6036264746775*M < 10^21 at total
    have lower : 1296983132738 ≤ M := rem ▸ Nat.mod_le M 2594809595664
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6036264746775*1296983132738)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4382493583275*M+1 = 16957910745776*V := by
      change 2*(4382493583275*M)+2 = 33915821491552*V at he
      linarith only [he]
    have rem : M % 16957910745776 = 11462256348237 := by
      have h : 4382493583275*M+1 ≡ 0 [MOD 16957910745776] := by
        change (4382493583275*M+1)%16957910745776 = 0%16957910745776
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4382493583275*11462256348237+1 ≡ 0 [MOD 16957910745776] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16957910745776 4382493583275 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4382493583275*M < 10^21 at total
    have lower : 11462256348237 ≤ M := rem ▸ Nat.mod_le M 16957910745776
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4382493583275*11462256348237)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4382493583275*M+11 = 16957910745776*V := by
      change 2*(4382493583275*M)+22 = 33915821491552*V at he
      linarith only [he]
    have rem : M % 16957910745776 = 7379444610175 := by
      have h : 4382493583275*M+11 ≡ 0 [MOD 16957910745776] := by
        change (4382493583275*M+11)%16957910745776 = 0%16957910745776
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4382493583275*7379444610175+11 ≡ 0 [MOD 16957910745776] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16957910745776 4382493583275 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4382493583275*M < 10^21 at total
    have lower : 7379444610175 ≤ M := rem ▸ Nat.mod_le M 16957910745776
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4382493583275*7379444610175)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4382493583275*M+18 = 16957910745776*V := by
      change 2*(4382493583275*M)+36 = 33915821491552*V at he
      linarith only [he]
    have rem : M % 16957910745776 = 2825685318954 := by
      have h : 4382493583275*M+18 ≡ 0 [MOD 16957910745776] := by
        change (4382493583275*M+18)%16957910745776 = 0%16957910745776
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4382493583275*2825685318954+18 ≡ 0 [MOD 16957910745776] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16957910745776 4382493583275 = 1)
        (Nat.ModEq.add_right_cancel' 18 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4382493583275*M < 10^21 at total
    have lower : 2825685318954 ≤ M := rem ▸ Nat.mod_le M 16957910745776
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4382493583275*2825685318954)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8405692675*M+2 = 32516954496*V := by
      change 2*(75651234075*M)+36 = 585305180928*V at he
      linarith only [he]
    have rem : M % 32516954496 = 24577914538 := by
      have h : 8405692675*M+2 ≡ 0 [MOD 32516954496] := by
        change (8405692675*M+2)%32516954496 = 0%32516954496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8405692675*24577914538+2 ≡ 0 [MOD 32516954496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 32516954496 8405692675 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 75651234075*M < 10^21 at total
    have lower : 24577914538 ≤ M := rem ▸ Nat.mod_le M 32516954496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 75651234075*24577914538)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 613615565275*M+2 = 2374177096512*V := by
      change 2*(5522540087475*M)+36 = 42735187737216*V at he
      linarith only [he]
    have rem : M % 2374177096512 = 799969647322 := by
      have h : 613615565275*M+2 ≡ 0 [MOD 2374177096512] := by
        change (613615565275*M+2)%2374177096512 = 0%2374177096512
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 613615565275*799969647322+2 ≡ 0 [MOD 2374177096512] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2374177096512 613615565275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5522540087475*M < 10^21 at total
    have lower : 799969647322 ≤ M := rem ▸ Nat.mod_le M 2374177096512
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5522540087475*799969647322)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 445501711775*M+2 = 1724000754112*V := by
      change 2*(4009515405975*M)+36 = 31032013574016*V at he
      linarith only [he]
    have rem : M % 1724000754112 = 1414258196034 := by
      have h : 445501711775*M+2 ≡ 0 [MOD 1724000754112] := by
        change (445501711775*M+2)%1724000754112 = 0%1724000754112
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 445501711775*1414258196034+2 ≡ 0 [MOD 1724000754112] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1724000754112 445501711775 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4009515405975*M < 10^21 at total
    have lower : 1414258196034 ≤ M := rem ▸ Nat.mod_le M 1724000754112
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4009515405975*1414258196034)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 395067555725*M+2 = 1528974297864*V := by
      change 2*(3555608001525*M)+36 = 27521537361552*V at he
      linarith only [he]
    have rem : M % 1528974297864 = 1233198015206 := by
      have h : 395067555725*M+2 ≡ 0 [MOD 1528974297864] := by
        change (395067555725*M+2)%1528974297864 = 0%1528974297864
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 395067555725*1233198015206+2 ≡ 0 [MOD 1528974297864] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1528974297864 395067555725 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3555608001525*M < 10^21 at total
    have lower : 1233198015206 ≤ M := rem ▸ Nat.mod_le M 1528974297864
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3555608001525*1233198015206)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 977406125*M+2 = 3803424768*V := by
      change 2*(8796655125*M)+36 = 68461645824*V at he
      linarith only [he]
    have rem : M % 3803424768 = 3004891574 := by
      have h : 977406125*M+2 ≡ 0 [MOD 3803424768] := by
        change (977406125*M+2)%3803424768 = 0%3803424768
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 977406125*3004891574+2 ≡ 0 [MOD 3803424768] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3803424768 977406125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8796655125*M < 10^21 at total
    change 2*(8796655125*M)+36 = 17115411456*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan13
  · have eq : 71350647125*M+2 = 277701405696*V := by
      change 2*(642155824125*M)+36 = 4998625302528*V at he
      linarith only [he]
    have rem : M % 277701405696 = 29981339654 := by
      have h : 71350647125*M+2 ≡ 0 [MOD 277701405696] := by
        change (71350647125*M+2)%277701405696 = 0%277701405696
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 71350647125*29981339654+2 ≡ 0 [MOD 277701405696] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 277701405696 71350647125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 642155824125*M < 10^21 at total
    have lower : 29981339654 ≤ M := rem ▸ Nat.mod_le M 277701405696
    exact (not_lt_of_ge (by decide : 10^21 ≤ 642155824125*29981339654)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 51802524625*M+2 = 201651946496*V := by
      change 2*(466222721625*M)+36 = 3629735036928*V at he
      linarith only [he]
    have rem : M % 201651946496 = 118570189214 := by
      have h : 51802524625*M+2 ≡ 0 [MOD 201651946496] := by
        change (51802524625*M+2)%201651946496 = 0%201651946496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 51802524625*118570189214+2 ≡ 0 [MOD 201651946496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 201651946496 51802524625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 466222721625*M < 10^21 at total
    have lower : 118570189214 ≤ M := rem ▸ Nat.mod_le M 201651946496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 466222721625*118570189214)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 45938087875*M+2 = 178840202112*V := by
      change 2*(413442790875*M)+36 = 3219123638016*V at he
      linarith only [he]
    have rem : M % 178840202112 = 144570472234 := by
      have h : 45938087875*M+2 ≡ 0 [MOD 178840202112] := by
        change (45938087875*M+2)%178840202112 = 0%178840202112
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 45938087875*144570472234+2 ≡ 0 [MOD 178840202112] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 178840202112 45938087875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 413442790875*M < 10^21 at total
    have lower : 144570472234 ≤ M := rem ▸ Nat.mod_le M 178840202112
    exact (not_lt_of_ge (by decide : 10^21 ≤ 413442790875*144570472234)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3353480414875*M+2 = 13057751513664*V := by
      change 2*(30181323733875*M)+36 = 235039527245952*V at he
      linarith only [he]
    have rem : M % 13057751513664 = 1732578848602 := by
      have h : 3353480414875*M+2 ≡ 0 [MOD 13057751513664] := by
        change (3353480414875*M+2)%13057751513664 = 0%13057751513664
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3353480414875*1732578848602+2 ≡ 0 [MOD 13057751513664] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 13057751513664 3353480414875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 30181323733875*M < 10^21 at total
    have lower : 1732578848602 ≤ M := rem ▸ Nat.mod_le M 13057751513664
    exact (not_lt_of_ge (by decide : 10^21 ≤ 30181323733875*1732578848602)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7304155972125*M+6 = 28445527702592*V := by
      change 2*(21912467916375*M)+36 = 170673166215552*V at he
      linarith only [he]
    have rem : M % 28445527702592 = 3409689834050 := by
      have h : 7304155972125*M+6 ≡ 0 [MOD 28445527702592] := by
        change (7304155972125*M+6)%28445527702592 = 0%28445527702592
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7304155972125*3409689834050+6 ≡ 0 [MOD 28445527702592] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 28445527702592 7304155972125 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 21912467916375*M < 10^21 at total
    have lower : 3409689834050 ≤ M := rem ▸ Nat.mod_le M 28445527702592
    exact (not_lt_of_ge (by decide : 10^21 ≤ 21912467916375*3409689834050)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 42028463375*M+2 = 163633706496*V := by
      change 2*(378256170375*M)+36 = 2945406716928*V at he
      linarith only [he]
    have rem : M % 163633706496 = 40998913058 := by
      have h : 42028463375*M+2 ≡ 0 [MOD 163633706496] := by
        change (42028463375*M+2)%163633706496 = 0%163633706496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 42028463375*40998913058+2 ≡ 0 [MOD 163633706496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 163633706496 42028463375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 378256170375*M < 10^21 at total
    have lower : 40998913058 ≤ M := rem ▸ Nat.mod_le M 163633706496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 378256170375*40998913058)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3068077826375*M+2 = 11947471840512*V := by
      change 2*(27612700437375*M)+36 = 215054493129216*V at he
      linarith only [he]
    have rem : M % 11947471840512 = 7726726095122 := by
      have h : 3068077826375*M+2 ≡ 0 [MOD 11947471840512] := by
        change (3068077826375*M+2)%11947471840512 = 0%11947471840512
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3068077826375*7726726095122+2 ≡ 0 [MOD 11947471840512] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11947471840512 3068077826375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 27612700437375*M < 10^21 at total
    have lower : 7726726095122 ≤ M := rem ▸ Nat.mod_le M 11947471840512
    exact (not_lt_of_ge (by decide : 10^21 ≤ 27612700437375*7726726095122)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2227508558875*M+2 = 8675616698112*V := by
      change 2*(20047577029875*M)+36 = 156161100566016*V at he
      linarith only [he]
    have rem : M % 8675616698112 = 6378028498906 := by
      have h : 2227508558875*M+2 ≡ 0 [MOD 8675616698112] := by
        change (2227508558875*M+2)%8675616698112 = 0%8675616698112
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2227508558875*6378028498906+2 ≡ 0 [MOD 8675616698112] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 8675616698112 2227508558875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 20047577029875*M < 10^21 at total
    have lower : 6378028498906 ≤ M := rem ▸ Nat.mod_le M 8675616698112
    exact (not_lt_of_ge (by decide : 10^21 ≤ 20047577029875*6378028498906)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1975337778625*M+2 = 7694193240864*V := by
      change 2*(17778040007625*M)+36 = 138495478335552*V at he
      linarith only [he]
    have rem : M % 7694193240864 = 3067843791358 := by
      have h : 1975337778625*M+2 ≡ 0 [MOD 7694193240864] := by
        change (1975337778625*M+2)%7694193240864 = 0%7694193240864
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1975337778625*3067843791358+2 ≡ 0 [MOD 7694193240864] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7694193240864 1975337778625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 17778040007625*M < 10^21 at total
    have lower : 3067843791358 ≤ M := rem ▸ Nat.mod_le M 7694193240864
    exact (not_lt_of_ge (by decide : 10^21 ≤ 17778040007625*3067843791358)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4887030625*M+2 = 19041504768*V := by
      change 2*(43983275625*M)+36 = 342747085824*V at he
      linarith only [he]
    have rem : M % 19041504768 = 12606147262 := by
      have h : 4887030625*M+2 ≡ 0 [MOD 19041504768] := by
        change (4887030625*M+2)%19041504768 = 0%19041504768
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4887030625*12606147262+2 ≡ 0 [MOD 19041504768] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 19041504768 4887030625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 43983275625*M < 10^21 at total
    change 2*(43983275625*M)+36 = 85686771456*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan23
  · have eq : 356753235625*M+2 = 1390287165696*V := by
      change 2*(3210779120625*M)+36 = 25025168982528*V at he
      linarith only [he]
    have rem : M % 1390287165696 = 787832533198 := by
      have h : 356753235625*M+2 ≡ 0 [MOD 1390287165696] := by
        change (356753235625*M+2)%1390287165696 = 0%1390287165696
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 356753235625*787832533198+2 ≡ 0 [MOD 1390287165696] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1390287165696 356753235625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3210779120625*M < 10^21 at total
    have lower : 787832533198 ≤ M := rem ▸ Nat.mod_le M 1390287165696
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3210779120625*787832533198)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 777037869375*M+6 = 3028657119488*V := by
      change 2*(2331113608125*M)+36 = 18171942716928*V at he
      linarith only [he]
    have rem : M % 3028657119488 = 2987997651334 := by
      have h : 777037869375*M+6 ≡ 0 [MOD 3028657119488] := by
        change (777037869375*M+6)%3028657119488 = 0%3028657119488
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 777037869375*2987997651334+6 ≡ 0 [MOD 3028657119488] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3028657119488 777037869375 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2331113608125*M < 10^21 at total
    have lower : 2987997651334 ≤ M := rem ▸ Nat.mod_le M 3028657119488
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2331113608125*2987997651334)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 229690439375*M+2 = 895347422112*V := by
      change 2*(2067213954375*M)+36 = 16116253598016*V at he
      linarith only [he]
    have rem : M % 895347422112 = 104118692258 := by
      have h : 229690439375*M+2 ≡ 0 [MOD 895347422112] := by
        change (229690439375*M+2)%895347422112 = 0%895347422112
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 229690439375*104118692258+2 ≡ 0 [MOD 895347422112] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 895347422112 229690439375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2067213954375*M < 10^21 at total
    have lower : 104118692258 ≤ M := rem ▸ Nat.mod_le M 895347422112
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2067213954375*104118692258)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 210142316875*M+2 = 819217466496*V := by
      change 2*(1891280851875*M)+36 = 14745914396928*V at he
      linarith only [he]
    have rem : M % 819217466496 = 213161489338 := by
      have h : 210142316875*M+2 ≡ 0 [MOD 819217466496] := by
        change (210142316875*M+2)%819217466496 = 0%819217466496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 210142316875*213161489338+2 ≡ 0 [MOD 819217466496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 819217466496 210142316875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1891280851875*M < 10^21 at total
    have lower : 213161489338 ≤ M := rem ▸ Nat.mod_le M 819217466496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1891280851875*213161489338)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 24435153125*M+2 = 95231904768*V := by
      change 2*(219916378125*M)+36 = 1714174285824*V at he
      linarith only [he]
    have rem : M % 95231904768 = 6012578342 := by
      have h : 24435153125*M+2 ≡ 0 [MOD 95231904768] := by
        change (24435153125*M+2)%95231904768 = 0%95231904768
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 24435153125*6012578342+2 ≡ 0 [MOD 95231904768] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 95231904768 24435153125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 219916378125*M < 10^21 at total
    have lower : 6012578342 ≤ M := rem ▸ Nat.mod_le M 95231904768
    exact (not_lt_of_ge (by decide : 10^21 ≤ 219916378125*6012578342)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1783766178125*M+2 = 6953215965696*V := by
      change 2*(16053895603125*M)+36 = 125157887382528*V at he
      linarith only [he]
    have rem : M % 6953215965696 = 4284636628214 := by
      have h : 1783766178125*M+2 ≡ 0 [MOD 6953215965696] := by
        change (1783766178125*M+2)%6953215965696 = 0%6953215965696
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1783766178125*4284636628214+2 ≡ 0 [MOD 6953215965696] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6953215965696 1783766178125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 16053895603125*M < 10^21 at total
    have lower : 4284636628214 ≤ M := rem ▸ Nat.mod_le M 6953215965696
    exact (not_lt_of_ge (by decide : 10^21 ≤ 16053895603125*4284636628214)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1295063115625*M+2 = 5049054506496*V := by
      change 2*(11655568040625*M)+36 = 90882981116928*V at he
      linarith only [he]
    have rem : M % 5049054506496 = 3228381847630 := by
      have h : 1295063115625*M+2 ≡ 0 [MOD 5049054506496] := by
        change (1295063115625*M+2)%5049054506496 = 0%5049054506496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1295063115625*3228381847630+2 ≡ 0 [MOD 5049054506496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5049054506496 1295063115625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 11655568040625*M < 10^21 at total
    have lower : 3228381847630 ≤ M := rem ▸ Nat.mod_le M 5049054506496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 11655568040625*3228381847630)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1148452196875*M+2 = 4477883522112*V := by
      change 2*(10336069771875*M)+36 = 80601903398016*V at he
      linarith only [he]
    have rem : M % 4477883522112 = 4130938434682 := by
      have h : 1148452196875*M+2 ≡ 0 [MOD 4477883522112] := by
        change (1148452196875*M+2)%4477883522112 = 0%4477883522112
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1148452196875*4130938434682+2 ≡ 0 [MOD 4477883522112] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4477883522112 1148452196875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10336069771875*M < 10^21 at total
    have lower : 4130938434682 ≤ M := rem ▸ Nat.mod_le M 4477883522112
    exact (not_lt_of_ge (by decide : 10^21 ≤ 10336069771875*4130938434682)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1050711584375*M+2 = 4097136266496*V := by
      change 2*(9456404259375*M)+36 = 73748452796928*V at he
      linarith only [he]
    have rem : M % 4097136266496 = 1059468932978 := by
      have h : 1050711584375*M+2 ≡ 0 [MOD 4097136266496] := by
        change (1050711584375*M+2)%4097136266496 = 0%4097136266496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1050711584375*1059468932978+2 ≡ 0 [MOD 4097136266496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4097136266496 1050711584375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9456404259375*M < 10^21 at total
    have lower : 1059468932978 ≤ M := rem ▸ Nat.mod_le M 4097136266496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9456404259375*1059468932978)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 122175765625*M+2 = 476183904768*V := by
      change 2*(1099581890625*M)+36 = 8571310285824*V at he
      linarith only [he]
    have rem : M % 476183904768 = 353853134446 := by
      have h : 122175765625*M+2 ≡ 0 [MOD 476183904768] := by
        change (122175765625*M+2)%476183904768 = 0%476183904768
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 122175765625*353853134446+2 ≡ 0 [MOD 476183904768] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 476183904768 122175765625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1099581890625*M < 10^21 at total
    have lower : 353853134446 ≤ M := rem ▸ Nat.mod_le M 476183904768
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1099581890625*353853134446)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 610878828125*M+2 = 2380943904768*V := by
      change 2*(5497909453125*M)+36 = 42856990285824*V at he
      linarith only [he]
    have rem : M % 2380943904768 = 907392418838 := by
      have h : 610878828125*M+2 ≡ 0 [MOD 2380943904768] := by
        change (610878828125*M+2)%2380943904768 = 0%2380943904768
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 610878828125*907392418838+2 ≡ 0 [MOD 2380943904768] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2380943904768 610878828125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5497909453125*M < 10^21 at total
    have lower : 907392418838 ≤ M := rem ▸ Nat.mod_le M 2380943904768
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5497909453125*907392418838)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3054394140625*M+2 = 11904743904768*V := by
      change 2*(27489547265625*M)+36 = 214285390285824*V at he
      linarith only [he]
    have rem : M % 11904743904768 = 4715424121246 := by
      have h : 3054394140625*M+2 ≡ 0 [MOD 11904743904768] := by
        change (3054394140625*M+2)%11904743904768 = 0%11904743904768
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3054394140625*4715424121246+2 ≡ 0 [MOD 11904743904768] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11904743904768 3054394140625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 27489547265625*M < 10^21 at total
    have lower : 4715424121246 ≤ M := rem ▸ Nat.mod_le M 11904743904768
    exact (not_lt_of_ge (by decide : 10^21 ≤ 27489547265625*4715424121246)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have en : n = 1759331025*((5^a*43^b*47^c*53^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
