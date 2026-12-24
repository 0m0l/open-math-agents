import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1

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

private def seed : Finset ℕ := {1,3,5,9,15,25,41,43}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 37 := by
  intro i lo hi
  change i+37 ≤ 142 at hi
  have top : i ≤ 105 := by omega
  interval_cases i
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{1,41},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{3,41},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{5,41},by decide,by decide⟩
  · exact ⟨{1,5,41},by decide,by decide⟩
  · exact ⟨{5,43},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{9,41},by decide,by decide⟩
  · exact ⟨{1,9,41},by decide,by decide⟩
  · exact ⟨{9,43},by decide,by decide⟩
  · exact ⟨{3,9,41},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{5,9,41},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{1,15,41},by decide,by decide⟩
  · exact ⟨{15,43},by decide,by decide⟩
  · exact ⟨{3,15,41},by decide,by decide⟩
  · exact ⟨{1,3,15,41},by decide,by decide⟩
  · exact ⟨{5,15,41},by decide,by decide⟩
  · exact ⟨{1,5,15,41},by decide,by decide⟩
  · exact ⟨{5,15,43},by decide,by decide⟩
  · exact ⟨{3,5,15,41},by decide,by decide⟩
  · exact ⟨{9,15,41},by decide,by decide⟩
  · exact ⟨{25,41},by decide,by decide⟩
  · exact ⟨{1,25,41},by decide,by decide⟩
  · exact ⟨{25,43},by decide,by decide⟩
  · exact ⟨{3,25,41},by decide,by decide⟩
  · exact ⟨{5,9,15,41},by decide,by decide⟩
  · exact ⟨{5,25,41},by decide,by decide⟩
  · exact ⟨{1,5,25,41},by decide,by decide⟩
  · exact ⟨{5,25,43},by decide,by decide⟩
  · exact ⟨{3,5,25,41},by decide,by decide⟩
  · exact ⟨{9,25,41},by decide,by decide⟩
  · exact ⟨{1,9,25,41},by decide,by decide⟩
  · exact ⟨{9,25,43},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,41},by decide,by decide⟩
  · exact ⟨{5,9,25,41},by decide,by decide⟩
  · exact ⟨{15,25,41},by decide,by decide⟩
  · exact ⟨{1,15,25,41},by decide,by decide⟩
  · exact ⟨{15,25,43},by decide,by decide⟩
  · exact ⟨{41,43},by decide,by decide⟩
  · exact ⟨{1,41,43},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{3,41,43},by decide,by decide⟩
  · exact ⟨{5,15,25,43},by decide,by decide⟩
  · exact ⟨{5,41,43},by decide,by decide⟩
  · exact ⟨{9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{9,15,25,43},by decide,by decide⟩
  · exact ⟨{9,41,43},by decide,by decide⟩
  · exact ⟨{1,9,41,43},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41},by decide,by decide⟩
  · exact ⟨{3,9,41,43},by decide,by decide⟩
  · exact ⟨{5,9,15,25,43},by decide,by decide⟩
  · exact ⟨{5,9,41,43},by decide,by decide⟩
  · exact ⟨{15,41,43},by decide,by decide⟩
  · exact ⟨{1,15,41,43},by decide,by decide⟩
  · exact ⟨{3,5,9,41,43},by decide,by decide⟩
  · exact ⟨{3,15,41,43},by decide,by decide⟩
  · exact ⟨{1,3,15,41,43},by decide,by decide⟩
  · exact ⟨{5,15,41,43},by decide,by decide⟩
  · exact ⟨{1,5,15,41,43},by decide,by decide⟩

private def start : Finset ℕ := insert 123 (insert 75 (insert 73 (insert 47 (insert 45 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=123) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=73) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  refine add_band (d:=45) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 41, 43, 45, 47, 73, 75, 123, 129, 141, 205, 215, 219, 225, 235, 365, 369, 387, 423, 615, 645, 657, 705, 1025, 1075, 1095, 1175, 1763, 1825, 1845, 1927, 1935, 2021, 2115, 2993, 3075, 3139, 3225, 3285, 3431, 3525, 5289, 5475, 5781, 6063, 8815, 8979, 9225, 9417, 9635, 9675, 10105, 10293, 10575, 14965, 15695, 15867, 16425, 17155, 17343, 18189, 26445, 26937, 28251, 28905, 30315, 30879, 44075, 44895, 47085, 48175, 50525, 51465, 74825, 78475, 79335, 82861, 85775, 86715, 90945, 128699, 132225, 134685, 140671, 141255, 144525, 147533, 151575, 154395, 224475, 235425, 248583, 257325, 386097, 396675, 414305, 422013, 433575, 442599, 454725, 643495, 673425, 703355, 706275, 737665, 745749, 771975, 1158291, 1242915, 1266039, 1327797, 1930485, 2071525, 2110065, 2212995, 3217475, 3516775, 3688325, 3728745, 5791455, 6048853, 6214575, 6330195, 6638985, 9652425, 10550325, 11064975, 18146559, 18643725, 28957275, 30244265, 31650975, 33194925, 54439677, 90732795, 151221325, 272198385, 453663975]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1360991925 43 37 1284338763 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1360991925*(5^a*41^b*43^c*47^f*73^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 41 (1+b)*geo 43 (1+c)*geo 47 (1+f)*geo 73 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*41^(1+b)*43^(1+c)*47^(1+f)*73^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*43^(1+c)*47^(1+f)) (73^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 73).pow_left _,(by decide : Nat.Coprime 5 73).pow_left _⟩,(by decide : Nat.Coprime 41 73).pow_left _⟩,(by decide : Nat.Coprime 43 73).pow_left _⟩,(by decide : Nat.Coprime 47 73).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*43^(1+c)) (47^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 5 47).pow_left _⟩,(by decide : Nat.Coprime 41 47).pow_left _⟩,(by decide : Nat.Coprime 43 47).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)) (43^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 43).pow_left _,(by decide : Nat.Coprime 5 43).pow_left _⟩,(by decide : Nat.Coprime 41 43).pow_left _⟩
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
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 43), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 73)]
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

private def wheel : ℕ := 29743466416582960389848915201328008325949224834522645935253264739491162444448743016980821141824380346713720375123793571862734091922094864135054858348532649022049982514799628546241530548869274483438103338849124031603237608701928124094215657910099606440793022229600788623951991063647071976112008267748308180996007032477346953077401262016996863087681481448710962687340420727640144589930
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 927, 99 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 99 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 927^4)
    (cert : scan E 99 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 927 := by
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
private lemma scan0 : scan 36 99 2645330688 1360991925 wheel 701139702 1175702528 0 625 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan7 : scan 36 99 108521542272 55800668925 wheel 887612422 144695389696 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan14 : scan 36 99 13311986688 6804959625 wheel 678775550 5916438528 0 25 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan19 : scan 36 99 66645266688 34024798125 wheel 8555302246 29620118528 0 1 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 22) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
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
    (total : 1360991925*((5^a*41^b*43^c*47^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1360991925*((5^a*41^b*43^c*47^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1360991925*((5^a*41^b*43^c*47^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1360991925*((5^a*41^b*43^c*47^f*73^u)*M) < 10^21 at total
  have hn : 1360991925*M < 10^21 := (Nat.mul_le_mul_left 1360991925
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*43^c*47^f*73^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 99 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1360991925 p0 := by
    rw [show 1360991925 = 3^2*5^2*41^1*43^1*47^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 99 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1360991925 p1 := by
    rw [show 1360991925 = 3^2*5^2*41^1*43^1*47^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 99 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1360991925 p2 := by
    rw [show 1360991925 = 3^2*5^2*41^1*43^1*47^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 99 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1360991925 p3 := by
    rw [show 1360991925 = 3^2*5^2*41^1*43^1*47^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1360991925 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 29868341 := by
    by_contra! h
    have top : 9801*29868342*29868342 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 29868342 ≤ p2^a2)) (by omega : 29868342 ≤ p3^a3))
    omega
  have mx : bounded 29868341 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 29868341) a0) (bound_pwr P1 (by omega : p1 ≤ 29868341) a1)) (bound_pwr P2 (by omega : p2 ≤ 29868341) a2))
  let U := (5^a*41^b*43^c*47^f*73^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*41^b*43^c*47^f*73^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 29868341 (p3^a3) ∨ 43*p3^a3+74 ≤ 1284338763*U := by
    right
    have us : 970299 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*41^b*43^c*47^f*73^u))
    have top : 970299*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 96059601 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*96059601 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*43^c*47^f*73^u ≤ 7648 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 41^b)) (by positivity : 0 < 43^c)) (by positivity : 0 < 47^f)) (by positivity : 0 < 73^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 43^c)) (by positivity : 0 < 47^f)) (by positivity : 0 < 73^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (Nat.pow_le_pow_right (by decide : 0 < 43) h)) (by positivity : 0 < 47^f)) (by positivity : 0 < 73^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 43^c)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 73^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 43^c)) (by positivity : 0 < 47^f)) (Nat.pow_le_pow_right (by decide : 0 < 73) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1360991925)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 1360991925)).pow_left b⟩),(cp.of_dvd_left (by decide : 43 ∣ 1360991925)).pow_left c⟩),(cp.of_dvd_left (by decide : 47 ∣ 1360991925)).pow_left f⟩),(cp.of_dvd_left (by decide : 73 ∣ 1360991925)).pow_left u⟩)⟩
  have rel : 1360991925*((5^a*41^b*43^c*47^f*73^u)*M) = (54439677*(41^b*43^c*47^f*73^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (54439677*(41^b*43^c*47^f*73^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 41 5).pow_left _,(by decide : Nat.Coprime 43 5).pow_left _⟩,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 73 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1360991925)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 29868341) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 29868341) b)) (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 29868341) c)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 29868341) f)) (bound_pwr (by decide : Nat.Prime 73) (by decide : 73 ≤ 29868341) u)) mx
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
  rw [mul_assoc,← rel,← mul_assoc 1360991925] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 151221325*M+2 = 1175702528*V := by
      change 2*(1360991925*M)+36 = 21162645504*V at he
      linarith only [he]
    have rem : M % 1175702528 = 701139702 := by
      have h : 151221325*M+2 ≡ 0 [MOD 1175702528] := by
        change (151221325*M+2)%1175702528 = 0%1175702528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 151221325*701139702+2 ≡ 0 [MOD 1175702528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1175702528 151221325 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1360991925*M < 10^21 at total
    change 2*(1360991925*M)+36 = 2645330688*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 11039156725*M+2 = 85842172416*V := by
      change 2*(99352410525*M)+36 = 1545159103488*V at he
      linarith only [he]
    have rem : M % 85842172416 = 71893084486 := by
      have h : 11039156725*M+2 ≡ 0 [MOD 85842172416] := by
        change (11039156725*M+2)%85842172416 = 0%85842172416
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11039156725*71893084486+2 ≡ 0 [MOD 85842172416] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 85842172416 11039156725 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 99352410525*M < 10^21 at total
    have lower : 71893084486 ≤ M := rem ▸ Nat.mod_le M 85842172416
    exact (not_lt_of_ge (by decide : 10^21 ≤ 99352410525*71893084486)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 21322206825*M+6 = 165847537856*V := by
      change 2*(63966620475*M)+36 = 995085227136*V at he
      linarith only [he]
    have rem : M % 165847537856 = 100390521194 := by
      have h : 21322206825*M+6 ≡ 0 [MOD 165847537856] := by
        change (21322206825*M+6)%165847537856 = 0%165847537856
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 21322206825*100390521194+6 ≡ 0 [MOD 165847537856] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 165847537856 21322206825 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 63966620475*M < 10^21 at total
    have lower : 100390521194 ≤ M := rem ▸ Nat.mod_le M 165847537856
    exact (not_lt_of_ge (by decide : 10^21 ≤ 63966620475*100390521194)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 518840366075*M+2 = 4036370482144*V := by
      change 2*(4669563294675*M)+36 = 72654668678592*V at he
      linarith only [he]
    have rem : M % 4036370482144 = 3743997223418 := by
      have h : 518840366075*M+2 ≡ 0 [MOD 4036370482144] := by
        change (518840366075*M+2)%4036370482144 = 0%4036370482144
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 518840366075*3743997223418+2 ≡ 0 [MOD 4036370482144] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4036370482144 518840366075 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4669563294675*M < 10^21 at total
    have lower : 3743997223418 ≤ M := rem ▸ Nat.mod_le M 4036370482144
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4669563294675*3743997223418)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 6502516975*M+2 = 50581929216*V := by
      change 2*(58522652775*M)+36 = 910474725888*V at he
      linarith only [he]
    have rem : M % 50581929216 = 26660384482 := by
      have h : 6502516975*M+2 ≡ 0 [MOD 50581929216] := by
        change (6502516975*M+2)%50581929216 = 0%50581929216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6502516975*26660384482+2 ≡ 0 [MOD 50581929216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 50581929216 6502516975 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 58522652775*M < 10^21 at total
    have lower : 26660384482 ≤ M := rem ▸ Nat.mod_le M 50581929216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 58522652775*26660384482)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 474683739175*M+2 = 3693164372352*V := by
      change 2*(4272153652575*M)+36 = 66476958702336*V at he
      linarith only [he]
    have rem : M % 3693164372352 = 2604023667538 := by
      have h : 474683739175*M+2 ≡ 0 [MOD 3693164372352] := by
        change (474683739175*M+2)%3693164372352 = 0%3693164372352
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 474683739175*2604023667538+2 ≡ 0 [MOD 3693164372352] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3693164372352 474683739175 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4272153652575*M < 10^21 at total
    have lower : 2604023667538 ≤ M := rem ▸ Nat.mod_le M 3693164372352
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4272153652575*2604023667538)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 305618297825*M+2 = 2378404463344*V := by
      change 2*(2750564680425*M)+36 = 42811280340192*V at he
      linarith only [he]
    have rem : M % 2378404463344 = 2141084174990 := by
      have h : 305618297825*M+2 ≡ 0 [MOD 2378404463344] := by
        change (305618297825*M+2)%2378404463344 = 0%2378404463344
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 305618297825*2141084174990+2 ≡ 0 [MOD 2378404463344] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2378404463344 305618297825 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2750564680425*M < 10^21 at total
    have lower : 2141084174990 ≤ M := rem ▸ Nat.mod_le M 2378404463344
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2750564680425*2141084174990)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 18600222975*M+6 = 144695389696*V := by
      change 2*(55800668925*M)+36 = 868172338176*V at he
      linarith only [he]
    have rem : M % 144695389696 = 887612422 := by
      have h : 18600222975*M+6 ≡ 0 [MOD 144695389696] := by
        change (18600222975*M+6)%144695389696 = 0%144695389696
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 18600222975*887612422+6 ≡ 0 [MOD 144695389696] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 144695389696 18600222975 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 55800668925*M < 10^21 at total
    change 2*(55800668925*M)+36 = 108521542272*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan7
  · have eq : 452605425725*M+2 = 3521572930304*V := by
      change 2*(4073448831525*M)+36 = 63388312745472*V at he
      linarith only [he]
    have rem : M % 3521572930304 = 624034464470 := by
      have h : 452605425725*M+2 ≡ 0 [MOD 3521572930304] := by
        change (452605425725*M+2)%3521572930304 = 0%3521572930304
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 452605425725*624034464470+2 ≡ 0 [MOD 3521572930304] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3521572930304 452605425725 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4073448831525*M < 10^21 at total
    have lower : 624034464470 ≤ M := rem ▸ Nat.mod_le M 3521572930304
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4073448831525*624034464470)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2622631439475*M+1 = 20411093408992*V := by
      change 2*(2622631439475*M)+2 = 40822186817984*V at he
      linarith only [he]
    have rem : M % 20411093408992 = 14571861551749 := by
      have h : 2622631439475*M+1 ≡ 0 [MOD 20411093408992] := by
        change (2622631439475*M+1)%20411093408992 = 0%20411093408992
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2622631439475*14571861551749+1 ≡ 0 [MOD 20411093408992] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 20411093408992 2622631439475 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2622631439475*M < 10^21 at total
    have lower : 14571861551749 ≤ M := rem ▸ Nat.mod_le M 20411093408992
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2622631439475*14571861551749)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2622631439475*M+11 = 20411093408992*V := by
      change 2*(2622631439475*M)+22 = 40822186817984*V at he
      linarith only [he]
    have rem : M % 20411093408992 = 17412823206295 := by
      have h : 2622631439475*M+11 ≡ 0 [MOD 20411093408992] := by
        change (2622631439475*M+11)%20411093408992 = 0%20411093408992
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2622631439475*17412823206295+11 ≡ 0 [MOD 20411093408992] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 20411093408992 2622631439475 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2622631439475*M < 10^21 at total
    have lower : 17412823206295 ≤ M := rem ▸ Nat.mod_le M 20411093408992
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2622631439475*17412823206295)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2622631439475*M+18 = 20411093408992*V := by
      change 2*(2622631439475*M)+36 = 40822186817984*V at he
      linarith only [he]
    have rem : M % 20411093408992 = 17360387023578 := by
      have h : 2622631439475*M+18 ≡ 0 [MOD 20411093408992] := by
        change (2622631439475*M+18)%20411093408992 = 0%20411093408992
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2622631439475*17360387023578+18 ≡ 0 [MOD 20411093408992] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 20411093408992 2622631439475 = 1)
        (Nat.ModEq.add_right_cancel' 18 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2622631439475*M < 10^21 at total
    have lower : 17360387023578 ≤ M := rem ▸ Nat.mod_le M 20411093408992
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2622631439475*17360387023578)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 266603195975*M+2 = 2075063429504*V := by
      change 2*(2399428763775*M)+36 = 37351141731072*V at he
      linarith only [he]
    have rem : M % 2075063429504 = 90417021970 := by
      have h : 266603195975*M+2 ≡ 0 [MOD 2075063429504] := by
        change (266603195975*M+2)%2075063429504 = 0%2075063429504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 266603195975*90417021970+2 ≡ 0 [MOD 2075063429504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2075063429504 266603195975 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2399428763775*M < 10^21 at total
    have lower : 90417021970 ≤ M := rem ▸ Nat.mod_le M 2075063429504
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2399428763775*90417021970)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 254203047325*M+2 = 1977531652096*V := by
      change 2*(2287827425925*M)+36 = 35595569737728*V at he
      linarith only [he]
    have rem : M % 1977531652096 = 969040178838 := by
      have h : 254203047325*M+2 ≡ 0 [MOD 1977531652096] := by
        change (254203047325*M+2)%1977531652096 = 0%1977531652096
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 254203047325*969040178838+2 ≡ 0 [MOD 1977531652096] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1977531652096 254203047325 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2287827425925*M < 10^21 at total
    have lower : 969040178838 ≤ M := rem ▸ Nat.mod_le M 1977531652096
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2287827425925*969040178838)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 756106625*M+2 = 5916438528*V := by
      change 2*(6804959625*M)+36 = 106495893504*V at he
      linarith only [he]
    have rem : M % 5916438528 = 678775550 := by
      have h : 756106625*M+2 ≡ 0 [MOD 5916438528] := by
        change (756106625*M+2)%5916438528 = 0%5916438528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 756106625*678775550+2 ≡ 0 [MOD 5916438528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5916438528 756106625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6804959625*M < 10^21 at total
    change 2*(6804959625*M)+36 = 13311986688*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan14
  · have eq : 55195783625*M+2 = 431979964416*V := by
      change 2*(496762052625*M)+36 = 7775639359488*V at he
      linarith only [he]
    have rem : M % 431979964416 = 401499123470 := by
      have h : 55195783625*M+2 ≡ 0 [MOD 431979964416] := by
        change (55195783625*M+2)%431979964416 = 0%431979964416
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 55195783625*401499123470+2 ≡ 0 [MOD 431979964416] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 431979964416 55195783625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 496762052625*M < 10^21 at total
    have lower : 401499123470 ≤ M := rem ▸ Nat.mod_le M 431979964416
    exact (not_lt_of_ge (by decide : 10^21 ≤ 496762052625*401499123470)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 35537011375*M+2 = 278195869952*V := by
      change 2*(319833102375*M)+36 = 5007525659136*V at he
      linarith only [he]
    have rem : M % 278195869952 = 154896102754 := by
      have h : 35537011375*M+2 ≡ 0 [MOD 278195869952] := by
        change (35537011375*M+2)%278195869952 = 0%278195869952
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 35537011375*154896102754+2 ≡ 0 [MOD 278195869952] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 278195869952 35537011375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 319833102375*M < 10^21 at total
    have lower : 154896102754 ≤ M := rem ▸ Nat.mod_le M 278195869952
    exact (not_lt_of_ge (by decide : 10^21 ≤ 319833102375*154896102754)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 32512584875*M+2 = 254541321216*V := by
      change 2*(292613263875*M)+36 = 4581743781888*V at he
      linarith only [he]
    have rem : M % 254541321216 = 254325702650 := by
      have h : 32512584875*M+2 ≡ 0 [MOD 254541321216] := by
        change (32512584875*M+2)%254541321216 = 0%254541321216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 32512584875*254325702650+2 ≡ 0 [MOD 254541321216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 254541321216 32512584875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 292613263875*M < 10^21 at total
    have lower : 254325702650 ≤ M := rem ▸ Nat.mod_le M 254541321216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 292613263875*254325702650)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 31000371625*M+2 = 242714847232*V := by
      change 2*(279003344625*M)+36 = 4368867250176*V at he
      linarith only [he]
    have rem : M % 242714847232 = 12313264846 := by
      have h : 31000371625*M+2 ≡ 0 [MOD 242714847232] := by
        change (31000371625*M+2)%242714847232 = 0%242714847232
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 31000371625*12313264846+2 ≡ 0 [MOD 242714847232] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 242714847232 31000371625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 279003344625*M < 10^21 at total
    have lower : 12313264846 ≤ M := rem ▸ Nat.mod_le M 242714847232
    exact (not_lt_of_ge (by decide : 10^21 ≤ 279003344625*12313264846)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3780533125*M+2 = 29620118528*V := by
      change 2*(34024798125*M)+36 = 533162133504*V at he
      linarith only [he]
    have rem : M % 29620118528 = 8555302246 := by
      have h : 3780533125*M+2 ≡ 0 [MOD 29620118528] := by
        change (3780533125*M+2)%29620118528 = 0%29620118528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3780533125*8555302246+2 ≡ 0 [MOD 29620118528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 29620118528 3780533125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 34024798125*M < 10^21 at total
    change 2*(34024798125*M)+36 = 66645266688*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan19
  · have eq : 275978918125*M+2 = 2162668924416*V := by
      change 2*(2483810263125*M)+36 = 38928040639488*V at he
      linarith only [he]
    have rem : M % 2162668924416 = 174449304118 := by
      have h : 275978918125*M+2 ≡ 0 [MOD 2162668924416] := by
        change (275978918125*M+2)%2162668924416 = 0%2162668924416
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 275978918125*174449304118+2 ≡ 0 [MOD 2162668924416] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2162668924416 275978918125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2483810263125*M < 10^21 at total
    have lower : 174449304118 ≤ M := rem ▸ Nat.mod_le M 2162668924416
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2483810263125*174449304118)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 533055170625*M+6 = 4178287969856*V := by
      change 2*(1599165511875*M)+36 = 25069727819136*V at he
      linarith only [he]
    have rem : M % 4178287969856 = 978985146618 := by
      have h : 533055170625*M+6 ≡ 0 [MOD 4178287969856] := by
        change (533055170625*M+6)%4178287969856 = 0%4178287969856
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 533055170625*978985146618+6 ≡ 0 [MOD 4178287969856] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4178287969856 533055170625 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1599165511875*M < 10^21 at total
    have lower : 978985146618 ≤ M := rem ▸ Nat.mod_le M 4178287969856
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1599165511875*978985146618)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 162562924375*M+2 = 1274338281216*V := by
      change 2*(1463066319375*M)+36 = 22938089061888*V at he
      linarith only [he]
    have rem : M % 1274338281216 = 55760165938 := by
      have h : 162562924375*M+2 ≡ 0 [MOD 1274338281216] := by
        change (162562924375*M+2)%1274338281216 = 0%1274338281216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 162562924375*55760165938+2 ≡ 0 [MOD 1274338281216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1274338281216 162562924375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1463066319375*M < 10^21 at total
    have lower : 55760165938 ≤ M := rem ▸ Nat.mod_le M 1274338281216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1463066319375*55760165938)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 465005574375*M+6 = 3645390301696*V := by
      change 2*(1395016723125*M)+36 = 21872341810176*V at he
      linarith only [he]
    have rem : M % 3645390301696 = 2732071165686 := by
      have h : 465005574375*M+6 ≡ 0 [MOD 3645390301696] := by
        change (465005574375*M+6)%3645390301696 = 0%3645390301696
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 465005574375*2732071165686+6 ≡ 0 [MOD 3645390301696] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3645390301696 465005574375 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1395016723125*M < 10^21 at total
    have lower : 2732071165686 ≤ M := rem ▸ Nat.mod_le M 3645390301696
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1395016723125*2732071165686)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 18902665625*M+2 = 148138518528*V := by
      change 2*(170123990625*M)+36 = 2666493333504*V at he
      linarith only [he]
    have rem : M % 148138518528 = 144297228974 := by
      have h : 18902665625*M+2 ≡ 0 [MOD 148138518528] := by
        change (18902665625*M+2)%148138518528 = 0%148138518528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 18902665625*144297228974+2 ≡ 0 [MOD 148138518528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 148138518528 18902665625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 170123990625*M < 10^21 at total
    have lower : 144297228974 ≤ M := rem ▸ Nat.mod_le M 148138518528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 170123990625*144297228974)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 888425284375*M+2 = 6965596589952*V := by
      change 2*(7995827559375*M)+36 = 125380738619136*V at he
      linarith only [he]
    have rem : M % 6965596589952 = 1760113805746 := by
      have h : 888425284375*M+2 ≡ 0 [MOD 6965596589952] := by
        change (888425284375*M+2)%6965596589952 = 0%6965596589952
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 888425284375*1760113805746+2 ≡ 0 [MOD 6965596589952] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6965596589952 888425284375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7995827559375*M < 10^21 at total
    have lower : 1760113805746 ≤ M := rem ▸ Nat.mod_le M 6965596589952
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7995827559375*1760113805746)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 812814621875*M+2 = 6373323081216*V := by
      change 2*(7315331596875*M)+36 = 114719815461888*V at he
      linarith only [he]
    have rem : M % 6373323081216 = 6099584635658 := by
      have h : 812814621875*M+2 ≡ 0 [MOD 6373323081216] := by
        change (812814621875*M+2)%6373323081216 = 0%6373323081216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 812814621875*6099584635658+2 ≡ 0 [MOD 6373323081216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6373323081216 812814621875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7315331596875*M < 10^21 at total
    have lower : 6099584635658 ≤ M := rem ▸ Nat.mod_le M 6373323081216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7315331596875*6099584635658)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 775009290625*M+2 = 6077206367232*V := by
      change 2*(6975083615625*M)+36 = 109389714610176*V at he
      linarith only [he]
    have rem : M % 6077206367232 = 1091589120766 := by
      have h : 775009290625*M+2 ≡ 0 [MOD 6077206367232] := by
        change (775009290625*M+2)%6077206367232 = 0%6077206367232
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 775009290625*1091589120766+2 ≡ 0 [MOD 6077206367232] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6077206367232 775009290625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6975083615625*M < 10^21 at total
    have lower : 1091589120766 ≤ M := rem ▸ Nat.mod_le M 6077206367232
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6975083615625*1091589120766)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 94513328125*M+2 = 740730518528*V := by
      change 2*(850619953125*M)+36 = 13333149333504*V at he
      linarith only [he]
    have rem : M % 740730518528 = 35435794774 := by
      have h : 94513328125*M+2 ≡ 0 [MOD 740730518528] := by
        change (94513328125*M+2)%740730518528 = 0%740730518528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 94513328125*35435794774+2 ≡ 0 [MOD 740730518528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 740730518528 94513328125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 850619953125*M < 10^21 at total
    have lower : 35435794774 ≤ M := rem ▸ Nat.mod_le M 740730518528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 850619953125*35435794774)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 472566640625*M+2 = 3703690518528*V := by
      change 2*(4253099765625*M)+36 = 66666429333504*V at he
      linarith only [he]
    have rem : M % 3703690518528 = 17987059166 := by
      have h : 472566640625*M+2 ≡ 0 [MOD 3703690518528] := by
        change (472566640625*M+2)%3703690518528 = 0%3703690518528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 472566640625*17987059166+2 ≡ 0 [MOD 3703690518528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3703690518528 472566640625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4253099765625*M < 10^21 at total
    have lower : 17987059166 ≤ M := rem ▸ Nat.mod_le M 3703690518528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4253099765625*17987059166)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have en : n = 1360991925*((5^a*41^b*43^c*47^f*73^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
