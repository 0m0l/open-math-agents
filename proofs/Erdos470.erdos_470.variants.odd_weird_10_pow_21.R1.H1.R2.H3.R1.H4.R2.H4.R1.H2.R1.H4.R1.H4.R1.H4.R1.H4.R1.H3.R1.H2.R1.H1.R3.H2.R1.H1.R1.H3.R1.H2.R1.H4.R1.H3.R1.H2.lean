import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1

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

private lemma powFive (a : ℕ) : 4*sig (7^a) ≤ 5*7^a := by
  rw [show sig (7^a) = ∑ v ∈ range (a+1), 7^v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 7)]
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

private def seed : Finset ℕ := {1,3,7,9,13,21,27}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 19 := by
  intro i lo hi
  change i+19 ≤ 81 at hi
  have top : i ≤ 62 := by omega
  interval_cases i
  · exact ⟨{3,7,9},by decide,by decide⟩
  · exact ⟨{7,13},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{9,13},by decide,by decide⟩
  · exact ⟨{3,7,13},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{3,9,13},by decide,by decide⟩
  · exact ⟨{1,3,9,13},by decide,by decide⟩
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{7,9,13},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,7,21},by decide,by decide⟩
  · exact ⟨{3,7,9,13},by decide,by decide⟩
  · exact ⟨{3,9,21},by decide,by decide⟩
  · exact ⟨{13,21},by decide,by decide⟩
  · exact ⟨{1,13,21},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{1,7,9,21},by decide,by decide⟩
  · exact ⟨{3,9,27},by decide,by decide⟩
  · exact ⟨{13,27},by decide,by decide⟩
  · exact ⟨{7,13,21},by decide,by decide⟩
  · exact ⟨{1,7,13,21},by decide,by decide⟩
  · exact ⟨{9,13,21},by decide,by decide⟩
  · exact ⟨{3,7,13,21},by decide,by decide⟩
  · exact ⟨{1,3,7,13,21},by decide,by decide⟩
  · exact ⟨{3,9,13,21},by decide,by decide⟩
  · exact ⟨{7,13,27},by decide,by decide⟩
  · exact ⟨{21,27},by decide,by decide⟩
  · exact ⟨{9,13,27},by decide,by decide⟩
  · exact ⟨{7,9,13,21},by decide,by decide⟩
  · exact ⟨{3,21,27},by decide,by decide⟩
  · exact ⟨{3,9,13,27},by decide,by decide⟩
  · exact ⟨{3,7,9,13,21},by decide,by decide⟩
  · exact ⟨{1,3,7,9,13,21},by decide,by decide⟩
  · exact ⟨{7,21,27},by decide,by decide⟩
  · exact ⟨{7,9,13,27},by decide,by decide⟩
  · exact ⟨{9,21,27},by decide,by decide⟩
  · exact ⟨{3,7,21,27},by decide,by decide⟩
  · exact ⟨{3,7,9,13,27},by decide,by decide⟩
  · exact ⟨{3,9,21,27},by decide,by decide⟩
  · exact ⟨{13,21,27},by decide,by decide⟩
  · exact ⟨{1,13,21,27},by decide,by decide⟩

private def start : Finset ℕ := insert 91 (insert 81 (insert 63 (insert 59 (insert 49 (insert 39 (insert 31 (seed)))))))
private lemma init : band start 19 := by
  refine add_band (d:=91) (by decide) ?_ (by decide)
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=59) (by decide) ?_ (by decide)
  refine add_band (d:=49) (by decide) ?_ (by decide)
  refine add_band (d:=39) (by decide) ?_ (by decide)
  refine add_band (d:=31) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 13, 21, 27, 31, 39, 49, 59, 63, 81, 91, 93, 117, 147, 177, 189, 217, 273, 279, 351, 403, 413, 441, 531, 567, 637, 651, 767, 819, 837, 1053, 1209, 1239, 1323, 1519, 1593, 1829, 1911, 1953, 2301, 2457, 2511, 2821, 2891, 3627, 3717, 3969, 4557, 4779, 5369, 5487, 5733, 5859, 6903, 7371, 8463, 8673, 10881, 11151, 12803, 13671, 16107, 16461, 17199, 17577, 19747, 20709, 23777, 25389, 26019, 32643, 33453, 37583, 38409, 41013, 48321, 49383, 51597, 59241, 62127, 71331, 76167, 78057, 89621, 112749, 115227, 123039, 144963, 148149, 166439, 177723, 213993, 228501, 234171, 268863, 338247, 345681, 434889, 499317, 533169, 641979, 806589, 1014741, 1037043, 1165073, 1497951, 1599507, 1925937, 2419767, 3044223, 3495219, 4493853, 7259301, 10485657, 13481559, 31456971]
set_option maxRecDepth 6000 in
private lemma cert : testChain 94370913 27 19 91020447 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f : ℕ) := 94370913*(7^a*13^b*31^c*59^f)
private def F (a b c f : ℕ) := geo 3 4*geo 7 (2+a)*geo 13 (1+b)*geo 31 (1+c)*geo 59 (1+f)
private lemma sigD (a b c f : ℕ) : sig (D a b c f) = F a b c f := by
  rw [show D a b c f = 3^4*7^(2+a)*13^(1+b)*31^(1+c)*59^(1+f) by unfold D; simp only [pow_add]; ring]
  have cp4 : Nat.Coprime (3^4*7^(2+a)*13^(1+b)*31^(1+c)) (59^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 59).pow_left _,(by decide : Nat.Coprime 7 59).pow_left _⟩,(by decide : Nat.Coprime 13 59).pow_left _⟩,(by decide : Nat.Coprime 31 59).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^4*7^(2+a)*13^(1+b)) (31^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 31).pow_left _,(by decide : Nat.Coprime 7 31).pow_left _⟩,(by decide : Nat.Coprime 13 31).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^4*7^(2+a)) (13^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 13).pow_left _,(by decide : Nat.Coprime 7 13).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^4) (7^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 13), pp (by decide : Nat.Prime 31), pp (by decide : Nat.Prime 59)]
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

private def wheel : ℕ := 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246548986185390
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 585, 61 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 61 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 585^4)
    (cert : scan E 61 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 585 := by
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
private lemma scan0 : scan 18 61 143016854112 72382490271 wheel 7670910057 7945380784 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan5 : scan 18 61 17005824000 8587753083 wheel 1572277 944768000 0 124 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan13 : scan 18 61 119083282560 60114271581 wheel 1717340451 6615737920 0 3 = true := by decide +kernel

private def opts (a b c f E : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 5 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 2 ∧ E = 18) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ f = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 6) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 3 ∧ c = 1 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 6) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 3 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 4 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 5 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ E = 18)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f E : ℕ) : Decidable (opts a b c f E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 7, ∀ b : Fin 6, ∀ c : Fin 4, ∀ f : Fin 4, 
    D a b c f*13845841 < 10^21 →
    (Nat.gcd (2*D a b c f) (F a b c f) ∣ 2 → opts a b c f 2) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 5 → opts a b c f 5) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 6 → opts a b c f 6) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 15 → opts a b c f 15) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 18 → opts a b c f 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 61 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 94370913*((7^a*13^b*31^c*59^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (94370913*((7^a*13^b*31^c*59^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (94370913*((7^a*13^b*31^c*59^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 94370913*((7^a*13^b*31^c*59^f)*M) < 10^21 at total
  have hn : 94370913*M < 10^21 := (Nat.mul_le_mul_left 94370913
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*13^b*31^c*59^f))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 61 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 94370913 p0 := by
    rw [show 94370913 = 3^4*7^2*13^1*31^1*59^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 59) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 61 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 94370913 p1 := by
    rw [show 94370913 = 3^4*7^2*13^1*31^1*59^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 59) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 61 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 94370913 p2 := by
    rw [show 94370913 = 3^4*7^2*13^1*31^1*59^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 59) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 61 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 94370913 p3 := by
    rw [show 94370913 = 3^4*7^2*13^1*31^1*59^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 59) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 94370913 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 3371126 := by
    by_contra! h
    have top : 3721*3371127*3371127 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 3371127 ≤ p2^a2)) (by omega : 3371127 ≤ p3^a3))
    omega
  have mx : bounded 3371126 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 3371126) a0) (bound_pwr P1 (by omega : p1 ≤ 3371126) a1)) (bound_pwr P2 (by omega : p2 ≤ 3371126) a2))
  let U := (7^a*13^b*31^c*59^f)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*13^b*31^c*59^f)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 3371126 (p3^a3) ∨ 27*p3^a3+38 ≤ 91020447*U := by
    right
    have us : 226981 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*13^b*31^c*59^f))
    have top : 226981*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 13845841 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f*13845841 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*13^b*31^c*59^f ≤ 765319 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 13^b)) (by positivity : 0 < 31^c)) (by positivity : 0 < 59^f))
    omega
  have hb : b < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 13) h)) (by positivity : 0 < 31^c)) (by positivity : 0 < 59^f))
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 13^b)) (Nat.pow_le_pow_right (by decide : 0 < 31) h)) (by positivity : 0 < 59^f))
    omega
  have hf : f < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 13^b)) (by positivity : 0 < 31^c)) (Nat.pow_le_pow_right (by decide : 0 < 59) h))
    omega
  have cross : Nat.Coprime (D a b c f) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 94370913)).pow_left a,(cp.of_dvd_left (by decide : 13 ∣ 94370913)).pow_left b⟩),(cp.of_dvd_left (by decide : 31 ∣ 94370913)).pow_left c⟩),(cp.of_dvd_left (by decide : 59 ∣ 94370913)).pow_left f⟩)⟩
  have rel : 94370913*((7^a*13^b*31^c*59^f)*M) = (1925937*(13^b*31^c*59^f)*M)*7^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (1925937*(13^b*31^c*59^f)*M) (7^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨(by decide : Nat.Coprime 13 7).pow_left _,(by decide : Nat.Coprime 31 7).pow_left _⟩,(by decide : Nat.Coprime 59 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 94370913)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 3371126) a) (bound_pwr (by decide : Nat.Prime 13) (by decide : 13 ≤ 3371126) b)) (bound_pwr (by decide : Nat.Prime 31) (by decide : 31 ≤ 3371126) c)) (bound_pwr (by decide : Nat.Prime 59) (by decide : 59 ≤ 3371126) f)) mx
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
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 94370913] at he
  change 2*(D a b c f*M)+E = sig (D a b c f*M) at he
  rw [sig_mul cross,sigD] at he
  by_cases ne : ¬ (E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 15 ∨ E = 18)
  · clear * - E pos lo ne
    interval_cases E
    · exact ⟨{1},by decide,by decide⟩
    · omega
    · exact ⟨{3},by decide,by decide⟩
    · exact ⟨{1,3},by decide,by decide⟩
    · omega
    · omega
    · exact ⟨{7},by decide,by decide⟩
    · exact ⟨{1,7},by decide,by decide⟩
    · exact ⟨{9},by decide,by decide⟩
    · exact ⟨{3,7},by decide,by decide⟩
    · exact ⟨{1,3,7},by decide,by decide⟩
    · exact ⟨{3,9},by decide,by decide⟩
    · exact ⟨{13},by decide,by decide⟩
    · exact ⟨{1,13},by decide,by decide⟩
    · omega
    · exact ⟨{7,9},by decide,by decide⟩
    · exact ⟨{1,7,9},by decide,by decide⟩
    · omega
  have eq : E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 15 ∨ E = 18 := not_not.mp ne
  exfalso
  have dv : Nat.gcd (2*D a b c f) (F a b c f) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (sig M))
  have ⟨v2,v5,v6,v15,v18⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨f,hf⟩ lt
  have ok : opts a b c f E := by
    rcases eq with rfl|rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v5 dv
    · exact v6 dv
    · exact v15 dv
    · exact v18 dv
  clear * - a b c f E ok M total he P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 8042498919*M+1 = 7945380784*sig M := by
      change 2*(72382490271*M)+18 = 143016854112*sig M at he
      linarith only [he]
    have rem : M % 7945380784 = 7670910057 := by
      have h : 8042498919*M+1 ≡ 0 [MOD 7945380784] := by
        change (8042498919*M+1)%7945380784 = 0%7945380784
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8042498919*7670910057+1 ≡ 0 [MOD 7945380784] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7945380784 8042498919 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 72382490271*M < 10^21 at total
    change 2*(72382490271*M)+18 = 143016854112*sig M at he
    exact impossible rough P0 pdv cap he total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 23036988429*M+1 = 22762674880*sig M := by
      change 2*(207332895861*M)+18 = 409728147840*sig M at he
      linarith only [he]
    have rem : M % 22762674880 = 12958834171 := by
      have h : 23036988429*M+1 ≡ 0 [MOD 22762674880] := by
        change (23036988429*M+1)%22762674880 = 0%22762674880
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 23036988429*12958834171+1 ≡ 0 [MOD 22762674880] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 22762674880 23036988429 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 207332895861*M < 10^21 at total
    have lower : 12958834171 ≤ M := rem ▸ Nat.mod_le M 22762674880
    exact (not_lt_of_ge (by decide : 10^21 ≤ 207332895861*12958834171)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4077546951933*M+1 = 4030131587504*sig M := by
      change 2*(12232640855799*M)+6 = 24180789525024*sig M at he
      linarith only [he]
    have rem : M % 4030131587504 = 1248458037835 := by
      have h : 4077546951933*M+1 ≡ 0 [MOD 4030131587504] := by
        change (4077546951933*M+1)%4030131587504 = 0%4030131587504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4077546951933*1248458037835+1 ≡ 0 [MOD 4030131587504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4030131587504 4077546951933 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 12232640855799*M < 10^21 at total
    have lower : 1248458037835 ≤ M := rem ▸ Nat.mod_le M 4030131587504
    exact (not_lt_of_ge (by decide : 10^21 ≤ 12232640855799*1248458037835)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4077546951933*M+3 = 4030131587504*sig M := by
      change 2*(12232640855799*M)+18 = 24180789525024*sig M at he
      linarith only [he]
    have rem : M % 4030131587504 = 3745374113505 := by
      have h : 4077546951933*M+3 ≡ 0 [MOD 4030131587504] := by
        change (4077546951933*M+3)%4030131587504 = 0%4030131587504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4077546951933*3745374113505+3 ≡ 0 [MOD 4030131587504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4030131587504 4077546951933 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 12232640855799*M < 10^21 at total
    have lower : 3745374113505 ≤ M := rem ▸ Nat.mod_le M 4030131587504
    exact (not_lt_of_ge (by decide : 10^21 ≤ 12232640855799*3745374113505)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3893251044501*M+1 = 3846902354240*sig M := by
      change 2*(35039259400509*M)+18 = 69244242376320*sig M at he
      linarith only [he]
    have rem : M % 3846902354240 = 420500874499 := by
      have h : 3893251044501*M+1 ≡ 0 [MOD 3846902354240] := by
        change (3893251044501*M+1)%3846902354240 = 0%3846902354240
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3893251044501*420500874499+1 ≡ 0 [MOD 3846902354240] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3846902354240 3893251044501 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 35039259400509*M < 10^21 at total
    have lower : 420500874499 ≤ M := rem ▸ Nat.mod_le M 3846902354240
    exact (not_lt_of_ge (by decide : 10^21 ≤ 35039259400509*420500874499)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 954194787*M+1 = 944768000*sig M := by
      change 2*(8587753083*M)+18 = 17005824000*sig M at he
      linarith only [he]
    have rem : M % 944768000 = 1572277 := by
      have h : 954194787*M+1 ≡ 0 [MOD 944768000] := by
        change (954194787*M+1)%944768000 = 0%944768000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 954194787*1572277+1 ≡ 0 [MOD 944768000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 944768000 954194787 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8587753083*M < 10^21 at total
    change 2*(8587753083*M)+18 = 17005824000*sig M at he
    exact impossible rough P0 pdv cap he total rem (by decide) (by decide) (by decide) (by decide) scan5
  · have eq : 168892477299*M+1 = 167271174400*sig M := by
      change 2*(506677431897*M)+6 = 1003627046400*sig M at he
      linarith only [he]
    have rem : M % 167271174400 = 54608933701 := by
      have h : 168892477299*M+1 ≡ 0 [MOD 167271174400] := by
        change (168892477299*M+1)%167271174400 = 0%167271174400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 168892477299*54608933701+1 ≡ 0 [MOD 167271174400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 167271174400 168892477299 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 506677431897*M < 10^21 at total
    have lower : 54608933701 ≤ M := rem ▸ Nat.mod_le M 167271174400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 506677431897*54608933701)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 168892477299*M+3 = 167271174400*sig M := by
      change 2*(506677431897*M)+18 = 1003627046400*sig M at he
      linarith only [he]
    have rem : M % 167271174400 = 163826801103 := by
      have h : 168892477299*M+3 ≡ 0 [MOD 167271174400] := by
        change (168892477299*M+3)%167271174400 = 0%167271174400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 168892477299*163826801103+3 ≡ 0 [MOD 167271174400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 167271174400 168892477299 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 506677431897*M < 10^21 at total
    have lower : 163826801103 ≤ M := rem ▸ Nat.mod_le M 167271174400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 506677431897*163826801103)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3321552053547*M+1 = 3289682176000*sig M := by
      change 2*(29893968481923*M)+18 = 59214279168000*sig M at he
      linarith only [he]
    have rem : M % 3289682176000 = 1203222165117 := by
      have h : 3321552053547*M+1 ≡ 0 [MOD 3289682176000] := by
        change (3321552053547*M+1)%3289682176000 = 0%3289682176000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3321552053547*1203222165117+1 ≡ 0 [MOD 3289682176000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3289682176000 3321552053547 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 29893968481923*M < 10^21 at total
    have lower : 1203222165117 ≤ M := rem ▸ Nat.mod_le M 3289682176000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 29893968481923*1203222165117)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1745222265423*M+1 = 1730211210200*sig M := by
      change 2*(15707000388807*M)+18 = 31143801783600*sig M at he
      linarith only [he]
    have rem : M % 1730211210200 = 1165222647513 := by
      have h : 1745222265423*M+1 ≡ 0 [MOD 1730211210200] := by
        change (1745222265423*M+1)%1730211210200 = 0%1730211210200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1745222265423*1165222647513+1 ≡ 0 [MOD 1730211210200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1730211210200 1745222265423 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 15707000388807*M < 10^21 at total
    have lower : 1165222647513 ≤ M := rem ▸ Nat.mod_le M 1730211210200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 15707000388807*1165222647513)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 483776757009*M+1 = 479214208000*sig M := by
      change 2*(1451330271027*M)+6 = 2875285248000*sig M at he
      linarith only [he]
    have rem : M % 479214208000 = 304861060111 := by
      have h : 483776757009*M+1 ≡ 0 [MOD 479214208000] := by
        change (483776757009*M+1)%479214208000 = 0%479214208000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 483776757009*304861060111+1 ≡ 0 [MOD 479214208000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 479214208000 483776757009 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1451330271027*M < 10^21 at total
    have lower : 304861060111 ≤ M := rem ▸ Nat.mod_le M 479214208000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1451330271027*304861060111)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 483776757009*M+3 = 479214208000*sig M := by
      change 2*(1451330271027*M)+18 = 2875285248000*sig M at he
      linarith only [he]
    have rem : M % 479214208000 = 435368972333 := by
      have h : 483776757009*M+3 ≡ 0 [MOD 479214208000] := by
        change (483776757009*M+3)%479214208000 = 0%479214208000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 483776757009*435368972333+3 ≡ 0 [MOD 479214208000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 479214208000 483776757009 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1451330271027*M < 10^21 at total
    have lower : 435368972333 ≤ M := rem ▸ Nat.mod_le M 479214208000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1451330271027*435368972333)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4999026489093*M+1 = 4956871964000*sig M := by
      change 2*(44991238401837*M)+18 = 89223695352000*sig M at he
      linarith only [he]
    have rem : M % 4956871964000 = 2303354777043 := by
      have h : 4999026489093*M+1 ≡ 0 [MOD 4956871964000] := by
        change (4999026489093*M+1)%4956871964000 = 0%4956871964000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4999026489093*2303354777043+1 ≡ 0 [MOD 4956871964000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4956871964000 4999026489093 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 44991238401837*M < 10^21 at total
    have lower : 2303354777043 ≤ M := rem ▸ Nat.mod_le M 4956871964000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 44991238401837*2303354777043)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 6679363509*M+1 = 6615737920*sig M := by
      change 2*(60114271581*M)+18 = 119083282560*sig M at he
      linarith only [he]
    have rem : M % 6615737920 = 1717340451 := by
      have h : 6679363509*M+1 ≡ 0 [MOD 6615737920] := by
        change (6679363509*M+1)%6615737920 = 0%6615737920
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6679363509*1717340451+1 ≡ 0 [MOD 6615737920] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6615737920 6679363509 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 60114271581*M < 10^21 at total
    change 2*(60114271581*M)+18 = 119083282560*sig M at he
    exact impossible rough P0 pdv cap he total rem (by decide) (by decide) (by decide) (by decide) scan13
  · have eq : 1182247341093*M+1 = 1171316398736*sig M := by
      change 2*(3546742023279*M)+6 = 7027898392416*sig M at he
      linarith only [he]
    have rem : M % 1171316398736 = 406743027187 := by
      have h : 1182247341093*M+1 ≡ 0 [MOD 1171316398736] := by
        change (1182247341093*M+1)%1171316398736 = 0%1171316398736
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1182247341093*406743027187+1 ≡ 0 [MOD 1171316398736] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1171316398736 1182247341093 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3546742023279*M < 10^21 at total
    have lower : 406743027187 ≤ M := rem ▸ Nat.mod_le M 1171316398736
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3546742023279*406743027187)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1182247341093*M+3 = 1171316398736*sig M := by
      change 2*(3546742023279*M)+18 = 7027898392416*sig M at he
      linarith only [he]
    have rem : M % 1171316398736 = 48912682825 := by
      have h : 1182247341093*M+3 ≡ 0 [MOD 1171316398736] := by
        change (1182247341093*M+3)%1171316398736 = 0%1171316398736
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1182247341093*48912682825+3 ≡ 0 [MOD 1171316398736] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1171316398736 1182247341093 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3546742023279*M < 10^21 at total
    have lower : 48912682825 ≤ M := rem ▸ Nat.mod_le M 1171316398736
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3546742023279*48912682825)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3386437299063*M+1 = 3355697491520*sig M := by
      change 2*(10159311897189*M)+6 = 20134184949120*sig M at he
      linarith only [he]
    have rem : M % 3355697491520 = 2592628870713 := by
      have h : 3386437299063*M+1 ≡ 0 [MOD 3355697491520] := by
        change (3386437299063*M+1)%3355697491520 = 0%3355697491520
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3386437299063*2592628870713+1 ≡ 0 [MOD 3355697491520] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3355697491520 3386437299063 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10159311897189*M < 10^21 at total
    have lower : 2592628870713 ≤ M := rem ▸ Nat.mod_le M 3355697491520
    exact (not_lt_of_ge (by decide : 10^21 ≤ 10159311897189*2592628870713)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3386437299063*M+3 = 3355697491520*sig M := by
      change 2*(10159311897189*M)+18 = 20134184949120*sig M at he
      linarith only [he]
    have rem : M % 3355697491520 = 1066491629099 := by
      have h : 3386437299063*M+3 ≡ 0 [MOD 3355697491520] := by
        change (3386437299063*M+3)%3355697491520 = 0%3355697491520
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3386437299063*1066491629099+3 ≡ 0 [MOD 3355697491520] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3355697491520 3386437299063 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10159311897189*M < 10^21 at total
    have lower : 1066491629099 ≤ M := rem ▸ Nat.mod_le M 3355697491520
    exact (not_lt_of_ge (by decide : 10^21 ≤ 10159311897189*1066491629099)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2758577129217*M+1 = 2733210989696*sig M := by
      change 2*(24827194162953*M)+18 = 49197797814528*sig M at he
      linarith only [he]
    have rem : M % 2733210989696 = 1220599636095 := by
      have h : 2758577129217*M+1 ≡ 0 [MOD 2733210989696] := by
        change (2758577129217*M+1)%2733210989696 = 0%2733210989696
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2758577129217*1220599636095+1 ≡ 0 [MOD 2733210989696] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2733210989696 2758577129217 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 24827194162953*M < 10^21 at total
    have lower : 1220599636095 ≤ M := rem ▸ Nat.mod_le M 2733210989696
    exact (not_lt_of_ge (by decide : 10^21 ≤ 24827194162953*1220599636095)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7901687031147*M+1 = 7830360158720*sig M := by
      change 2*(71115183280323*M)+18 = 140946482856960*sig M at he
      linarith only [he]
    have rem : M % 7830360158720 = 4856185694397 := by
      have h : 7901687031147*M+1 ≡ 0 [MOD 7830360158720] := by
        change (7901687031147*M+1)%7830360158720 = 0%7830360158720
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7901687031147*4856185694397+1 ≡ 0 [MOD 7830360158720] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7830360158720 7901687031147 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 71115183280323*M < 10^21 at total
    have lower : 4856185694397 ≤ M := rem ▸ Nat.mod_le M 7830360158720
    exact (not_lt_of_ge (by decide : 10^21 ≤ 71115183280323*4856185694397)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 327288811941*M+1 = 324190053440*sig M := by
      change 2*(2945599307469*M)+18 = 5835420961920*sig M at he
      linarith only [he]
    have rem : M % 324190053440 = 86394217939 := by
      have h : 327288811941*M+1 ≡ 0 [MOD 324190053440] := by
        change (327288811941*M+1)%324190053440 = 0%324190053440
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 327288811941*86394217939+1 ≡ 0 [MOD 324190053440] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 324190053440 327288811941 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2945599307469*M < 10^21 at total
    have lower : 86394217939 ≤ M := rem ▸ Nat.mod_le M 324190053440
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2945599307469*86394217939)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2291021683587*M+1 = 2269332736000*sig M := by
      change 2*(20619195152283*M)+18 = 40847989248000*sig M at he
      linarith only [he]
    have rem : M % 2269332736000 = 689038859477 := by
      have h : 2291021683587*M+1 ≡ 0 [MOD 2269332736000] := by
        change (2291021683587*M+1)%2269332736000 = 0%2269332736000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2291021683587*689038859477+1 ≡ 0 [MOD 2269332736000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2269332736000 2291021683587 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 20619195152283*M < 10^21 at total
    have lower : 689038859477 ≤ M := rem ▸ Nat.mod_le M 2269332736000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 20619195152283*689038859477)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 94370913*((7^a*13^b*31^c*59^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
