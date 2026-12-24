import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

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

private def seed : Finset ℕ := {1,3,7,9,11,21,31,33}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 27 := by
  intro i lo hi
  change i+27 ≤ 116 at hi
  have top : i ≤ 89 := by omega
  interval_cases i
  · exact ⟨{7,9,11},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{11,21},by decide,by decide⟩
  · exact ⟨{33},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{3,11,21},by decide,by decide⟩
  · exact ⟨{3,33},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{7,31},by decide,by decide⟩
  · exact ⟨{7,11,21},by decide,by decide⟩
  · exact ⟨{9,31},by decide,by decide⟩
  · exact ⟨{9,11,21},by decide,by decide⟩
  · exact ⟨{11,31},by decide,by decide⟩
  · exact ⟨{3,9,31},by decide,by decide⟩
  · exact ⟨{11,33},by decide,by decide⟩
  · exact ⟨{3,11,31},by decide,by decide⟩
  · exact ⟨{1,3,11,31},by decide,by decide⟩
  · exact ⟨{7,9,31},by decide,by decide⟩
  · exact ⟨{7,9,11,21},by decide,by decide⟩
  · exact ⟨{7,11,31},by decide,by decide⟩
  · exact ⟨{3,7,9,31},by decide,by decide⟩
  · exact ⟨{9,11,31},by decide,by decide⟩
  · exact ⟨{21,31},by decide,by decide⟩
  · exact ⟨{1,21,31},by decide,by decide⟩
  · exact ⟨{21,33},by decide,by decide⟩
  · exact ⟨{3,21,31},by decide,by decide⟩
  · exact ⟨{1,3,21,31},by decide,by decide⟩
  · exact ⟨{3,21,33},by decide,by decide⟩
  · exact ⟨{7,9,11,31},by decide,by decide⟩
  · exact ⟨{7,21,31},by decide,by decide⟩
  · exact ⟨{1,7,21,31},by decide,by decide⟩
  · exact ⟨{9,21,31},by decide,by decide⟩
  · exact ⟨{3,7,21,31},by decide,by decide⟩
  · exact ⟨{11,21,31},by decide,by decide⟩
  · exact ⟨{31,33},by decide,by decide⟩
  · exact ⟨{11,21,33},by decide,by decide⟩
  · exact ⟨{3,11,21,31},by decide,by decide⟩
  · exact ⟨{3,31,33},by decide,by decide⟩
  · exact ⟨{7,9,21,31},by decide,by decide⟩
  · exact ⟨{1,7,9,21,31},by decide,by decide⟩
  · exact ⟨{7,11,21,31},by decide,by decide⟩
  · exact ⟨{7,31,33},by decide,by decide⟩
  · exact ⟨{9,11,21,31},by decide,by decide⟩
  · exact ⟨{9,31,33},by decide,by decide⟩
  · exact ⟨{9,11,21,33},by decide,by decide⟩
  · exact ⟨{11,31,33},by decide,by decide⟩
  · exact ⟨{3,9,31,33},by decide,by decide⟩
  · exact ⟨{3,9,11,21,33},by decide,by decide⟩
  · exact ⟨{3,11,31,33},by decide,by decide⟩
  · exact ⟨{7,9,11,21,31},by decide,by decide⟩
  · exact ⟨{7,9,31,33},by decide,by decide⟩
  · exact ⟨{7,9,11,21,33},by decide,by decide⟩
  · exact ⟨{7,11,31,33},by decide,by decide⟩
  · exact ⟨{3,7,9,31,33},by decide,by decide⟩
  · exact ⟨{9,11,31,33},by decide,by decide⟩
  · exact ⟨{21,31,33},by decide,by decide⟩
  · exact ⟨{1,21,31,33},by decide,by decide⟩
  · exact ⟨{3,9,11,31,33},by decide,by decide⟩
  · exact ⟨{3,21,31,33},by decide,by decide⟩
  · exact ⟨{1,3,21,31,33},by decide,by decide⟩

private def start : Finset ℕ := insert 93 (insert 77 (insert 63 (insert 47 (insert 37 (seed)))))
private lemma init : band start 27 := by
  refine add_band (d:=93) (by decide) ?_ (by decide)
  refine add_band (d:=77) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  refine add_band (d:=37) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 11, 21, 31, 33, 37, 47, 63, 77, 93, 99, 111, 141, 217, 231, 259, 279, 329, 333, 341, 407, 423, 517, 651, 693, 777, 987, 1023, 1147, 1221, 1457, 1551, 1739, 1953, 2331, 2387, 2849, 2961, 3069, 3441, 3619, 3663, 4371, 4653, 5217, 7161, 8029, 8547, 10199, 10323, 10857, 12173, 12617, 13113, 15651, 16027, 19129, 21483, 24087, 25641, 30597, 32571, 36519, 37851, 48081, 53909, 57387, 72261, 88319, 91791, 109557, 112189, 113553, 133903, 144243, 161727, 172161, 264957, 336567, 377363, 401709, 485181, 592999, 794871, 1009701, 1132089, 1205127, 1778997, 3396267, 4150993, 5336991, 12452979]
set_option maxRecDepth 6000 in
private lemma cert : testChain 37358937 33 27 35484327 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 37358937*(7^a*11^b*31^c*37^f*47^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 7 (1+a)*geo 11 (1+b)*geo 31 (1+c)*geo 37 (1+f)*geo 47 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*7^(1+a)*11^(1+b)*31^(1+c)*37^(1+f)*47^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*7^(1+a)*11^(1+b)*31^(1+c)*37^(1+f)) (47^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 7 47).pow_left _⟩,(by decide : Nat.Coprime 11 47).pow_left _⟩,(by decide : Nat.Coprime 31 47).pow_left _⟩,(by decide : Nat.Coprime 37 47).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*7^(1+a)*11^(1+b)*31^(1+c)) (37^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 37).pow_left _,(by decide : Nat.Coprime 7 37).pow_left _⟩,(by decide : Nat.Coprime 11 37).pow_left _⟩,(by decide : Nat.Coprime 31 37).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*7^(1+a)*11^(1+b)) (31^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 31).pow_left _,(by decide : Nat.Coprime 7 31).pow_left _⟩,(by decide : Nat.Coprime 11 31).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*7^(1+a)) (11^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 11).pow_left _,(by decide : Nat.Coprime 7 11).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 11), pp (by decide : Nat.Prime 31), pp (by decide : Nat.Prime 37), pp (by decide : Nat.Prime 47)]
  rfl
private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ u = 2 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 2 ∧ u = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 5 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 6) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 6) ∨ (a = 3 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 6)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 8, ∀ b : Fin 7, ∀ c : Fin 5, ∀ f : Fin 5, ∀ u : Fin 4, 
    D a b c f u*5764801 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*2) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*2) ∣ 5 → opts a b c f u 5) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*2) ∣ 6 → opts a b c f u 6) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*2) ∣ 26 → opts a b c f u 26) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 49 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 37358937*((7^a*11^b*31^c*37^f*47^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (37358937*((7^a*11^b*31^c*37^f*47^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (37358937*((7^a*11^b*31^c*37^f*47^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 37358937*((7^a*11^b*31^c*37^f*47^u)*M) < 10^21 at total
  have hn : 37358937*M < 10^21 := (Nat.mul_le_mul_left 37358937
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*11^b*31^c*37^f*47^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 49 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 37358937 p0 := by
    rw [show 37358937 = 3^2*7^1*11^1*31^1*37^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 49 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 37358937 p1 := by
    rw [show 37358937 = 3^2*7^1*11^1*31^1*37^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 49 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 37358937 p2 := by
    rw [show 37358937 = 3^2*7^1*11^1*31^1*37^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 49 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 37358937 p3 := by
    rw [show 37358937 = 3^2*7^1*11^1*31^1*37^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 37358937 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 1075281 := by
    by_contra! h
    have top : 2401*1075282*1075282 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 1075282 ≤ p2^a2)) (by omega : 1075282 ≤ p3^a3))
    omega
  have mx : bounded 1075281 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 1075281) a0) (bound_pwr P1 (by omega : p1 ≤ 1075281) a1)) (bound_pwr P2 (by omega : p2 ≤ 1075281) a2))
  let U := (7^a*11^b*31^c*37^f*47^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*11^b*31^c*37^f*47^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 1075281 (p3^a3) ∨ 33*p3^a3+54 ≤ 35484327*U := by
    right
    have us : 117649 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*11^b*31^c*37^f*47^u))
    have top : 117649*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 5764801 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*5764801 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*11^b*31^c*37^f*47^u ≤ 4643240 := by unfold D at lt; omega
  have ha : a < 8 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 11^b)) (by positivity : 0 < 31^c)) (by positivity : 0 < 37^f)) (by positivity : 0 < 47^u))
    omega
  have hb : b < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 11) h)) (by positivity : 0 < 31^c)) (by positivity : 0 < 37^f)) (by positivity : 0 < 47^u))
    omega
  have hc : c < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 11^b)) (Nat.pow_le_pow_right (by decide : 0 < 31) h)) (by positivity : 0 < 37^f)) (by positivity : 0 < 47^u))
    omega
  have hf : f < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 11^b)) (by positivity : 0 < 31^c)) (Nat.pow_le_pow_right (by decide : 0 < 37) h)) (by positivity : 0 < 47^u))
    omega
  have hu : u < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 11^b)) (by positivity : 0 < 31^c)) (by positivity : 0 < 37^f)) (Nat.pow_le_pow_right (by decide : 0 < 47) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 37358937)).pow_left a,(cp.of_dvd_left (by decide : 11 ∣ 37358937)).pow_left b⟩),(cp.of_dvd_left (by decide : 31 ∣ 37358937)).pow_left c⟩),(cp.of_dvd_left (by decide : 37 ∣ 37358937)).pow_left f⟩),(cp.of_dvd_left (by decide : 47 ∣ 37358937)).pow_left u⟩)⟩
  have rel : 37358937*((7^a*11^b*31^c*37^f*47^u)*M) = (5336991*(11^b*31^c*37^f*47^u)*M)*7^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (5336991*(11^b*31^c*37^f*47^u)*M) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 11 7).pow_left _,(by decide : Nat.Coprime 31 7).pow_left _⟩,(by decide : Nat.Coprime 37 7).pow_left _⟩,(by decide : Nat.Coprime 47 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 37358937)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 1075281) a) (bound_pwr (by decide : Nat.Prime 11) (by decide : 11 ≤ 1075281) b)) (bound_pwr (by decide : Nat.Prime 31) (by decide : 31 ≤ 1075281) c)) (bound_pwr (by decide : Nat.Prime 37) (by decide : 37 ≤ 1075281) f)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 1075281) u)) mx
  have bound : a0+a1+a2+a3 ≤ 7 := by
    by_contra! h
    have low : 49^8 ≤ 49^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 49^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 49 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 49 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 49 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 49 ≤ p3) a3))
    omega
  have divM : 2 ∣ sig M := by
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
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
    by_cases h1 : a1 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
    by_cases h2 : a2 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3))))
    by_cases h3 : a3 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3))
    clear tw0 tw1 tw2 tw3
    omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 37358937] at he
  change 2*(D a b c f u*M)+E = sig (D a b c f u*M) at he
  rw [sig_mul cross,sigD] at he
  by_cases ne : ¬ (E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 26)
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
    · exact ⟨{11},by decide,by decide⟩
    · exact ⟨{3,9},by decide,by decide⟩
    · exact ⟨{1,3,9},by decide,by decide⟩
    · exact ⟨{3,11},by decide,by decide⟩
    · exact ⟨{1,3,11},by decide,by decide⟩
    · exact ⟨{7,9},by decide,by decide⟩
    · exact ⟨{1,7,9},by decide,by decide⟩
    · exact ⟨{7,11},by decide,by decide⟩
    · exact ⟨{3,7,9},by decide,by decide⟩
    · exact ⟨{9,11},by decide,by decide⟩
    · exact ⟨{21},by decide,by decide⟩
    · exact ⟨{1,21},by decide,by decide⟩
    · exact ⟨{3,9,11},by decide,by decide⟩
    · exact ⟨{3,21},by decide,by decide⟩
    · exact ⟨{1,3,21},by decide,by decide⟩
    · omega
  have eq : E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 26 := not_not.mp ne
  exfalso
  obtain ⟨V,hV⟩ := divM
  have raw := he
  rw [hV,← mul_assoc (F a b c f u)] at he
  have dv : Nat.gcd (2*D a b c f u) (F a b c f u*2) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v5,v6,v26⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨f,hf⟩ ⟨u,hu⟩ lt
  have ok : opts a b c f u E := by
    rcases eq with rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v5 dv
    · exact v6 dv
    · exact v26 dv
  clear * - a b c f u E ok M total he raw V 
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 16574915049*M+1 = 32587243520*V := by
      change 2*(49724745147*M)+6 = 195523461120*V at he
      linarith only [he]
    have rem : M % 32587243520 = 25497868711 := by
      have h : 16574915049*M+1 ≡ 0 [MOD 32587243520] := by
        change (16574915049*M+1)%32587243520 = 0%32587243520
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 16574915049*25497868711+1 ≡ 0 [MOD 32587243520] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 32587243520 16574915049 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 49724745147*M < 10^21 at total
    have lower : 25497868711 ≤ M := rem ▸ Nat.mod_le M 32587243520
    exact (not_lt_of_ge (by decide : 10^21 ≤ 49724745147*25497868711)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 36613987343241*M+1 = 72017808179200*V := by
      change 2*(109841962029723*M)+6 = 432106849075200*V at he
      linarith only [he]
    have rem : M % 72017808179200 = 11586657498439 := by
      have h : 36613987343241*M+1 ≡ 0 [MOD 72017808179200] := by
        change (36613987343241*M+1)%72017808179200 = 0%72017808179200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 36613987343241*11586657498439+1 ≡ 0 [MOD 72017808179200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 72017808179200 36613987343241 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 109841962029723*M < 10^21 at total
    have lower : 11586657498439 ≤ M := rem ▸ Nat.mod_le M 72017808179200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 109841962029723*11586657498439)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 22691058702081*M+1 = 44644523622400*V := by
      change 2*(68073176106243*M)+6 = 267867141734400*V at he
      linarith only [he]
    have rem : M % 44644523622400 = 3025633498879 := by
      have h : 22691058702081*M+1 ≡ 0 [MOD 44644523622400] := by
        change (22691058702081*M+1)%44644523622400 = 0%44644523622400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 22691058702081*3025633498879+1 ≡ 0 [MOD 44644523622400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 44644523622400 22691058702081 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 68073176106243*M < 10^21 at total
    have lower : 3025633498879 ≤ M := rem ▸ Nat.mod_le M 44644523622400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 68073176106243*3025633498879)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2005564720929*M+1 = 3943080747008*V := by
      change 2*(6016694162787*M)+6 = 23658484482048*V at he
      linarith only [he]
    have rem : M % 3943080747008 = 184735941407 := by
      have h : 2005564720929*M+1 ≡ 0 [MOD 3943080747008] := by
        change (2005564720929*M+1)%3943080747008 = 0%3943080747008
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2005564720929*184735941407+1 ≡ 0 [MOD 3943080747008] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3943080747008 2005564720929 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6016694162787*M < 10^21 at total
    have lower : 184735941407 ≤ M := rem ▸ Nat.mod_le M 3943080747008
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6016694162787*184735941407)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 812170837401*M+1 = 1629362176000*V := by
      change 2*(2436512512203*M)+6 = 9776173056000*V at he
      linarith only [he]
    have rem : M % 1629362176000 = 377601325399 := by
      have h : 812170837401*M+1 ≡ 0 [MOD 1629362176000] := by
        change (812170837401*M+1)%1629362176000 = 0%1629362176000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 812170837401*377601325399+1 ≡ 0 [MOD 1629362176000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1629362176000 812170837401 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2436512512203*M < 10^21 at total
    have lower : 377601325399 ≤ M := rem ▸ Nat.mod_le M 1629362176000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2436512512203*377601325399)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 5685195861807*M+1 = 11409608637440*V := by
      change 2*(17055587585421*M)+6 = 68457651824640*V at he
      linarith only [he]
    have rem : M % 11409608637440 = 5420945671217 := by
      have h : 5685195861807*M+1 ≡ 0 [MOD 11409608637440] := by
        change (5685195861807*M+1)%11409608637440 = 0%11409608637440
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 5685195861807*5420945671217+1 ≡ 0 [MOD 11409608637440] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11409608637440 5685195861807 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 17055587585421*M < 10^21 at total
    have lower : 5420945671217 ≤ M := rem ▸ Nat.mod_le M 11409608637440
    exact (not_lt_of_ge (by decide : 10^21 ≤ 17055587585421*5420945671217)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have en : n = 37358937*((7^a*11^b*31^c*37^f*47^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
