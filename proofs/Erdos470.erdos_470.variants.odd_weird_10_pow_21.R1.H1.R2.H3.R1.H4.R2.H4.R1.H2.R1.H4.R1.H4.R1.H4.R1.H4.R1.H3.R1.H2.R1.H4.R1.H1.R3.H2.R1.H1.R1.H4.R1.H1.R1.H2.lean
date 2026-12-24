import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H1_R1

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

private def seed : Finset ℕ := {1,3,7,9,21,23}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 19 := by
  intro i lo hi
  change i+19 ≤ 64 at hi
  have top : i ≤ 45 := by omega
  interval_cases i
  · exact ⟨{3,7,9},by decide,by decide⟩
  · exact ⟨{1,3,7,9},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{1,21},by decide,by decide⟩
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{1,3,21},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{1,3,23},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,7,21},by decide,by decide⟩
  · exact ⟨{9,23},by decide,by decide⟩
  · exact ⟨{3,9,21},by decide,by decide⟩
  · exact ⟨{1,3,9,21},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{1,7,9,21},by decide,by decide⟩
  · exact ⟨{7,9,23},by decide,by decide⟩
  · exact ⟨{3,7,9,21},by decide,by decide⟩
  · exact ⟨{1,3,7,9,21},by decide,by decide⟩
  · exact ⟨{3,7,9,23},by decide,by decide⟩
  · exact ⟨{1,3,7,9,23},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{1,21,23},by decide,by decide⟩

private def start : Finset ℕ := insert 87 (insert 81 (insert 69 (insert 63 (insert 41 (insert 29 (insert 27 (seed)))))))
private lemma init : band start 19 := by
  refine add_band (d:=87) (by decide) ?_ (by decide)
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=41) (by decide) ?_ (by decide)
  refine add_band (d:=29) (by decide) ?_ (by decide)
  refine add_band (d:=27) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 21, 23, 27, 29, 41, 63, 69, 81, 87, 123, 161, 189, 203, 207, 243, 261, 287, 369, 483, 567, 609, 621, 667, 729, 783, 861, 943, 1107, 1189, 1449, 1701, 1827, 1863, 2001, 2349, 2583, 2829, 3321, 3567, 4347, 4669, 5103, 5481, 5589, 6003, 6601, 7047, 7749, 8323, 8487, 9963, 10701, 13041, 14007, 16443, 16767, 18009, 19803, 21141, 23247, 24969, 25461, 27347, 29889, 32103, 39123, 42021, 49329, 54027, 59409, 69741, 74907, 76383, 82041, 96309, 117369, 126063, 147987, 162081, 178227, 191429, 209223, 224721, 229149, 246123, 288927, 378189, 486243, 534681, 574287, 674163, 687447, 738369, 866781, 1134567, 1604043, 1722861, 2022489, 2215107, 3403701, 4812129, 5168583, 6067467, 6645321, 15505749, 19935963, 46517247]
set_option maxRecDepth 6000 in
private lemma cert : testChain 139551741 27 19 124866819 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f : ℕ) := 139551741*(7^a*23^b*29^c*41^f)
private def F (a b c f : ℕ) := geo 3 6*geo 7 (1+a)*geo 23 (1+b)*geo 29 (1+c)*geo 41 (1+f)
private lemma sigD (a b c f : ℕ) : sig (D a b c f) = F a b c f := by
  rw [show D a b c f = 3^6*7^(1+a)*23^(1+b)*29^(1+c)*41^(1+f) by unfold D; simp only [pow_add]; ring]
  have cp4 : Nat.Coprime (3^6*7^(1+a)*23^(1+b)*29^(1+c)) (41^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 41).pow_left _,(by decide : Nat.Coprime 7 41).pow_left _⟩,(by decide : Nat.Coprime 23 41).pow_left _⟩,(by decide : Nat.Coprime 29 41).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^6*7^(1+a)*23^(1+b)) (29^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 29).pow_left _,(by decide : Nat.Coprime 7 29).pow_left _⟩,(by decide : Nat.Coprime 23 29).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^6*7^(1+a)) (23^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 7 23).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^6) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 29), pp (by decide : Nat.Prime 41)]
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

private def wheel : ℕ := 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543108565790
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 647, 43 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 43 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 647^4)
    (cert : scan E 43 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 647 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 43 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 18 43 10847456640 5721621381 wheel 414850251 1205272960 0 145 = true := by decide +kernel

private def opts (a b c f E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 3 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 3 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 3 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 2 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 3 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 3 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 1 ∧ E = 14) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 2 ∧ c = 1 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 2 ∧ c = 1 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 2 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 1 ∧ f = 1 ∧ E = 14) ∨ (a = 2 ∧ b = 2 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 18)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f E : ℕ) : Decidable (opts a b c f E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 8, ∀ b : Fin 5, ∀ c : Fin 5, ∀ f : Fin 4, 
    D a b c f*3418801 < 10^21 →
    (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 2 → opts a b c f 2) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 5 → opts a b c f 5) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 6 → opts a b c f 6) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 14 → opts a b c f 14) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 15 → opts a b c f 15) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 18 → opts a b c f 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 43 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 139551741*((7^a*23^b*29^c*41^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (139551741*((7^a*23^b*29^c*41^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (139551741*((7^a*23^b*29^c*41^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 139551741*((7^a*23^b*29^c*41^f)*M) < 10^21 at total
  have hn : 139551741*M < 10^21 := (Nat.mul_le_mul_left 139551741
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*23^b*29^c*41^f))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 43 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 139551741 p0 := by
    rw [show 139551741 = 3^6*7^1*23^1*29^1*41^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 43 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 139551741 p1 := by
    rw [show 139551741 = 3^6*7^1*23^1*29^1*41^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 43 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 139551741 p2 := by
    rw [show 139551741 = 3^6*7^1*23^1*29^1*41^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 43 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 139551741 p3 := by
    rw [show 139551741 = 3^6*7^1*23^1*29^1*41^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 139551741 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 4624695 := by
    by_contra! h
    have top : 1849*4624696*4624696 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 4624696 ≤ p2^a2)) (by omega : 4624696 ≤ p3^a3))
    omega
  have mx : bounded 4624695 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 4624695) a0) (bound_pwr P1 (by omega : p1 ≤ 4624695) a1)) (bound_pwr P2 (by omega : p2 ≤ 4624695) a2))
  let U := (7^a*23^b*29^c*41^f)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*23^b*29^c*41^f)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 4624695 (p3^a3) ∨ 27*p3^a3+38 ≤ 124866819*U := by
    right
    have us : 79507 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*23^b*29^c*41^f))
    have top : 79507*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 3418801 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f*3418801 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*23^b*29^c*41^f ≤ 2095998 := by unfold D at lt; omega
  have ha : a < 8 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 23^b)) (by positivity : 0 < 29^c)) (by positivity : 0 < 41^f))
    omega
  have hb : b < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 29^c)) (by positivity : 0 < 41^f))
    omega
  have hc : c < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 23^b)) (Nat.pow_le_pow_right (by decide : 0 < 29) h)) (by positivity : 0 < 41^f))
    omega
  have hf : f < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 23^b)) (by positivity : 0 < 29^c)) (Nat.pow_le_pow_right (by decide : 0 < 41) h))
    omega
  have cross : Nat.Coprime (D a b c f) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 139551741)).pow_left a,(cp.of_dvd_left (by decide : 23 ∣ 139551741)).pow_left b⟩),(cp.of_dvd_left (by decide : 29 ∣ 139551741)).pow_left c⟩),(cp.of_dvd_left (by decide : 41 ∣ 139551741)).pow_left f⟩)⟩
  have rel : 139551741*((7^a*23^b*29^c*41^f)*M) = (19935963*(23^b*29^c*41^f)*M)*7^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (19935963*(23^b*29^c*41^f)*M) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨(by decide : Nat.Coprime 23 7).pow_left _,(by decide : Nat.Coprime 29 7).pow_left _⟩,(by decide : Nat.Coprime 41 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 139551741)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 4624695) a) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 4624695) b)) (bound_pwr (by decide : Nat.Prime 29) (by decide : 29 ≤ 4624695) c)) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 4624695) f)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 43 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 7 := by
    by_contra! h
    have low : 43^8 ≤ 43^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 43^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 43 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 43 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 43 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 43 ≤ p3) a3))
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
  rw [mul_assoc,← rel,← mul_assoc 139551741] at he
  change 2*(D a b c f*M)+E = sig (D a b c f*M) at he
  rw [sig_mul cross,sigD] at he
  by_cases ne : ¬ (E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 14 ∨ E = 15 ∨ E = 18)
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
    · exact ⟨{1,3,9},by decide,by decide⟩
    · omega
    · omega
    · exact ⟨{7,9},by decide,by decide⟩
    · exact ⟨{1,7,9},by decide,by decide⟩
    · omega
  have eq : E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 14 ∨ E = 15 ∨ E = 18 := not_not.mp ne
  exfalso
  obtain ⟨V,hV⟩ := divM
  have raw := he
  rw [hV,← mul_assoc (F a b c f)] at he
  have dv : Nat.gcd (2*D a b c f) (F a b c f*2) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v5,v6,v14,v15,v18⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨f,hf⟩ lt
  have ok : opts a b c f E := by
    rcases eq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v5 dv
    · exact v6 dv
    · exact v14 dv
    · exact v15 dv
    · exact v18 dv
  clear * - a b c f E ok M total he raw V P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 635735709*M+1 = 1205272960*V := by
      change 2*(5721621381*M)+18 = 21694913280*V at he
      linarith only [he]
    have rem : M % 1205272960 = 414850251 := by
      have h : 635735709*M+1 ≡ 0 [MOD 1205272960] := by
        change (635735709*M+1)%1205272960 = 0%1205272960
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 635735709*414850251+1 ≡ 0 [MOD 1205272960] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1205272960 635735709 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5721621381*M < 10^21 at total
    change 2*(5721621381*M)+18 = 10847456640*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 1068671726829*M+1 = 2026093225600*V := by
      change 2*(9618045541461*M)+18 = 36469678060800*V at he
      linarith only [he]
    have rem : M % 2026093225600 = 1176620040731 := by
      have h : 1068671726829*M+1 ≡ 0 [MOD 2026093225600] := by
        change (1068671726829*M+1)%2026093225600 = 0%2026093225600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1068671726829*1176620040731+1 ≡ 0 [MOD 2026093225600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2026093225600 1068671726829 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9618045541461*M < 10^21 at total
    have lower : 1176620040731 ≤ M := rem ▸ Nat.mod_le M 2026093225600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9618045541461*1176620040731)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 55309006683*M+1 = 104979274816*V := by
      change 2*(165927020049*M)+6 = 629875648896*V at he
      linarith only [he]
    have rem : M % 104979274816 = 20382193645 := by
      have h : 55309006683*M+1 ≡ 0 [MOD 104979274816] := by
        change (55309006683*M+1)%104979274816 = 0%104979274816
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 55309006683*20382193645+1 ≡ 0 [MOD 104979274816] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 104979274816 55309006683 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 165927020049*M < 10^21 at total
    have lower : 20382193645 ≤ M := rem ▸ Nat.mod_le M 104979274816
    exact (not_lt_of_ge (by decide : 10^21 ≤ 165927020049*20382193645)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 55309006683*M+3 = 104979274816*V := by
      change 2*(165927020049*M)+18 = 629875648896*V at he
      linarith only [he]
    have rem : M % 104979274816 = 61146580935 := by
      have h : 55309006683*M+3 ≡ 0 [MOD 104979274816] := by
        change (55309006683*M+3)%104979274816 = 0%104979274816
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 55309006683*61146580935+3 ≡ 0 [MOD 104979274816] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 104979274816 55309006683 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 165927020049*M < 10^21 at total
    have lower : 61146580935 ≤ M := rem ▸ Nat.mod_le M 104979274816
    exact (not_lt_of_ge (by decide : 10^21 ≤ 165927020049*61146580935)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 92974440234123*M+1 = 176472719949760*V := by
      change 2*(278923320702369*M)+6 = 1058836319698560*V at he
      linarith only [he]
    have rem : M % 176472719949760 = 108851992067613 := by
      have h : 92974440234123*M+1 ≡ 0 [MOD 176472719949760] := by
        change (92974440234123*M+1)%176472719949760 = 0%176472719949760
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 92974440234123*108851992067613+1 ≡ 0 [MOD 176472719949760] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 176472719949760 92974440234123 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 278923320702369*M < 10^21 at total
    have lower : 108851992067613 ≤ M := rem ▸ Nat.mod_le M 176472719949760
    exact (not_lt_of_ge (by decide : 10^21 ≤ 278923320702369*108851992067613)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 92974440234123*M+3 = 176472719949760*V := by
      change 2*(278923320702369*M)+18 = 1058836319698560*V at he
      linarith only [he]
    have rem : M % 176472719949760 = 150083256253079 := by
      have h : 92974440234123*M+3 ≡ 0 [MOD 176472719949760] := by
        change (92974440234123*M+3)%176472719949760 = 0%176472719949760
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 92974440234123*150083256253079+3 ≡ 0 [MOD 176472719949760] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 176472719949760 92974440234123 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 278923320702369*M < 10^21 at total
    have lower : 150083256253079 ≤ M := rem ▸ Nat.mod_le M 176472719949760
    exact (not_lt_of_ge (by decide : 10^21 ≤ 278923320702369*150083256253079)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 534653731269*M+1 = 1014839832320*V := by
      change 2*(4811883581421*M)+18 = 18267116981760*V at he
      linarith only [he]
    have rem : M % 1014839832320 = 147776130291 := by
      have h : 534653731269*M+1 ≡ 0 [MOD 1014839832320] := by
        change (534653731269*M+1)%1014839832320 = 0%1014839832320
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 534653731269*147776130291+1 ≡ 0 [MOD 1014839832320] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1014839832320 534653731269 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4811883581421*M < 10^21 at total
    have lower : 147776130291 ≤ M := rem ▸ Nat.mod_le M 1014839832320
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4811883581421*147776130291)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 46514874620403*M+1 = 88291185939136*V := by
      change 2*(139544623861209*M)+6 = 529747115634816*V at he
      linarith only [he]
    have rem : M % 88291185939136 = 18916375470469 := by
      have h : 46514874620403*M+1 ≡ 0 [MOD 88291185939136] := by
        change (46514874620403*M+1)%88291185939136 = 0%88291185939136
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 46514874620403*18916375470469+1 ≡ 0 [MOD 88291185939136] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 88291185939136 46514874620403 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 139544623861209*M < 10^21 at total
    have lower : 18916375470469 ≤ M := rem ▸ Nat.mod_le M 88291185939136
    exact (not_lt_of_ge (by decide : 10^21 ≤ 139544623861209*18916375470469)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 46514874620403*M+3 = 88291185939136*V := by
      change 2*(139544623861209*M)+18 = 529747115634816*V at he
      linarith only [he]
    have rem : M % 88291185939136 = 56749126411407 := by
      have h : 46514874620403*M+3 ≡ 0 [MOD 88291185939136] := by
        change (46514874620403*M+3)%88291185939136 = 0%88291185939136
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 46514874620403*56749126411407+3 ≡ 0 [MOD 88291185939136] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 88291185939136 46514874620403 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 139544623861209*M < 10^21 at total
    have lower : 56749126411407 ≤ M := rem ▸ Nat.mod_le M 88291185939136
    exact (not_lt_of_ge (by decide : 10^21 ≤ 139544623861209*56749126411407)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 545188780161*M+1 = 1036670338808*V := by
      change 2*(3816321461127*M)+14 = 14513384743312*V at he
      linarith only [he]
    have rem : M % 1036670338808 = 668077578351 := by
      have h : 545188780161*M+1 ≡ 0 [MOD 1036670338808] := by
        change (545188780161*M+1)%1036670338808 = 0%1036670338808
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 545188780161*668077578351+1 ≡ 0 [MOD 1036670338808] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1036670338808 545188780161 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3816321461127*M < 10^21 at total
    have lower : 668077578351 ≤ M := rem ▸ Nat.mod_le M 1036670338808
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3816321461127*668077578351)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 336304190061*M+1 = 638794668800*V := by
      change 2*(3026737710549*M)+18 = 11498304038400*V at he
      linarith only [he]
    have rem : M % 638794668800 = 411595804059 := by
      have h : 336304190061*M+1 ≡ 0 [MOD 638794668800] := by
        change (336304190061*M+1)%638794668800 = 0%638794668800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 336304190061*411595804059+1 ≡ 0 [MOD 638794668800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 638794668800 336304190061 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3026737710549*M < 10^21 at total
    have lower : 411595804059 ≤ M := rem ▸ Nat.mod_le M 638794668800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3026737710549*411595804059)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 29258464535307*M+1 = 55639015652480*V := by
      change 2*(87775393605921*M)+6 = 333834093914880*V at he
      linarith only [he]
    have rem : M % 55639015652480 = 15285140011997 := by
      have h : 29258464535307*M+1 ≡ 0 [MOD 55639015652480] := by
        change (29258464535307*M+1)%55639015652480 = 0%55639015652480
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 29258464535307*15285140011997+1 ≡ 0 [MOD 55639015652480] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 55639015652480 29258464535307 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 87775393605921*M < 10^21 at total
    have lower : 15285140011997 ≤ M := rem ▸ Nat.mod_le M 55639015652480
    exact (not_lt_of_ge (by decide : 10^21 ≤ 87775393605921*15285140011997)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 29258464535307*M+3 = 55639015652480*V := by
      change 2*(87775393605921*M)+18 = 333834093914880*V at he
      linarith only [he]
    have rem : M % 55639015652480 = 45855420035991 := by
      have h : 29258464535307*M+3 ≡ 0 [MOD 55639015652480] := by
        change (29258464535307*M+3)%55639015652480 = 0%55639015652480
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 29258464535307*45855420035991+3 ≡ 0 [MOD 55639015652480] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 55639015652480 29258464535307 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 87775393605921*M < 10^21 at total
    have lower : 45855420035991 ≤ M := rem ▸ Nat.mod_le M 55639015652480
    exact (not_lt_of_ge (by decide : 10^21 ≤ 87775393605921*45855420035991)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 23204989114209*M+1 = 44076982806320*V := by
      change 2*(69614967342627*M)+6 = 264461896837920*V at he
      linarith only [he]
    have rem : M % 44076982806320 = 40919388109951 := by
      have h : 23204989114209*M+1 ≡ 0 [MOD 44076982806320] := by
        change (23204989114209*M+1)%44076982806320 = 0%44076982806320
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 23204989114209*40919388109951+1 ≡ 0 [MOD 44076982806320] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 44076982806320 23204989114209 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 69614967342627*M < 10^21 at total
    have lower : 40919388109951 ≤ M := rem ▸ Nat.mod_le M 44076982806320
    exact (not_lt_of_ge (by decide : 10^21 ≤ 69614967342627*40919388109951)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 23204989114209*M+3 = 44076982806320*V := by
      change 2*(69614967342627*M)+18 = 264461896837920*V at he
      linarith only [he]
    have rem : M % 44076982806320 = 34604198717213 := by
      have h : 23204989114209*M+3 ≡ 0 [MOD 44076982806320] := by
        change (23204989114209*M+3)%44076982806320 = 0%44076982806320
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 23204989114209*34604198717213+3 ≡ 0 [MOD 44076982806320] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 44076982806320 23204989114209 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 69614967342627*M < 10^21 at total
    have lower : 34604198717213 ≤ M := rem ▸ Nat.mod_le M 44076982806320
    exact (not_lt_of_ge (by decide : 10^21 ≤ 69614967342627*34604198717213)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 129054348927*M+1 = 249325777688*V := by
      change 2*(1161489140343*M)+18 = 4487863998384*V at he
      linarith only [he]
    have rem : M % 249325777688 = 188699696961 := by
      have h : 129054348927*M+1 ≡ 0 [MOD 249325777688] := by
        change (129054348927*M+1)%249325777688 = 0%249325777688
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 129054348927*188699696961+1 ≡ 0 [MOD 249325777688] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 249325777688 129054348927 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1161489140343*M < 10^21 at total
    have lower : 188699696961 ≤ M := rem ▸ Nat.mod_le M 249325777688
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1161489140343*188699696961)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 31151049741*M+1 = 60263648000*V := by
      change 2*(280359447669*M)+18 = 1084745664000*V at he
      linarith only [he]
    have rem : M % 60263648000 = 48243982139 := by
      have h : 31151049741*M+1 ≡ 0 [MOD 60263648000] := by
        change (31151049741*M+1)%60263648000 = 0%60263648000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 31151049741*48243982139+1 ≡ 0 [MOD 60263648000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 60263648000 31151049741 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 280359447669*M < 10^21 at total
    have lower : 48243982139 ≤ M := rem ▸ Nat.mod_le M 60263648000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 280359447669*48243982139)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2710141327467*M+1 = 5248963740800*V := by
      change 2*(8130423982401*M)+6 = 31493782444800*V at he
      linarith only [he]
    have rem : M % 5248963740800 = 2063580078397 := by
      have h : 2710141327467*M+1 ≡ 0 [MOD 5248963740800] := by
        change (2710141327467*M+1)%5248963740800 = 0%5248963740800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2710141327467*2063580078397+1 ≡ 0 [MOD 5248963740800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5248963740800 2710141327467 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8130423982401*M < 10^21 at total
    have lower : 2063580078397 ≤ M := rem ▸ Nat.mod_le M 5248963740800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8130423982401*2063580078397)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2710141327467*M+3 = 5248963740800*V := by
      change 2*(8130423982401*M)+18 = 31493782444800*V at he
      linarith only [he]
    have rem : M % 5248963740800 = 941776494391 := by
      have h : 2710141327467*M+3 ≡ 0 [MOD 5248963740800] := by
        change (2710141327467*M+3)%5248963740800 = 0%5248963740800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2710141327467*941776494391+3 ≡ 0 [MOD 5248963740800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5248963740800 2710141327467 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8130423982401*M < 10^21 at total
    have lower : 941776494391 ≤ M := rem ▸ Nat.mod_le M 5248963740800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8130423982401*941776494391)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 26198032832181*M+1 = 50741991616000*V := by
      change 2*(235782295489629*M)+18 = 913355849088000*V at he
      linarith only [he]
    have rem : M % 50741991616000 = 44200326087779 := by
      have h : 26198032832181*M+1 ≡ 0 [MOD 50741991616000] := by
        change (26198032832181*M+1)%50741991616000 = 0%50741991616000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26198032832181*44200326087779+1 ≡ 0 [MOD 50741991616000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 50741991616000 26198032832181 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 235782295489629*M < 10^21 at total
    have lower : 44200326087779 ≤ M := rem ▸ Nat.mod_le M 50741991616000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 235782295489629*44200326087779)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 26714250227889*M+1 = 51833516940400*V := by
      change 2*(186999751595223*M)+14 = 725669237165600*V at he
      linarith only [he]
    have rem : M % 51833516940400 = 3737184840991 := by
      have h : 26714250227889*M+1 ≡ 0 [MOD 51833516940400] := by
        change (26714250227889*M+1)%51833516940400 = 0%51833516940400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26714250227889*3737184840991+1 ≡ 0 [MOD 51833516940400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 51833516940400 26714250227889 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 186999751595223*M < 10^21 at total
    have lower : 3737184840991 ≤ M := rem ▸ Nat.mod_le M 51833516940400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 186999751595223*3737184840991)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 16478905312989*M+1 = 31939733440000*V := by
      change 2*(148310147816901*M)+18 = 574915201920000*V at he
      linarith only [he]
    have rem : M % 31939733440000 = 23383070142091 := by
      have h : 16478905312989*M+1 ≡ 0 [MOD 31939733440000] := by
        change (16478905312989*M+1)%31939733440000 = 0%31939733440000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 16478905312989*23383070142091+1 ≡ 0 [MOD 31939733440000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 31939733440000 16478905312989 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 148310147816901*M < 10^21 at total
    have lower : 23383070142091 ≤ M := rem ▸ Nat.mod_le M 31939733440000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 148310147816901*23383070142091)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 218057348187*M+1 = 421996195120*V := by
      change 2*(1962516133683*M)+18 = 7595931512160*V at he
      linarith only [he]
    have rem : M % 421996195120 = 85213217117 := by
      have h : 218057348187*M+1 ≡ 0 [MOD 421996195120] := by
        change (218057348187*M+1)%421996195120 = 0%421996195120
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 218057348187*85213217117+1 ≡ 0 [MOD 421996195120] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 421996195120 218057348187 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1962516133683*M < 10^21 at total
    have lower : 85213217117 ≤ M := rem ▸ Nat.mod_le M 421996195120
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1962516133683*85213217117)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 18970989292269*M+1 = 36755868594952*V := by
      change 2*(56912967876807*M)+6 = 220535211569712*V at he
      linarith only [he]
    have rem : M % 36755868594952 = 35993374481219 := by
      have h : 18970989292269*M+1 ≡ 0 [MOD 36755868594952] := by
        change (18970989292269*M+1)%36755868594952 = 0%36755868594952
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 18970989292269*35993374481219+1 ≡ 0 [MOD 36755868594952] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 36755868594952 18970989292269 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 56912967876807*M < 10^21 at total
    have lower : 35993374481219 ≤ M := rem ▸ Nat.mod_le M 36755868594952
    exact (not_lt_of_ge (by decide : 10^21 ≤ 56912967876807*35993374481219)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 18970989292269*M+3 = 36755868594952*V := by
      change 2*(56912967876807*M)+18 = 220535211569712*V at he
      linarith only [he]
    have rem : M % 36755868594952 = 34468386253753 := by
      have h : 18970989292269*M+3 ≡ 0 [MOD 36755868594952] := by
        change (18970989292269*M+3)%36755868594952 = 0%36755868594952
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 18970989292269*34468386253753+3 ≡ 0 [MOD 36755868594952] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 36755868594952 18970989292269 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 56912967876807*M < 10^21 at total
    have lower : 34468386253753 ≤ M := rem ▸ Nat.mod_le M 36755868594952
    exact (not_lt_of_ge (by decide : 10^21 ≤ 56912967876807*34468386253753)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have eq0 : 6 = e0 := g0 rfl
  subst e0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 139551741*((7^a*23^b*29^c*41^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
