import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H2_R1_H3_R1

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

private def start : Finset ℕ := insert 87 (insert 81 (insert 69 (insert 63 (insert 31 (insert 29 (insert 27 (seed)))))))
private lemma init : band start 19 := by
  refine add_band (d:=87) (by decide) ?_ (by decide)
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=31) (by decide) ?_ (by decide)
  refine add_band (d:=29) (by decide) ?_ (by decide)
  refine add_band (d:=27) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 21, 23, 27, 29, 31, 63, 69, 81, 87, 93, 161, 189, 203, 207, 217, 243, 261, 279, 483, 567, 609, 621, 651, 667, 713, 729, 783, 837, 899, 1449, 1701, 1827, 1863, 1953, 2001, 2139, 2187, 2349, 2511, 2697, 4347, 4669, 4991, 5103, 5481, 5589, 5859, 6003, 6293, 6417, 6561, 7047, 7533, 8091, 13041, 14007, 14973, 15309, 16443, 16767, 17577, 18009, 18879, 19251, 19683, 20677, 21141, 22599, 24273, 39123, 42021, 44919, 45927, 49329, 50301, 52731, 54027, 56637, 57753, 62031, 63423, 67797, 72819, 117369, 126063, 134757, 137781, 144739, 147987, 150903, 158193, 162081, 169911, 173259, 186093, 190269, 203391, 218457, 352107, 378189, 404271, 434217, 443961, 452709, 474579, 486243, 509733, 519777, 558279, 570807, 610173, 655371, 1056321, 1134567, 1212813, 1302651, 1331883, 1423737, 1458729, 1529199, 1559331, 1674837, 1966113, 3168963, 3403701, 3638439, 3907953, 3995649, 4271211, 4376187, 4587597, 4677993, 5024511, 5898339, 10211103, 10915317, 11723859, 13128561, 13762791, 14033979, 15073533, 17695017, 30633309, 32745951, 35171577, 41288373, 45220599, 91899927, 98237853, 105514731, 123865119, 135661797, 316544193, 406985391, 949632579]
set_option maxRecDepth 6000 in
private lemma cert : testChain 2848897737 27 19 2592965943 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f : ℕ) := 2848897737*(7^a*23^b*29^c*31^f)
private def F (a b c f : ℕ) := geo 3 9*geo 7 (1+a)*geo 23 (1+b)*geo 29 (1+c)*geo 31 (1+f)
private lemma sigD (a b c f : ℕ) : sig (D a b c f) = F a b c f := by
  rw [show D a b c f = 3^9*7^(1+a)*23^(1+b)*29^(1+c)*31^(1+f) by unfold D; simp only [pow_add]; ring]
  have cp4 : Nat.Coprime (3^9*7^(1+a)*23^(1+b)*29^(1+c)) (31^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 31).pow_left _,(by decide : Nat.Coprime 7 31).pow_left _⟩,(by decide : Nat.Coprime 23 31).pow_left _⟩,(by decide : Nat.Coprime 29 31).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^9*7^(1+a)*23^(1+b)) (29^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 29).pow_left _,(by decide : Nat.Coprime 7 29).pow_left _⟩,(by decide : Nat.Coprime 23 29).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^9*7^(1+a)) (23^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 7 23).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^9) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 29), pp (by decide : Nat.Prime 31)]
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

private def wheel : ℕ := 966072792968730392469808457293115512631823389063740729669105567800949116207463778390037151787554327449441727696753366072621399640939346621296908804873224246143119787456062236904853095635714696510216979282054140438332660563404160437741749275827301251463688094370917827835643040854008553610392106023754728254960143594960730
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 771, 33 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 33 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 771^4)
    (cert : scan E 33 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 771 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 33 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 18 33 5441863680 2848897737 wheel 164693183 604651520 0 581 = true := by decide +kernel

private def opts (a b c f E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 2 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 3 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 2 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 2 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 2 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 3 ∧ f = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 3 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ E = 14) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 2 ∧ c = 1 ∧ f = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 2 ∧ c = 1 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 2 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 3 ∧ f = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 2 ∧ c = 1 ∧ f = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 2 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 2 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ E = 14) ∨ (a = 2 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 2 ∧ f = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ E = 14) ∨ (a = 3 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 4 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ E = 18) ∨ (a = 6 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ E = 18)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f E : ℕ) : Decidable (opts a b c f E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 7, ∀ b : Fin 5, ∀ c : Fin 4, ∀ f : Fin 4, 
    D a b c f*1185921 < 10^21 →
    (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 2 → opts a b c f 2) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 5 → opts a b c f 5) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 6 → opts a b c f 6) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 14 → opts a b c f 14) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 15 → opts a b c f 15) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 18 → opts a b c f 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 33 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 2848897737*((7^a*23^b*29^c*31^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (2848897737*((7^a*23^b*29^c*31^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (2848897737*((7^a*23^b*29^c*31^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 2848897737*((7^a*23^b*29^c*31^f)*M) < 10^21 at total
  have hn : 2848897737*M < 10^21 := (Nat.mul_le_mul_left 2848897737
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*23^b*29^c*31^f))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 33 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 2848897737 p0 := by
    rw [show 2848897737 = 3^9*7^1*23^1*29^1*31^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 9,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 33 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 2848897737 p1 := by
    rw [show 2848897737 = 3^9*7^1*23^1*29^1*31^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 9,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 33 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 2848897737 p2 := by
    rw [show 2848897737 = 3^9*7^1*23^1*29^1*31^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 9,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 33 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 2848897737 p3 := by
    rw [show 2848897737 = 3^9*7^1*23^1*29^1*31^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 9,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 2848897737 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 96035774 := by
    by_contra! h
    have top : 1089*96035775*96035775 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 96035775 ≤ p2^a2)) (by omega : 96035775 ≤ p3^a3))
    omega
  have mx : bounded 96035774 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 96035774) a0) (bound_pwr P1 (by omega : p1 ≤ 96035774) a1)) (bound_pwr P2 (by omega : p2 ≤ 96035774) a2))
  let U := (7^a*23^b*29^c*31^f)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*23^b*29^c*31^f)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 96035774 (p3^a3) ∨ 27*p3^a3+38 ≤ 2592965943*U := by
    right
    have us : 35937 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*23^b*29^c*31^f))
    have top : 35937*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 1185921 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f*1185921 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*23^b*29^c*31^f ≤ 295983 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 23^b)) (by positivity : 0 < 29^c)) (by positivity : 0 < 31^f))
    omega
  have hb : b < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 29^c)) (by positivity : 0 < 31^f))
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 23^b)) (Nat.pow_le_pow_right (by decide : 0 < 29) h)) (by positivity : 0 < 31^f))
    omega
  have hf : f < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 23^b)) (by positivity : 0 < 29^c)) (Nat.pow_le_pow_right (by decide : 0 < 31) h))
    omega
  have cross : Nat.Coprime (D a b c f) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 2848897737)).pow_left a,(cp.of_dvd_left (by decide : 23 ∣ 2848897737)).pow_left b⟩),(cp.of_dvd_left (by decide : 29 ∣ 2848897737)).pow_left c⟩),(cp.of_dvd_left (by decide : 31 ∣ 2848897737)).pow_left f⟩)⟩
  have rel : 2848897737*((7^a*23^b*29^c*31^f)*M) = (406985391*(23^b*29^c*31^f)*M)*7^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (406985391*(23^b*29^c*31^f)*M) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨(by decide : Nat.Coprime 23 7).pow_left _,(by decide : Nat.Coprime 29 7).pow_left _⟩,(by decide : Nat.Coprime 31 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 2848897737)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 96035774) a) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 96035774) b)) (bound_pwr (by decide : Nat.Prime 29) (by decide : 29 ≤ 96035774) c)) (bound_pwr (by decide : Nat.Prime 31) (by decide : 31 ≤ 96035774) f)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 33 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 7 := by
    by_contra! h
    have low : 33^8 ≤ 33^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 33^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 33 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 33 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 33 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 33 ≤ p3) a3))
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
  rw [mul_assoc,← rel,← mul_assoc 2848897737] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 316544193*M+1 = 604651520*V := by
      change 2*(2848897737*M)+18 = 10883727360*V at he
      linarith only [he]
    have rem : M % 604651520 = 164693183 := by
      have h : 316544193*M+1 ≡ 0 [MOD 604651520] := by
        change (316544193*M+1)%604651520 = 0%604651520
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 316544193*164693183+1 ≡ 0 [MOD 604651520] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 604651520 316544193 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2848897737*M < 10^21 at total
    change 2*(2848897737*M)+18 = 5441863680*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 304198969473*M+1 = 581674762240*V := by
      change 2*(2737790725257*M)+18 = 10470145720320*V at he
      linarith only [he]
    have rem : M % 581674762240 = 21714774143 := by
      have h : 304198969473*M+1 ≡ 0 [MOD 581674762240] := by
        change (304198969473*M+1)%581674762240 = 0%581674762240
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 304198969473*21714774143+1 ≡ 0 [MOD 581674762240] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 581674762240 304198969473 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2737790725257*M < 10^21 at total
    have lower : 21714774143 ≤ M := rem ▸ Nat.mod_le M 581674762240
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2737790725257*21714774143)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9430168053663*M+1 = 18031936524800*V := by
      change 2*(84871512482967*M)+18 = 324574857446400*V at he
      linarith only [he]
    have rem : M % 18031936524800 = 1524441811873 := by
      have h : 9430168053663*M+1 ≡ 0 [MOD 18031936524800] := by
        change (9430168053663*M+1)%18031936524800 = 0%18031936524800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9430168053663*1524441811873+1 ≡ 0 [MOD 18031936524800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 18031936524800 9430168053663 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 84871512482967*M < 10^21 at total
    have lower : 1524441811873 ≤ M := rem ▸ Nat.mod_le M 18031936524800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 84871512482967*1524441811873)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 27539344791*M+1 = 52665147392*V := by
      change 2*(82618034373*M)+6 = 315990884352*V at he
      linarith only [he]
    have rem : M % 52665147392 = 26507869657 := by
      have h : 27539344791*M+1 ≡ 0 [MOD 52665147392] := by
        change (27539344791*M+1)%52665147392 = 0%52665147392
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 27539344791*26507869657+1 ≡ 0 [MOD 52665147392] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 52665147392 27539344791 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 82618034373*M < 10^21 at total
    have lower : 26507869657 ≤ M := rem ▸ Nat.mod_le M 52665147392
    exact (not_lt_of_ge (by decide : 10^21 ≤ 82618034373*26507869657)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 27539344791*M+3 = 52665147392*V := by
      change 2*(82618034373*M)+18 = 315990884352*V at he
      linarith only [he]
    have rem : M % 52665147392 = 26858461579 := by
      have h : 27539344791*M+3 ≡ 0 [MOD 52665147392] := by
        change (27539344791*M+3)%52665147392 = 0%52665147392
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 27539344791*26858461579+3 ≡ 0 [MOD 52665147392] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 52665147392 27539344791 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 82618034373*M < 10^21 at total
    have lower : 26858461579 ≤ M := rem ▸ Nat.mod_le M 52665147392
    exact (not_lt_of_ge (by decide : 10^21 ≤ 82618034373*26858461579)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 284573229507*M+1 = 544755118336*V := by
      change 2*(2561159065563*M)+18 = 9805592130048*V at he
      linarith only [he]
    have rem : M % 544755118336 = 501610021141 := by
      have h : 284573229507*M+1 ≡ 0 [MOD 544755118336] := by
        change (284573229507*M+1)%544755118336 = 0%544755118336
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 284573229507*501610021141+1 ≡ 0 [MOD 544755118336] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 544755118336 284573229507 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2561159065563*M < 10^21 at total
    have lower : 501610021141 ≤ M := rem ▸ Nat.mod_le M 544755118336
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2561159065563*501610021141)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 26465310344151*M+1 = 50663871791104*V := by
      change 2*(79395931032453*M)+6 = 303983230746624*V at he
      linarith only [he]
    have rem : M % 50663871791104 = 45770698874905 := by
      have h : 26465310344151*M+1 ≡ 0 [MOD 50663871791104] := by
        change (26465310344151*M+1)%50663871791104 = 0%50663871791104
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26465310344151*45770698874905+1 ≡ 0 [MOD 50663871791104] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 50663871791104 26465310344151 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 79395931032453*M < 10^21 at total
    have lower : 45770698874905 ≤ M := rem ▸ Nat.mod_le M 50663871791104
    exact (not_lt_of_ge (by decide : 10^21 ≤ 79395931032453*45770698874905)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 26465310344151*M+3 = 50663871791104*V := by
      change 2*(79395931032453*M)+18 = 303983230746624*V at he
      linarith only [he]
    have rem : M % 50663871791104 = 35984353042507 := by
      have h : 26465310344151*M+3 ≡ 0 [MOD 50663871791104] := by
        change (26465310344151*M+3)%50663871791104 = 0%50663871791104
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26465310344151*35984353042507+3 ≡ 0 [MOD 50663871791104] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 50663871791104 26465310344151 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 79395931032453*M < 10^21 at total
    have lower : 35984353042507 ≤ M := rem ▸ Nat.mod_le M 50663871791104
    exact (not_lt_of_ge (by decide : 10^21 ≤ 79395931032453*35984353042507)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 266213666313*M+1 = 509116579840*V := by
      change 2*(2395922996817*M)+18 = 9164098437120*V at he
      linarith only [he]
    have rem : M % 509116579840 = 295222558663 := by
      have h : 266213666313*M+1 ≡ 0 [MOD 509116579840] := by
        change (266213666313*M+1)%509116579840 = 0%509116579840
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 266213666313*295222558663+1 ≡ 0 [MOD 509116579840] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 509116579840 266213666313 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2395922996817*M < 10^21 at total
    have lower : 295222558663 ≤ M := rem ▸ Nat.mod_le M 509116579840
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2395922996817*295222558663)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 23160588969231*M+1 = 44293202911232*V := by
      change 2*(69481766907693*M)+6 = 265759217467392*V at he
      linarith only [he]
    have rem : M % 44293202911232 = 9476106630673 := by
      have h : 23160588969231*M+1 ≡ 0 [MOD 44293202911232] := by
        change (23160588969231*M+1)%44293202911232 = 0%44293202911232
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 23160588969231*9476106630673+1 ≡ 0 [MOD 44293202911232] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 44293202911232 23160588969231 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 69481766907693*M < 10^21 at total
    have lower : 9476106630673 ≤ M := rem ▸ Nat.mod_le M 44293202911232
    exact (not_lt_of_ge (by decide : 10^21 ≤ 69481766907693*9476106630673)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 23160588969231*M+3 = 44293202911232*V := by
      change 2*(69481766907693*M)+18 = 265759217467392*V at he
      linarith only [he]
    have rem : M % 44293202911232 = 28428319892019 := by
      have h : 23160588969231*M+3 ≡ 0 [MOD 44293202911232] := by
        change (23160588969231*M+3)%44293202911232 = 0%44293202911232
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 23160588969231*28428319892019+3 ≡ 0 [MOD 44293202911232] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 44293202911232 23160588969231 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 69481766907693*M < 10^21 at total
    have lower : 28428319892019 ≤ M := rem ▸ Nat.mod_le M 44293202911232
    exact (not_lt_of_ge (by decide : 10^21 ≤ 69481766907693*28428319892019)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 271459255797*M+1 = 520068330496*V := by
      change 2*(1900214790579*M)+14 = 7280956626944*V at he
      linarith only [he]
    have rem : M % 520068330496 = 74149703075 := by
      have h : 271459255797*M+1 ≡ 0 [MOD 520068330496] := by
        change (271459255797*M+1)%520068330496 = 0%520068330496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 271459255797*74149703075+1 ≡ 0 [MOD 520068330496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 520068330496 271459255797 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1900214790579*M < 10^21 at total
    have lower : 74149703075 ≤ M := rem ▸ Nat.mod_le M 520068330496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1900214790579*74149703075)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 167451878097*M+1 = 320465305600*V := by
      change 2*(1507066902873*M)+18 = 5768375500800*V at he
      linarith only [he]
    have rem : M % 320465305600 = 88375445967 := by
      have h : 167451878097*M+1 ≡ 0 [MOD 320465305600] := by
        change (167451878097*M+1)%320465305600 = 0%320465305600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 167451878097*88375445967+1 ≡ 0 [MOD 320465305600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 320465305600 167451878097 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1507066902873*M < 10^21 at total
    have lower : 88375445967 ≤ M := rem ▸ Nat.mod_le M 320465305600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1507066902873*88375445967)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 14568313394439*M+1 = 27912528117760*V := by
      change 2*(43704940183317*M)+6 = 167475168706560*V at he
      linarith only [he]
    have rem : M % 27912528117760 = 19369275848521 := by
      have h : 14568313394439*M+1 ≡ 0 [MOD 27912528117760] := by
        change (14568313394439*M+1)%27912528117760 = 0%27912528117760
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 14568313394439*19369275848521+1 ≡ 0 [MOD 27912528117760] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 27912528117760 14568313394439 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 43704940183317*M < 10^21 at total
    have lower : 19369275848521 ≤ M := rem ▸ Nat.mod_le M 27912528117760
    exact (not_lt_of_ge (by decide : 10^21 ≤ 43704940183317*19369275848521)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 14568313394439*M+3 = 27912528117760*V := by
      change 2*(43704940183317*M)+18 = 167475168706560*V at he
      linarith only [he]
    have rem : M % 27912528117760 = 2282771310043 := by
      have h : 14568313394439*M+3 ≡ 0 [MOD 27912528117760] := by
        change (14568313394439*M+3)%27912528117760 = 0%27912528117760
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 14568313394439*2282771310043+3 ≡ 0 [MOD 27912528117760] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 27912528117760 14568313394439 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 43704940183317*M < 10^21 at total
    have lower : 2282771310043 ≤ M := rem ▸ Nat.mod_le M 27912528117760
    exact (not_lt_of_ge (by decide : 10^21 ≤ 43704940183317*2282771310043)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11554179588693*M+1 = 22112181667840*V := by
      change 2*(34662538766079*M)+6 = 132673090007040*V at he
      linarith only [he]
    have rem : M % 22112181667840 = 21819766140163 := by
      have h : 11554179588693*M+1 ≡ 0 [MOD 22112181667840] := by
        change (11554179588693*M+1)%22112181667840 = 0%22112181667840
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11554179588693*21819766140163+1 ≡ 0 [MOD 22112181667840] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 22112181667840 11554179588693 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 34662538766079*M < 10^21 at total
    have lower : 21819766140163 ≤ M := rem ▸ Nat.mod_le M 22112181667840
    exact (not_lt_of_ge (by decide : 10^21 ≤ 34662538766079*21819766140163)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11554179588693*M+3 = 22112181667840*V := by
      change 2*(34662538766079*M)+18 = 132673090007040*V at he
      linarith only [he]
    have rem : M % 22112181667840 = 21234935084809 := by
      have h : 11554179588693*M+3 ≡ 0 [MOD 22112181667840] := by
        change (11554179588693*M+3)%22112181667840 = 0%22112181667840
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11554179588693*21234935084809+3 ≡ 0 [MOD 22112181667840] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 22112181667840 11554179588693 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 34662538766079*M < 10^21 at total
    have lower : 21234935084809 ≤ M := rem ▸ Nat.mod_le M 22112181667840
    exact (not_lt_of_ge (by decide : 10^21 ≤ 34662538766079*21234935084809)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 64258471179*M+1 = 125079725056*V := by
      change 2*(578326240611*M)+18 = 2251435051008*V at he
      linarith only [he]
    have rem : M % 125079725056 = 112929014109 := by
      have h : 64258471179*M+1 ≡ 0 [MOD 125079725056] := by
        change (64258471179*M+1)%125079725056 = 0%125079725056
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 64258471179*112929014109+1 ≡ 0 [MOD 125079725056] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 125079725056 64258471179 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 578326240611*M < 10^21 at total
    have lower : 112929014109 ≤ M := rem ▸ Nat.mod_le M 125079725056
    exact (not_lt_of_ge (by decide : 10^21 ≤ 578326240611*112929014109)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 61752390803019*M+1 = 120326695503872*V := by
      change 2*(555771517227171*M)+18 = 2165880519069696*V at he
      linarith only [he]
    have rem : M % 120326695503872 = 6045333859485 := by
      have h : 61752390803019*M+1 ≡ 0 [MOD 120326695503872] := by
        change (61752390803019*M+1)%120326695503872 = 0%120326695503872
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 61752390803019*6045333859485+1 ≡ 0 [MOD 120326695503872] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 120326695503872 61752390803019 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 555771517227171*M < 10^21 at total
    have lower : 6045333859485 ≤ M := rem ▸ Nat.mod_le M 120326695503872
    exact (not_lt_of_ge (by decide : 10^21 ≤ 555771517227171*6045333859485)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 54041374261539*M+1 = 105196356914176*V := by
      change 2*(486372368353851*M)+18 = 1893534424455168*V at he
      linarith only [he]
    have rem : M % 105196356914176 = 26998740063605 := by
      have h : 54041374261539*M+1 ≡ 0 [MOD 105196356914176] := by
        change (54041374261539*M+1)%105196356914176 = 0%105196356914176
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 54041374261539*26998740063605+1 ≡ 0 [MOD 105196356914176] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 105196356914176 54041374261539 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 486372368353851*M < 10^21 at total
    have lower : 26998740063605 ≤ M := rem ▸ Nat.mod_le M 105196356914176
    exact (not_lt_of_ge (by decide : 10^21 ≤ 486372368353851*26998740063605)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 33992731253691*M+1 = 66292254279680*V := by
      change 2*(305934581283219*M)+18 = 1193260577034240*V at he
      linarith only [he]
    have rem : M % 66292254279680 = 63129298452109 := by
      have h : 33992731253691*M+1 ≡ 0 [MOD 66292254279680] := by
        change (33992731253691*M+1)%66292254279680 = 0%66292254279680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 33992731253691*63129298452109+1 ≡ 0 [MOD 66292254279680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 66292254279680 33992731253691 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 305934581283219*M < 10^21 at total
    have lower : 63129298452109 ≤ M := rem ▸ Nat.mod_le M 66292254279680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 305934581283219*63129298452109)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 26959752373617*M+1 = 52516431461120*V := by
      change 2*(242637771362553*M)+18 = 945295766300160*V at he
      linarith only [he]
    have rem : M % 52516431461120 = 8166747185007 := by
      have h : 26959752373617*M+1 ≡ 0 [MOD 52516431461120] := by
        change (26959752373617*M+1)%52516431461120 = 0%52516431461120
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26959752373617*8166747185007+1 ≡ 0 [MOD 52516431461120] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 52516431461120 26959752373617 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 242637771362553*M < 10^21 at total
    have lower : 8166747185007 ≤ M := rem ▸ Nat.mod_le M 52516431461120
    exact (not_lt_of_ge (by decide : 10^21 ≤ 242637771362553*8166747185007)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 15510665457*M+1 = 30232576000*V := by
      change 2*(139595989113*M)+18 = 544186368000*V at he
      linarith only [he]
    have rem : M % 30232576000 = 10961127407 := by
      have h : 15510665457*M+1 ≡ 0 [MOD 30232576000] := by
        change (15510665457*M+1)%30232576000 = 0%30232576000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 15510665457*10961127407+1 ≡ 0 [MOD 30232576000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 30232576000 15510665457 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 139595989113*M < 10^21 at total
    have lower : 10961127407 ≤ M := rem ▸ Nat.mod_le M 30232576000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 139595989113*10961127407)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 14905749504177*M+1 = 29083738112000*V := by
      change 2*(134151745537593*M)+18 = 523507286016000*V at he
      linarith only [he]
    have rem : M % 29083738112000 = 10007623251887 := by
      have h : 14905749504177*M+1 ≡ 0 [MOD 29083738112000] := by
        change (14905749504177*M+1)%29083738112000 = 0%29083738112000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 14905749504177*10007623251887+1 ≡ 0 [MOD 29083738112000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 29083738112000 14905749504177 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 134151745537593*M < 10^21 at total
    have lower : 10007623251887 ≤ M := rem ▸ Nat.mod_le M 29083738112000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 134151745537593*10007623251887)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1349427894759*M+1 = 2633257369600*V := by
      change 2*(4048283684277*M)+6 = 15799544217600*V at he
      linarith only [he]
    have rem : M % 2633257369600 = 2145839633961 := by
      have h : 1349427894759*M+1 ≡ 0 [MOD 2633257369600] := by
        change (1349427894759*M+1)%2633257369600 = 0%2633257369600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1349427894759*2145839633961+1 ≡ 0 [MOD 2633257369600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2633257369600 1349427894759 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4048283684277*M < 10^21 at total
    have lower : 2145839633961 ≤ M := rem ▸ Nat.mod_le M 2633257369600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4048283684277*2145839633961)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1349427894759*M+3 = 2633257369600*V := by
      change 2*(4048283684277*M)+18 = 15799544217600*V at he
      linarith only [he]
    have rem : M % 2633257369600 = 1171004162683 := by
      have h : 1349427894759*M+3 ≡ 0 [MOD 2633257369600] := by
        change (1349427894759*M+3)%2633257369600 = 0%2633257369600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1349427894759*1171004162683+3 ≡ 0 [MOD 2633257369600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2633257369600 1349427894759 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4048283684277*M < 10^21 at total
    have lower : 1171004162683 ≤ M := rem ▸ Nat.mod_le M 2633257369600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4048283684277*1171004162683)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 13944088245843*M+1 = 27237755916800*V := by
      change 2*(125496794212587*M)+18 = 490279606502400*V at he
      linarith only [he]
    have rem : M % 27237755916800 = 16753118739493 := by
      have h : 13944088245843*M+1 ≡ 0 [MOD 27237755916800] := by
        change (13944088245843*M+1)%27237755916800 = 0%27237755916800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13944088245843*16753118739493+1 ≡ 0 [MOD 27237755916800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 27237755916800 13944088245843 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 125496794212587*M < 10^21 at total
    have lower : 16753118739493 ≤ M := rem ▸ Nat.mod_le M 27237755916800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 125496794212587*16753118739493)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 13044469649337*M+1 = 25455828992000*V := by
      change 2*(117400226844033*M)+18 = 458204921856000*V at he
      linarith only [he]
    have rem : M % 25455828992000 = 13710612068727 := by
      have h : 13044469649337*M+1 ≡ 0 [MOD 25455828992000] := by
        change (13044469649337*M+1)%25455828992000 = 0%25455828992000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13044469649337*13710612068727+1 ≡ 0 [MOD 25455828992000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 25455828992000 13044469649337 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 117400226844033*M < 10^21 at total
    have lower : 13710612068727 ≤ M := rem ▸ Nat.mod_le M 25455828992000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 117400226844033*13710612068727)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 13301503534053*M+1 = 26003416524800*V := by
      change 2*(93110524738371*M)+14 = 364047831347200*V at he
      linarith only [he]
    have rem : M % 26003416524800 = 818763492883 := by
      have h : 13301503534053*M+1 ≡ 0 [MOD 26003416524800] := by
        change (13301503534053*M+1)%26003416524800 = 0%26003416524800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13301503534053*818763492883+1 ≡ 0 [MOD 26003416524800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 26003416524800 13301503534053 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 93110524738371*M < 10^21 at total
    have lower : 818763492883 ≤ M := rem ▸ Nat.mod_le M 26003416524800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 93110524738371*818763492883)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8205142026753*M+1 = 16023265280000*V := by
      change 2*(73846278240777*M)+18 = 288418775040000*V at he
      linarith only [he]
    have rem : M % 16023265280000 = 8085377411583 := by
      have h : 8205142026753*M+1 ≡ 0 [MOD 16023265280000] := by
        change (8205142026753*M+1)%16023265280000 = 0%16023265280000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8205142026753*8085377411583+1 ≡ 0 [MOD 16023265280000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16023265280000 8205142026753 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 73846278240777*M < 10^21 at total
    have lower : 8085377411583 ≤ M := rem ▸ Nat.mod_le M 16023265280000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 73846278240777*8085377411583)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 108574658199*M+1 = 211703613440*V := by
      change 2*(977171923791*M)+18 = 3810665041920*V at he
      linarith only [he]
    have rem : M % 211703613440 = 38168887001 := by
      have h : 108574658199*M+1 ≡ 0 [MOD 211703613440] := by
        change (108574658199*M+1)%211703613440 = 0%211703613440
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 108574658199*38168887001+1 ≡ 0 [MOD 211703613440] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 211703613440 108574658199 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 977171923791*M < 10^21 at total
    have lower : 38168887001 ≤ M := rem ▸ Nat.mod_le M 211703613440
    exact (not_lt_of_ge (by decide : 10^21 ≤ 977171923791*38168887001)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9445995263313*M+1 = 18439384730624*V := by
      change 2*(28337985789939*M)+6 = 110636308383744*V at he
      linarith only [he]
    have rem : M % 18439384730624 = 1961738865743 := by
      have h : 9445995263313*M+1 ≡ 0 [MOD 18439384730624] := by
        change (9445995263313*M+1)%18439384730624 = 0%18439384730624
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9445995263313*1961738865743+1 ≡ 0 [MOD 18439384730624] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 18439384730624 9445995263313 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 28337985789939*M < 10^21 at total
    have lower : 1961738865743 ≤ M := rem ▸ Nat.mod_le M 18439384730624
    exact (not_lt_of_ge (by decide : 10^21 ≤ 28337985789939*1961738865743)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9445995263313*M+3 = 18439384730624*V := by
      change 2*(28337985789939*M)+18 = 110636308383744*V at he
      linarith only [he]
    have rem : M % 18439384730624 = 5885216597229 := by
      have h : 9445995263313*M+3 ≡ 0 [MOD 18439384730624] := by
        change (9445995263313*M+3)%18439384730624 = 0%18439384730624
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9445995263313*5885216597229+3 ≡ 0 [MOD 18439384730624] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 18439384730624 9445995263313 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 28337985789939*M < 10^21 at total
    have lower : 5885216597229 ≤ M := rem ▸ Nat.mod_le M 18439384730624
    exact (not_lt_of_ge (by decide : 10^21 ≤ 28337985789939*5885216597229)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 91311287545359*M+1 = 178254442516480*V := by
      change 2*(821801587908231*M)+18 = 3208579965296640*V at he
      linarith only [he]
    have rem : M % 178254442516480 = 66298266644241 := by
      have h : 91311287545359*M+1 ≡ 0 [MOD 178254442516480] := by
        change (91311287545359*M+1)%178254442516480 = 0%178254442516480
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 91311287545359*66298266644241+1 ≡ 0 [MOD 178254442516480] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 178254442516480 91311287545359 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 821801587908231*M < 10^21 at total
    have lower : 66298266644241 ≤ M := rem ▸ Nat.mod_le M 178254442516480
    exact (not_lt_of_ge (by decide : 10^21 ≤ 821801587908231*66298266644241)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 93110524738371*M+1 = 182088924214912*V := by
      change 2*(651773673168597*M)+14 = 2549244939008768*V at he
      linarith only [he]
    have rem : M % 182088924214912 = 132214322159253 := by
      have h : 93110524738371*M+1 ≡ 0 [MOD 182088924214912] := by
        change (93110524738371*M+1)%182088924214912 = 0%182088924214912
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 93110524738371*132214322159253+1 ≡ 0 [MOD 182088924214912] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 182088924214912 93110524738371 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 651773673168597*M < 10^21 at total
    have lower : 132214322159253 ≤ M := rem ▸ Nat.mod_le M 182088924214912
    exact (not_lt_of_ge (by decide : 10^21 ≤ 651773673168597*132214322159253)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 57435994187271*M+1 = 112202915123200*V := by
      change 2*(516923947685439*M)+18 = 2019652472217600*V at he
      linarith only [he]
    have rem : M % 112202915123200 = 1612861495369 := by
      have h : 57435994187271*M+1 ≡ 0 [MOD 112202915123200] := by
        change (57435994187271*M+1)%112202915123200 = 0%112202915123200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 57435994187271*1612861495369+1 ≡ 0 [MOD 112202915123200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 112202915123200 57435994187271 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 516923947685439*M < 10^21 at total
    have lower : 1612861495369 ≤ M := rem ▸ Nat.mod_le M 112202915123200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 516923947685439*1612861495369)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 22040655614397*M+1 = 43027425419264*V := by
      change 2*(198365900529573*M)+18 = 774493657546752*V at he
      linarith only [he]
    have rem : M % 43027425419264 = 9838961839723 := by
      have h : 22040655614397*M+1 ≡ 0 [MOD 43027425419264] := by
        change (22040655614397*M+1)%43027425419264 = 0%43027425419264
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 22040655614397*9838961839723+1 ≡ 0 [MOD 43027425419264] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 43027425419264 22040655614397 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 198365900529573*M < 10^21 at total
    have lower : 9838961839723 ≤ M := rem ▸ Nat.mod_le M 43027425419264
    exact (not_lt_of_ge (by decide : 10^21 ≤ 198365900529573*9838961839723)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 37241107762257*M+1 = 72618647552000*V := by
      change 2*(335169969860313*M)+18 = 1307135655936000*V at he
      linarith only [he]
    have rem : M % 72618647552000 = 42250275062607 := by
      have h : 37241107762257*M+1 ≡ 0 [MOD 72618647552000] := by
        change (37241107762257*M+1)%72618647552000 = 0%72618647552000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 37241107762257*42250275062607+1 ≡ 0 [MOD 72618647552000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 72618647552000 37241107762257 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 335169969860313*M < 10^21 at total
    have lower : 42250275062607 ≤ M := rem ▸ Nat.mod_le M 72618647552000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 335169969860313*42250275062607)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H2_R1_H3_R1.H3 := by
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
  have eq0 : 9 = e0 := g0 rfl
  subst e0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 2848897737*((7^a*23^b*29^c*31^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
