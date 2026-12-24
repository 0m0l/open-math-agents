import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1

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

set_option maxRecDepth 4096 in
private lemma prime277 : Nat.Prime 277 := by decide +kernel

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

private lemma powFive (a : ℕ) : 4*sig (19^a) ≤ 5*19^a := by
  rw [show sig (19^a) = ∑ v ∈ range (a+1), 19^v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 19)]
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

private def seed : Finset ℕ := {1,3,7,9,13,19,21}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 19 := by
  intro i lo hi
  change i+19 ≤ 73 at hi
  have top : i ≤ 54 := by omega
  interval_cases i
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{7,13},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{9,13},by decide,by decide⟩
  · exact ⟨{3,7,13},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{3,9,13},by decide,by decide⟩
  · exact ⟨{7,19},by decide,by decide⟩
  · exact ⟨{1,7,19},by decide,by decide⟩
  · exact ⟨{9,19},by decide,by decide⟩
  · exact ⟨{7,9,13},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,9,19},by decide,by decide⟩
  · exact ⟨{13,19},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{13,21},by decide,by decide⟩
  · exact ⟨{7,9,19},by decide,by decide⟩
  · exact ⟨{1,7,9,19},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{3,7,9,19},by decide,by decide⟩
  · exact ⟨{7,13,19},by decide,by decide⟩
  · exact ⟨{19,21},by decide,by decide⟩
  · exact ⟨{9,13,19},by decide,by decide⟩
  · exact ⟨{3,7,13,19},by decide,by decide⟩
  · exact ⟨{9,13,21},by decide,by decide⟩
  · exact ⟨{3,9,13,19},by decide,by decide⟩
  · exact ⟨{1,3,9,13,19},by decide,by decide⟩
  · exact ⟨{3,9,13,21},by decide,by decide⟩
  · exact ⟨{7,19,21},by decide,by decide⟩
  · exact ⟨{7,9,13,19},by decide,by decide⟩
  · exact ⟨{9,19,21},by decide,by decide⟩
  · exact ⟨{7,9,13,21},by decide,by decide⟩
  · exact ⟨{3,7,9,13,19},by decide,by decide⟩
  · exact ⟨{3,9,19,21},by decide,by decide⟩
  · exact ⟨{13,19,21},by decide,by decide⟩
  · exact ⟨{1,13,19,21},by decide,by decide⟩

private def start : Finset ℕ := insert 93 (insert 91 (insert 63 (insert 57 (insert 39 (insert 31 (insert 27 (seed)))))))
private lemma init : band start 19 := by
  refine add_band (d:=93) (by decide) ?_ (by decide)
  refine add_band (d:=91) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=57) (by decide) ?_ (by decide)
  refine add_band (d:=39) (by decide) ?_ (by decide)
  refine add_band (d:=31) (by decide) ?_ (by decide)
  refine add_band (d:=27) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 13, 19, 21, 27, 31, 39, 57, 63, 91, 93, 117, 133, 169, 171, 189, 217, 247, 273, 277, 279, 351, 399, 403, 507, 513, 589, 651, 741, 819, 831, 837, 1183, 1197, 1209, 1521, 1729, 1767, 1939, 1953, 2223, 2457, 2493, 2821, 3211, 3549, 3591, 3601, 3627, 4123, 4563, 5187, 5239, 5263, 5301, 5817, 5859, 6669, 7479, 7657, 8463, 8587, 9633, 10647, 10803, 10881, 12369, 15561, 15717, 15789, 15903, 17451, 22477, 22971, 25207, 25389, 25761, 28899, 31941, 32409, 36673, 36841, 37107, 46683, 46813, 47151, 47367, 52353, 53599, 60109, 67431, 68419, 68913, 75621, 76167, 77283, 86697, 97227, 99541, 110019, 110523, 111321, 111631, 140439, 141453, 142101, 160797, 163153, 180327, 202293, 205257, 206739, 226863, 231849, 298623, 327691, 330057, 331569, 334893, 421317, 478933, 482391, 489459, 540981, 606879, 615771, 680589, 696787, 781417, 889447, 895869, 983073, 990171, 994707, 1004679, 1142071, 1263951, 1436799, 1447173, 1451203, 1468377, 1622943, 1847313, 2090361, 2120989, 2344251, 2668341, 2687607, 2949219, 3014037, 3426213, 4310397, 4353609, 4405131, 6226129, 6271083, 6362967, 7032753, 8005023, 8847657, 10158421, 10278639, 12931191, 13060827, 14846923, 18678387, 18813249, 19088901, 21098259, 24015069, 27572857, 30475263, 30835917, 39182481, 44540769, 56035161, 57266703, 82718571, 91425789, 133622307, 168105483, 193009999, 248155713, 274277367, 400866921, 579029997, 744467139, 1737089991]
set_option maxRecDepth 6000 in
private lemma cert : testChain 5211269973 21 19 5207725227 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c : ℕ) := 5211269973*(19^a*31^b*277^c)
private def F (a b c : ℕ) := geo 3 3*geo 7 1*geo 13 2*geo 19 (1+a)*geo 31 (1+b)*geo 277 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^3*7^1*13^2*19^(1+a)*31^(1+b)*277^(1+c) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^3*7^1*13^2*19^(1+a)*31^(1+b)) (277^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 277).pow_left _,(by decide : Nat.Coprime 7 277).pow_left _⟩,(by decide : Nat.Coprime 13 277).pow_left _⟩,(by decide : Nat.Coprime 19 277).pow_left _⟩,(by decide : Nat.Coprime 31 277).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^3*7^1*13^2*19^(1+a)) (31^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 31).pow_left _,(by decide : Nat.Coprime 7 31).pow_left _⟩,(by decide : Nat.Coprime 13 31).pow_left _⟩,(by decide : Nat.Coprime 19 31).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^3*7^1*13^2) (19^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 19).pow_left _,(by decide : Nat.Coprime 7 19).pow_left _⟩,(by decide : Nat.Coprime 13 19).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^3*7^1) (13^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 13).pow_left _,(by decide : Nat.Coprime 7 13).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^3) (7^1) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 13), pp (by decide : Nat.Prime 19), pp (by decide : Nat.Prime 31), pp prime277]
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

private def wheel : ℕ := 28140260322747283991685224703729611143253976050312112644605571441721803090223650018076457226349941543182260892996453299091614935751219458918894750391671025153762770453379076600327346575451510720710878802288712827961395273275745495604082271987918976126458028483978959188271078343453063296348573380198733133201273285347172026372002403637395900712777269606057794081240521615191076609931392139873624697932984101393824264120872792466741406997930434829542335015624793391707303050363978379533203260318317994351801340769017276650021572635803201618738166206821395381100124582124176777346885956384848749773699437804275350125574034965999957397192335407182592267471288157815084470538827587110406597169814603829027023684061381511989159166571624805245819783922606268896866242337514647335109068258561591824175953665267608369356153218774650848590870994602760015671044757074110644372426068317929287212356282541545617082717577612207133798579705369589513355332760158451051753463292620451932920999747535306253610729972777266772465107395541532501221746497696944669912555221396878917741630612373421492219772441702822450293008043919461166398909802555803368100720536791778518041320041349506831048050172806559581388117311998224322318071432078568632082333448848237547757218357089811483350954756632219792342384353200700893054027012467461414169376135526799001929852823320503386781490312083158806387475676493299825625896648083119879371766759896297964184800625005969276591659664317592085626626700678746847252666281919465052642075935901207374225732677573241142779900288203690559738710284198608436219107541059802534602075294913727536027365344383950961453968628946575985908634516200932622990667256873254867963256732324023375975019589584772605831209446893750186226802032700976309764856431516385294827877849046740093920265470810218486588290780344187618097268587900946183523549031685346125337077427331082815720214660002512456811239810417420221703681050784136958812382346398923091732774694969450458332577776817907682415482043014791751668443460560143247774137931583235186136495943024493375413592162976412979263979400463840386809850994614705266617263969680826634169625902275715895109548266622012231776376564403841932971026974962138986428595368233401432492049197108839260373784015375544068277813187371542113417456613601439023358773094233051604911548679029186451974150794599621977864571961206202184699549163034501027661068981573915394588884849975095140372731619588015695185370478932222751648946288034290
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 5754, 279 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 279 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^3 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 5754^3)
    (cert : scan E 279 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 5754 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 3
    omega
  have g : 279 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 6 279 10418995200 5211269973 wheel 2773946889 6945996800 0 28 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan1 : scan 18 279 10418995200 5211269973 wheel 1375843867 6945996800 0 28 = true := by decide +kernel

private def opts (a b c E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ E = 18)
private instance (a b c E : ℕ) : Decidable (opts a b c E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 4, ∀ b : Fin 3, ∀ c : Fin 2, 
    D a b c*21717639 < 10^21 →
    (Nat.gcd (2*D a b c) (F a b c*4) ∣ 2 → opts a b c 2) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 5 → opts a b c 5) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 6 → opts a b c 6) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 15 → opts a b c 15) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 18 → opts a b c 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 a0 a1 a2 : ℕ}
    (l0 : 279 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2)
    (total : 5211269973*((19^a*31^b*277^c)*(p0^a0*p1^a1*p2^a2)) < 10^21) (hw : (5211269973*((19^a*31^b*277^c)*(p0^a0*p1^a1*p2^a2))).Weird)
    (hd : ∀ d ∈ (5211269973*((19^a*31^b*277^c)*(p0^a0*p1^a1*p2^a2))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2
  change 5211269973*((19^a*31^b*277^c)*M) < 10^21 at total
  have hn : 5211269973*M < 10^21 := (Nat.mul_le_mul_left 5211269973
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 19^a*31^b*277^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 279 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 5211269973 p0 := by
    rw [show 5211269973 = 3^3*7^1*13^2*19^1*31^1*277^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes prime277 P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 279 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 5211269973 p1 := by
    rw [show 5211269973 = 3^3*7^1*13^2*19^1*31^1*277^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes prime277 P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 279 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 5211269973 p2 := by
    rw [show 5211269973 = 3^3*7^1*13^2*19^1*31^1*277^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes prime277 P2).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 5211269973 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩
  have maxP : p1 ≤ 247986913 := by
    by_contra! h
    have top : 279*247986914*247986914 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 247986914 ≤ p1^a1)) (by omega : 247986914 ≤ p2^a2))
    omega
  have mx : bounded 247986913 (p0^a0*p1^a1) := (bound_prod (bound_pwr P0 (by omega : p0 ≤ 247986913) a0) (bound_pwr P1 (by omega : p1 ≤ 247986913) a1))
  let U := (19^a*31^b*277^c)*(p0^a0*p1^a1)
  have cut : (19^a*31^b*277^c)*M = U*p2^a2 := by unfold U M; simp only [mul_assoc]
  have last : bounded 247986913 (p2^a2) ∨ 21*p2^a2+38 ≤ 5207725227*U := by
    right
    have us : 77841 ≤ U := (Nat.mul_le_mul low0 low1).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 19^a*31^b*277^c))
    have top : 77841*p2^a2 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul low0 low1) le_rfl
    omega
  have mlow : 21717639 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2)
  have lt : D a b c*21717639 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 19^a*31^b*277^c ≤ 8835 := by unfold D at lt; omega
  have ha : a < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 19) h) (by positivity : 0 < 31^b)) (by positivity : 0 < 277^c))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 19^a) (Nat.pow_le_pow_right (by decide : 0 < 31) h)) (by positivity : 0 < 277^c))
    omega
  have hc : c < 2 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 19^a) (by positivity : 0 < 31^b)) (Nat.pow_le_pow_right (by decide : 0 < 277) h))
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 19 ∣ 5211269973)).pow_left a,(cp.of_dvd_left (by decide : 31 ∣ 5211269973)).pow_left b⟩),(cp.of_dvd_left (by decide : 277 ∣ 5211269973)).pow_left c⟩)⟩
  have rel : 5211269973*((19^a*31^b*277^c)*M) = (274277367*(31^b*277^c)*M)*19^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (274277367*(31^b*277^c)*M) (19^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 31 19).pow_left _,(by decide : Nat.Coprime 277 19).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 19 ∣ 5211269973)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 19) (by decide : 19 ≤ 247986913) a) (bound_pwr (by decide : Nat.Prime 31) (by decide : 31 ≤ 247986913) b)) (bound_pwr prime277 (by decide : 277 ≤ 247986913) c)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _)
  have cap : p0^3 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 279 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with (h|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2 ≤ 4 := by
    by_contra! h
    have low : 279^5 ≤ 279^(a0+a1+a2) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add] at low
    have big : 279^5 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 279 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 279 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 279 ≤ p2) a2))
    omega
  have divM : 4 ∣ sig M := by
    have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
    have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
      apply Nat.Coprime.pow_right
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
    unfold M
    rw [sig_mul cross2,sig_mul cross1]
    clear * - bound P0 u0 l0 P1 u1 l1 P2 u2 l2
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
    by_cases h0 : a0 = 1
    · by_cases h1 : a1 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2))))
      by_cases h2 : a2 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2))
      clear tw0 tw1 tw2
      omega
    by_cases h1 : a1 = 1
    · by_cases h2 : a2 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2))
      clear tw0 tw1 tw2
      omega
    clear tw0 tw1 tw2
    omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (19:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 5211269973] at he
  change 2*(D a b c*M)+E = sig (D a b c*M) at he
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
  obtain ⟨V,hV⟩ := divM
  have raw := he
  rw [hV,← mul_assoc (F a b c)] at he
  have dv : Nat.gcd (2*D a b c) (F a b c*4) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v5,v6,v15,v18⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ lt
  have ok : opts a b c E := by
    rcases eq with rfl|rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v5 dv
    · exact v6 dv
    · exact v15 dv
    · exact v18 dv
  clear * - a b c E ok M total he raw V P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have eq : 1737089991*M+1 = 6945996800*V := by
      change 2*(5211269973*M)+6 = 41675980800*V at he
      linarith only [he]
    have rem : M % 6945996800 = 2773946889 := by
      have h : 1737089991*M+1 ≡ 0 [MOD 6945996800] := by
        change (1737089991*M+1)%6945996800 = 0%6945996800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1737089991*2773946889+1 ≡ 0 [MOD 6945996800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6945996800 1737089991 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5211269973*M < 10^21 at total
    change 2*(5211269973*M)+6 = 10418995200*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 1737089991*M+3 = 6945996800*V := by
      change 2*(5211269973*M)+18 = 41675980800*V at he
      linarith only [he]
    have rem : M % 6945996800 = 1375843867 := by
      have h : 1737089991*M+3 ≡ 0 [MOD 6945996800] := by
        change (1737089991*M+3)%6945996800 = 0%6945996800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1737089991*1375843867+3 ≡ 0 [MOD 6945996800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6945996800 1737089991 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5211269973*M < 10^21 at total
    change 2*(5211269973*M)+18 = 10418995200*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan1
  · have eq : 17949929907*M+1 = 71847654400*V := by
      change 2*(161549369163*M)+18 = 1293257779200*V at he
      linarith only [he]
    have rem : M % 71847654400 = 55990465157 := by
      have h : 17949929907*M+1 ≡ 0 [MOD 71847654400] := by
        change (17949929907*M+1)%71847654400 = 0%71847654400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 17949929907*55990465157+1 ≡ 0 [MOD 71847654400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 71847654400 17949929907 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 161549369163*M < 10^21 at total
    have lower : 55990465157 ≤ M := rem ▸ Nat.mod_le M 71847654400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 161549369163*55990465157)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11001569943*M+1 = 44107079680*V := by
      change 2*(99014129487*M)+18 = 793927434240*V at he
      linarith only [he]
    have rem : M % 44107079680 = 29282157273 := by
      have h : 11001569943*M+1 ≡ 0 [MOD 44107079680] := by
        change (11001569943*M+1)%44107079680 = 0%44107079680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11001569943*29282157273+1 ≡ 0 [MOD 44107079680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 44107079680 11001569943 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 99014129487*M < 10^21 at total
    have lower : 29282157273 ≤ M := rem ▸ Nat.mod_le M 44107079680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 99014129487*29282157273)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 627089486751*M+1 = 2514450841600*V := by
      change 2*(1881268460253*M)+6 = 15086705049600*V at he
      linarith only [he]
    have rem : M % 2514450841600 = 279194425249 := by
      have h : 627089486751*M+1 ≡ 0 [MOD 2514450841600] := by
        change (627089486751*M+1)%2514450841600 = 0%2514450841600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 627089486751*279194425249+1 ≡ 0 [MOD 2514450841600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2514450841600 627089486751 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1881268460253*M < 10^21 at total
    have lower : 279194425249 ≤ M := rem ▸ Nat.mod_le M 2514450841600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1881268460253*279194425249)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 627089486751*M+3 = 2514450841600*V := by
      change 2*(1881268460253*M)+18 = 15086705049600*V at he
      linarith only [he]
    have rem : M % 2514450841600 = 837583275747 := by
      have h : 627089486751*M+3 ≡ 0 [MOD 2514450841600] := by
        change (627089486751*M+3)%2514450841600 = 0%2514450841600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 627089486751*837583275747+3 ≡ 0 [MOD 2514450841600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2514450841600 627089486751 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1881268460253*M < 10^21 at total
    have lower : 837583275747 ≤ M := rem ▸ Nat.mod_le M 2514450841600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1881268460253*837583275747)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11914700248269*M+1 = 47774913290240*V := by
      change 2*(35744100744807*M)+6 = 286649479741440*V at he
      linarith only [he]
    have rem : M % 47774913290240 = 42855921043451 := by
      have h : 11914700248269*M+1 ≡ 0 [MOD 47774913290240] := by
        change (11914700248269*M+1)%47774913290240 = 0%47774913290240
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11914700248269*42855921043451+1 ≡ 0 [MOD 47774913290240] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 47774913290240 11914700248269 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 35744100744807*M < 10^21 at total
    have lower : 42855921043451 ≤ M := rem ▸ Nat.mod_le M 47774913290240
    exact (not_lt_of_ge (by decide : 10^21 ≤ 35744100744807*42855921043451)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11914700248269*M+3 = 47774913290240*V := by
      change 2*(35744100744807*M)+18 = 286649479741440*V at he
      linarith only [he]
    have rem : M % 47774913290240 = 33017936549873 := by
      have h : 11914700248269*M+3 ≡ 0 [MOD 47774913290240] := by
        change (11914700248269*M+3)%47774913290240 = 0%47774913290240
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11914700248269*33017936549873+3 ≡ 0 [MOD 47774913290240] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 47774913290240 11914700248269 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 35744100744807*M < 10^21 at total
    have lower : 33017936549873 ≤ M := rem ▸ Nat.mod_le M 47774913290240
    exact (not_lt_of_ge (by decide : 10^21 ≤ 35744100744807*33017936549873)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons,List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, _⟩
  have eq0 : 3 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 2 = e2 := g2 rfl
  subst e2
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h4
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h5
  intro n hn hw hd
  have en : n = 5211269973*((19^a*31^b*277^c)*(p0^a0*p1^a1*p2^a2)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 P0 P1 P2 u0 u1 u2 hn hw hd
