import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1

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

private lemma powFive (a : ℕ) : 4*sig (11^a) ≤ 5*11^a := by
  rw [show sig (11^a) = ∑ v ∈ range (a+1), 11^v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 11)]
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

private def seed : Finset ℕ := {1,3,7,9,11,21,27,33}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 27 := by
  intro i lo hi
  change i+27 ≤ 112 at hi
  have top : i ≤ 85 := by omega
  interval_cases i
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,7,21},by decide,by decide⟩
  · exact ⟨{11,21},by decide,by decide⟩
  · exact ⟨{33},by decide,by decide⟩
  · exact ⟨{7,27},by decide,by decide⟩
  · exact ⟨{3,11,21},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{11,27},by decide,by decide⟩
  · exact ⟨{7,11,21},by decide,by decide⟩
  · exact ⟨{7,33},by decide,by decide⟩
  · exact ⟨{9,11,21},by decide,by decide⟩
  · exact ⟨{9,33},by decide,by decide⟩
  · exact ⟨{7,9,27},by decide,by decide⟩
  · exact ⟨{11,33},by decide,by decide⟩
  · exact ⟨{7,11,27},by decide,by decide⟩
  · exact ⟨{3,7,9,27},by decide,by decide⟩
  · exact ⟨{9,11,27},by decide,by decide⟩
  · exact ⟨{21,27},by decide,by decide⟩
  · exact ⟨{1,21,27},by decide,by decide⟩
  · exact ⟨{3,9,11,27},by decide,by decide⟩
  · exact ⟨{3,21,27},by decide,by decide⟩
  · exact ⟨{1,3,21,27},by decide,by decide⟩
  · exact ⟨{9,11,33},by decide,by decide⟩
  · exact ⟨{21,33},by decide,by decide⟩
  · exact ⟨{7,21,27},by decide,by decide⟩
  · exact ⟨{1,7,21,27},by decide,by decide⟩
  · exact ⟨{9,21,27},by decide,by decide⟩
  · exact ⟨{3,7,21,27},by decide,by decide⟩
  · exact ⟨{11,21,27},by decide,by decide⟩
  · exact ⟨{27,33},by decide,by decide⟩
  · exact ⟨{7,21,33},by decide,by decide⟩
  · exact ⟨{3,11,21,27},by decide,by decide⟩
  · exact ⟨{9,21,33},by decide,by decide⟩
  · exact ⟨{7,9,21,27},by decide,by decide⟩
  · exact ⟨{11,21,33},by decide,by decide⟩
  · exact ⟨{7,11,21,27},by decide,by decide⟩
  · exact ⟨{7,27,33},by decide,by decide⟩
  · exact ⟨{9,11,21,27},by decide,by decide⟩
  · exact ⟨{9,27,33},by decide,by decide⟩
  · exact ⟨{7,9,21,33},by decide,by decide⟩
  · exact ⟨{11,27,33},by decide,by decide⟩
  · exact ⟨{7,11,21,33},by decide,by decide⟩
  · exact ⟨{3,7,9,21,33},by decide,by decide⟩
  · exact ⟨{9,11,21,33},by decide,by decide⟩
  · exact ⟨{7,9,11,21,27},by decide,by decide⟩
  · exact ⟨{7,9,27,33},by decide,by decide⟩
  · exact ⟨{3,9,11,21,33},by decide,by decide⟩
  · exact ⟨{7,11,27,33},by decide,by decide⟩
  · exact ⟨{3,7,9,27,33},by decide,by decide⟩
  · exact ⟨{9,11,27,33},by decide,by decide⟩
  · exact ⟨{21,27,33},by decide,by decide⟩
  · exact ⟨{1,21,27,33},by decide,by decide⟩
  · exact ⟨{3,9,11,27,33},by decide,by decide⟩
  · exact ⟨{3,21,27,33},by decide,by decide⟩
  · exact ⟨{1,3,21,27,33},by decide,by decide⟩

private def start : Finset ℕ := insert 81 (insert 77 (insert 63 (insert 59 (insert 37 (seed)))))
private lemma init : band start 27 := by
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=77) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=59) (by decide) ?_ (by decide)
  refine add_band (d:=37) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 11, 21, 27, 33, 37, 59, 63, 77, 81, 99, 111, 177, 189, 231, 243, 259, 297, 333, 407, 413, 531, 567, 649, 693, 729, 777, 891, 999, 1221, 1239, 1593, 1701, 1947, 2079, 2183, 2331, 2673, 2849, 2997, 3663, 3717, 4543, 4779, 5103, 5841, 6237, 6549, 6993, 8019, 8547, 8991, 10989, 11151, 13629, 14337, 15281, 17523, 18711, 19647, 20979, 24013, 25641, 26973, 32967, 33453, 40887, 43011, 45843, 52569, 56133, 58941, 62937, 72039, 76923, 98901, 100359, 122661, 137529, 157707, 168091, 176823, 188811, 216117, 230769, 296703, 301077, 367983, 412587, 473121, 504273, 530469, 648351, 692307, 1103949, 1237761, 1512819, 1591407, 1945053, 2076921, 3311847, 3713283, 4538457, 5835159, 11139849, 13615371, 17505477, 40846113]
set_option maxRecDepth 6000 in
private lemma cert : testChain 122538339 33 27 116697501 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c : ℕ) := 122538339*(11^a*37^b*59^c)
private def F (a b c : ℕ) := geo 3 6*geo 7 1*geo 11 (1+a)*geo 37 (1+b)*geo 59 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^6*7^1*11^(1+a)*37^(1+b)*59^(1+c) by unfold D; simp only [pow_add]; ring]
  have cp4 : Nat.Coprime (3^6*7^1*11^(1+a)*37^(1+b)) (59^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 59).pow_left _,(by decide : Nat.Coprime 7 59).pow_left _⟩,(by decide : Nat.Coprime 11 59).pow_left _⟩,(by decide : Nat.Coprime 37 59).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^6*7^1*11^(1+a)) (37^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 37).pow_left _,(by decide : Nat.Coprime 7 37).pow_left _⟩,(by decide : Nat.Coprime 11 37).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^6*7^1) (11^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 11).pow_left _,(by decide : Nat.Coprime 7 11).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^6) (7^1) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 11), pp (by decide : Nat.Prime 37), pp (by decide : Nat.Prime 59)]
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

private def wheel : ℕ := 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234986910372570
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 611, 61 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 61 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 611^4)
    (cert : scan E 61 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 611 := by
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
private lemma scan0 : scan 6 61 14118901824 7229762001 wheel 1689895277 2353150304 0 59 = true := by decide +kernel

private def opts (a b c E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 2 ∧ c = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ E = 2) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ E = 26) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ E = 6)
private instance (a b c E : ℕ) : Decidable (opts a b c E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 6, ∀ b : Fin 4, ∀ c : Fin 4, 
    D a b c*13845841 < 10^21 →
    (Nat.gcd (2*D a b c) (F a b c) ∣ 2 → opts a b c 2) ∧ (Nat.gcd (2*D a b c) (F a b c) ∣ 5 → opts a b c 5) ∧ (Nat.gcd (2*D a b c) (F a b c) ∣ 6 → opts a b c 6) ∧ (Nat.gcd (2*D a b c) (F a b c) ∣ 26 → opts a b c 26) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 61 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 122538339*((11^a*37^b*59^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (122538339*((11^a*37^b*59^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (122538339*((11^a*37^b*59^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 122538339*((11^a*37^b*59^c)*M) < 10^21 at total
  have hn : 122538339*M < 10^21 := (Nat.mul_le_mul_left 122538339
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 11^a*37^b*59^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 61 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 122538339 p0 := by
    rw [show 122538339 = 3^6*7^1*11^1*37^1*59^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 59) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 61 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 122538339 p1 := by
    rw [show 122538339 = 3^6*7^1*11^1*37^1*59^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 59) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 61 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 122538339 p2 := by
    rw [show 122538339 = 3^6*7^1*11^1*37^1*59^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 59) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 61 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 122538339 p3 := by
    rw [show 122538339 = 3^6*7^1*11^1*37^1*59^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 59) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 122538339 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 3536286 := by
    by_contra! h
    have top : 3721*3536287*3536287 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 3536287 ≤ p2^a2)) (by omega : 3536287 ≤ p3^a3))
    omega
  have mx : bounded 3536286 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 3536286) a0) (bound_pwr P1 (by omega : p1 ≤ 3536286) a1)) (bound_pwr P2 (by omega : p2 ≤ 3536286) a2))
  let U := (11^a*37^b*59^c)*(p0^a0*p1^a1*p2^a2)
  have cut : (11^a*37^b*59^c)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 3536286 (p3^a3) ∨ 33*p3^a3+54 ≤ 116697501*U := by
    right
    have us : 226981 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 11^a*37^b*59^c))
    have top : 226981*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 13845841 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*13845841 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 11^a*37^b*59^c ≤ 589398 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 11) h) (by positivity : 0 < 37^b)) (by positivity : 0 < 59^c))
    omega
  have hb : b < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 11^a) (Nat.pow_le_pow_right (by decide : 0 < 37) h)) (by positivity : 0 < 59^c))
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 11^a) (by positivity : 0 < 37^b)) (Nat.pow_le_pow_right (by decide : 0 < 59) h))
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 11 ∣ 122538339)).pow_left a,(cp.of_dvd_left (by decide : 37 ∣ 122538339)).pow_left b⟩),(cp.of_dvd_left (by decide : 59 ∣ 122538339)).pow_left c⟩)⟩
  have rel : 122538339*((11^a*37^b*59^c)*M) = (11139849*(37^b*59^c)*M)*11^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (11139849*(37^b*59^c)*M) (11^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 37 11).pow_left _,(by decide : Nat.Coprime 59 11).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 11 ∣ 122538339)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 11) (by decide : 11 ≤ 3536286) a) (bound_pwr (by decide : Nat.Prime 37) (by decide : 37 ≤ 3536286) b)) (bound_pwr (by decide : Nat.Prime 59) (by decide : 59 ≤ 3536286) c)) mx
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
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (11:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 122538339] at he
  change 2*(D a b c*M)+E = sig (D a b c*M) at he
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
  have dv : Nat.gcd (2*D a b c) (F a b c) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (sig M))
  have ⟨v2,v5,v6,v26⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ lt
  have ok : opts a b c E := by
    rcases eq with rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v5 dv
    · exact v6 dv
    · exact v26 dv
  clear * - a b c E ok M total he P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have eq : 2409920667*M+1 = 2353150304*sig M := by
      change 2*(7229762001*M)+6 = 14118901824*sig M at he
      linarith only [he]
    have rem : M % 2353150304 = 1689895277 := by
      have h : 2409920667*M+1 ≡ 0 [MOD 2353150304] := by
        change (2409920667*M+1)%2353150304 = 0%2353150304
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2409920667*1689895277+1 ≡ 0 [MOD 2353150304] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2353150304 2409920667 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7229762001*M < 10^21 at total
    change 2*(7229762001*M)+6 = 14118901824*sig M at he
    exact impossible rough P0 pdv cap he total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 3299181393123*M+1 = 3223815916480*sig M := by
      change 2*(9897544179369*M)+6 = 19342895498880*sig M at he
      linarith only [he]
    have rem : M % 3223815916480 = 2616759376693 := by
      have h : 3299181393123*M+1 ≡ 0 [MOD 3223815916480] := by
        change (3299181393123*M+1)%3223815916480 = 0%3223815916480
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3299181393123*2616759376693+1 ≡ 0 [MOD 3223815916480] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3223815916480 3299181393123 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9897544179369*M < 10^21 at total
    have lower : 2616759376693 ≤ M := rem ▸ Nat.mod_le M 3223815916480
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9897544179369*2616759376693)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 291600400707*M+1 = 287084337088*sig M := by
      change 2*(874801202121*M)+6 = 1722506022528*sig M at he
      linarith only [he]
    have rem : M % 287084337088 = 90367158741 := by
      have h : 291600400707*M+1 ≡ 0 [MOD 287084337088] := by
        change (291600400707*M+1)%287084337088 = 0%287084337088
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 291600400707*90367158741+1 ≡ 0 [MOD 287084337088] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 287084337088 291600400707 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 874801202121*M < 10^21 at total
    have lower : 90367158741 ≤ M := rem ▸ Nat.mod_le M 287084337088
    exact (not_lt_of_ge (by decide : 10^21 ≤ 874801202121*90367158741)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 54366176403*M+1 = 53512405600*sig M := by
      change 2*(163098529209*M)+6 = 321074433600*sig M at he
      linarith only [he]
    have rem : M % 53512405600 = 9077967333 := by
      have h : 54366176403*M+1 ≡ 0 [MOD 53512405600] := by
        change (54366176403*M+1)%53512405600 = 0%53512405600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 54366176403*9077967333+1 ≡ 0 [MOD 53512405600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 53512405600 54366176403 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 163098529209*M < 10^21 at total
    have lower : 9077967333 ≤ M := rem ▸ Nat.mod_le M 53512405600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 163098529209*9077967333)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9622813223331*M+1 = 9474371411480*sig M := by
      change 2*(9622813223331*M)+2 = 18948742822960*sig M at he
      linarith only [he]
    have rem : M % 9474371411480 = 3934210788469 := by
      have h : 9622813223331*M+1 ≡ 0 [MOD 9474371411480] := by
        change (9622813223331*M+1)%9474371411480 = 0%9474371411480
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9622813223331*3934210788469+1 ≡ 0 [MOD 9474371411480] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9474371411480 9622813223331 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9622813223331*M < 10^21 at total
    have lower : 3934210788469 ≤ M := rem ▸ Nat.mod_le M 9474371411480
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9622813223331*3934210788469)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9622813223331*M+3 = 9474371411480*sig M := by
      change 2*(9622813223331*M)+6 = 18948742822960*sig M at he
      linarith only [he]
    have rem : M % 9474371411480 = 2328260953927 := by
      have h : 9622813223331*M+3 ≡ 0 [MOD 9474371411480] := by
        change (9622813223331*M+3)%9474371411480 = 0%9474371411480
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9622813223331*2328260953927+3 ≡ 0 [MOD 9474371411480] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9474371411480 9622813223331 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9622813223331*M < 10^21 at total
    have lower : 2328260953927 ≤ M := rem ▸ Nat.mod_le M 9474371411480
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9622813223331*2328260953927)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9622813223331*M+13 = 9474371411480*sig M := by
      change 2*(9622813223331*M)+26 = 18948742822960*sig M at he
      linarith only [he]
    have rem : M % 9474371411480 = 3772883192697 := by
      have h : 9622813223331*M+13 ≡ 0 [MOD 9474371411480] := by
        change (9622813223331*M+13)%9474371411480 = 0%9474371411480
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9622813223331*3772883192697+13 ≡ 0 [MOD 9474371411480] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9474371411480 9622813223331 = 1)
        (Nat.ModEq.add_right_cancel' 13 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9622813223331*M < 10^21 at total
    have lower : 3772883192697 ≤ M := rem ▸ Nat.mod_le M 9474371411480
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9622813223331*3772883192697)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 6578307344763*M+1 = 6475040950240*sig M := by
      change 2*(19734922034289*M)+6 = 38850245701440*sig M at he
      linarith only [he]
    have rem : M % 6475040950240 = 3275472269613 := by
      have h : 6578307344763*M+1 ≡ 0 [MOD 6475040950240] := by
        change (6578307344763*M+1)%6475040950240 = 0%6475040950240
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6578307344763*3275472269613+1 ≡ 0 [MOD 6475040950240] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6475040950240 6578307344763 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 19734922034289*M < 10^21 at total
    have lower : 3275472269613 ≤ M := rem ▸ Nat.mod_le M 6475040950240
    exact (not_lt_of_ge (by decide : 10^21 ≤ 19734922034289*3275472269613)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 122538339*((11^a*37^b*59^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
