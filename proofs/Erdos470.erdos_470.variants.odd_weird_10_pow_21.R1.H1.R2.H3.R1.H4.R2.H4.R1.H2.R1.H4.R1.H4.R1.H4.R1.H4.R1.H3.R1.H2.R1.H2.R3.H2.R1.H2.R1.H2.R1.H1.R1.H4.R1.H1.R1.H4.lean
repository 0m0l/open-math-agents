import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1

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

private def seed : Finset ℕ := {1,3,7,9,11,21,27,31}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 27 := by
  intro i lo hi
  change i+27 ≤ 110 at hi
  have top : i ≤ 83 := by omega
  interval_cases i
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{11,21},by decide,by decide⟩
  · exact ⟨{3,9,21},by decide,by decide⟩
  · exact ⟨{7,27},by decide,by decide⟩
  · exact ⟨{3,11,21},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{11,27},by decide,by decide⟩
  · exact ⟨{7,11,21},by decide,by decide⟩
  · exact ⟨{9,31},by decide,by decide⟩
  · exact ⟨{9,11,21},by decide,by decide⟩
  · exact ⟨{11,31},by decide,by decide⟩
  · exact ⟨{7,9,27},by decide,by decide⟩
  · exact ⟨{3,9,11,21},by decide,by decide⟩
  · exact ⟨{7,11,27},by decide,by decide⟩
  · exact ⟨{3,7,9,27},by decide,by decide⟩
  · exact ⟨{9,11,27},by decide,by decide⟩
  · exact ⟨{21,27},by decide,by decide⟩
  · exact ⟨{1,21,27},by decide,by decide⟩
  · exact ⟨{3,9,11,27},by decide,by decide⟩
  · exact ⟨{3,21,27},by decide,by decide⟩
  · exact ⟨{21,31},by decide,by decide⟩
  · exact ⟨{1,21,31},by decide,by decide⟩
  · exact ⟨{7,9,11,27},by decide,by decide⟩
  · exact ⟨{7,21,27},by decide,by decide⟩
  · exact ⟨{1,7,21,27},by decide,by decide⟩
  · exact ⟨{9,21,27},by decide,by decide⟩
  · exact ⟨{27,31},by decide,by decide⟩
  · exact ⟨{11,21,27},by decide,by decide⟩
  · exact ⟨{3,9,21,27},by decide,by decide⟩
  · exact ⟨{9,21,31},by decide,by decide⟩
  · exact ⟨{3,11,21,27},by decide,by decide⟩
  · exact ⟨{11,21,31},by decide,by decide⟩
  · exact ⟨{7,9,21,27},by decide,by decide⟩
  · exact ⟨{7,27,31},by decide,by decide⟩
  · exact ⟨{7,11,21,27},by decide,by decide⟩
  · exact ⟨{9,27,31},by decide,by decide⟩
  · exact ⟨{9,11,21,27},by decide,by decide⟩
  · exact ⟨{11,27,31},by decide,by decide⟩
  · exact ⟨{7,11,21,31},by decide,by decide⟩
  · exact ⟨{3,9,11,21,27},by decide,by decide⟩
  · exact ⟨{9,11,21,31},by decide,by decide⟩
  · exact ⟨{3,7,11,21,31},by decide,by decide⟩
  · exact ⟨{7,9,27,31},by decide,by decide⟩
  · exact ⟨{7,9,11,21,27},by decide,by decide⟩
  · exact ⟨{7,11,27,31},by decide,by decide⟩
  · exact ⟨{3,7,9,27,31},by decide,by decide⟩
  · exact ⟨{9,11,27,31},by decide,by decide⟩
  · exact ⟨{21,27,31},by decide,by decide⟩
  · exact ⟨{1,21,27,31},by decide,by decide⟩
  · exact ⟨{3,9,11,27,31},by decide,by decide⟩
  · exact ⟨{3,21,27,31},by decide,by decide⟩
  · exact ⟨{1,3,21,27,31},by decide,by decide⟩

private def start : Finset ℕ := insert 99 (insert 93 (insert 77 (insert 63 (insert 37 (insert 33 (seed))))))
private lemma init : band start 27 := by
  refine add_band (d:=99) (by decide) ?_ (by decide)
  refine add_band (d:=93) (by decide) ?_ (by decide)
  refine add_band (d:=77) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=37) (by decide) ?_ (by decide)
  refine add_band (d:=33) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 11, 21, 27, 31, 33, 37, 63, 77, 93, 99, 111, 121, 189, 217, 231, 259, 279, 297, 333, 341, 363, 407, 651, 693, 777, 837, 847, 999, 1023, 1089, 1147, 1221, 1953, 2079, 2331, 2387, 2541, 2849, 3069, 3267, 3441, 3663, 3751, 4477, 5859, 6993, 7161, 7623, 8029, 8547, 9207, 10323, 10989, 11253, 12617, 13431, 21483, 22869, 24087, 25641, 26257, 30969, 31339, 33759, 37851, 40293, 64449, 72261, 76923, 78771, 88319, 94017, 101277, 113553, 120879, 138787, 216783, 236313, 264957, 282051, 340659, 416361, 708939, 794871, 846153, 971509, 1249083, 2384613, 2914527, 3747249, 8743581]
set_option maxRecDepth 6000 in
private lemma cert : testChain 26230743 31 27 25522217 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c : ℕ) := 26230743*(11^a*31^b*37^c)
private def F (a b c : ℕ) := geo 3 3*geo 7 1*geo 11 (2+a)*geo 31 (1+b)*geo 37 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^3*7^1*11^(2+a)*31^(1+b)*37^(1+c) by unfold D; simp only [pow_add]; ring]
  have cp4 : Nat.Coprime (3^3*7^1*11^(2+a)*31^(1+b)) (37^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 37).pow_left _,(by decide : Nat.Coprime 7 37).pow_left _⟩,(by decide : Nat.Coprime 11 37).pow_left _⟩,(by decide : Nat.Coprime 31 37).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^3*7^1*11^(2+a)) (31^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 31).pow_left _,(by decide : Nat.Coprime 7 31).pow_left _⟩,(by decide : Nat.Coprime 11 31).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^3*7^1) (11^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 11).pow_left _,(by decide : Nat.Coprime 7 11).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^3) (7^1) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 11), pp (by decide : Nat.Prime 31), pp (by decide : Nat.Prime 37)]
  rfl
private def rejectFactor (E Y F B v p : ℕ) : Bool :=
  decide (1 < p ∧ (p < Y ∨ (v%(p*p) ≠ 0 ∧ (2*B*v+E)%(F*(p+1)) ≠ 0) ∨
    (v%(p*p)=0 ∧ v%(p*p*p) ≠ 0 ∧ (2*B*v+E)%(F*(1+p+p*p)) ≠ 0)))

private def probe (E Y F B A v : ℕ) : Bool :=
  let d := (Nat.gcd v A).minFac
  decide (Nat.gcd v A < Y^2) || rejectFactor E Y F B v d ||
    rejectFactor E Y F B v (Nat.gcd (v/d) A).minFac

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
    (g : Y^2 ≤ Nat.gcd M A) (sigma : 2*B*M+E = F*sig M) :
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
  have e := passes (Nat.gcd (M/(Nat.gcd M A).minFac) A)
    (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left M A))))
  simp [probe,d,e,not_lt.mpr g]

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

private def wheel : ℕ := 10726257319538052897813532687159166371535137443921537826670605498932738335212346735129672748195752145139367976529037988725237885154594198787830348173353380018319182979991676541730164853556193340547541068881346263526138054884049303321550307740798122492095064787632769505618833874871143882695245315708683541750016546410300111402482432010210158524814151068271589608333156532278174654680978558112416382677492629045298075802982953828236816891029637962629058819594816338135986120419440840621566165183110346513216776767720158665081457002160246512321530156686221974148404110534850928631692004516294155658995775790141250544223309789555469672299462234039113243631971820784596063618293882280444969239678995081390790395335766678159554268769075470167827207603432169905534701113034664462931045222887561489693786389678504178415890608631034084964139455925073920947177087474315678002531527540985479508062152105930245541509929681855953036794521713266487888601437785619793620461104096539453391542094521421527835118750817277307811694387331704420290824615787697342103557773539700104217216963905230703101002656112517575442662639602498811987322875230293369186185040583632541984071598169274384153801044776531501066354011511175329829752352898353980994232065080022119248368576326224744797699524630
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 2996, 129 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p q E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 129 ≤ q)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (pl : p < q)
    (dp : p*q ∣ M) (cap : 129*q^3 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 129*2996^3)
    (cert : ∀ j : ℕ, j < n → probe E 129 F B wheel (r+step*j) = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : q < 2996 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 3
    omega
  have g : 129^2 ≤ Nat.gcd M wheel := by
    have mp : 0 < M := lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos hq.pos _)) cap
    have lp := rough p hp (dvd_trans (dvd_mul_right _ _) dp)
    have lq := rough q hq (dvd_trans (dvd_mul_left _ _) dp)
    have ap : p ∣ wheel := wheel_ok ⟨p,pl.trans small⟩ lp hp
    have aq : q ∣ wheel := wheel_ok ⟨q,small⟩ lq hq
    have cp := (Nat.coprime_primes hp hq).mpr pl.ne
    exact (Nat.mul_le_mul lp lq).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp)
      (Nat.dvd_gcd dp (cp.mul_dvd_of_dvd_of_dvd ap aq)))
  have check := cert _ hn
  rw [eq] at check
  rw [← mul_assoc] at sigma
  rw [safe rough g sigma] at check
  exact Bool.false_ne_true check

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_0 : scan 6 129 569671680 288538173 wheel 320152769 379781120 0 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_1024 : scan 6 129 569671680 288538173 wheel 320152769 379781120 1024 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_2048 : scan 6 129 569671680 288538173 wheel 320152769 379781120 2048 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_3072 : scan 6 129 569671680 288538173 wheel 320152769 379781120 3072 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_4096 : scan 6 129 569671680 288538173 wheel 320152769 379781120 4096 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_5120 : scan 6 129 569671680 288538173 wheel 320152769 379781120 5120 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_6144 : scan 6 129 569671680 288538173 wheel 320152769 379781120 6144 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_7168 : scan 6 129 569671680 288538173 wheel 320152769 379781120 7168 1024 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan0_8192 : scan 6 129 569671680 288538173 wheel 320152769 379781120 8192 933 = true := by decide +kernel

private lemma scan0 (j : ℕ) (hj : j < 9125) : probe 6 129 569671680 288538173 wheel (320152769+379781120*j) = true := by
  by_cases lo0 : j < 1024
  · have h := checked scan0_0 (j-0) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 0 ≤ j)] at h
  by_cases lo1024 : j < 2048
  · have h := checked scan0_1024 (j-1024) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 1024 ≤ j)] at h
  by_cases lo2048 : j < 3072
  · have h := checked scan0_2048 (j-2048) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 2048 ≤ j)] at h
  by_cases lo3072 : j < 4096
  · have h := checked scan0_3072 (j-3072) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 3072 ≤ j)] at h
  by_cases lo4096 : j < 5120
  · have h := checked scan0_4096 (j-4096) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 4096 ≤ j)] at h
  by_cases lo5120 : j < 6144
  · have h := checked scan0_5120 (j-5120) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 5120 ≤ j)] at h
  by_cases lo6144 : j < 7168
  · have h := checked scan0_6144 (j-6144) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 6144 ≤ j)] at h
  by_cases lo7168 : j < 8192
  · have h := checked scan0_7168 (j-7168) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 7168 ≤ j)] at h
  have h := checked scan0_8192 (j-8192) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 8192 ≤ j)] at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan2_0 : scan 2 129 6266777600 3173919903 wheel 21328033 12533555200 0 26 = true := by decide +kernel

private lemma scan2 (j : ℕ) (hj : j < 26) : probe 2 129 6266777600 3173919903 wheel (21328033+12533555200*j) = true := by
  have h := checked scan2_0 (j-0) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 0 ≤ j)] at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan3_0 : scan 6 129 6266777600 3173919903 wheel 63984099 12533555200 0 26 = true := by decide +kernel

private lemma scan3 (j : ℕ) (hj : j < 26) : probe 6 129 6266777600 3173919903 wheel (63984099+12533555200*j) = true := by
  have h := checked scan3_0 (j-0) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 0 ≤ j)] at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private lemma scan4_0 : scan 26 129 6266777600 3173919903 wheel 277264429 12533555200 0 26 = true := by decide +kernel

private lemma scan4 (j : ℕ) (hj : j < 26) : probe 26 129 6266777600 3173919903 wheel (277264429+12533555200*j) = true := by
  have h := checked scan4_0 (j-0) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 0 ≤ j)] at h

private def opts (a b c E : ℕ) : Prop := (a = 1 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 1 ∧ b = 0 ∧ c = 2 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ E = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ E = 26) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ E = 6) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ E = 2) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ E = 26)
private instance (a b c E : ℕ) : Decidable (opts a b c E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 5, ∀ b : Fin 4, ∀ c : Fin 4, 
    D a b c*276922881 < 10^21 →
    (Nat.gcd (2*D a b c) (F a b c*4) ∣ 2 → opts a b c 2) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 5 → opts a b c 5) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 6 → opts a b c 6) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 26 → opts a b c 26) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 129 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 26230743*((11^a*31^b*37^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (26230743*((11^a*31^b*37^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (26230743*((11^a*31^b*37^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 26230743*((11^a*31^b*37^c)*M) < 10^21 at total
  have hn : 26230743*M < 10^21 := (Nat.mul_le_mul_left 26230743
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 11^a*31^b*37^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 129 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 26230743 p0 := by
    rw [show 26230743 = 3^3*7^1*11^2*31^1*37^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 129 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 26230743 p1 := by
    rw [show 26230743 = 3^3*7^1*11^2*31^1*37^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 129 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 26230743 p2 := by
    rw [show 26230743 = 3^3*7^1*11^2*31^1*37^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 129 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 26230743 p3 := by
    rw [show 26230743 = 3^3*7^1*11^2*31^1*37^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 26230743 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 823295 := by
    by_contra! h
    have top : 16641*823296*823296 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 823296 ≤ p2^a2)) (by omega : 823296 ≤ p3^a3))
    omega
  have mx : bounded 823295 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 823295) a0) (bound_pwr P1 (by omega : p1 ≤ 823295) a1)) (bound_pwr P2 (by omega : p2 ≤ 823295) a2))
  let U := (11^a*31^b*37^c)*(p0^a0*p1^a1*p2^a2)
  have cut : (11^a*31^b*37^c)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 823295 (p3^a3) ∨ 31*p3^a3+54 ≤ 25522217*U := by
    right
    have us : 2146689 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 11^a*31^b*37^c))
    have top : 2146689*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 276922881 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*276922881 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 11^a*31^b*37^c ≤ 137667 := by unfold D at lt; omega
  have ha : a < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 11) h) (by positivity : 0 < 31^b)) (by positivity : 0 < 37^c))
    omega
  have hb : b < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 11^a) (Nat.pow_le_pow_right (by decide : 0 < 31) h)) (by positivity : 0 < 37^c))
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 11^a) (by positivity : 0 < 31^b)) (Nat.pow_le_pow_right (by decide : 0 < 37) h))
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 11 ∣ 26230743)).pow_left a,(cp.of_dvd_left (by decide : 31 ∣ 26230743)).pow_left b⟩),(cp.of_dvd_left (by decide : 37 ∣ 26230743)).pow_left c⟩)⟩
  have rel : 26230743*((11^a*31^b*37^c)*M) = (216783*(31^b*37^c)*M)*11^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (216783*(31^b*37^c)*M) (11^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 31 11).pow_left _,(by decide : Nat.Coprime 37 11).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 11 ∣ 26230743)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 11) (by decide : 11 ≤ 823295) a) (bound_pwr (by decide : Nat.Prime 31) (by decide : 31 ≤ 823295) b)) (bound_pwr (by decide : Nat.Prime 37) (by decide : 37 ≤ 823295) c)) mx
  have pl : p0 < p1 := by omega
  have pdv : p0*p1 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _)
  have cap : 129*p1^3 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : p1 ≤ p1^a1)) (by omega : p1 ≤ p2^a2)) (by omega : p1 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 129 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 129^7 ≤ 129^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 129^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 129 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 129 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 129 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 129 ≤ p3) a3))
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
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (11:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 26230743] at he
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
  obtain ⟨V,hV⟩ := divM
  have raw := he
  rw [hV,← mul_assoc (F a b c)] at he
  have dv : Nat.gcd (2*D a b c) (F a b c*4) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v5,v6,v26⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ lt
  have ok : opts a b c E := by
    rcases eq with rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v5 dv
    · exact v6 dv
    · exact v26 dv
  clear * - a b c E ok M total he raw V P0 P1 pl pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have eq : 96179391*M+1 = 379781120*V := by
      change 2*(288538173*M)+6 = 2278686720*V at he
      linarith only [he]
    have rem : M % 379781120 = 320152769 := by
      have h : 96179391*M+1 ≡ 0 [MOD 379781120] := by
        change (96179391*M+1)%379781120 = 0%379781120
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 96179391*320152769+1 ≡ 0 [MOD 379781120] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 379781120 96179391 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 288538173*M < 10^21 at total
    change 2*(288538173*M)+6 = 569671680*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 131669586279*M+1 = 520300134400*V := by
      change 2*(395008758837*M)+6 = 3121800806400*V at he
      linarith only [he]
    have rem : M % 520300134400 = 449226925481 := by
      have h : 131669586279*M+1 ≡ 0 [MOD 520300134400] := by
        change (131669586279*M+1)%520300134400 = 0%520300134400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 131669586279*449226925481+1 ≡ 0 [MOD 520300134400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 520300134400 131669586279 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 395008758837*M < 10^21 at total
    have lower : 449226925481 ≤ M := rem ▸ Nat.mod_le M 520300134400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 395008758837*449226925481)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3173919903*M+1 = 12533555200*V := by
      change 2*(3173919903*M)+2 = 25067110400*V at he
      linarith only [he]
    have rem : M % 12533555200 = 21328033 := by
      have h : 3173919903*M+1 ≡ 0 [MOD 12533555200] := by
        change (3173919903*M+1)%12533555200 = 0%12533555200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3173919903*21328033+1 ≡ 0 [MOD 12533555200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 12533555200 3173919903 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3173919903*M < 10^21 at total
    change 2*(3173919903*M)+2 = 6266777600*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan2
  · have eq : 3173919903*M+3 = 12533555200*V := by
      change 2*(3173919903*M)+6 = 25067110400*V at he
      linarith only [he]
    have rem : M % 12533555200 = 63984099 := by
      have h : 3173919903*M+3 ≡ 0 [MOD 12533555200] := by
        change (3173919903*M+3)%12533555200 = 0%12533555200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3173919903*63984099+3 ≡ 0 [MOD 12533555200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 12533555200 3173919903 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3173919903*M < 10^21 at total
    change 2*(3173919903*M)+6 = 6266777600*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan3
  · have eq : 3173919903*M+13 = 12533555200*V := by
      change 2*(3173919903*M)+26 = 25067110400*V at he
      linarith only [he]
    have rem : M % 12533555200 = 277264429 := by
      have h : 3173919903*M+13 ≡ 0 [MOD 12533555200] := by
        change (3173919903*M+13)%12533555200 = 0%12533555200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3173919903*277264429+13 ≡ 0 [MOD 12533555200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 12533555200 3173919903 = 1)
        (Nat.ModEq.add_right_cancel' 13 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3173919903*M < 10^21 at total
    change 2*(3173919903*M)+26 = 6266777600*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan4
  · have eq : 32797172331*M+1 = 129643961600*V := by
      change 2*(98391516993*M)+6 = 777863769600*V at he
      linarith only [he]
    have rem : M % 129643961600 = 39257866429 := by
      have h : 32797172331*M+1 ≡ 0 [MOD 129643961600] := by
        change (32797172331*M+1)%129643961600 = 0%129643961600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 32797172331*39257866429+1 ≡ 0 [MOD 129643961600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 129643961600 32797172331 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 98391516993*M < 10^21 at total
    have lower : 39257866429 ≤ M := rem ▸ Nat.mod_le M 129643961600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 98391516993*39257866429)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 384044308263*M+1 = 1516569518080*V := by
      change 2*(384044308263*M)+2 = 3033139036160*V at he
      linarith only [he]
    have rem : M % 1516569518080 = 391805876073 := by
      have h : 384044308263*M+1 ≡ 0 [MOD 1516569518080] := by
        change (384044308263*M+1)%1516569518080 = 0%1516569518080
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 384044308263*391805876073+1 ≡ 0 [MOD 1516569518080] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1516569518080 384044308263 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 384044308263*M < 10^21 at total
    have lower : 391805876073 ≤ M := rem ▸ Nat.mod_le M 1516569518080
    exact (not_lt_of_ge (by decide : 10^21 ≤ 384044308263*391805876073)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 384044308263*M+3 = 1516569518080*V := by
      change 2*(384044308263*M)+6 = 3033139036160*V at he
      linarith only [he]
    have rem : M % 1516569518080 = 1175417628219 := by
      have h : 384044308263*M+3 ≡ 0 [MOD 1516569518080] := by
        change (384044308263*M+3)%1516569518080 = 0%1516569518080
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 384044308263*1175417628219+3 ≡ 0 [MOD 1516569518080] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1516569518080 384044308263 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 384044308263*M < 10^21 at total
    have lower : 1175417628219 ≤ M := rem ▸ Nat.mod_le M 1516569518080
    exact (not_lt_of_ge (by decide : 10^21 ≤ 384044308263*1175417628219)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 384044308263*M+13 = 1516569518080*V := by
      change 2*(384044308263*M)+26 = 3033139036160*V at he
      linarith only [he]
    have rem : M % 1516569518080 = 543767834709 := by
      have h : 384044308263*M+13 ≡ 0 [MOD 1516569518080] := by
        change (384044308263*M+13)%1516569518080 = 0%1516569518080
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 384044308263*543767834709+13 ≡ 0 [MOD 1516569518080] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1516569518080 384044308263 = 1)
        (Nat.ModEq.add_right_cancel' 13 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 384044308263*M < 10^21 at total
    have lower : 543767834709 ≤ M := rem ▸ Nat.mod_le M 1516569518080
    exact (not_lt_of_ge (by decide : 10^21 ≤ 384044308263*543767834709)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have eq0 : 3 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 26230743*((11^a*31^b*37^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
