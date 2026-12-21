import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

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

private lemma powFive (a : ℕ) : 4*sig (13^a) ≤ 5*13^a := by
  rw [show sig (13^a) = ∑ v ∈ range (a+1), 13^v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 13)]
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

private def start : Finset ℕ := insert 91 (insert 81 (insert 73 (insert 63 (insert 57 (insert 39 (insert 27 (seed)))))))
private lemma init : band start 19 := by
  refine add_band (d:=91) (by decide) ?_ (by decide)
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=73) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=57) (by decide) ?_ (by decide)
  refine add_band (d:=39) (by decide) ?_ (by decide)
  refine add_band (d:=27) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 13, 19, 21, 27, 39, 57, 63, 73, 81, 91, 117, 133, 171, 189, 219, 243, 247, 273, 351, 399, 511, 513, 567, 657, 729, 741, 819, 949, 1053, 1197, 1387, 1533, 1539, 1701, 1729, 1971, 2223, 2457, 2847, 3159, 3591, 4161, 4599, 4617, 5103, 5187, 5913, 6643, 6669, 7371, 8541, 9477, 9709, 10773, 12483, 13797, 13851, 15561, 17739, 18031, 19929, 20007, 22113, 25623, 29127, 32319, 37449, 41391, 46683, 53217, 54093, 59787, 60021, 66339, 76869, 87381, 96957, 112347, 124173, 126217, 140049, 162279, 179361, 180063, 230607, 262143, 337041, 372519, 378651, 420147, 486837, 538083, 691821, 786429, 1011123, 1135953, 1260441, 1460511, 1614249, 2359287, 3407859, 4381533, 4842747, 7077861, 10223577, 13144599, 30670731]
set_option maxRecDepth 6000 in
private lemma cert : testChain 92012193 21 19 89163487 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c : ℕ) := 92012193*(13^a*19^b*73^c)
private def F (a b c : ℕ) := geo 3 6*geo 7 1*geo 13 (1+a)*geo 19 (1+b)*geo 73 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^6*7^1*13^(1+a)*19^(1+b)*73^(1+c) by unfold D; simp only [pow_add]; ring]
  have cp4 : Nat.Coprime (3^6*7^1*13^(1+a)*19^(1+b)) (73^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 73).pow_left _,(by decide : Nat.Coprime 7 73).pow_left _⟩,(by decide : Nat.Coprime 13 73).pow_left _⟩,(by decide : Nat.Coprime 19 73).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^6*7^1*13^(1+a)) (19^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 19).pow_left _,(by decide : Nat.Coprime 7 19).pow_left _⟩,(by decide : Nat.Coprime 13 19).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^6*7^1) (13^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 13).pow_left _,(by decide : Nat.Coprime 7 13).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^6) (7^1) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 13), pp (by decide : Nat.Prime 19), pp (by decide : Nat.Prime 73)]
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

private def wheel : ℕ := 329449451006812784947155047562287917507780159093130099716179788800453927000534567855571484397121716156823035669223983732606306018930177367184608840124215296408786770278935170616873788530486606313217933540864768133710876509202083831539310578372090334057825652928307314629830901746143002716933273340139602579249181379211962365918746829576875197529355621448618291436045315625210628403151917633823825702631679046917314605282848654318952277182449367235352519650360229800380854277297024677232264144960354922822263631937121335272630539983699830886867905366678284217987831051045024197709217761358909692875047606622717125162063780933371858755045762695285533094440228733112147815023540295182997027262526820597251102111613849081150149214875386225111433048006969758652776452562006413416244318246992491048698921110478336518927043140605789602723722942952778436449676858207360897790654221110891404120862979067593690437761047286480525825012162818303630
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 2235, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p q E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 75 ≤ q)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (pl : p < q)
    (dp : p*q ∣ M) (cap : 75*q^3 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 75*2235^3)
    (cert : scan E 75 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : q < 2235 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 3
    omega
  have g : 75^2 ≤ Nat.gcd M wheel := by
    have mp : 0 < M := lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos hq.pos _)) cap
    have lp := rough p hp (dvd_trans (dvd_mul_right _ _) dp)
    have lq := rough q hq (dvd_trans (dvd_mul_left _ _) dp)
    have ap : p ∣ wheel := wheel_ok ⟨p,pl.trans small⟩ lp hp
    have aq : q ∣ wheel := wheel_ok ⟨q,small⟩ lq hq
    have cp := (Nat.coprime_primes hp hq).mpr pl.ne
    exact (Nat.mul_le_mul lp lq).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp)
      (Nat.dvd_gcd dp (cp.mul_dvd_of_dvd_of_dvd ap aq)))
  have check := checked cert _ hn
  rw [zero_add,eq] at check
  rw [← mul_assoc] at sigma
  rw [safe rough g sigma] at check
  exact Bool.false_ne_true check

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan0 : scan 6 75 2368224960 1196158509 wheel 1507705873 1578816640 0 529 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan1 : scan 18 75 2368224960 1196158509 wheel 1365484339 1578816640 0 529 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan2 : scan 18 75 172912425120 87319571157 wheel 6807733723 38424983360 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan3 : scan 18 75 45114685488 22727011671 wheel 9756661249 10025485664 0 4 = true := by decide +kernel

private def opts (a b c E : ℕ) : Prop := (a = 1 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ E = 6) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 2 ∧ c = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ E = 6) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ E = 2) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ E = 18) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ E = 6) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ E = 18)
private instance (a b c E : ℕ) : Decidable (opts a b c E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 5, ∀ b : Fin 5, ∀ c : Fin 3, 
    D a b c*31640625 < 10^21 →
    (Nat.gcd (2*D a b c) (F a b c*4) ∣ 2 → opts a b c 2) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 5 → opts a b c 5) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 6 → opts a b c 6) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 15 → opts a b c 15) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 18 → opts a b c 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 75 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 92012193*((13^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (92012193*((13^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (92012193*((13^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 92012193*((13^a*19^b*73^c)*M) < 10^21 at total
  have hn : 92012193*M < 10^21 := (Nat.mul_le_mul_left 92012193
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 13^a*19^b*73^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 75 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 92012193 p0 := by
    rw [show 92012193 = 3^6*7^1*13^1*19^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 75 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 92012193 p1 := by
    rw [show 92012193 = 3^6*7^1*13^1*19^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 75 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 92012193 p2 := by
    rw [show 92012193 = 3^6*7^1*13^1*19^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 75 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 92012193 p3 := by
    rw [show 92012193 = 3^6*7^1*13^1*19^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 6,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 92012193 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 4245878 := by
    by_contra! h
    have top : 5625*4245879*4245879 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 4245879 ≤ p2^a2)) (by omega : 4245879 ≤ p3^a3))
    omega
  have mx : bounded 4245878 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 4245878) a0) (bound_pwr P1 (by omega : p1 ≤ 4245878) a1)) (bound_pwr P2 (by omega : p2 ≤ 4245878) a2))
  let U := (13^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2)
  have cut : (13^a*19^b*73^c)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 4245878 (p3^a3) ∨ 21*p3^a3+38 ≤ 89163487*U := by
    right
    have us : 421875 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 13^a*19^b*73^c))
    have top : 421875*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 31640625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*31640625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 13^a*19^b*73^c ≤ 343486 := by unfold D at lt; omega
  have ha : a < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) h) (by positivity : 0 < 19^b)) (by positivity : 0 < 73^c))
    omega
  have hb : b < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 13^a) (Nat.pow_le_pow_right (by decide : 0 < 19) h)) (by positivity : 0 < 73^c))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 13^a) (by positivity : 0 < 19^b)) (Nat.pow_le_pow_right (by decide : 0 < 73) h))
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 13 ∣ 92012193)).pow_left a,(cp.of_dvd_left (by decide : 19 ∣ 92012193)).pow_left b⟩),(cp.of_dvd_left (by decide : 73 ∣ 92012193)).pow_left c⟩)⟩
  have rel : 92012193*((13^a*19^b*73^c)*M) = (7077861*(19^b*73^c)*M)*13^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (7077861*(19^b*73^c)*M) (13^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 19 13).pow_left _,(by decide : Nat.Coprime 73 13).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 13 ∣ 92012193)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 13) (by decide : 13 ≤ 4245878) a) (bound_pwr (by decide : Nat.Prime 19) (by decide : 19 ≤ 4245878) b)) (bound_pwr (by decide : Nat.Prime 73) (by decide : 73 ≤ 4245878) c)) mx
  have pl : p0 < p1 := by omega
  have pdv : p0*p1 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _)
  have cap : 75*p1^3 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : p1 ≤ p1^a1)) (by omega : p1 ≤ p2^a2)) (by omega : p1 ≤ p3^a3))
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
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (13:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 92012193] at he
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
  clear * - a b c E ok M total he raw V P0 P1 pl pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have eq : 398719503*M+1 = 1578816640*V := by
      change 2*(1196158509*M)+6 = 9472899840*V at he
      linarith only [he]
    have rem : M % 1578816640 = 1507705873 := by
      have h : 398719503*M+1 ≡ 0 [MOD 1578816640] := by
        change (398719503*M+1)%1578816640 = 0%1578816640
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 398719503*1507705873+1 ≡ 0 [MOD 1578816640] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1578816640 398719503 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1196158509*M < 10^21 at total
    change 2*(1196158509*M)+6 = 2368224960*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 398719503*M+3 = 1578816640*V := by
      change 2*(1196158509*M)+18 = 9472899840*V at he
      linarith only [he]
    have rem : M % 1578816640 = 1365484339 := by
      have h : 398719503*M+3 ≡ 0 [MOD 1578816640] := by
        change (398719503*M+3)%1578816640 = 0%1578816640
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 398719503*1365484339+3 ≡ 0 [MOD 1578816640] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1578816640 398719503 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1196158509*M < 10^21 at total
    change 2*(1196158509*M)+18 = 2368224960*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan1
  · have eq : 9702174573*M+1 = 38424983360*V := by
      change 2*(87319571157*M)+18 = 691649700480*V at he
      linarith only [he]
    have rem : M % 38424983360 = 6807733723 := by
      have h : 9702174573*M+1 ≡ 0 [MOD 38424983360] := by
        change (9702174573*M+1)%38424983360 = 0%38424983360
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9702174573*6807733723+1 ≡ 0 [MOD 38424983360] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 38424983360 9702174573 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 87319571157*M < 10^21 at total
    change 2*(87319571157*M)+18 = 172912425120*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan2
  · have eq : 2525223519*M+1 = 10025485664*V := by
      change 2*(22727011671*M)+18 = 180458741952*V at he
      linarith only [he]
    have rem : M % 10025485664 = 9756661249 := by
      have h : 2525223519*M+1 ≡ 0 [MOD 10025485664] := by
        change (2525223519*M+1)%10025485664 = 0%10025485664
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2525223519*9756661249+1 ≡ 0 [MOD 10025485664] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 10025485664 2525223519 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 22727011671*M < 10^21 at total
    change 2*(22727011671*M)+18 = 45114685488*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan3
  · have eq : 143937740583*M+1 = 571531623680*V := by
      change 2*(431813221749*M)+6 = 3429189742080*V at he
      linarith only [he]
    have rem : M % 571531623680 = 100759793513 := by
      have h : 143937740583*M+1 ≡ 0 [MOD 571531623680] := by
        change (143937740583*M+1)%571531623680 = 0%571531623680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 143937740583*100759793513+1 ≡ 0 [MOD 571531623680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 571531623680 143937740583 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 431813221749*M < 10^21 at total
    have lower : 100759793513 ≤ M := rem ▸ Nat.mod_le M 571531623680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 431813221749*100759793513)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 143937740583*M+3 = 571531623680*V := by
      change 2*(431813221749*M)+18 = 3429189742080*V at he
      linarith only [he]
    have rem : M % 571531623680 = 302279380539 := by
      have h : 143937740583*M+3 ≡ 0 [MOD 571531623680] := by
        change (143937740583*M+3)%571531623680 = 0%571531623680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 143937740583*302279380539+3 ≡ 0 [MOD 571531623680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 571531623680 143937740583 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 431813221749*M < 10^21 at total
    have lower : 302279380539 ≤ M := rem ▸ Nat.mod_le M 571531623680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 431813221749*302279380539)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3502485020853*M+1 = 13909843976320*V := by
      change 2*(31522365187677*M)+18 = 250377191573760*V at he
      linarith only [he]
    have rem : M % 13909843976320 = 7631263129443 := by
      have h : 3502485020853*M+1 ≡ 0 [MOD 13909843976320] := by
        change (3502485020853*M+1)%13909843976320 = 0%13909843976320
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3502485020853*7631263129443+1 ≡ 0 [MOD 13909843976320] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 13909843976320 3502485020853 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 31522365187677*M < 10^21 at total
    have lower : 7631263129443 ≤ M := rem ▸ Nat.mod_le M 13909843976320
    exact (not_lt_of_ge (by decide : 10^21 ≤ 31522365187677*7631263129443)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2734817071077*M+1 = 10859179790752*V := by
      change 2*(8204451213231*M)+6 = 65155078744512*V at he
      linarith only [he]
    have rem : M % 10859179790752 = 2408183132275 := by
      have h : 2734817071077*M+1 ≡ 0 [MOD 10859179790752] := by
        change (2734817071077*M+1)%10859179790752 = 0%10859179790752
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2734817071077*2408183132275+1 ≡ 0 [MOD 10859179790752] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 10859179790752 2734817071077 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8204451213231*M < 10^21 at total
    have lower : 2408183132275 ≤ M := rem ▸ Nat.mod_le M 10859179790752
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8204451213231*2408183132275)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2734817071077*M+3 = 10859179790752*V := by
      change 2*(8204451213231*M)+18 = 65155078744512*V at he
      linarith only [he]
    have rem : M % 10859179790752 = 7224549396825 := by
      have h : 2734817071077*M+3 ≡ 0 [MOD 10859179790752] := by
        change (2734817071077*M+3)%10859179790752 = 0%10859179790752
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2734817071077*7224549396825+3 ≡ 0 [MOD 10859179790752] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 10859179790752 2734817071077 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8204451213231*M < 10^21 at total
    have lower : 7224549396825 ≤ M := rem ▸ Nat.mod_le M 10859179790752
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8204451213231*7224549396825)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 202150788021*M+1 = 800822387840*V := by
      change 2*(202150788021*M)+2 = 1601644775680*V at he
      linarith only [he]
    have rem : M % 800822387840 = 572407497699 := by
      have h : 202150788021*M+1 ≡ 0 [MOD 800822387840] := by
        change (202150788021*M+1)%800822387840 = 0%800822387840
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 202150788021*572407497699+1 ≡ 0 [MOD 800822387840] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 800822387840 202150788021 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 202150788021*M < 10^21 at total
    have lower : 572407497699 ≤ M := rem ▸ Nat.mod_le M 800822387840
    exact (not_lt_of_ge (by decide : 10^21 ≤ 202150788021*572407497699)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 202150788021*M+3 = 800822387840*V := by
      change 2*(202150788021*M)+6 = 1601644775680*V at he
      linarith only [he]
    have rem : M % 800822387840 = 115577717417 := by
      have h : 202150788021*M+3 ≡ 0 [MOD 800822387840] := by
        change (202150788021*M+3)%800822387840 = 0%800822387840
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 202150788021*115577717417+3 ≡ 0 [MOD 800822387840] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 800822387840 202150788021 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 202150788021*M < 10^21 at total
    have lower : 115577717417 ≤ M := rem ▸ Nat.mod_le M 800822387840
    exact (not_lt_of_ge (by decide : 10^21 ≤ 202150788021*115577717417)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 202150788021*M+9 = 800822387840*V := by
      change 2*(202150788021*M)+18 = 1601644775680*V at he
      linarith only [he]
    have rem : M % 800822387840 = 346733152251 := by
      have h : 202150788021*M+9 ≡ 0 [MOD 800822387840] := by
        change (202150788021*M+9)%800822387840 = 0%800822387840
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 202150788021*346733152251+9 ≡ 0 [MOD 800822387840] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 800822387840 202150788021 = 1)
        (Nat.ModEq.add_right_cancel' 9 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 202150788021*M < 10^21 at total
    have lower : 346733152251 ≤ M := rem ▸ Nat.mod_le M 800822387840
    exact (not_lt_of_ge (by decide : 10^21 ≤ 202150788021*346733152251)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4919002508511*M+1 = 19490285412160*V := by
      change 2*(14757007525533*M)+6 = 116941712472960*V at he
      linarith only [he]
    have rem : M % 19490285412160 = 8501537579169 := by
      have h : 4919002508511*M+1 ≡ 0 [MOD 19490285412160] := by
        change (4919002508511*M+1)%19490285412160 = 0%19490285412160
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4919002508511*8501537579169+1 ≡ 0 [MOD 19490285412160] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 19490285412160 4919002508511 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14757007525533*M < 10^21 at total
    have lower : 8501537579169 ≤ M := rem ▸ Nat.mod_le M 19490285412160
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14757007525533*8501537579169)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4919002508511*M+3 = 19490285412160*V := by
      change 2*(14757007525533*M)+18 = 116941712472960*V at he
      linarith only [he]
    have rem : M % 19490285412160 = 6014327325347 := by
      have h : 4919002508511*M+3 ≡ 0 [MOD 19490285412160] := by
        change (4919002508511*M+3)%19490285412160 = 0%19490285412160
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4919002508511*6014327325347+3 ≡ 0 [MOD 19490285412160] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 19490285412160 4919002508511 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14757007525533*M < 10^21 at total
    have lower : 6014327325347 ≤ M := rem ▸ Nat.mod_le M 19490285412160
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14757007525533*6014327325347)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1280288324133*M+1 = 5085222162784*V := by
      change 2*(3840864972399*M)+6 = 30511332976704*V at he
      linarith only [he]
    have rem : M % 5085222162784 = 3430652459443 := by
      have h : 1280288324133*M+1 ≡ 0 [MOD 5085222162784] := by
        change (1280288324133*M+1)%5085222162784 = 0%5085222162784
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1280288324133*3430652459443+1 ≡ 0 [MOD 5085222162784] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5085222162784 1280288324133 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3840864972399*M < 10^21 at total
    have lower : 3430652459443 ≤ M := rem ▸ Nat.mod_le M 5085222162784
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3840864972399*3430652459443)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1280288324133*M+3 = 5085222162784*V := by
      change 2*(3840864972399*M)+18 = 30511332976704*V at he
      linarith only [he]
    have rem : M % 5085222162784 = 121513052761 := by
      have h : 1280288324133*M+3 ≡ 0 [MOD 5085222162784] := by
        change (1280288324133*M+3)%5085222162784 = 0%5085222162784
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1280288324133*121513052761+3 ≡ 0 [MOD 5085222162784] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5085222162784 1280288324133 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3840864972399*M < 10^21 at total
    have lower : 121513052761 ≤ M := rem ▸ Nat.mod_le M 5085222162784
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3840864972399*121513052761)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have en : n = 92012193*((13^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
