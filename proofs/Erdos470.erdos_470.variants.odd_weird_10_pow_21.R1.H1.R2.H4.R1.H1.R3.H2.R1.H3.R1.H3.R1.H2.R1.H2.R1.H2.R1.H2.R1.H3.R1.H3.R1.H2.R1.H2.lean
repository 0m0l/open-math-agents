import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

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

private def seed : Finset ℕ := {1,3,7,9,19,21}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 19 := by
  intro i lo hi
  change i+19 ≤ 60 at hi
  have top : i ≤ 41 := by omega
  interval_cases i
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{1,19},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{3,19},by decide,by decide⟩
  · exact ⟨{1,3,19},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{1,3,21},by decide,by decide⟩
  · exact ⟨{7,19},by decide,by decide⟩
  · exact ⟨{1,7,19},by decide,by decide⟩
  · exact ⟨{9,19},by decide,by decide⟩
  · exact ⟨{3,7,19},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,9,19},by decide,by decide⟩
  · exact ⟨{1,3,9,19},by decide,by decide⟩
  · exact ⟨{3,9,21},by decide,by decide⟩
  · exact ⟨{1,3,9,21},by decide,by decide⟩
  · exact ⟨{7,9,19},by decide,by decide⟩
  · exact ⟨{1,7,9,19},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{3,7,9,19},by decide,by decide⟩
  · exact ⟨{1,3,7,9,19},by decide,by decide⟩
  · exact ⟨{19,21},by decide,by decide⟩
  · exact ⟨{1,19,21},by decide,by decide⟩

private def start : Finset ℕ := insert 123 (insert 69 (insert 63 (insert 57 (insert 47 (insert 41 (insert 23 (seed)))))))
private lemma init : band start 19 := by
  refine add_band (d:=123) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=57) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  refine add_band (d:=41) (by decide) ?_ (by decide)
  refine add_band (d:=23) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 19, 21, 23, 41, 47, 57, 63, 69, 123, 133, 141, 161, 171, 207, 287, 329, 369, 399, 423, 437, 483, 779, 861, 893, 943, 987, 1081, 1197, 1311, 1449, 1681, 1927, 2337, 2583, 2679, 2829, 2961, 3059, 3243, 3933, 5043, 5453, 5781, 6251, 6601, 7011, 7567, 8037, 8487, 9177, 9729, 11767, 13489, 15129, 16359, 17343, 17917, 18753, 19803, 20539, 22701, 27531, 31939, 35301, 36613, 38663, 40467, 44321, 49077, 53751, 56259, 59409, 61617, 68103, 79007, 95817, 105903, 109839, 115989, 121401, 125419, 132963, 143773, 161253, 184851, 223573, 237021, 256291, 270641, 287451, 310247, 329517, 347967, 376257, 398889, 431319, 553049, 670719, 711063, 734597, 768873, 811923, 842099, 930741, 1128771, 1293957, 1501133, 1659147, 1817161, 2012157, 2203791, 2306619, 2435769, 2526297, 2792223, 4503399, 4977441, 5142179, 5451483, 5894693, 6611373, 7578891, 10507931, 12720127, 13510197, 15426537, 16354449, 17684079, 31523793, 34526059, 38160381, 46279611, 53052237, 94571379, 103578177, 114481143, 241682413, 310734531, 725047239]
set_option maxRecDepth 6000 in
private lemma cert : testChain 2175141717 23 19 1953441963 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f : ℕ) := 2175141717*(7^a*19^b*23^c*47^f)
private def F (a b c f : ℕ) := geo 3 2*geo 7 (1+a)*geo 19 (1+b)*geo 23 (1+c)*geo 41 2*geo 47 (1+f)
private lemma sigD (a b c f : ℕ) : sig (D a b c f) = F a b c f := by
  rw [show D a b c f = 3^2*7^(1+a)*19^(1+b)*23^(1+c)*41^2*47^(1+f) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*7^(1+a)*19^(1+b)*23^(1+c)*41^2) (47^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 7 47).pow_left _⟩,(by decide : Nat.Coprime 19 47).pow_left _⟩,(by decide : Nat.Coprime 23 47).pow_left _⟩,(by decide : Nat.Coprime 41 47).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*7^(1+a)*19^(1+b)*23^(1+c)) (41^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 41).pow_left _,(by decide : Nat.Coprime 7 41).pow_left _⟩,(by decide : Nat.Coprime 19 41).pow_left _⟩,(by decide : Nat.Coprime 23 41).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*7^(1+a)*19^(1+b)) (23^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 7 23).pow_left _⟩,(by decide : Nat.Coprime 19 23).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*7^(1+a)) (19^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 19).pow_left _,(by decide : Nat.Coprime 7 19).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 19), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 47)]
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

private def wheel : ℕ := 6853237086613402904325039546665345564280764694650259095088048661767515843425416072058440776120316130065616287922166491177483476421157520059738606431843168970457691831918941537385700453432846542341423915156456627748553688168162795250966210890914859947899911558322981972705573745561147211796197739439695219610453884644462421380168396264503845785159077237162279985433516857719431167309653221504019122557228857030538029402655807787789043766489181779145671597051960736767637173121034491249565299020949538472484855561112835394836077078608438970744177709981646411102019388052693715892406717187586841224945843998049358996272706410708307771265050166583929741545799955093010098437655871619041483293772363027998899568338092105446446142037761017016878185935360135514081736956269366772906295720182291698521577536053744932399481036859600944485541354202579566877761620621397864265326968768705245955140190
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 2109, 49 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p q E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 49 ≤ q)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (pl : p < q)
    (dp : p*q ∣ M) (cap : 49*q^3 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 49*2109^3)
    (cert : scan E 49 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : q < 2109 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 3
    omega
  have g : 49^2 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 18 49 4128583680 2175141717 wheel 160068123 917463040 0 501 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan1 : scan 6 49 194129445120 102231660699 wheel 2692522823 129419630080 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan2 : scan 18 49 194129445120 102231660699 wheel 8077568469 129419630080 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan10 : scan 18 49 78649519104 41327692623 wheel 6631059161 17477670912 0 2 = true := by decide +kernel

private def opts (a b c f E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 2 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 14) ∨ (a = 0 ∧ b = 0 ∧ c = 2 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 2 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 2 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 3 ∧ f = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 3 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 2 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 2 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 14) ∨ (a = 2 ∧ b = 0 ∧ c = 2 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ E = 18)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f E : ℕ) : Decidable (opts a b c f E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 6, ∀ b : Fin 4, ∀ c : Fin 4, ∀ f : Fin 3, 
    D a b c f*5764801 < 10^21 →
    (Nat.gcd (2*D a b c f) (F a b c f*4) ∣ 2 → opts a b c f 2) ∧ (Nat.gcd (2*D a b c f) (F a b c f*4) ∣ 5 → opts a b c f 5) ∧ (Nat.gcd (2*D a b c f) (F a b c f*4) ∣ 6 → opts a b c f 6) ∧ (Nat.gcd (2*D a b c f) (F a b c f*4) ∣ 14 → opts a b c f 14) ∧ (Nat.gcd (2*D a b c f) (F a b c f*4) ∣ 15 → opts a b c f 15) ∧ (Nat.gcd (2*D a b c f) (F a b c f*4) ∣ 18 → opts a b c f 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 49 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 2175141717*((7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (2175141717*((7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (2175141717*((7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 2175141717*((7^a*19^b*23^c*47^f)*M) < 10^21 at total
  have hn : 2175141717*M < 10^21 := (Nat.mul_le_mul_left 2175141717
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*19^b*23^c*47^f))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 49 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 2175141717 p0 := by
    rw [show 2175141717 = 3^2*7^1*19^1*23^1*41^2*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 49 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 2175141717 p1 := by
    rw [show 2175141717 = 3^2*7^1*19^1*23^1*41^2*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 49 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 2175141717 p2 := by
    rw [show 2175141717 = 3^2*7^1*19^1*23^1*41^2*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 49 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 2175141717 p3 := by
    rw [show 2175141717 = 3^2*7^1*19^1*23^1*41^2*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 2175141717 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 84932257 := by
    by_contra! h
    have top : 2401*84932258*84932258 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 84932258 ≤ p2^a2)) (by omega : 84932258 ≤ p3^a3))
    omega
  have mx : bounded 84932257 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 84932257) a0) (bound_pwr P1 (by omega : p1 ≤ 84932257) a1)) (bound_pwr P2 (by omega : p2 ≤ 84932257) a2))
  let U := (7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*19^b*23^c*47^f)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 84932257 (p3^a3) ∨ 23*p3^a3+38 ≤ 1953441963*U := by
    right
    have us : 117649 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*19^b*23^c*47^f))
    have top : 117649*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 5764801 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f*5764801 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*19^b*23^c*47^f ≤ 79749 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 19^b)) (by positivity : 0 < 23^c)) (by positivity : 0 < 47^f))
    omega
  have hb : b < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 19) h)) (by positivity : 0 < 23^c)) (by positivity : 0 < 47^f))
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 19^b)) (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 47^f))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 19^b)) (by positivity : 0 < 23^c)) (Nat.pow_le_pow_right (by decide : 0 < 47) h))
    omega
  have cross : Nat.Coprime (D a b c f) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 2175141717)).pow_left a,(cp.of_dvd_left (by decide : 19 ∣ 2175141717)).pow_left b⟩),(cp.of_dvd_left (by decide : 23 ∣ 2175141717)).pow_left c⟩),(cp.of_dvd_left (by decide : 47 ∣ 2175141717)).pow_left f⟩)⟩
  have rel : 2175141717*((7^a*19^b*23^c*47^f)*M) = (310734531*(19^b*23^c*47^f)*M)*7^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (310734531*(19^b*23^c*47^f)*M) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨(by decide : Nat.Coprime 19 7).pow_left _,(by decide : Nat.Coprime 23 7).pow_left _⟩,(by decide : Nat.Coprime 47 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 2175141717)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 84932257) a) (bound_pwr (by decide : Nat.Prime 19) (by decide : 19 ≤ 84932257) b)) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 84932257) c)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 84932257) f)) mx
  have pl : p0 < p1 := by omega
  have pdv : p0*p1 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _)
  have cap : 49*p1^3 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : p1 ≤ p1^a1)) (by omega : p1 ≤ p2^a2)) (by omega : p1 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 49 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 49^7 ≤ 49^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 49^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 49 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 49 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 49 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 49 ≤ p3) a3))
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
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 2175141717] at he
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
  have dv : Nat.gcd (2*D a b c f) (F a b c f*4) ∣ E := by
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
  clear * - a b c f E ok M total he raw V P0 P1 pl pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 241682413*M+1 = 917463040*V := by
      change 2*(2175141717*M)+18 = 16514334720*V at he
      linarith only [he]
    have rem : M % 917463040 = 160068123 := by
      have h : 241682413*M+1 ≡ 0 [MOD 917463040] := by
        change (241682413*M+1)%917463040 = 0%917463040
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 241682413*160068123+1 ≡ 0 [MOD 917463040] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 917463040 241682413 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2175141717*M < 10^21 at total
    change 2*(2175141717*M)+18 = 4128583680*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 34077220233*M+1 = 129419630080*V := by
      change 2*(102231660699*M)+6 = 776517780480*V at he
      linarith only [he]
    have rem : M % 129419630080 = 2692522823 := by
      have h : 34077220233*M+1 ≡ 0 [MOD 129419630080] := by
        change (34077220233*M+1)%129419630080 = 0%129419630080
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 34077220233*2692522823+1 ≡ 0 [MOD 129419630080] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 129419630080 34077220233 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 102231660699*M < 10^21 at total
    change 2*(102231660699*M)+6 = 194129445120*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan1
  · have eq : 34077220233*M+3 = 129419630080*V := by
      change 2*(102231660699*M)+18 = 776517780480*V at he
      linarith only [he]
    have rem : M % 129419630080 = 8077568469 := by
      have h : 34077220233*M+3 ≡ 0 [MOD 129419630080] := by
        change (34077220233*M+3)%129419630080 = 0%129419630080
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 34077220233*8077568469+3 ≡ 0 [MOD 129419630080] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 129419630080 34077220233 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 102231660699*M < 10^21 at total
    change 2*(102231660699*M)+18 = 194129445120*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan2
  · have eq : 533876450317*M+1 = 2027593318400*V := by
      change 2*(4804888052853*M)+18 = 36496679731200*V at he
      linarith only [he]
    have rem : M % 2027593318400 = 1196712031547 := by
      have h : 533876450317*M+1 ≡ 0 [MOD 2027593318400] := by
        change (533876450317*M+1)%2027593318400 = 0%2027593318400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 533876450317*1196712031547+1 ≡ 0 [MOD 2027593318400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2027593318400 533876450317 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4804888052853*M < 10^21 at total
    have lower : 1196712031547 ≤ M := rem ▸ Nat.mod_le M 2027593318400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4804888052853*1196712031547)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 335904028011*M+1 = 1278018847040*V := by
      change 2*(2351328196077*M)+14 = 17892263858560*V at he
      linarith only [he]
    have rem : M % 1278018847040 = 157593030909 := by
      have h : 335904028011*M+1 ≡ 0 [MOD 1278018847040] := by
        change (335904028011*M+1)%1278018847040 = 0%1278018847040
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 335904028011*157593030909+1 ≡ 0 [MOD 1278018847040] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1278018847040 335904028011 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2351328196077*M < 10^21 at total
    have lower : 157593030909 ≤ M := rem ▸ Nat.mod_le M 1278018847040
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2351328196077*157593030909)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 127849996477*M+1 = 486255411200*V := by
      change 2*(1150649968293*M)+18 = 8752597401600*V at he
      linarith only [he]
    have rem : M % 486255411200 = 289521460587 := by
      have h : 127849996477*M+1 ≡ 0 [MOD 486255411200] := by
        change (127849996477*M+1)%486255411200 = 0%486255411200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 127849996477*289521460587+1 ≡ 0 [MOD 486255411200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 486255411200 127849996477 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1150649968293*M < 10^21 at total
    have lower : 289521460587 ≤ M := rem ▸ Nat.mod_le M 486255411200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1150649968293*289521460587)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 18026849503257*M+1 = 68592403942400*V := by
      change 2*(54080548509771*M)+6 = 411554423654400*V at he
      linarith only [he]
    have rem : M % 68592403942400 = 22098223438807 := by
      have h : 18026849503257*M+1 ≡ 0 [MOD 68592403942400] := by
        change (18026849503257*M+1)%68592403942400 = 0%68592403942400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 18026849503257*22098223438807+1 ≡ 0 [MOD 68592403942400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 68592403942400 18026849503257 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 54080548509771*M < 10^21 at total
    have lower : 22098223438807 ≤ M := rem ▸ Nat.mod_le M 68592403942400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 54080548509771*22098223438807)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 18026849503257*M+3 = 68592403942400*V := by
      change 2*(54080548509771*M)+18 = 411554423654400*V at he
      linarith only [he]
    have rem : M % 68592403942400 = 66294670316421 := by
      have h : 18026849503257*M+3 ≡ 0 [MOD 68592403942400] := by
        change (18026849503257*M+3)%68592403942400 = 0%68592403942400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 18026849503257*66294670316421+3 ≡ 0 [MOD 68592403942400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 68592403942400 18026849503257 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 54080548509771*M < 10^21 at total
    have lower : 66294670316421 ≤ M := rem ▸ Nat.mod_le M 68592403942400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 54080548509771*66294670316421)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8821649756913*M+1 = 33551738055680*V := by
      change 2*(26464949270739*M)+6 = 201310428334080*V at he
      linarith only [he]
    have rem : M % 33551738055680 = 1190879557103 := by
      have h : 8821649756913*M+1 ≡ 0 [MOD 33551738055680] := by
        change (8821649756913*M+1)%33551738055680 = 0%33551738055680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8821649756913*1190879557103+1 ≡ 0 [MOD 33551738055680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 33551738055680 8821649756913 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 26464949270739*M < 10^21 at total
    have lower : 1190879557103 ≤ M := rem ▸ Nat.mod_le M 33551738055680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 26464949270739*1190879557103)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8821649756913*M+3 = 33551738055680*V := by
      change 2*(26464949270739*M)+18 = 201310428334080*V at he
      linarith only [he]
    have rem : M % 33551738055680 = 3572638671309 := by
      have h : 8821649756913*M+3 ≡ 0 [MOD 33551738055680] := by
        change (8821649756913*M+3)%33551738055680 = 0%33551738055680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8821649756913*3572638671309+3 ≡ 0 [MOD 33551738055680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 33551738055680 8821649756913 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 26464949270739*M < 10^21 at total
    have lower : 3572638671309 ≤ M := rem ▸ Nat.mod_le M 33551738055680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 26464949270739*3572638671309)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4591965847*M+1 = 17477670912*V := by
      change 2*(41327692623*M)+18 = 314598076416*V at he
      linarith only [he]
    have rem : M % 17477670912 = 6631059161 := by
      have h : 4591965847*M+1 ≡ 0 [MOD 17477670912] := by
        change (4591965847*M+1)%17477670912 = 0%17477670912
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4591965847*6631059161+1 ≡ 0 [MOD 17477670912] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 17477670912 4591965847 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 41327692623*M < 10^21 at total
    change 2*(41327692623*M)+18 = 78649519104*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan10
  · have eq : 215822394809*M+1 = 821814651008*V := by
      change 2*(1942401553281*M)+18 = 14792663718144*V at he
      linarith only [he]
    have rem : M % 821814651008 = 704399807223 := by
      have h : 215822394809*M+1 ≡ 0 [MOD 821814651008] := by
        change (215822394809*M+1)%821814651008 = 0%821814651008
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 215822394809*704399807223+1 ≡ 0 [MOD 821814651008] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 821814651008 215822394809 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1942401553281*M < 10^21 at total
    have lower : 704399807223 ≤ M := rem ▸ Nat.mod_le M 821814651008
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1942401553281*704399807223)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 10143652556023*M+1 = 38625652715520*V := by
      change 2*(91292873004207*M)+18 = 695261748879360*V at he
      linarith only [he]
    have rem : M % 38625652715520 = 30957104089913 := by
      have h : 10143652556023*M+1 ≡ 0 [MOD 38625652715520] := by
        change (10143652556023*M+1)%38625652715520 = 0%38625652715520
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 10143652556023*30957104089913+1 ≡ 0 [MOD 38625652715520] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 38625652715520 10143652556023 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 91292873004207*M < 10^21 at total
    have lower : 30957104089913 ≤ M := rem ▸ Nat.mod_le M 38625652715520
    exact (not_lt_of_ge (by decide : 10^21 ≤ 91292873004207*30957104089913)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2429149933063*M+1 = 9263165583360*V := by
      change 2*(21862349397567*M)+18 = 166736980500480*V at he
      linarith only [he]
    have rem : M % 9263165583360 = 5365327114313 := by
      have h : 2429149933063*M+1 ≡ 0 [MOD 9263165583360] := by
        change (2429149933063*M+1)%9263165583360 = 0%9263165583360
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2429149933063*5365327114313+1 ≡ 0 [MOD 9263165583360] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9263165583360 2429149933063 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 21862349397567*M < 10^21 at total
    have lower : 5365327114313 ≤ M := rem ▸ Nat.mod_le M 9263165583360
    exact (not_lt_of_ge (by decide : 10^21 ≤ 21862349397567*5365327114313)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 87247351093*M+1 = 332121620480*V := by
      change 2*(785226159837*M)+18 = 5978189168640*V at he
      linarith only [he]
    have rem : M % 332121620480 = 115039126243 := by
      have h : 87247351093*M+1 ≡ 0 [MOD 332121620480] := by
        change (87247351093*M+1)%332121620480 = 0%332121620480
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 87247351093*115039126243+1 ≡ 0 [MOD 332121620480] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 332121620480 87247351093 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 785226159837*M < 10^21 at total
    have lower : 115039126243 ≤ M := rem ▸ Nat.mod_le M 332121620480
    exact (not_lt_of_ge (by decide : 10^21 ≤ 785226159837*115039126243)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 12301876504113*M+1 = 46849906088960*V := by
      change 2*(36905629512339*M)+6 = 281099436533760*V at he
      linarith only [he]
    have rem : M % 46849906088960 = 35660313840943 := by
      have h : 12301876504113*M+1 ≡ 0 [MOD 46849906088960] := by
        change (12301876504113*M+1)%46849906088960 = 0%46849906088960
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 12301876504113*35660313840943+1 ≡ 0 [MOD 46849906088960] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 46849906088960 12301876504113 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 36905629512339*M < 10^21 at total
    have lower : 35660313840943 ≤ M := rem ▸ Nat.mod_le M 46849906088960
    exact (not_lt_of_ge (by decide : 10^21 ≤ 36905629512339*35660313840943)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 12301876504113*M+3 = 46849906088960*V := by
      change 2*(36905629512339*M)+18 = 281099436533760*V at he
      linarith only [he]
    have rem : M % 46849906088960 = 13281129344909 := by
      have h : 12301876504113*M+3 ≡ 0 [MOD 46849906088960] := by
        change (12301876504113*M+3)%46849906088960 = 0%46849906088960
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 12301876504113*13281129344909+3 ≡ 0 [MOD 46849906088960] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 46849906088960 12301876504113 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 36905629512339*M < 10^21 at total
    have lower : 13281129344909 ≤ M := rem ▸ Nat.mod_le M 46849906088960
    exact (not_lt_of_ge (by decide : 10^21 ≤ 36905629512339*13281129344909)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1657699670767*M+1 = 6310356662272*V := by
      change 2*(14919297036903*M)+18 = 113586419920896*V at he
      linarith only [he]
    have rem : M % 6310356662272 = 5844480437233 := by
      have h : 1657699670767*M+1 ≡ 0 [MOD 6310356662272] := by
        change (1657699670767*M+1)%6310356662272 = 0%6310356662272
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1657699670767*5844480437233+1 ≡ 0 [MOD 6310356662272] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6310356662272 1657699670767 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14919297036903*M < 10^21 at total
    have lower : 5844480437233 ≤ M := rem ▸ Nat.mod_le M 6310356662272
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14919297036903*5844480437233)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11842438237*M+1 = 45873152000*V := by
      change 2*(106581944133*M)+18 = 825716736000*V at he
      linarith only [he]
    have rem : M % 45873152000 = 24063266827 := by
      have h : 11842438237*M+1 ≡ 0 [MOD 45873152000] := by
        change (11842438237*M+1)%45873152000 = 0%45873152000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11842438237*24063266827+1 ≡ 0 [MOD 45873152000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 45873152000 11842438237 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 106581944133*M < 10^21 at total
    have lower : 24063266827 ≤ M := rem ▸ Nat.mod_le M 45873152000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 106581944133*24063266827)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1669783791417*M+1 = 6470981504000*V := by
      change 2*(5009351374251*M)+6 = 38825889024000*V at he
      linarith only [he]
    have rem : M % 6470981504000 = 4928565760247 := by
      have h : 1669783791417*M+1 ≡ 0 [MOD 6470981504000] := by
        change (1669783791417*M+1)%6470981504000 = 0%6470981504000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1669783791417*4928565760247+1 ≡ 0 [MOD 6470981504000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6470981504000 1669783791417 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5009351374251*M < 10^21 at total
    have lower : 4928565760247 ≤ M := rem ▸ Nat.mod_le M 6470981504000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5009351374251*4928565760247)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1669783791417*M+3 = 6470981504000*V := by
      change 2*(5009351374251*M)+18 = 38825889024000*V at he
      linarith only [he]
    have rem : M % 6470981504000 = 1843734272741 := by
      have h : 1669783791417*M+3 ≡ 0 [MOD 6470981504000] := by
        change (1669783791417*M+3)%6470981504000 = 0%6470981504000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1669783791417*1843734272741+3 ≡ 0 [MOD 6470981504000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6470981504000 1669783791417 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5009351374251*M < 10^21 at total
    have lower : 1843734272741 ≤ M := rem ▸ Nat.mod_le M 6470981504000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5009351374251*1843734272741)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 16459297372539*M+1 = 63900942352000*V := by
      change 2*(115215081607773*M)+14 = 894613192928000*V at he
      linarith only [he]
    have rem : M % 63900942352000 = 63252108104141 := by
      have h : 16459297372539*M+1 ≡ 0 [MOD 63900942352000] := by
        change (16459297372539*M+1)%63900942352000 = 0%63900942352000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 16459297372539*63252108104141+1 ≡ 0 [MOD 63900942352000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 63900942352000 16459297372539 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 115215081607773*M < 10^21 at total
    have lower : 63252108104141 ≤ M := rem ▸ Nat.mod_le M 63900942352000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 115215081607773*63252108104141)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 6264649827373*M+1 = 24312770560000*V := by
      change 2*(56381848446357*M)+18 = 437629870080000*V at he
      linarith only [he]
    have rem : M % 24312770560000 = 10376049513563 := by
      have h : 6264649827373*M+1 ≡ 0 [MOD 24312770560000] := by
        change (6264649827373*M+1)%24312770560000 = 0%24312770560000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6264649827373*10376049513563+1 ≡ 0 [MOD 24312770560000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 24312770560000 6264649827373 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 56381848446357*M < 10^21 at total
    have lower : 10376049513563 ≤ M := rem ▸ Nat.mod_le M 24312770560000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 56381848446357*10376049513563)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 225006326503*M+1 = 873883545600*V := by
      change 2*(2025056938527*M)+18 = 15729903820800*V at he
      linarith only [he]
    have rem : M % 873883545600 = 343625064233 := by
      have h : 225006326503*M+1 ≡ 0 [MOD 873883545600] := by
        change (225006326503*M+1)%873883545600 = 0%873883545600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 225006326503*343625064233+1 ≡ 0 [MOD 873883545600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 873883545600 225006326503 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2025056938527*M < 10^21 at total
    have lower : 343625064233 ≤ M := rem ▸ Nat.mod_le M 873883545600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2025056938527*343625064233)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 10575297345641*M+1 = 41090732550400*V := by
      change 2*(95177676110769*M)+18 = 739633185907200*V at he
      linarith only [he]
    have rem : M % 41090732550400 = 37935251545639 := by
      have h : 10575297345641*M+1 ≡ 0 [MOD 41090732550400] := by
        change (10575297345641*M+1)%41090732550400 = 0%41090732550400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 10575297345641*37935251545639+1 ≡ 0 [MOD 41090732550400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 41090732550400 10575297345641 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 95177676110769*M < 10^21 at total
    have lower : 37935251545639 ≤ M := rem ▸ Nat.mod_le M 41090732550400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 95177676110769*37935251545639)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4275120203557*M+1 = 16606081024000*V := by
      change 2*(38476081832013*M)+18 = 298909458432000*V at he
      linarith only [he]
    have rem : M % 16606081024000 = 5831421076307 := by
      have h : 4275120203557*M+1 ≡ 0 [MOD 16606081024000] := by
        change (4275120203557*M+1)%16606081024000 = 0%16606081024000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4275120203557*5831421076307+1 ≡ 0 [MOD 16606081024000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16606081024000 4275120203557 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 38476081832013*M < 10^21 at total
    have lower : 5831421076307 ≤ M := rem ▸ Nat.mod_le M 16606081024000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 38476081832013*5831421076307)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 82897067659*M+1 = 321226746880*V := by
      change 2*(746073608931*M)+18 = 5782081443840*V at he
      linarith only [he]
    have rem : M % 321226746880 = 314867161821 := by
      have h : 82897067659*M+1 ≡ 0 [MOD 321226746880] := by
        change (82897067659*M+1)%321226746880 = 0%321226746880
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 82897067659*314867161821+1 ≡ 0 [MOD 321226746880] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 321226746880 82897067659 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 746073608931*M < 10^21 at total
    have lower : 314867161821 ≤ M := rem ▸ Nat.mod_le M 321226746880
    exact (not_lt_of_ge (by decide : 10^21 ≤ 746073608931*314867161821)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11688486539919*M+1 = 45313047981760*V := by
      change 2*(35065459619757*M)+6 = 271878287890560*V at he
      linarith only [he]
    have rem : M % 45313047981760 = 15513384207761 := by
      have h : 11688486539919*M+1 ≡ 0 [MOD 45313047981760] := by
        change (11688486539919*M+1)%45313047981760 = 0%45313047981760
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11688486539919*15513384207761+1 ≡ 0 [MOD 45313047981760] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 45313047981760 11688486539919 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 35065459619757*M < 10^21 at total
    have lower : 15513384207761 ≤ M := rem ▸ Nat.mod_le M 45313047981760
    exact (not_lt_of_ge (by decide : 10^21 ≤ 35065459619757*15513384207761)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11688486539919*M+3 = 45313047981760*V := by
      change 2*(35065459619757*M)+18 = 271878287890560*V at he
      linarith only [he]
    have rem : M % 45313047981760 = 1227104641523 := by
      have h : 11688486539919*M+3 ≡ 0 [MOD 45313047981760] := by
        change (11688486539919*M+3)%45313047981760 = 0%45313047981760
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11688486539919*1227104641523+3 ≡ 0 [MOD 45313047981760] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 45313047981760 11688486539919 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 35065459619757*M < 10^21 at total
    have lower : 1227104641523 ≤ M := rem ▸ Nat.mod_le M 45313047981760
    exact (not_lt_of_ge (by decide : 10^21 ≤ 35065459619757*1227104641523)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1575044285521*M+1 = 6119369528064*V := by
      change 2*(14175398569689*M)+18 = 110148651505152*V at he
      linarith only [he]
    have rem : M % 6119369528064 = 4934722517327 := by
      have h : 1575044285521*M+1 ≡ 0 [MOD 6119369528064] := by
        change (1575044285521*M+1)%6119369528064 = 0%6119369528064
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1575044285521*4934722517327+1 ≡ 0 [MOD 6119369528064] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6119369528064 1575044285521 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14175398569689*M < 10^21 at total
    have lower : 4934722517327 ≤ M := rem ▸ Nat.mod_le M 6119369528064
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14175398569689*4934722517327)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4061956315291*M+1 = 15741028060160*V := by
      change 2*(36557606837619*M)+18 = 283338505082880*V at he
      linarith only [he]
    have rem : M % 15741028060160 = 935446126189 := by
      have h : 4061956315291*M+1 ≡ 0 [MOD 15741028060160] := by
        change (4061956315291*M+1)%15741028060160 = 0%15741028060160
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4061956315291*935446126189+1 ≡ 0 [MOD 15741028060160] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 15741028060160 4061956315291 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 36557606837619*M < 10^21 at total
    have lower : 935446126189 ≤ M := rem ▸ Nat.mod_le M 15741028060160
    exact (not_lt_of_ge (by decide : 10^21 ≤ 36557606837619*935446126189)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have eq4 : 2 = e4 := g4 rfl
  subst e4
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h5
  intro n hn hw hd
  have en : n = 2175141717*((7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
