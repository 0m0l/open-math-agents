import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R3_H4_R1_H1_R1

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

private def start : Finset ℕ := insert 99 (insert 81 (insert 77 (insert 63 (insert 47 (seed)))))
private lemma init : band start 27 := by
  refine add_band (d:=99) (by decide) ?_ (by decide)
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=77) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 11, 21, 27, 33, 47, 63, 77, 81, 99, 141, 189, 231, 243, 297, 329, 423, 517, 567, 693, 729, 891, 987, 1269, 1551, 1701, 2079, 2187, 2673, 2961, 3619, 3807, 4653, 5103, 6237, 8019, 8883, 10857, 11421, 13959, 15309, 18711, 24057, 26649, 32571, 34263, 41877, 56133, 79947, 97713, 102789, 125631, 168399, 239841, 293139, 376893, 719523, 879417, 1130679, 2638251]
set_option maxRecDepth 6000 in
private lemma cert : testChain 7914753 33 27 7199487 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c : ℕ) := 7914753*(7^a*11^b*47^c)
private def F (a b c : ℕ) := geo 3 7*geo 7 (1+a)*geo 11 (1+b)*geo 47 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^7*7^(1+a)*11^(1+b)*47^(1+c) by unfold D; simp only [pow_add]; ring]
  have cp3 : Nat.Coprime (3^7*7^(1+a)*11^(1+b)) (47^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 7 47).pow_left _⟩,(by decide : Nat.Coprime 11 47).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^7*7^(1+a)) (11^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 11).pow_left _,(by decide : Nat.Coprime 7 11).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^7) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 11), pp (by decide : Nat.Prime 47)]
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

private def wheel : ℕ := 1046322248591969947499039362662952313119442645521837107384098209556854703828264398196758421712367190993062011826876505861905813621385722628389241720214572813750754455998751365120185294279180075991830
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 485, 49 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p q E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 49 ≤ q)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (pl : p < q)
    (dp : p*q ∣ M) (cap : 49*q^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 49*485^4)
    (cert : scan E 49 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : q < 485 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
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
private lemma scan0 : scan 6 49 710684160 371993391 wheel 1454227 473789440 0 5674 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan2 : scan 6 49 20284569600 10534536243 wheel 9603332879 13523046400 0 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan8 : scan 6 49 35534208000 18227676159 wheel 18671201283 23689472000 0 2 = true := by decide +kernel

private def opts (a b c E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 2 ∧ c = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 1 ∧ E = 2) ∨ (a = 0 ∧ b = 3 ∧ c = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 1 ∧ E = 26) ∨ (a = 0 ∧ b = 5 ∧ c = 0 ∧ E = 6) ∨ (a = 1 ∧ b = 3 ∧ c = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 2 ∧ c = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ E = 6)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c E : ℕ) : Decidable (opts a b c E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 7, ∀ b : Fin 6, ∀ c : Fin 4, 
    D a b c*282475249 < 10^21 →
    (Nat.gcd (2*D a b c) (F a b c*4) ∣ 2 → opts a b c 2) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 5 → opts a b c 5) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 6 → opts a b c 6) ∧ (Nat.gcd (2*D a b c) (F a b c*4) ∣ 26 → opts a b c 26) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 : ℕ}
    (l0 : 49 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3) (l4 : p3+2 ≤ p4)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3) (u4 : 0 < a4)
    (total : 7914753*((7^a*11^b*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)) < 10^21) (hw : (7914753*((7^a*11^b*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4))).Weird)
    (hd : ∀ d ∈ (7914753*((7^a*11^b*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3*p4^a4
  change 7914753*((7^a*11^b*47^c)*M) < 10^21 at total
  have hn : 7914753*M < 10^21 := (Nat.mul_le_mul_left 7914753
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*11^b*47^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 49 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 7914753 p0 := by
    rw [show 7914753 = 3^7*7^1*11^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 7,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 49 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 7914753 p1 := by
    rw [show 7914753 = 3^7*7^1*11^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 7,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 49 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 7914753 p2 := by
    rw [show 7914753 = 3^7*7^1*11^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 7,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 49 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 7914753 p3 := by
    rw [show 7914753 = 3^7*7^1*11^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 7,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩
  have po4 := Nat.le_self_pow u4.ne' p4
  have low4 : 49 ≤ p4^a4 := by omega
  have c4 : Nat.Coprime 7914753 p4 := by
    rw [show 7914753 = 3^7*7^1*11^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P4).mpr (by omega)).pow_left 7,((Nat.coprime_primes (by decide : Nat.Prime 7) P4).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P4).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P4).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 7914753 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩,c4.pow_right _⟩
  have maxP : p3 ≤ 218164 := by
    by_contra! h
    have top : 117649*218165*218165 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) (by omega : 218165 ≤ p3^a3)) (by omega : 218165 ≤ p4^a4))
    omega
  have mx : bounded 218164 (p0^a0*p1^a1*p2^a2*p3^a3) := (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 218164) a0) (bound_pwr P1 (by omega : p1 ≤ 218164) a1)) (bound_pwr P2 (by omega : p2 ≤ 218164) a2)) (bound_pwr P3 (by omega : p3 ≤ 218164) a3))
  let U := (7^a*11^b*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3)
  have cut : (7^a*11^b*47^c)*M = U*p4^a4 := by unfold U M; simp only [mul_assoc]
  have last : bounded 218164 (p4^a4) ∨ 33*p4^a4+54 ≤ 7199487*U := by
    right
    have us : 5764801 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*11^b*47^c))
    have top : 5764801*p4^a4 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) le_rfl
    omega
  have mlow : 282475249 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) low4)
  have lt : D a b c*282475249 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*11^b*47^c ≤ 447282 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 11^b)) (by positivity : 0 < 47^c))
    omega
  have hb : b < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 11) h)) (by positivity : 0 < 47^c))
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 11^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h))
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 7914753)).pow_left a,(cp.of_dvd_left (by decide : 11 ∣ 7914753)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 7914753)).pow_left c⟩)⟩
  have rel : 7914753*((7^a*11^b*47^c)*M) = (1130679*(11^b*47^c)*M)*7^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (1130679*(11^b*47^c)*M) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 11 7).pow_left _,(by decide : Nat.Coprime 47 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 7914753)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 218164) a) (bound_pwr (by decide : Nat.Prime 11) (by decide : 11 ≤ 218164) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 218164) c)) mx
  have pl : p0 < p1 := by omega
  have pdv : p0*p1 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _) _)
  have cap : 49*p1^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : p1 ≤ p1^a1)) (by omega : p1 ≤ p2^a2)) (by omega : p1 ≤ p3^a3)) (by omega : p1 ≤ p4^a4))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 49 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with (((h|h)|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P4).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3+a4 ≤ 8 := by
    by_contra! h
    have low : 49^9 ≤ 49^(a0+a1+a2+a3+a4) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add,pow_add] at low
    have big : 49^9 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 49 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 49 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 49 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 49 ≤ p3) a3)) (Nat.pow_le_pow_left (by omega : 49 ≤ p4) a4))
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
    have cross4 : Nat.Coprime (p0^a0*p1^a1*p2^a2*p3^a3) (p4^a4) := by
      apply Nat.Coprime.pow_right
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨((Nat.coprime_primes P0 P4).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P4).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P4).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P3 P4).mpr (by omega)).pow_left _⟩
    unfold M
    rw [sig_mul cross4,sig_mul cross3,sig_mul cross2,sig_mul cross1]
    clear * - bound P0 u0 l0 P1 u1 l1 P2 u2 l2 P3 u3 l3 P4 u4 l4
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
    have tw4 (h : a4=1) : 2 ∣ sig (p4^a4) := by
      rw [h,pow_one,sig_prime P4]
      obtain ⟨k,hk⟩ := P4.odd_of_ne_two (by omega)
      omega
    by_cases h0 : a0 = 1
    · by_cases h1 : a1 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3)))) (one_dvd (sig (p4^a4))))
      by_cases h2 : a2 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3)))) (one_dvd (sig (p4^a4))))
      by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3)) (one_dvd (sig (p4^a4))))
      by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3)))) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    by_cases h1 : a1 = 1
    · by_cases h2 : a2 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3)))) (one_dvd (sig (p4^a4))))
      by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3)) (one_dvd (sig (p4^a4))))
      by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3)))) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    by_cases h2 : a2 = 1
    · by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3)) (one_dvd (sig (p4^a4))))
      by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3)))) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    by_cases h3 : a3 = 1
    · by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3)) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    clear tw0 tw1 tw2 tw3 tw4
    omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 7914753] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have eq : 123997797*M+1 = 473789440*V := by
      change 2*(371993391*M)+6 = 2842736640*V at he
      linarith only [he]
    have rem : M % 473789440 = 1454227 := by
      have h : 123997797*M+1 ≡ 0 [MOD 473789440] := by
        change (123997797*M+1)%473789440 = 0%473789440
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 123997797*1454227+1 ≡ 0 [MOD 473789440] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 473789440 123997797 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 371993391*M < 10^21 at total
    change 2*(371993391*M)+6 = 710684160*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 15003733437*M+1 = 57802311680*V := by
      change 2*(45011200311*M)+6 = 346813870080*V at he
      linarith only [he]
    have rem : M % 57802311680 = 42519677547 := by
      have h : 15003733437*M+1 ≡ 0 [MOD 57802311680] := by
        change (15003733437*M+1)%57802311680 = 0%57802311680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 15003733437*42519677547+1 ≡ 0 [MOD 57802311680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 57802311680 15003733437 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 45011200311*M < 10^21 at total
    have lower : 42519677547 ≤ M := rem ▸ Nat.mod_le M 57802311680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 45011200311*42519677547)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3511512081*M+1 = 13523046400*V := by
      change 2*(10534536243*M)+6 = 81138278400*V at he
      linarith only [he]
    have rem : M % 13523046400 = 9603332879 := by
      have h : 3511512081*M+1 ≡ 0 [MOD 13523046400] := by
        change (3511512081*M+1)%13523046400 = 0%13523046400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3511512081*9603332879+1 ≡ 0 [MOD 13523046400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 13523046400 3511512081 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10534536243*M < 10^21 at total
    change 2*(10534536243*M)+6 = 20284569600*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan2
  · have eq : 495123203421*M+1 = 1907594732800*V := by
      change 2*(495123203421*M)+2 = 3815189465600*V at he
      linarith only [he]
    have rem : M % 1907594732800 = 1054296273419 := by
      have h : 495123203421*M+1 ≡ 0 [MOD 1907594732800] := by
        change (495123203421*M+1)%1907594732800 = 0%1907594732800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 495123203421*1054296273419+1 ≡ 0 [MOD 1907594732800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1907594732800 495123203421 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 495123203421*M < 10^21 at total
    have lower : 1054296273419 ≤ M := rem ▸ Nat.mod_le M 1907594732800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 495123203421*1054296273419)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 495123203421*M+3 = 1907594732800*V := by
      change 2*(495123203421*M)+6 = 3815189465600*V at he
      linarith only [he]
    have rem : M % 1907594732800 = 1255294087457 := by
      have h : 495123203421*M+3 ≡ 0 [MOD 1907594732800] := by
        change (495123203421*M+3)%1907594732800 = 0%1907594732800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 495123203421*1255294087457+3 ≡ 0 [MOD 1907594732800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1907594732800 495123203421 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 495123203421*M < 10^21 at total
    have lower : 1255294087457 ≤ M := rem ▸ Nat.mod_le M 1907594732800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 495123203421*1255294087457)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 495123203421*M+13 = 1907594732800*V := by
      change 2*(495123203421*M)+26 = 3815189465600*V at he
      linarith only [he]
    have rem : M % 1907594732800 = 352688424847 := by
      have h : 495123203421*M+13 ≡ 0 [MOD 1907594732800] := by
        change (495123203421*M+13)%1907594732800 = 0%1907594732800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 495123203421*352688424847+13 ≡ 0 [MOD 1907594732800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1907594732800 495123203421 = 1)
        (Nat.ModEq.add_right_cancel' 13 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 495123203421*M < 10^21 at total
    have lower : 352688424847 ≤ M := rem ▸ Nat.mod_le M 1907594732800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 495123203421*352688424847)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 424892961801*M+1 = 1636298690560*V := by
      change 2*(1274678885403*M)+6 = 9817792143360*V at he
      linarith only [he]
    have rem : M % 1636298690560 = 481887028679 := by
      have h : 424892961801*M+1 ≡ 0 [MOD 1636298690560] := by
        change (424892961801*M+1)%1636298690560 = 0%1636298690560
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 424892961801*481887028679+1 ≡ 0 [MOD 1636298690560] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1636298690560 424892961801 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1274678885403*M < 10^21 at total
    have lower : 481887028679 ≤ M := rem ▸ Nat.mod_le M 1636298690560
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1274678885403*481887028679)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1155287474649*M+1 = 4530537490400*V := by
      change 2*(3465862423947*M)+6 = 27183224942400*V at he
      linarith only [he]
    have rem : M % 4530537490400 = 43070960151 := by
      have h : 1155287474649*M+1 ≡ 0 [MOD 4530537490400] := by
        change (1155287474649*M+1)%4530537490400 = 0%4530537490400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1155287474649*43070960151+1 ≡ 0 [MOD 4530537490400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4530537490400 1155287474649 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3465862423947*M < 10^21 at total
    have lower : 43070960151 ≤ M := rem ▸ Nat.mod_le M 4530537490400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3465862423947*43070960151)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 6075892053*M+1 = 23689472000*V := by
      change 2*(18227676159*M)+6 = 142136832000*V at he
      linarith only [he]
    have rem : M % 23689472000 = 18671201283 := by
      have h : 6075892053*M+1 ≡ 0 [MOD 23689472000] := by
        change (6075892053*M+1)%23689472000 = 0%23689472000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6075892053*18671201283+1 ≡ 0 [MOD 23689472000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 23689472000 6075892053 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 18227676159*M < 10^21 at total
    change 2*(18227676159*M)+6 = 35534208000*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan8
  · have eq : 735182938413*M+1 = 2890115584000*V := by
      change 2*(2205548815239*M)+6 = 17340693504000*V at he
      linarith only [he]
    have rem : M % 2890115584000 = 2721115314523 := by
      have h : 735182938413*M+1 ≡ 0 [MOD 2890115584000] := by
        change (735182938413*M+1)%2890115584000 = 0%2890115584000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 735182938413*2721115314523+1 ≡ 0 [MOD 2890115584000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2890115584000 735182938413 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2205548815239*M < 10^21 at total
    have lower : 2721115314523 ≤ M := rem ▸ Nat.mod_le M 2890115584000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2205548815239*2721115314523)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 172064091969*M+1 = 676152320000*V := by
      change 2*(516192275907*M)+6 = 4056913920000*V at he
      linarith only [he]
    have rem : M % 676152320000 = 629983575871 := by
      have h : 172064091969*M+1 ≡ 0 [MOD 676152320000] := by
        change (172064091969*M+1)%676152320000 = 0%676152320000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 172064091969*629983575871+1 ≡ 0 [MOD 676152320000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 676152320000 172064091969 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 516192275907*M < 10^21 at total
    have lower : 629983575871 ≤ M := rem ▸ Nat.mod_le M 676152320000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 516192275907*629983575871)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 42531244371*M+1 = 165885527680*V := by
      change 2*(127593733113*M)+6 = 995313166080*V at he
      linarith only [he]
    have rem : M % 165885527680 = 51289955749 := by
      have h : 42531244371*M+1 ≡ 0 [MOD 165885527680] := by
        change (42531244371*M+1)%165885527680 = 0%165885527680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 42531244371*51289955749+1 ≡ 0 [MOD 165885527680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 165885527680 42531244371 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 127593733113*M < 10^21 at total
    have lower : 51289955749 ≤ M := rem ▸ Nat.mod_le M 165885527680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 127593733113*51289955749)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R3_H4_R1_H1_R1.H2 := by
  intro xs ys ht _
  obtain ⟨s0,ht,hl0⟩ := ht
  obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
  obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain rfl := List.forall₂_nil_left_iff.mp s4
  obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨p4,a4⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons,List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, l4, _, P4, _, u4, _⟩
  have eq0 : 7 = e0 := g0 rfl
  subst e0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  intro n hn hw hd
  have en : n = 7914753*((7^a*11^b*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 l4 P0 P1 P2 P3 P4 u0 u1 u2 u3 u4 hn hw hd
