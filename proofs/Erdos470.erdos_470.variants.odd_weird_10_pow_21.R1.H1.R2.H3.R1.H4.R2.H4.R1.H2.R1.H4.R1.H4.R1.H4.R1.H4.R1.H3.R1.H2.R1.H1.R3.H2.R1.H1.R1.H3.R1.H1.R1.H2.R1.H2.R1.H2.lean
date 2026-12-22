import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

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

private def seed : Finset ℕ := {1,3,7,9,13,21,23}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 19 := by
  intro i lo hi
  change i+19 ≤ 77 at hi
  have top : i ≤ 58 := by omega
  interval_cases i
  · exact ⟨{3,7,9},by decide,by decide⟩
  · exact ⟨{7,13},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{9,13},by decide,by decide⟩
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{3,9,13},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{1,3,23},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{7,9,13},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,7,21},by decide,by decide⟩
  · exact ⟨{9,23},by decide,by decide⟩
  · exact ⟨{3,9,21},by decide,by decide⟩
  · exact ⟨{13,21},by decide,by decide⟩
  · exact ⟨{1,13,21},by decide,by decide⟩
  · exact ⟨{13,23},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{1,7,9,21},by decide,by decide⟩
  · exact ⟨{7,9,23},by decide,by decide⟩
  · exact ⟨{3,7,9,21},by decide,by decide⟩
  · exact ⟨{7,13,21},by decide,by decide⟩
  · exact ⟨{1,7,13,21},by decide,by decide⟩
  · exact ⟨{9,13,21},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{9,13,23},by decide,by decide⟩
  · exact ⟨{3,9,13,21},by decide,by decide⟩
  · exact ⟨{3,21,23},by decide,by decide⟩
  · exact ⟨{3,9,13,23},by decide,by decide⟩
  · exact ⟨{1,3,9,13,23},by decide,by decide⟩
  · exact ⟨{7,9,13,21},by decide,by decide⟩
  · exact ⟨{7,21,23},by decide,by decide⟩
  · exact ⟨{7,9,13,23},by decide,by decide⟩
  · exact ⟨{9,21,23},by decide,by decide⟩
  · exact ⟨{3,7,21,23},by decide,by decide⟩
  · exact ⟨{3,7,9,13,23},by decide,by decide⟩
  · exact ⟨{3,9,21,23},by decide,by decide⟩
  · exact ⟨{13,21,23},by decide,by decide⟩
  · exact ⟨{1,13,21,23},by decide,by decide⟩

private def start : Finset ℕ := insert 91 (insert 81 (insert 69 (insert 63 (insert 47 (insert 39 (insert 27 (seed)))))))
private lemma init : band start 19 := by
  refine add_band (d:=91) (by decide) ?_ (by decide)
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  refine add_band (d:=39) (by decide) ?_ (by decide)
  refine add_band (d:=27) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 13, 21, 23, 27, 39, 47, 63, 69, 81, 91, 117, 141, 161, 189, 207, 273, 299, 329, 351, 423, 483, 567, 611, 621, 819, 897, 987, 1053, 1081, 1269, 1449, 1833, 1863, 2093, 2457, 2691, 2961, 3243, 3807, 4277, 4347, 5499, 6279, 7371, 7567, 8073, 8883, 9729, 12831, 13041, 14053, 16497, 18837, 22701, 24219, 26649, 29187, 38493, 42159, 49491, 56511, 68103, 87561, 98371, 115479, 126477, 169533, 204309, 295113, 346437, 379431, 612927, 885339, 1138293, 2656017]
set_option maxRecDepth 6000 in
private lemma cert : testChain 7968051 23 19 7643853 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f : ℕ) := 7968051*(7^a*13^b*23^c*47^f)
private def F (a b c f : ℕ) := geo 3 4*geo 7 (1+a)*geo 13 (1+b)*geo 23 (1+c)*geo 47 (1+f)
private lemma sigD (a b c f : ℕ) : sig (D a b c f) = F a b c f := by
  rw [show D a b c f = 3^4*7^(1+a)*13^(1+b)*23^(1+c)*47^(1+f) by unfold D; simp only [pow_add]; ring]
  have cp4 : Nat.Coprime (3^4*7^(1+a)*13^(1+b)*23^(1+c)) (47^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 7 47).pow_left _⟩,(by decide : Nat.Coprime 13 47).pow_left _⟩,(by decide : Nat.Coprime 23 47).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^4*7^(1+a)*13^(1+b)) (23^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 7 23).pow_left _⟩,(by decide : Nat.Coprime 13 23).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^4*7^(1+a)) (13^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 13).pow_left _,(by decide : Nat.Coprime 7 13).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^4) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 13), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 47)]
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

private def wheel : ℕ := 86918222730125098774109707933209382552508497504654583965221264512536364703125897440457043040170990603007227011170923578870180330587546783480536717018013204514031746469314757425580937688204042173754549231857891854528445151903069648148506797458990195509212614389851726979613452847030
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 675, 49 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 49 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 675^4)
    (cert : scan E 49 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 675 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 49 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 18 49 9595536192 4868479161 wheel 464047919 533085344 0 385 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan6 : scan 18 49 34503422976 17505808047 wheel 112681273 1916856832 0 30 = true := by decide +kernel

private def opts (a b c f E : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 3 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 2 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 3 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 3 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 1 ∧ c = 3 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 2 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 5 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 0 ∧ b = 5 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 5 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 2 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 3 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 5 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18) ∨ (a = 3 ∧ b = 3 ∧ c = 0 ∧ f = 0 ∧ E = 18) ∨ (a = 5 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ E = 18)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f E : ℕ) : Decidable (opts a b c f E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 9, ∀ b : Fin 7, ∀ c : Fin 6, ∀ f : Fin 5, 
    D a b c f*5764801 < 10^21 →
    (Nat.gcd (2*D a b c f) (F a b c f) ∣ 2 → opts a b c f 2) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 5 → opts a b c f 5) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 6 → opts a b c f 6) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 15 → opts a b c f 15) ∧ (Nat.gcd (2*D a b c f) (F a b c f) ∣ 18 → opts a b c f 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 49 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 7968051*((7^a*13^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (7968051*((7^a*13^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (7968051*((7^a*13^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 7968051*((7^a*13^b*23^c*47^f)*M) < 10^21 at total
  have hn : 7968051*M < 10^21 := (Nat.mul_le_mul_left 7968051
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*13^b*23^c*47^f))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 49 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 7968051 p0 := by
    rw [show 7968051 = 3^4*7^1*13^1*23^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 49 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 7968051 p1 := by
    rw [show 7968051 = 3^4*7^1*13^1*23^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 49 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 7968051 p2 := by
    rw [show 7968051 = 3^4*7^1*13^1*23^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 49 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 7968051 p3 := by
    rw [show 7968051 = 3^4*7^1*13^1*23^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 7968051 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 332339 := by
    by_contra! h
    have top : 2401*332340*332340 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 332340 ≤ p2^a2)) (by omega : 332340 ≤ p3^a3))
    omega
  have mx : bounded 332339 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 332339) a0) (bound_pwr P1 (by omega : p1 ≤ 332339) a1)) (bound_pwr P2 (by omega : p2 ≤ 332339) a2))
  let U := (7^a*13^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*13^b*23^c*47^f)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 332339 (p3^a3) ∨ 23*p3^a3+38 ≤ 7643853*U := by
    right
    have us : 117649 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*13^b*23^c*47^f))
    have top : 117649*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 5764801 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f*5764801 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*13^b*23^c*47^f ≤ 21770257 := by unfold D at lt; omega
  have ha : a < 9 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 13^b)) (by positivity : 0 < 23^c)) (by positivity : 0 < 47^f))
    omega
  have hb : b < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 13) h)) (by positivity : 0 < 23^c)) (by positivity : 0 < 47^f))
    omega
  have hc : c < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 13^b)) (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 47^f))
    omega
  have hf : f < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 13^b)) (by positivity : 0 < 23^c)) (Nat.pow_le_pow_right (by decide : 0 < 47) h))
    omega
  have cross : Nat.Coprime (D a b c f) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 7968051)).pow_left a,(cp.of_dvd_left (by decide : 13 ∣ 7968051)).pow_left b⟩),(cp.of_dvd_left (by decide : 23 ∣ 7968051)).pow_left c⟩),(cp.of_dvd_left (by decide : 47 ∣ 7968051)).pow_left f⟩)⟩
  have rel : 7968051*((7^a*13^b*23^c*47^f)*M) = (1138293*(13^b*23^c*47^f)*M)*7^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (1138293*(13^b*23^c*47^f)*M) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨(by decide : Nat.Coprime 13 7).pow_left _,(by decide : Nat.Coprime 23 7).pow_left _⟩,(by decide : Nat.Coprime 47 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 7968051)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 332339) a) (bound_pwr (by decide : Nat.Prime 13) (by decide : 13 ≤ 332339) b)) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 332339) c)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 332339) f)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 49 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 7968051] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 540942129*M+1 = 533085344*sig M := by
      change 2*(4868479161*M)+18 = 9595536192*sig M at he
      linarith only [he]
    have rem : M % 533085344 = 464047919 := by
      have h : 540942129*M+1 ≡ 0 [MOD 533085344] := by
        change (540942129*M+1)%533085344 = 0%533085344
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 540942129*464047919+1 ≡ 0 [MOD 533085344] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 533085344 540942129 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4868479161*M < 10^21 at total
    change 2*(4868479161*M)+18 = 9595536192*sig M at he
    exact impossible rough P0 pdv cap he total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 1194941162961*M+1 = 1177596862112*sig M := by
      change 2*(10754470466649*M)+18 = 21196743518016*sig M at he
      linarith only [he]
    have rem : M % 1177596862112 = 896534199311 := by
      have h : 1194941162961*M+1 ≡ 0 [MOD 1177596862112] := by
        change (1194941162961*M+1)%1177596862112 = 0%1177596862112
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1194941162961*896534199311+1 ≡ 0 [MOD 1177596862112] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1177596862112 1194941162961 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10754470466649*M < 10^21 at total
    have lower : 896534199311 ≤ M := rem ▸ Nat.mod_le M 1177596862112
    exact (not_lt_of_ge (by decide : 10^21 ≤ 10754470466649*896534199311)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 286158386241*M+1 = 282535232320*sig M := by
      change 2*(2575425476169*M)+18 = 5085634181760*sig M at he
      linarith only [he]
    have rem : M % 282535232320 = 263216048639 := by
      have h : 286158386241*M+1 ≡ 0 [MOD 282535232320] := by
        change (286158386241*M+1)%282535232320 = 0%282535232320
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 286158386241*263216048639+1 ≡ 0 [MOD 282535232320] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 282535232320 286158386241 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2575425476169*M < 10^21 at total
    have lower : 263216048639 ≤ M := rem ▸ Nat.mod_le M 282535232320
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2575425476169*263216048639)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 140034954969*M+1 = 138201135424*sig M := by
      change 2*(1260314594721*M)+18 = 2487620437632*sig M at he
      linarith only [he]
    have rem : M % 138201135424 = 129008800023 := by
      have h : 140034954969*M+1 ≡ 0 [MOD 138201135424] := by
        change (140034954969*M+1)%138201135424 = 0%138201135424
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 140034954969*129008800023+1 ≡ 0 [MOD 138201135424] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 138201135424 140034954969 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1260314594721*M < 10^21 at total
    have lower : 129008800023 ≤ M := rem ▸ Nat.mod_le M 138201135424
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1260314594721*129008800023)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 19744928650629*M+1 = 19494997665748*sig M := by
      change 2*(59234785951887*M)+6 = 116969985994488*sig M at he
      linarith only [he]
    have rem : M % 19494997665748 = 9934856677051 := by
      have h : 19744928650629*M+1 ≡ 0 [MOD 19494997665748] := by
        change (19744928650629*M+1)%19494997665748 = 0%19494997665748
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 19744928650629*9934856677051+1 ≡ 0 [MOD 19494997665748] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 19494997665748 19744928650629 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 59234785951887*M < 10^21 at total
    have lower : 9934856677051 ≤ M := rem ▸ Nat.mod_le M 19494997665748
    exact (not_lt_of_ge (by decide : 10^21 ≤ 59234785951887*9934856677051)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 19744928650629*M+3 = 19494997665748*sig M := by
      change 2*(59234785951887*M)+18 = 116969985994488*sig M at he
      linarith only [he]
    have rem : M % 19494997665748 = 10309572365405 := by
      have h : 19744928650629*M+3 ≡ 0 [MOD 19494997665748] := by
        change (19744928650629*M+3)%19494997665748 = 0%19494997665748
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 19744928650629*10309572365405+3 ≡ 0 [MOD 19494997665748] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 19494997665748 19744928650629 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 59234785951887*M < 10^21 at total
    have lower : 10309572365405 ≤ M := rem ▸ Nat.mod_le M 19494997665748
    exact (not_lt_of_ge (by decide : 10^21 ≤ 59234785951887*10309572365405)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1945089783*M+1 = 1916856832*sig M := by
      change 2*(17505808047*M)+18 = 34503422976*sig M at he
      linarith only [he]
    have rem : M % 1916856832 = 112681273 := by
      have h : 1945089783*M+1 ≡ 0 [MOD 1916856832] := by
        change (1945089783*M+1)%1916856832 = 0%1916856832
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1945089783*112681273+1 ≡ 0 [MOD 1916856832] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1916856832 1945089783 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 17505808047*M < 10^21 at total
    change 2*(17505808047*M)+18 = 34503422976*sig M at he
    exact impossible rough P0 pdv cap he total rem (by decide) (by decide) (by decide) (by decide) scan6
  · have eq : 274257659403*M+1 = 270396616864*sig M := by
      change 2*(822772978209*M)+6 = 1622379701184*sig M at he
      linarith only [he]
    have rem : M % 270396616864 = 118669191261 := by
      have h : 274257659403*M+1 ≡ 0 [MOD 270396616864] := by
        change (274257659403*M+1)%270396616864 = 0%270396616864
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 274257659403*118669191261+1 ≡ 0 [MOD 270396616864] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 270396616864 274257659403 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 822772978209*M < 10^21 at total
    have lower : 118669191261 ≤ M := rem ▸ Nat.mod_le M 270396616864
    exact (not_lt_of_ge (by decide : 10^21 ≤ 822772978209*118669191261)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 274257659403*M+3 = 270396616864*sig M := by
      change 2*(822772978209*M)+18 = 1622379701184*sig M at he
      linarith only [he]
    have rem : M % 270396616864 = 85610956919 := by
      have h : 274257659403*M+3 ≡ 0 [MOD 270396616864] := by
        change (274257659403*M+3)%270396616864 = 0%270396616864
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 274257659403*85610956919+3 ≡ 0 [MOD 270396616864] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 270396616864 274257659403 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 822772978209*M < 10^21 at total
    have lower : 85610956919 ≤ M := rem ▸ Nat.mod_le M 270396616864
    exact (not_lt_of_ge (by decide : 10^21 ≤ 822772978209*85610956919)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1028952495207*M+1 = 1015934120960*sig M := by
      change 2*(9260572456863*M)+18 = 18286814177280*sig M at he
      linarith only [he]
    have rem : M % 1015934120960 = 238683312297 := by
      have h : 1028952495207*M+1 ≡ 0 [MOD 1015934120960] := by
        change (1028952495207*M+1)%1015934120960 = 0%1015934120960
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1028952495207*238683312297+1 ≡ 0 [MOD 1015934120960] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1015934120960 1028952495207 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9260572456863*M < 10^21 at total
    have lower : 238683312297 ≤ M := rem ▸ Nat.mod_le M 1015934120960
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9260572456863*238683312297)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 328720173327*M+1 = 323949671936*sig M := by
      change 2*(2958481559943*M)+18 = 5831094094848*sig M at he
      linarith only [he]
    have rem : M % 323949671936 = 91095552529 := by
      have h : 328720173327*M+1 ≡ 0 [MOD 323949671936] := by
        change (328720173327*M+1)%323949671936 = 0%323949671936
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 328720173327*91095552529+1 ≡ 0 [MOD 323949671936] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 323949671936 328720173327 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2958481559943*M < 10^21 at total
    have lower : 91095552529 ≤ M := rem ▸ Nat.mod_le M 323949671936
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2958481559943*91095552529)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 46349544439107*M+1 = 45697150597472*sig M := by
      change 2*(139048633317321*M)+6 = 274182903584832*sig M at he
      linarith only [he]
    have rem : M % 45697150597472 = 18169972259861 := by
      have h : 46349544439107*M+1 ≡ 0 [MOD 45697150597472] := by
        change (46349544439107*M+1)%45697150597472 = 0%45697150597472
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 46349544439107*18169972259861+1 ≡ 0 [MOD 45697150597472] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 45697150597472 46349544439107 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 139048633317321*M < 10^21 at total
    have lower : 18169972259861 ≤ M := rem ▸ Nat.mod_le M 45697150597472
    exact (not_lt_of_ge (by decide : 10^21 ≤ 139048633317321*18169972259861)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 46349544439107*M+3 = 45697150597472*sig M := by
      change 2*(139048633317321*M)+18 = 274182903584832*sig M at he
      linarith only [he]
    have rem : M % 45697150597472 = 8812766182111 := by
      have h : 46349544439107*M+3 ≡ 0 [MOD 45697150597472] := by
        change (46349544439107*M+3)%45697150597472 = 0%45697150597472
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 46349544439107*8812766182111+3 ≡ 0 [MOD 45697150597472] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 45697150597472 46349544439107 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 139048633317321*M < 10^21 at total
    have lower : 8812766182111 ≤ M := rem ▸ Nat.mod_le M 45697150597472
    exact (not_lt_of_ge (by decide : 10^21 ≤ 139048633317321*8812766182111)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 639934538607*M+1 = 642191965052*sig M := by
      change 2*(5759410847463*M)+18 = 11559455370936*sig M at he
      linarith only [he]
    have rem : M % 642191965052 = 567508903477 := by
      have h : 639934538607*M+1 ≡ 0 [MOD 642191965052] := by
        change (639934538607*M+1)%642191965052 = 0%642191965052
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 639934538607*567508903477+1 ≡ 0 [MOD 642191965052] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 642191965052 639934538607 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5759410847463*M < 10^21 at total
    have lower : 567508903477 ≤ M := rem ▸ Nat.mod_le M 642191965052
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5759410847463*567508903477)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 26506164321*M+1 = 26654267200*sig M := by
      change 2*(238555478889*M)+18 = 479776809600*sig M at he
      linarith only [he]
    have rem : M % 26654267200 = 16850615519 := by
      have h : 26506164321*M+1 ≡ 0 [MOD 26654267200] := by
        change (26506164321*M+1)%26654267200 = 0%26654267200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26506164321*16850615519+1 ≡ 0 [MOD 26654267200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 26654267200 26506164321 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 238555478889*M < 10^21 at total
    have lower : 16850615519 ≤ M := rem ▸ Nat.mod_le M 26654267200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 238555478889*16850615519)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 14021760925809*M+1 = 14126761616000*sig M := by
      change 2*(126195848332281*M)+18 = 254281709088000*sig M at he
      linarith only [he]
    have rem : M % 14126761616000 = 8798560108911 := by
      have h : 14021760925809*M+1 ≡ 0 [MOD 14126761616000] := by
        change (14021760925809*M+1)%14126761616000 = 0%14126761616000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 14021760925809*8798560108911+1 ≡ 0 [MOD 14126761616000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 14126761616000 14021760925809 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 126195848332281*M < 10^21 at total
    have lower : 8798560108911 ≤ M := rem ▸ Nat.mod_le M 14126761616000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 126195848332281*8798560108911)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 6861712793481*M+1 = 6910056771200*sig M := by
      change 2*(61755415141329*M)+18 = 124381021881600*sig M at he
      linarith only [he]
    have rem : M % 6910056771200 = 854403095879 := by
      have h : 6861712793481*M+1 ≡ 0 [MOD 6910056771200] := by
        change (6861712793481*M+1)%6910056771200 = 0%6910056771200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6861712793481*854403095879+1 ≡ 0 [MOD 6910056771200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6910056771200 6861712793481 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 61755415141329*M < 10^21 at total
    have lower : 854403095879 ≤ M := rem ▸ Nat.mod_le M 6910056771200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 61755415141329*854403095879)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 95309399367*M+1 = 95842841600*sig M := by
      change 2*(857784594303*M)+18 = 1725171148800*sig M at he
      linarith only [he]
    have rem : M % 95842841600 = 21126844297 := by
      have h : 95309399367*M+1 ≡ 0 [MOD 95842841600] := by
        change (95309399367*M+1)%95842841600 = 0%95842841600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 95309399367*21126844297+1 ≡ 0 [MOD 95842841600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 95842841600 95309399367 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 857784594303*M < 10^21 at total
    have lower : 21126844297 ≤ M := rem ▸ Nat.mod_le M 95842841600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 857784594303*21126844297)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 13438625310747*M+1 = 13519830843200*sig M := by
      change 2*(40315875932241*M)+6 = 81118985059200*sig M at he
      linarith only [he]
    have rem : M % 13519830843200 = 11027981830317 := by
      have h : 13438625310747*M+1 ≡ 0 [MOD 13519830843200] := by
        change (13438625310747*M+1)%13519830843200 = 0%13519830843200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13438625310747*11027981830317+1 ≡ 0 [MOD 13519830843200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 13519830843200 13438625310747 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 40315875932241*M < 10^21 at total
    have lower : 11027981830317 ≤ M := rem ▸ Nat.mod_le M 13519830843200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 40315875932241*11027981830317)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 13438625310747*M+3 = 13519830843200*sig M := by
      change 2*(40315875932241*M)+18 = 81118985059200*sig M at he
      linarith only [he]
    have rem : M % 13519830843200 = 6044283804551 := by
      have h : 13438625310747*M+3 ≡ 0 [MOD 13519830843200] := by
        change (13438625310747*M+3)%13519830843200 = 0%13519830843200
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13438625310747*6044283804551+3 ≡ 0 [MOD 13519830843200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 13519830843200 13438625310747 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 40315875932241*M < 10^21 at total
    have lower : 6044283804551 ≤ M := rem ▸ Nat.mod_le M 13519830843200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 40315875932241*6044283804551)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 16107288493023*M+1 = 16197483596800*sig M := by
      change 2*(144965596437207*M)+18 = 291554704742400*sig M at he
      linarith only [he]
    have rem : M % 16197483596800 = 13739969670113 := by
      have h : 16107288493023*M+1 ≡ 0 [MOD 16197483596800] := by
        change (16107288493023*M+1)%16197483596800 = 0%16197483596800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 16107288493023*13739969670113+1 ≡ 0 [MOD 16197483596800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 16197483596800 16107288493023 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 144965596437207*M < 10^21 at total
    have lower : 13739969670113 ≤ M := rem ▸ Nat.mod_le M 16197483596800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 144965596437207*13739969670113)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 185543150247*M+1 = 186646506068*sig M := by
      change 2*(1669888352223*M)+18 = 3359637109224*sig M at he
      linarith only [he]
    have rem : M % 186646506068 = 9575324789 := by
      have h : 185543150247*M+1 ≡ 0 [MOD 186646506068] := by
        change (185543150247*M+1)%186646506068 = 0%186646506068
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 185543150247*9575324789+1 ≡ 0 [MOD 186646506068] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 186646506068 185543150247 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1669888352223*M < 10^21 at total
    have lower : 9575324789 ≤ M := rem ▸ Nat.mod_le M 186646506068
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1669888352223*9575324789)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 667165795569*M+1 = 671139498304*sig M := by
      change 2*(6004492160121*M)+18 = 12080510969472*sig M at he
      linarith only [he]
    have rem : M % 671139498304 = 637874257455 := by
      have h : 667165795569*M+1 ≡ 0 [MOD 671139498304] := by
        change (667165795569*M+1)%671139498304 = 0%671139498304
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 667165795569*637874257455+1 ≡ 0 [MOD 671139498304] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 671139498304 667165795569 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6004492160121*M < 10^21 at total
    have lower : 637874257455 ≤ M := rem ▸ Nat.mod_le M 671139498304
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6004492160121*637874257455)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9091614362103*M+1 = 9146211882676*sig M := by
      change 2*(81824529258927*M)+18 = 164631813888168*sig M at he
      linarith only [he]
    have rem : M % 9146211882676 = 4651600305897 := by
      have h : 9091614362103*M+1 ≡ 0 [MOD 9146211882676] := by
        change (9091614362103*M+1)%9146211882676 = 0%9146211882676
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9091614362103*4651600305897+1 ≡ 0 [MOD 9146211882676] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9146211882676 9091614362103 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 81824529258927*M < 10^21 at total
    have lower : 4651600305897 ≤ M := rem ▸ Nat.mod_le M 9146211882676
    exact (not_lt_of_ge (by decide : 10^21 ≤ 81824529258927*4651600305897)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have en : n = 7968051*((7^a*13^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
