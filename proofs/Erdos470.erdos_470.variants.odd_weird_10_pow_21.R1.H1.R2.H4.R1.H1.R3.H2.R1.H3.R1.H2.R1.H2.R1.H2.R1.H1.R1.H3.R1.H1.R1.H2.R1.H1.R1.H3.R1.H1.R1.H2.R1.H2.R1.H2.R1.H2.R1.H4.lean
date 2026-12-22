import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private lemma powFive (a : ℕ) : 4*sig (5^a) ≤ 5*5^a := by
  rw [show sig (5^a) = ∑ v ∈ range (a+1), 5^v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 5)]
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

private def seed : Finset ℕ := {1,3,5,9,15,25,41,45}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 37 := by
  intro i lo hi
  change i+37 ≤ 144 at hi
  have top : i ≤ 107 := by omega
  interval_cases i
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{1,41},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{3,41},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{5,41},by decide,by decide⟩
  · exact ⟨{1,5,41},by decide,by decide⟩
  · exact ⟨{3,45},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{9,41},by decide,by decide⟩
  · exact ⟨{1,9,41},by decide,by decide⟩
  · exact ⟨{3,9,15,25},by decide,by decide⟩
  · exact ⟨{3,9,41},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{5,9,41},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{1,15,41},by decide,by decide⟩
  · exact ⟨{3,5,9,41},by decide,by decide⟩
  · exact ⟨{3,15,41},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{5,15,41},by decide,by decide⟩
  · exact ⟨{1,5,15,41},by decide,by decide⟩
  · exact ⟨{3,15,45},by decide,by decide⟩
  · exact ⟨{3,5,15,41},by decide,by decide⟩
  · exact ⟨{9,15,41},by decide,by decide⟩
  · exact ⟨{25,41},by decide,by decide⟩
  · exact ⟨{1,25,41},by decide,by decide⟩
  · exact ⟨{3,9,15,41},by decide,by decide⟩
  · exact ⟨{3,25,41},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{5,25,41},by decide,by decide⟩
  · exact ⟨{1,5,25,41},by decide,by decide⟩
  · exact ⟨{3,25,45},by decide,by decide⟩
  · exact ⟨{3,5,25,41},by decide,by decide⟩
  · exact ⟨{9,25,41},by decide,by decide⟩
  · exact ⟨{1,9,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,15,45},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,41},by decide,by decide⟩
  · exact ⟨{15,25,41},by decide,by decide⟩
  · exact ⟨{1,15,25,41},by decide,by decide⟩
  · exact ⟨{3,5,9,25,41},by decide,by decide⟩
  · exact ⟨{3,15,25,41},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{41,45},by decide,by decide⟩
  · exact ⟨{1,41,45},by decide,by decide⟩
  · exact ⟨{3,15,25,45},by decide,by decide⟩
  · exact ⟨{3,41,45},by decide,by decide⟩
  · exact ⟨{9,15,25,41},by decide,by decide⟩
  · exact ⟨{5,41,45},by decide,by decide⟩
  · exact ⟨{1,5,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,41},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{9,41,45},by decide,by decide⟩
  · exact ⟨{1,9,41,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,41,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,41,45},by decide,by decide⟩
  · exact ⟨{15,41,45},by decide,by decide⟩
  · exact ⟨{1,15,41,45},by decide,by decide⟩
  · exact ⟨{3,5,9,41,45},by decide,by decide⟩
  · exact ⟨{3,15,41,45},by decide,by decide⟩
  · exact ⟨{1,3,15,41,45},by decide,by decide⟩
  · exact ⟨{5,15,41,45},by decide,by decide⟩
  · exact ⟨{1,5,15,41,45},by decide,by decide⟩

private def start : Finset ℕ := insert 123 (insert 75 (insert 67 (insert 61 (insert 47 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=123) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=67) (by decide) ?_ (by decide)
  refine add_band (d:=61) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 41, 45, 47, 61, 67, 75, 123, 141, 183, 201, 205, 225, 235, 305, 335, 369, 423, 549, 603, 615, 705, 915, 1005, 1025, 1175, 1525, 1675, 1845, 1927, 2115, 2501, 2745, 2747, 2867, 3015, 3075, 3149, 3525, 4087, 4575, 5025, 5781, 7503, 8241, 8601, 9225, 9447, 9635, 10575, 12261, 12505, 13725, 13735, 14335, 15075, 15745, 17343, 20435, 22509, 24723, 25803, 28341, 28905, 36783, 37515, 41205, 43005, 47235, 48175, 61305, 62525, 68675, 71675, 78725, 86715, 102175, 112545, 117547, 123615, 129015, 129109, 141705, 144525, 167567, 183915, 187575, 192089, 206025, 215025, 236175, 306525, 352641, 387327, 433575, 502701, 562725, 576267, 587735, 618075, 645075, 645545, 708525, 837835, 919575, 960445, 1057923, 1161981, 1508103, 1728801, 1763205, 1936635, 2513505, 2881335, 2938675, 3227725, 4189175, 4802225, 5289615, 5809905, 7540515, 7875649, 8644005, 8816025, 9683175, 12567525, 14406675, 23626947, 26448075, 29049525, 37702575, 39378245, 43220025, 70880841, 118134735, 196891225, 354404205, 590673675]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1772021025 45 37 1653259743 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1772021025*(5^a*41^b*47^c*61^f*67^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 41 (1+b)*geo 47 (1+c)*geo 61 (1+f)*geo 67 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*41^(1+b)*47^(1+c)*61^(1+f)*67^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*47^(1+c)*61^(1+f)) (67^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 67).pow_left _,(by decide : Nat.Coprime 5 67).pow_left _⟩,(by decide : Nat.Coprime 41 67).pow_left _⟩,(by decide : Nat.Coprime 47 67).pow_left _⟩,(by decide : Nat.Coprime 61 67).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)*47^(1+c)) (61^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 61).pow_left _,(by decide : Nat.Coprime 5 61).pow_left _⟩,(by decide : Nat.Coprime 41 61).pow_left _⟩,(by decide : Nat.Coprime 47 61).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*41^(1+b)) (47^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 5 47).pow_left _⟩,(by decide : Nat.Coprime 41 47).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (41^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 41).pow_left _,(by decide : Nat.Coprime 5 41).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 61), pp (by decide : Nat.Prime 67)]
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

private def wheel : ℕ := 64727760444696869327356262173332069296794997878059775294531545224069262035627514157021036248727312907391583027586384787638010120014791853884159885279757108688900117388240170662109471830215312607019519181001085017860303682461265538530471552259609648478688137893546325349699378594307518434401199342207086253794155107313022934822862053013778470993217559803389936430
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 868, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 75 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 868^4)
    (cert : scan E 75 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 868 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 75 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 36 75 3425280768 1772021025 wheel 578062382 761173504 0 741 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan9 : scan 36 75 17236896768 8860105125 wheel 420081878 3830421504 0 30 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan16 : scan 36 75 86294976768 44300525625 wheel 3781846366 19176661504 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan20 : scan 36 75 431585376768 221502628125 wheel 564848198 95907861504 0 1 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 2 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 6 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 7, ∀ b : Fin 3, ∀ c : Fin 3, ∀ f : Fin 3, ∀ u : Fin 3, 
    D a b c f u*31640625 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 7 → opts a b c f u 7) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 11 → opts a b c f u 11) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 22 → opts a b c f u 22) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 36 → opts a b c f u 36) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 75 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 1772021025*((5^a*41^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1772021025*((5^a*41^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1772021025*((5^a*41^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1772021025*((5^a*41^b*47^c*61^f*67^u)*M) < 10^21 at total
  have hn : 1772021025*M < 10^21 := (Nat.mul_le_mul_left 1772021025
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*47^c*61^f*67^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 75 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1772021025 p0 := by
    rw [show 1772021025 = 3^2*5^2*41^1*47^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 75 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1772021025 p1 := by
    rw [show 1772021025 = 3^2*5^2*41^1*47^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 75 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1772021025 p2 := by
    rw [show 1772021025 = 3^2*5^2*41^1*47^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 75 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1772021025 p3 := by
    rw [show 1772021025 = 3^2*5^2*41^1*47^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1772021025 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 36739103 := by
    by_contra! h
    have top : 5625*36739104*36739104 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 36739104 ≤ p2^a2)) (by omega : 36739104 ≤ p3^a3))
    omega
  have mx : bounded 36739103 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 36739103) a0) (bound_pwr P1 (by omega : p1 ≤ 36739103) a1)) (bound_pwr P2 (by omega : p2 ≤ 36739103) a2))
  let U := (5^a*41^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*41^b*47^c*61^f*67^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 36739103 (p3^a3) ∨ 45*p3^a3+74 ≤ 1653259743*U := by
    right
    have us : 421875 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*41^b*47^c*61^f*67^u))
    have top : 421875*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 31640625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*31640625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*47^c*61^f*67^u ≤ 17835 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 47^c)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (Nat.pow_le_pow_right (by decide : 0 < 61) h)) (by positivity : 0 < 67^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 61^f)) (Nat.pow_le_pow_right (by decide : 0 < 67) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1772021025)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 1772021025)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 1772021025)).pow_left c⟩),(cp.of_dvd_left (by decide : 61 ∣ 1772021025)).pow_left f⟩),(cp.of_dvd_left (by decide : 67 ∣ 1772021025)).pow_left u⟩)⟩
  have rel : 1772021025*((5^a*41^b*47^c*61^f*67^u)*M) = (70880841*(41^b*47^c*61^f*67^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (70880841*(41^b*47^c*61^f*67^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 41 5).pow_left _,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 61 5).pow_left _⟩,(by decide : Nat.Coprime 67 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1772021025)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 36739103) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 36739103) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 36739103) c)) (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 36739103) f)) (bound_pwr (by decide : Nat.Prime 67) (by decide : 67 ≤ 36739103) u)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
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
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 1772021025] at he
  change 2*(D a b c f u*M)+E = sig (D a b c f u*M) at he
  rw [sig_mul cross,sigD] at he
  by_cases ne : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36)
  · clear * - E pos lo ne
    interval_cases E
    · exact ⟨{1},by decide,by decide⟩
    · omega
    · exact ⟨{3},by decide,by decide⟩
    · exact ⟨{1,3},by decide,by decide⟩
    · exact ⟨{5},by decide,by decide⟩
    · exact ⟨{1,5},by decide,by decide⟩
    · omega
    · exact ⟨{3,5},by decide,by decide⟩
    · exact ⟨{9},by decide,by decide⟩
    · exact ⟨{1,9},by decide,by decide⟩
    · omega
    · exact ⟨{3,9},by decide,by decide⟩
    · exact ⟨{1,3,9},by decide,by decide⟩
    · exact ⟨{5,9},by decide,by decide⟩
    · exact ⟨{15},by decide,by decide⟩
    · exact ⟨{1,15},by decide,by decide⟩
    · exact ⟨{3,5,9},by decide,by decide⟩
    · exact ⟨{3,15},by decide,by decide⟩
    · exact ⟨{1,3,15},by decide,by decide⟩
    · exact ⟨{5,15},by decide,by decide⟩
    · exact ⟨{1,5,15},by decide,by decide⟩
    · omega
    · exact ⟨{3,5,15},by decide,by decide⟩
    · exact ⟨{9,15},by decide,by decide⟩
    · exact ⟨{25},by decide,by decide⟩
    · exact ⟨{1,25},by decide,by decide⟩
    · exact ⟨{3,9,15},by decide,by decide⟩
    · exact ⟨{3,25},by decide,by decide⟩
    · exact ⟨{5,9,15},by decide,by decide⟩
    · exact ⟨{5,25},by decide,by decide⟩
    · exact ⟨{1,5,25},by decide,by decide⟩
    · exact ⟨{3,5,9,15},by decide,by decide⟩
    · exact ⟨{3,5,25},by decide,by decide⟩
    · exact ⟨{9,25},by decide,by decide⟩
    · exact ⟨{1,9,25},by decide,by decide⟩
    · omega
  have eq : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 ∨ E = 36 := not_not.mp ne
  exfalso
  obtain ⟨V,hV⟩ := divM
  have raw := he
  rw [hV,← mul_assoc (F a b c f u)] at he
  have dv : Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v7,v11,v22,v36⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨f,hf⟩ ⟨u,hu⟩ lt
  have ok : opts a b c f u E := by
    rcases eq with rfl|rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v7 dv
    · exact v11 dv
    · exact v22 dv
    · exact v36 dv
  clear * - a b c f u E ok M total he raw V P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 196891225*M+2 = 761173504*V := by
      change 2*(1772021025*M)+36 = 13701123072*V at he
      linarith only [he]
    have rem : M % 761173504 = 578062382 := by
      have h : 196891225*M+2 ≡ 0 [MOD 761173504] := by
        change (196891225*M+2)%761173504 = 0%761173504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 196891225*578062382+2 ≡ 0 [MOD 761173504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 761173504 196891225 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1772021025*M < 10^21 at total
    change 2*(1772021025*M)+36 = 3425280768*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 13191712075*M+2 = 51009818496*V := by
      change 2*(118725408675*M)+36 = 918176732928*V at he
      linarith only [he]
    have rem : M % 51009818496 = 23578275130 := by
      have h : 13191712075*M+2 ≡ 0 [MOD 51009818496] := by
        change (13191712075*M+2)%51009818496 = 0%51009818496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13191712075*23578275130+2 ≡ 0 [MOD 51009818496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 51009818496 13191712075 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 118725408675*M < 10^21 at total
    have lower : 23578275130 ≤ M := rem ▸ Nat.mod_le M 51009818496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 118725408675*23578275130)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 12010364725*M+2 = 46443860736*V := by
      change 2*(108093282525*M)+36 = 835989493248*V at he
      linarith only [he]
    have rem : M % 46443860736 = 26392128454 := by
      have h : 12010364725*M+2 ≡ 0 [MOD 46443860736] := by
        change (12010364725*M+2)%46443860736 = 0%46443860736
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 12010364725*26392128454+2 ≡ 0 [MOD 46443860736] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 46443860736 12010364725 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 108093282525*M < 10^21 at total
    have lower : 26392128454 ≤ M := rem ▸ Nat.mod_le M 46443860736
    exact (not_lt_of_ge (by decide : 10^21 ≤ 108093282525*26392128454)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 804694436575*M+2 = 3112421667264*V := by
      change 2*(7242249929175*M)+36 = 56023590010752*V at he
      linarith only [he]
    have rem : M % 3112421667264 = 587700793090 := by
      have h : 804694436575*M+2 ≡ 0 [MOD 3112421667264] := by
        change (804694436575*M+2)%3112421667264 = 0%3112421667264
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 804694436575*587700793090+2 ≡ 0 [MOD 3112421667264] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3112421667264 804694436575 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7242249929175*M < 10^21 at total
    have lower : 587700793090 ≤ M := rem ▸ Nat.mod_le M 3112421667264
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7242249929175*587700793090)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 732632248225*M+2 = 2833087781888*V := by
      change 2*(6593690234025*M)+36 = 50995580073984*V at he
      linarith only [he]
    have rem : M % 2833087781888 = 574935102270 := by
      have h : 732632248225*M+2 ≡ 0 [MOD 2833087781888] := by
        change (732632248225*M+2)%2833087781888 = 0%2833087781888
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 732632248225*574935102270+2 ≡ 0 [MOD 2833087781888] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2833087781888 732632248225 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6593690234025*M < 10^21 at total
    have lower : 574935102270 ≤ M := rem ▸ Nat.mod_le M 2833087781888
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6593690234025*574935102270)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 24217620675*M+6 = 93678710528*V := by
      change 2*(72652862025*M)+36 = 562072263168*V at he
      linarith only [he]
    have rem : M % 93678710528 = 40679859838 := by
      have h : 24217620675*M+6 ≡ 0 [MOD 93678710528] := by
        change (24217620675*M+6)%93678710528 = 0%93678710528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 24217620675*40679859838+6 ≡ 0 [MOD 93678710528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 93678710528 24217620675 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 72652862025*M < 10^21 at total
    have lower : 40679859838 ≤ M := rem ▸ Nat.mod_le M 93678710528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 72652862025*40679859838)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 540860195075*M+2 = 2092617077824*V := by
      change 2*(4867741755675*M)+36 = 37667107400832*V at he
      linarith only [he]
    have rem : M % 2092617077824 = 869993298730 := by
      have h : 540860195075*M+2 ≡ 0 [MOD 2092617077824] := by
        change (540860195075*M+2)%2092617077824 = 0%2092617077824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 540860195075*869993298730+2 ≡ 0 [MOD 2092617077824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2092617077824 540860195075 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4867741755675*M < 10^21 at total
    have lower : 869993298730 ≤ M := rem ▸ Nat.mod_le M 2092617077824
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4867741755675*869993298730)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 492424953725*M+2 = 1905304096384*V := by
      change 2*(4431824583525*M)+36 = 34295473734912*V at he
      linarith only [he]
    have rem : M % 1905304096384 = 1534154182998 := by
      have h : 492424953725*M+2 ≡ 0 [MOD 1905304096384] := by
        change (492424953725*M+2)%1905304096384 = 0%1905304096384
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 492424953725*1534154182998+2 ≡ 0 [MOD 1905304096384] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1905304096384 492424953725 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4431824583525*M < 10^21 at total
    have lower : 1534154182998 ≤ M := rem ▸ Nat.mod_le M 1905304096384
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4431824583525*1534154182998)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 330974149225*M+2 = 1280293833728*V := by
      change 2*(2978767343025*M)+36 = 23045289007104*V at he
      linarith only [he]
    have rem : M % 1280293833728 = 737778969678 := by
      have h : 330974149225*M+2 ≡ 0 [MOD 1280293833728] := by
        change (330974149225*M+2)%1280293833728 = 0%1280293833728
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 330974149225*737778969678+2 ≡ 0 [MOD 1280293833728] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1280293833728 330974149225 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2978767343025*M < 10^21 at total
    have lower : 737778969678 ≤ M := rem ▸ Nat.mod_le M 1280293833728
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2978767343025*737778969678)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 984456125*M+2 = 3830421504*V := by
      change 2*(8860105125*M)+36 = 68947587072*V at he
      linarith only [he]
    have rem : M % 3830421504 = 420081878 := by
      have h : 984456125*M+2 ≡ 0 [MOD 3830421504] := by
        change (984456125*M+2)%3830421504 = 0%3830421504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 984456125*420081878+2 ≡ 0 [MOD 3830421504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3830421504 984456125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8860105125*M < 10^21 at total
    change 2*(8860105125*M)+36 = 17236896768*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan9
  · have eq : 65958560375*M+2 = 256694570496*V := by
      change 2*(593627043375*M)+36 = 4620502268928*V at he
      linarith only [he]
    have rem : M % 256694570496 = 142935808370 := by
      have h : 65958560375*M+2 ≡ 0 [MOD 256694570496] := by
        change (65958560375*M+2)%256694570496 = 0%256694570496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 65958560375*142935808370+2 ≡ 0 [MOD 256694570496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 256694570496 65958560375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 593627043375*M < 10^21 at total
    have lower : 142935808370 ≤ M := rem ▸ Nat.mod_le M 256694570496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 593627043375*142935808370)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 60051823625*M+2 = 233717492736*V := by
      change 2*(540466412625*M)+36 = 4206914869248*V at he
      linarith only [he]
    have rem : M % 233717492736 = 67003814798 := by
      have h : 60051823625*M+2 ≡ 0 [MOD 233717492736] := by
        change (60051823625*M+2)%233717492736 = 0%233717492736
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 60051823625*67003814798+2 ≡ 0 [MOD 233717492736] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 233717492736 60051823625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 540466412625*M < 10^21 at total
    have lower : 67003814798 ≤ M := rem ▸ Nat.mod_le M 233717492736
    exact (not_lt_of_ge (by decide : 10^21 ≤ 540466412625*67003814798)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 40362701125*M+2 = 157138482176*V := by
      change 2*(363264310125*M)+36 = 2828492679168*V at he
      linarith only [he]
    have rem : M % 157138482176 = 40772425958 := by
      have h : 40362701125*M+2 ≡ 0 [MOD 157138482176] := by
        change (40362701125*M+2)%157138482176 = 0%157138482176
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 40362701125*40772425958+2 ≡ 0 [MOD 157138482176] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 157138482176 40362701125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 363264310125*M < 10^21 at total
    have lower : 40772425958 ≤ M := rem ▸ Nat.mod_le M 157138482176
    exact (not_lt_of_ge (by decide : 10^21 ≤ 363264310125*40772425958)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2704300975375*M+2 = 10530589165824*V := by
      change 2*(24338708778375*M)+36 = 189550604984832*V at he
      linarith only [he]
    have rem : M % 10530589165824 = 5169278135842 := by
      have h : 2704300975375*M+2 ≡ 0 [MOD 10530589165824] := by
        change (2704300975375*M+2)%10530589165824 = 0%10530589165824
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2704300975375*5169278135842+2 ≡ 0 [MOD 10530589165824] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 10530589165824 2704300975375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 24338708778375*M < 10^21 at total
    have lower : 5169278135842 ≤ M := rem ▸ Nat.mod_le M 10530589165824
    exact (not_lt_of_ge (by decide : 10^21 ≤ 24338708778375*5169278135842)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2462124768625*M+2 = 9587981904384*V := by
      change 2*(22159122917625*M)+36 = 172583674278912*V at he
      linarith only [he]
    have rem : M % 9587981904384 = 8149308343006 := by
      have h : 2462124768625*M+2 ≡ 0 [MOD 9587981904384] := by
        change (2462124768625*M+2)%9587981904384 = 0%9587981904384
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2462124768625*8149308343006+2 ≡ 0 [MOD 9587981904384] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9587981904384 2462124768625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 22159122917625*M < 10^21 at total
    have lower : 8149308343006 ≤ M := rem ▸ Nat.mod_le M 9587981904384
    exact (not_lt_of_ge (by decide : 10^21 ≤ 22159122917625*8149308343006)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1654870746125*M+2 = 6442768969728*V := by
      change 2*(14893836715125*M)+36 = 115969841455104*V at he
      linarith only [he]
    have rem : M % 6442768969728 = 758792850038 := by
      have h : 1654870746125*M+2 ≡ 0 [MOD 6442768969728] := by
        change (1654870746125*M+2)%6442768969728 = 0%6442768969728
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1654870746125*758792850038+2 ≡ 0 [MOD 6442768969728] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6442768969728 1654870746125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14893836715125*M < 10^21 at total
    have lower : 758792850038 ≤ M := rem ▸ Nat.mod_le M 6442768969728
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14893836715125*758792850038)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4922280625*M+2 = 19176661504*V := by
      change 2*(44300525625*M)+36 = 345179907072*V at he
      linarith only [he]
    have rem : M % 19176661504 = 3781846366 := by
      have h : 4922280625*M+2 ≡ 0 [MOD 19176661504] := by
        change (4922280625*M+2)%19176661504 = 0%19176661504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4922280625*3781846366+2 ≡ 0 [MOD 19176661504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 19176661504 4922280625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 44300525625*M < 10^21 at total
    change 2*(44300525625*M)+36 = 86294976768*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan16
  · have eq : 329792801875*M+2 = 1285118330496*V := by
      change 2*(2968135216875*M)+36 = 23132129948928*V at he
      linarith only [he]
    have rem : M % 1285118330496 = 1173839860810 := by
      have h : 329792801875*M+2 ≡ 0 [MOD 1285118330496] := by
        change (329792801875*M+2)%1285118330496 = 0%1285118330496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 329792801875*1173839860810+2 ≡ 0 [MOD 1285118330496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1285118330496 329792801875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2968135216875*M < 10^21 at total
    have lower : 1173839860810 ≤ M := rem ▸ Nat.mod_le M 1285118330496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2968135216875*1173839860810)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 300259118125*M+2 = 1170085652736*V := by
      change 2*(2702332063125*M)+36 = 21061541749248*V at he
      linarith only [he]
    have rem : M % 1170085652736 = 838004019382 := by
      have h : 300259118125*M+2 ≡ 0 [MOD 1170085652736] := by
        change (300259118125*M+2)%1170085652736 = 0%1170085652736
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 300259118125*838004019382+2 ≡ 0 [MOD 1170085652736] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1170085652736 300259118125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2702332063125*M < 10^21 at total
    have lower : 838004019382 ≤ M := rem ▸ Nat.mod_le M 1170085652736
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2702332063125*838004019382)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 605440516875*M+6 = 2360099126528*V := by
      change 2*(1816321550625*M)+36 = 14160594759168*V at he
      linarith only [he]
    have rem : M % 2360099126528 = 494075022382 := by
      have h : 605440516875*M+6 ≡ 0 [MOD 2360099126528] := by
        change (605440516875*M+6)%2360099126528 = 0%2360099126528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 605440516875*494075022382+6 ≡ 0 [MOD 2360099126528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2360099126528 605440516875 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1816321550625*M < 10^21 at total
    have lower : 494075022382 ≤ M := rem ▸ Nat.mod_le M 2360099126528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1816321550625*494075022382)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 24611403125*M+2 = 95907861504*V := by
      change 2*(221502628125*M)+36 = 1726341507072*V at he
      linarith only [he]
    have rem : M % 95907861504 = 564848198 := by
      have h : 24611403125*M+2 ≡ 0 [MOD 95907861504] := by
        change (24611403125*M+2)%95907861504 = 0%95907861504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 24611403125*564848198+2 ≡ 0 [MOD 95907861504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 95907861504 24611403125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 221502628125*M < 10^21 at total
    change 2*(221502628125*M)+36 = 431585376768*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan20
  · have eq : 1648964009375*M+2 = 6427237130496*V := by
      change 2*(14840676084375*M)+36 = 115690268348928*V at he
      linarith only [he]
    have rem : M % 6427237130496 = 294005180738 := by
      have h : 1648964009375*M+2 ≡ 0 [MOD 6427237130496] := by
        change (1648964009375*M+2)%6427237130496 = 0%6427237130496
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1648964009375*294005180738+2 ≡ 0 [MOD 6427237130496] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6427237130496 1648964009375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14840676084375*M < 10^21 at total
    have lower : 294005180738 ≤ M := rem ▸ Nat.mod_le M 6427237130496
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14840676084375*294005180738)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1501295590625*M+2 = 5851926452736*V := by
      change 2*(13511660315625*M)+36 = 105334676149248*V at he
      linarith only [he]
    have rem : M % 5851926452736 = 3933448815038 := by
      have h : 1501295590625*M+2 ≡ 0 [MOD 5851926452736] := by
        change (1501295590625*M+2)%5851926452736 = 0%5851926452736
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1501295590625*3933448815038+2 ≡ 0 [MOD 5851926452736] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5851926452736 1501295590625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 13511660315625*M < 10^21 at total
    have lower : 3933448815038 ≤ M := rem ▸ Nat.mod_le M 5851926452736
    exact (not_lt_of_ge (by decide : 10^21 ≤ 13511660315625*3933448815038)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1009067528125*M+2 = 3934505842176*V := by
      change 2*(9081607753125*M)+36 = 70821105159168*V at he
      linarith only [he]
    have rem : M % 3934505842176 = 78266126038 := by
      have h : 1009067528125*M+2 ≡ 0 [MOD 3934505842176] := by
        change (1009067528125*M+2)%3934505842176 = 0%3934505842176
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1009067528125*78266126038+2 ≡ 0 [MOD 3934505842176] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3934505842176 1009067528125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9081607753125*M < 10^21 at total
    have lower : 78266126038 ≤ M := rem ▸ Nat.mod_le M 3934505842176
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9081607753125*78266126038)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 123057015625*M+2 = 479563861504*V := by
      change 2*(1107513140625*M)+36 = 8632149507072*V at he
      linarith only [he]
    have rem : M % 479563861504 = 306438652430 := by
      have h : 123057015625*M+2 ≡ 0 [MOD 479563861504] := by
        change (123057015625*M+2)%479563861504 = 0%479563861504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 123057015625*306438652430+2 ≡ 0 [MOD 479563861504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 479563861504 123057015625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1107513140625*M < 10^21 at total
    have lower : 306438652430 ≤ M := rem ▸ Nat.mod_le M 479563861504
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1107513140625*306438652430)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 615285078125*M+2 = 2397843861504*V := by
      change 2*(5537565703125*M)+36 = 43161189507072*V at he
      linarith only [he]
    have rem : M % 2397843861504 = 666297896246 := by
      have h : 615285078125*M+2 ≡ 0 [MOD 2397843861504] := by
        change (615285078125*M+2)%2397843861504 = 0%2397843861504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 615285078125*666297896246+2 ≡ 0 [MOD 2397843861504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2397843861504 615285078125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5537565703125*M < 10^21 at total
    have lower : 666297896246 ≤ M := rem ▸ Nat.mod_le M 2397843861504
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5537565703125*666297896246)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3076425390625*M+2 = 11989243861504*V := by
      change 2*(27687828515625*M)+36 = 215806389507072*V at he
      linarith only [he]
    have rem : M % 11989243861504 = 1937270248510 := by
      have h : 3076425390625*M+2 ≡ 0 [MOD 11989243861504] := by
        change (3076425390625*M+2)%11989243861504 = 0%11989243861504
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3076425390625*1937270248510+2 ≡ 0 [MOD 11989243861504] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11989243861504 3076425390625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 27687828515625*M < 10^21 at total
    have lower : 1937270248510 ≤ M := rem ▸ Nat.mod_le M 11989243861504
    exact (not_lt_of_ge (by decide : 10^21 ≤ 27687828515625*1937270248510)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have en : n = 1772021025*((5^a*41^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
