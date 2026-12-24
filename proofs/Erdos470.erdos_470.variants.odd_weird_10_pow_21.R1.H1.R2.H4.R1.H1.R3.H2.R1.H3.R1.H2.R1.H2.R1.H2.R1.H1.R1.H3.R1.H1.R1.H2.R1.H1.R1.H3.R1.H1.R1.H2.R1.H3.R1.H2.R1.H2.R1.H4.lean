import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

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

private def seed : Finset ℕ := {1,3,5,9,15,25,43,45}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 37 := by
  intro i lo hi
  change i+37 ≤ 146 at hi
  have top : i ≤ 109 := by omega
  interval_cases i
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,25},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{1,43},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{3,43},by decide,by decide⟩
  · exact ⟨{1,3,43},by decide,by decide⟩
  · exact ⟨{5,43},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{3,5,43},by decide,by decide⟩
  · exact ⟨{9,43},by decide,by decide⟩
  · exact ⟨{1,9,43},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{3,9,43},by decide,by decide⟩
  · exact ⟨{1,3,9,43},by decide,by decide⟩
  · exact ⟨{5,9,43},by decide,by decide⟩
  · exact ⟨{15,43},by decide,by decide⟩
  · exact ⟨{1,15,43},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{3,15,43},by decide,by decide⟩
  · exact ⟨{1,3,15,43},by decide,by decide⟩
  · exact ⟨{5,15,43},by decide,by decide⟩
  · exact ⟨{1,5,15,43},by decide,by decide⟩
  · exact ⟨{5,15,45},by decide,by decide⟩
  · exact ⟨{3,5,15,43},by decide,by decide⟩
  · exact ⟨{9,15,43},by decide,by decide⟩
  · exact ⟨{25,43},by decide,by decide⟩
  · exact ⟨{1,25,43},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{3,25,43},by decide,by decide⟩
  · exact ⟨{5,9,15,43},by decide,by decide⟩
  · exact ⟨{5,25,43},by decide,by decide⟩
  · exact ⟨{1,5,25,43},by decide,by decide⟩
  · exact ⟨{5,25,45},by decide,by decide⟩
  · exact ⟨{3,5,25,43},by decide,by decide⟩
  · exact ⟨{9,25,43},by decide,by decide⟩
  · exact ⟨{1,9,25,43},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{3,9,25,43},by decide,by decide⟩
  · exact ⟨{1,3,9,25,43},by decide,by decide⟩
  · exact ⟨{5,9,25,43},by decide,by decide⟩
  · exact ⟨{15,25,43},by decide,by decide⟩
  · exact ⟨{1,15,25,43},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{3,15,25,43},by decide,by decide⟩
  · exact ⟨{1,3,15,25,43},by decide,by decide⟩
  · exact ⟨{43,45},by decide,by decide⟩
  · exact ⟨{1,43,45},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{3,43,45},by decide,by decide⟩
  · exact ⟨{9,15,25,43},by decide,by decide⟩
  · exact ⟨{5,43,45},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,43},by decide,by decide⟩
  · exact ⟨{3,5,43,45},by decide,by decide⟩
  · exact ⟨{9,43,45},by decide,by decide⟩
  · exact ⟨{1,9,43,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,9,43,45},by decide,by decide⟩
  · exact ⟨{1,3,9,43,45},by decide,by decide⟩
  · exact ⟨{5,9,43,45},by decide,by decide⟩
  · exact ⟨{15,43,45},by decide,by decide⟩
  · exact ⟨{1,15,43,45},by decide,by decide⟩
  · exact ⟨{3,5,9,43,45},by decide,by decide⟩
  · exact ⟨{3,15,43,45},by decide,by decide⟩
  · exact ⟨{1,3,15,43,45},by decide,by decide⟩
  · exact ⟨{5,15,43,45},by decide,by decide⟩
  · exact ⟨{1,5,15,43,45},by decide,by decide⟩

private def start : Finset ℕ := insert 129 (insert 75 (insert 67 (insert 61 (insert 47 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=129) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=67) (by decide) ?_ (by decide)
  refine add_band (d:=61) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 43, 45, 47, 61, 67, 75, 129, 141, 183, 201, 215, 225, 235, 305, 335, 387, 423, 549, 603, 645, 705, 915, 1005, 1075, 1175, 1525, 1675, 1935, 2021, 2115, 2623, 2745, 2867, 2881, 3015, 3149, 3225, 3525, 4087, 4575, 5025, 6063, 7869, 8601, 8643, 9447, 9675, 10105, 10575, 12261, 13115, 13725, 14335, 14405, 15075, 15745, 18189, 20435, 23607, 25803, 25929, 28341, 30315, 36783, 39345, 43005, 43215, 47235, 50525, 61305, 65575, 71675, 72025, 78725, 90945, 102175, 118035, 123281, 129015, 129645, 135407, 141705, 151575, 175741, 183915, 192089, 196725, 215025, 216075, 236175, 306525, 369843, 406221, 454725, 527223, 576267, 590175, 616405, 645075, 648225, 677035, 708525, 878705, 919575, 960445, 1109529, 1218663, 1581669, 1728801, 1849215, 2031105, 2636115, 2881335, 3082025, 3385175, 4393525, 4802225, 5547645, 6093315, 7908345, 8259827, 8644005, 9246075, 10155525, 13180575, 14406675, 24779481, 27738225, 30466575, 39541725, 41299135, 43220025, 74338443, 123897405, 206495675, 371692215, 619487025]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1858461075 45 37 1729928301 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1858461075*(5^a*43^b*47^c*61^f*67^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 43 (1+b)*geo 47 (1+c)*geo 61 (1+f)*geo 67 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*43^(1+b)*47^(1+c)*61^(1+f)*67^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*43^(1+b)*47^(1+c)*61^(1+f)) (67^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 67).pow_left _,(by decide : Nat.Coprime 5 67).pow_left _⟩,(by decide : Nat.Coprime 43 67).pow_left _⟩,(by decide : Nat.Coprime 47 67).pow_left _⟩,(by decide : Nat.Coprime 61 67).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*43^(1+b)*47^(1+c)) (61^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 61).pow_left _,(by decide : Nat.Coprime 5 61).pow_left _⟩,(by decide : Nat.Coprime 43 61).pow_left _⟩,(by decide : Nat.Coprime 47 61).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*43^(1+b)) (47^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 5 47).pow_left _⟩,(by decide : Nat.Coprime 43 47).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (43^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 43).pow_left _,(by decide : Nat.Coprime 5 43).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 43), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 61), pp (by decide : Nat.Prime 67)]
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

private def wheel : ℕ := 87314550245976915850245255637375197515765857086859973930898043919226541460168206255921604723387313264624422517743940564748967202984407283097729966100544178386439427921172953894365665201547128430913521720129290192805916608497128136182593347056130708561503564458317191363073258261050965287995822761662131387509196615365657248954039976169140153258616165288790
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 858, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 75 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 858^4)
    (cert : scan E 75 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 858 := by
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
private lemma scan0 : scan 36 75 3588389376 1858461075 wheel 1567759642 2392259584 0 225 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan8 : scan 36 75 18057701376 9292305375 wheel 35741138 4012822528 0 27 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan14 : scan 36 75 90404261376 46461526875 wheel 8001925418 60269507584 0 1 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 2 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 6 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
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
    (total : 1858461075*((5^a*43^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1858461075*((5^a*43^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1858461075*((5^a*43^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1858461075*((5^a*43^b*47^c*61^f*67^u)*M) < 10^21 at total
  have hn : 1858461075*M < 10^21 := (Nat.mul_le_mul_left 1858461075
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*43^b*47^c*61^f*67^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 75 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1858461075 p0 := by
    rw [show 1858461075 = 3^2*5^2*43^1*47^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 75 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1858461075 p1 := by
    rw [show 1858461075 = 3^2*5^2*43^1*47^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 75 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1858461075 p2 := by
    rw [show 1858461075 = 3^2*5^2*43^1*47^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 75 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1858461075 p3 := by
    rw [show 1858461075 = 3^2*5^2*43^1*47^1*61^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1858461075 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 38442849 := by
    by_contra! h
    have top : 5625*38442850*38442850 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 38442850 ≤ p2^a2)) (by omega : 38442850 ≤ p3^a3))
    omega
  have mx : bounded 38442849 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 38442849) a0) (bound_pwr P1 (by omega : p1 ≤ 38442849) a1)) (bound_pwr P2 (by omega : p2 ≤ 38442849) a2))
  let U := (5^a*43^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*43^b*47^c*61^f*67^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 38442849 (p3^a3) ∨ 45*p3^a3+74 ≤ 1729928301*U := by
    right
    have us : 421875 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*43^b*47^c*61^f*67^u))
    have top : 421875*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 31640625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*31640625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*43^b*47^c*61^f*67^u ≤ 17005 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 43) h)) (by positivity : 0 < 47^c)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 61^f)) (by positivity : 0 < 67^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (Nat.pow_le_pow_right (by decide : 0 < 61) h)) (by positivity : 0 < 67^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 61^f)) (Nat.pow_le_pow_right (by decide : 0 < 67) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1858461075)).pow_left a,(cp.of_dvd_left (by decide : 43 ∣ 1858461075)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 1858461075)).pow_left c⟩),(cp.of_dvd_left (by decide : 61 ∣ 1858461075)).pow_left f⟩),(cp.of_dvd_left (by decide : 67 ∣ 1858461075)).pow_left u⟩)⟩
  have rel : 1858461075*((5^a*43^b*47^c*61^f*67^u)*M) = (74338443*(43^b*47^c*61^f*67^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (74338443*(43^b*47^c*61^f*67^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 43 5).pow_left _,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 61 5).pow_left _⟩,(by decide : Nat.Coprime 67 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1858461075)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 38442849) a) (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 38442849) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 38442849) c)) (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 38442849) f)) (bound_pwr (by decide : Nat.Prime 67) (by decide : 67 ≤ 38442849) u)) mx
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
  rw [mul_assoc,← rel,← mul_assoc 1858461075] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 619487025*M+6 = 2392259584*V := by
      change 2*(1858461075*M)+36 = 14353557504*V at he
      linarith only [he]
    have rem : M % 2392259584 = 1567759642 := by
      have h : 619487025*M+6 ≡ 0 [MOD 2392259584] := by
        change (619487025*M+6)%2392259584 = 0%2392259584
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 619487025*1567759642+6 ≡ 0 [MOD 2392259584] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2392259584 619487025 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1858461075*M < 10^21 at total
    change 2*(1858461075*M)+36 = 3588389376*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 13835210225*M+2 = 53438857472*V := by
      change 2*(124516892025*M)+36 = 961899434496*V at he
      linarith only [he]
    have rem : M % 53438857472 = 29938195934 := by
      have h : 13835210225*M+2 ≡ 0 [MOD 53438857472] := by
        change (13835210225*M+2)%53438857472 = 0%53438857472
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13835210225*29938195934+2 ≡ 0 [MOD 53438857472] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 53438857472 13835210225 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 124516892025*M < 10^21 at total
    have lower : 29938195934 ≤ M := rem ▸ Nat.mod_le M 53438857472
    exact (not_lt_of_ge (by decide : 10^21 ≤ 124516892025*29938195934)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 12596236175*M+2 = 48655473152*V := by
      change 2*(113366125575*M)+36 = 875798516736*V at he
      linarith only [he]
    have rem : M % 48655473152 = 15289480994 := by
      have h : 12596236175*M+2 ≡ 0 [MOD 48655473152] := by
        change (12596236175*M+2)%48655473152 = 0%48655473152
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 12596236175*15289480994+2 ≡ 0 [MOD 48655473152] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 48655473152 12596236175 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 113366125575*M < 10^21 at total
    have lower : 15289480994 ≤ M := rem ▸ Nat.mod_le M 48655473152
    exact (not_lt_of_ge (by decide : 10^21 ≤ 113366125575*15289480994)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 843947823725*M+2 = 3260632222848*V := by
      change 2*(7595530413525*M)+36 = 58691380011264*V at he
      linarith only [he]
    have rem : M % 3260632222848 = 439729373750 := by
      have h : 843947823725*M+2 ≡ 0 [MOD 3260632222848] := by
        change (843947823725*M+2)%3260632222848 = 0%3260632222848
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 843947823725*439729373750+2 ≡ 0 [MOD 3260632222848] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3260632222848 843947823725 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 7595530413525*M < 10^21 at total
    have lower : 439729373750 ≤ M := rem ▸ Nat.mod_le M 3260632222848
    exact (not_lt_of_ge (by decide : 10^21 ≤ 7595530413525*439729373750)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2305111220025*M+6 = 8903990171648*V := by
      change 2*(6915333660075*M)+36 = 53423941029888*V at he
      linarith only [he]
    have rem : M % 8903990171648 = 1687076398538 := by
      have h : 2305111220025*M+6 ≡ 0 [MOD 8903990171648] := by
        change (2305111220025*M+6)%8903990171648 = 0%8903990171648
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2305111220025*1687076398538+6 ≡ 0 [MOD 8903990171648] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 8903990171648 2305111220025 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6915333660075*M < 10^21 at total
    have lower : 1687076398538 ≤ M := rem ▸ Nat.mod_le M 8903990171648
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6915333660075*1687076398538)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8879314025*M+2 = 34307177216*V := by
      change 2*(79913826225*M)+36 = 617529189888*V at he
      linarith only [he]
    have rem : M % 34307177216 = 27931824718 := by
      have h : 8879314025*M+2 ≡ 0 [MOD 34307177216] := by
        change (8879314025*M+2)%34307177216 = 0%34307177216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8879314025*27931824718+2 ≡ 0 [MOD 34307177216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 34307177216 8879314025 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 79913826225*M < 10^21 at total
    have lower : 27931824718 ≤ M := rem ▸ Nat.mod_le M 34307177216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 79913826225*27931824718)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 594914039675*M+2 = 2299085390784*V := by
      change 2*(5354226357075*M)+36 = 41383537034112*V at he
      linarith only [he]
    have rem : M % 2299085390784 = 68737573082 := by
      have h : 594914039675*M+2 ≡ 0 [MOD 2299085390784] := by
        change (594914039675*M+2)%2299085390784 = 0%2299085390784
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 594914039675*68737573082+2 ≡ 0 [MOD 2299085390784] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2299085390784 594914039675 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5354226357075*M < 10^21 at total
    have lower : 68737573082 ≤ M := rem ▸ Nat.mod_le M 2299085390784
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5354226357075*68737573082)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 541638155525*M+2 = 2093291151744*V := by
      change 2*(4874743399725*M)+36 = 37679240731392*V at he
      linarith only [he]
    have rem : M % 2093291151744 = 1600431435878 := by
      have h : 541638155525*M+2 ≡ 0 [MOD 2093291151744] := by
        change (541638155525*M+2)%2093291151744 = 0%2093291151744
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 541638155525*1600431435878+2 ≡ 0 [MOD 2093291151744] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2093291151744 541638155525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4874743399725*M < 10^21 at total
    have lower : 1600431435878 ≤ M := rem ▸ Nat.mod_le M 2093291151744
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4874743399725*1600431435878)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1032478375*M+2 = 4012822528*V := by
      change 2*(9292305375*M)+36 = 72230805504*V at he
      linarith only [he]
    have rem : M % 4012822528 = 35741138 := by
      have h : 1032478375*M+2 ≡ 0 [MOD 4012822528] := by
        change (1032478375*M+2)%4012822528 = 0%4012822528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1032478375*35741138+2 ≡ 0 [MOD 4012822528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4012822528 1032478375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9292305375*M < 10^21 at total
    change 2*(9292305375*M)+36 = 18057701376*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan8
  · have eq : 69176051125*M+2 = 268918121472*V := by
      change 2*(622584460125*M)+36 = 4840526186496*V at he
      linarith only [he]
    have rem : M % 268918121472 = 188024521414 := by
      have h : 69176051125*M+2 ≡ 0 [MOD 268918121472] := by
        change (69176051125*M+2)%268918121472 = 0%268918121472
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 69176051125*188024521414+2 ≡ 0 [MOD 268918121472] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 268918121472 69176051125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 622584460125*M < 10^21 at total
    have lower : 188024521414 ≤ M := rem ▸ Nat.mod_le M 268918121472
    exact (not_lt_of_ge (by decide : 10^21 ≤ 622584460125*188024521414)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 62981180875*M+2 = 244846897152*V := by
      change 2*(566830627875*M)+36 = 4407244148736*V at he
      linarith only [he]
    have rem : M % 244846897152 = 135840251962 := by
      have h : 62981180875*M+2 ≡ 0 [MOD 244846897152] := by
        change (62981180875*M+2)%244846897152 = 0%244846897152
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 62981180875*135840251962+2 ≡ 0 [MOD 244846897152] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 244846897152 62981180875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 566830627875*M < 10^21 at total
    have lower : 135840251962 ≤ M := rem ▸ Nat.mod_le M 244846897152
    exact (not_lt_of_ge (by decide : 10^21 ≤ 566830627875*135840251962)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 44396570125*M+2 = 172642569216*V := by
      change 2*(399569131125*M)+36 = 3107566245888*V at he
      linarith only [he]
    have rem : M % 172642569216 = 85710223990 := by
      have h : 44396570125*M+2 ≡ 0 [MOD 172642569216] := by
        change (44396570125*M+2)%172642569216 = 0%172642569216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 44396570125*85710223990+2 ≡ 0 [MOD 172642569216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 172642569216 44396570125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 399569131125*M < 10^21 at total
    have lower : 85710223990 ≤ M := rem ▸ Nat.mod_le M 172642569216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 399569131125*85710223990)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2974570198375*M+2 = 11569590998784*V := by
      change 2*(26771131785375*M)+36 = 208252637978112*V at he
      linarith only [he]
    have rem : M % 11569590998784 = 3084138971986 := by
      have h : 2974570198375*M+2 ≡ 0 [MOD 11569590998784] := by
        change (2974570198375*M+2)%11569590998784 = 0%11569590998784
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2974570198375*3084138971986+2 ≡ 0 [MOD 11569590998784] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11569590998784 2974570198375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 26771131785375*M < 10^21 at total
    have lower : 3084138971986 ≤ M := rem ▸ Nat.mod_le M 11569590998784
    exact (not_lt_of_ge (by decide : 10^21 ≤ 26771131785375*3084138971986)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2708190777625*M+2 = 10533981279744*V := by
      change 2*(24373716998625*M)+36 = 189611663035392*V at he
      linarith only [he]
    have rem : M % 10533981279744 = 4209556298158 := by
      have h : 2708190777625*M+2 ≡ 0 [MOD 10533981279744] := by
        change (2708190777625*M+2)%10533981279744 = 0%10533981279744
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2708190777625*4209556298158+2 ≡ 0 [MOD 10533981279744] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 10533981279744 2708190777625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 24373716998625*M < 10^21 at total
    have lower : 4209556298158 ≤ M := rem ▸ Nat.mod_le M 10533981279744
    exact (not_lt_of_ge (by decide : 10^21 ≤ 24373716998625*4209556298158)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 15487175625*M+6 = 60269507584*V := by
      change 2*(46461526875*M)+36 = 361617045504*V at he
      linarith only [he]
    have rem : M % 60269507584 = 8001925418 := by
      have h : 15487175625*M+6 ≡ 0 [MOD 60269507584] := by
        change (15487175625*M+6)%60269507584 = 0%60269507584
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 15487175625*8001925418+6 ≡ 0 [MOD 60269507584] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 60269507584 15487175625 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 46461526875*M < 10^21 at total
    change 2*(46461526875*M)+36 = 90404261376*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan14
  · have eq : 345880255625*M+2 = 1346314441472*V := by
      change 2*(3112922300625*M)+36 = 24233659946496*V at he
      linarith only [he]
    have rem : M % 1346314441472 = 726449015438 := by
      have h : 345880255625*M+2 ≡ 0 [MOD 1346314441472] := by
        change (345880255625*M+2)%1346314441472 = 0%1346314441472
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 345880255625*726449015438+2 ≡ 0 [MOD 1346314441472] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1346314441472 345880255625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3112922300625*M < 10^21 at total
    have lower : 726449015438 ≤ M := rem ▸ Nat.mod_le M 1346314441472
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3112922300625*726449015438)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 314905904375*M+2 = 1225804017152*V := by
      change 2*(2834153139375*M)+36 = 22064472308736*V at he
      linarith only [he]
    have rem : M % 1225804017152 = 1073731582578 := by
      have h : 314905904375*M+2 ≡ 0 [MOD 1225804017152] := by
        change (314905904375*M+2)%1225804017152 = 0%1225804017152
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 314905904375*1073731582578+2 ≡ 0 [MOD 1225804017152] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1225804017152 314905904375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2834153139375*M < 10^21 at total
    have lower : 1073731582578 ≤ M := rem ▸ Nat.mod_le M 1225804017152
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2834153139375*1073731582578)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 221982850625*M+2 = 864319529216*V := by
      change 2*(1997845655625*M)+36 = 15557751525888*V at he
      linarith only [he]
    have rem : M % 864319529216 = 566056880254 := by
      have h : 221982850625*M+2 ≡ 0 [MOD 864319529216] := by
        change (221982850625*M+2)%864319529216 = 0%864319529216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 221982850625*566056880254+2 ≡ 0 [MOD 864319529216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 864319529216 221982850625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1997845655625*M < 10^21 at total
    have lower : 566056880254 ≤ M := rem ▸ Nat.mod_le M 864319529216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1997845655625*566056880254)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 25811959375*M+2 = 100474902528*V := by
      change 2*(232307634375*M)+36 = 1808548245504*V at he
      linarith only [he]
    have rem : M % 100474902528 = 79665217186 := by
      have h : 25811959375*M+2 ≡ 0 [MOD 100474902528] := by
        change (25811959375*M+2)%100474902528 = 0%100474902528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 25811959375*79665217186+2 ≡ 0 [MOD 100474902528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 100474902528 25811959375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 232307634375*M < 10^21 at total
    have lower : 79665217186 ≤ M := rem ▸ Nat.mod_le M 100474902528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 232307634375*79665217186)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1729401278125*M+2 = 6733296041472*V := by
      change 2*(15564611503125*M)+36 = 121199328746496*V at he
      linarith only [he]
    have rem : M % 6733296041472 = 4522449380278 := by
      have h : 1729401278125*M+2 ≡ 0 [MOD 6733296041472] := by
        change (1729401278125*M+2)%6733296041472 = 0%6733296041472
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1729401278125*4522449380278+2 ≡ 0 [MOD 6733296041472] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6733296041472 1729401278125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 15564611503125*M < 10^21 at total
    have lower : 4522449380278 ≤ M := rem ▸ Nat.mod_le M 6733296041472
    exact (not_lt_of_ge (by decide : 10^21 ≤ 15564611503125*4522449380278)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1574529521875*M+2 = 6130589617152*V := by
      change 2*(14170765696875*M)+36 = 110350613108736*V at he
      linarith only [he]
    have rem : M % 6130589617152 = 3270937843018 := by
      have h : 1574529521875*M+2 ≡ 0 [MOD 6130589617152] := by
        change (1574529521875*M+2)%6130589617152 = 0%6130589617152
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1574529521875*3270937843018+2 ≡ 0 [MOD 6130589617152] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6130589617152 1574529521875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 14170765696875*M < 10^21 at total
    have lower : 3270937843018 ≤ M := rem ▸ Nat.mod_le M 6130589617152
    exact (not_lt_of_ge (by decide : 10^21 ≤ 14170765696875*3270937843018)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1109914253125*M+2 = 4322704329216*V := by
      change 2*(9989228278125*M)+36 = 77808677925888*V at he
      linarith only [he]
    have rem : M % 4322704329216 = 2223877453030 := by
      have h : 1109914253125*M+2 ≡ 0 [MOD 4322704329216] := by
        change (1109914253125*M+2)%4322704329216 = 0%4322704329216
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1109914253125*2223877453030+2 ≡ 0 [MOD 4322704329216] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4322704329216 1109914253125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9989228278125*M < 10^21 at total
    have lower : 2223877453030 ≤ M := rem ▸ Nat.mod_le M 4322704329216
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9989228278125*2223877453030)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 387179390625*M+6 = 1507200707584*V := by
      change 2*(1161538171875*M)+36 = 9043204245504*V at he
      linarith only [he]
    have rem : M % 1507200707584 = 875309855674 := by
      have h : 387179390625*M+6 ≡ 0 [MOD 1507200707584] := by
        change (387179390625*M+6)%1507200707584 = 0%1507200707584
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 387179390625*875309855674+6 ≡ 0 [MOD 1507200707584] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1507200707584 387179390625 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1161538171875*M < 10^21 at total
    have lower : 875309855674 ≤ M := rem ▸ Nat.mod_le M 1507200707584
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1161538171875*875309855674)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 645298984375*M+2 = 2512026902528*V := by
      change 2*(5807690859375*M)+36 = 45216484245504*V at he
      linarith only [he]
    have rem : M % 2512026902528 = 983167258610 := by
      have h : 645298984375*M+2 ≡ 0 [MOD 2512026902528] := by
        change (645298984375*M+2)%2512026902528 = 0%2512026902528
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 645298984375*983167258610+2 ≡ 0 [MOD 2512026902528] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2512026902528 645298984375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5807690859375*M < 10^21 at total
    have lower : 983167258610 ≤ M := rem ▸ Nat.mod_le M 2512026902528
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5807690859375*983167258610)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 9679484765625*M+6 = 37680480707584*V := by
      change 2*(29038454296875*M)+36 = 226082884245504*V at he
      linarith only [he]
    have rem : M % 37680480707584 = 36580123616458 := by
      have h : 9679484765625*M+6 ≡ 0 [MOD 37680480707584] := by
        change (9679484765625*M+6)%37680480707584 = 0%37680480707584
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9679484765625*36580123616458+6 ≡ 0 [MOD 37680480707584] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 37680480707584 9679484765625 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 29038454296875*M < 10^21 at total
    have lower : 36580123616458 ≤ M := rem ▸ Nat.mod_le M 37680480707584
    exact (not_lt_of_ge (by decide : 10^21 ≤ 29038454296875*36580123616458)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have en : n = 1858461075*((5^a*43^b*47^c*61^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
