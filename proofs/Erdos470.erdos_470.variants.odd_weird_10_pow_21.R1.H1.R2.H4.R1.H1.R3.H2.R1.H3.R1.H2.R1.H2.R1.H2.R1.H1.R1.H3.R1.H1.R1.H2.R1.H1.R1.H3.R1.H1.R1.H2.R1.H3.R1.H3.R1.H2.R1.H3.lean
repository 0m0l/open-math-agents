import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1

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

private def start : Finset ℕ := insert 129 (insert 75 (insert 67 (insert 53 (insert 47 (seed)))))
private lemma init : band start 37 := by
  refine add_band (d:=129) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=67) (by decide) ?_ (by decide)
  refine add_band (d:=53) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 43, 45, 47, 53, 67, 75, 129, 141, 159, 201, 215, 225, 235, 265, 335, 387, 423, 477, 603, 645, 705, 795, 1005, 1075, 1175, 1325, 1675, 1935, 2021, 2115, 2279, 2385, 2491, 2881, 3015, 3149, 3225, 3525, 3551, 3975, 5025, 6063, 6837, 7473, 8643, 9447, 9675, 10105, 10575, 10653, 11395, 11925, 12455, 14405, 15075, 15745, 17755, 18189, 20511, 22419, 25929, 28341, 30315, 31959, 34185, 37365, 43215, 47235, 50525, 53265, 56975, 62275, 72025, 78725, 88775, 90945, 102555, 107113, 112095, 129645, 135407, 141705, 151575, 152693, 159795, 166897, 170925, 186825, 216075, 236175, 266325, 321339, 406221, 454725, 458079, 500691, 512775, 535565, 560475, 648225, 677035, 708525, 763465, 798975, 834485, 964017, 1218663, 1374237, 1502073, 1606695, 2031105, 2290395, 2503455, 2677825, 3385175, 3817325, 4172425, 4820085, 6093315, 6871185, 7176571, 7510365, 8033475, 10155525, 11451975, 12517275, 21529713, 24100425, 30466575, 34355925, 35882855, 37551825, 64589139, 107648565, 179414275, 322945695, 538242825]
set_option maxRecDepth 6000 in
private lemma cert : testChain 1614728475 45 37 1510642917 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 1614728475*(5^a*43^b*47^c*53^f*67^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 5 (2+a)*geo 43 (1+b)*geo 47 (1+c)*geo 53 (1+f)*geo 67 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*5^(2+a)*43^(1+b)*47^(1+c)*53^(1+f)*67^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*5^(2+a)*43^(1+b)*47^(1+c)*53^(1+f)) (67^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 67).pow_left _,(by decide : Nat.Coprime 5 67).pow_left _⟩,(by decide : Nat.Coprime 43 67).pow_left _⟩,(by decide : Nat.Coprime 47 67).pow_left _⟩,(by decide : Nat.Coprime 53 67).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*43^(1+b)*47^(1+c)) (53^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 53).pow_left _,(by decide : Nat.Coprime 5 53).pow_left _⟩,(by decide : Nat.Coprime 43 53).pow_left _⟩,(by decide : Nat.Coprime 47 53).pow_left _⟩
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
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 43), pp (by decide : Nat.Prime 47), pp (by decide : Nat.Prime 53), pp (by decide : Nat.Prime 67)]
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

private def wheel : ℕ := 39169714497218269431095130947561967435960269058312086297124216378468556401875673289422977602743393018989252206069946262429068548750377847406362785661230847712883579282943383335594105218408472162260618301649599660338380871739304422828302182366939708610198584427426892521757483148943645233594796791296895074253280745956118906986594589785240514227036841641736224221103083496110
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 889, 85 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 85 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 889^4)
    (cert : scan E 85 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 889 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 85 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 36 85 3125371392 1614728475 wheel 272657578 694526976 0 892 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan4 : scan 36 85 146957567328 75892238325 wheel 2398471286 32657237184 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan13 : scan 36 85 15727675392 8073642375 wheel 3020833826 3495038976 0 35 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan20 : scan 36 85 78739195392 40368211875 wheel 846131002 17497598976 0 2 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 2) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 22) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 4 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36) ∨ (a = 5 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 36)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 6, ∀ b : Fin 3, ∀ c : Fin 3, ∀ f : Fin 3, ∀ u : Fin 3, 
    D a b c f u*52200625 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 7 → opts a b c f u 7) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 11 → opts a b c f u 11) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 22 → opts a b c f u 22) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*4) ∣ 36 → opts a b c f u 36) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 85 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 1614728475*((5^a*43^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (1614728475*((5^a*43^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (1614728475*((5^a*43^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 1614728475*((5^a*43^b*47^c*53^f*67^u)*M) < 10^21 at total
  have hn : 1614728475*M < 10^21 := (Nat.mul_le_mul_left 1614728475
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*43^b*47^c*53^f*67^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 85 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 1614728475 p0 := by
    rw [show 1614728475 = 3^2*5^2*43^1*47^1*53^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 85 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 1614728475 p1 := by
    rw [show 1614728475 = 3^2*5^2*43^1*47^1*53^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 85 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 1614728475 p2 := by
    rw [show 1614728475 = 3^2*5^2*43^1*47^1*53^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 85 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 1614728475 p3 := by
    rw [show 1614728475 = 3^2*5^2*43^1*47^1*53^1*67^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 53) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 67) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 1614728475 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 33569840 := by
    by_contra! h
    have top : 7225*33569841*33569841 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 33569841 ≤ p2^a2)) (by omega : 33569841 ≤ p3^a3))
    omega
  have mx : bounded 33569840 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 33569840) a0) (bound_pwr P1 (by omega : p1 ≤ 33569840) a1)) (bound_pwr P2 (by omega : p2 ≤ 33569840) a2))
  let U := (5^a*43^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*43^b*47^c*53^f*67^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 33569840 (p3^a3) ∨ 45*p3^a3+74 ≤ 1510642917*U := by
    right
    have us : 614125 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*43^b*47^c*53^f*67^u))
    have top : 614125*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 52200625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*52200625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*43^b*47^c*53^f*67^u ≤ 11863 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 67^u))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 43) h)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (by positivity : 0 < 67^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (Nat.pow_le_pow_right (by decide : 0 < 47) h)) (by positivity : 0 < 53^f)) (by positivity : 0 < 67^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (Nat.pow_le_pow_right (by decide : 0 < 53) h)) (by positivity : 0 < 67^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 43^b)) (by positivity : 0 < 47^c)) (by positivity : 0 < 53^f)) (Nat.pow_le_pow_right (by decide : 0 < 67) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 1614728475)).pow_left a,(cp.of_dvd_left (by decide : 43 ∣ 1614728475)).pow_left b⟩),(cp.of_dvd_left (by decide : 47 ∣ 1614728475)).pow_left c⟩),(cp.of_dvd_left (by decide : 53 ∣ 1614728475)).pow_left f⟩),(cp.of_dvd_left (by decide : 67 ∣ 1614728475)).pow_left u⟩)⟩
  have rel : 1614728475*((5^a*43^b*47^c*53^f*67^u)*M) = (64589139*(43^b*47^c*53^f*67^u)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (64589139*(43^b*47^c*53^f*67^u)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 43 5).pow_left _,(by decide : Nat.Coprime 47 5).pow_left _⟩,(by decide : Nat.Coprime 53 5).pow_left _⟩,(by decide : Nat.Coprime 67 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 1614728475)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 33569840) a) (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 33569840) b)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 33569840) c)) (bound_pwr (by decide : Nat.Prime 53) (by decide : 53 ≤ 33569840) f)) (bound_pwr (by decide : Nat.Prime 67) (by decide : 67 ≤ 33569840) u)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 85 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 85^7 ≤ 85^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 85^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 85 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 85 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 85 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 85 ≤ p3) a3))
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
  rw [mul_assoc,← rel,← mul_assoc 1614728475] at he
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
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 179414275*M+2 = 694526976*V := by
      change 2*(1614728475*M)+36 = 12501485568*V at he
      linarith only [he]
    have rem : M % 694526976 = 272657578 := by
      have h : 179414275*M+2 ≡ 0 [MOD 694526976] := by
        change (179414275*M+2)%694526976 = 0%694526976
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 179414275*272657578+2 ≡ 0 [MOD 694526976] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 694526976 179414275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1614728475*M < 10^21 at total
    change 2*(1614728475*M)+36 = 3125371392*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 12020756425*M+2 = 46543521024*V := by
      change 2*(108186807825*M)+36 = 837783378432*V at he
      linarith only [he]
    have rem : M % 46543521024 = 9965714446 := by
      have h : 12020756425*M+2 ≡ 0 [MOD 46543521024] := by
        change (12020756425*M+2)%46543521024 = 0%46543521024
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 12020756425*9965714446+2 ≡ 0 [MOD 46543521024] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 46543521024 12020756425 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 108186807825*M < 10^21 at total
    have lower : 9965714446 ≤ M := rem ▸ Nat.mod_le M 46543521024
    exact (not_lt_of_ge (by decide : 10^21 ≤ 108186807825*9965714446)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 28526869725*M+6 = 110468374016*V := by
      change 2*(85580609175*M)+36 = 662810244096*V at he
      linarith only [he]
    have rem : M % 110468374016 = 84082949442 := by
      have h : 28526869725*M+6 ≡ 0 [MOD 110468374016] := by
        change (28526869725*M+6)%110468374016 = 0%110468374016
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 28526869725*84082949442+6 ≡ 0 [MOD 110468374016] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 110468374016 28526869725 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 85580609175*M < 10^21 at total
    have lower : 84082949442 ≤ M := rem ▸ Nat.mod_le M 110468374016
    exact (not_lt_of_ge (by decide : 10^21 ≤ 85580609175*84082949442)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 637100090525*M+2 = 2467668531328*V := by
      change 2*(5733900814725*M)+36 = 44418033563904*V at he
      linarith only [he]
    have rem : M % 2467668531328 = 340661532054 := by
      have h : 637100090525*M+2 ≡ 0 [MOD 2467668531328] := by
        change (637100090525*M+2)%2467668531328 = 0%2467668531328
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 637100090525*340661532054+2 ≡ 0 [MOD 2467668531328] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2467668531328 637100090525 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5733900814725*M < 10^21 at total
    have lower : 340661532054 ≤ M := rem ▸ Nat.mod_le M 2467668531328
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5733900814725*340661532054)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 8432470925*M+2 = 32657237184*V := by
      change 2*(75892238325*M)+36 = 587830269312*V at he
      linarith only [he]
    have rem : M % 32657237184 = 2398471286 := by
      have h : 8432470925*M+2 ≡ 0 [MOD 32657237184] := by
        change (8432470925*M+2)%32657237184 = 0%32657237184
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8432470925*2398471286+2 ≡ 0 [MOD 32657237184] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 32657237184 8432470925 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 75892238325*M < 10^21 at total
    change 2*(75892238325*M)+36 = 146957567328*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan4
  · have eq : 564975551975*M+2 = 2188515144816*V := by
      change 2*(5084779967775*M)+36 = 39393272606688*V at he
      linarith only [he]
    have rem : M % 2188515144816 = 1639241304098 := by
      have h : 564975551975*M+2 ≡ 0 [MOD 2188515144816] := by
        change (564975551975*M+2)%2188515144816 = 0%2188515144816
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 564975551975*1639241304098+2 ≡ 0 [MOD 2188515144816] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2188515144816 564975551975 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5084779967775*M < 10^21 at total
    have lower : 1639241304098 ≤ M := rem ▸ Nat.mod_le M 2188515144816
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5084779967775*1639241304098)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4022288631225*M+1 = 15582945009632*V := by
      change 2*(4022288631225*M)+2 = 31165890019264*V at he
      linarith only [he]
    have rem : M % 15582945009632 = 7228286015767 := by
      have h : 4022288631225*M+1 ≡ 0 [MOD 15582945009632] := by
        change (4022288631225*M+1)%15582945009632 = 0%15582945009632
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4022288631225*7228286015767+1 ≡ 0 [MOD 15582945009632] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 15582945009632 4022288631225 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4022288631225*M < 10^21 at total
    have lower : 7228286015767 ≤ M := rem ▸ Nat.mod_le M 15582945009632
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4022288631225*7228286015767)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4022288631225*M+11 = 15582945009632*V := by
      change 2*(4022288631225*M)+22 = 31165890019264*V at he
      linarith only [he]
    have rem : M % 15582945009632 = 1596421125277 := by
      have h : 4022288631225*M+11 ≡ 0 [MOD 15582945009632] := by
        change (4022288631225*M+11)%15582945009632 = 0%15582945009632
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4022288631225*1596421125277+11 ≡ 0 [MOD 15582945009632] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 15582945009632 4022288631225 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4022288631225*M < 10^21 at total
    have lower : 1596421125277 ≤ M := rem ▸ Nat.mod_le M 15582945009632
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4022288631225*1596421125277)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4022288631225*M+18 = 15582945009632*V := by
      change 2*(4022288631225*M)+36 = 31165890019264*V at he
      linarith only [he]
    have rem : M % 15582945009632 = 5445588206750 := by
      have h : 4022288631225*M+18 ≡ 0 [MOD 15582945009632] := by
        change (4022288631225*M+18)%15582945009632 = 0%15582945009632
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4022288631225*5445588206750+18 ≡ 0 [MOD 15582945009632] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 15582945009632 4022288631225 = 1)
        (Nat.ModEq.add_right_cancel' 18 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4022288631225*M < 10^21 at total
    have lower : 5445588206750 ≤ M := rem ▸ Nat.mod_le M 15582945009632
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4022288631225*5445588206750)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 7714813825*M+2 = 29880444672*V := by
      change 2*(69433324425*M)+36 = 537848004096*V at he
      linarith only [he]
    have rem : M % 29880444672 = 27303600382 := by
      have h : 7714813825*M+2 ≡ 0 [MOD 29880444672] := by
        change (7714813825*M+2)%29880444672 = 0%29880444672
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 7714813825*27303600382+2 ≡ 0 [MOD 29880444672] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 29880444672 7714813825 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 69433324425*M < 10^21 at total
    have lower : 27303600382 ≤ M := rem ▸ Nat.mod_le M 29880444672
    exact (not_lt_of_ge (by decide : 10^21 ≤ 69433324425*27303600382)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 516892526275*M+2 = 2002429211328*V := by
      change 2*(4652032736475*M)+36 = 36043725803904*V at he
      linarith only [he]
    have rem : M % 2002429211328 = 717203705962 := by
      have h : 516892526275*M+2 ≡ 0 [MOD 2002429211328] := by
        change (516892526275*M+2)%2002429211328 = 0%2002429211328
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 516892526275*717203705962+2 ≡ 0 [MOD 2002429211328] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2002429211328 516892526275 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4652032736475*M < 10^21 at total
    have lower : 717203705962 ≤ M := rem ▸ Nat.mod_le M 2002429211328
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4652032736475*717203705962)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 408885132725*M+2 = 1584216909184*V := by
      change 2*(3679966194525*M)+36 = 28515904365312*V at he
      linarith only [he]
    have rem : M % 1584216909184 = 789830808006 := by
      have h : 408885132725*M+2 ≡ 0 [MOD 1584216909184] := by
        change (408885132725*M+2)%1584216909184 = 0%1584216909184
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 408885132725*789830808006+2 ≡ 0 [MOD 1584216909184] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1584216909184 408885132725 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3679966194525*M < 10^21 at total
    have lower : 789830808006 ≤ M := rem ▸ Nat.mod_le M 1584216909184
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3679966194525*789830808006)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 362596249775*M+2 = 1405003408848*V := by
      change 2*(3263366247975*M)+36 = 25290061359264*V at he
      linarith only [he]
    have rem : M % 1405003408848 = 1318962834674 := by
      have h : 362596249775*M+2 ≡ 0 [MOD 1405003408848] := by
        change (362596249775*M+2)%1405003408848 = 0%1405003408848
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 362596249775*1318962834674+2 ≡ 0 [MOD 1405003408848] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1405003408848 362596249775 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 3263366247975*M < 10^21 at total
    have lower : 1318962834674 ≤ M := rem ▸ Nat.mod_le M 1405003408848
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3263366247975*1318962834674)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 897071375*M+2 = 3495038976*V := by
      change 2*(8073642375*M)+36 = 62910701568*V at he
      linarith only [he]
    have rem : M % 3495038976 = 3020833826 := by
      have h : 897071375*M+2 ≡ 0 [MOD 3495038976] := by
        change (897071375*M+2)%3495038976 = 0%3495038976
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 897071375*3020833826+2 ≡ 0 [MOD 3495038976] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3495038976 897071375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8073642375*M < 10^21 at total
    change 2*(8073642375*M)+36 = 15727675392*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan13
  · have eq : 60103782125*M+2 = 234219009024*V := by
      change 2*(540934039125*M)+36 = 4215942162432*V at he
      linarith only [he]
    have rem : M % 234219009024 = 116400120374 := by
      have h : 60103782125*M+2 ≡ 0 [MOD 234219009024] := by
        change (60103782125*M+2)%234219009024 = 0%234219009024
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 60103782125*116400120374+2 ≡ 0 [MOD 234219009024] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 234219009024 60103782125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 540934039125*M < 10^21 at total
    have lower : 116400120374 ≤ M := rem ▸ Nat.mod_le M 234219009024
    exact (not_lt_of_ge (by decide : 10^21 ≤ 540934039125*116400120374)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 47544782875*M+2 = 185301788672*V := by
      change 2*(427903045875*M)+36 = 3335432196096*V at he
      linarith only [he]
    have rem : M % 185301788672 = 90224606170 := by
      have h : 47544782875*M+2 ≡ 0 [MOD 185301788672] := by
        change (47544782875*M+2)%185301788672 = 0%185301788672
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 47544782875*90224606170+2 ≡ 0 [MOD 185301788672] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 185301788672 47544782875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 427903045875*M < 10^21 at total
    have lower : 90224606170 ≤ M := rem ▸ Nat.mod_le M 185301788672
    exact (not_lt_of_ge (by decide : 10^21 ≤ 427903045875*90224606170)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 42162354625*M+2 = 164339645184*V := by
      change 2*(379461191625*M)+36 = 2958113613312*V at he
      linarith only [he]
    have rem : M % 164339645184 = 24919949182 := by
      have h : 42162354625*M+2 ≡ 0 [MOD 164339645184] := by
        change (42162354625*M+2)%164339645184 = 0%164339645184
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 42162354625*24919949182+2 ≡ 0 [MOD 164339645184] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 164339645184 42162354625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 379461191625*M < 10^21 at total
    have lower : 24919949182 ≤ M := rem ▸ Nat.mod_le M 164339645184
    exact (not_lt_of_ge (by decide : 10^21 ≤ 379461191625*24919949182)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 38574069125*M+2 = 150366108672*V := by
      change 2*(347166622125*M)+36 = 2706589956096*V at he
      linarith only [he]
    have rem : M % 150366108672 = 131536918886 := by
      have h : 38574069125*M+2 ≡ 0 [MOD 150366108672] := by
        change (38574069125*M+2)%150366108672 = 0%150366108672
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 38574069125*131536918886+2 ≡ 0 [MOD 150366108672] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 150366108672 38574069125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 347166622125*M < 10^21 at total
    have lower : 131536918886 ≤ M := rem ▸ Nat.mod_le M 150366108672
    exact (not_lt_of_ge (by decide : 10^21 ≤ 347166622125*131536918886)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2044425663625*M+2 = 7972188317184*V := by
      change 2*(18399830972625*M)+36 = 143499389709312*V at he
      linarith only [he]
    have rem : M % 7972188317184 = 4716422558350 := by
      have h : 2044425663625*M+2 ≡ 0 [MOD 7972188317184] := by
        change (2044425663625*M+2)%7972188317184 = 0%7972188317184
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2044425663625*4716422558350+2 ≡ 0 [MOD 7972188317184] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7972188317184 2044425663625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 18399830972625*M < 10^21 at total
    have lower : 4716422558350 ≤ M := rem ▸ Nat.mod_le M 7972188317184
    exact (not_lt_of_ge (by decide : 10^21 ≤ 18399830972625*4716422558350)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1812981248875*M+2 = 7070339734848*V := by
      change 2*(16316831239875*M)+36 = 127266115227264*V at he
      linarith only [he]
    have rem : M % 7070339734848 = 5856612587962 := by
      have h : 1812981248875*M+2 ≡ 0 [MOD 7070339734848] := by
        change (1812981248875*M+2)%7070339734848 = 0%7070339734848
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1812981248875*5856612587962+2 ≡ 0 [MOD 7070339734848] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7070339734848 1812981248875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 16316831239875*M < 10^21 at total
    have lower : 5856612587962 ≤ M := rem ▸ Nat.mod_le M 7070339734848
    exact (not_lt_of_ge (by decide : 10^21 ≤ 16316831239875*5856612587962)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 4485356875*M+2 = 17497598976*V := by
      change 2*(40368211875*M)+36 = 314956781568*V at he
      linarith only [he]
    have rem : M % 17497598976 = 846131002 := by
      have h : 4485356875*M+2 ≡ 0 [MOD 17497598976] := by
        change (4485356875*M+2)%17497598976 = 0%17497598976
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4485356875*846131002+2 ≡ 0 [MOD 17497598976] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 17497598976 4485356875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 40368211875*M < 10^21 at total
    change 2*(40368211875*M)+36 = 78739195392*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan20
  · have eq : 300518910625*M+2 = 1172596449024*V := by
      change 2*(2704670195625*M)+36 = 21106736082432*V at he
      linarith only [he]
    have rem : M % 1172596449024 = 995889473086 := by
      have h : 300518910625*M+2 ≡ 0 [MOD 1172596449024] := by
        change (300518910625*M+2)%1172596449024 = 0%1172596449024
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 300518910625*995889473086+2 ≡ 0 [MOD 1172596449024] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1172596449024 300518910625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2704670195625*M < 10^21 at total
    have lower : 995889473086 ≤ M := rem ▸ Nat.mod_le M 1172596449024
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2704670195625*995889473086)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 713171743125*M+6 = 2783090326016*V := by
      change 2*(2139515229375*M)+36 = 16698541956096*V at he
      linarith only [he]
    have rem : M % 2783090326016 = 1774848417682 := by
      have h : 713171743125*M+6 ≡ 0 [MOD 2783090326016] := by
        change (713171743125*M+6)%2783090326016 = 0%2783090326016
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 713171743125*1774848417682+6 ≡ 0 [MOD 2783090326016] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2783090326016 713171743125 = 1)
        (Nat.ModEq.add_right_cancel' 6 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2139515229375*M < 10^21 at total
    have lower : 1774848417682 ≤ M := rem ▸ Nat.mod_le M 2783090326016
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2139515229375*1774848417682)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 210811773125*M+2 = 822751685184*V := by
      change 2*(1897305958125*M)+36 = 14809530333312*V at he
      linarith only [he]
    have rem : M % 822751685184 = 459446316326 := by
      have h : 210811773125*M+2 ≡ 0 [MOD 822751685184] := by
        change (210811773125*M+2)%822751685184 = 0%822751685184
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 210811773125*459446316326+2 ≡ 0 [MOD 822751685184] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 822751685184 210811773125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1897305958125*M < 10^21 at total
    have lower : 459446316326 ≤ M := rem ▸ Nat.mod_le M 822751685184
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1897305958125*459446316326)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 192870345625*M+2 = 752794428672*V := by
      change 2*(1735833110625*M)+36 = 13550299716096*V at he
      linarith only [he]
    have rem : M % 752794428672 = 292725284014 := by
      have h : 192870345625*M+2 ≡ 0 [MOD 752794428672] := by
        change (192870345625*M+2)%752794428672 = 0%752794428672
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 192870345625*292725284014+2 ≡ 0 [MOD 752794428672] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 752794428672 192870345625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1735833110625*M < 10^21 at total
    have lower : 292725284014 ≤ M := rem ▸ Nat.mod_le M 752794428672
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1735833110625*292725284014)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 22426784375*M+2 = 87510398976*V := by
      change 2*(201841059375*M)+36 = 1575187181568*V at he
      linarith only [he]
    have rem : M % 87510398976 = 83189844338 := by
      have h : 22426784375*M+2 ≡ 0 [MOD 87510398976] := by
        change (22426784375*M+2)%87510398976 = 0%87510398976
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 22426784375*83189844338+2 ≡ 0 [MOD 87510398976] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 87510398976 22426784375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 201841059375*M < 10^21 at total
    have lower : 83189844338 ≤ M := rem ▸ Nat.mod_le M 87510398976
    exact (not_lt_of_ge (by decide : 10^21 ≤ 201841059375*83189844338)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1502594553125*M+2 = 5864483649024*V := by
      change 2*(13523350978125*M)+36 = 105560705682432*V at he
      linarith only [he]
    have rem : M % 5864483649024 = 2688805848230 := by
      have h : 1502594553125*M+2 ≡ 0 [MOD 5864483649024] := by
        change (1502594553125*M+2)%5864483649024 = 0%5864483649024
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1502594553125*2688805848230+2 ≡ 0 [MOD 5864483649024] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5864483649024 1502594553125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 13523350978125*M < 10^21 at total
    have lower : 2688805848230 ≤ M := rem ▸ Nat.mod_le M 5864483649024
    exact (not_lt_of_ge (by decide : 10^21 ≤ 13523350978125*2688805848230)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1188619571875*M+2 = 4639671708672*V := by
      change 2*(10697576146875*M)+36 = 83514090756096*V at he
      linarith only [he]
    have rem : M % 4639671708672 = 3193650546154 := by
      have h : 1188619571875*M+2 ≡ 0 [MOD 4639671708672] := by
        change (1188619571875*M+2)%4639671708672 = 0%4639671708672
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1188619571875*3193650546154+2 ≡ 0 [MOD 4639671708672] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4639671708672 1188619571875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10697576146875*M < 10^21 at total
    have lower : 3193650546154 ≤ M := rem ▸ Nat.mod_le M 4639671708672
    exact (not_lt_of_ge (by decide : 10^21 ≤ 10697576146875*3193650546154)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1054058865625*M+2 = 4114811885184*V := by
      change 2*(9486529790625*M)+36 = 74066613933312*V at he
      linarith only [he]
    have rem : M % 4114811885184 = 861125217838 := by
      have h : 1054058865625*M+2 ≡ 0 [MOD 4114811885184] := by
        change (1054058865625*M+2)%4114811885184 = 0%4114811885184
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1054058865625*861125217838+2 ≡ 0 [MOD 4114811885184] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4114811885184 1054058865625 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9486529790625*M < 10^21 at total
    have lower : 861125217838 ≤ M := rem ▸ Nat.mod_le M 4114811885184
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9486529790625*861125217838)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 964351728125*M+2 = 3764936028672*V := by
      change 2*(8679165553125*M)+36 = 67768848516096*V at he
      linarith only [he]
    have rem : M % 3764936028672 = 3154159124822 := by
      have h : 964351728125*M+2 ≡ 0 [MOD 3764936028672] := by
        change (964351728125*M+2)%3764936028672 = 0%3764936028672
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 964351728125*3154159124822+2 ≡ 0 [MOD 3764936028672] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3764936028672 964351728125 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8679165553125*M < 10^21 at total
    have lower : 3154159124822 ≤ M := rem ▸ Nat.mod_le M 3764936028672
    exact (not_lt_of_ge (by decide : 10^21 ≤ 8679165553125*3154159124822)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 112133921875*M+2 = 437574398976*V := by
      change 2*(1009205296875*M)+36 = 7876339181568*V at he
      linarith only [he]
    have rem : M % 437574398976 = 273554699338 := by
      have h : 112133921875*M+2 ≡ 0 [MOD 437574398976] := by
        change (112133921875*M+2)%437574398976 = 0%437574398976
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 112133921875*273554699338+2 ≡ 0 [MOD 437574398976] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 437574398976 112133921875 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1009205296875*M < 10^21 at total
    have lower : 273554699338 ≤ M := rem ▸ Nat.mod_le M 437574398976
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1009205296875*273554699338)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 560669609375*M+2 = 2187894398976*V := by
      change 2*(5046026484375*M)+36 = 39382099181568*V at he
      linarith only [he]
    have rem : M % 2187894398976 = 2000000344898 := by
      have h : 560669609375*M+2 ≡ 0 [MOD 2187894398976] := by
        change (560669609375*M+2)%2187894398976 = 0%2187894398976
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 560669609375*2000000344898+2 ≡ 0 [MOD 2187894398976] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2187894398976 560669609375 = 1)
        (Nat.ModEq.add_right_cancel' 2 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 5046026484375*M < 10^21 at total
    have lower : 2000000344898 ≤ M := rem ▸ Nat.mod_le M 2187894398976
    exact (not_lt_of_ge (by decide : 10^21 ≤ 5046026484375*2000000344898)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have en : n = 1614728475*((5^a*43^b*47^c*53^f*67^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
