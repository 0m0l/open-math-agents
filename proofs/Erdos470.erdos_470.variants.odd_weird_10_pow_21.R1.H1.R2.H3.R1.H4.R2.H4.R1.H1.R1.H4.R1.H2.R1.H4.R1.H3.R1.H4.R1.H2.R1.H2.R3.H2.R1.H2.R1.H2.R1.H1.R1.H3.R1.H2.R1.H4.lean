import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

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

private def seed : Finset ℕ := {1,3,5,9,15,25,27,41,43}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 23 := by
  intro i lo hi
  change i+23 ≤ 169 at hi
  have top : i ≤ 146 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{3,25},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{5,27},by decide,by decide⟩
  · exact ⟨{3,5,25},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{3,9,25},by decide,by decide⟩
  · exact ⟨{1,3,9,25},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{15,27},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{3,41},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{5,41},by decide,by decide⟩
  · exact ⟨{5,15,27},by decide,by decide⟩
  · exact ⟨{5,43},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{9,41},by decide,by decide⟩
  · exact ⟨{9,15,27},by decide,by decide⟩
  · exact ⟨{25,27},by decide,by decide⟩
  · exact ⟨{1,25,27},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,25,27},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{5,25,27},by decide,by decide⟩
  · exact ⟨{15,43},by decide,by decide⟩
  · exact ⟨{3,15,41},by decide,by decide⟩
  · exact ⟨{3,5,25,27},by decide,by decide⟩
  · exact ⟨{9,25,27},by decide,by decide⟩
  · exact ⟨{1,9,25,27},by decide,by decide⟩
  · exact ⟨{5,15,43},by decide,by decide⟩
  · exact ⟨{3,9,25,27},by decide,by decide⟩
  · exact ⟨{9,15,41},by decide,by decide⟩
  · exact ⟨{25,41},by decide,by decide⟩
  · exact ⟨{15,25,27},by decide,by decide⟩
  · exact ⟨{27,41},by decide,by decide⟩
  · exact ⟨{3,25,41},by decide,by decide⟩
  · exact ⟨{27,43},by decide,by decide⟩
  · exact ⟨{5,25,41},by decide,by decide⟩
  · exact ⟨{5,15,25,27},by decide,by decide⟩
  · exact ⟨{5,27,41},by decide,by decide⟩
  · exact ⟨{3,5,25,41},by decide,by decide⟩
  · exact ⟨{9,25,41},by decide,by decide⟩
  · exact ⟨{9,15,25,27},by decide,by decide⟩
  · exact ⟨{9,27,41},by decide,by decide⟩
  · exact ⟨{3,9,25,41},by decide,by decide⟩
  · exact ⟨{9,27,43},by decide,by decide⟩
  · exact ⟨{5,9,25,41},by decide,by decide⟩
  · exact ⟨{15,25,41},by decide,by decide⟩
  · exact ⟨{1,15,25,41},by decide,by decide⟩
  · exact ⟨{15,27,41},by decide,by decide⟩
  · exact ⟨{41,43},by decide,by decide⟩
  · exact ⟨{15,27,43},by decide,by decide⟩
  · exact ⟨{5,15,25,41},by decide,by decide⟩
  · exact ⟨{3,41,43},by decide,by decide⟩
  · exact ⟨{5,15,27,41},by decide,by decide⟩
  · exact ⟨{5,41,43},by decide,by decide⟩
  · exact ⟨{9,15,25,41},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41},by decide,by decide⟩
  · exact ⟨{9,15,27,41},by decide,by decide⟩
  · exact ⟨{25,27,41},by decide,by decide⟩
  · exact ⟨{1,25,27,41},by decide,by decide⟩
  · exact ⟨{25,27,43},by decide,by decide⟩
  · exact ⟨{3,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41},by decide,by decide⟩
  · exact ⟨{5,25,27,41},by decide,by decide⟩
  · exact ⟨{15,41,43},by decide,by decide⟩
  · exact ⟨{5,25,27,43},by decide,by decide⟩
  · exact ⟨{3,5,25,27,41},by decide,by decide⟩
  · exact ⟨{9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41},by decide,by decide⟩
  · exact ⟨{9,25,27,43},by decide,by decide⟩
  · exact ⟨{3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{1,3,9,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,27,41},by decide,by decide⟩
  · exact ⟨{15,25,27,41},by decide,by decide⟩
  · exact ⟨{25,41,43},by decide,by decide⟩
  · exact ⟨{15,25,27,43},by decide,by decide⟩
  · exact ⟨{27,41,43},by decide,by decide⟩
  · exact ⟨{3,25,41,43},by decide,by decide⟩
  · exact ⟨{5,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,25,41,43},by decide,by decide⟩
  · exact ⟨{5,15,25,27,43},by decide,by decide⟩
  · exact ⟨{5,27,41,43},by decide,by decide⟩
  · exact ⟨{9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{9,25,41,43},by decide,by decide⟩
  · exact ⟨{9,15,25,27,43},by decide,by decide⟩
  · exact ⟨{9,27,41,43},by decide,by decide⟩
  · exact ⟨{3,9,25,41,43},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,41},by decide,by decide⟩
  · exact ⟨{5,9,25,41,43},by decide,by decide⟩
  · exact ⟨{15,25,41,43},by decide,by decide⟩
  · exact ⟨{1,15,25,41,43},by decide,by decide⟩
  · exact ⟨{15,27,41,43},by decide,by decide⟩
  · exact ⟨{3,15,25,41,43},by decide,by decide⟩
  · exact ⟨{1,3,15,25,41,43},by decide,by decide⟩
  · exact ⟨{5,15,25,41,43},by decide,by decide⟩
  · exact ⟨{1,5,15,25,41,43},by decide,by decide⟩
  · exact ⟨{5,15,27,41,43},by decide,by decide⟩
  · exact ⟨{3,5,15,25,41,43},by decide,by decide⟩
  · exact ⟨{9,15,25,41,43},by decide,by decide⟩
  · exact ⟨{1,9,15,25,41,43},by decide,by decide⟩
  · exact ⟨{9,15,27,41,43},by decide,by decide⟩
  · exact ⟨{25,27,41,43},by decide,by decide⟩
  · exact ⟨{1,25,27,41,43},by decide,by decide⟩
  · exact ⟨{5,9,15,25,41,43},by decide,by decide⟩
  · exact ⟨{3,25,27,41,43},by decide,by decide⟩
  · exact ⟨{5,9,15,27,41,43},by decide,by decide⟩
  · exact ⟨{5,25,27,41,43},by decide,by decide⟩
  · exact ⟨{1,5,25,27,41,43},by decide,by decide⟩
  · exact ⟨{3,5,9,15,27,41,43},by decide,by decide⟩
  · exact ⟨{3,5,25,27,41,43},by decide,by decide⟩
  · exact ⟨{9,25,27,41,43},by decide,by decide⟩
  · exact ⟨{1,9,25,27,41,43},by decide,by decide⟩

private def start : Finset ℕ := insert 123 (insert 81 (insert 75 (insert 45 (seed))))
private lemma init : band start 23 := by
  refine add_band (d:=123) (by decide) ?_ (by decide)
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=45) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 5, 9, 15, 25, 27, 41, 43, 45, 75, 81, 123, 129, 135, 205, 215, 225, 243, 369, 387, 405, 615, 645, 675, 1025, 1075, 1107, 1161, 1215, 1763, 1845, 1935, 2025, 3075, 3225, 3321, 3483, 5289, 5535, 5805, 6075, 8815, 9225, 9675, 9963, 10449, 15867, 16605, 17415, 26445, 27675, 29025, 44075, 47601, 49815, 52245, 79335, 83025, 87075, 132225, 142803, 238005, 249075, 261225, 396675, 428409, 714015, 1190025, 2142045, 3570075]
set_option maxRecDepth 6000 in
private lemma cert : testChain 10710225 41 23 10142607 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c : ℕ) := 10710225*(5^a*41^b*43^c)
private def F (a b c : ℕ) := geo 3 5*geo 5 (2+a)*geo 41 (1+b)*geo 43 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^5*5^(2+a)*41^(1+b)*43^(1+c) by unfold D; simp only [pow_add]; ring]
  have cp3 : Nat.Coprime (3^5*5^(2+a)*41^(1+b)) (43^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 43).pow_left _,(by decide : Nat.Coprime 5 43).pow_left _⟩,(by decide : Nat.Coprime 41 43).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^5*5^(2+a)) (41^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 41).pow_left _,(by decide : Nat.Coprime 5 41).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^5) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 41), pp (by decide : Nat.Prime 43)]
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

private def wheel : ℕ := 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 298, 99 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 99 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^5 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 298^5)
    (cert : scan E 99 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 298 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 5
    omega
  have g : 99 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 2 99 855462608 439119225 wheel 432408887 3421850432 0 666 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan1 : scan 22 99 855462608 439119225 wheel 1334647325 3421850432 0 666 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan2 : scan 2 99 21552138608 10977980625 wheel 19683001935 86208554432 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan3 : scan 22 99 21552138608 10977980625 wheel 44095912421 86208554432 0 1 = true := by decide +kernel

private def opts (a b c E : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 0 ∧ E = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ E = 22) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ E = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ E = 22)
private instance (a b c E : ℕ) : Decidable (opts a b c E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 6, ∀ b : Fin 3, ∀ c : Fin 3, 
    D a b c*9509900499 < 10^21 →
    (Nat.gcd (2*D a b c) (F a b c*8) ∣ 2 → opts a b c 2) ∧ (Nat.gcd (2*D a b c) (F a b c*8) ∣ 7 → opts a b c 7) ∧ (Nat.gcd (2*D a b c) (F a b c*8) ∣ 11 → opts a b c 11) ∧ (Nat.gcd (2*D a b c) (F a b c*8) ∣ 22 → opts a b c 22) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 : ℕ}
    (l0 : 99 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3) (l4 : p3+2 ≤ p4)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3) (u4 : 0 < a4)
    (total : 10710225*((5^a*41^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)) < 10^21) (hw : (10710225*((5^a*41^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4))).Weird)
    (hd : ∀ d ∈ (10710225*((5^a*41^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3*p4^a4
  change 10710225*((5^a*41^b*43^c)*M) < 10^21 at total
  have hn : 10710225*M < 10^21 := (Nat.mul_le_mul_left 10710225
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*41^b*43^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 99 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 10710225 p0 := by
    rw [show 10710225 = 3^5*5^2*41^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 99 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 10710225 p1 := by
    rw [show 10710225 = 3^5*5^2*41^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 99 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 10710225 p2 := by
    rw [show 10710225 = 3^5*5^2*41^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 99 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 10710225 p3 := by
    rw [show 10710225 = 3^5*5^2*41^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)).pow_left 1⟩
  have po4 := Nat.le_self_pow u4.ne' p4
  have low4 : 99 ≤ p4^a4 := by omega
  have c4 : Nat.Coprime 10710225 p4 := by
    rw [show 10710225 = 3^5*5^2*41^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P4).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 5) P4).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 41) P4).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P4).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 10710225 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩,c4.pow_right _⟩
  have maxP : p3 ≤ 247379 := by
    by_contra! h
    have top : 970299*247380*247380 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) (by omega : 247380 ≤ p3^a3)) (by omega : 247380 ≤ p4^a4))
    omega
  have mx : bounded 247379 (p0^a0*p1^a1*p2^a2*p3^a3) := (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 247379) a0) (bound_pwr P1 (by omega : p1 ≤ 247379) a1)) (bound_pwr P2 (by omega : p2 ≤ 247379) a2)) (bound_pwr P3 (by omega : p3 ≤ 247379) a3))
  let U := (5^a*41^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3)
  have cut : (5^a*41^b*43^c)*M = U*p4^a4 := by unfold U M; simp only [mul_assoc]
  have last : bounded 247379 (p4^a4) ∨ 41*p4^a4+46 ≤ 10142607*U := by
    right
    have us : 96059601 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*41^b*43^c))
    have top : 96059601*p4^a4 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) le_rfl
    omega
  have mlow : 9509900499 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) low4)
  have lt : D a b c*9509900499 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*41^b*43^c ≤ 9818 := by unfold D at lt; omega
  have ha : a < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 41^b)) (by positivity : 0 < 43^c))
    omega
  have hb : b < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (Nat.pow_le_pow_right (by decide : 0 < 41) h)) (by positivity : 0 < 43^c))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a) (by positivity : 0 < 41^b)) (Nat.pow_le_pow_right (by decide : 0 < 43) h))
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 5 ∣ 10710225)).pow_left a,(cp.of_dvd_left (by decide : 41 ∣ 10710225)).pow_left b⟩),(cp.of_dvd_left (by decide : 43 ∣ 10710225)).pow_left c⟩)⟩
  have rel : 10710225*((5^a*41^b*43^c)*M) = (428409*(41^b*43^c)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (428409*(41^b*43^c)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 41 5).pow_left _,(by decide : Nat.Coprime 43 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 10710225)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5) (by decide : 5 ≤ 247379) a) (bound_pwr (by decide : Nat.Prime 41) (by decide : 41 ≤ 247379) b)) (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 247379) c)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _) _)
  have cap : p0^5 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3)) (by omega : p0 ≤ p4^a4))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 99 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with (((h|h)|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P4).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3+a4 ≤ 7 := by
    by_contra! h
    have low : 99^8 ≤ 99^(a0+a1+a2+a3+a4) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add,pow_add] at low
    have big : 99^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 99 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 99 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 99 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 99 ≤ p3) a3)) (Nat.pow_le_pow_left (by omega : 99 ≤ p4) a4))
    omega
  have divM : 8 ∣ sig M := by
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
      · by_cases h2 : a2 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3)))) (one_dvd (sig (p4^a4))))
        by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3)) (one_dvd (sig (p4^a4))))
        by_cases h4 : a4 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3)))) (tw4 h4))
        clear tw0 tw1 tw2 tw3 tw4
        omega
      by_cases h2 : a2 = 1
      · by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3)) (one_dvd (sig (p4^a4))))
        by_cases h4 : a4 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3)))) (tw4 h4))
        clear tw0 tw1 tw2 tw3 tw4
        omega
      by_cases h3 : a3 = 1
      · by_cases h4 : a4 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3)) (tw4 h4))
        clear tw0 tw1 tw2 tw3 tw4
        omega
      clear tw0 tw1 tw2 tw3 tw4
      omega
    by_cases h1 : a1 = 1
    · by_cases h2 : a2 = 1
      · by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (tw3 h3)) (one_dvd (sig (p4^a4))))
        by_cases h4 : a4 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3)))) (tw4 h4))
        clear tw0 tw1 tw2 tw3 tw4
        omega
      by_cases h3 : a3 = 1
      · by_cases h4 : a4 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3)) (tw4 h4))
        clear tw0 tw1 tw2 tw3 tw4
        omega
      clear tw0 tw1 tw2 tw3 tw4
      omega
    by_cases h2 : a2 = 1
    · by_cases h3 : a3 = 1
      · by_cases h4 : a4 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3)) (tw4 h4))
        clear tw0 tw1 tw2 tw3 tw4
        omega
      clear tw0 tw1 tw2 tw3 tw4
      omega
    clear tw0 tw1 tw2 tw3 tw4
    omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 10710225] at he
  change 2*(D a b c*M)+E = sig (D a b c*M) at he
  rw [sig_mul cross,sigD] at he
  by_cases ne : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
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
  have eq : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 := not_not.mp ne
  exfalso
  obtain ⟨V,hV⟩ := divM
  have raw := he
  rw [hV,← mul_assoc (F a b c)] at he
  have dv : Nat.gcd (2*D a b c) (F a b c*8) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v7,v11,v22⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ lt
  have ok : opts a b c E := by
    rcases eq with rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v7 dv
    · exact v11 dv
    · exact v22 dv
  clear * - a b c E ok M total he raw V P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have eq : 439119225*M+1 = 3421850432*V := by
      change 2*(439119225*M)+2 = 6843700864*V at he
      linarith only [he]
    have rem : M % 3421850432 = 432408887 := by
      have h : 439119225*M+1 ≡ 0 [MOD 3421850432] := by
        change (439119225*M+1)%3421850432 = 0%3421850432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 439119225*432408887+1 ≡ 0 [MOD 3421850432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3421850432 439119225 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 439119225*M < 10^21 at total
    change 2*(439119225*M)+2 = 855462608*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 439119225*M+11 = 3421850432*V := by
      change 2*(439119225*M)+22 = 6843700864*V at he
      linarith only [he]
    have rem : M % 3421850432 = 1334647325 := by
      have h : 439119225*M+11 ≡ 0 [MOD 3421850432] := by
        change (439119225*M+11)%3421850432 = 0%3421850432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 439119225*1334647325+11 ≡ 0 [MOD 3421850432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3421850432 439119225 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 439119225*M < 10^21 at total
    change 2*(439119225*M)+22 = 855462608*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan1
  · have eq : 10977980625*M+1 = 86208554432*V := by
      change 2*(10977980625*M)+2 = 172417108864*V at he
      linarith only [he]
    have rem : M % 86208554432 = 19683001935 := by
      have h : 10977980625*M+1 ≡ 0 [MOD 86208554432] := by
        change (10977980625*M+1)%86208554432 = 0%86208554432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 10977980625*19683001935+1 ≡ 0 [MOD 86208554432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 86208554432 10977980625 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10977980625*M < 10^21 at total
    change 2*(10977980625*M)+2 = 21552138608*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan2
  · have eq : 10977980625*M+11 = 86208554432*V := by
      change 2*(10977980625*M)+22 = 172417108864*V at he
      linarith only [he]
    have rem : M % 86208554432 = 44095912421 := by
      have h : 10977980625*M+11 ≡ 0 [MOD 86208554432] := by
        change (10977980625*M+11)%86208554432 = 0%86208554432
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 10977980625*44095912421+11 ≡ 0 [MOD 86208554432] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 86208554432 10977980625 = 1)
        (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 10977980625*M < 10^21 at total
    change 2*(10977980625*M)+22 = 21552138608*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have eq0 : 5 = e0 := g0 rfl
  subst e0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  intro n hn hw hd
  have en : n = 10710225*((5^a*41^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 l4 P0 P1 P2 P3 P4 u0 u1 u2 u3 u4 hn hw hd
