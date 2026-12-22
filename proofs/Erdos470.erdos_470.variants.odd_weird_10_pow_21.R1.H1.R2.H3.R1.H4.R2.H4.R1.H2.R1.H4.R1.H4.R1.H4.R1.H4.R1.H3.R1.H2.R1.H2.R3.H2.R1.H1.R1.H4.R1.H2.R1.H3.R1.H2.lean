import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-
Formal verification by Astra 6.3 Medium. Fang proved the odd weird bound
(arXiv:2207.12906). The divisor sums cover a band beginning at 19.
The exceptional excesses force congruences for the product of the four
remaining prime powers. We use the divisibility of the local divisor sums
and the global size bound to eliminate those congruences.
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
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ (d ≤ 17 ∧ d+3 ≤ u ∧ L = 12) ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (base : 143 ≤ wt z) (init : K*v+2*L ≤ wt z)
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
      · by_cases enough : 8 ≤ v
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
    (base : 143 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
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
    (base : 143 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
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

private lemma concludeBand {B K L S M W A U P : ℕ}
    (rel : B*M = A*27) (cop : A.Coprime 27)
    (eq : M=U*P) (last : bounded W P ∨ K*P+2*L ≤ S*U)
    (mx : bounded W U) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (base : 143 ≤ wt b) (wi : K+2*L ≤ wt b)
    (cap : 26*B+27*L ≤ 27*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*27+E = sig (A*27) → hits b E)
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
  have he : 2*A*27+E = sig (A*27) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 27 = 40 by decide] at val
  have defA := sig_def np (by decide : 1 < 27) (show A*27 ∣ B*M by rw [rel]) defi
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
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

private def start : Finset ℕ := {1,3,7,9,13,21,23,27,29,39}
set_option maxHeartbeats 2000000 in
private lemma initial : band start 19 := by
  intro i lo hi
  change i+19 ≤ 172 at hi
  have top : i ≤ 153 := by omega
  interval_cases i
  · exact ⟨{3,7,9},by decide,by decide⟩
  · exact ⟨{7,13},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{9,13},by decide,by decide⟩
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{3,9,13},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{29},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,7,21},by decide,by decide⟩
  · exact ⟨{9,23},by decide,by decide⟩
  · exact ⟨{3,9,21},by decide,by decide⟩
  · exact ⟨{13,21},by decide,by decide⟩
  · exact ⟨{1,13,21},by decide,by decide⟩
  · exact ⟨{13,23},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{9,29},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{13,27},by decide,by decide⟩
  · exact ⟨{7,13,21},by decide,by decide⟩
  · exact ⟨{13,29},by decide,by decide⟩
  · exact ⟨{9,13,21},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{9,13,23},by decide,by decide⟩
  · exact ⟨{7,39},by decide,by decide⟩
  · exact ⟨{3,21,23},by decide,by decide⟩
  · exact ⟨{21,27},by decide,by decide⟩
  · exact ⟨{9,13,27},by decide,by decide⟩
  · exact ⟨{23,27},by decide,by decide⟩
  · exact ⟨{7,21,23},by decide,by decide⟩
  · exact ⟨{23,29},by decide,by decide⟩
  · exact ⟨{9,21,23},by decide,by decide⟩
  · exact ⟨{3,7,21,23},by decide,by decide⟩
  · exact ⟨{7,21,27},by decide,by decide⟩
  · exact ⟨{27,29},by decide,by decide⟩
  · exact ⟨{13,21,23},by decide,by decide⟩
  · exact ⟨{1,13,21,23},by decide,by decide⟩
  · exact ⟨{9,23,27},by decide,by decide⟩
  · exact ⟨{21,39},by decide,by decide⟩
  · exact ⟨{13,21,27},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{13,23,27},by decide,by decide⟩
  · exact ⟨{7,13,21,23},by decide,by decide⟩
  · exact ⟨{13,23,29},by decide,by decide⟩
  · exact ⟨{27,39},by decide,by decide⟩
  · exact ⟨{7,21,39},by decide,by decide⟩
  · exact ⟨{29,39},by decide,by decide⟩
  · exact ⟨{13,27,29},by decide,by decide⟩
  · exact ⟨{9,13,21,27},by decide,by decide⟩
  · exact ⟨{21,23,27},by decide,by decide⟩
  · exact ⟨{9,13,23,27},by decide,by decide⟩
  · exact ⟨{21,23,29},by decide,by decide⟩
  · exact ⟨{3,21,23,27},by decide,by decide⟩
  · exact ⟨{13,23,39},by decide,by decide⟩
  · exact ⟨{3,21,23,29},by decide,by decide⟩
  · exact ⟨{21,27,29},by decide,by decide⟩
  · exact ⟨{7,21,23,27},by decide,by decide⟩
  · exact ⟨{23,27,29},by decide,by decide⟩
  · exact ⟨{9,21,23,27},by decide,by decide⟩
  · exact ⟨{13,29,39},by decide,by decide⟩
  · exact ⟨{9,21,23,29},by decide,by decide⟩
  · exact ⟨{21,23,39},by decide,by decide⟩
  · exact ⟨{13,21,23,27},by decide,by decide⟩
  · exact ⟨{1,13,21,23,27},by decide,by decide⟩
  · exact ⟨{13,21,23,29},by decide,by decide⟩
  · exact ⟨{21,27,39},by decide,by decide⟩
  · exact ⟨{9,23,27,29},by decide,by decide⟩
  · exact ⟨{23,27,39},by decide,by decide⟩
  · exact ⟨{13,21,27,29},by decide,by decide⟩
  · exact ⟨{23,29,39},by decide,by decide⟩
  · exact ⟨{13,23,27,29},by decide,by decide⟩
  · exact ⟨{9,13,21,23,27},by decide,by decide⟩
  · exact ⟨{7,21,27,39},by decide,by decide⟩
  · exact ⟨{27,29,39},by decide,by decide⟩
  · exact ⟨{13,21,23,39},by decide,by decide⟩
  · exact ⟨{7,13,21,27,29},by decide,by decide⟩
  · exact ⟨{9,23,27,39},by decide,by decide⟩
  · exact ⟨{9,13,21,27,29},by decide,by decide⟩
  · exact ⟨{21,23,27,29},by decide,by decide⟩
  · exact ⟨{9,13,23,27,29},by decide,by decide⟩
  · exact ⟨{13,23,27,39},by decide,by decide⟩
  · exact ⟨{3,21,23,27,29},by decide,by decide⟩
  · exact ⟨{13,23,29,39},by decide,by decide⟩
  · exact ⟨{9,13,21,23,39},by decide,by decide⟩
  · exact ⟨{7,9,13,21,27,29},by decide,by decide⟩
  · exact ⟨{7,21,23,27,29},by decide,by decide⟩
  · exact ⟨{13,27,29,39},by decide,by decide⟩
  · exact ⟨{9,21,23,27,29},by decide,by decide⟩
  · exact ⟨{21,23,27,39},by decide,by decide⟩
  · exact ⟨{9,13,23,27,39},by decide,by decide⟩
  · exact ⟨{21,23,29,39},by decide,by decide⟩
  · exact ⟨{13,21,23,27,29},by decide,by decide⟩
  · exact ⟨{1,13,21,23,27,29},by decide,by decide⟩
  · exact ⟨{3,21,23,29,39},by decide,by decide⟩
  · exact ⟨{21,27,29,39},by decide,by decide⟩
  · exact ⟨{7,21,23,27,39},by decide,by decide⟩
  · exact ⟨{23,27,29,39},by decide,by decide⟩
  · exact ⟨{9,21,23,27,39},by decide,by decide⟩
  · exact ⟨{7,13,21,23,27,29},by decide,by decide⟩
  · exact ⟨{9,21,23,29,39},by decide,by decide⟩
  · exact ⟨{9,13,21,23,27,29},by decide,by decide⟩
  · exact ⟨{13,21,23,27,39},by decide,by decide⟩
  · exact ⟨{1,13,21,23,27,39},by decide,by decide⟩
  · exact ⟨{13,21,23,29,39},by decide,by decide⟩
  · exact ⟨{7,9,21,23,27,39},by decide,by decide⟩
  · exact ⟨{9,23,27,29,39},by decide,by decide⟩
  · exact ⟨{7,9,21,23,29,39},by decide,by decide⟩
  · exact ⟨{13,21,27,29,39},by decide,by decide⟩
  · exact ⟨{7,13,21,23,27,39},by decide,by decide⟩
  · exact ⟨{13,23,27,29,39},by decide,by decide⟩
  · exact ⟨{9,13,21,23,27,39},by decide,by decide⟩
  · exact ⟨{3,7,13,21,23,27,39},by decide,by decide⟩
  · exact ⟨{9,13,21,23,29,39},by decide,by decide⟩
  · exact ⟨{3,9,13,21,23,27,39},by decide,by decide⟩
  · exact ⟨{7,13,21,27,29,39},by decide,by decide⟩
  · exact ⟨{3,9,13,21,23,29,39},by decide,by decide⟩
  · exact ⟨{9,13,21,27,29,39},by decide,by decide⟩
  · exact ⟨{21,23,27,29,39},by decide,by decide⟩
  · exact ⟨{9,13,23,27,29,39},by decide,by decide⟩
  · exact ⟨{7,9,13,21,23,29,39},by decide,by decide⟩
  · exact ⟨{3,21,23,27,29,39},by decide,by decide⟩
  · exact ⟨{3,9,13,23,27,29,39},by decide,by decide⟩
  · exact ⟨{3,7,9,13,21,23,29,39},by decide,by decide⟩
  · exact ⟨{7,9,13,21,27,29,39},by decide,by decide⟩
  · exact ⟨{7,21,23,27,29,39},by decide,by decide⟩
  · exact ⟨{7,9,13,23,27,29,39},by decide,by decide⟩
  · exact ⟨{9,21,23,27,29,39},by decide,by decide⟩
  · exact ⟨{3,7,21,23,27,29,39},by decide,by decide⟩
  · exact ⟨{3,7,9,13,23,27,29,39},by decide,by decide⟩
  · exact ⟨{3,9,21,23,27,29,39},by decide,by decide⟩
  · exact ⟨{13,21,23,27,29,39},by decide,by decide⟩
  · exact ⟨{1,13,21,23,27,29,39},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 7, 9, 13, 21, 23, 27, 29, 39, 63, 69, 87, 91, 117, 161, 169, 189, 203, 207, 261, 273, 299, 351, 377, 483, 507, 609, 621, 667, 783, 819, 897, 1131, 1183, 1449, 1521, 1827, 2001, 2093, 2457, 2639, 2691, 3393, 3549, 3887, 4347, 4563, 4669, 4901, 5481, 6003, 6279, 7917, 8073, 8671, 10179, 10647, 11661, 14007, 14703, 18009, 18837, 23751, 26013, 27209, 31941, 34307, 34983, 42021, 44109, 56511, 60697, 71253, 78039, 81627, 102921, 104949, 112723, 126063, 132327, 182091, 234117, 244881, 308763, 338169, 546273, 734643, 789061, 926289, 1014507, 1638819, 2367183, 3043521, 7101549]
set_option maxRecDepth 6000 in
private lemma verified : testChain 21304647 38 19 20858553 0 0 divisorsList := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c : ℕ) := 21304647*(7^a*23^b*29^c)
private def F (a b c : ℕ) := 40*geo 7 (1+a)*183*geo 23 (1+b)*geo 29 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^3*7^(1+a)*13^2*23^(1+b)*29^(1+c) by unfold D; rw [pow_add,pow_add,pow_add]; ring]
  have cp4 : Nat.Coprime (3^3*7^(1+a)*13^2*23^(1+b)) (29^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 29).pow_left _,(by decide : Nat.Coprime 7 29).pow_left _⟩,(by decide : Nat.Coprime 13 29).pow_left _⟩,(by decide : Nat.Coprime 23 29).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^3*7^(1+a)*13^2) (23^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 7 23).pow_left _⟩,(by decide : Nat.Coprime 13 23).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^3*7^(1+a)) (13^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 13).pow_left _,(by decide : Nat.Coprime 7 13).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^3) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 13), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 29)]
  rfl

private def choices (a b c E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 3 ∧ E = 18) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 3 ∧ E = 18) ∨ (a = 2 ∧ b = 3 ∧ c = 0 ∧ E = 18)
private instance (a b c E : ℕ) : Decidable (choices a b c E) := by unfold choices; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable : ∀ a : Fin 8, ∀ b : Fin 5, ∀ c : Fin 5, ∀ E : Fin 19,
    (E.val = 6 ∨ E.val = 18) → D a b c*15752961 < 10^21 →
    Nat.gcd (2*D a b c) (F a b c) ∣ E.val → choices a b c E := by
  decide +kernel

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 63 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (bound : a0+a1+a2+a3 ≤ 7) :
    2 ∣ sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3) := by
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
  · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
  by_cases h1 : a1 = 1
  · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
  by_cases h2 : a2 = 1
  · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3))))
  by_cases h3 : a3 = 1
  · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3))
  clear tw0 tw1 tw2 tw3
  omega

set_option maxHeartbeats 3500000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 63 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 21304647*((7^a*23^b*29^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (21304647*((7^a*23^b*29^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (21304647*((7^a*23^b*29^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 21304647*((7^a*23^b*29^c)*M) < 10^21 at total
  have hn : 21304647*M < 10^21 := (Nat.mul_le_mul_left 21304647
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*23^b*29^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 63 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 21304647 p0 := by
    rw [show 21304647 = 3^3*7^1*13^2*23^1*29^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 63 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 21304647 p1 := by
    rw [show 21304647 = 3^3*7^1*13^2*23^1*29^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 63 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 21304647 p2 := by
    rw [show 21304647 = 3^3*7^1*13^2*23^1*29^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 63 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 21304647 p3 := by
    rw [show 21304647 = 3^3*7^1*13^2*23^1*29^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 21304647 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have mlow : 15752961 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*15752961 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*23^b*29^c ≤ 2979637 := by unfold D at lt; omega
  have ha : a < 8 := by
    by_contra! hh
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) hh) (by positivity : 0 < 23^b)) (by positivity : 0 < 29^c))
    omega
  have hb : b < 5 := by
    by_contra! hh
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 23) hh)) (by positivity : 0 < 29^c))
    omega
  have hc : c < 5 := by
    by_contra! hh
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 23^b)) (Nat.pow_le_pow_right (by decide : 0 < 29) hh))
    omega
  have max2 : p2 ≤ 548908 := by
    by_contra! h
    have top : 3969*548909*548909 ≤ M := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 548909 ≤ p2^a2))
      (by omega : 548909 ≤ p3^a3)
    omega
  have mx : bounded 548908 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 548908) a0) (bound_pwr P1 (by omega : p1 ≤ 548908) a1)) (bound_pwr P2 (by omega : p2 ≤ 548908) a2))
  let U := (7^a*23^b*29^c)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*23^b*29^c)*M = U*p3^a3 := by unfold M U; simp only [mul_assoc]
  have last : bounded 548908 (p3^a3) ∨ 38*p3^a3+38 ≤ 20858553*U := by
    right
    have us : 250047 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*23^b*29^c))
    have top : 250047*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨(cp.of_dvd_left (by decide : 7 ∣ 21304647)).pow_left a,(cp.of_dvd_left (by decide : 23 ∣ 21304647)).pow_left b⟩,
      (cp.of_dvd_left (by decide : 29 ∣ 21304647)).pow_left c⟩⟩
  have rel : 21304647*((7^a*23^b*29^c)*M) = 789061*((7^a*23^b*29^c)*M)*27 := by ring
  have cop : Nat.Coprime (789061*((7^a*23^b*29^c)*M)) 27 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 7 27).pow_left _,(by decide : Nat.Coprime 23 27).pow_left _⟩,
      (by decide : Nat.Coprime 29 27).pow_left _⟩,(cp.of_dvd_left (by decide : 27 ∣ 21304647)).symm⟩⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 548908) a) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 548908) b)) (bound_pwr (by decide : Nat.Prime 29) (by decide : 29 ≤ 548908) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 63 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 7 := by
    by_contra! h
    have low : 63^8 ≤ 63^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 63^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 63 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 63 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 63 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 63 ≤ p3) a3))
    omega
  have divM : 2 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop cut last mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 21304647] at he
  change 2*(D a b c*M)+E = sig (D a b c*M) at he
  rw [sig_mul cross,sigD,← mul_assoc] at he
  have ev : 6 ∣ E := by
    have left : 6 ∣ 2*D a b c*M := by
      apply dvd_mul_of_dvd_left
      unfold D
      rw [← mul_assoc 2 21304647]
      exact dvd_mul_of_dvd_left (by decide : 6 ∣ 2*21304647) _
    have sum6 : 6 ∣ 2*D a b c*M+E := by
      rw [he]
      unfold F
      rw [mul_right_comm 40 _ 183]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
    exact (Nat.dvd_add_iff_right left).mpr sum6
  by_cases ne : E = 12
  · subst E; exact ⟨{3,9},by decide,by decide⟩
  exfalso
  have eq : E = 6 ∨ E = 18 := by omega
  have dv : Nat.gcd (2*D a b c) (F a b c) ∣ E := by
    have left : Nat.gcd (2*D a b c) (F a b c) ∣ 2*D a b c*M :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have all : Nat.gcd (2*D a b c) (F a b c) ∣ 2*D a b c*M+E := by
      rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_iff_right left).mpr all
  have choice : choices a b c E := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨E,lo⟩ eq lt dv
  clear dv
  rw [← mul_assoc] at total
  change D a b c*M < 10^21 at total
  unfold choices at choice
  rcases choice with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · rw [show D 0 0 3 = 519599035683 by decide] at total he
    rw [show F 0 0 3 = 1029542423040 by decide] at he
    have rem : M % 114393602560 = 98784420637 := by
      have h : 57733226187*M+1 ≡ 0 [MOD 114393602560] := by
        change (57733226187*M+1)%114393602560 = 0%114393602560
        obtain ⟨k,hk⟩ := divM
        have e : 57733226187*M+1 = 114393602560*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 57733226187*98784420637+1 ≡ 0 [MOD 114393602560] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 114393602560 57733226187 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 98784420637 ≤ M := rem ▸ Nat.mod_le M 114393602560
    exact (not_lt_of_ge (by decide : 10^21 ≤ 519599035683*98784420637)) ((Nat.mul_le_mul_left 519599035683 ge).trans_lt total)
  · rw [show D 0 3 0 = 259213640049 by decide] at total he
    rw [show F 0 3 0 = 513971164800 by decide] at he
    have rem : M % 57107907200 = 29467741159 := by
      have h : 28801515561*M+1 ≡ 0 [MOD 57107907200] := by
        change (28801515561*M+1)%57107907200 = 0%57107907200
        obtain ⟨k,hk⟩ := divM
        have e : 28801515561*M+1 = 57107907200*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 28801515561*29467741159+1 ≡ 0 [MOD 57107907200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 57107907200 28801515561 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 29467741159 ≤ M := rem ▸ Nat.mod_le M 57107907200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 259213640049*29467741159)) ((Nat.mul_le_mul_left 259213640049 ge).trans_lt total)
  · rw [show D 2 0 3 = 25460352748467 by decide] at total he
    rw [show F 2 0 3 = 51477121152000 by decide] at he
    have rem : M % 5719680128000 = 4855573145773 := by
      have h : 2828928083163*M+1 ≡ 0 [MOD 5719680128000] := by
        change (2828928083163*M+1)%5719680128000 = 0%5719680128000
        obtain ⟨k,hk⟩ := divM
        have e : 2828928083163*M+1 = 5719680128000*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2828928083163*4855573145773+1 ≡ 0 [MOD 5719680128000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5719680128000 2828928083163 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 4855573145773 ≤ M := rem ▸ Nat.mod_le M 5719680128000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 25460352748467*4855573145773)) ((Nat.mul_le_mul_left 25460352748467 ge).trans_lt total)
  · rw [show D 2 3 0 = 12701468362401 by decide] at total he
    rw [show F 2 3 0 = 25698558240000 by decide] at he
    have rem : M % 2855395360000 = 168428701591 := by
      have h : 1411274262489*M+1 ≡ 0 [MOD 2855395360000] := by
        change (1411274262489*M+1)%2855395360000 = 0%2855395360000
        obtain ⟨k,hk⟩ := divM
        have e : 1411274262489*M+1 = 2855395360000*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1411274262489*168428701591+1 ≡ 0 [MOD 2855395360000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2855395360000 1411274262489 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 168428701591 ≤ M := rem ▸ Nat.mod_le M 2855395360000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 12701468362401*168428701591)) ((Nat.mul_le_mul_left 12701468362401 ge).trans_lt total)
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have eq2 : 2 = e2 := g2 rfl
  subst e2
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 21304647*((7^a*23^b*29^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
