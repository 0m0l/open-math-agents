import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private def seed : Finset ℕ := {1,3,7,9,17,19}
set_option maxHeartbeats 2000000 in
private lemma first : band seed 16 := by
  intro i lo hi
  change i+16 ≤ 56 at hi
  have top : i ≤ 40 := by omega
  interval_cases i
  · exact ⟨{7,9},by decide,by decide⟩
  · exact ⟨{17},by decide,by decide⟩
  · exact ⟨{1,17},by decide,by decide⟩
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{3,17},by decide,by decide⟩
  · exact ⟨{1,3,17},by decide,by decide⟩
  · exact ⟨{3,19},by decide,by decide⟩
  · exact ⟨{1,3,19},by decide,by decide⟩
  · exact ⟨{7,17},by decide,by decide⟩
  · exact ⟨{1,7,17},by decide,by decide⟩
  · exact ⟨{9,17},by decide,by decide⟩
  · exact ⟨{3,7,17},by decide,by decide⟩
  · exact ⟨{9,19},by decide,by decide⟩
  · exact ⟨{3,9,17},by decide,by decide⟩
  · exact ⟨{1,3,9,17},by decide,by decide⟩
  · exact ⟨{3,9,19},by decide,by decide⟩
  · exact ⟨{1,3,9,19},by decide,by decide⟩
  · exact ⟨{7,9,17},by decide,by decide⟩
  · exact ⟨{1,7,9,17},by decide,by decide⟩
  · exact ⟨{7,9,19},by decide,by decide⟩
  · exact ⟨{17,19},by decide,by decide⟩
  · exact ⟨{1,17,19},by decide,by decide⟩
  · exact ⟨{3,7,9,19},by decide,by decide⟩
  · exact ⟨{3,17,19},by decide,by decide⟩
  · exact ⟨{1,3,17,19},by decide,by decide⟩

private def start : Finset ℕ := insert 119 (insert 69 (insert 63 (insert 57 (insert 51 (insert 47 (insert 23 (insert 21 (seed))))))))
private lemma init : band start 16 := by
  refine add_band (d:=119) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=57) (by decide) ?_ (by decide)
  refine add_band (d:=51) (by decide) ?_ (by decide)
  refine add_band (d:=47) (by decide) ?_ (by decide)
  refine add_band (d:=23) (by decide) ?_ (by decide)
  refine add_band (d:=21) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 17, 19, 21, 23, 47, 51, 57, 63, 69, 119, 133, 141, 153, 161, 171, 207, 289, 323, 329, 357, 391, 399, 423, 437, 483, 799, 867, 893, 969, 987, 1071, 1081, 1173, 1197, 1311, 1449, 2023, 2261, 2397, 2601, 2679, 2737, 2907, 2961, 3059, 3243, 3519, 3933, 5491, 5593, 6069, 6251, 6647, 6783, 7191, 7429, 7567, 8037, 8211, 9177, 9729, 13583, 15181, 16473, 16779, 18207, 18377, 18753, 19941, 20349, 20539, 22287, 22701, 24633, 27531, 38437, 40749, 45543, 46529, 49419, 50337, 52003, 55131, 56259, 59823, 61617, 66861, 68103, 95081, 106267, 115311, 122247, 126293, 128639, 136629, 139587, 143773, 156009, 165393, 184851, 258077, 285243, 312409, 318801, 345933, 349163, 378879, 385917, 418761, 431319, 468027, 774231, 855729, 884051, 937227, 956403, 1047489, 1136637, 1157751, 1293957, 1806539, 2186863, 2322693, 2444141, 2652153, 2811681, 3142467, 5419617, 5935771, 6560589, 7332423, 7956459, 16258851, 17807313, 19681767, 21997269, 41550397, 53421939, 124651191]
set_option maxRecDepth 6000 in
private lemma cert : testChain 373953573 19 16 361667547 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f : ℕ) := 373953573*(7^a*19^b*23^c*47^f)
private def F (a b c f : ℕ) := geo 3 2*geo 7 (1+a)*geo 17 2*geo 19 (1+b)*geo 23 (1+c)*geo 47 (1+f)
private lemma sigD (a b c f : ℕ) : sig (D a b c f) = F a b c f := by
  rw [show D a b c f = 3^2*7^(1+a)*17^2*19^(1+b)*23^(1+c)*47^(1+f) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*7^(1+a)*17^2*19^(1+b)*23^(1+c)) (47^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 7 47).pow_left _⟩,(by decide : Nat.Coprime 17 47).pow_left _⟩,(by decide : Nat.Coprime 19 47).pow_left _⟩,(by decide : Nat.Coprime 23 47).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*7^(1+a)*17^2*19^(1+b)) (23^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 7 23).pow_left _⟩,(by decide : Nat.Coprime 17 23).pow_left _⟩,(by decide : Nat.Coprime 19 23).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*7^(1+a)*17^2) (19^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 19).pow_left _,(by decide : Nat.Coprime 7 19).pow_left _⟩,(by decide : Nat.Coprime 17 19).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*7^(1+a)) (17^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 17).pow_left _,(by decide : Nat.Coprime 7 17).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 17), pp (by decide : Nat.Prime 19), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 47)]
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

private def wheel : ℕ := 2184388827958183606469810778001988127598001347644753877628597514732473285653996655943128229044607914390526120724168070692914015911034911541522425303161947419103871515655013288351117524591190137770
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 472, 49 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 49 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 472^4)
    (cert : scan E 49 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 472 := by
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
private lemma scan0 : scan 6 49 34589518080 17575817931 wheel 2751669847 11529839360 0 5 = true := by decide +kernel

private def opts (a b c f E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 3 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 14) ∨ (a = 0 ∧ b = 0 ∧ c = 2 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 3 ∧ f = 0 ∧ E = 6) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 2 ∧ c = 1 ∧ f = 1 ∧ E = 14) ∨ (a = 0 ∧ b = 3 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 14) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ E = 6) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ E = 14)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f E : ℕ) : Decidable (opts a b c f E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 7, ∀ b : Fin 5, ∀ c : Fin 5, ∀ f : Fin 4, 
    D a b c f*5764801 < 10^21 →
    (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 2 → opts a b c f 2) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 5 → opts a b c f 5) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 6 → opts a b c f 6) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 14 → opts a b c f 14) ∧ (Nat.gcd (2*D a b c f) (F a b c f*2) ∣ 15 → opts a b c f 15) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 49 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 373953573*((7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (373953573*((7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (373953573*((7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 373953573*((7^a*19^b*23^c*47^f)*M) < 10^21 at total
  have hn : 373953573*M < 10^21 := (Nat.mul_le_mul_left 373953573
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*19^b*23^c*47^f))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 49 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 373953573 p0 := by
    rw [show 373953573 = 3^2*7^1*17^2*19^1*23^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 49 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 373953573 p1 := by
    rw [show 373953573 = 3^2*7^1*17^2*19^1*23^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 49 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 373953573 p2 := by
    rw [show 373953573 = 3^2*7^1*17^2*19^1*23^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 49 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 373953573 p3 := by
    rw [show 373953573 = 3^2*7^1*17^2*19^1*23^1*47^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 373953573 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 19035132 := by
    by_contra! h
    have top : 2401*19035133*19035133 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 19035133 ≤ p2^a2)) (by omega : 19035133 ≤ p3^a3))
    omega
  have mx : bounded 19035132 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 19035132) a0) (bound_pwr P1 (by omega : p1 ≤ 19035132) a1)) (bound_pwr P2 (by omega : p2 ≤ 19035132) a2))
  let U := (7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*19^b*23^c*47^f)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 19035132 (p3^a3) ∨ 19*p3^a3+32 ≤ 361667547*U := by
    right
    have us : 117649 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*19^b*23^c*47^f))
    have top : 117649*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 5764801 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f*5764801 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*19^b*23^c*47^f ≤ 463871 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 19^b)) (by positivity : 0 < 23^c)) (by positivity : 0 < 47^f))
    omega
  have hb : b < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 19) h)) (by positivity : 0 < 23^c)) (by positivity : 0 < 47^f))
    omega
  have hc : c < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 19^b)) (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 47^f))
    omega
  have hf : f < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 19^b)) (by positivity : 0 < 23^c)) (Nat.pow_le_pow_right (by decide : 0 < 47) h))
    omega
  have cross : Nat.Coprime (D a b c f) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 373953573)).pow_left a,(cp.of_dvd_left (by decide : 19 ∣ 373953573)).pow_left b⟩),(cp.of_dvd_left (by decide : 23 ∣ 373953573)).pow_left c⟩),(cp.of_dvd_left (by decide : 47 ∣ 373953573)).pow_left f⟩)⟩
  have rel : 373953573*((7^a*19^b*23^c*47^f)*M) = (53421939*(19^b*23^c*47^f)*M)*7^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (53421939*(19^b*23^c*47^f)*M) (7^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨(by decide : Nat.Coprime 19 7).pow_left _,(by decide : Nat.Coprime 23 7).pow_left _⟩,(by decide : Nat.Coprime 47 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 373953573)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 19035132) a) (bound_pwr (by decide : Nat.Prime 19) (by decide : 19 ≤ 19035132) b)) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 19035132) c)) (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 19035132) f)) mx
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
  have bound : a0+a1+a2+a3 ≤ 7 := by
    by_contra! h
    have low : 49^8 ≤ 49^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 49^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 49 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 49 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 49 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 49 ≤ p3) a3))
    omega
  have divM : 2 ∣ sig M := by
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
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
    by_cases h1 : a1 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
    by_cases h2 : a2 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3))))
    by_cases h3 : a3 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3))
    clear tw0 tw1 tw2 tw3
    omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 373953573] at he
  change 2*(D a b c f*M)+E = sig (D a b c f*M) at he
  rw [sig_mul cross,sigD] at he
  by_cases ne : ¬ (E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 14 ∨ E = 15)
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
  have eq : E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 14 ∨ E = 15 := not_not.mp ne
  exfalso
  obtain ⟨V,hV⟩ := divM
  have raw := he
  rw [hV,← mul_assoc (F a b c f)] at he
  have dv : Nat.gcd (2*D a b c f) (F a b c f*2) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v5,v6,v14,v15⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨f,hf⟩ lt
  have ok : opts a b c f E := by
    rcases eq with rfl|rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v5 dv
    · exact v6 dv
    · exact v14 dv
    · exact v15 dv
  clear * - a b c f E ok M total he raw V P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 5858605977*M+1 = 11529839360*V := by
      change 2*(17575817931*M)+6 = 69179036160*V at he
      linarith only [he]
    have rem : M % 11529839360 = 2751669847 := by
      have h : 5858605977*M+1 ≡ 0 [MOD 11529839360] := by
        change (5858605977*M+1)%11529839360 = 0%11529839360
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 5858605977*2751669847+1 ≡ 0 [MOD 11529839360] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 11529839360 5858605977 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 17575817931*M < 10^21 at total
    change 2*(17575817931*M)+6 = 34589518080*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 12941660603193*M+1 = 25469660353280*V := by
      change 2*(38824981809579*M)+6 = 152817962119680*V at he
      linarith only [he]
    have rem : M % 25469660353280 = 24215372230903 := by
      have h : 12941660603193*M+1 ≡ 0 [MOD 25469660353280] := by
        change (12941660603193*M+1)%25469660353280 = 0%25469660353280
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 12941660603193*24215372230903+1 ≡ 0 [MOD 25469660353280] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 25469660353280 12941660603193 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 38824981809579*M < 10^21 at total
    have lower : 24215372230903 ≤ M := rem ▸ Nat.mod_le M 25469660353280
    exact (not_lt_of_ge (by decide : 10^21 ≤ 38824981809579*24215372230903)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 57749116059*M+1 = 113857163680*V := by
      change 2*(404243812413*M)+14 = 1594000291520*V at he
      linarith only [he]
    have rem : M % 113857163680 = 15986472301 := by
      have h : 57749116059*M+1 ≡ 0 [MOD 113857163680] := by
        change (57749116059*M+1)%113857163680 = 0%113857163680
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 57749116059*15986472301+1 ≡ 0 [MOD 113857163680] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 113857163680 57749116059 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 404243812413*M < 10^21 at total
    have lower : 15986472301 ≤ M := rem ▸ Nat.mod_le M 113857163680
    exact (not_lt_of_ge (by decide : 10^21 ≤ 404243812413*15986472301)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 3099202561833*M+1 = 6110814860800*V := by
      change 2*(9297607685499*M)+6 = 36664889164800*V at he
      linarith only [he]
    have rem : M % 6110814860800 = 4558738038503 := by
      have h : 3099202561833*M+1 ≡ 0 [MOD 6110814860800] := by
        change (3099202561833*M+1)%6110814860800 = 0%6110814860800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3099202561833*4558738038503+1 ≡ 0 [MOD 6110814860800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6110814860800 3099202561833 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 9297607685499*M < 10^21 at total
    have lower : 4558738038503 ≤ M := rem ▸ Nat.mod_le M 6110814860800
    exact (not_lt_of_ge (by decide : 10^21 ≤ 9297607685499*4558738038503)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 1516631040897*M+1 = 2989084034560*V := by
      change 2*(4549893122691*M)+6 = 17934504207360*V at he
      linarith only [he]
    have rem : M % 2989084034560 = 2594405190527 := by
      have h : 1516631040897*M+1 ≡ 0 [MOD 2989084034560] := by
        change (1516631040897*M+1)%2989084034560 = 0%2989084034560
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 1516631040897*2594405190527+1 ≡ 0 [MOD 2989084034560] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2989084034560 1516631040897 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 4549893122691*M < 10^21 at total
    have lower : 2594405190527 ≤ M := rem ▸ Nat.mod_le M 2989084034560
    exact (not_lt_of_ge (by decide : 10^21 ≤ 4549893122691*2594405190527)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2114956757697*M+1 = 4173801848320*V := by
      change 2*(6344870273091*M)+6 = 25042811089920*V at he
      linarith only [he]
    have rem : M % 4173801848320 = 4055732417727 := by
      have h : 2114956757697*M+1 ≡ 0 [MOD 4173801848320] := by
        change (2114956757697*M+1)%4173801848320 = 0%4173801848320
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2114956757697*4055732417727+1 ≡ 0 [MOD 4173801848320] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4173801848320 2114956757697 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6344870273091*M < 10^21 at total
    have lower : 4055732417727 ≤ M := rem ▸ Nat.mod_le M 4173801848320
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6344870273091*4055732417727)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 20847430897299*M+1 = 41216293252160*V := by
      change 2*(145932016281093*M)+14 = 577028105530240*V at he
      linarith only [he]
    have rem : M % 41216293252160 = 1114645991461 := by
      have h : 20847430897299*M+1 ≡ 0 [MOD 41216293252160] := by
        change (20847430897299*M+1)%41216293252160 = 0%41216293252160
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 20847430897299*1114645991461+1 ≡ 0 [MOD 41216293252160] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 41216293252160 20847430897299 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 145932016281093*M < 10^21 at total
    have lower : 1114645991461 ≤ M := rem ▸ Nat.mod_le M 41216293252160
    exact (not_lt_of_ge (by decide : 10^21 ≤ 145932016281093*1114645991461)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 40184178396243*M+1 = 79302811610048*V := by
      change 2*(120552535188729*M)+6 = 475816869660288*V at he
      linarith only [he]
    have rem : M % 79302811610048 = 77711274859173 := by
      have h : 40184178396243*M+1 ≡ 0 [MOD 79302811610048] := by
        change (40184178396243*M+1)%79302811610048 = 0%79302811610048
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 40184178396243*77711274859173+1 ≡ 0 [MOD 79302811610048] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 79302811610048 40184178396243 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 120552535188729*M < 10^21 at total
    have lower : 77711274859173 ≤ M := rem ▸ Nat.mod_le M 79302811610048
    exact (not_lt_of_ge (by decide : 10^21 ≤ 120552535188729*77711274859173)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 287071692873*M+1 = 576491968000*V := by
      change 2*(861215078619*M)+6 = 3458951808000*V at he
      linarith only [he]
    have rem : M % 576491968000 = 402188717063 := by
      have h : 287071692873*M+1 ≡ 0 [MOD 576491968000] := by
        change (287071692873*M+1)%576491968000 = 0%576491968000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 287071692873*402188717063+1 ≡ 0 [MOD 576491968000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 576491968000 287071692873 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 861215078619*M < 10^21 at total
    have lower : 402188717063 ≤ M := rem ▸ Nat.mod_le M 576491968000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 861215078619*402188717063)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2829706686891*M+1 = 5692858184000*V := by
      change 2*(19807946808237*M)+14 = 79700014576000*V at he
      linarith only [he]
    have rem : M % 5692858184000 = 4419843097789 := by
      have h : 2829706686891*M+1 ≡ 0 [MOD 5692858184000] := by
        change (2829706686891*M+1)%5692858184000 = 0%5692858184000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2829706686891*4419843097789+1 ≡ 0 [MOD 5692858184000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5692858184000 2829706686891 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 19807946808237*M < 10^21 at total
    have lower : 4419843097789 ≤ M := rem ▸ Nat.mod_le M 5692858184000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 19807946808237*4419843097789)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2009501850111*M+1 = 4036885005920*V := by
      change 2*(6028505550333*M)+6 = 24221310035520*V at he
      linarith only [he]
    have rem : M % 4036885005920 = 2797233608929 := by
      have h : 2009501850111*M+1 ≡ 0 [MOD 4036885005920] := by
        change (2009501850111*M+1)%4036885005920 = 0%4036885005920
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2009501850111*2797233608929+1 ≡ 0 [MOD 4036885005920] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4036885005920 2009501850111 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 6028505550333*M < 10^21 at total
    have lower : 2797233608929 ≤ M := rem ▸ Nat.mod_le M 4036885005920
    exact (not_lt_of_ge (by decide : 10^21 ≤ 6028505550333*2797233608929)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 19807946808237*M+1 = 39864239433460*V := by
      change 2*(138655627657659*M)+14 = 558099352068440*V at he
      linarith only [he]
    have rem : M % 39864239433460 = 11860568924767 := by
      have h : 19807946808237*M+1 ≡ 0 [MOD 39864239433460] := by
        change (19807946808237*M+1)%39864239433460 = 0%39864239433460
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 19807946808237*11860568924767+1 ≡ 0 [MOD 39864239433460] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 39864239433460 19807946808237 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 138655627657659*M < 10^21 at total
    have lower : 11860568924767 ≤ M := rem ▸ Nat.mod_le M 39864239433460
    exact (not_lt_of_ge (by decide : 10^21 ≤ 138655627657659*11860568924767)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have eq2 : 2 = e2 := g2 rfl
  subst e2
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h5
  intro n hn hw hd
  have en : n = 373953573*((7^a*19^b*23^c*47^f)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
