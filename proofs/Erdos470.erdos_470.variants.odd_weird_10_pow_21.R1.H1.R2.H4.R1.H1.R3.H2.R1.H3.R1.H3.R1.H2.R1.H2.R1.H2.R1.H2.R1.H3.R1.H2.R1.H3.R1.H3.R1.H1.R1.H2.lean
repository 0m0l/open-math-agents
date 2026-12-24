import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1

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

private def start : Finset ℕ := insert 87 (insert 69 (insert 63 (insert 57 (insert 49 (insert 31 (insert 29 (insert 23 (seed))))))))
private lemma init : band start 19 := by
  refine add_band (d:=87) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=57) (by decide) ?_ (by decide)
  refine add_band (d:=49) (by decide) ?_ (by decide)
  refine add_band (d:=31) (by decide) ?_ (by decide)
  refine add_band (d:=29) (by decide) ?_ (by decide)
  refine add_band (d:=23) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 19, 21, 23, 29, 31, 49, 57, 63, 69, 87, 93, 133, 147, 161, 171, 203, 207, 217, 261, 279, 399, 437, 441, 483, 551, 589, 609, 651, 667, 713, 899, 931, 1127, 1197, 1311, 1421, 1449, 1519, 1653, 1767, 1827, 1953, 2001, 2139, 2697, 2793, 3059, 3381, 3857, 3933, 4123, 4263, 4557, 4669, 4959, 4991, 5301, 6003, 6293, 6417, 8091, 8379, 9177, 10143, 11571, 12369, 12673, 12789, 13547, 13671, 14007, 14973, 17081, 18879, 20677, 21413, 26999, 27531, 28861, 32683, 34713, 34937, 37107, 38019, 40641, 42021, 44051, 44919, 51243, 56637, 62031, 64239, 80997, 86583, 88711, 94829, 98049, 104811, 114057, 119567, 121923, 132153, 144739, 153729, 186093, 192717, 242991, 259749, 266133, 284487, 294147, 314433, 358701, 392863, 396459, 434217, 620977, 663803, 798399, 836969, 853461, 1013173, 1076103, 1178589, 1302651, 1862931, 1991409, 2510907, 2750041, 3039519, 3535767, 5588793, 5974227, 7532721, 8250123, 9118557, 19250287, 24750369, 57750861]
set_option maxRecDepth 6000 in
private lemma cert : testChain 173252583 23 19 168200217 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 173252583*(7^a*19^b*23^c*29^f*31^u)
private def F (a b c f u : ℕ) := geo 3 2*geo 7 (2+a)*geo 19 (1+b)*geo 23 (1+c)*geo 29 (1+f)*geo 31 (1+u)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^2*7^(2+a)*19^(1+b)*23^(1+c)*29^(1+f)*31^(1+u) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^2*7^(2+a)*19^(1+b)*23^(1+c)*29^(1+f)) (31^(1+u)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 31).pow_left _,(by decide : Nat.Coprime 7 31).pow_left _⟩,(by decide : Nat.Coprime 19 31).pow_left _⟩,(by decide : Nat.Coprime 23 31).pow_left _⟩,(by decide : Nat.Coprime 29 31).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^2*7^(2+a)*19^(1+b)*23^(1+c)) (29^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 29).pow_left _,(by decide : Nat.Coprime 7 29).pow_left _⟩,(by decide : Nat.Coprime 19 29).pow_left _⟩,(by decide : Nat.Coprime 23 29).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*7^(2+a)*19^(1+b)) (23^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 7 23).pow_left _⟩,(by decide : Nat.Coprime 19 23).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*7^(2+a)) (19^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 19).pow_left _,(by decide : Nat.Coprime 7 19).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (7^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 19), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 29), pp (by decide : Nat.Prime 31)]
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

private def wheel : ℕ := 177357498179798513502337418209913892232120179466939033328017647597065186806246186349099342955355942691714279527129690179895917491029468213181036241439526563110149992883977188020168531457887637577356360029647486584437689514678396163609249392936378056914608761526476100145917444942995744269446403989276619439859872876684861667648387469409403855614341752213769472361290066299415804101439447069685937240891486989413259241075233400787156139357710138713622718519068823118745204758954398411550220832948913390913753263178786351165826864377853759158231693225858403781013457786493236220847604112346510477692954792590646018250304928788795883922673948997481322154210434971978401760602085241156669771386090114490307228798440087353199020148062530
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 1732, 159 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p q E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 159 ≤ q)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (pl : p < q)
    (dp : p*q ∣ M) (cap : 159*q^3 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 159*1732^3)
    (cert : scan E 159 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : q < 1732 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 3
    omega
  have g : 159^2 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 18 159 2396160000 1212768081 wheel 623143111 1064960000 0 774 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan1 : scan 18 159 74355840000 37595810511 wheel 20427182681 33047040000 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan9 : scan 18 159 45646848000 23042593539 wheel 19549590269 20287488000 0 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan13 : scan 18 159 16779110400 8489376567 wheel 3985252673 7457382400 0 16 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan17 : scan 18 159 319642053120 161298154773 wheel 445246427 142063134720 0 1 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 2 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 6) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 2 ∧ u = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ f = 1 ∧ u = 0 ∧ E = 14) ∨ (a = 1 ∧ b = 0 ∧ c = 2 ∧ f = 0 ∧ u = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 18) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 18) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 0 ∧ E = 18) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 18)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 5, ∀ b : Fin 4, ∀ c : Fin 3, ∀ f : Fin 3, ∀ u : Fin 3, 
    D a b c f u*639128961 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 5 → opts a b c f u 5) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 6 → opts a b c f u 6) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 14 → opts a b c f u 14) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 15 → opts a b c f u 15) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 18 → opts a b c f u 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 159 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 173252583*((7^a*19^b*23^c*29^f*31^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (173252583*((7^a*19^b*23^c*29^f*31^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (173252583*((7^a*19^b*23^c*29^f*31^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 173252583*((7^a*19^b*23^c*29^f*31^u)*M) < 10^21 at total
  have hn : 173252583*M < 10^21 := (Nat.mul_le_mul_left 173252583
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 7^a*19^b*23^c*29^f*31^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 159 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 173252583 p0 := by
    rw [show 173252583 = 3^2*7^2*19^1*23^1*29^1*31^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 159 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 173252583 p1 := by
    rw [show 173252583 = 3^2*7^2*19^1*23^1*29^1*31^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 159 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 173252583 p2 := by
    rw [show 173252583 = 3^2*7^2*19^1*23^1*29^1*31^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 159 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 173252583 p3 := by
    rw [show 173252583 = 3^2*7^2*19^1*23^1*29^1*31^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 29) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 173252583 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 7313051 := by
    by_contra! h
    have top : 25281*7313052*7313052 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 7313052 ≤ p2^a2)) (by omega : 7313052 ≤ p3^a3))
    omega
  have mx : bounded 7313051 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 7313051) a0) (bound_pwr P1 (by omega : p1 ≤ 7313051) a1)) (bound_pwr P2 (by omega : p2 ≤ 7313051) a2))
  let U := (7^a*19^b*23^c*29^f*31^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (7^a*19^b*23^c*29^f*31^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 7313051 (p3^a3) ∨ 23*p3^a3+38 ≤ 168200217*U := by
    right
    have us : 4019679 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*19^b*23^c*29^f*31^u))
    have top : 4019679*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 639128961 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*639128961 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 7^a*19^b*23^c*29^f*31^u ≤ 9030 := by unfold D at lt; omega
  have ha : a < 5 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 7) h) (by positivity : 0 < 19^b)) (by positivity : 0 < 23^c)) (by positivity : 0 < 29^f)) (by positivity : 0 < 31^u))
    omega
  have hb : b < 4 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (Nat.pow_le_pow_right (by decide : 0 < 19) h)) (by positivity : 0 < 23^c)) (by positivity : 0 < 29^f)) (by positivity : 0 < 31^u))
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 19^b)) (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 29^f)) (by positivity : 0 < 31^u))
    omega
  have hf : f < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 19^b)) (by positivity : 0 < 23^c)) (Nat.pow_le_pow_right (by decide : 0 < 29) h)) (by positivity : 0 < 31^u))
    omega
  have hu : u < 3 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 7^a) (by positivity : 0 < 19^b)) (by positivity : 0 < 23^c)) (by positivity : 0 < 29^f)) (Nat.pow_le_pow_right (by decide : 0 < 31) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 7 ∣ 173252583)).pow_left a,(cp.of_dvd_left (by decide : 19 ∣ 173252583)).pow_left b⟩),(cp.of_dvd_left (by decide : 23 ∣ 173252583)).pow_left c⟩),(cp.of_dvd_left (by decide : 29 ∣ 173252583)).pow_left f⟩),(cp.of_dvd_left (by decide : 31 ∣ 173252583)).pow_left u⟩)⟩
  have rel : 173252583*((7^a*19^b*23^c*29^f*31^u)*M) = (3535767*(19^b*23^c*29^f*31^u)*M)*7^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (3535767*(19^b*23^c*29^f*31^u)*M) (7^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 19 7).pow_left _,(by decide : Nat.Coprime 23 7).pow_left _⟩,(by decide : Nat.Coprime 29 7).pow_left _⟩,(by decide : Nat.Coprime 31 7).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 7 ∣ 173252583)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 7) (by decide : 7 ≤ 7313051) a) (bound_pwr (by decide : Nat.Prime 19) (by decide : 19 ≤ 7313051) b)) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 7313051) c)) (bound_pwr (by decide : Nat.Prime 29) (by decide : 29 ≤ 7313051) f)) (bound_pwr (by decide : Nat.Prime 31) (by decide : 31 ≤ 7313051) u)) mx
  have pl : p0 < p1 := by omega
  have pdv : p0*p1 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _)
  have cap : 159*p1^3 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : p1 ≤ p1^a1)) (by omega : p1 ≤ p2^a2)) (by omega : p1 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 159 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 5 := by
    by_contra! h
    have low : 159^6 ≤ 159^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 159^6 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 159 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 159 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 159 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 159 ≤ p3) a3))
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
      · by_cases h2 : a2 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3))))
        by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3))
        clear tw0 tw1 tw2 tw3
        omega
      by_cases h2 : a2 = 1
      · by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3))
        clear tw0 tw1 tw2 tw3
        omega
      clear tw0 tw1 tw2 tw3
      omega
    by_cases h1 : a1 = 1
    · by_cases h2 : a2 = 1
      · by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (tw3 h3))
        clear tw0 tw1 tw2 tw3
        omega
      clear tw0 tw1 tw2 tw3
      omega
    clear tw0 tw1 tw2 tw3
    omega
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 173252583] at he
  change 2*(D a b c f u*M)+E = sig (D a b c f u*M) at he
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
  rw [hV,← mul_assoc (F a b c f u)] at he
  have dv : Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ E := by
    rw [← mul_assoc] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) M)).mpr
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) V)
  have ⟨v2,v5,v6,v14,v15,v18⟩ := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨f,hf⟩ ⟨u,hu⟩ lt
  have ok : opts a b c f u E := by
    rcases eq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact v2 dv
    · exact v5 dv
    · exact v6 dv
    · exact v14 dv
    · exact v15 dv
    · exact v18 dv
  clear * - a b c f u E ok M total he raw V P0 P1 pl pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 134752009*M+1 = 1064960000*V := by
      change 2*(1212768081*M)+18 = 19169280000*V at he
      linarith only [he]
    have rem : M % 1064960000 = 623143111 := by
      have h : 134752009*M+1 ≡ 0 [MOD 1064960000] := by
        change (134752009*M+1)%1064960000 = 0%1064960000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 134752009*623143111+1 ≡ 0 [MOD 1064960000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1064960000 134752009 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1212768081*M < 10^21 at total
    change 2*(1212768081*M)+18 = 2396160000*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 4177312279*M+1 = 33047040000*V := by
      change 2*(37595810511*M)+18 = 594846720000*V at he
      linarith only [he]
    have rem : M % 33047040000 = 20427182681 := by
      have h : 4177312279*M+1 ≡ 0 [MOD 33047040000] := by
        change (4177312279*M+1)%33047040000 = 0%33047040000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 4177312279*20427182681+1 ≡ 0 [MOD 33047040000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 33047040000 4177312279 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 37595810511*M < 10^21 at total
    change 2*(37595810511*M)+18 = 74355840000*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan1
  · have eq : 129496680649*M+1 = 1024491520000*V := by
      change 2*(1165470125841*M)+18 = 18440847360000*V at he
      linarith only [he]
    have rem : M % 1024491520000 = 276999958151 := by
      have h : 129496680649*M+1 ≡ 0 [MOD 1024491520000] := by
        change (129496680649*M+1)%1024491520000 = 0%1024491520000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 129496680649*276999958151+1 ≡ 0 [MOD 1024491520000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1024491520000 129496680649 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1165470125841*M < 10^21 at total
    have lower : 276999958151 ≤ M := rem ▸ Nat.mod_le M 1024491520000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1165470125841*276999958151)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11723424783*M+1 = 92758016000*V := by
      change 2*(35170274349*M)+6 = 556548096000*V at he
      linarith only [he]
    have rem : M % 92758016000 = 44296033553 := by
      have h : 11723424783*M+1 ≡ 0 [MOD 92758016000] := by
        change (11723424783*M+1)%92758016000 = 0%92758016000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11723424783*44296033553+1 ≡ 0 [MOD 92758016000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 92758016000 11723424783 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 35170274349*M < 10^21 at total
    have lower : 44296033553 ≤ M := rem ▸ Nat.mod_le M 92758016000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 35170274349*44296033553)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 11723424783*M+3 = 92758016000*V := by
      change 2*(35170274349*M)+18 = 556548096000*V at he
      linarith only [he]
    have rem : M % 92758016000 = 40130084659 := by
      have h : 11723424783*M+3 ≡ 0 [MOD 92758016000] := by
        change (11723424783*M+3)%92758016000 = 0%92758016000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 11723424783*40130084659+3 ≡ 0 [MOD 92758016000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 92758016000 11723424783 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 35170274349*M < 10^21 at total
    have lower : 40130084659 ≤ M := rem ▸ Nat.mod_le M 92758016000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 35170274349*40130084659)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 121142056091*M+1 = 959465728000*V := by
      change 2*(1090278504819*M)+18 = 17270383104000*V at he
      linarith only [he]
    have rem : M % 959465728000 = 323235898989 := by
      have h : 121142056091*M+1 ≡ 0 [MOD 959465728000] := by
        change (121142056091*M+1)%959465728000 = 0%959465728000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 121142056091*323235898989+1 ≡ 0 [MOD 959465728000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 959465728000 121142056091 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1090278504819*M < 10^21 at total
    have lower : 323235898989 ≤ M := rem ▸ Nat.mod_le M 959465728000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1090278504819*323235898989)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 113326439569*M+1 = 896696320000*V := by
      change 2*(1019937956121*M)+18 = 16140533760000*V at he
      linarith only [he]
    have rem : M % 896696320000 = 144720067471 := by
      have h : 113326439569*M+1 ≡ 0 [MOD 896696320000] := by
        change (113326439569*M+1)%896696320000 = 0%896696320000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 113326439569*144720067471+1 ≡ 0 [MOD 896696320000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 896696320000 113326439569 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 1019937956121*M < 10^21 at total
    have lower : 144720067471 ≤ M := rem ▸ Nat.mod_le M 896696320000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 1019937956121*144720067471)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 115559472861*M+1 = 915985408000*V := by
      change 2*(808916310027*M)+14 = 12823795712000*V at he
      linarith only [he]
    have rem : M % 915985408000 = 391825733259 := by
      have h : 115559472861*M+1 ≡ 0 [MOD 915985408000] := by
        change (115559472861*M+1)%915985408000 = 0%915985408000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 115559472861*391825733259+1 ≡ 0 [MOD 915985408000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 915985408000 115559472861 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 808916310027*M < 10^21 at total
    have lower : 391825733259 ≤ M := rem ▸ Nat.mod_le M 915985408000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 808916310027*391825733259)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 71283812761*M+1 = 564428800000*V := by
      change 2*(641554314849*M)+18 = 10159718400000*V at he
      linarith only [he]
    have rem : M % 564428800000 = 97903011159 := by
      have h : 71283812761*M+1 ≡ 0 [MOD 564428800000] := by
        change (71283812761*M+1)%564428800000 = 0%564428800000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 71283812761*97903011159+1 ≡ 0 [MOD 564428800000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 564428800000 71283812761 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 641554314849*M < 10^21 at total
    have lower : 97903011159 ≤ M := rem ▸ Nat.mod_le M 564428800000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 641554314849*97903011159)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 2560288171*M+1 = 20287488000*V := by
      change 2*(23042593539*M)+18 = 365174784000*V at he
      linarith only [he]
    have rem : M % 20287488000 = 19549590269 := by
      have h : 2560288171*M+1 ≡ 0 [MOD 20287488000] := by
        change (2560288171*M+1)%20287488000 = 0%20287488000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2560288171*19549590269+1 ≡ 0 [MOD 20287488000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 20287488000 2560288171 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 23042593539*M < 10^21 at total
    change 2*(23042593539*M)+18 = 45646848000*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan9
  · have eq : 79368933301*M+1 = 629546112000*V := by
      change 2*(714320399709*M)+18 = 11331830016000*V at he
      linarith only [he]
    have rem : M % 629546112000 = 393987027299 := by
      have h : 79368933301*M+1 ≡ 0 [MOD 629546112000] := by
        change (79368933301*M+1)%629546112000 = 0%629546112000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 79368933301*393987027299+1 ≡ 0 [MOD 629546112000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 629546112000 79368933301 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 714320399709*M < 10^21 at total
    have lower : 393987027299 ≤ M := rem ▸ Nat.mod_le M 629546112000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 714320399709*393987027299)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 74248356959*M+1 = 589013401600*V := by
      change 2*(668235212631*M)+18 = 10602241228800*V at he
      linarith only [he]
    have rem : M % 589013401600 = 470784190561 := by
      have h : 74248356959*M+1 ≡ 0 [MOD 589013401600] := by
        change (74248356959*M+1)%589013401600 = 0%589013401600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 74248356959*470784190561+1 ≡ 0 [MOD 589013401600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 589013401600 74248356959 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 668235212631*M < 10^21 at total
    have lower : 470784190561 ≤ M := rem ▸ Nat.mod_le M 589013401600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 668235212631*470784190561)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 48645475249*M+1 = 385515520000*V := by
      change 2*(437809277241*M)+18 = 6939279360000*V at he
      linarith only [he]
    have rem : M % 385515520000 = 72056152751 := by
      have h : 48645475249*M+1 ≡ 0 [MOD 385515520000] := by
        change (48645475249*M+1)%385515520000 = 0%385515520000
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 48645475249*72056152751+1 ≡ 0 [MOD 385515520000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 385515520000 48645475249 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 437809277241*M < 10^21 at total
    have lower : 72056152751 ≤ M := rem ▸ Nat.mod_le M 385515520000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 437809277241*72056152751)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 943264063*M+1 = 7457382400*V := by
      change 2*(8489376567*M)+18 = 134232883200*V at he
      linarith only [he]
    have rem : M % 7457382400 = 3985252673 := by
      have h : 943264063*M+1 ≡ 0 [MOD 7457382400] := by
        change (943264063*M+1)%7457382400 = 0%7457382400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 943264063*3985252673+1 ≡ 0 [MOD 7457382400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7457382400 943264063 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8489376567*M < 10^21 at total
    change 2*(8489376567*M)+18 = 16779110400*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan13
  · have eq : 29241185953*M+1 = 231411897600*V := by
      change 2*(263170673577*M)+18 = 4165414156800*V at he
      linarith only [he]
    have rem : M % 231411897600 = 203124218783 := by
      have h : 29241185953*M+1 ≡ 0 [MOD 231411897600] := by
        change (29241185953*M+1)%231411897600 = 0%231411897600
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 29241185953*203124218783+1 ≡ 0 [MOD 231411897600] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 231411897600 29241185953 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 263170673577*M < 10^21 at total
    have lower : 203124218783 ≤ M := rem ▸ Nat.mod_le M 231411897600
    exact (not_lt_of_ge (by decide : 10^21 ≤ 263170673577*203124218783)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 82063973481*M+1 = 649538007040*V := by
      change 2*(246191920443*M)+6 = 3897228042240*V at he
      linarith only [he]
    have rem : M % 649538007040 = 272145976359 := by
      have h : 82063973481*M+1 ≡ 0 [MOD 649538007040] := by
        change (82063973481*M+1)%649538007040 = 0%649538007040
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 82063973481*272145976359+1 ≡ 0 [MOD 649538007040] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 649538007040 82063973481 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 246191920443*M < 10^21 at total
    have lower : 272145976359 ≤ M := rem ▸ Nat.mod_le M 649538007040
    exact (not_lt_of_ge (by decide : 10^21 ≤ 246191920443*272145976359)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 82063973481*M+3 = 649538007040*V := by
      change 2*(246191920443*M)+18 = 3897228042240*V at he
      linarith only [he]
    have rem : M % 649538007040 = 166899922037 := by
      have h : 82063973481*M+3 ≡ 0 [MOD 649538007040] := by
        change (82063973481*M+3)%649538007040 = 0%649538007040
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 82063973481*166899922037+3 ≡ 0 [MOD 649538007040] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 649538007040 82063973481 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 246191920443*M < 10^21 at total
    have lower : 166899922037 ≤ M := rem ▸ Nat.mod_le M 649538007040
    exact (not_lt_of_ge (by decide : 10^21 ≤ 246191920443*166899922037)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 17922017197*M+1 = 142063134720*V := by
      change 2*(161298154773*M)+18 = 2557136424960*V at he
      linarith only [he]
    have rem : M % 142063134720 = 445246427 := by
      have h : 17922017197*M+1 ≡ 0 [MOD 142063134720] := by
        change (17922017197*M+1)%142063134720 = 0%142063134720
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 17922017197*445246427+1 ≡ 0 [MOD 142063134720] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 142063134720 17922017197 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 161298154773*M < 10^21 at total
    change 2*(161298154773*M)+18 = 319642053120*sig M at raw
    exact impossible rough P0 P1 pl pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan17

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have en : n = 173252583*((7^a*19^b*23^c*29^f*31^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
