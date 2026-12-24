import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1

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

private lemma powFive (a : ℕ) : 4*sig (19^a) ≤ 5*19^a := by
  rw [show sig (19^a) = ∑ v ∈ range (a+1), 19^v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 19)]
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

private def start : Finset ℕ := insert 81 (insert 69 (insert 63 (insert 57 (insert 43 (insert 31 (insert 27 (insert 23 (seed))))))))
private lemma init : band start 19 := by
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=63) (by decide) ?_ (by decide)
  refine add_band (d:=57) (by decide) ?_ (by decide)
  refine add_band (d:=43) (by decide) ?_ (by decide)
  refine add_band (d:=31) (by decide) ?_ (by decide)
  refine add_band (d:=27) (by decide) ?_ (by decide)
  refine add_band (d:=23) (by decide) ?_ (by decide)
  exact first
private def coins : List ℕ := [1, 3, 7, 9, 19, 21, 23, 27, 31, 43, 57, 63, 69, 81, 93, 129, 133, 161, 171, 189, 207, 217, 243, 279, 301, 387, 399, 437, 483, 513, 567, 589, 621, 651, 713, 817, 837, 903, 989, 1161, 1197, 1311, 1333, 1449, 1539, 1701, 1767, 1863, 1953, 2139, 2451, 2511, 2709, 2967, 3059, 3483, 3591, 3933, 3999, 4123, 4347, 4617, 4991, 5301, 5589, 5719, 5859, 6417, 6923, 7353, 7533, 8127, 8901, 9177, 9331, 10449, 10773, 11799, 11997, 12369, 13041, 13547, 14973, 15903, 17157, 17577, 18791, 19251, 20769, 22059, 24381, 25327, 26703, 27531, 27993, 30659, 32319, 35397, 35991, 37107, 39123, 40641, 44919, 47709, 51471, 52731, 56373, 57753, 62307, 66177, 73143, 75981, 80109, 82593, 83979, 91977, 94829, 106191, 107973, 111321, 121923, 131537, 134757, 143127, 154413, 169119, 173259, 177289, 186921, 198531, 214613, 227943, 240327, 247779, 251937, 275931, 284487, 323919, 333963, 365769, 394611, 404271, 463239, 507357, 531867, 560763, 582521, 643839, 683829, 743337, 755811, 827793, 853461, 1001889, 1097307, 1183833, 1212813, 1389717, 1522071, 1595601, 1682289, 1747563, 1931517, 2051487, 2267433, 2483379, 2560383, 3291921, 3551499, 4077647, 4566213, 4786803, 5242689, 5794551, 6154461, 7450137, 7681149, 10654497, 12232941, 14360409, 15728067, 17383653, 23043447, 31963491, 36698823, 43081227, 47184201, 52150959, 110096469, 141552603, 330289407]
set_option maxRecDepth 6000 in
private lemma cert : testChain 990868221 23 19 977177859 0 0 coins := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c f u : ℕ) := 990868221*(19^a*23^b*31^c*43^f*3^u)
private def F (a b c f u : ℕ) := geo 3 (5+u)*geo 7 1*geo 19 (1+a)*geo 23 (1+b)*geo 31 (1+c)*geo 43 (1+f)
private lemma sigD (a b c f u : ℕ) : sig (D a b c f u) = F a b c f u := by
  rw [show D a b c f u = 3^(5+u)*7^1*19^(1+a)*23^(1+b)*31^(1+c)*43^(1+f) by unfold D; simp only [pow_add]; ring]
  have cp5 : Nat.Coprime (3^(5+u)*7^1*19^(1+a)*23^(1+b)*31^(1+c)) (43^(1+f)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨(by decide : Nat.Coprime 3 43).pow_left _,(by decide : Nat.Coprime 7 43).pow_left _⟩,(by decide : Nat.Coprime 19 43).pow_left _⟩,(by decide : Nat.Coprime 23 43).pow_left _⟩,(by decide : Nat.Coprime 31 43).pow_left _⟩
  rw [sig_mul cp5]
  have cp4 : Nat.Coprime (3^(5+u)*7^1*19^(1+a)*23^(1+b)) (31^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 31).pow_left _,(by decide : Nat.Coprime 7 31).pow_left _⟩,(by decide : Nat.Coprime 19 31).pow_left _⟩,(by decide : Nat.Coprime 23 31).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^(5+u)*7^1*19^(1+a)) (23^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 7 23).pow_left _⟩,(by decide : Nat.Coprime 19 23).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^(5+u)*7^1) (19^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 19).pow_left _,(by decide : Nat.Coprime 7 19).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^(5+u)) (7^1) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 19), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 31), pp (by decide : Nat.Prime 43)]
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

private def wheel : ℕ := 1256271512313043423237722311174402487167520661981457385785572910014238122506454848361556764353126563653370257082904247168558387049335951393103912620121227888352561492140523064895777757653725223030191130405792120205894227000525566238935954845029000327000894791119529034896804994608593697802850593008783781866007989070170
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private lemma wheel_ok :
    ∀ p : Fin 763, 251 ≤ p.val → Nat.Prime p.val → p.val ∣ wheel := pa_sound (by decide +kernel)

private lemma impossible {M p E B F r step n : ℕ}
    (rough : ∀ q : ℕ, q.Prime → q ∣ M → 251 ≤ q)
    (hp : Nat.Prime p) (dp : p ∣ M) (cap : p^4 ≤ M)
    (sigma : 2*(B*M)+E = F*sig M)
    (bound : B*M < 10^21) (rem : M % step = r)
    (sp : 0 < step) (np : 0 < n)
    (limit : 10^21 ≤ B*(r+step*n))
    (up : r+step*(n-1) < 763^4)
    (cert : scan E 251 F B wheel r step 0 n = true) : False := by
  have eq := Nat.mod_add_div M step
  rw [rem] at eq
  have hn : M / step < n := by
    by_contra! h
    have t := Nat.mul_le_mul_left step h
    exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_left B
      (show r+step*n ≤ M by omega)))) bound
  have small : p < 763 := by
    by_contra! h
    have t := Nat.mul_le_mul_left step (show M/step ≤ n-1 by omega)
    have h1 := Nat.pow_le_pow_left h 4
    omega
  have g : 251 ≤ Nat.gcd M wheel := by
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
private lemma scan0 : scan 6 251 5909544960 2972604663 wheel 4332209579 7879393280 0 43 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan1 : scan 18 251 5909544960 2972604663 wheel 5117235457 7879393280 0 43 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan2 : scan 6 251 17734041600 8917813989 wheel 7605327673 23645388800 0 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan3 : scan 18 251 17734041600 8917813989 wheel 22815983019 23645388800 0 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan4 : scan 6 251 53207531520 26753441967 wheel 35453623571 70943375360 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan5 : scan 18 251 53207531520 26753441967 wheel 35417495353 70943375360 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan9 : scan 18 251 183380567040 92150744553 wheel 5248551647 81502474240 0 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma scan10 : scan 14 251 45347061760 22789969083 wheel 21957594331 25912606720 0 1 = true := by decide +kernel

private def opts (a b c f u E : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 2 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 2 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 3 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 3 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 4 ∧ E = 6) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 4 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 1 ∧ u = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ f = 0 ∧ u = 1 ∧ E = 18) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 0 ∧ E = 14) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 14) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ f = 0 ∧ u = 2 ∧ E = 14) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 1 ∧ E = 18) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ f = 0 ∧ u = 2 ∧ E = 18)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
private instance (a b c f u E : ℕ) : Decidable (opts a b c f u E) := by unfold opts; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma viable : ∀ a : Fin 2, ∀ b : Fin 2, ∀ c : Fin 2, ∀ f : Fin 2, ∀ u : Fin 6, 
    D a b c f u*3969126001 < 10^21 →
    (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 2 → opts a b c f u 2) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 5 → opts a b c f u 5) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 6 → opts a b c f u 6) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 14 → opts a b c f u 14) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 15 → opts a b c f u 15) ∧ (Nat.gcd (2*D a b c f u) (F a b c f u*8) ∣ 18 → opts a b c f u 18) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma solve {a b c f u : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 251 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 990868221*((19^a*23^b*31^c*43^f*3^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21) (hw : (990868221*((19^a*23^b*31^c*43^f*3^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (990868221*((19^a*23^b*31^c*43^f*3^u)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 990868221*((19^a*23^b*31^c*43^f*3^u)*M) < 10^21 at total
  have hn : 990868221*M < 10^21 := (Nat.mul_le_mul_left 990868221
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 19^a*23^b*31^c*43^f*3^u))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 251 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 990868221 p0 := by
    rw [show 990868221 = 3^5*7^1*19^1*23^1*31^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 251 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 990868221 p1 := by
    rw [show 990868221 = 3^5*7^1*19^1*23^1*31^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)).pow_left 1⟩
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 251 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 990868221 p2 := by
    rw [show 990868221 = 3^5*7^1*19^1*23^1*31^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)).pow_left 1⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 251 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 990868221 p3 := by
    rw [show 990868221 = 3^5*7^1*19^1*23^1*31^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 5,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 31) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)).pow_left 1⟩
  have cp : Nat.Coprime 990868221 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have maxP : p2 ≤ 42485992 := by
    by_contra! h
    have top : 63001*42485993*42485993 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 42485993 ≤ p2^a2)) (by omega : 42485993 ≤ p3^a3))
    omega
  have mx : bounded 42485992 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 42485992) a0) (bound_pwr P1 (by omega : p1 ≤ 42485992) a1)) (bound_pwr P2 (by omega : p2 ≤ 42485992) a2))
  let U := (19^a*23^b*31^c*43^f*3^u)*(p0^a0*p1^a1*p2^a2)
  have cut : (19^a*23^b*31^c*43^f*3^u)*M = U*p3^a3 := by unfold U M; simp only [mul_assoc]
  have last : bounded 42485992 (p3^a3) ∨ 23*p3^a3+38 ≤ 977177859*U := by
    right
    have us : 15813251 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 19^a*23^b*31^c*43^f*3^u))
    have top : 15813251*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 3969126001 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c f u*3969126001 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 19^a*23^b*31^c*43^f*3^u ≤ 254 := by unfold D at lt; omega
  have ha : a < 2 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 19) h) (by positivity : 0 < 23^b)) (by positivity : 0 < 31^c)) (by positivity : 0 < 43^f)) (by positivity : 0 < 3^u))
    omega
  have hb : b < 2 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 19^a) (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 31^c)) (by positivity : 0 < 43^f)) (by positivity : 0 < 3^u))
    omega
  have hc : c < 2 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 19^a) (by positivity : 0 < 23^b)) (Nat.pow_le_pow_right (by decide : 0 < 31) h)) (by positivity : 0 < 43^f)) (by positivity : 0 < 3^u))
    omega
  have hf : f < 2 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 19^a) (by positivity : 0 < 23^b)) (by positivity : 0 < 31^c)) (Nat.pow_le_pow_right (by decide : 0 < 43) h)) (by positivity : 0 < 3^u))
    omega
  have hu : u < 6 := by
    by_contra! h
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 19^a) (by positivity : 0 < 23^b)) (by positivity : 0 < 31^c)) (by positivity : 0 < 43^f)) (Nat.pow_le_pow_right (by decide : 0 < 3) h))
    omega
  have cross : Nat.Coprime (D a b c f u) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 19 ∣ 990868221)).pow_left a,(cp.of_dvd_left (by decide : 23 ∣ 990868221)).pow_left b⟩),(cp.of_dvd_left (by decide : 31 ∣ 990868221)).pow_left c⟩),(cp.of_dvd_left (by decide : 43 ∣ 990868221)).pow_left f⟩),(cp.of_dvd_left (by decide : 3 ∣ 990868221)).pow_left u⟩)⟩
  have rel : 990868221*((19^a*23^b*31^c*43^f*3^u)*M) = (52150959*(23^b*31^c*43^f*3^u)*M)*19^(1+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (52150959*(23^b*31^c*43^f*3^u)*M) (19^(1+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 23 19).pow_left _,(by decide : Nat.Coprime 31 19).pow_left _⟩,(by decide : Nat.Coprime 43 19).pow_left _⟩,(by decide : Nat.Coprime 3 19).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 19 ∣ 990868221)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 19) (by decide : 19 ≤ 42485992) a) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 42485992) b)) (bound_pwr (by decide : Nat.Prime 31) (by decide : 31 ≤ 42485992) c)) (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 42485992) f)) (bound_pwr (by decide : Nat.Prime 3) (by decide : 3 ≤ 42485992) u)) mx
  have pdv : p0 ∣ M := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _)
  have cap : p0^4 ≤ M := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p0 ≤ p0^a0) (by omega : p0 ≤ p1^a1)) (by omega : p0 ≤ p2^a2)) (by omega : p0 ≤ p3^a3))
  have rough : ∀ q : ℕ, q.Prime → q ∣ M → 251 ≤ q := by
    intro q hq dv
    simp only [M,hq.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hq P0).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P1).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P2).mp (hq.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq P3).mp (hq.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 5 := by
    by_contra! h
    have low : 251^6 ≤ 251^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have big : 251^6 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 251 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 251 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 251 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 251 ≤ p3) a3))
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
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (19:ℕ)) (by omega : 1+a ≠ 0)) (powFive _) cut last mx' (by decide) coins cert start (by decide) init (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 990868221] at he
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
  clear * - a b c f u E ok M total he raw V P0 pdv cap rough
  unfold opts at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have eq : 990868221*M+1 = 7879393280*V := by
      change 2*(2972604663*M)+6 = 47276359680*V at he
      linarith only [he]
    have rem : M % 7879393280 = 4332209579 := by
      have h : 990868221*M+1 ≡ 0 [MOD 7879393280] := by
        change (990868221*M+1)%7879393280 = 0%7879393280
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 990868221*4332209579+1 ≡ 0 [MOD 7879393280] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7879393280 990868221 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2972604663*M < 10^21 at total
    change 2*(2972604663*M)+6 = 5909544960*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan0
  · have eq : 990868221*M+3 = 7879393280*V := by
      change 2*(2972604663*M)+18 = 47276359680*V at he
      linarith only [he]
    have rem : M % 7879393280 = 5117235457 := by
      have h : 990868221*M+3 ≡ 0 [MOD 7879393280] := by
        change (990868221*M+3)%7879393280 = 0%7879393280
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 990868221*5117235457+3 ≡ 0 [MOD 7879393280] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7879393280 990868221 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 2972604663*M < 10^21 at total
    change 2*(2972604663*M)+18 = 5909544960*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan1
  · have eq : 2972604663*M+1 = 23645388800*V := by
      change 2*(8917813989*M)+6 = 141872332800*V at he
      linarith only [he]
    have rem : M % 23645388800 = 7605327673 := by
      have h : 2972604663*M+1 ≡ 0 [MOD 23645388800] := by
        change (2972604663*M+1)%23645388800 = 0%23645388800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2972604663*7605327673+1 ≡ 0 [MOD 23645388800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 23645388800 2972604663 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8917813989*M < 10^21 at total
    change 2*(8917813989*M)+6 = 17734041600*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan2
  · have eq : 2972604663*M+3 = 23645388800*V := by
      change 2*(8917813989*M)+18 = 141872332800*V at he
      linarith only [he]
    have rem : M % 23645388800 = 22815983019 := by
      have h : 2972604663*M+3 ≡ 0 [MOD 23645388800] := by
        change (2972604663*M+3)%23645388800 = 0%23645388800
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2972604663*22815983019+3 ≡ 0 [MOD 23645388800] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 23645388800 2972604663 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 8917813989*M < 10^21 at total
    change 2*(8917813989*M)+18 = 17734041600*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan3
  · have eq : 8917813989*M+1 = 70943375360*V := by
      change 2*(26753441967*M)+6 = 425660252160*V at he
      linarith only [he]
    have rem : M % 70943375360 = 35453623571 := by
      have h : 8917813989*M+1 ≡ 0 [MOD 70943375360] := by
        change (8917813989*M+1)%70943375360 = 0%70943375360
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8917813989*35453623571+1 ≡ 0 [MOD 70943375360] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 70943375360 8917813989 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 26753441967*M < 10^21 at total
    change 2*(26753441967*M)+6 = 53207531520*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan4
  · have eq : 8917813989*M+3 = 70943375360*V := by
      change 2*(26753441967*M)+18 = 425660252160*V at he
      linarith only [he]
    have rem : M % 70943375360 = 35417495353 := by
      have h : 8917813989*M+3 ≡ 0 [MOD 70943375360] := by
        change (8917813989*M+3)%70943375360 = 0%70943375360
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 8917813989*35417495353+3 ≡ 0 [MOD 70943375360] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 70943375360 8917813989 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 26753441967*M < 10^21 at total
    change 2*(26753441967*M)+18 = 53207531520*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan5
  · have eq : 26753441967*M+1 = 212837335040*V := by
      change 2*(80260325901*M)+6 = 1277024010240*V at he
      linarith only [he]
    have rem : M % 212837335040 = 171248830897 := by
      have h : 26753441967*M+1 ≡ 0 [MOD 212837335040] := by
        change (26753441967*M+1)%212837335040 = 0%212837335040
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26753441967*171248830897+1 ≡ 0 [MOD 212837335040] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 212837335040 26753441967 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 80260325901*M < 10^21 at total
    have lower : 171248830897 ≤ M := rem ▸ Nat.mod_le M 212837335040
    exact (not_lt_of_ge (by decide : 10^21 ≤ 80260325901*171248830897)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 26753441967*M+3 = 212837335040*V := by
      change 2*(80260325901*M)+18 = 1277024010240*V at he
      linarith only [he]
    have rem : M % 212837335040 = 88071822611 := by
      have h : 26753441967*M+3 ≡ 0 [MOD 212837335040] := by
        change (26753441967*M+3)%212837335040 = 0%212837335040
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26753441967*88071822611+3 ≡ 0 [MOD 212837335040] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 212837335040 26753441967 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 80260325901*M < 10^21 at total
    have lower : 88071822611 ≤ M := rem ▸ Nat.mod_le M 212837335040
    exact (not_lt_of_ge (by decide : 10^21 ≤ 80260325901*88071822611)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 14202444501*M+1 = 112997662720*V := by
      change 2*(127822000509*M)+18 = 2033957928960*V at he
      linarith only [he]
    have rem : M % 112997662720 = 37887619459 := by
      have h : 14202444501*M+1 ≡ 0 [MOD 112997662720] := by
        change (14202444501*M+1)%112997662720 = 0%112997662720
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 14202444501*37887619459+1 ≡ 0 [MOD 112997662720] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 112997662720 14202444501 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 127822000509*M < 10^21 at total
    have lower : 37887619459 ≤ M := rem ▸ Nat.mod_le M 112997662720
    exact (not_lt_of_ge (by decide : 10^21 ≤ 127822000509*37887619459)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 10238971617*M+1 = 81502474240*V := by
      change 2*(92150744553*M)+18 = 1467044536320*V at he
      linarith only [he]
    have rem : M % 81502474240 = 5248551647 := by
      have h : 10238971617*M+1 ≡ 0 [MOD 81502474240] := by
        change (10238971617*M+1)%81502474240 = 0%81502474240
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 10238971617*5248551647+1 ≡ 0 [MOD 81502474240] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 81502474240 10238971617 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 92150744553*M < 10^21 at total
    change 2*(92150744553*M)+18 = 183380567040*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan9
  · have eq : 3255709869*M+1 = 25912606720*V := by
      change 2*(22789969083*M)+14 = 362776494080*V at he
      linarith only [he]
    have rem : M % 25912606720 = 21957594331 := by
      have h : 3255709869*M+1 ≡ 0 [MOD 25912606720] := by
        change (3255709869*M+1)%25912606720 = 0%25912606720
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3255709869*21957594331+1 ≡ 0 [MOD 25912606720] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 25912606720 3255709869 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 22789969083*M < 10^21 at total
    change 2*(22789969083*M)+14 = 45347061760*sig M at raw
    exact impossible rough P0 pdv cap raw total rem (by decide) (by decide) (by decide) (by decide) scan10
  · have eq : 9767129607*M+1 = 77809008640*V := by
      change 2*(68369907249*M)+14 = 1089326120960*V at he
      linarith only [he]
    have rem : M % 77809008640 = 36767499337 := by
      have h : 9767129607*M+1 ≡ 0 [MOD 77809008640] := by
        change (9767129607*M+1)%77809008640 = 0%77809008640
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 9767129607*36767499337+1 ≡ 0 [MOD 77809008640] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 77809008640 9767129607 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 68369907249*M < 10^21 at total
    have lower : 36767499337 ≤ M := rem ▸ Nat.mod_le M 77809008640
    exact (not_lt_of_ge (by decide : 10^21 ≤ 68369907249*36767499337)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 29301388821*M+1 = 233498214400*V := by
      change 2*(205109721747*M)+14 = 3268975001600*V at he
      linarith only [he]
    have rem : M % 233498214400 = 119726708419 := by
      have h : 29301388821*M+1 ≡ 0 [MOD 233498214400] := by
        change (29301388821*M+1)%233498214400 = 0%233498214400
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 29301388821*119726708419+1 ≡ 0 [MOD 233498214400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 233498214400 29301388821 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 205109721747*M < 10^21 at total
    have lower : 119726708419 ≤ M := rem ▸ Nat.mod_le M 233498214400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 205109721747*119726708419)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 6275498733*M+1 = 50034147328*V := by
      change 2*(56479488597*M)+18 = 900614651904*V at he
      linarith only [he]
    have rem : M % 50034147328 = 34897188123 := by
      have h : 6275498733*M+1 ≡ 0 [MOD 50034147328] := by
        change (6275498733*M+1)%50034147328 = 0%50034147328
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 6275498733*34897188123+1 ≡ 0 [MOD 50034147328] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 50034147328 6275498733 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 56479488597*M < 10^21 at total
    have lower : 34897188123 ≤ M := rem ▸ Nat.mod_le M 50034147328
    exact (not_lt_of_ge (by decide : 10^21 ≤ 56479488597*34897188123)) ((Nat.mul_le_mul_left _ lower).trans_lt total)
  · have eq : 18826496199*M+1 = 150148218880*V := by
      change 2*(169438465791*M)+18 = 2702667939840*V at he
      linarith only [he]
    have rem : M % 150148218880 = 12090165001 := by
      have h : 18826496199*M+1 ≡ 0 [MOD 150148218880] := by
        change (18826496199*M+1)%150148218880 = 0%150148218880
        rw [eq,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 18826496199*12090165001+1 ≡ 0 [MOD 150148218880] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 150148218880 18826496199 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    rw [← mul_assoc] at total
    change 169438465791*M < 10^21 at total
    have lower : 12090165001 ≤ M := rem ▸ Nat.mod_le M 150148218880
    exact (not_lt_of_ge (by decide : 10^21 ≤ 169438465791*12090165001)) ((Nat.mul_le_mul_left _ lower).trans_lt total)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h5
  intro n hn hw hd
  have en : n = 990868221*((19^a*23^b*31^c*43^f*3^u)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) (f:=f) (u:=u) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
