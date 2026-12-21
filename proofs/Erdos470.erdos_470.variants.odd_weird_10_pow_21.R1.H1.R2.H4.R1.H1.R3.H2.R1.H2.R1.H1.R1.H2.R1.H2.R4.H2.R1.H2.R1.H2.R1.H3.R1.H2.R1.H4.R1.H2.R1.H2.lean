import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, using the team's maximal subset-sum band argument.
The last two prime powers have total exponent at most three. Excess 30
would constrain their product and proper divisor sum to a short progression.
For each term small modular witnesses rule out both the quadratic and
quartic identities forced by the two possible exponent patterns.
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
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (init : K*v+2*L ≤ wt z)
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
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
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
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp ?_ ds cert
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

private lemma concludeBand {B K L S M W A : ℕ}
    (rel : B*M = A*5) (cop : A.Coprime 5) (d3 : 3 ∣ A)
    (mx : bounded W M) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 2*B+5*L ≤ 5*S)
    (small : ∀ E : ℕ, 0 < E → 6 ∣ E → E < L → 2*A*5+E = sig (A*5) → hits b E)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
  have abundant : B*M < wt (B*M).properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2*A*5+E = sig (A*5) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 5 = 6 by decide] at val
  have defA := sig_def np (by decide : 1 < 5) (show A*5 ∣ B*M by rw [rel]) defi
  have h6 : 6 ∣ E := by omega
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
  have lm := Nat.mul_le_mul_left L (show 1 ≤ M from mp)
  rw [mul_one] at lm
  have rep : ∃ w ⊆ (B*M).divisors, wt w = E := by
    by_cases big : L ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · obtain ⟨w,hw',e⟩ := small E (by omega) h6 (by omega) he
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


private def start : Finset ℕ := {1,3,5,13,15,19,23,31}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 110 at hi
  have u : i ≤ 79 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{1,5,31},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,31},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{19,23},by decide,by decide⟩
  · exact ⟨{1,19,23},by decide,by decide⟩
  · exact ⟨{13,31},by decide,by decide⟩
  · exact ⟨{1,13,31},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{1,15,31},by decide,by decide⟩
  · exact ⟨{1,3,13,31},by decide,by decide⟩
  · exact ⟨{3,15,31},by decide,by decide⟩
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{1,19,31},by decide,by decide⟩
  · exact ⟨{1,5,15,31},by decide,by decide⟩
  · exact ⟨{3,19,31},by decide,by decide⟩
  · exact ⟨{23,31},by decide,by decide⟩
  · exact ⟨{1,23,31},by decide,by decide⟩
  · exact ⟨{1,5,19,31},by decide,by decide⟩
  · exact ⟨{3,23,31},by decide,by decide⟩
  · exact ⟨{1,3,23,31},by decide,by decide⟩
  · exact ⟨{5,23,31},by decide,by decide⟩
  · exact ⟨{1,5,23,31},by decide,by decide⟩
  · exact ⟨{1,3,15,19,23},by decide,by decide⟩
  · exact ⟨{3,5,23,31},by decide,by decide⟩
  · exact ⟨{13,19,31},by decide,by decide⟩
  · exact ⟨{1,13,19,31},by decide,by decide⟩
  · exact ⟨{15,19,31},by decide,by decide⟩
  · exact ⟨{1,15,19,31},by decide,by decide⟩
  · exact ⟨{13,23,31},by decide,by decide⟩
  · exact ⟨{1,13,23,31},by decide,by decide⟩
  · exact ⟨{15,23,31},by decide,by decide⟩
  · exact ⟨{1,15,23,31},by decide,by decide⟩
  · exact ⟨{1,3,13,23,31},by decide,by decide⟩
  · exact ⟨{3,15,23,31},by decide,by decide⟩
  · exact ⟨{19,23,31},by decide,by decide⟩
  · exact ⟨{1,19,23,31},by decide,by decide⟩
  · exact ⟨{1,5,15,23,31},by decide,by decide⟩
  · exact ⟨{3,19,23,31},by decide,by decide⟩
  · exact ⟨{1,3,19,23,31},by decide,by decide⟩
  · exact ⟨{5,19,23,31},by decide,by decide⟩
  · exact ⟨{1,5,19,23,31},by decide,by decide⟩

private lemma rangeBound {N M v z m : ℕ} (tiny : 0 < v) (rel : m+v = M*z)
    (top : N*m < 10^21) (b : ℕ)
    (limit : 10^21 + N*v ≤ N*(M*(b+1))) : 1 ≤ z ∧ z ≤ b := by
  constructor
  · by_contra! f; rw [show z=0 by omega,mul_zero] at rel; omega
  · by_contra! f
    have rhs := Nat.mul_le_mul_left N (Nat.mul_le_mul_left M (show b+1 ≤ z from f))
    rw [← rel,mul_add N m v] at rhs
    omega

private lemma sigK : sig 2641665 = 5160960 := by
  change sig (3*5*13*19*23*31) = _
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*23) 31)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19) 23)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13) 19)]
  rw [sig_mul (by decide : Nat.Coprime (3*5) 13)]
  rw [sig_mul (by decide : Nat.Coprime (3) 5)]
  rw [sig_prime (by norm_num : Nat.Prime 3)]
  rw [sig_prime (by norm_num : Nat.Prime 5)]
  rw [sig_prime (by norm_num : Nat.Prime 13)]
  rw [sig_prime (by norm_num : Nat.Prime 19)]
  rw [sig_prime (by norm_num : Nat.Prime 23)]
  rw [sig_prime (by norm_num : Nat.Prime 31)]

private def admissible (m j : ℕ) : Prop :=
  (∃ x : ℕ, x^2 + m = x*j) ∨ (∃ x : ℕ, (x+1)*(x^3+m) = x^2*j)

private lemma noRoot {m j : ℕ} (bad : admissible m j)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (one : ∀ x : Fin a, (x.val^2+m)%a ≠ (x.val*j)%a)
    (two : ∀ x : Fin b, ((x.val+1)*(x.val^3+m))%b ≠ (x.val^2*j)%b) : False := by
  rcases bad with ⟨x,h⟩|⟨x,h⟩
  · apply one ⟨x%a,Nat.mod_lt x ha⟩
    change ((x%a)^2+m)%a = (x%a*j)%a
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using congrArg (· % a) h
  · apply two ⟨x%b,Nat.mod_lt x hb⟩
    change ((x%b+1)*((x%b)^3+m))%b = ((x%b)^2*j)%b
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using congrArg (· % b) h

private lemma sig2 {p : ℕ} (P : p.Prime) : sig (p^2) = 1+p+p^2 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=2) (f := fun i => i) P)

private lemma profileB {p q b c : ℕ} (P : p.Prime) (Q : q.Prime) (pq : p < q)
    (bp : 0 < b) (cp : 0 < c) (lim : b+c ≤ 3) :
    ∃ j, sig (p^b*q^c) = 1 + p^b*q^c + j ∧ admissible (p^b*q^c) j := by
  have cop := (Nat.coprime_primes P Q).mpr pq.ne
  rw [sig_mul ((cop.pow_left b).pow_right c)]
  rcases show (b=1 ∧ c=1) ∨ (b=2 ∧ c=1) ∨ (b=1 ∧ c=2) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [pow_one,pow_one,sig_prime P,sig_prime Q]
    exact ⟨p+q,by ring,Or.inl ⟨p,by ring⟩⟩
  · rw [pow_one,sig2 P,sig_prime Q]
    exact ⟨(p+1)*(p+q),by ring,Or.inr ⟨p,by ring⟩⟩
  · rw [pow_one,sig_prime P,sig2 Q]
    exact ⟨(q+1)*(q+p),by ring,Or.inr ⟨q,by ring⟩⟩

private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 31)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 := by
  obtain ⟨v,hv⟩ := ho
  omega

set_option maxHeartbeats 1400000 in
private lemma avoid191_1_1_1 {m j : ℕ} (top : 29768922885*m < 10^21) (bad : admissible m j)
    (eq : 59454259200*(1+m+j) = 2*(29768922885*m)+30) : False := by
    have raw : 2786219*m+1 = 1981808640*(1+j) := by nlinarith only [eq]
    have modEq : 1981808640 ∣ m+1944870659 := by
      have rel : 1944870659*(2786219*m+1) = 1981808640*(2734288*m+0) + (m+1944870659) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 1944870659) hz top 17 (by decide)
    interval_cases z
    · have hm : m = 36937981 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 51930 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 2018746621 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 2838149 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 4000555261 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 5624368 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 9 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 5982363901 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 8410587 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 7964172541 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 11196806 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 5 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 9945981181 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 13983025 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 11927789821 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 16769244 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 7 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 13909598461 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 19555463 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 15891407101 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 22341682 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 7 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 17873215741 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 25127901 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 19855024381 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 27914120 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 21836833021 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 30700339 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 23818641661 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 33486558 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 25800450301 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 36272777 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 27782258941 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 39058996 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 5 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 29764067581 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 41845215 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 31745876221 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 44631434 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 1981808640 by decide)
        rw [show 1981808640*(1+j) = 1981808640+1981808640*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 5 3 (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1400000 in
private lemma avoid191_1_1_2 {m j : ℕ} (top : 5685864271035*m < 10^21) (bad : admissible m j)
    (eq : 11356073164800*(1+m+j) = 2*(5685864271035*m)+30) : False := by
    have rel : 12090 ∣ 2*(5685864271035*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 12090 ∣ 11356073164800) _
    have dv : 12090 ∣ 2*(5685864271035*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 12090 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid191_1_1_3 {m j : ℕ} (top : 1086000075767685*m < 10^21) (bad : admissible m j)
    (eq : 2169010284134400*(1+m+j) = 2*(1086000075767685*m)+30) : False := by
    have raw : 99662246699*m+1 = 72300342804480*(1+j) := by nlinarith only [eq]
    have modEq : 72300342804480 ∣ m+41176652575619 := by
      have rel : 41176652575619*(99662246699*m+1) = 72300342804480*(56759865141*m+0) + (m+41176652575619) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 41176652575619) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid191_1_2_1 {m j : ℕ} (top : 1756366450215*m < 10^21) (bad : admissible m j)
    (eq : 3508792197120*(1+m+j) = 2*(1756366450215*m)+30) : False := by
    have raw : 131356777*m+1 = 116959739904*(1+j) := by nlinarith only [eq]
    have modEq : 116959739904 ∣ m+95803586521 := by
      have rel : 95803586521*(131356777*m+1) = 116959739904*(107596429*m+0) + (m+95803586521) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 95803586521) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid191_1_2_2 {m j : ℕ} (top : 335465991991065*m < 10^21) (bad : admissible m j)
    (eq : 670197584609280*(1+m+j) = 2*(335465991991065*m)+30) : False := by
    have rel : 12090 ∣ 2*(335465991991065*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 12090 ∣ 670197584609280) _
    have dv : 12090 ∣ 2*(335465991991065*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 12090 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid191_1_3_1 {m j : ℕ} (top : 103625620562685*m < 10^21) (bad : admissible m j)
    (eq : 207019730534400*(1+m+j) = 2*(103625620562685*m)+30) : False := by
    have raw : 7717019699*m+1 = 6900657684480*(1+j) := by nlinarith only [eq]
    have modEq : 6900657684480 ∣ m+5001430276859 := by
      have rel : 5001430276859*(7717019699*m+1) = 6900657684480*(5593109778*m+0) + (m+5001430276859) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 5001430276859) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid191_2_1_1 {m j : ℕ} (top : 922836609435*m < 10^21) (bad : admissible m j)
    (eq : 1844939980800*(1+m+j) = 2*(922836609435*m)+30) : False := by
    have raw : 24441269*m+1 = 61497999360*(1+j) := by nlinarith only [eq]
    have modEq : 61497999360 ∣ m+54884119709 := by
      have rel : 54884119709*(24441269*m+1) = 61497999360*(21812702*m+0) + (m+54884119709) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 54884119709) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid191_2_1_2 {m j : ℕ} (top : 176261792402085*m < 10^21) (bad : admissible m j)
    (eq : 352393145395200*(1+m+j) = 2*(176261792402085*m)+30) : False := by
    have rel : 12090 ∣ 2*(176261792402085*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 12090 ∣ 352393145395200) _
    have dv : 12090 ∣ 2*(176261792402085*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 12090 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid191_2_2_1 {m j : ℕ} (top : 54447359956665*m < 10^21) (bad : admissible m j)
    (eq : 108882207866880*(1+m+j) = 2*(54447359956665*m)+30) : False := by
    have raw : 417068215*m+1 = 3629406928896*(1+j) := by nlinarith only [eq]
    have modEq : 3629406928896 ∣ m+3286452168967 := by
      have rel : 3286452168967*(417068215*m+1) = 3629406928896*(377658049*m+0) + (m+3286452168967) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 3286452168967) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid191_3_1_1 {m j : ℕ} (top : 28607934892485*m < 10^21) (bad : admissible m j)
    (eq : 57194997350400*(1+m+j) = 2*(28607934892485*m)+30) : False := by
    have rel : 390 ∣ 2*(28607934892485*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 390 ∣ 57194997350400) _
    have dv : 390 ∣ 2*(28607934892485*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 390 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid191_3_2_1 {m j : ℕ} (top : 1687868158656615*m < 10^21) (bad : admissible m j)
    (eq : 3375458093629440*(1+m+j) = 2*(1687868158656615*m)+30) : False := by
    have rel : 390 ∣ 2*(1687868158656615*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 390 ∣ 3375458093629440) _
    have dv : 390 ∣ 2*(1687868158656615*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 390 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid191_4_1_1 {m j : ℕ} (top : 886845981667035*m < 10^21) (bad : admissible m j)
    (eq : 1773046775808000*(1+m+j) = 2*(886845981667035*m)+30) : False := by
    have raw : 21506250869*m+1 = 59101559193600*(1+j) := by nlinarith only [eq]
    have modEq : 59101559193600 ∣ m+3106788849629 := by
      have rel : 3106788849629*(21506250869*m+1) = 59101559193600*(1130518066*m+0) + (m+3106788849629) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 3106788849629) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)
private lemma sig3 {p : ℕ} (P : p.Prime) : sig (p^3) = 1+p+p^2+p^3 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=3) (f := fun i => i) P)

private lemma sig4 {p : ℕ} (P : p.Prime) : sig (p^4) = 1+p+p^2+p^3+p^4 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=4) (f := fun i => i) P)

private def coins191 : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 69, 155, 299, 589, 1121, 2301, 4485, 8835, 17763, 34751, 67735, 136183, 264615, 528333, 1048017, 2042745, 3996365, 8034797, 14773659, 26555685, 51952745, 104452361, 192057567, 320095945, 522261805, 960287835, 1984594859, 2289917145, 5953784577, 9922974295]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma cert191 : testChain 29768922885 48 31 14884461442 0 0 coins191 := by decide

set_option maxHeartbeats 2400000 in
private lemma box191 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 193 ≤ p) (hq : p+2 ≤ q)
    (e3 e4 e5 e6 e7 b c : ℕ) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 29768922885 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 59) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 191) P).mpr (by omega)))
  have cq : Nat.Coprime (29768922885*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 59) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 191) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 29768922885 = 59454259200 := by
    have ht : Nat.Prime 191 := by norm_num
    change sig (2641665*59*191) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*59) 191),
        sig_mul (by decide : Nat.Coprime 2641665 59),sigK,sig_prime (by norm_num : Nat.Prime 59),sig_prime ht]
  have div : 29768922885*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 59 * 191 * p * q ∣ 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 59 he6.ne')) (dvd_pow_self 191 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 712 ≤ p := by nlinarith only [weak]
  have minQ : 712 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 183281 := by
    by_contra! h
    have h' : 183282 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 29768922885 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 29768922885*183282*183282).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 47179885 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 29768922885 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 29768922885*712*47179886).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e3eq : e3 = 1 := by
    by_contra! h
    have more : 2 ≤ e3 := by omega
    have ex : 29768922885*p*q*19 ∣ n := by
      rw [show 29768922885*p*q*19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 59 * 191 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (pow_dvd_pow 19 more)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 59 he6.ne')) (dvd_pow_self 191 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (29768922885*19)*(p*q) ∣ n := by
      rw [show (29768922885*19)*(p*q) = 29768922885*p*q*19 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (29768922885*19) = 2972712960*(1+19+19^2) := by
      have ss : sig 1566785415 = 2972712960 := by
        change sig (1566785415*19) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1566785415 19)] at sg
        have su : sig 19 = 1+19 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+19 by decide) sg
      rw [show 29768922885*19 = 1566785415*19^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1566785415 (19^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2972712960*(1+19+19^2) < 2*(29768922885*19)) h1
  have e4eq : e4 = 1 := by
    by_contra! h
    have more : 2 ≤ e4 := by omega
    have ex : 29768922885*p*q*23 ∣ n := by
      rw [show 29768922885*p*q*23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 59 * 191 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (pow_dvd_pow 23 more)) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 59 he6.ne')) (dvd_pow_self 191 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (29768922885*23)*(p*q) ∣ n := by
      rw [show (29768922885*23)*(p*q) = 29768922885*p*q*23 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (29768922885*23) = 2477260800*(1+23+23^2) := by
      have ss : sig 1294300995 = 2477260800 := by
        change sig (1294300995*23) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1294300995 23)] at sg
        have su : sig 23 = 1+23 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+23 by decide) sg
      rw [show 29768922885*23 = 1294300995*23^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1294300995 (23^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2477260800*(1+23+23^2) < 2*(29768922885*23)) h1
  let V := 85215*31^e5*59^e6*191^e7
  let m := p^b*q^c
  have en : n = V*m := by
    unfold V m n
    rw [e3eq,e4eq]
    ring
  rw [en] at top hw hd
  clear weak lim div hn
  have lowK : 2641665 ≤ 85215*31^e5 := Nat.mul_le_mul_left 85215 (Nat.le_self_pow he5.ne' 31)
  have minV : 29768922885 ≤ V := Nat.mul_le_mul
    (Nat.mul_le_mul lowK (Nat.le_self_pow he6.ne' 59)) (Nat.le_self_pow he7.ne' 191)
  have minM : 712*712 ≤ m := Nat.mul_le_mul
    (minP.trans (Nat.le_self_pow he8.ne' _)) (minQ.trans (Nat.le_self_pow he9.ne' _))
  have bc : b+c ≤ 3 := by
    by_contra! h
    have big : 712^4 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 712) h).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left minP _) (Nat.pow_le_pow_left minQ _)
    exact (by decide : (10:ℕ)^21 ≤ 29768922885*712^4).not_gt (lt_of_le_of_lt (Nat.mul_le_mul minV big) top)
  have e5hi : e5 ≤ 4 := by
    by_contra! h
    have big : 85215*31^5*59*191 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow he6.ne' _))
      (Nat.le_self_pow he7.ne' _)
    exact (by decide : (10:ℕ)^21 ≤ 85215*31^5*59*191*(712*712)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have e6hi : e6 ≤ 3 := by
    by_contra! h
    have big : 2641665*59^4*191 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul lowK (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow he7.ne' _)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*59^4*191*(712*712)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have e7hi : e7 ≤ 3 := by
    by_contra! h
    have big : 2641665*59*191^4 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul lowK (Nat.le_self_pow he6.ne' _)) (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*59*191^4*(712*712)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have copV : V.Coprime m := by
    have c1 : V.Coprime p := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.mul_left
          · exact cp.of_dvd_left (by decide)
          · exact (cp.of_dvd_left (by decide : 31 ∣ 29768922885)).pow_left _
        · exact (cp.of_dvd_left (by decide : 59 ∣ 29768922885)).pow_left _
      · exact (cp.of_dvd_left (by decide : 191 ∣ 29768922885)).pow_left _
    have c2 : V.Coprime q := by
      have cn := cq.of_dvd_left (dvd_mul_right _ _)
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.mul_left
          · exact cn.of_dvd_left (by decide)
          · exact (cn.of_dvd_left (by decide : 31 ∣ 29768922885)).pow_left _
        · exact (cn.of_dvd_left (by decide : 59 ∣ 29768922885)).pow_left _
      · exact (cn.of_dvd_left (by decide : 191 ∣ 29768922885)).pow_left _
    exact (c1.pow_right _).mul_right (c2.pow_right _)
  have sv : sig V = 161280 * sig (31^e5) * sig (59^e6) * sig (191^e7) := by
    have ss : sig 85215 = 161280 := by
      have h := sigK
      change sig (85215*31) = _ at h
      rw [sig_mul (by decide : Nat.Coprime 85215 31)] at h
      conv_lhs at h => rhs; rw [sig_prime (by norm_num : Nat.Prime 31)]
      exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+31 by decide) h
    unfold V
    rw [sig_mul (show Nat.Coprime (85215*31^e5*59^e6) (191^e7) by
          apply Nat.Coprime.pow_right
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))),
        sig_mul (show Nat.Coprime (85215*31^e5) (59^e6) by
          apply Nat.Coprime.pow_right
          exact Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))),
        sig_mul (show Nat.Coprime 85215 (31^e5) by apply Nat.Coprime.pow_right; decide),ss]
  have mult : 12 ∣ sig (V*m) := by
    rw [sig_mul copV, sv]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have ne : sig (V*m) ≠ 2*(V*m)+30 := by
    intro eq
    obtain ⟨j,hj,bad⟩ := profileB P Q (by omega) he8 he9 bc
    change sig m = _ at hj
    rw [sig_mul copV,sv,hj] at eq
    have A : Nat.Prime 59 := by norm_num
    have T : Nat.Prime 191 := by norm_num
    have R : Nat.Prime 31 := by norm_num
    have mm : 680*680 ≤ m := le_trans (by decide) minM
    unfold V at eq top
    interval_cases e5 <;> interval_cases e6 <;> interval_cases e7
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_1_1_1 top bad eq
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_1_1_2 top bad eq
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_1_1_3 top bad eq
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_1_2_1 top bad eq
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_1_2_2 top bad eq
    · exact (by decide : (10:ℕ)^21 ≤ 64074004470293415*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 64074004470293415 mm) top)
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_1_3_1 top bad eq
    · exact (by decide : (10:ℕ)^21 ≤ 19792493527472835*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 19792493527472835 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 3780366263747311485*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 3780366263747311485 mm) top)
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_2_1_1 top bad eq
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_2_1_2 top bad eq
    · exact (by decide : (10:ℕ)^21 ≤ 33666002348798235*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 33666002348798235 mm) top)
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_2_2_1 top bad eq
    · exact (by decide : (10:ℕ)^21 ≤ 10399445751723015*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 10399445751723015 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 1986294138579095865*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 1986294138579095865 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 3212394237443235*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 3212394237443235 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 613567299351657885*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 613567299351657885 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 117191354176166656035*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 117191354176166656035 mm) top)
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_3_1_1 top bad eq
    · exact (by decide : (10:ℕ)^21 ≤ 5464115564464635*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 5464115564464635 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 1043646072812745285*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 1043646072812745285 mm) top)
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_3_2_1 top bad eq
    · exact (by decide : (10:ℕ)^21 ≤ 322382818303413465*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 322382818303413465 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 61575118295951971815*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 61575118295951971815 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 99584221360740285*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 99584221360740285 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 19020586279901394435*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 19020586279901394435 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 3632931979461166337085*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 3632931979461166337085 mm) top)
    · simp only [pow_one,sig_prime R,sig_prime A,sig_prime T,sig2 R,sig2 A,sig2 T,sig3 R,sig3 A,sig3 T,sig4 R] at eq
      exact avoid191_4_1_1 top bad eq
    · exact (by decide : (10:ℕ)^21 ≤ 169387582498403685*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 169387582498403685 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 32353028257195103835*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 32353028257195103835 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 52323912918355065*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 52323912918355065 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 9993867367405817415*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 9993867367405817415 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 1908828667174511126265*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 1908828667174511126265 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 3087110862182948835*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 3087110862182948835 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 589638174676943227485*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 589638174676943227485 mm) top)
    · exact (by decide : (10:ℕ)^21 ≤ 112620891363296156449635*(680*680)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 112620891363296156449635 mm) top)
  let M := 31^(e5-1)*59^(e6-1)*191^(e7-1)*p^b*q^c
  have em : V*m = 29768922885 * M := by
    unfold V m M
    conv_lhs => rw [← Nat.sub_add_cancel he5,← Nat.sub_add_cancel he6,← Nat.sub_add_cancel he7,pow_succ,pow_succ,pow_succ]
    ring
  rw [em] at hw hd mult ne
  have bnd : bounded 80000000 M := bound_prod (bound_prod (bound_prod
    (bound_prod (bound_pwr (by norm_num : Nat.Prime 31) (by decide) _) (bound_pwr (by norm_num : Nat.Prime 59) (by decide) _)) (bound_pwr (by norm_num : Nat.Prime 191) (by decide) _))
    (bound_pwr P (by omega) _)) (bound_pwr Q (by omega) _)
  have cp5 : p.Coprime 5 := P.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have cq5 : q.Coprime 5 := Q.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have hc5 : Nat.Coprime (5953784577*M) 5 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (cp5.pow_left _)) (cq5.pow_left _))
  have rel : 29768922885*M = 5953784577*M*5 := by ring
  have div3 : 3 ∣ 5953784577*M := dvd_mul_of_dvd_left (by decide) _
  refine concludeBand rel hc5 div3 bnd (by decide) coins191 cert191 start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  rw [rel] at mult ne
  have ho : Odd (5953784577*M) := (show Odd 5953784577 by decide).mul
    ((((((show Odd 31 by decide).pow).mul ((show Odd 59 by decide).pow)).mul ((show Odd 191 by decide).pow)).mul
      (P.odd_of_ne_two (by omega)).pow).mul (Q.odd_of_ne_two (by omega)).pow)
  rcases smallB pos h6 lo he ho mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩

set_option maxHeartbeats 1500000 in
private lemma case191 :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false), (191, 1, false)] 193 2 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩ := List.forall₂_cons_left_iff.mp hs6
  obtain ⟨⟨p7,e7⟩, _, ⟨_, rfl, he7, g7⟩, hs8, rfl⟩ := List.forall₂_cons_left_iff.mp hs7
  obtain rfl := List.forall₂_nil_left_iff.mp hs8
  obtain ⟨⟨p,b⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,hb,hq,_,Q,_,hc,_⟩
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hd
  have en : n = 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box191 p q P Q hp hq e3 e4 e5 e6 e7 b c he3 he4 he5 he6 he7 hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := case191
