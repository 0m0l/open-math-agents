import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private lemma avoid257_1_1 {m j : ℕ} (top : 35982118965*m < 10^21) (bad : admissible m j)
    (eq : 71902494720*(1+m+j) = 2*(35982118965*m)+30) : False := by
    have raw : 2058107*m+1 = 2396749824*(1+j) := by nlinarith only [eq]
    have modEq : 2396749824 ∣ m+2263441331 := by
      have rel : 2263441331*(2058107*m+1) = 2396749824*(1943634*m+0) + (m+2263441331) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 2263441331) hz top 12 (by decide)
    interval_cases z
    · have hm : m = 133308493 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 114472 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 9 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 2530058317 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 2172579 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 4926808141 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 4230686 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 5 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 7323557965 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 6288793 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 9720307789 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 8346900 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 7 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 12117057613 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 10405007 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 14513807437 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 12463114 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 5 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 16910557261 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 14521221 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 19307307085 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 16579328 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 21704056909 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 18637435 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 24100806733 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 20695542 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 26497556557 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 22753649 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2396749824 by decide)
        rw [show 2396749824*(1+j) = 2396749824+2396749824*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1400000 in
private lemma avoid257_1_2 {m j : ℕ} (top : 9247404574005*m < 10^21) (bad : admissible m j)
    (eq : 18479219834880*(1+m+j) = 2*(9247404574005*m)+30) : False := by
    have raw : 519643771*m+1 = 615973994496*(1+j) := by nlinarith only [eq]
    have modEq : 615973994496 ∣ m+390546369715 := by
      have rel : 390546369715*(519643771*m+1) = 615973994496*(329470059*m+0) + (m+390546369715) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 390546369715) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid257_2_1 {m j : ℕ} (top : 1907052305145*m < 10^21) (bad : admissible m j)
    (eq : 3812163747840*(1+m+j) = 2*(1907052305145*m)+30) : False := by
    have raw : 64695415*m+1 = 127072124928*(1+j) := by nlinarith only [eq]
    have modEq : 127072124928 ∣ m+36660555079 := by
      have rel : 36660555079*(64695415*m+1) = 127072124928*(18664753*m+0) + (m+36660555079) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 36660555079) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid257_2_2 {m j : ℕ} (top : 490112442422265*m < 10^21) (bad : admissible m j)
    (eq : 979740859023360*(1+m+j) = 2*(490112442422265*m)+30) : False := by
    have raw : 16134194039*m+1 = 32658028634112*(1+j) := by nlinarith only [eq]
    have modEq : 32658028634112 ∣ m+447288731207 := by
      have rel : 447288731207*(16134194039*m+1) = 32658028634112*(220976081*m+0) + (m+447288731207) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 447288731207) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid257_3_1 {m j : ℕ} (top : 101073772172685*m < 10^21) (bad : admissible m j)
    (eq : 202046010163200*(1+m+j) = 2*(101073772172685*m)+30) : False := by
    have raw : 3384472739*m+1 = 6734867005440*(1+j) := by nlinarith only [eq]
    have modEq : 6734867005440 ∣ m+2209895440139 := by
      have rel : 2209895440139*(3384472739*m+1) = 6734867005440*(1110538763*m+0) + (m+2209895440139) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 2209895440139) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid257_3_2 {m j : ℕ} (top : 25975959448380045*m < 10^21) (bad : admissible m j)
    (eq : 51926607736012800*(1+m+j) = 2*(25975959448380045*m)+30) : False := by
    have raw : 843705358243*m+1 = 1730886924533760*(1+j) := by nlinarith only [eq]
    have modEq : 1730886924533760 ∣ m+384769643303947 := by
      have rel : 384769643303947*(843705358243*m+1) = 1730886924533760*(187552523012*m+0) + (m+384769643303947) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 384769643303947) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid263_1_1 {m j : ℕ} (top : 36822168435*m < 10^21) (bad : admissible m j)
    (eq : 73574645760*(1+m+j) = 2*(36822168435*m)+30) : False := by
    have raw : 2323037*m+1 = 2452488192*(1+j) := by nlinarith only [eq]
    have modEq : 2452488192 ∣ m+1402008053 := by
      have rel : 1402008053*(2323037*m+1) = 2452488192*(1328005*m+0) + (m+1402008053) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 1402008053) hz top 11 (by decide)
    interval_cases z
    · have hm : m = 1050480139 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 995031 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 3502968331 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 3318068 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 7 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 5955456523 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 5641105 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 8407944715 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 7964142 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 10860432907 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 10287179 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 13312921099 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 12610216 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 8 7 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 15765409291 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 14933253 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 18217897483 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 17256290 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 20670385675 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 19579327 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 23122873867 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 21902364 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 7 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 25575362059 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 24225401 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2452488192 by decide)
        rw [show 2452488192*(1+j) = 2452488192+2452488192*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1400000 in
private lemma avoid263_1_2 {m j : ℕ} (top : 9684230298405*m < 10^21) (bad : admissible m j)
    (eq : 19350410526720*(1+m+j) = 2*(9684230298405*m)+30) : False := by
    have rel : 390 ∣ 2*(9684230298405*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 390 ∣ 19350410526720) _
    have dv : 390 ∣ 2*(9684230298405*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 390 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid263_2_1 {m j : ℕ} (top : 1951574927055*m < 10^21) (bad : admissible m j)
    (eq : 3900818718720*(1+m+j) = 2*(1951574927055*m)+30) : False := by
    have raw : 77704513*m+1 = 130027290624*(1+j) := by nlinarith only [eq]
    have modEq : 130027290624 ∣ m+72230036161 := by
      have rel : 72230036161*(77704513*m+1) = 130027290624*(43164783*m+0) + (m+72230036161) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 72230036161) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid263_2_2 {m j : ℕ} (top : 513264205815465*m < 10^21) (bad : admissible m j)
    (eq : 1025930098851840*(1+m+j) = 2*(513264205815465*m)+30) : False := by
    have rel : 390 ∣ 2*(513264205815465*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 390 ∣ 1025930098851840) _
    have dv : 390 ∣ 2*(513264205815465*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 390 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid263_3_1 {m j : ℕ} (top : 103433471133915*m < 10^21) (bad : admissible m j)
    (eq : 206744754585600*(1+m+j) = 2*(103433471133915*m)+30) : False := by
    have raw : 4072922741*m+1 = 6891491819520*(1+j) := by nlinarith only [eq]
    have modEq : 6891491819520 ∣ m+457450226141 := by
      have rel : 457450226141*(4072922741*m+1) = 6891491819520*(270356474*m+0) + (m+457450226141) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 457450226141) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid263_3_2 {m j : ℕ} (top : 27203002908219645*m < 10^21) (bad : admissible m j)
    (eq : 54374653580083200*(1+m+j) = 2*(27203002908219645*m)+30) : False := by
    have rel : 390 ∣ 2*(27203002908219645*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 390 ∣ 54374653580083200) _
    have dv : 390 ∣ 2*(27203002908219645*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 390 ∣ 30) ((Nat.dvd_add_right dv).mp rel)
private lemma sig3 {p : ℕ} (P : p.Prime) : sig (p^3) = 1+p+p^2+p^3 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=3) (f := fun i => i) P)

private def coins257 : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 69, 155, 299, 589, 1007, 2185, 3855, 8215, 15847, 31217, 63479, 119505, 237705, 468255, 952185, 1684635, 3481579, 6333765, 12218037, 24068307, 48558865, 89285655, 184523687, 312887991, 678907905, 1160713515, 2398807931, 2767855305, 7196423793, 11994039655]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma cert257 : testChain 35982118965 48 31 17991059482 0 0 coins257 := by decide

set_option maxHeartbeats 2400000 in
private lemma box257 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 259 ≤ p) (hq : p+2 ≤ q)
    (e3 e4 e5 e6 e7 b c : ℕ) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 35982118965 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 257) P).mpr (by omega)))
  have cq : Nat.Coprime (35982118965*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 257) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 35982118965 = 71902494720 := by
    have ht : Nat.Prime 257 := by norm_num
    change sig (2641665*53*257) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*53) 257),
        sig_mul (by decide : Nat.Coprime 2641665 53),sigK,sig_prime (by norm_num : Nat.Prime 53),sig_prime ht]
  have div : 35982118965*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 53 * 257 * p * q ∣ 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 257 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 1165 ≤ p := by nlinarith only [weak]
  have minQ : 1165 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 166708 := by
    by_contra! h
    have h' : 166709 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 35982118965 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 35982118965*166709*166709).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 23855434 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 35982118965 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 35982118965*1165*23855435).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e3eq : e3 = 1 := by
    by_contra! h
    have more : 2 ≤ e3 := by omega
    have ex : 35982118965*p*q*19 ∣ n := by
      rw [show 35982118965*p*q*19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 257 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (pow_dvd_pow 19 more)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 257 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (35982118965*19)*(p*q) ∣ n := by
      rw [show (35982118965*19)*(p*q) = 35982118965*p*q*19 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (35982118965*19) = 3595124736*(1+19+19^2) := by
      have ss : sig 1893795735 = 3595124736 := by
        change sig (1893795735*19) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1893795735 19)] at sg
        have su : sig 19 = 1+19 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+19 by decide) sg
      rw [show 35982118965*19 = 1893795735*19^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1893795735 (19^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 3595124736*(1+19+19^2) < 2*(35982118965*19)) h1
  have e4eq : e4 = 1 := by
    by_contra! h
    have more : 2 ≤ e4 := by omega
    have ex : 35982118965*p*q*23 ∣ n := by
      rw [show 35982118965*p*q*23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 257 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (pow_dvd_pow 23 more)) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 257 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (35982118965*23)*(p*q) ∣ n := by
      rw [show (35982118965*23)*(p*q) = 35982118965*p*q*23 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (35982118965*23) = 2995937280*(1+23+23^2) := by
      have ss : sig 1564439955 = 2995937280 := by
        change sig (1564439955*23) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1564439955 23)] at sg
        have su : sig 23 = 1+23 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+23 by decide) sg
      rw [show 35982118965*23 = 1564439955*23^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1564439955 (23^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2995937280*(1+23+23^2) < 2*(35982118965*23)) h1
  have e5eq : e5 = 1 := by
    by_contra! h
    have more : 2 ≤ e5 := by omega
    have ex : 35982118965*p*q*31 ∣ n := by
      rw [show 35982118965*p*q*31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 257 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (pow_dvd_pow 31 more)) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 257 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (35982118965*31)*(p*q) ∣ n := by
      rw [show (35982118965*31)*(p*q) = 35982118965*p*q*31 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (35982118965*31) = 2246952960*(1+31+31^2) := by
      have ss : sig 1160713515 = 2246952960 := by
        change sig (1160713515*31) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1160713515 31)] at sg
        have su : sig 31 = 1+31 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+31 by decide) sg
      rw [show 35982118965*31 = 1160713515*31^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1160713515 (31^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 31)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2246952960*(1+31+31^2) < 2*(35982118965*31)) h1
  let V := 2641665*53^e6*257^e7
  let m := p^b*q^c
  have en : n = V*m := by
    unfold V m n
    rw [e3eq,e4eq,e5eq]
    ring
  rw [en] at top hw hd
  clear weak lim div hn
  have minV : 35982118965 ≤ V := Nat.mul_le_mul
    (Nat.mul_le_mul_left 2641665 (Nat.le_self_pow he6.ne' 53)) (Nat.le_self_pow he7.ne' 257)
  have minM : 1165*1165 ≤ m := Nat.mul_le_mul
    (minP.trans (Nat.le_self_pow he8.ne' _)) (minQ.trans (Nat.le_self_pow he9.ne' _))
  have bc : b+c ≤ 3 := by
    by_contra! h
    have big : 1165^4 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 1165) h).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left minP _) (Nat.pow_le_pow_left minQ _)
    exact (by decide : (10:ℕ)^21 ≤ 35982118965*1165^4).not_gt (lt_of_le_of_lt (Nat.mul_le_mul minV big) top)
  have e6hi : e6 ≤ 3 := by
    by_contra! h
    have big : 2641665*53^4*257 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow he7.ne' _)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53^4*257*(1165*1165)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have e7hi : e7 ≤ 2 := by
    by_contra! h
    have big : 2641665*53*257^3 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_self_pow he6.ne' _)) (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53*257^3*(1165*1165)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have copV : V.Coprime m := by
    have c1 : V.Coprime p := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cp.of_dvd_left (by decide)
        · exact (cp.of_dvd_left (by decide : 53 ∣ 35982118965)).pow_left _
      · exact (cp.of_dvd_left (by decide : 257 ∣ 35982118965)).pow_left _
    have c2 : V.Coprime q := by
      have cn := cq.of_dvd_left (dvd_mul_right _ _)
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cn.of_dvd_left (by decide)
        · exact (cn.of_dvd_left (by decide : 53 ∣ 35982118965)).pow_left _
      · exact (cn.of_dvd_left (by decide : 257 ∣ 35982118965)).pow_left _
    exact (c1.pow_right _).mul_right (c2.pow_right _)
  have sv : sig V = 5160960 * sig (53^e6) * sig (257^e7) := by
    unfold V
    rw [sig_mul (show Nat.Coprime (2641665*53^e6) (257^e7) by
          apply Nat.Coprime.pow_right
          exact Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))),
        sig_mul (show Nat.Coprime 2641665 (53^e6) by apply Nat.Coprime.pow_right; decide),sigK]
  have mult : 12 ∣ sig (V*m) := by
    rw [sig_mul copV, sv]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  have ne : sig (V*m) ≠ 2*(V*m)+30 := by
    intro eq
    obtain ⟨j,hj,bad⟩ := profileB P Q (by omega) he8 he9 bc
    change sig m = _ at hj
    rw [sig_mul copV,sv,hj] at eq
    have A : Nat.Prime 53 := by norm_num
    have T : Nat.Prime 257 := by norm_num
    unfold V at eq top
    interval_cases e6 <;> interval_cases e7
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid257_1_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid257_1_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid257_2_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid257_2_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid257_3_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid257_3_2 top bad eq
  let M := 53^(e6-1)*257^(e7-1)*p^b*q^c
  have em : V*m = 35982118965 * M := by
    unfold V m M
    conv_lhs => rw [← Nat.sub_add_cancel he6,← Nat.sub_add_cancel he7,pow_succ,pow_succ]
    ring
  rw [em] at hw hd mult ne
  have bnd : bounded 80000000 M := bound_prod (bound_prod (bound_prod
    (bound_pwr (by norm_num : Nat.Prime 53) (by decide) _) (bound_pwr (by norm_num : Nat.Prime 257) (by decide) _))
    (bound_pwr P (by omega) _)) (bound_pwr Q (by omega) _)
  have cp5 : p.Coprime 5 := P.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have cq5 : q.Coprime 5 := Q.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have hc5 : Nat.Coprime (7196423793*M) 5 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide)))
      (cp5.pow_left _)) (cq5.pow_left _))
  have rel : 35982118965*M = 7196423793*M*5 := by ring
  have div3 : 3 ∣ 7196423793*M := dvd_mul_of_dvd_left (by decide) _
  refine concludeBand rel hc5 div3 bnd (by decide) coins257 cert257 start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  rw [rel] at mult ne
  have ho : Odd (7196423793*M) := (show Odd 7196423793 by decide).mul
    (((((show Odd 53 by decide).pow).mul ((show Odd 257 by decide).pow)).mul
      (P.odd_of_ne_two (by omega)).pow).mul (Q.odd_of_ne_two (by omega)).pow)
  rcases smallB pos h6 lo he ho mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩

private def coins263 : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 53, 57, 65, 69, 93, 95, 115, 155, 159, 195, 247, 263, 265, 285, 299, 345, 403, 437, 465, 589, 689, 713, 741, 789, 795, 897, 1007, 1209, 1219, 1235, 1311, 1315, 1495, 1643, 1767, 2015, 2067, 2139, 2185, 2945, 3021, 3419, 3445, 3565, 3657, 3705, 3945, 4485, 4929, 4997, 5035, 5681, 6045, 6049, 6095, 6555, 7657, 8153, 8215, 8835, 9269, 10257, 10335, 10695, 13091, 13547, 13939, 14991, 15105, 15847, 17043, 17095, 18147, 18285, 21359, 22971, 23161, 24459, 24645, 24985, 27807, 28405, 30245, 31217, 37789, 38285, 39273, 40641, 40765, 41817, 46345, 47541, 51285, 64077, 64961, 65455, 67735, 69483, 69695, 74955, 78637, 79235, 85215, 90735, 93651, 105989, 106795, 113367, 114855, 114931, 115805, 122295, 139035, 154907, 156085, 176111, 181207, 187519, 188945, 194883, 196365, 203205, 209085, 235911, 237705, 264841, 301093, 317967, 320385, 320597, 324805, 344793, 347415, 393185, 405821, 432109, 464721, 468255, 491257, 528333, 529945, 543621, 562557, 566835, 574655, 717991, 774535, 794523, 880555, 903279, 906035, 937595, 961791, 974415, 1179555, 1217463, 1296327, 1324205, 1473771, 1494103, 1505465, 1589835, 1602985, 1723965, 2013791, 2029105, 2153973, 2160545, 2323605, 2437747, 2456285, 2641665, 2718105, 2812785, 3442933, 3562861, 3589955, 3972615, 4167761, 4482309, 4516395, 4808955, 5617417, 6041373, 6087315, 6091343, 6481635, 7313241, 7368855, 7470515, 8210071, 9333883, 9938507, 10068955, 10328799, 10688583, 10769865, 12188735, 12503283, 16852251, 17214665, 17814305, 18274029, 20838805, 22411545, 24630213, 28001649, 28087085, 29815521, 30206865, 30456715, 36566205, 41050355, 46317193, 46669415, 49692535, 51643995, 53442915, 62516415, 79187459, 84261255, 91370145, 106730923, 123151065, 129200591, 138951579, 140008245, 149077605, 188831633, 231585965, 237562377, 320192769, 387601773, 395937295, 533654615, 566494899, 646002955, 694757895, 944158165, 1187811885, 1600963845, 1938008865, 2454811229, 2832474495, 7364433687, 12274056145]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma cert263 : testChain 36822168435 48 31 18411084217 0 0 coins263 := by decide

set_option maxHeartbeats 2400000 in
private lemma box263 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 265 ≤ p) (hq : p+2 ≤ q)
    (e3 e4 e5 e6 e7 b c : ℕ) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 36822168435 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 263) P).mpr (by omega)))
  have cq : Nat.Coprime (36822168435*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 263) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 36822168435 = 73574645760 := by
    have ht : Nat.Prime 263 := by norm_num
    change sig (2641665*53*263) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*53) 263),
        sig_mul (by decide : Nat.Coprime 2641665 53),sigK,sig_prime (by norm_num : Nat.Prime 53),sig_prime ht]
  have div : 36822168435*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 53 * 263 * p * q ∣ 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 263 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 1056 ≤ p := by nlinarith only [weak]
  have minQ : 1056 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 164795 := by
    by_contra! h
    have h' : 164796 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 36822168435 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 36822168435*164796*164796).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 25717379 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 36822168435 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 36822168435*1056*25717380).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e3eq : e3 = 1 := by
    by_contra! h
    have more : 2 ≤ e3 := by omega
    have ex : 36822168435*p*q*19 ∣ n := by
      rw [show 36822168435*p*q*19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 263 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (pow_dvd_pow 19 more)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 263 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (36822168435*19)*(p*q) ∣ n := by
      rw [show (36822168435*19)*(p*q) = 36822168435*p*q*19 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (36822168435*19) = 3678732288*(1+19+19^2) := by
      have ss : sig 1938008865 = 3678732288 := by
        change sig (1938008865*19) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1938008865 19)] at sg
        have su : sig 19 = 1+19 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+19 by decide) sg
      rw [show 36822168435*19 = 1938008865*19^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1938008865 (19^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 3678732288*(1+19+19^2) < 2*(36822168435*19)) h1
  have e4eq : e4 = 1 := by
    by_contra! h
    have more : 2 ≤ e4 := by omega
    have ex : 36822168435*p*q*23 ∣ n := by
      rw [show 36822168435*p*q*23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 263 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (pow_dvd_pow 23 more)) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 263 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (36822168435*23)*(p*q) ∣ n := by
      rw [show (36822168435*23)*(p*q) = 36822168435*p*q*23 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (36822168435*23) = 3065610240*(1+23+23^2) := by
      have ss : sig 1600963845 = 3065610240 := by
        change sig (1600963845*23) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1600963845 23)] at sg
        have su : sig 23 = 1+23 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+23 by decide) sg
      rw [show 36822168435*23 = 1600963845*23^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1600963845 (23^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 3065610240*(1+23+23^2) < 2*(36822168435*23)) h1
  have e5eq : e5 = 1 := by
    by_contra! h
    have more : 2 ≤ e5 := by omega
    have ex : 36822168435*p*q*31 ∣ n := by
      rw [show 36822168435*p*q*31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 263 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (pow_dvd_pow 31 more)) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 263 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (36822168435*31)*(p*q) ∣ n := by
      rw [show (36822168435*31)*(p*q) = 36822168435*p*q*31 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (36822168435*31) = 2299207680*(1+31+31^2) := by
      have ss : sig 1187811885 = 2299207680 := by
        change sig (1187811885*31) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1187811885 31)] at sg
        have su : sig 31 = 1+31 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+31 by decide) sg
      rw [show 36822168435*31 = 1187811885*31^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1187811885 (31^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 31)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2299207680*(1+31+31^2) < 2*(36822168435*31)) h1
  let V := 2641665*53^e6*263^e7
  let m := p^b*q^c
  have en : n = V*m := by
    unfold V m n
    rw [e3eq,e4eq,e5eq]
    ring
  rw [en] at top hw hd
  clear weak lim div hn
  have minV : 36822168435 ≤ V := Nat.mul_le_mul
    (Nat.mul_le_mul_left 2641665 (Nat.le_self_pow he6.ne' 53)) (Nat.le_self_pow he7.ne' 263)
  have minM : 1056*1056 ≤ m := Nat.mul_le_mul
    (minP.trans (Nat.le_self_pow he8.ne' _)) (minQ.trans (Nat.le_self_pow he9.ne' _))
  have bc : b+c ≤ 3 := by
    by_contra! h
    have big : 1056^4 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 1056) h).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left minP _) (Nat.pow_le_pow_left minQ _)
    exact (by decide : (10:ℕ)^21 ≤ 36822168435*1056^4).not_gt (lt_of_le_of_lt (Nat.mul_le_mul minV big) top)
  have e6hi : e6 ≤ 3 := by
    by_contra! h
    have big : 2641665*53^4*263 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow he7.ne' _)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53^4*263*(1056*1056)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have e7hi : e7 ≤ 2 := by
    by_contra! h
    have big : 2641665*53*263^3 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_self_pow he6.ne' _)) (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53*263^3*(1056*1056)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have copV : V.Coprime m := by
    have c1 : V.Coprime p := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cp.of_dvd_left (by decide)
        · exact (cp.of_dvd_left (by decide : 53 ∣ 36822168435)).pow_left _
      · exact (cp.of_dvd_left (by decide : 263 ∣ 36822168435)).pow_left _
    have c2 : V.Coprime q := by
      have cn := cq.of_dvd_left (dvd_mul_right _ _)
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cn.of_dvd_left (by decide)
        · exact (cn.of_dvd_left (by decide : 53 ∣ 36822168435)).pow_left _
      · exact (cn.of_dvd_left (by decide : 263 ∣ 36822168435)).pow_left _
    exact (c1.pow_right _).mul_right (c2.pow_right _)
  have sv : sig V = 5160960 * sig (53^e6) * sig (263^e7) := by
    unfold V
    rw [sig_mul (show Nat.Coprime (2641665*53^e6) (263^e7) by
          apply Nat.Coprime.pow_right
          exact Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))),
        sig_mul (show Nat.Coprime 2641665 (53^e6) by apply Nat.Coprime.pow_right; decide),sigK]
  have mult : 12 ∣ sig (V*m) := by
    rw [sig_mul copV, sv]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  have ne : sig (V*m) ≠ 2*(V*m)+30 := by
    intro eq
    obtain ⟨j,hj,bad⟩ := profileB P Q (by omega) he8 he9 bc
    change sig m = _ at hj
    rw [sig_mul copV,sv,hj] at eq
    have A : Nat.Prime 53 := by norm_num
    have T : Nat.Prime 263 := by norm_num
    unfold V at eq top
    interval_cases e6 <;> interval_cases e7
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid263_1_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid263_1_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid263_2_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid263_2_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid263_3_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid263_3_2 top bad eq
  let M := 53^(e6-1)*263^(e7-1)*p^b*q^c
  have em : V*m = 36822168435 * M := by
    unfold V m M
    conv_lhs => rw [← Nat.sub_add_cancel he6,← Nat.sub_add_cancel he7,pow_succ,pow_succ]
    ring
  rw [em] at hw hd mult ne
  have bnd : bounded 80000000 M := bound_prod (bound_prod (bound_prod
    (bound_pwr (by norm_num : Nat.Prime 53) (by decide) _) (bound_pwr (by norm_num : Nat.Prime 263) (by decide) _))
    (bound_pwr P (by omega) _)) (bound_pwr Q (by omega) _)
  have cp5 : p.Coprime 5 := P.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have cq5 : q.Coprime 5 := Q.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have hc5 : Nat.Coprime (7364433687*M) 5 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide)))
      (cp5.pow_left _)) (cq5.pow_left _))
  have rel : 36822168435*M = 7364433687*M*5 := by ring
  have div3 : 3 ∣ 7364433687*M := dvd_mul_of_dvd_left (by decide) _
  refine concludeBand rel hc5 div3 bnd (by decide) coins263 cert263 start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  rw [rel] at mult ne
  have ho : Odd (7364433687*M) := (show Odd 7364433687 by decide).mul
    (((((show Odd 53 by decide).pow).mul ((show Odd 263 by decide).pow)).mul
      (P.odd_of_ne_two (by omega)).pow).mul (Q.odd_of_ne_two (by omega)).pow)
  rcases smallB pos h6 lo he ho mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩

set_option maxHeartbeats 1500000 in
private lemma case257 :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (257, 1, false)] 259 2 (10 ^ 21) := by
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
  have en : n = 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box257 p q P Q hp hq e3 e4 e5 e6 e7 b c he3 he4 he5 he6 he7 hb hc top hw hd

set_option maxHeartbeats 1500000 in
private lemma case263 :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (263, 1, false)] 265 2 (10 ^ 21) := by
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
  have en : n = 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box263 p q P Q hp hq e3 e4 e5 e6 e7 b c he3 he4 he5 he6 he7 hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := ⟨case257,case263⟩
