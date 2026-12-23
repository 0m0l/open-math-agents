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
private lemma avoid239_1_1 {m j : ℕ} (top : 33461970555*m < 10^21) (bad : admissible m j)
    (eq : 66886041600*(1+m+j) = 2*(33461970555*m)+30) : False := by
    have raw : 1263317*m+1 = 2229534720*(1+j) := by nlinarith only [eq]
    have modEq : 2229534720 ∣ m+557695613 := by
      have rel : 557695613*(1263317*m+1) = 2229534720*(316006*m+0) + (m+557695613) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 557695613) hz top 13 (by decide)
    interval_cases z
    · have hm : m = 1671839107 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 947310 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 3901373827 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 2210627 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 6130908547 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 3473944 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 5 17 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 8360443267 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 4737261 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 10589977987 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 6000578 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 12819512707 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 7263895 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 15049047427 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 8527212 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 5 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 17278582147 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 9790529 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 19508116867 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 11053846 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 21737651587 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 12317163 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 23967186307 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 13580480 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 5 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 26196721027 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 14843797 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 28426255747 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 16107114 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2229534720 by decide)
        rw [show 2229534720*(1+j) = 2229534720+2229534720*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 4 (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1400000 in
private lemma avoid239_1_2 {m j : ℕ} (top : 7997410962645*m < 10^21) (bad : admissible m j)
    (eq : 15986042634240*(1+m+j) = 2*(7997410962645*m)+30) : False := by
    have rel : 570 ∣ 2*(7997410962645*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 570 ∣ 15986042634240) _
    have dv : 570 ∣ 2*(7997410962645*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 570 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid239_2_1 {m j : ℕ} (top : 1773484439415*m < 10^21) (bad : admissible m j)
    (eq : 3546198835200*(1+m+j) = 2*(1773484439415*m)+30) : False := by
    have raw : 25668121*m+1 = 118206627840*(1+j) := by nlinarith only [eq]
    have modEq : 118206627840 ∣ m+85121569321 := by
      have rel : 85121569321*(25668121*m+1) = 118206627840*(18483826*m+0) + (m+85121569321) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 85121569321) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid239_2_2 {m j : ℕ} (top : 423862781020185*m < 10^21) (bad : admissible m j)
    (eq : 847556297441280*(1+m+j) = 2*(423862781020185*m)+30) : False := by
    have rel : 570 ∣ 2*(423862781020185*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 570 ∣ 847556297441280) _
    have dv : 570 ∣ 2*(423862781020185*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 570 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid239_3_1 {m j : ℕ} (top : 93994675288995*m < 10^21) (bad : admissible m j)
    (eq : 187949776896000*(1+m+j) = 2*(93994675288995*m)+30) : False := by
    have raw : 1319122733*m+1 = 6264992563200*(1+j) := by nlinarith only [eq]
    have modEq : 6264992563200 ∣ m+1932014661797 := by
      have rel : 1932014661797*(1319122733*m+1) = 6264992563200*(406794491*m+0) + (m+1932014661797) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 1932014661797) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid239_3_2 {m j : ℕ} (top : 22464727394069805*m < 10^21) (bad : admissible m j)
    (eq : 44920779802214400*(1+m+j) = 2*(22464727394069805*m)+30) : False := by
    have rel : 570 ∣ 2*(22464727394069805*m)+30 := eq ▸ dvd_mul_of_dvd_left (by decide : 570 ∣ 44920779802214400) _
    have dv : 570 ∣ 2*(22464727394069805*m) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 570 ∣ 30) ((Nat.dvd_add_right dv).mp rel)

set_option maxHeartbeats 1400000 in
private lemma avoid241_1_1 {m j : ℕ} (top : 33741987045*m < 10^21) (bad : admissible m j)
    (eq : 67443425280*(1+m+j) = 2*(33741987045*m)+30) : False := by
    have raw : 1351627*m+1 = 2248114176*(1+j) := by nlinarith only [eq]
    have modEq : 2248114176 ∣ m+1498615267 := by
      have rel : 1498615267*(1351627*m+1) = 2248114176*(901008*m+0) + (m+1498615267) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 1498615267) hz top 13 (by decide)
    interval_cases z
    · have hm : m = 749498909 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 450618 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 5 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 2997613085 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 1802245 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 5245727261 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 3153872 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 7493841437 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 4505499 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 9741955613 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 5857126 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 11990069789 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 7208753 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 14238183965 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 8560380 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 7 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 16486298141 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 9912007 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 18734412317 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 11263634 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 20982526493 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 12615261 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 23230640669 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 13966888 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 25478754845 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 15318515 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 27726869021 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 16670142 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2248114176 by decide)
        rw [show 2248114176*(1+j) = 2248114176+2248114176*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 25 4 (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1400000 in
private lemma avoid241_1_2 {m j : ℕ} (top : 8131818877845*m < 10^21) (bad : admissible m j)
    (eq : 16254144184320*(1+m+j) = 2*(8131818877845*m)+30) : False := by
    have raw : 316452379*m+1 = 541804806144*(1+j) := by nlinarith only [eq]
    have modEq : 541804806144 ∣ m+114345655315 := by
      have rel : 114345655315*(316452379*m+1) = 541804806144*(66785961*m+0) + (m+114345655315) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 114345655315) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid241_2_1 {m j : ℕ} (top : 1788325313385*m < 10^21) (bad : admissible m j)
    (eq : 3575750492160*(1+m+j) = 2*(1788325313385*m)+30) : False := by
    have raw : 30004487*m+1 = 119191683072*(1+j) := by nlinarith only [eq]
    have modEq : 119191683072 ∣ m+32468830391 := by
      have rel : 32468830391*(30004487*m+1) = 119191683072*(8173478*m+0) + (m+32468830391) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 32468830391) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid241_2_2 {m j : ℕ} (top : 430986400525785*m < 10^21) (bad : admissible m j)
    (eq : 861770644439040*(1+m+j) = 2*(430986400525785*m)+30) : False := by
    have raw : 6738553751*m+1 = 28725688147968*(1+j) := by nlinarith only [eq]
    have modEq : 28725688147968 ∣ m+13999917483047 := by
      have rel : 13999917483047*(6738553751*m+1) = 28725688147968*(3284140522*m+0) + (m+13999917483047) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 13999917483047) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid241_3_1 {m j : ℕ} (top : 94781241609405*m < 10^21) (bad : admissible m j)
    (eq : 189516025036800*(1+m+j) = 2*(94781241609405*m)+30) : False := by
    have raw : 1548606067*m+1 = 6317200834560*(1+j) := by nlinarith only [eq]
    have modEq : 6317200834560 ∣ m+2474674838203 := by
      have rel : 2474674838203*(1548606067*m+1) = 6317200834560*(606644710*m+0) + (m+2474674838203) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 2474674838203) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid241_3_2 {m j : ℕ} (top : 22842279227866605*m < 10^21) (bad : admissible m j)
    (eq : 45674145157939200*(1+m+j) = 2*(22842279227866605*m)+30) : False := by
    have raw : 347109926467*m+1 = 1522471505264640*(1+j) := by nlinarith only [eq]
    have modEq : 1522471505264640 ∣ m+703877200303723 := by
      have rel : 703877200303723*(347109926467*m+1) = 1522471505264640*(160477724801*m+0) + (m+703877200303723) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 703877200303723) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid251_1_1 {m j : ℕ} (top : 35142069495*m < 10^21) (bad : admissible m j)
    (eq : 70230343680*(1+m+j) = 2*(35142069495*m)+30) : False := by
    have raw : 1793177*m+1 = 2341011456*(1+j) := by nlinarith only [eq]
    have modEq : 2341011456 ∣ m+2220505001 := by
      have rel : 2220505001*(1793177*m+1) = 2341011456*(1700871*m+0) + (m+2220505001) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 2220505001) hz top 13 (by decide)
    interval_cases z
    · have hm : m = 120506455 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 92305 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 2461517911 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 1885482 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 4802529367 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 3678659 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 7143540823 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 5471836 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 7 5 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 9484552279 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 7265013 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 11825563735 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 9058190 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 14166575191 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 10851367 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 16507586647 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 12644544 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 3 9 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 18848598103 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 14437721 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 21189609559 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 16230898 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 4 4 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 23530621015 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 18024075 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 25871632471 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 19817252 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 8 3 (by decide) (by decide) (by decide) (by decide)
    · have hm : m = 28212643927 := Nat.add_right_cancel (hz.trans (by decide))
      rw [hm] at raw bad
      have hj : j = 21610429 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2341011456 by decide)
        rw [show 2341011456*(1+j) = 2341011456+2341011456*j by ring] at raw
        exact Nat.add_left_cancel (raw.symm.trans (by decide))
      rw [hj] at bad
      exact noRoot bad 2 2 (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1400000 in
private lemma avoid251_1_2 {m j : ℕ} (top : 8820659443245*m < 10^21) (bad : admissible m j)
    (eq : 17628094955520*(1+m+j) = 2*(8820659443245*m)+30) : False := by
    have raw : 440797699*m+1 = 587603165184*(1+j) := by nlinarith only [eq]
    have modEq : 587603165184 ∣ m+473535410347 := by
      have rel : 473535410347*(440797699*m+1) = 587603165184*(355228378*m+0) + (m+473535410347) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 473535410347) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid251_2_1 {m j : ℕ} (top : 1862529683235*m < 10^21) (bad : admissible m j)
    (eq : 3723508776960*(1+m+j) = 2*(1862529683235*m)+30) : False := by
    have raw : 51686317*m+1 = 124116959232*(1+j) := by nlinarith only [eq]
    have modEq : 124116959232 ∣ m+685633573 := by
      have rel : 685633573*(51686317*m+1) = 124116959232*(285520*m+0) + (m+685633573) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 685633573) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid251_2_2 {m j : ℕ} (top : 467494950491985*m < 10^21) (bad : admissible m j)
    (eq : 934615478845440*(1+m+j) = 2*(467494950491985*m)+30) : False := by
    have raw : 12480737951*m+1 = 31153849294848*(1+j) := by nlinarith only [eq]
    have modEq : 31153849294848 ∣ m+26813863504223 := by
      have rel : 26813863504223*(12480737951*m+1) = 31153849294848*(10742069164*m+0) + (m+26813863504223) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 26813863504223) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid251_3_1 {m j : ℕ} (top : 98714073211455*m < 10^21) (bad : admissible m j)
    (eq : 197347265740800*(1+m+j) = 2*(98714073211455*m)+30) : False := by
    have raw : 2696022737*m+1 = 6578242191360*(1+j) := by nlinarith only [eq]
    have modEq : 6578242191360 ∣ m+725177634353 := by
      have rel : 725177634353*(2696022737*m+1) = 6578242191360*(297206356*m+0) + (m+725177634353) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 725177634353) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)

set_option maxHeartbeats 1400000 in
private lemma avoid251_3_2 {m j : ℕ} (top : 24777232376075205*m < 10^21) (bad : admissible m j)
    (eq : 49534946825011200*(1+m+j) = 2*(24777232376075205*m)+30) : False := by
    have raw : 650597571307*m+1 = 1651164894167040*(1+j) := by nlinarith only [eq]
    have modEq : 1651164894167040 ∣ m+1272874345086403 := by
      have rel : 1272874345086403*(650597571307*m+1) = 1651164894167040*(501542250818*m+0) + (m+1272874345086403) := by ring
      rw [raw] at rel
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
        (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    obtain ⟨z,hz⟩ := modEq
    obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 1272874345086403) hz top 0 (by decide)
    exact (by decide : ¬ 1 ≤ 0) (lo.trans hi)
private lemma sig3 {p : ℕ} (P : p.Prime) : sig (p^3) = 1+p+p^2+p^3 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=3) (f := fun i => i) P)

private def coins239 : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 69, 155, 299, 589, 1195, 2185, 4541, 8835, 17043, 31217, 65455, 115805, 240673, 481585, 903279, 1830023, 3610095, 6788795, 11362299, 22382589, 46931235, 83032185, 171599849, 290973657, 631357935, 1079418405, 2230798037, 2573997735, 6692394111, 11153990185]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma cert239 : testChain 33461970555 48 31 16730985277 0 0 coins239 := by decide

set_option maxHeartbeats 2400000 in
private lemma box239 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 241 ≤ p) (hq : p+2 ≤ q)
    (e3 e4 e5 e6 e7 b c : ℕ) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 33461970555 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 239) P).mpr (by omega)))
  have cq : Nat.Coprime (33461970555*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 239) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 33461970555 = 66886041600 := by
    have ht : Nat.Prime 239 := by norm_num
    change sig (2641665*53*239) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*53) 239),
        sig_mul (by decide : Nat.Coprime 2641665 53),sigK,sig_prime (by norm_num : Nat.Prime 53),sig_prime ht]
  have div : 33461970555*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239 * p * q ∣ 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 239 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 1765 ≤ p := by nlinarith only [weak]
  have minQ : 1765 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 172871 := by
    by_contra! h
    have h' : 172872 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 33461970555 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 33461970555*172872*172872).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 16931825 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 33461970555 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 33461970555*1765*16931826).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e3eq : e3 = 1 := by
    by_contra! h
    have more : 2 ≤ e3 := by omega
    have ex : 33461970555*p*q*19 ∣ n := by
      rw [show 33461970555*p*q*19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 239 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (pow_dvd_pow 19 more)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 239 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (33461970555*19)*(p*q) ∣ n := by
      rw [show (33461970555*19)*(p*q) = 33461970555*p*q*19 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (33461970555*19) = 3344302080*(1+19+19^2) := by
      have ss : sig 1761156345 = 3344302080 := by
        change sig (1761156345*19) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1761156345 19)] at sg
        have su : sig 19 = 1+19 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+19 by decide) sg
      rw [show 33461970555*19 = 1761156345*19^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1761156345 (19^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 3344302080*(1+19+19^2) < 2*(33461970555*19)) h1
  have e4eq : e4 = 1 := by
    by_contra! h
    have more : 2 ≤ e4 := by omega
    have ex : 33461970555*p*q*23 ∣ n := by
      rw [show 33461970555*p*q*23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 239 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (pow_dvd_pow 23 more)) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 239 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (33461970555*23)*(p*q) ∣ n := by
      rw [show (33461970555*23)*(p*q) = 33461970555*p*q*23 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (33461970555*23) = 2786918400*(1+23+23^2) := by
      have ss : sig 1454868285 = 2786918400 := by
        change sig (1454868285*23) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1454868285 23)] at sg
        have su : sig 23 = 1+23 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+23 by decide) sg
      rw [show 33461970555*23 = 1454868285*23^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1454868285 (23^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2786918400*(1+23+23^2) < 2*(33461970555*23)) h1
  have e5eq : e5 = 1 := by
    by_contra! h
    have more : 2 ≤ e5 := by omega
    have ex : 33461970555*p*q*31 ∣ n := by
      rw [show 33461970555*p*q*31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 239 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (pow_dvd_pow 31 more)) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 239 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (33461970555*31)*(p*q) ∣ n := by
      rw [show (33461970555*31)*(p*q) = 33461970555*p*q*31 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (33461970555*31) = 2090188800*(1+31+31^2) := by
      have ss : sig 1079418405 = 2090188800 := by
        change sig (1079418405*31) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1079418405 31)] at sg
        have su : sig 31 = 1+31 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+31 by decide) sg
      rw [show 33461970555*31 = 1079418405*31^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1079418405 (31^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 31)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2090188800*(1+31+31^2) < 2*(33461970555*31)) h1
  let V := 2641665*53^e6*239^e7
  let m := p^b*q^c
  have en : n = V*m := by
    unfold V m n
    rw [e3eq,e4eq,e5eq]
    ring
  rw [en] at top hw hd
  clear weak lim div hn
  have minV : 33461970555 ≤ V := Nat.mul_le_mul
    (Nat.mul_le_mul_left 2641665 (Nat.le_self_pow he6.ne' 53)) (Nat.le_self_pow he7.ne' 239)
  have minM : 1765*1765 ≤ m := Nat.mul_le_mul
    (minP.trans (Nat.le_self_pow he8.ne' _)) (minQ.trans (Nat.le_self_pow he9.ne' _))
  have bc : b+c ≤ 3 := by
    by_contra! h
    have big : 1765^4 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 1765) h).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left minP _) (Nat.pow_le_pow_left minQ _)
    exact (by decide : (10:ℕ)^21 ≤ 33461970555*1765^4).not_gt (lt_of_le_of_lt (Nat.mul_le_mul minV big) top)
  have e6hi : e6 ≤ 3 := by
    by_contra! h
    have big : 2641665*53^4*239 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow he7.ne' _)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53^4*239*(1765*1765)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have e7hi : e7 ≤ 2 := by
    by_contra! h
    have big : 2641665*53*239^3 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_self_pow he6.ne' _)) (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53*239^3*(1765*1765)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have copV : V.Coprime m := by
    have c1 : V.Coprime p := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cp.of_dvd_left (by decide)
        · exact (cp.of_dvd_left (by decide : 53 ∣ 33461970555)).pow_left _
      · exact (cp.of_dvd_left (by decide : 239 ∣ 33461970555)).pow_left _
    have c2 : V.Coprime q := by
      have cn := cq.of_dvd_left (dvd_mul_right _ _)
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cn.of_dvd_left (by decide)
        · exact (cn.of_dvd_left (by decide : 53 ∣ 33461970555)).pow_left _
      · exact (cn.of_dvd_left (by decide : 239 ∣ 33461970555)).pow_left _
    exact (c1.pow_right _).mul_right (c2.pow_right _)
  have sv : sig V = 5160960 * sig (53^e6) * sig (239^e7) := by
    unfold V
    rw [sig_mul (show Nat.Coprime (2641665*53^e6) (239^e7) by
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
    have T : Nat.Prime 239 := by norm_num
    unfold V at eq top
    interval_cases e6 <;> interval_cases e7
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid239_1_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid239_1_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid239_2_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid239_2_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid239_3_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid239_3_2 top bad eq
  let M := 53^(e6-1)*239^(e7-1)*p^b*q^c
  have em : V*m = 33461970555 * M := by
    unfold V m M
    conv_lhs => rw [← Nat.sub_add_cancel he6,← Nat.sub_add_cancel he7,pow_succ,pow_succ]
    ring
  rw [em] at hw hd mult ne
  have bnd : bounded 80000000 M := bound_prod (bound_prod (bound_prod
    (bound_pwr (by norm_num : Nat.Prime 53) (by decide) _) (bound_pwr (by norm_num : Nat.Prime 239) (by decide) _))
    (bound_pwr P (by omega) _)) (bound_pwr Q (by omega) _)
  have cp5 : p.Coprime 5 := P.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have cq5 : q.Coprime 5 := Q.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have hc5 : Nat.Coprime (6692394111*M) 5 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide)))
      (cp5.pow_left _)) (cq5.pow_left _))
  have rel : 33461970555*M = 6692394111*M*5 := by ring
  have div3 : 3 ∣ 6692394111*M := dvd_mul_of_dvd_left (by decide) _
  refine concludeBand rel hc5 div3 bnd (by decide) coins239 cert239 start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  rw [rel] at mult ne
  have ho : Odd (6692394111*M) := (show Odd 6692394111 by decide).mul
    (((((show Odd 53 by decide).pow).mul ((show Odd 239 by decide).pow)).mul
      (P.odd_of_ne_two (by omega)).pow).mul (Q.odd_of_ne_two (by omega)).pow)
  rcases smallB pos h6 lo he ho mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩

private def coins241 : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 69, 155, 299, 589, 1007, 2185, 3705, 7657, 15665, 31217, 59527, 115805, 237705, 468255, 903279, 1845337, 3640305, 6845605, 11457381, 22569891, 47323965, 83727015, 173035831, 293408583, 636641265, 1088451195, 2249465803, 2595537465, 6748397409, 11247329015]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma cert241 : testChain 33741987045 48 31 16870993522 0 0 coins241 := by decide

set_option maxHeartbeats 2400000 in
private lemma box241 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 243 ≤ p) (hq : p+2 ≤ q)
    (e3 e4 e5 e6 e7 b c : ℕ) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 33741987045 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 241) P).mpr (by omega)))
  have cq : Nat.Coprime (33741987045*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 241) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 33741987045 = 67443425280 := by
    have ht : Nat.Prime 241 := by norm_num
    change sig (2641665*53*241) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*53) 241),
        sig_mul (by decide : Nat.Coprime 2641665 53),sigK,sig_prime (by norm_num : Nat.Prime 53),sig_prime ht]
  have div : 33741987045*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241 * p * q ∣ 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 241 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 1664 ≤ p := by nlinarith only [weak]
  have minQ : 1664 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 172153 := by
    by_contra! h
    have h' : 172154 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 33741987045 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 33741987045*172154*172154).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 17810496 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 33741987045 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 33741987045*1664*17810497).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e3eq : e3 = 1 := by
    by_contra! h
    have more : 2 ≤ e3 := by omega
    have ex : 33741987045*p*q*19 ∣ n := by
      rw [show 33741987045*p*q*19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 241 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (pow_dvd_pow 19 more)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 241 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (33741987045*19)*(p*q) ∣ n := by
      rw [show (33741987045*19)*(p*q) = 33741987045*p*q*19 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (33741987045*19) = 3372171264*(1+19+19^2) := by
      have ss : sig 1775894055 = 3372171264 := by
        change sig (1775894055*19) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1775894055 19)] at sg
        have su : sig 19 = 1+19 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+19 by decide) sg
      rw [show 33741987045*19 = 1775894055*19^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1775894055 (19^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 3372171264*(1+19+19^2) < 2*(33741987045*19)) h1
  have e4eq : e4 = 1 := by
    by_contra! h
    have more : 2 ≤ e4 := by omega
    have ex : 33741987045*p*q*23 ∣ n := by
      rw [show 33741987045*p*q*23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 241 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (pow_dvd_pow 23 more)) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 241 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (33741987045*23)*(p*q) ∣ n := by
      rw [show (33741987045*23)*(p*q) = 33741987045*p*q*23 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (33741987045*23) = 2810142720*(1+23+23^2) := by
      have ss : sig 1467042915 = 2810142720 := by
        change sig (1467042915*23) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1467042915 23)] at sg
        have su : sig 23 = 1+23 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+23 by decide) sg
      rw [show 33741987045*23 = 1467042915*23^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1467042915 (23^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2810142720*(1+23+23^2) < 2*(33741987045*23)) h1
  have e5eq : e5 = 1 := by
    by_contra! h
    have more : 2 ≤ e5 := by omega
    have ex : 33741987045*p*q*31 ∣ n := by
      rw [show 33741987045*p*q*31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 241 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (pow_dvd_pow 31 more)) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 241 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (33741987045*31)*(p*q) ∣ n := by
      rw [show (33741987045*31)*(p*q) = 33741987045*p*q*31 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (33741987045*31) = 2107607040*(1+31+31^2) := by
      have ss : sig 1088451195 = 2107607040 := by
        change sig (1088451195*31) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1088451195 31)] at sg
        have su : sig 31 = 1+31 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+31 by decide) sg
      rw [show 33741987045*31 = 1088451195*31^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1088451195 (31^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 31)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2107607040*(1+31+31^2) < 2*(33741987045*31)) h1
  let V := 2641665*53^e6*241^e7
  let m := p^b*q^c
  have en : n = V*m := by
    unfold V m n
    rw [e3eq,e4eq,e5eq]
    ring
  rw [en] at top hw hd
  clear weak lim div hn
  have minV : 33741987045 ≤ V := Nat.mul_le_mul
    (Nat.mul_le_mul_left 2641665 (Nat.le_self_pow he6.ne' 53)) (Nat.le_self_pow he7.ne' 241)
  have minM : 1664*1664 ≤ m := Nat.mul_le_mul
    (minP.trans (Nat.le_self_pow he8.ne' _)) (minQ.trans (Nat.le_self_pow he9.ne' _))
  have bc : b+c ≤ 3 := by
    by_contra! h
    have big : 1664^4 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 1664) h).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left minP _) (Nat.pow_le_pow_left minQ _)
    exact (by decide : (10:ℕ)^21 ≤ 33741987045*1664^4).not_gt (lt_of_le_of_lt (Nat.mul_le_mul minV big) top)
  have e6hi : e6 ≤ 3 := by
    by_contra! h
    have big : 2641665*53^4*241 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow he7.ne' _)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53^4*241*(1664*1664)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have e7hi : e7 ≤ 2 := by
    by_contra! h
    have big : 2641665*53*241^3 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_self_pow he6.ne' _)) (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53*241^3*(1664*1664)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have copV : V.Coprime m := by
    have c1 : V.Coprime p := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cp.of_dvd_left (by decide)
        · exact (cp.of_dvd_left (by decide : 53 ∣ 33741987045)).pow_left _
      · exact (cp.of_dvd_left (by decide : 241 ∣ 33741987045)).pow_left _
    have c2 : V.Coprime q := by
      have cn := cq.of_dvd_left (dvd_mul_right _ _)
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cn.of_dvd_left (by decide)
        · exact (cn.of_dvd_left (by decide : 53 ∣ 33741987045)).pow_left _
      · exact (cn.of_dvd_left (by decide : 241 ∣ 33741987045)).pow_left _
    exact (c1.pow_right _).mul_right (c2.pow_right _)
  have sv : sig V = 5160960 * sig (53^e6) * sig (241^e7) := by
    unfold V
    rw [sig_mul (show Nat.Coprime (2641665*53^e6) (241^e7) by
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
    have T : Nat.Prime 241 := by norm_num
    unfold V at eq top
    interval_cases e6 <;> interval_cases e7
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid241_1_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid241_1_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid241_2_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid241_2_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid241_3_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid241_3_2 top bad eq
  let M := 53^(e6-1)*241^(e7-1)*p^b*q^c
  have em : V*m = 33741987045 * M := by
    unfold V m M
    conv_lhs => rw [← Nat.sub_add_cancel he6,← Nat.sub_add_cancel he7,pow_succ,pow_succ]
    ring
  rw [em] at hw hd mult ne
  have bnd : bounded 80000000 M := bound_prod (bound_prod (bound_prod
    (bound_pwr (by norm_num : Nat.Prime 53) (by decide) _) (bound_pwr (by norm_num : Nat.Prime 241) (by decide) _))
    (bound_pwr P (by omega) _)) (bound_pwr Q (by omega) _)
  have cp5 : p.Coprime 5 := P.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have cq5 : q.Coprime 5 := Q.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have hc5 : Nat.Coprime (6748397409*M) 5 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide)))
      (cp5.pow_left _)) (cq5.pow_left _))
  have rel : 33741987045*M = 6748397409*M*5 := by ring
  have div3 : 3 ∣ 6748397409*M := dvd_mul_of_dvd_left (by decide) _
  refine concludeBand rel hc5 div3 bnd (by decide) coins241 cert241 start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  rw [rel] at mult ne
  have ho : Odd (6748397409*M) := (show Odd 6748397409 by decide).mul
    (((((show Odd 53 by decide).pow).mul ((show Odd 241 by decide).pow)).mul
      (P.odd_of_ne_two (by omega)).pow).mul (Q.odd_of_ne_two (by omega)).pow)
  rcases smallB pos h6 lo he ho mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩

private def coins251 : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 69, 155, 299, 589, 1007, 2185, 3765, 7781, 15847, 31217, 61997, 116715, 237705, 468255, 929955, 1645305, 3400297, 6185895, 11932791, 23506401, 47425195, 87201165, 180215741, 305583213, 663057915, 1133615145, 2342804633, 2703236115, 7028413899, 11714023165]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private lemma cert251 : testChain 35142069495 48 31 17571034747 0 0 coins251 := by decide

set_option maxHeartbeats 2400000 in
private lemma box251 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 253 ≤ p) (hq : p+2 ≤ q)
    (e3 e4 e5 e6 e7 b c : ℕ) (he3 : 0 < e3) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 35142069495 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 251) P).mpr (by omega)))
  have cq : Nat.Coprime (35142069495*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 53) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 251) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 35142069495 = 70230343680 := by
    have ht : Nat.Prime 251 := by norm_num
    change sig (2641665*53*251) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*53) 251),
        sig_mul (by decide : Nat.Coprime 2641665 53),sigK,sig_prime (by norm_num : Nat.Prime 53),sig_prime ht]
  have div : 35142069495*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 53 * 251 * p * q ∣ 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 251 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 1306 ≤ p := by nlinarith only [weak]
  have minQ : 1306 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 168688 := by
    by_contra! h
    have h' : 168689 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 35142069495 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 35142069495*168689*168689).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 21788608 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 35142069495 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 35142069495*1306*21788609).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e3eq : e3 = 1 := by
    by_contra! h
    have more : 2 ≤ e3 := by omega
    have ex : 35142069495*p*q*19 ∣ n := by
      rw [show 35142069495*p*q*19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 251 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (pow_dvd_pow 19 more)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 251 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (35142069495*19)*(p*q) ∣ n := by
      rw [show (35142069495*19)*(p*q) = 35142069495*p*q*19 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (35142069495*19) = 3511517184*(1+19+19^2) := by
      have ss : sig 1849582605 = 3511517184 := by
        change sig (1849582605*19) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1849582605 19)] at sg
        have su : sig 19 = 1+19 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+19 by decide) sg
      rw [show 35142069495*19 = 1849582605*19^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1849582605 (19^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 3511517184*(1+19+19^2) < 2*(35142069495*19)) h1
  have e4eq : e4 = 1 := by
    by_contra! h
    have more : 2 ≤ e4 := by omega
    have ex : 35142069495*p*q*23 ∣ n := by
      rw [show 35142069495*p*q*23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 251 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (pow_dvd_pow 23 more)) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 251 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (35142069495*23)*(p*q) ∣ n := by
      rw [show (35142069495*23)*(p*q) = 35142069495*p*q*23 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (35142069495*23) = 2926264320*(1+23+23^2) := by
      have ss : sig 1527916065 = 2926264320 := by
        change sig (1527916065*23) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1527916065 23)] at sg
        have su : sig 23 = 1+23 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+23 by decide) sg
      rw [show 35142069495*23 = 1527916065*23^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1527916065 (23^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2926264320*(1+23+23^2) < 2*(35142069495*23)) h1
  have e5eq : e5 = 1 := by
    by_contra! h
    have more : 2 ≤ e5 := by omega
    have ex : 35142069495*p*q*31 ∣ n := by
      rw [show 35142069495*p*q*31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 251 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_pow_self 19 he3.ne')) (dvd_pow_self 23 he4.ne')) (pow_dvd_pow 31 more)) (dvd_pow_self 53 he6.ne')) (dvd_pow_self 251 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (35142069495*31)*(p*q) ∣ n := by
      rw [show (35142069495*31)*(p*q) = 35142069495*p*q*31 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (35142069495*31) = 2194698240*(1+31+31^2) := by
      have ss : sig 1133615145 = 2194698240 := by
        change sig (1133615145*31) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1133615145 31)] at sg
        have su : sig 31 = 1+31 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+31 by decide) sg
      rw [show 35142069495*31 = 1133615145*31^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1133615145 (31^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 31)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2194698240*(1+31+31^2) < 2*(35142069495*31)) h1
  let V := 2641665*53^e6*251^e7
  let m := p^b*q^c
  have en : n = V*m := by
    unfold V m n
    rw [e3eq,e4eq,e5eq]
    ring
  rw [en] at top hw hd
  clear weak lim div hn
  have minV : 35142069495 ≤ V := Nat.mul_le_mul
    (Nat.mul_le_mul_left 2641665 (Nat.le_self_pow he6.ne' 53)) (Nat.le_self_pow he7.ne' 251)
  have minM : 1306*1306 ≤ m := Nat.mul_le_mul
    (minP.trans (Nat.le_self_pow he8.ne' _)) (minQ.trans (Nat.le_self_pow he9.ne' _))
  have bc : b+c ≤ 3 := by
    by_contra! h
    have big : 1306^4 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 1306) h).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left minP _) (Nat.pow_le_pow_left minQ _)
    exact (by decide : (10:ℕ)^21 ≤ 35142069495*1306^4).not_gt (lt_of_le_of_lt (Nat.mul_le_mul minV big) top)
  have e6hi : e6 ≤ 3 := by
    by_contra! h
    have big : 2641665*53^4*251 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow he7.ne' _)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53^4*251*(1306*1306)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have e7hi : e7 ≤ 2 := by
    by_contra! h
    have big : 2641665*53*251^3 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_self_pow he6.ne' _)) (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : (10:ℕ)^21 ≤ 2641665*53*251^3*(1306*1306)).not_gt
      (lt_of_le_of_lt (Nat.mul_le_mul big minM) top)
  have copV : V.Coprime m := by
    have c1 : V.Coprime p := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cp.of_dvd_left (by decide)
        · exact (cp.of_dvd_left (by decide : 53 ∣ 35142069495)).pow_left _
      · exact (cp.of_dvd_left (by decide : 251 ∣ 35142069495)).pow_left _
    have c2 : V.Coprime q := by
      have cn := cq.of_dvd_left (dvd_mul_right _ _)
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact cn.of_dvd_left (by decide)
        · exact (cn.of_dvd_left (by decide : 53 ∣ 35142069495)).pow_left _
      · exact (cn.of_dvd_left (by decide : 251 ∣ 35142069495)).pow_left _
    exact (c1.pow_right _).mul_right (c2.pow_right _)
  have sv : sig V = 5160960 * sig (53^e6) * sig (251^e7) := by
    unfold V
    rw [sig_mul (show Nat.Coprime (2641665*53^e6) (251^e7) by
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
    have T : Nat.Prime 251 := by norm_num
    unfold V at eq top
    interval_cases e6 <;> interval_cases e7
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid251_1_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid251_1_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid251_2_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid251_2_2 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid251_3_1 top bad eq
    · simp only [pow_one,sig_prime A,sig_prime T,sig2 A,sig2 T,sig3 A] at eq
      exact avoid251_3_2 top bad eq
  let M := 53^(e6-1)*251^(e7-1)*p^b*q^c
  have em : V*m = 35142069495 * M := by
    unfold V m M
    conv_lhs => rw [← Nat.sub_add_cancel he6,← Nat.sub_add_cancel he7,pow_succ,pow_succ]
    ring
  rw [em] at hw hd mult ne
  have bnd : bounded 80000000 M := bound_prod (bound_prod (bound_prod
    (bound_pwr (by norm_num : Nat.Prime 53) (by decide) _) (bound_pwr (by norm_num : Nat.Prime 251) (by decide) _))
    (bound_pwr P (by omega) _)) (bound_pwr Q (by omega) _)
  have cp5 : p.Coprime 5 := P.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have cq5 : q.Coprime 5 := Q.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have hc5 : Nat.Coprime (7028413899*M) 5 :=
    Nat.Coprime.mul_left (by decide) (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide)))
      (cp5.pow_left _)) (cq5.pow_left _))
  have rel : 35142069495*M = 7028413899*M*5 := by ring
  have div3 : 3 ∣ 7028413899*M := dvd_mul_of_dvd_left (by decide) _
  refine concludeBand rel hc5 div3 bnd (by decide) coins251 cert251 start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  rw [rel] at mult ne
  have ho : Odd (7028413899*M) := (show Odd 7028413899 by decide).mul
    (((((show Odd 53 by decide).pow).mul ((show Odd 251 by decide).pow)).mul
      (P.odd_of_ne_two (by omega)).pow).mul (Q.odd_of_ne_two (by omega)).pow)
  rcases smallB pos h6 lo he ho mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩

set_option maxHeartbeats 1500000 in
private lemma case239 :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (239, 1, false)] 241 2 (10 ^ 21) := by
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
  have en : n = 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box239 p q P Q hp hq e3 e4 e5 e6 e7 b c he3 he4 he5 he6 he7 hb hc top hw hd

set_option maxHeartbeats 1500000 in
private lemma case241 :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (241, 1, false)] 243 2 (10 ^ 21) := by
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
  have en : n = 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box241 p q P Q hp hq e3 e4 e5 e6 e7 b c he3 he4 he5 he6 he7 hb hc top hw hd

set_option maxHeartbeats 1500000 in
private lemma case251 :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (251, 1, false)] 253 2 (10 ^ 21) := by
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
  have en : n = 3 * 5 * 13 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box251 p q P Q hp hq e3 e4 e5 e6 e7 b c he3 he4 he5 he6 he7 hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := ⟨case239,case241,case251⟩
