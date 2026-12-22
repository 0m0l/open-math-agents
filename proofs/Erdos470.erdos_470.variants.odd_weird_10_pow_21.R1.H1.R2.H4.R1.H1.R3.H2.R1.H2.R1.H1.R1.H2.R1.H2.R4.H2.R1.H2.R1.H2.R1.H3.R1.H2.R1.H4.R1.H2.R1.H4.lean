import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum band argument.
A second growth step handles a possible larger tail prime. Excess 30
forces a congruence for the tail product. A finite tree checks the
possible fixed exponents. Size or a divisor-sum ratio bounds the smallest
tail prime, and modular inverses give short progressions for the remaining
product. The possible exponent pairs require quadratic, quartic or sextic
identities, or a square. Small moduli exclude those alternatives.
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

private lemma extendChain {B K L S M W p : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded (W*p) M) (small : M < W*W)
    (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (hp : 0 < M) : S*M ≤ wt z := by
  have first : S*1 ≤ wt z := chain includeCoin (one_dvd _) (by decide) (by simpa using init) ds cert
  have second : S*p ≤ wt z := by
    apply chain includeCoin dp pp _ ds cert
    have h := Nat.mul_le_mul_left K pw
    omega
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp ?_ ds cert
    by_cases little : v ≤ W*p
    · have b := Nat.mul_le_mul_right p step
      rw [add_mul,mul_assoc] at b
      have l := Nat.mul_le_mul_left K little
      have a := Nat.mul_le_mul_left (2*L) (show 1 ≤ p from pp)
      rw [mul_one] at a
      omega
    have pick : ∃ x, x.Prime ∧ x ∣ v ∧ x ≤ W := by
      have wp : 1 ≤ W*p := Nat.mul_pos (by omega) pp
      obtain ⟨x,X,d⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
      by_cases ok : x ≤ W
      · exact ⟨x,X,d,ok⟩
      have ux := mx x X (dvd_trans d hv)
      obtain ⟨u,rfl⟩ := d
      have un : u ≠ 1 := by intro e; rw [e,mul_one] at little; exact little ux
      have us : u < W := by
        by_contra! high
        exact small.not_ge (le_trans (Nat.mul_le_mul (by omega : W ≤ x) high) (Nat.le_of_dvd hp hv))
      obtain ⟨y,Y,dy⟩ := Nat.exists_prime_and_dvd un
      exact ⟨y,Y,dvd_mul_of_dvd_right dy _,(Nat.le_of_dvd (Nat.pos_of_mul_pos_left vp) dy).trans us.le⟩
    obtain ⟨x,X,dx,lim⟩ := pick
    obtain ⟨u,rfl⟩ := dx
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < x*u := by simpa using Nat.mul_lt_mul_of_pos_right X.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega
private lemma concludeBand {B K L S M W A p : ℕ}
    (rel : B*M = A*5) (cop : A.Coprime 5) (d3 : 3 ∣ A)
    (mx : bounded (W*p) M) (smallM : M < W*W) (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (step : K*W+2*L ≤ S)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx smallM dp pp pw mp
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

private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 31)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 := by
  obtain ⟨v,hv⟩ := ho
  omega

private lemma sig2 {p : ℕ} (P : p.Prime) : sig (p^2) = 1+p+p^2 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=2) (f := fun i => i) P)

private lemma sig3 {p : ℕ} (P : p.Prime) : sig (p^3) = 1+p+p^2+p^3 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=3) (f := fun i => i) P)

private lemma sig4 {p : ℕ} (P : p.Prime) : sig (p^4) = 1+p+p^2+p^3+p^4 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=4) (f := fun i => i) P)


private def admissible (m j : ℕ) : Prop :=
  (∃ x : ℕ, x^2 + m = x*j) ∨ (∃ x : ℕ, (x+1)*(x^3+m) = x^2*j) ∨
  (∃ x : ℕ, (x^4+m)*(1+x+x^2) = x^3*j) ∨ (∃ x : ℕ, x^2 = m)

private def rules (m j a b : ℕ) : Prop :=
  0 < a%100 ∧ 0 < a/100 ∧ 0 < b%100 ∧ 0 < b/100 ∧
  (∀ x : Fin (a%100), (x.val^2+m)%(a%100) ≠ (x.val*j)%(a%100)) ∧
  (∀ x : Fin (a/100), ((x.val+1)*(x.val^3+m))%(a/100) ≠ (x.val^2*j)%(a/100)) ∧
  (∀ x : Fin (b%100), ((x.val^4+m)*(1+x.val+x.val^2))%(b%100) ≠ (x.val^3*j)%(b%100)) ∧
  (∀ x : Fin (b/100), (x.val^2)%(b/100) ≠ m%(b/100))

private lemma noRoot {m j a b : ℕ} (ad : admissible m j) (rules' : rules m j a b) : False := by
  obtain ⟨ha,hb,hc,hd,one,two,three,four⟩ := rules'
  rcases ad with ⟨x,h⟩|⟨x,h⟩|⟨x,h⟩|⟨x,h⟩
  · apply one ⟨x%(a%100),Nat.mod_lt _ ha⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (a%100)) h
  · apply two ⟨x%(a/100),Nat.mod_lt _ hb⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (a/100)) h
  · apply three ⟨x%(b%100),Nat.mod_lt _ hc⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (b%100)) h
  · apply four ⟨x%(b/100),Nat.mod_lt _ hd⟩
    simpa only [Nat.pow_mod,Nat.mod_mod] using congrArg (· % (b/100)) h

private lemma profileJ {p q b c : ℕ} (P : p.Prime) (Q : q.Prime) (pq : p < q)
    (bp : 0 < b) (cp : 0 < c) (lim : b+c ≤ 4) :
    ∃ j, sig (p^b*q^c) = 1 + p^b*q^c + j ∧ admissible (p^b*q^c) j := by
  have cop := (Nat.coprime_primes P Q).mpr pq.ne
  rw [sig_mul ((cop.pow_left b).pow_right c)]
  rcases show (b=1 ∧ c=1) ∨ (b=2 ∧ c=1) ∨ (b=1 ∧ c=2) ∨ (b=3 ∧ c=1) ∨ (b=1 ∧ c=3) ∨
    (b=2 ∧ c=2) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [pow_one,pow_one,sig_prime P,sig_prime Q]
    exact ⟨p+q,by ring,Or.inl ⟨p,by ring⟩⟩
  · rw [pow_one,sig2 P,sig_prime Q]
    exact ⟨(p+1)*(p+q),by ring,Or.inr (Or.inl ⟨p,by ring⟩)⟩
  · rw [pow_one,sig_prime P,sig2 Q]
    exact ⟨(q+1)*(p+q),by ring,Or.inr (Or.inl ⟨q,by ring⟩)⟩
  · rw [pow_one,sig3 P,sig_prime Q]
    exact ⟨(1+p+p^2)*(p+q),by ring,Or.inr (Or.inr (Or.inl ⟨p,by ring⟩))⟩
  · rw [pow_one,sig_prime P,sig3 Q]
    exact ⟨(1+q+q^2)*(p+q),by ring,Or.inr (Or.inr (Or.inl ⟨q,by ring⟩))⟩
  · rw [sig2 P,sig2 Q]
    exact ⟨p+q+p^2+q^2+p*q+p*q^2+p^2*q,by ring,Or.inr (Or.inr (Or.inr ⟨p*q,by ring⟩))⟩

private def period (M : ℕ) := if 5 ∣ M then M/5 else M

private lemma progression {A M x m v : ℕ}
    (eq : A*m+5=M*v) (inv : A*x%M=5) : period M ∣ m+x := by
  have splitA : A*x = 5+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ 5*(m+x) := by
    have witness : x*(A*m+5) = M*((A*x/M)*m)+5*(m+x) := by
      calc
        _ = (A*x)*m+5*x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold period
  split
  next h =>
    have e := Nat.mul_div_cancel' h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) (by rw [e]; exact d)
  next h =>
    exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d
private instance (m j a b : ℕ) : Decidable (rules m j a b) := by unfold rules; infer_instance

private def rough (p m : ℕ) : Prop := ∀ x : ℕ, 1 < x → x < p → ¬ x ∣ m

private def progress (A M p : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | n, [] => decide (10^21 ≤ 3*A*n)
  | n, (x,y)::xs =>
    decide ((1 < x ∧ x < p ∧ x ∣ n) ∨ rules n ((A*n+5)/M-(1+n)) x y) &&
    progress A M p (n+period M) xs

private lemma progress_sound {A M p m j : ℕ} (pos : 0 < M) (top : 3*A*m < 10^21)
    (eq : A*m+5=M*(1+m+j)) (rg : rough p m) (ad : admissible m j)
    (n : ℕ) (xs : List (ℕ × ℕ)) (h : progress A M p n xs = true)
    (k : ℕ) (hk : m=n+period M*k) : False := by
  induction xs generalizing n k with
  | nil =>
    have big : 10^21 ≤ 3*A*n := of_decide_eq_true h
    exact top.not_ge (big.trans (Nat.mul_le_mul_left _ (by omega)))
  | cons z xs ih =>
    obtain ⟨x,y⟩ := z
    obtain ⟨cmp,nxt⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero =>
      simp only [mul_zero,add_zero] at hk
      subst n
      rcases of_decide_eq_true cmp with ⟨l,u,d⟩|t
      · exact rg x l u d
      · rw [eq,Nat.mul_div_cancel_left _ pos,Nat.add_sub_cancel_left] at t
        exact noRoot ad t
    | succ k =>
      apply ih (n+period M) nxt k
      rw [hk,mul_add,mul_one]
      omega

private def geom (p a : ℕ) := if a=1 then 1+p else if a=2 then 1+p+p^2 else 1+p+p^2+p^3
private def checkP (N D a p x : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  let A := N*p^a
  let M := D*geom p a
  decide (1 < x ∧ x < p ∧ x ∣ p) ||
  decide (¬ x ∣ 5 ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < period M ∧ A*x%M = 5 ∧ 0 < M) && progress A M p (period M-x) xs)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ ∃ m j : ℕ, 3*(N*p^a)*m < 10^21 ∧
    N*p^a*m+5=D*geom p a*(1+m+j) ∧ rough p m ∧ admissible m j

private lemma checkP_sound {N D a p x : ℕ} {xs : List (ℕ × ℕ)}
    (h : checkP N D a p x xs = true) : ¬ suspect N D a p := by
  rintro ⟨P,m,j,top,eq,rg,ad⟩
  let A := N*p^a
  let M := D*geom p a
  change A*m+5=M*(1+m+j) at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · obtain ⟨lo,hi,d⟩ := of_decide_eq_true comp
      rcases (Nat.dvd_prime P).mp d with e|e <;> omega
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+5 := eq ▸ dvd_mul_of_dvd_left dm _
      have := (Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d
      exact lo this
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv,mp⟩ := of_decide_eq_true a1
  change A*x%M=5 at inv
  change x<period M at hi
  obtain ⟨k,hk⟩ := progression eq inv
  cases k with
  | zero => rw [mul_zero] at hk; omega
  | succ k =>
    apply progress_sound (A:=A) (M:=M) mp top eq rg ad (period M-x) xs run k
    rw [mul_add,mul_one] at hk
    omega

private def scan (N D a : ℕ) : ℕ → List (ℕ × List (ℕ × ℕ)) → Bool
  | _,[] => true
  | p,(x,rs)::xs => checkP N D a p x rs && scan N D a (p+2) xs
private def safe (N D a p n : ℕ) := ∀ i : ℕ, i < n → ¬ suspect N D a (p+2*i)
private lemma scan_sound (N D a p : ℕ) (xs : List (ℕ × List (ℕ × ℕ)))
    (h : scan N D a p xs = true) : safe N D a p xs.length := by
  induction xs generalizing p with
  | nil => intro i hi; simp at hi
  | cons z xs ih =>
    obtain ⟨x,rs⟩ := z
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using (checkP_sound (N:=N) (D:=D) (a:=a) (p:=p) (x:=x) (xs:=rs) ha)
    | succ i =>
      rw [show p+2*(i+1)=p+2+2*i by omega]
      exact ih (p+2) hb i (Nat.lt_of_succ_lt_succ hi)
private lemma join {N D a p b c : ℕ} (hb : safe N D a p b) (hc : safe N D a (p+2*b) c) :
    safe N D a p (b+c) := by
  intro i hi
  by_cases h : i < b
  · exact hb i h
  · rw [show p+2*i=p+2*b+2*(i-b) by omega]
    exact hc (i-b) (by omega)

private def barrier (N D a : ℕ) := ∀ p m j : ℕ,
    265 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 265 n)
    (cap : 10^21 ≤ 3*(N*(265+2*n)^a)*(265+2*n)^2 ∨
      D*(265+2*n)^3 ≤ N*(264+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 265+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (264+2*n) (by omega)
      rw [show 264+2*n+1 = 265+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (264+2*n)^3*z) eq
      have pos : 0 < (264+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-132) (by omega)
  rw [show 265+2*(k-132)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma localRate {x a u : ℕ} (h : u+1 ≤ x) (ha : a=1 ∨ a=2 ∨ a=3) :
    u * geom x a ≤ (u+1)*x^a := by
  rcases ha with rfl|rfl|rfl
  · simp [geom]; nlinarith
  · simp [geom]; nlinarith only [h,Nat.mul_le_mul_right x h]
  · simp [geom]; nlinarith only [h,Nat.mul_le_mul_right x h,Nat.mul_le_mul_right (x^2) h]

private lemma sigGeom {x a : ℕ} (X : x.Prime) (ha : a=1 ∨ a=2 ∨ a=3) : sig (x^a) = geom x a := by
  rcases ha with rfl|rfl|rfl
  · simp [geom,sig_prime X]
  · simp [geom,sig2 X]
  · simp [geom,sig3 X]

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 265 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (sum : a+b+c ≤ 5)
    (top : 3*N*(p^a*(q^b*r^c)) < 10^21)
    (eq : 6*D*(sig (p^a)*sig (q^b*r^c)) = 2*(3*N*(p^a*(q^b*r^c)))+30)
    (safe1 : barrier N D 1) (safe2 : barrier N D 2) (safe3 : barrier N D 3) : False := by
  have aa : a=1 ∨ a=2 ∨ a=3 := by omega
  have bb : b=1 ∨ b=2 ∨ b=3 := by omega
  have cc : c=1 ∨ c=2 ∨ c=3 := by omega
  have s : barrier N D a := by rcases aa with rfl|rfl|rfl <;> assumption
  obtain ⟨j,hj,ad⟩ := profileJ Q R (by omega) hb hc (by omega)
  have pm : p^2 ≤ q^b*r^c := by
    rw [sq]
    exact Nat.mul_le_mul (le_trans (show p≤q by omega) (Nat.le_self_pow hb.ne' _))
      (le_trans (show p≤r by omega) (Nat.le_self_pow hc.ne' _))
  have rg : rough p (q^b*r^c) := by
    intro x lo hi d
    have cp {y : ℕ} (Y : y.Prime) (xy : x < y) : x.Coprime y :=
      (Y.coprime_iff_not_dvd.mpr (fun hv => by have := Nat.le_of_dvd (by omega : 0<x) hv; omega)).symm
    have co := ((cp Q (by omega)).pow_right b).mul_right ((cp R (by omega)).pow_right c)
    exact lo.ne' (Nat.eq_one_of_dvd_coprimes co (dvd_refl x) d)
  rw [sigGeom P aa,hj] at eq
  refine s p (q^b*r^c) j hp P pm ?_ ?_ ?_ rg ad
  · intro u h
    rw [← hj,sig_mul (((Nat.coprime_primes Q R).mpr (show q ≠ r by omega)).pow_left b |>.pow_right c),
      sigGeom Q bb,sigGeom R cc]
    have val := Nat.mul_le_mul (localRate h aa) (Nat.mul_le_mul
      (localRate (show u+1 ≤ q by omega) bb) (localRate (show u+1 ≤ r by omega) cc))
    convert val using 1 <;> ring
  · convert top using 1 <;> ring
  · nlinarith only [eq]

private lemma wide {N D a : ℕ} (x : ℕ) (lo : 0<x) (hi : x<period D)
    (inv : N*x%D=5) (cap : 10^21 ≤ 3*N*(period D-x)) : barrier N D a := by
  intro p m j _ _ _ _ top eq _ _
  rw [mul_assoc N, mul_assoc D] at eq
  obtain ⟨k,hk⟩ := progression eq inv
  have le : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,mul_zero] at hk
    omega
  have low := Nat.mul_le_mul_left (period D) le
  rw [mul_one,← hk] at low
  rw [mul_assoc 3,mul_assoc N,← mul_assoc 3] at top
  exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))

private lemma abundantPrefix {N D a : ℕ} (hi : N+5 < D) (a3 : a≤3) : barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have big : p^a ≤ geom p a ∨ 3<a := by
    by_cases h : a≤3
    · left; interval_cases a <;> simp [geom] <;> omega
    exact Or.inr (by omega)
  have pos : 0 < geom p a := by unfold geom; split_ifs <;> omega
  rcases big with good|bad
  · have gt := Nat.mul_le_mul (Nat.mul_le_mul (show N ≤ D by omega) good) (show m ≤ m+j by omega)
    rw [show 1+m+j=1+(m+j) by omega,mul_add,mul_one] at eq
    have f := Nat.mul_le_mul_left D (show 1≤geom p a from pos)
    rw [mul_one] at f
    omega
  · omega



set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11111_265 : safe 51952745 51609600 1 265 64 :=
  scan_sound 51952745 51609600 1 265 [(5,[]),(3,[]),(702676721,[(13,0),(503,405),(202,402),(404,404),(11,0),(309,403),(202,402),(17,0)]),(1108082419,[(13,0),(202,302),(303,303),(202,302),(43,0),(202,302),(11,0),(202,302)]),(3,[]),(5,[]),(1734398857,[(19,0),(17,0),(13,0),(11,0),(89,0),(29,0),(202,302),(303,303)]),(3,[]),(1009435589,[(79,0),(43,0),(37,0),(13,0),(11,0),(29,0),(202,402),(227,0)]),(1790560903,[(23,0),(303,303),(202,302),(303,303),(67,0),(181,0),(11,0),(303,303)]),(3,[]),(7,[]),(17,[]),(3,[]),(920746553,[(193,0),(503,408),(202,402),(233,0),(202,402),(17,0),(202,402)]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(2751228367,[(202,302),(303,303),(202,302),(303,303),(202,302),(71,0),(13,0)]),(3,[]),(65,[]),(992503333,[(202,302),(303,303),(29,0),(11,0),(202,302),(805,305)]),(3,[]),(327256577,[(43,0),(59,0),(11,0),(37,0),(17,0),(202,402)]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(103047319,[(79,0),(13,0),(303,303),(19,0),(405,305)]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1464596807,[(202,502),(304,503),(17,0),(13,0),(202,502)]),(2277698401,[(202,302),(13,0),(47,0),(708,305),(23,0)]),(3,[]),(295,[]),(5,[]),(3,[]),(3046906811,[(202,702),(503,704),(67,0),(407,709),(199,0)]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1935055273,[(73,0),(202,302),(303,303),(202,302)]),(3,[]),(13,[]),(95,[]),(3,[]),(3469148483,[(167,0),(202,502),(405,505),(101,0),(13,0)]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11111_393 : safe 51952745 51609600 1 393 31 :=
  scan_sound 51952745 51609600 1 393 [(3,[]),(5,[]),(3514041457,[(202,302),(303,303),(13,0),(71,0)]),(3,[]),(2859364589,[(202,402),(11,0),(202,402),(233,0)]),(13,[]),(3,[]),(11,[]),(3400744261,[(202,302),(11,0),(202,302),(303,303)]),(3,[]),(7,[]),(5,[]),(3,[]),(176199071,[(403,2305),(113,0),(211,0)]),(1643673529,[(43,0),(73,0),(41,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(1123975379,[(13,0),(304,703),(202,702)]),(155,[]),(3,[]),(19,[]),(2085368491,[(349,0),(73,0),(67,0)]),(3,[]),(1821049703,[(67,0),(13,0),(71,0)]),(5,[]),(3,[]),(255461501,[(17,0),(29,0),(202,402)]),(11,[]),(3,[])] (by decide)
private lemma blocked11111 : barrier 51952745 51609600 1 := block (n:=95) (join z11111_265 z11111_393) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11112_265 : safe 51952745 51609600 2 265 64 :=
  scan_sound 51952745 51609600 2 265 [(5,[]),(3,[]),(65,[]),(232918784989,[]),(3,[]),(5,[]),(95,[]),(3,[]),(734636347789,[]),(346769989381,[]),(3,[]),(7,[]),(17,[]),(3,[]),(832788576901,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(832004566261,[]),(3,[]),(95,[]),(998451759181,[]),(3,[]),(510601277461,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(58171939429,[]),(3,[]),(5,[]),(941674291741,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(397159971469,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(21077971909,[]),(3,[]),(742724590141,[]),(5,[]),(3,[]),(1326402620869,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11112_393 : safe 51952745 51609600 2 393 31 :=
  scan_sound 51952745 51609600 2 393 [(3,[]),(5,[]),(155,[]),(3,[]),(1505420397469,[]),(13,[]),(3,[]),(11,[]),(1002577312909,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(328315935109,[]),(3,[]),(5,[]),(7,[]),(3,[]),(844021575709,[]),(784430814301,[]),(3,[]),(19,[]),(155,[]),(3,[]),(1616942851141,[]),(5,[]),(3,[]),(1734462373309,[]),(11,[]),(3,[])] (by decide)
private lemma blocked11112 : barrier 51952745 51609600 2 := block (n:=95) (join z11112_265 z11112_393) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11113_265 : safe 51952745 51609600 3 265 50 :=
  scan_sound 51952745 51609600 3 265 [(5,[]),(3,[]),(99195381085961,[]),(154257871502419,[]),(3,[]),(5,[]),(88710978268753,[]),(3,[]),(65,[]),(91598731346527,[]),(3,[]),(7,[]),(17,[]),(3,[]),(50228319487457,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(65,[]),(3687585006517,[]),(3,[]),(65,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(224089310819599,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(155990743292063,[]),(373959987408601,[]),(3,[]),(295,[]),(5,[]),(3,[]),(65,[]),(19,[]),(3,[])] (by decide)
private lemma blocked11113 : barrier 51952745 51609600 3 := block (n:=50) z11113_265 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11121_265 : safe 3065211955 3045826560 1 265 64 :=
  scan_sound 3065211955 3045826560 1 265 [(5,[]),(3,[]),(7016994499,[]),(46698072233,[]),(3,[]),(5,[]),(5200159499,[]),(3,[]),(135760661503,[]),(16373458469,[]),(3,[]),(7,[]),(17,[]),(3,[]),(77758225435,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(165245753213,[]),(3,[]),(65,[]),(109164408095,[]),(3,[]),(71121721075,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(157018560341,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(62002529893,[]),(29042033939,[]),(3,[]),(295,[]),(5,[]),(3,[]),(152781068929,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(174522790763,[]),(3,[]),(13,[]),(95,[]),(3,[]),(219399109273,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11121_393 : safe 3065211955 3045826560 1 393 41 :=
  scan_sound 3065211955 3045826560 1 393 [(3,[]),(5,[]),(37861265219,[]),(3,[]),(210662762743,[]),(13,[]),(3,[]),(11,[]),(194677645439,[]),(3,[]),(7,[]),(5,[]),(3,[]),(147128135149,[]),(130758737051,[]),(3,[]),(5,[]),(7,[]),(3,[]),(144965259337,[]),(155,[]),(3,[]),(19,[]),(230953607249,[]),(3,[]),(65083908805,[]),(5,[]),(3,[]),(51946768039,[]),(11,[]),(3,[]),(5,[]),(93689650991,[]),(3,[]),(220135455619,[]),(56236114793,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[])] (by decide)
private lemma blocked11121 : barrier 3065211955 3045826560 1 := block (n:=105) (join z11121_265 z11121_393) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11122_265 : safe 3065211955 3045826560 2 265 64 :=
  scan_sound 3065211955 3045826560 2 265 [(5,[]),(3,[]),(65,[]),(37393753524935,[]),(3,[]),(5,[]),(95,[]),(3,[]),(19402710491351,[]),(18667976198591,[]),(3,[]),(7,[]),(17,[]),(3,[]),(32454682551359,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(10886409692303,[]),(3,[]),(95,[]),(57177967302935,[]),(3,[]),(14702350375919,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(12122046957023,[]),(3,[]),(5,[]),(4835825981831,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(11134830595031,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(29222019824639,[]),(3,[]),(4755931987943,[]),(5,[]),(3,[]),(69929709513215,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11122_393 : safe 3065211955 3045826560 2 393 41 :=
  scan_sound 3065211955 3045826560 2 393 [(3,[]),(5,[]),(155,[]),(3,[]),(29366990487047,[]),(13,[]),(3,[]),(11,[]),(16582715371991,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(82322990436671,[]),(3,[]),(5,[]),(7,[]),(3,[]),(51990010659719,[]),(105928919780423,[]),(3,[]),(19,[]),(155,[]),(3,[]),(48549219689855,[]),(5,[]),(3,[]),(24073953014375,[]),(11,[]),(3,[]),(5,[]),(99356140434743,[]),(3,[]),(126817192690319,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[])] (by decide)
private lemma blocked11122 : barrier 3065211955 3045826560 2 := block (n:=105) (join z11122_265 z11122_393) (by decide)
private lemma blocked11123 : barrier 3065211955 3045826560 3 := block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11131_265 : safe 180847505345 179704627200 1 265 64 :=
  scan_sound 180847505345 179704627200 1 265 [(5,[]),(3,[]),(4007343874841,[]),(7811379679339,[]),(3,[]),(5,[]),(9147806468977,[]),(3,[]),(1177094884109,[]),(4127870053663,[]),(3,[]),(7,[]),(17,[]),(3,[]),(3509083207073,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(208736142247,[]),(3,[]),(65,[]),(10713953270893,[]),(3,[]),(9305296212137,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(10776086371759,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(703383718367,[]),(10124525869321,[]),(3,[]),(295,[]),(5,[]),(3,[]),(10868674134131,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(5734262036113,[]),(3,[]),(13,[]),(95,[]),(3,[]),(8602078689083,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11131_393 : safe 180847505345 179704627200 1 393 41 :=
  scan_sound 180847505345 179704627200 1 393 [(3,[]),(5,[]),(5892589978777,[]),(3,[]),(2350498990709,[]),(13,[]),(3,[]),(11,[]),(4468711997581,[]),(3,[]),(7,[]),(5,[]),(3,[]),(10192381644791,[]),(14420505055009,[]),(3,[]),(5,[]),(7,[]),(3,[]),(15033061854539,[]),(155,[]),(3,[]),(19,[]),(6503996048611,[]),(3,[]),(12413896767743,[]),(5,[]),(3,[]),(81085708421,[]),(11,[]),(3,[]),(5,[]),(2540479299997,[]),(3,[]),(13658095945049,[]),(6209084511403,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[])] (by decide)
private lemma blocked11131 : barrier 180847505345 179704627200 1 := block (n:=105) (join z11131_265 z11131_393) (by decide)
private lemma blocked11132 : barrier 180847505345 179704627200 2 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked11133 : barrier 180847505345 179704627200 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked11141 : barrier 10670002815355 10602573864960 1 := wide 1659989724287 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11142 : barrier 10670002815355 10602573864960 2 := wide 1659989724287 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11143 : barrier 10670002815355 10602573864960 3 := wide 1659989724287 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11211_265 : safe 1610535095 1601510400 1 265 64 :=
  scan_sound 1610535095 1601510400 1 265 [(5,[]),(3,[]),(69347262191,[]),(35769898669,[]),(3,[]),(5,[]),(19662227287,[]),(3,[]),(69955870619,[]),(80154818713,[]),(3,[]),(7,[]),(17,[]),(3,[]),(41707117223,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(22394085457,[]),(3,[]),(65,[]),(28829299003,[]),(3,[]),(59768230367,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(38849839577,[]),(37289094271,[]),(3,[]),(295,[]),(5,[]),(3,[]),(89541886181,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(30163408183,[]),(3,[]),(13,[]),(95,[]),(3,[]),(22071626333,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11211_393 : safe 1610535095 1601510400 1 393 64 :=
  scan_sound 1610535095 1601510400 1 393 [(3,[]),(5,[]),(80370862447,[]),(3,[]),(41803865459,[]),(13,[]),(3,[]),(11,[]),(66605653531,[]),(3,[]),(7,[]),(5,[]),(3,[]),(56905267841,[]),(102977547559,[]),(3,[]),(5,[]),(7,[]),(3,[]),(94809462989,[]),(155,[]),(3,[]),(19,[]),(23814761461,[]),(3,[]),(133176300473,[]),(5,[]),(3,[]),(101319654371,[]),(11,[]),(3,[]),(5,[]),(51370330507,[]),(3,[]),(94734421679,[]),(14992671853,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(116699664701,[]),(13,[]),(3,[]),(5,[]),(96256407397,[]),(3,[]),(25044924329,[]),(17,[]),(3,[]),(7,[]),(7818235921,[]),(3,[]),(89124253493,[]),(5,[]),(3,[]),(67269769631,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11211_521 : safe 1610535095 1601510400 1 521 7 :=
  scan_sound 1610535095 1601510400 1 521 [(15819642059,[]),(65052595273,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[])] (by decide)
private lemma blocked11211 : barrier 1610535095 1601510400 1 := block (n:=135) (join z11211_265 (join z11211_393 z11211_521)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11212_265 : safe 1610535095 1601510400 2 265 64 :=
  scan_sound 1610535095 1601510400 2 265 [(5,[]),(3,[]),(65,[]),(18338709644419,[]),(3,[]),(5,[]),(95,[]),(3,[]),(22262263692499,[]),(3868174187611,[]),(3,[]),(7,[]),(17,[]),(3,[]),(6335247419611,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(25394238454891,[]),(3,[]),(95,[]),(19403253269011,[]),(3,[]),(11682482442571,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(24118802241091,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(12127875625939,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(11547098096539,[]),(3,[]),(45391774777891,[]),(5,[]),(3,[]),(45224830225819,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11212_393 : safe 1610535095 1601510400 2 393 64 :=
  scan_sound 1610535095 1601510400 2 393 [(3,[]),(5,[]),(155,[]),(3,[]),(15434831263939,[]),(13,[]),(3,[]),(11,[]),(27002517051859,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(46673259239899,[]),(3,[]),(5,[]),(7,[]),(3,[]),(21179412467779,[]),(4630198509571,[]),(3,[]),(19,[]),(4805,[]),(3,[]),(18705075906331,[]),(5,[]),(3,[]),(58125601768099,[]),(11,[]),(3,[]),(5,[]),(37649037066931,[]),(3,[]),(37182117412459,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(71940425144419,[]),(13,[]),(3,[]),(5,[]),(15354367188691,[]),(3,[]),(26753058485179,[]),(17,[]),(3,[]),(7,[]),(20895126618859,[]),(3,[]),(65,[]),(5,[]),(3,[]),(20737064608459,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11212_521 : safe 1610535095 1601510400 2 521 7 :=
  scan_sound 1610535095 1601510400 2 521 [(4805,[]),(65,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[])] (by decide)
private lemma blocked11212 : barrier 1610535095 1601510400 2 := block (n:=135) (join z11212_265 (join z11212_393 z11212_521)) (by decide)
private lemma blocked11213 : barrier 1610535095 1601510400 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked11221 : barrier 95021570605 94515805440 1 := wide 13997184569 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11222 : barrier 95021570605 94515805440 2 := wide 13997184569 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11223 : barrier 95021570605 94515805440 3 := wide 13997184569 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11231 : barrier 5606272665695 5576459212800 1 := wide 108815483419 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11232 : barrier 5606272665695 5576459212800 2 := wide 108815483419 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11233 : barrier 5606272665695 5576459212800 3 := wide 108815483419 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11311 : barrier 49926587945 49648435200 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11312 : barrier 49926587945 49648435200 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11313 : barrier 49926587945 49648435200 3 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11321 : barrier 2945668688755 2930085150720 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11322 : barrier 2945668688755 2930085150720 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11323 : barrier 2945668688755 2930085150720 3 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11411 : barrier 1547724226295 1539103104000 1 := wide 226333997539 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11412 : barrier 1547724226295 1539103104000 2 := wide 226333997539 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11413 : barrier 1547724226295 1539103104000 3 := wide 226333997539 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_265 : safe 1194913135 1189171200 1 265 64 :=
  scan_sound 1194913135 1189171200 1 265 [(5,[]),(3,[]),(22911555127,[]),(13846939013,[]),(3,[]),(5,[]),(51866651999,[]),(3,[]),(9161173123,[]),(56624619281,[]),(3,[]),(7,[]),(17,[]),(3,[]),(6048848431,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(35631660809,[]),(3,[]),(65,[]),(19666211,[]),(3,[]),(44552191399,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(16685675393,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(21199380049,[]),(4582146887,[]),(3,[]),(295,[]),(5,[]),(3,[]),(82992808957,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(71564438591,[]),(3,[]),(13,[]),(95,[]),(3,[]),(55332714421,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_393 : safe 1194913135 1189171200 1 393 64 :=
  scan_sound 1194913135 1189171200 1 393 [(3,[]),(5,[]),(36284927159,[]),(3,[]),(52916565403,[]),(13,[]),(3,[]),(11,[]),(23646120707,[]),(3,[]),(7,[]),(5,[]),(3,[]),(93654401977,[]),(93635442863,[]),(3,[]),(5,[]),(7,[]),(3,[]),(39211130533,[]),(155,[]),(3,[]),(19,[]),(64488229517,[]),(3,[]),(74078591281,[]),(5,[]),(3,[]),(92100584587,[]),(11,[]),(3,[]),(5,[]),(11603334899,[]),(3,[]),(72987707383,[]),(96926381381,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(59400904597,[]),(13,[]),(3,[]),(5,[]),(85961148029,[]),(3,[]),(44998568353,[]),(17,[]),(3,[]),(7,[]),(50747764937,[]),(3,[]),(91200627661,[]),(5,[]),(3,[]),(37382440807,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_521 : safe 1194913135 1189171200 1 521 52 :=
  scan_sound 1194913135 1189171200 1 521 [(20712067123,[]),(79054592321,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(66743885063,[]),(3,[]),(5,[]),(116891781689,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(7788915721,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(90015883019,[]),(3,[]),(7,[]),(11,[]),(3,[]),(26009374849,[]),(19,[]),(3,[]),(65317336411,[]),(5,[]),(3,[]),(71895774637,[]),(105387826883,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(109458798191,[]),(3,[]),(104358689299,[]),(155,[]),(3,[]),(7,[])] (by decide)
private lemma blocked12111 : barrier 1194913135 1189171200 1 := block (n:=180) (join z12111_265 (join z12111_393 z12111_521)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12112_265 : safe 1194913135 1189171200 2 265 64 :=
  scan_sound 1194913135 1189171200 2 265 [(5,[]),(3,[]),(65,[]),(13252117903403,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13956182199803,[]),(5466114154307,[]),(3,[]),(7,[]),(17,[]),(3,[]),(4604434710467,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(18005716666067,[]),(3,[]),(95,[]),(1324362171707,[]),(3,[]),(8872290275507,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(17880190020323,[]),(3,[]),(5,[]),(4775847554027,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(1298115812603,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(5465150318723,[]),(3,[]),(23009688766667,[]),(5,[]),(3,[]),(28641909100163,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12112_393 : safe 1194913135 1189171200 2 393 64 :=
  scan_sound 1194913135 1189171200 2 393 [(3,[]),(5,[]),(155,[]),(3,[]),(31336381410923,[]),(13,[]),(3,[]),(11,[]),(5182963088123,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(38591006210243,[]),(3,[]),(5,[]),(7,[]),(3,[]),(27566080945643,[]),(18707484091307,[]),(3,[]),(19,[]),(155,[]),(3,[]),(30318075689987,[]),(5,[]),(3,[]),(24871593644363,[]),(11,[]),(3,[]),(5,[]),(9140034265307,[]),(3,[]),(23122977344723,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21342393537803,[]),(13,[]),(3,[]),(5,[]),(55932439048187,[]),(3,[]),(31428334969763,[]),(17,[]),(3,[]),(7,[]),(52101429638483,[]),(3,[]),(65,[]),(5,[]),(3,[]),(38661799127603,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12112_521 : safe 1194913135 1189171200 2 521 52 :=
  scan_sound 1194913135 1189171200 2 521 [(155,[]),(65,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(61824366043763,[]),(3,[]),(5,[]),(36574429647347,[]),(3,[]),(19,[]),(7,[]),(3,[]),(26445477996947,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(19875911495483,[]),(32347035411203,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(34607265269987,[]),(19,[]),(3,[]),(35963326780907,[]),(5,[]),(3,[]),(29881303842203,[]),(65,[]),(3,[]),(5,[]),(65,[]),(3,[]),(13,[]),(47743768829507,[]),(3,[]),(29309729911067,[]),(95,[]),(3,[]),(7,[])] (by decide)
private lemma blocked12112 : barrier 1194913135 1189171200 2 := block (n:=180) (join z12112_265 (join z12112_393 z12112_521)) (by decide)
private lemma blocked12113 : barrier 1194913135 1189171200 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked12121 : barrier 70499874965 70180920320 1 := wide 422518193 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12122 : barrier 70499874965 70180920320 2 := wide 422518193 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12123 : barrier 70499874965 70180920320 3 := wide 422518193 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12131 : barrier 4159492622935 4140694118400 1 := wide 381061687043 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12132 : barrier 4159492622935 4140694118400 2 := wide 381061687043 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12133 : barrier 4159492622935 4140694118400 3 := wide 381061687043 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_265 : safe 37042307185 36901468800 1 265 64 :=
  scan_sound 37042307185 36901468800 1 265 [(5,[]),(3,[]),(1824141315817,[]),(1438123967963,[]),(3,[]),(5,[]),(1112614115009,[]),(3,[]),(1563441883933,[]),(1213890305231,[]),(3,[]),(7,[]),(17,[]),(3,[]),(477604685041,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1867696499159,[]),(3,[]),(65,[]),(1626849171581,[]),(3,[]),(162763584889,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1082820052879,[]),(652321903577,[]),(3,[]),(295,[]),(5,[]),(3,[]),(700759042147,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(165592764641,[]),(3,[]),(13,[]),(95,[]),(3,[]),(830736989611,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_393 : safe 37042307185 36901468800 1 393 64 :=
  scan_sound 37042307185 36901468800 1 393 [(3,[]),(5,[]),(2713142054249,[]),(3,[]),(721668631813,[]),(13,[]),(3,[]),(11,[]),(2326995024797,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1431091049767,[]),(377167322993,[]),(3,[]),(5,[]),(7,[]),(3,[]),(524515547323,[]),(155,[]),(3,[]),(19,[]),(2866160740307,[]),(3,[]),(737213999791,[]),(5,[]),(3,[]),(1683118848277,[]),(11,[]),(3,[]),(5,[]),(1198143976109,[]),(3,[]),(1867535424553,[]),(2457192410651,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3032346339787,[]),(13,[]),(3,[]),(5,[]),(2258749623779,[]),(3,[]),(2831974397503,[]),(17,[]),(3,[]),(7,[]),(3642035311127,[]),(3,[]),(1036807397011,[]),(5,[]),(3,[]),(2947144973497,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_521 : safe 37042307185 36901468800 1 521 64 :=
  scan_sound 37042307185 36901468800 1 521 [(2249375526253,[]),(2929356526751,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1598796137753,[]),(3,[]),(5,[]),(3699740685479,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(70565797591,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(2672447312789,[]),(3,[]),(7,[]),(11,[]),(3,[]),(4308168621919,[]),(19,[]),(3,[]),(682982805061,[]),(5,[]),(3,[]),(2405643803827,[]),(1431986453213,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(2234760863921,[]),(3,[]),(2889953867149,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(3813600799763,[]),(3,[]),(5,[]),(7,[]),(3,[]),(3880849264213,[]),(115,[]),(3,[]),(1812963541699,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_649 : safe 37042307185 36901468800 1 649 64 :=
  scan_sound 37042307185 36901468800 1 649 [(11,[]),(3,[]),(3688757364841,[]),(5,[]),(3,[]),(4705772256247,[]),(769527456833,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(4502999684021,[]),(3,[]),(4480318601329,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(4361647417943,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(854064012497,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1148072515867,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(1700257147481,[]),(3,[]),(11,[]),(2735872472807,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(2092574267003,[]),(3,[]),(5,[]),(612506444129,[]),(3,[]),(5440906346173,[]),(7,[]),(3,[]),(13,[]),(3094128725717,[]),(3,[]),(3953517935761,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_777 : safe 37042307185 36901468800 1 777 6 :=
  scan_sound 37042307185 36901468800 1 777 [(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(5640448654199,[])] (by decide)
private lemma blocked12211 : barrier 37042307185 36901468800 1 := block (n:=262) (join (join z12211_265 z12211_393) (join z12211_521 (join z12211_649 z12211_777))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12212_265 : safe 37042307185 36901468800 2 265 22 :=
  scan_sound 37042307185 36901468800 2 265 [(5,[]),(3,[]),(65,[]),(237243787537013,[]),(3,[]),(5,[]),(95,[]),(3,[]),(208067863920293,[]),(165682991414237,[]),(3,[]),(7,[]),(17,[]),(3,[]),(83400687559517,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(162469115281997,[])] (by decide)
private lemma blocked12212 : barrier 37042307185 36901468800 2 := block (n:=22) z12212_265 (by decide)
private lemma blocked12213 : barrier 37042307185 36901468800 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked12221 : barrier 2185496123915 2177801683680 1 := wide 296655362383 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12222 : barrier 2185496123915 2177801683680 2 := wide 296655362383 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12223 : barrier 2185496123915 2177801683680 3 := wide 296655362383 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12311 : barrier 1148311522735 1143982694400 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked12312 : barrier 1148311522735 1143982694400 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked12313 : barrier 1148311522735 1143982694400 3 := common 65 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z13111_265 : safe 27483002105 27353088000 1 265 64 :=
  scan_sound 27483002105 27353088000 1 265 [(5,[]),(3,[]),(1012142657249,[]),(975563631811,[]),(3,[]),(5,[]),(1318494978553,[]),(3,[]),(578889757301,[]),(819140029207,[]),(3,[]),(7,[]),(17,[]),(3,[]),(945032482217,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1279141858783,[]),(3,[]),(65,[]),(342968487637,[]),(3,[]),(641440356593,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1610755674151,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(208842878423,[]),(388725081169,[]),(3,[]),(295,[]),(5,[]),(3,[]),(1684140373259,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(820487849497,[]),(3,[]),(13,[]),(95,[]),(3,[]),(946471909907,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z13111_393 : safe 27483002105 27353088000 1 393 64 :=
  scan_sound 27483002105 27353088000 1 393 [(3,[]),(5,[]),(698046053473,[]),(3,[]),(1910962513181,[]),(13,[]),(3,[]),(11,[]),(210917790709,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1402238823599,[]),(28130865961,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2044346380451,[]),(155,[]),(3,[]),(19,[]),(469038230779,[]),(3,[]),(779604440567,[]),(5,[]),(3,[]),(2127313073069,[]),(11,[]),(3,[]),(5,[]),(2351968800133,[]),(3,[]),(725739193121,[]),(789740425987,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1651451026739,[]),(13,[]),(3,[]),(5,[]),(2611055629963,[]),(3,[]),(2577617469191,[]),(17,[]),(3,[]),(7,[]),(1748611711519,[]),(3,[]),(1887970551227,[]),(5,[]),(3,[]),(325000418609,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z13111_521 : safe 27483002105 27353088000 1 521 57 :=
  scan_sound 27483002105 27353088000 1 521 [(2084891797061,[]),(2571073695847,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1140020637841,[]),(3,[]),(5,[]),(2303368587823,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(524585150687,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1339200126253,[]),(3,[]),(7,[]),(11,[]),(3,[]),(263473658663,[]),(19,[]),(3,[]),(1581007149917,[]),(5,[]),(3,[]),(2323403763419,[]),(153094051381,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(800502668137,[]),(3,[]),(1507645953893,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(3326541723451,[]),(3,[])] (by decide)
private lemma blocked13111 : barrier 27483002105 27353088000 1 := block (n:=185) (join z13111_265 (join z13111_393 z13111_521)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z13112_265 : safe 27483002105 27353088000 2 265 34 :=
  scan_sound 27483002105 27353088000 2 265 [(5,[]),(3,[]),(65,[]),(27414401872141,[]),(3,[]),(5,[]),(95,[]),(3,[]),(149668929625021,[]),(566793378229,[]),(3,[]),(7,[]),(17,[]),(3,[]),(58234066140469,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(153102269077669,[]),(3,[]),(95,[]),(295711048001149,[]),(3,[]),(408660488882629,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(402889144057621,[])] (by decide)
private lemma blocked13112 : barrier 27483002105 27353088000 2 := block (n:=34) z13112_265 (by decide)
private lemma blocked13113 : barrier 27483002105 27353088000 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked13121 : barrier 1621497124195 1614288076800 1 := wide 198005925239 (by decide) (by decide) (by decide) (by decide)
private lemma blocked13122 : barrier 1621497124195 1614288076800 2 := wide 198005925239 (by decide) (by decide) (by decide) (by decide)
private lemma blocked13123 : barrier 1621497124195 1614288076800 3 := wide 198005925239 (by decide) (by decide) (by decide) (by decide)
private lemma blocked13211 : barrier 851973065255 848800512000 1 := wide 131638744051 (by decide) (by decide) (by decide) (by decide)
private lemma blocked13212 : barrier 851973065255 848800512000 2 := wide 131638744051 (by decide) (by decide) (by decide) (by decide)
private lemma blocked13213 : barrier 851973065255 848800512000 3 := wide 131638744051 (by decide) (by decide) (by decide) (by decide)
private lemma blocked14111 : barrier 632109048415 629123174400 1 := wide 100831232027 (by decide) (by decide) (by decide) (by decide)
private lemma blocked14112 : barrier 632109048415 629123174400 2 := wide 100831232027 (by decide) (by decide) (by decide) (by decide)
private lemma blocked14113 : barrier 632109048415 629123174400 3 := wide 100831232027 (by decide) (by decide) (by decide) (by decide)
private lemma blocked15111 : barrier 14538508113545 14469835161600 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked15112 : barrier 14538508113545 14469835161600 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked15113 : barrier 14538508113545 14469835161600 3 := common 65 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_265 : safe 987102155 983162880 1 265 64 :=
  scan_sound 987102155 983162880 1 265 [(5,[]),(3,[]),(5412801899,[]),(3154026913,[]),(3,[]),(5,[]),(23613581683,[]),(3,[]),(15388350407,[]),(43255620157,[]),(3,[]),(7,[]),(17,[]),(3,[]),(11460320771,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(4436655829,[]),(3,[]),(65,[]),(61155178471,[(202,302)]),(3,[]),(10771306523,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(18474489325,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(38076960893,[]),(19181477179,[]),(3,[]),(295,[]),(5,[]),(3,[]),(45611580089,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(41042382547,[]),(3,[]),(13,[]),(95,[]),(3,[]),(42457694225,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_393 : safe 987102155 983162880 1 393 64 :=
  scan_sound 987102155 983162880 1 393 [(3,[]),(5,[]),(7093084651,[]),(3,[]),(18691812095,[]),(13,[]),(3,[]),(11,[]),(49347995719,[]),(3,[]),(7,[]),(5,[]),(3,[]),(50765413829,[]),(66192267907,[]),(3,[]),(5,[]),(7,[]),(3,[]),(57897980993,[]),(155,[]),(3,[]),(19,[]),(79313651209,[]),(3,[]),(21937136093,[]),(5,[]),(3,[]),(17077208879,[]),(11,[]),(3,[]),(5,[]),(36047396215,[]),(3,[]),(76720356395,[]),(19078411873,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(25120897649,[]),(13,[]),(3,[]),(5,[]),(45141871417,[]),(3,[]),(24785674637,[]),(17,[]),(3,[]),(7,[]),(8391323029,[]),(3,[]),(10599745097,[]),(5,[]),(3,[]),(89838640859,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_521 : safe 987102155 983162880 1 521 64 :=
  scan_sound 987102155 983162880 1 521 [(86564715959,[]),(58031384749,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(70793868283,[]),(3,[]),(5,[]),(77955252805,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(67366004693,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(90814566319,[]),(3,[]),(7,[]),(11,[]),(3,[]),(69636370157,[]),(19,[]),(3,[]),(72270229439,[]),(5,[]),(3,[]),(67555893929,[]),(60479369479,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(44298110275,[]),(3,[]),(28722663959,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(110359455433,[]),(3,[]),(5,[]),(7,[]),(3,[]),(109706527727,[]),(115,[]),(3,[]),(39750443993,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_649 : safe 987102155 983162880 1 649 51 :=
  scan_sound 987102155 983162880 1 649 [(11,[]),(3,[]),(23218572011,[]),(5,[]),(3,[]),(123599506229,[]),(124695662323,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(94889357839,[]),(3,[]),(90149180291,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(130388425813,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(62554922659,[]),(3,[]),(23,[]),(5,[]),(3,[]),(22380259169,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(90772597435,[]),(3,[]),(11,[]),(3069196549,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[])] (by decide)
private lemma blocked21111 : barrier 987102155 983162880 1 := block (n:=243) (join (join z21111_265 z21111_393) (join z21111_521 z21111_649)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_265 : safe 987102155 983162880 2 265 64 :=
  scan_sound 987102155 983162880 2 265 [(5,[]),(3,[]),(65,[]),(8335663428175,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13853239598047,[]),(12831261513607,[]),(3,[]),(7,[]),(17,[]),(3,[]),(5013773852167,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(15865422090199,[]),(3,[]),(95,[]),(14388602577439,[]),(3,[]),(8950717203511,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(18008688900775,[]),(3,[]),(5,[]),(18610766830351,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(24591357955807,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(10896126404551,[]),(3,[]),(21252201768559,[]),(5,[]),(3,[]),(26274727642567,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_393 : safe 987102155 983162880 2 393 64 :=
  scan_sound 987102155 983162880 2 393 [(3,[]),(5,[]),(155,[]),(3,[]),(8652822420367,[]),(13,[]),(3,[]),(11,[]),(2585337111775,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(6170239451911,[]),(3,[]),(5,[]),(7,[]),(3,[]),(21442919027983,[]),(3425597548495,[]),(3,[]),(19,[]),(155,[]),(3,[]),(3114448086343,[]),(5,[]),(3,[]),(25974113494255,[]),(11,[]),(3,[]),(5,[]),(8476449703231,[]),(3,[]),(25481140010455,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(35846796250543,[]),(13,[]),(3,[]),(5,[]),(33498030728671,[]),(3,[]),(42370169238631,[]),(17,[]),(3,[]),(7,[]),(44938929335383,[]),(3,[]),(65,[]),(5,[]),(3,[]),(43519940489143,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_521 : safe 987102155 983162880 2 521 64 :=
  scan_sound 987102155 983162880 2 521 [(155,[]),(65,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(44752986591991,[]),(3,[]),(5,[]),(29880109190263,[]),(3,[]),(19,[]),(7,[]),(3,[]),(32767137835927,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(12904188392479,[]),(20233448505415,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(18015216717991,[]),(19,[]),(3,[]),(28469803490575,[]),(5,[]),(3,[]),(46538136240895,[]),(65,[]),(3,[]),(5,[]),(65,[]),(3,[]),(13,[]),(19081452051079,[]),(3,[]),(19861207031935,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(50128259403967,[]),(3,[]),(5,[]),(7,[]),(3,[]),(49611614588527,[]),(68370651515575,[]),(3,[]),(37744726523551,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_649 : safe 987102155 983162880 2 649 51 :=
  scan_sound 987102155 983162880 2 649 [(11,[]),(3,[]),(23465,[]),(5,[]),(3,[]),(65,[]),(55884080894311,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(75517878118063,[]),(3,[]),(9076892404999,[]),(7,[]),(3,[]),(56642235839719,[]),(5,[]),(3,[]),(13,[]),(95,[]),(3,[]),(5,[]),(17,[]),(3,[]),(68161127283511,[]),(19,[]),(3,[]),(7,[]),(78658127352391,[]),(3,[]),(23,[]),(5,[]),(3,[]),(94053584412367,[]),(7,[]),(3,[]),(5,[]),(76767415314943,[]),(3,[]),(17,[]),(95,[]),(3,[]),(11,[]),(4206333628663,[]),(3,[]),(44209073001439,[]),(5,[]),(3,[]),(7,[])] (by decide)
private lemma blocked21112 : barrier 987102155 983162880 2 := block (n:=243) (join (join z21112_265 z21112_393) (join z21112_521 z21112_649)) (by decide)
private lemma blocked21113 : barrier 987102155 983162880 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked21121 : barrier 58239027145 58022995968 1 := wide 41803793501 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21122 : barrier 58239027145 58022995968 2 := wide 41803793501 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21123 : barrier 58239027145 58022995968 3 := wide 41803793501 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21131 : barrier 3436102601555 3423373148160 1 := wide 450928538695 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21132 : barrier 3436102601555 3423373148160 2 := wide 450928538695 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21133 : barrier 3436102601555 3423373148160 3 := wide 450928538695 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21211_265 : safe 30600166805 30508773120 1 265 64 :=
  scan_sound 30600166805 30508773120 1 265 [(5,[]),(3,[]),(917168246069,[]),(263478392383,[]),(3,[]),(5,[]),(644494759981,[]),(3,[]),(1451261851481,[]),(1621255296547,[]),(3,[]),(7,[]),(17,[]),(3,[]),(618505201565,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(686298041995,[]),(3,[]),(65,[]),(1647239533369,[]),(3,[]),(324528374405,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1745593928675,[]),(203752894309,[]),(3,[]),(295,[]),(5,[]),(3,[]),(714771868199,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1747097333965,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1323044977103,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21211_393 : safe 30600166805 30508773120 1 393 64 :=
  scan_sound 30600166805 30508773120 1 393 [(3,[]),(5,[]),(1698039704245,[]),(3,[]),(2128796975393,[]),(13,[]),(3,[]),(11,[]),(32880633049,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1666171993499,[]),(749196702493,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1653419569055,[]),(155,[]),(3,[]),(19,[]),(2174587311319,[]),(3,[]),(501390482051,[]),(5,[]),(3,[]),(2137027245809,[]),(11,[]),(3,[]),(5,[]),(2477659329961,[]),(3,[]),(2346567864437,[]),(470507030911,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(975949353839,[]),(13,[]),(3,[]),(5,[]),(2884413245863,[]),(3,[]),(1251244761299,[]),(17,[]),(3,[]),(7,[]),(2711600013259,[]),(3,[]),(1559113372823,[]),(5,[]),(3,[]),(2419890976709,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21211_521 : safe 30600166805 30508773120 1 521 64 :=
  scan_sound 30600166805 30508773120 1 521 [(2713395067241,[]),(2609334111667,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1209523248805,[]),(3,[]),(5,[]),(1851832169755,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1684019091851,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1823335258225,[]),(3,[]),(7,[]),(11,[]),(3,[]),(495146322803,[]),(19,[]),(3,[]),(2235773294177,[]),(5,[]),(3,[]),(2812042875959,[]),(3001007250457,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(1725273464413,[]),(3,[]),(1599292489481,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(3679599647767,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2408298634289,[]),(115,[]),(3,[]),(1160502666503,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21211_649 : safe 30600166805 30508773120 1 649 64 :=
  scan_sound 30600166805 30508773120 1 649 [(11,[]),(3,[]),(80733647285,[]),(5,[]),(3,[]),(3524332596779,[]),(1740726149293,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(3843234897937,[]),(3,[]),(2524774344221,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(1440208230667,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(2785756379389,[]),(3,[]),(23,[]),(5,[]),(3,[]),(81928026239,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(360111619045,[]),(3,[]),(11,[]),(4160868100699,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(1268563606111,[]),(3,[]),(5,[]),(1829639621965,[]),(3,[]),(3361529470841,[]),(7,[]),(3,[]),(13,[]),(2566339163569,[]),(3,[]),(3904112464061,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21211_777 : safe 30600166805 30508773120 1 777 64 :=
  scan_sound 30600166805 30508773120 1 777 [(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(4620757097899,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(11720690249,[]),(3501293531539,[]),(3,[]),(5,[]),(19,[]),(3,[]),(3105250452749,[]),(832433435479,[]),(3,[]),(115,[]),(2654697417349,[]),(3,[]),(7,[]),(5,[]),(3,[]),(807656936519,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(2182625423341,[]),(3,[]),(65,[]),(383678796259,[]),(3,[]),(1732912351727,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(455036337109,[]),(3,[]),(1380603263297,[]),(65,[]),(3,[]),(1395781430039,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21211_905 : safe 30600166805 30508773120 1 905 50 :=
  scan_sound 30600166805 30508773120 1 905 [(5,[]),(2259102232627,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(2968656562633,[]),(3,[]),(2575848163733,[]),(23,[]),(3,[]),(5259506208779,[]),(13,[]),(3,[]),(4715535762617,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(3679212817351,[]),(3,[]),(2314531800563,[]),(7,[]),(3,[]),(813975225569,[]),(11,[]),(3,[]),(5193741441719,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(5328037360861,[]),(3,[]),(7,[]),(17,[])] (by decide)
private lemma blocked21211 : barrier 30600166805 30508773120 1 := block (n:=370) (join (join z21211_265 (join z21211_393 z21211_521)) (join z21211_649 (join z21211_777 z21211_905))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21212_265 : safe 30600166805 30508773120 2 265 30 :=
  scan_sound 30600166805 30508773120 2 265 [(5,[]),(3,[]),(65,[]),(212029988077777,[]),(3,[]),(5,[]),(95,[]),(3,[]),(88204203710785,[]),(62801278920601,[]),(3,[]),(7,[]),(17,[]),(3,[]),(409998787971865,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(59758189312585,[]),(3,[]),(95,[]),(206305586583553,[]),(3,[]),(506187804556009,[]),(11,[]),(3,[]),(17,[])] (by decide)
private lemma blocked21212 : barrier 30600166805 30508773120 2 := block (n:=30) z21212_265 (by decide)
private lemma blocked21213 : barrier 30600166805 30508773120 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked21221 : barrier 1805409841495 1800526093632 1 := wide 1562237290115 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21222 : barrier 1805409841495 1800526093632 2 := wide 1562237290115 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21223 : barrier 1805409841495 1800526093632 3 := wide 1562237290115 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21311 : barrier 948605170955 945802690560 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked21312 : barrier 948605170955 945802690560 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked21313 : barrier 948605170955 945802690560 3 := common 65 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_265 : safe 22703349565 22653711360 1 265 64 :=
  scan_sound 22703349565 22653711360 1 265 [(5,[]),(3,[]),(336477044173,[]),(763060127495,[]),(3,[]),(5,[]),(959525705477,[]),(3,[]),(91378658257,[]),(37996953803,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1088729207029,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(260766683123,[]),(3,[]),(65,[]),(820301342897,[]),(3,[]),(660536090269,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(278488332443,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1417944394891,[]),(1211192974973,[]),(3,[]),(295,[]),(5,[]),(3,[]),(97649135023,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(141404979365,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1629758534167,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_393 : safe 22703349565 22653711360 1 393 64 :=
  scan_sound 22703349565 22653711360 1 393 [(3,[]),(5,[]),(799777264973,[]),(3,[]),(387738576217,[]),(13,[]),(3,[]),(11,[]),(227061884753,[]),(3,[]),(7,[]),(5,[]),(3,[]),(531982372483,[]),(1224111558773,[]),(3,[]),(5,[]),(7,[]),(3,[]),(723167145319,[]),(155,[]),(3,[]),(19,[]),(144667655903,[]),(3,[]),(1158534038059,[]),(5,[]),(3,[]),(1938909180073,[]),(11,[]),(3,[]),(5,[]),(761674011041,[]),(3,[]),(320467678477,[]),(1109233078343,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(125398197943,[]),(13,[]),(3,[]),(5,[]),(615077310767,[]),(3,[]),(2215481040379,[]),(17,[]),(3,[]),(7,[]),(1366462537523,[]),(3,[]),(2078208895135,[]),(5,[]),(3,[]),(1728512644573,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_521 : safe 22703349565 22653711360 1 521 64 :=
  scan_sound 22703349565 22653711360 1 521 [(1113861440353,[]),(541032760283,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(27597934013,[]),(3,[]),(5,[]),(1478573964803,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1500290297587,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(2245107428393,[]),(3,[]),(7,[]),(11,[]),(3,[]),(981398697883,[]),(19,[]),(3,[]),(1440710123161,[]),(5,[]),(3,[]),(220087970623,[]),(1155477781649,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(2429478407093,[]),(3,[]),(941919819265,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1756760292383,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1152118792681,[]),(115,[]),(3,[]),(2042723123599,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_649 : safe 22703349565 22653711360 1 649 64 :=
  scan_sound 22703349565 22653711360 1 649 [(11,[]),(3,[]),(2933363323981,[]),(5,[]),(3,[]),(1882680664723,[]),(2856680107397,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1070610845897,[]),(3,[]),(1415822643061,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(288901189235,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(2739261038933,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1750148056903,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(1154389691645,[]),(3,[]),(11,[]),(1787879777603,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(2763628339751,[]),(3,[]),(5,[]),(2639114712869,[]),(3,[]),(2484450518257,[]),(7,[]),(3,[]),(13,[]),(1031391204713,[]),(3,[]),(2362183499029,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_777 : safe 22703349565 22653711360 1 777 64 :=
  scan_sound 22703349565 22653711360 1 777 [(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(3332976202259,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1403227290433,[]),(1716147810491,[]),(3,[]),(5,[]),(19,[]),(3,[]),(676649925349,[]),(6437575007,[]),(3,[]),(115,[]),(1029322187933,[]),(3,[]),(7,[]),(5,[]),(3,[]),(717020325583,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(1558402037957,[]),(3,[]),(65,[]),(206955088523,[]),(3,[]),(1574542518583,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(3584996949869,[]),(3,[]),(2998947022969,[]),(65,[]),(3,[]),(680670585631,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_905 : safe 22703349565 22653711360 1 905 64 :=
  scan_sound 22703349565 22653711360 1 905 [(5,[]),(2129685506651,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(2319040714433,[]),(3,[]),(1845179082541,[]),(23,[]),(3,[]),(222630112627,[]),(13,[]),(3,[]),(3170812985905,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(587662912079,[]),(3,[]),(2215282740763,[]),(7,[]),(3,[]),(3554668151065,[]),(11,[]),(3,[]),(2941163251135,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(3646649362997,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(1671109155833,[]),(3,[]),(65,[]),(5,[]),(3,[]),(616240405483,[]),(3901689631709,[]),(3,[]),(5,[]),(13,[]),(3,[]),(3390108666895,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1033 : safe 22703349565 22653711360 1 1033 64 :=
  scan_sound 22703349565 22653711360 1 1033 [(1690073764193,[]),(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1867786072273,[]),(45528882635,[]),(3,[]),(5,[]),(7,[]),(3,[]),(295,[]),(95,[]),(3,[]),(11,[]),(7872100013,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(2917987139927,[]),(3,[]),(65,[]),(2289966360533,[]),(3,[]),(878713600801,[]),(7,[]),(3,[]),(115,[]),(5,[]),(3,[]),(2322066173893,[]),(11,[]),(3,[]),(5,[]),(65,[]),(3,[]),(19,[]),(2218689450947,[]),(3,[]),(7,[]),(1950937510913,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(4569103496983,[]),(1763128225769,[]),(3,[]),(13,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1161 : safe 22703349565 22653711360 1 1161 64 :=
  scan_sound 22703349565 22653711360 1 1161 [(3,[]),(2111401367899,[]),(5,[]),(3,[]),(7,[]),(3986594214035,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1578644773693,[]),(7,[]),(3,[]),(2946216778627,[]),(29,[]),(3,[]),(2477489522113,[]),(5,[]),(3,[]),(11,[]),(1872442879289,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(2359113696029,[]),(3,[]),(4166605258153,[]),(23,[]),(3,[]),(4102464401743,[]),(5,[]),(3,[]),(3051660894733,[]),(5430388585799,[]),(3,[]),(5,[]),(1174078943045,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(322837595273,[]),(3,[]),(7,[]),(5,[]),(3,[]),(275289815803,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(461849647837,[]),(2284065751703,[]),(3,[]),(2609232128803,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1289 : safe 22703349565 22653711360 1 1289 42 :=
  scan_sound 22703349565 22653711360 1 1289 [(5379517864033,[]),(95,[]),(3,[]),(5,[]),(295,[]),(3,[]),(155,[]),(1391203436159,[]),(3,[]),(520176954571,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(3998929213423,[]),(86764476737,[]),(3,[]),(5,[]),(92135468519,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(3217783669657,[]),(29,[]),(3,[]),(95,[]),(37,[]),(3,[])] (by decide)
private lemma blocked22111 : barrier 22703349565 22653711360 1 := block (n:=554) (join (join (join z22111_265 z22111_393) (join z22111_521 z22111_649)) (join (join z22111_777 z22111_905) (join z22111_1033 (join z22111_1161 z22111_1289)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22112_265 : safe 22703349565 22653711360 2 265 42 :=
  scan_sound 22703349565 22653711360 2 265 [(5,[]),(3,[]),(65,[]),(216150084641417,[]),(3,[]),(5,[]),(95,[]),(3,[]),(289485798317945,[]),(285057611834897,[]),(3,[]),(7,[]),(17,[]),(3,[]),(38360345879441,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(358402693191233,[]),(3,[]),(95,[]),(415776737792825,[]),(3,[]),(79964196466913,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(459220767217649,[]),(3,[]),(5,[]),(490883353098185,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[])] (by decide)
private lemma blocked22112 : barrier 22703349565 22653711360 2 := block (n:=42) z22112_265 (by decide)
private lemma blocked22113 : barrier 22703349565 22653711360 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked22121 : barrier 1339497624335 1336946532096 1 := wide 706817980075 (by decide) (by decide) (by decide) (by decide)
private lemma blocked22122 : barrier 1339497624335 1336946532096 2 := wide 706817980075 (by decide) (by decide) (by decide) (by decide)
private lemma blocked22123 : barrier 1339497624335 1336946532096 3 := wide 706817980075 (by decide) (by decide) (by decide) (by decide)
private lemma blocked22211 : barrier 703803836515 702972980640 1 := wide 67590780695 (by decide) (by decide) (by decide) (by decide)
private lemma blocked22212 : barrier 703803836515 702972980640 2 := wide 67590780695 (by decide) (by decide) (by decide) (by decide)
private lemma blocked22213 : barrier 703803836515 702972980640 3 := wide 67590780695 (by decide) (by decide) (by decide) (by decide)
private lemma blocked23111 : barrier 522177039995 521076326400 1 := wide 33444225919 (by decide) (by decide) (by decide) (by decide)
private lemma blocked23112 : barrier 522177039995 521076326400 2 := wide 33444225919 (by decide) (by decide) (by decide) (by decide)
private lemma blocked23113 : barrier 522177039995 521076326400 3 := wide 33444225919 (by decide) (by decide) (by decide) (by decide)
private lemma blocked23211 : barrier 16187488239845 16169649753600 1 := wide 2363466618529 (by decide) (by decide) (by decide) (by decide)
private lemma blocked23212 : barrier 16187488239845 16169649753600 2 := wide 2363466618529 (by decide) (by decide) (by decide) (by decide)
private lemma blocked23213 : barrier 16187488239845 16169649753600 3 := wide 2363466618529 (by decide) (by decide) (by decide) (by decide)
private lemma blocked24111 : barrier 12010071919885 11984796472320 1 := wide 376820697305 (by decide) (by decide) (by decide) (by decide)
private lemma blocked24112 : barrier 12010071919885 11984796472320 2 := wide 376820697305 (by decide) (by decide) (by decide) (by decide)
private lemma blocked24113 : barrier 12010071919885 11984796472320 3 := wide 376820697305 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_265 : safe 18754940945 18682675200 1 265 64 :=
  scan_sound 18754940945 18682675200 1 265 [(5,[]),(3,[]),(331143436361,[]),(453949330939,[]),(3,[]),(5,[]),(336633781537,[]),(3,[]),(244718077949,[]),(324849106543,[]),(3,[]),(7,[]),(17,[]),(3,[]),(169656830033,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(35145609847,[]),(3,[]),(65,[]),(947260844893,[]),(3,[]),(191678617817,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(644395635199,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1166010228527,[]),(1241724707641,[]),(3,[]),(295,[]),(5,[]),(3,[]),(70147173251,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(736143707713,[]),(3,[]),(13,[]),(95,[]),(3,[]),(576886107083,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_393 : safe 18754940945 18682675200 1 393 64 :=
  scan_sound 18754940945 18682675200 1 393 [(3,[]),(5,[]),(1012042138057,[]),(3,[]),(1235084377829,[]),(13,[]),(3,[]),(11,[]),(207013381501,[]),(3,[]),(7,[]),(5,[]),(3,[]),(383816365511,[]),(974460135889,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1480982359259,[]),(155,[]),(3,[]),(19,[]),(1463799282931,[]),(3,[]),(1624368968783,[]),(5,[]),(3,[]),(480004298741,[]),(11,[]),(3,[]),(5,[]),(1200626565517,[]),(3,[]),(513952876169,[]),(1656500586043,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1657957716971,[]),(13,[]),(3,[]),(5,[]),(102349007107,[]),(3,[]),(395841539039,[]),(17,[]),(3,[]),(7,[]),(1403856068791,[]),(3,[]),(805811061683,[]),(5,[]),(3,[]),(955272875801,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_521 : safe 18754940945 18682675200 1 521 64 :=
  scan_sound 18754940945 18682675200 1 521 [(145155582029,[]),(519825771583,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1033684601209,[]),(3,[]),(5,[]),(1137707446087,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(264382236023,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(569012911477,[]),(3,[]),(7,[]),(11,[]),(3,[]),(1143924749567,[]),(19,[]),(3,[]),(1953241382693,[]),(5,[]),(3,[]),(1840069607891,[]),(1679125623229,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(1365728685073,[]),(3,[]),(981150043757,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1998019572019,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1731185197109,[]),(115,[]),(3,[]),(384046629347,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_649 : safe 18754940945 18682675200 1 649 64 :=
  scan_sound 18754940945 18682675200 1 649 [(11,[]),(3,[]),(1850229281993,[]),(5,[]),(3,[]),(279075635351,[]),(1439700079009,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1762765217173,[]),(3,[]),(1916172561617,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(353643966199,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(2204869892401,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1582230942011,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(2496339922873,[]),(3,[]),(11,[]),(2516774385031,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(1500244304539,[]),(3,[]),(5,[]),(2813080871617,[]),(3,[]),(443973141149,[]),(7,[]),(3,[]),(13,[]),(2822321153461,[]),(3,[]),(1041529522673,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_777 : safe 18754940945 18682675200 1 777 1 :=
  scan_sound 18754940945 18682675200 1 777 [(3,[])] (by decide)
private lemma blocked31111 : barrier 18754940945 18682675200 1 := block (n:=257) (join (join z31111_265 z31111_393) (join z31111_521 (join z31111_649 z31111_777))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31112_265 : safe 18754940945 18682675200 2 265 51 :=
  scan_sound 18754940945 18682675200 2 265 [(5,[]),(3,[]),(65,[]),(51890854462549,[]),(3,[]),(5,[]),(95,[]),(3,[]),(132714484164229,[]),(29818433429821,[]),(3,[]),(7,[]),(17,[]),(3,[]),(167669529260221,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(58316861919661,[]),(3,[]),(95,[]),(140300211703621,[]),(3,[]),(346250172086221,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(77877703832989,[]),(3,[]),(5,[]),(331235300544661,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(241062462072709,[]),(19,[]),(3,[]),(5,[])] (by decide)
private lemma blocked31112 : barrier 18754940945 18682675200 2 := block (n:=51) z31112_265 (by decide)
private lemma blocked31113 : barrier 18754940945 18682675200 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked31121 : barrier 1106541515755 1102589214720 1 := wide 199577776079 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31122 : barrier 1106541515755 1102589214720 2 := wide 199577776079 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31123 : barrier 1106541515755 1102589214720 3 := wide 199577776079 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31211 : barrier 581403169295 579746764800 1 := wide 15179358379 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31212 : barrier 581403169295 579746764800 2 := wide 15179358379 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31213 : barrier 581403169295 579746764800 3 := wide 15179358379 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32111 : barrier 431363641735 430479974400 1 := wide 29302945043 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32112 : barrier 431363641735 430479974400 2 := wide 29302945043 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32113 : barrier 431363641735 430479974400 3 := wide 29302945043 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32211 : barrier 13372272893785 13358331705600 1 := wide 2625484455053 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32212 : barrier 13372272893785 13358331705600 2 := wide 2625484455053 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32213 : barrier 13372272893785 13358331705600 3 := wide 2625484455053 (by decide) (by decide) (by decide) (by decide)
private lemma blocked33111 : barrier 9921363759905 9901817856000 1 := wide 1472291026021 (by decide) (by decide) (by decide) (by decide)
private lemma blocked33112 : barrier 9921363759905 9901817856000 2 := wide 1472291026021 (by decide) (by decide) (by decide) (by decide)
private lemma blocked33113 : barrier 9921363759905 9901817856000 3 := wide 1472291026021 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z41111_265 : safe 356343877955 354973409280 1 265 64 :=
  scan_sound 356343877955 354973409280 1 265 [(5,[]),(3,[]),(5131937245619,[]),(15559360405369,[]),(3,[]),(5,[]),(319089925243,[]),(3,[]),(5843542800815,[]),(18055476210613,[]),(3,[]),(7,[]),(17,[]),(3,[]),(3859637602955,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(7989559589005,[]),(3,[]),(65,[]),(21809428673743,[]),(3,[]),(21267272915171,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(7223224867813,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(18431813902325,[]),(16323689902339,[]),(3,[]),(295,[]),(5,[]),(3,[]),(16837999211729,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(11408063744731,[]),(3,[]),(13,[]),(95,[]),(3,[]),(16650383363177,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z41111_393 : safe 356343877955 354973409280 1 393 64 :=
  scan_sound 356343877955 354973409280 1 393 [(3,[]),(5,[]),(5576389659187,[]),(3,[]),(25151059924007,[]),(13,[]),(3,[]),(11,[]),(6864264607279,[]),(3,[]),(7,[]),(5,[]),(3,[]),(4819673641469,[]),(4859171705611,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23501215254809,[]),(155,[]),(3,[]),(19,[]),(1737670585249,[]),(3,[]),(19685718432341,[]),(5,[]),(3,[]),(5351480039639,[]),(11,[]),(3,[]),(5,[]),(23063638911967,[]),(3,[]),(26404322577011,[]),(5311719880249,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(23629074499529,[]),(13,[]),(3,[]),(5,[]),(33373184913745,[]),(3,[]),(31470307620485,[]),(17,[]),(3,[]),(7,[]),(25316930246989,[]),(3,[]),(16427999076833,[]),(5,[]),(3,[]),(31416889282979,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z41111_521 : safe 356343877955 354973409280 1 521 64 :=
  scan_sound 356343877955 354973409280 1 521 [(18938682147359,[]),(17474328740005,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(10117594282435,[]),(3,[]),(5,[]),(8933777818237,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(6614862444941,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(22899290754391,[]),(3,[]),(7,[]),(11,[]),(3,[]),(29946088164581,[]),(19,[]),(3,[]),(20669029325543,[]),(5,[]),(3,[]),(31709969428289,[]),(13033134399727,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(23325284585419,[]),(3,[]),(42765837830015,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(29533899419233,[]),(3,[]),(5,[]),(7,[]),(3,[]),(30096095811479,[]),(115,[]),(3,[]),(32981143834865,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z41111_649 : safe 356343877955 354973409280 1 649 64 :=
  scan_sound 356343877955 354973409280 1 649 [(11,[]),(3,[]),(6720792922931,[]),(5,[]),(3,[]),(8410014217709,[]),(32148131194363,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(20149513695415,[]),(3,[]),(25879500874763,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(9246054898189,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(8074267562539,[]),(3,[]),(23,[]),(5,[]),(3,[]),(35102870519609,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(47460186317443,[]),(3,[]),(11,[]),(32857856011069,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(32648194208857,[]),(3,[]),(5,[]),(39591492007003,[]),(3,[]),(2149337720975,[]),(7,[]),(3,[]),(13,[]),(5165808782359,[]),(3,[]),(36869567411819,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z41111_777 : safe 356343877955 354973409280 1 777 2 :=
  scan_sound 356343877955 354973409280 1 777 [(3,[]),(19,[])] (by decide)
private lemma blocked41111 : barrier 356343877955 354973409280 1 := block (n:=258) (join (join z41111_265 z41111_393) (join z41111_521 (join z41111_649 z41111_777))) (by decide)
private lemma blocked41112 : barrier 356343877955 354973409280 2 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked41113 : barrier 356343877955 354973409280 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked41211 : barrier 11046660216605 11015268606720 1 := wide 591988891657 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41212 : barrier 11046660216605 11015268606720 2 := wide 591988891657 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41213 : barrier 11046660216605 11015268606720 3 := wide 591988891657 (by decide) (by decide) (by decide) (by decide)
private lemma blocked42111 : barrier 8195909192965 8179178972160 1 := wide 1228624864001 (by decide) (by decide) (by decide) (by decide)
private lemma blocked42112 : barrier 8195909192965 8179178972160 2 := wide 1228624864001 (by decide) (by decide) (by decide) (by decide)
private lemma blocked42113 : barrier 8195909192965 8179178972160 3 := wide 1228624864001 (by decide) (by decide) (by decide) (by decide)
private lemma blocked51111 : barrier 6770533681145 6744497356800 1 := wide 1258365776749 (by decide) (by decide) (by decide) (by decide)
private lemma blocked51112 : barrier 6770533681145 6744497356800 2 := wide 1258365776749 (by decide) (by decide) (by decide) (by decide)
private lemma blocked51113 : barrier 6770533681145 6744497356800 3 := wide 1258365776749 (by decide) (by decide) (by decide) (by decide)

private def geomSum (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomSum x e + x^(e+1)

private lemma sigSum {x : ℕ} (X : x.Prime) (e : ℕ) : sig (x^e) = geomSum x e := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow (f:=fun i => i) X]
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [Finset.sum_range_succ,ih,geomSum]

private def certified (N D : ℕ) : List ℕ → Prop
  | [] => 3*N*265^3 < 10^21 → barrier N D 1 ∧ barrier N D 2 ∧ barrier N D 3
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*265^3) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*265^3) :
    above N D x k xs := by
  intro e h hx
  apply vacant
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))

private lemma takeCase {N D x k : ℕ} {xs : List ℕ}
    (here : certified (N*x^k) (D*geomSum x k) xs) (rest : above N D x (k+1) xs) :
    above N D x k xs := by
  intro e he hx
  rcases he.eq_or_lt with rfl|lt
  · exact here
  · exact rest _ lt hx

private lemma branch {N D x : ℕ} {xs : List ℕ}
    (h : above N D x 1 xs) : certified N D (x::xs) := h

private lemma row1111 : certified 51952745 51609600 [] := fun _ => ⟨blocked11111,blocked11112,blocked11113⟩

private lemma row1112 : certified 3065211955 3045826560 [] := fun _ => ⟨blocked11121,blocked11122,blocked11123⟩

private lemma row1113 : certified 180847505345 179704627200 [] := fun _ => ⟨blocked11131,blocked11132,blocked11133⟩

private lemma row1114 : certified 10670002815355 10602573864960 [] := fun _ => ⟨blocked11141,blocked11142,blocked11143⟩

private lemma row111 : certified 880555 860160 [59] := branch (takeCase row1111 (takeCase row1112 (takeCase row1113 (takeCase row1114 (capEnd (by decide))))))

private lemma row1121 : certified 1610535095 1601510400 [] := fun _ => ⟨blocked11211,blocked11212,blocked11213⟩

private lemma row1122 : certified 95021570605 94515805440 [] := fun _ => ⟨blocked11221,blocked11222,blocked11223⟩

private lemma row1123 : certified 5606272665695 5576459212800 [] := fun _ => ⟨blocked11231,blocked11232,blocked11233⟩

private lemma row112 : certified 27297205 26691840 [59] := branch (takeCase row1121 (takeCase row1122 (takeCase row1123 (capEnd (by decide)))))

private lemma row1131 : certified 49926587945 49648435200 [] := fun _ => ⟨blocked11311,blocked11312,blocked11313⟩

private lemma row1132 : certified 2945668688755 2930085150720 [] := fun _ => ⟨blocked11321,blocked11322,blocked11323⟩

private lemma row113 : certified 846213355 827473920 [59] := branch (takeCase row1131 (takeCase row1132 (capEnd (by decide))))

private lemma row1141 : certified 1547724226295 1539103104000 [] := fun _ => ⟨blocked11411,blocked11412,blocked11413⟩

private lemma row114 : certified 26232614005 25651718400 [59] := branch (takeCase row1141 (capEnd (by decide)))

private lemma row115 : certified 813211034155 795203297280 [59] := branch (capEnd (by decide))

private lemma row11 : certified 28405 26880 [31, 59] := branch (takeCase row111 (takeCase row112 (takeCase row113 (takeCase row114 (takeCase row115 (capEnd (by decide)))))))

private lemma row1211 : certified 1194913135 1189171200 [] := fun _ => ⟨blocked12111,blocked12112,blocked12113⟩

private lemma row1212 : certified 70499874965 70180920320 [] := fun _ => ⟨blocked12121,blocked12122,blocked12123⟩

private lemma row1213 : certified 4159492622935 4140694118400 [] := fun _ => ⟨blocked12131,blocked12132,blocked12133⟩

private lemma row121 : certified 20252765 19819520 [59] := branch (takeCase row1211 (takeCase row1212 (takeCase row1213 (capEnd (by decide)))))

private lemma row1221 : certified 37042307185 36901468800 [] := fun _ => ⟨blocked12211,blocked12212,blocked12213⟩

private lemma row1222 : certified 2185496123915 2177801683680 [] := fun _ => ⟨blocked12221,blocked12222,blocked12223⟩

private lemma row122 : certified 627835715 615024480 [59] := branch (takeCase row1221 (takeCase row1222 (capEnd (by decide))))

private lemma row1231 : certified 1148311522735 1143982694400 [] := fun _ => ⟨blocked12311,blocked12312,blocked12313⟩

private lemma row123 : certified 19462907165 19066378240 [59] := branch (takeCase row1231 (capEnd (by decide)))

private lemma row124 : certified 603350122115 591058344800 [59] := branch (capEnd (by decide))

private lemma row12 : certified 653315 619360 [31, 59] := branch (takeCase row121 (takeCase row122 (takeCase row123 (takeCase row124 (capEnd (by decide))))))

private lemma row1311 : certified 27483002105 27353088000 [] := fun _ => ⟨blocked13111,blocked13112,blocked13113⟩

private lemma row1312 : certified 1621497124195 1614288076800 [] := fun _ => ⟨blocked13121,blocked13122,blocked13123⟩

private lemma row131 : certified 465813595 455884800 [59] := branch (takeCase row1311 (takeCase row1312 (capEnd (by decide))))

private lemma row1321 : certified 851973065255 848800512000 [] := fun _ => ⟨blocked13211,blocked13212,blocked13213⟩

private lemma row132 : certified 14440221445 14146675200 [59] := branch (takeCase row1321 (capEnd (by decide)))

private lemma row133 : certified 447646864795 438561177600 [59] := branch (capEnd (by decide))

private lemma row134 : certified 13877052808645 13595410752000 [59] := branch (capEnd (by decide))

private lemma row13 : certified 15026245 14246400 [31, 59] := branch (takeCase row131 (takeCase row132 (takeCase row133 (takeCase row134 (capEnd (by decide))))))

private lemma row1411 : certified 632109048415 629123174400 [] := fun _ => ⟨blocked14111,blocked14112,blocked14113⟩

private lemma row141 : certified 10713712685 10485386240 [59] := branch (takeCase row1411 (capEnd (by decide)))

private lemma row142 : certified 332125093235 325374641760 [59] := branch (capEnd (by decide))

private lemma row143 : certified 10295877890285 10086941562880 [59] := branch (capEnd (by decide))

private lemma row14 : certified 345603635 327668320 [31, 59] := branch (takeCase row141 (takeCase row142 (takeCase row143 (capEnd (by decide)))))

private lemma row1511 : certified 14538508113545 14469835161600 [] := fun _ => ⟨blocked15111,blocked15112,blocked15113⟩

private lemma row151 : certified 246415391755 241163919360 [59] := branch (takeCase row1511 (capEnd (by decide)))

private lemma row152 : certified 7638877144405 7483617872640 [59] := branch (capEnd (by decide))

private lemma row15 : certified 7948883605 7536372480 [31, 59] := branch (takeCase row151 (takeCase row152 (capEnd (by decide))))

private lemma row161 : certified 5667554010365 5546770181120 [59] := branch (capEnd (by decide))

private lemma row16 : certified 182824322915 173336568160 [31, 59] := branch (takeCase row161 (capEnd (by decide)))

private lemma row17 : certified 4204959427045 3986741068800 [31, 59] := branch (capEnd (by decide))

private lemma row1 : certified 1235 1120 [23, 31, 59] := branch (takeCase row11 (takeCase row12 (takeCase row13 (takeCase row14 (takeCase row15 (takeCase row16 (takeCase row17 (capEnd (by decide)))))))))

private lemma row2111 : certified 987102155 983162880 [] := fun _ => ⟨blocked21111,blocked21112,blocked21113⟩

private lemma row2112 : certified 58239027145 58022995968 [] := fun _ => ⟨blocked21121,blocked21122,blocked21123⟩

private lemma row2113 : certified 3436102601555 3423373148160 [] := fun _ => ⟨blocked21131,blocked21132,blocked21133⟩

private lemma row211 : certified 16730545 16386048 [59] := branch (takeCase row2111 (takeCase row2112 (takeCase row2113 (capEnd (by decide)))))

private lemma row2121 : certified 30600166805 30508773120 [] := fun _ => ⟨blocked21211,blocked21212,blocked21213⟩

private lemma row2122 : certified 1805409841495 1800526093632 [] := fun _ => ⟨blocked21221,blocked21222,blocked21223⟩

private lemma row212 : certified 518646895 508479552 [59] := branch (takeCase row2121 (takeCase row2122 (capEnd (by decide))))

private lemma row2131 : certified 948605170955 945802690560 [] := fun _ => ⟨blocked21311,blocked21312,blocked21313⟩

private lemma row213 : certified 16078053745 15763378176 [59] := branch (takeCase row2131 (capEnd (by decide)))

private lemma row214 : certified 498419666095 488665235520 [59] := branch (capEnd (by decide))

private lemma row215 : certified 15451009648945 15148622813184 [59] := branch (capEnd (by decide))

private lemma row21 : certified 539695 512064 [31, 59] := branch (takeCase row211 (takeCase row212 (takeCase row213 (takeCase row214 (takeCase row215 (capEnd (by decide)))))))

private lemma row2211 : certified 22703349565 22653711360 [] := fun _ => ⟨blocked22111,blocked22112,blocked22113⟩

private lemma row2212 : certified 1339497624335 1336946532096 [] := fun _ => ⟨blocked22121,blocked22122,blocked22123⟩

private lemma row221 : certified 384802535 377561856 [59] := branch (takeCase row2211 (takeCase row2212 (capEnd (by decide))))

private lemma row2221 : certified 703803836515 702972980640 [] := fun _ => ⟨blocked22211,blocked22212,blocked22213⟩

private lemma row222 : certified 11928878585 11716216344 [59] := branch (takeCase row2221 (capEnd (by decide)))

private lemma row223 : certified 369795236135 363214505472 [59] := branch (capEnd (by decide))

private lemma row224 : certified 11463652320185 11259661468440 [59] := branch (capEnd (by decide))

private lemma row22 : certified 12412985 11798808 [31, 59] := branch (takeCase row221 (takeCase row222 (takeCase row223 (takeCase row224 (capEnd (by decide))))))

private lemma row2311 : certified 522177039995 521076326400 [] := fun _ => ⟨blocked23111,blocked23112,blocked23113⟩

private lemma row231 : certified 8850458305 8684605440 [59] := branch (takeCase row2311 (capEnd (by decide)))

private lemma row2321 : certified 16187488239845 16169649753600 [] := fun _ => ⟨blocked23211,blocked23212,blocked23213⟩

private lemma row232 : certified 274364207455 269494162560 [59] := branch (takeCase row2321 (capEnd (by decide)))

private lemma row233 : certified 8505290431105 8354590433280 [59] := branch (capEnd (by decide))

private lemma row23 : certified 285498655 271393920 [31, 59] := branch (takeCase row231 (takeCase row232 (takeCase row233 (capEnd (by decide)))))

private lemma row2411 : certified 12010071919885 11984796472320 [] := fun _ => ⟨blocked24111,blocked24112,blocked24113⟩

private lemma row241 : certified 203560541015 199746607872 [59] := branch (takeCase row2411 (capEnd (by decide)))

private lemma row242 : certified 6310376771465 6198386925528 [59] := branch (capEnd (by decide))

private lemma row24 : certified 6566469065 6242081496 [31, 59] := branch (takeCase row241 (takeCase row242 (capEnd (by decide))))

private lemma row251 : certified 4681892443345 4594172663808 [59] := branch (capEnd (by decide))

private lemma row25 : certified 151028788495 143567895744 [31, 59] := branch (takeCase row251 (capEnd (by decide)))

private lemma row26 : certified 3473662135385 3302061623448 [31, 59] := branch (capEnd (by decide))

private lemma row2 : certified 23465 21336 [23, 31, 59] := branch (takeCase row21 (takeCase row22 (takeCase row23 (takeCase row24 (takeCase row25 (takeCase row26 (capEnd (by decide))))))))

private lemma row3111 : certified 18754940945 18682675200 [] := fun _ => ⟨blocked31111,blocked31112,blocked31113⟩

private lemma row3112 : certified 1106541515755 1102589214720 [] := fun _ => ⟨blocked31121,blocked31122,blocked31123⟩

private lemma row311 : certified 317880355 311377920 [59] := branch (takeCase row3111 (takeCase row3112 (capEnd (by decide))))

private lemma row3121 : certified 581403169295 579746764800 [] := fun _ => ⟨blocked31211,blocked31212,blocked31213⟩

private lemma row312 : certified 9854291005 9662446080 [59] := branch (takeCase row3121 (capEnd (by decide)))

private lemma row313 : certified 305483021155 299545559040 [59] := branch (capEnd (by decide))

private lemma row314 : certified 9469973655805 9285922060800 [59] := branch (capEnd (by decide))

private lemma row31 : certified 10254205 9730560 [31, 59] := branch (takeCase row311 (takeCase row312 (takeCase row313 (takeCase row314 (capEnd (by decide))))))

private lemma row3211 : certified 431363641735 430479974400 [] := fun _ => ⟨blocked32111,blocked32112,blocked32113⟩

private lemma row321 : certified 7311248165 7174666240 [59] := branch (takeCase row3211 (capEnd (by decide)))

private lemma row3221 : certified 13372272893785 13358331705600 [] := fun _ => ⟨blocked32211,blocked32212,blocked32213⟩

private lemma row322 : certified 226648693115 222638861760 [59] := branch (takeCase row3221 (capEnd (by decide)))

private lemma row323 : certified 7026109486565 6902028922880 [59] := branch (capEnd (by decide))

private lemma row32 : certified 235846715 224208320 [31, 59] := branch (takeCase row321 (takeCase row322 (takeCase row323 (capEnd (by decide)))))

private lemma row3311 : certified 9921363759905 9901817856000 [] := fun _ => ⟨blocked33111,blocked33112,blocked33113⟩

private lemma row331 : certified 168158707795 165030297600 [59] := branch (takeCase row3311 (capEnd (by decide)))

private lemma row332 : certified 5212919941645 5121096422400 [59] := branch (capEnd (by decide))

private lemma row33 : certified 5424474445 5157196800 [31, 59] := branch (takeCase row331 (takeCase row332 (capEnd (by decide))))

private lemma row341 : certified 3867650279285 3795709818880 [59] := branch (capEnd (by decide))

private lemma row34 : certified 124762912235 118615931840 [31, 59] := branch (takeCase row341 (capEnd (by decide)))

private lemma row35 : certified 2869546981405 2728166837760 [31, 59] := branch (capEnd (by decide))

private lemma row3 : certified 445835 405440 [23, 31, 59] := branch (takeCase row31 (takeCase row32 (takeCase row33 (takeCase row34 (takeCase row35 (capEnd (by decide)))))))

private lemma row4111 : certified 356343877955 354973409280 [] := fun _ => ⟨blocked41111,blocked41112,blocked41113⟩

private lemma row411 : certified 6039726745 5916223488 [59] := branch (takeCase row4111 (capEnd (by decide)))

private lemma row4121 : certified 11046660216605 11015268606720 [] := fun _ => ⟨blocked41211,blocked41212,blocked41213⟩

private lemma row412 : certified 187231529095 183587810112 [59] := branch (takeCase row4121 (capEnd (by decide)))

private lemma row413 : certified 5804177401945 5691406995456 [59] := branch (capEnd (by decide))

private lemma row41 : certified 194829895 184881984 [31, 59] := branch (takeCase row411 (takeCase row412 (takeCase row413 (capEnd (by decide)))))

private lemma row4211 : certified 8195909192965 8179178972160 [] := fun _ => ⟨blocked42111,blocked42112,blocked42113⟩

private lemma row421 : certified 138913715135 136319649536 [59] := branch (takeCase row4211 (capEnd (by decide)))

private lemma row422 : certified 4306325169185 4230169124664 [59] := branch (capEnd (by decide))

private lemma row42 : certified 4481087585 4259989048 [31, 59] := branch (takeCase row421 (takeCase row422 (capEnd (by decide))))

private lemma row431 : certified 3195015448105 3135598448640 [59] := branch (capEnd (by decide))

private lemma row43 : certified 103065014455 97987451520 [31, 59] := branch (takeCase row431 (capEnd (by decide)))

private lemma row44 : certified 2370495332465 2253719088376 [31, 59] := branch (capEnd (by decide))

private lemma row4 : certified 8470865 7703416 [23, 31, 59] := branch (takeCase row41 (takeCase row42 (takeCase row43 (takeCase row44 (capEnd (by decide))))))

private lemma row5111 : certified 6770533681145 6744497356800 [] := fun _ => ⟨blocked51111,blocked51112,blocked51113⟩

private lemma row511 : certified 114754808155 112408289280 [59] := branch (takeCase row5111 (capEnd (by decide)))

private lemma row512 : certified 3557399052805 3488169726720 [59] := branch (capEnd (by decide))

private lemma row51 : certified 3701768005 3512759040 [31, 59] := branch (takeCase row511 (takeCase row512 (capEnd (by decide))))

private lemma row521 : certified 2639360587565 2590074332160 [59] := branch (capEnd (by decide))

private lemma row52 : certified 85140664115 80939822880 [31, 59] := branch (takeCase row521 (capEnd (by decide)))

private lemma row53 : certified 1958235274645 1861762291200 [31, 59] := branch (capEnd (by decide))

private lemma row5 : certified 160946435 146364960 [23, 31, 59] := branch (takeCase row51 (takeCase row52 (takeCase row53 (capEnd (by decide)))))

private lemma row611 : certified 2180341354945 2135757539328 [59] := branch (capEnd (by decide))

private lemma row61 : certified 70333592095 66742423104 [31, 59] := branch (takeCase row611 (capEnd (by decide)))

private lemma row62 : certified 1617672618185 1537856665688 [31, 59] := branch (capEnd (by decide))

private lemma row6 : certified 3057982265 2780934296 [23, 31, 59] := branch (takeCase row61 (takeCase row62 (capEnd (by decide))))

private lemma row71 : certified 1336338249805 1268106040320 [31, 59] := branch (capEnd (by decide))

private lemma row7 : certified 58101663035 52837751680 [23, 31, 59] := branch (takeCase row71 (capEnd (by decide)))

private lemma row8 : certified 1103931597665 1003917281976 [23, 31, 59] := branch (capEnd (by decide))

private lemma row : certified 65 56 [19, 23, 31, 59] := branch (takeCase row1 (takeCase row2 (takeCase row3 (takeCase row4 (takeCase row5 (takeCase row6 (takeCase row7 (takeCase row8 (capEnd (by decide))))))))))

private def coinsJ : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 59, 65, 69, 93, 95, 115, 155, 177, 195, 247, 285, 295, 299, 345, 403, 437, 465, 589, 713, 741, 767, 885, 897, 1121, 1209, 1235, 1311, 1357, 1495, 1767, 1829, 2015, 2139, 2185, 2301, 2945, 3363, 3565, 3705, 3835, 4071, 4485, 5487, 5605, 5681, 6045, 6555, 6785, 7657, 8835, 9145, 9269, 10695, 11505, 13547, 14573, 16815, 17043, 17641, 20355, 22971, 23777, 25783, 27435, 27807, 28405, 34751, 38285, 40641, 42067, 43719, 46345, 52923, 67735, 71331, 72865, 77349, 85215, 88205, 104253, 114855, 118885, 126201, 128915, 139035, 173755, 176111, 203205, 210335, 218595, 264615, 335179, 356655, 386745, 451763, 521265, 528333, 546871, 631005, 799273, 880555, 1005537, 1355289, 1640613, 1675895, 2258815, 2397819, 2641665, 2734355, 3996365, 5027685, 6776445, 8203065, 10390549, 11989095, 31171647, 51952745]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certJ : testChain 155858235 31 31 96000000 0 0 coinsJ := by decide

set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 265 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (e f g h a b c : ℕ) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 195*19^e*23^f*31^g*59^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 65*19^e*23^f*31^g*59^h
  let D := 56*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 59 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 155858235 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 65 (Nat.le_self_pow he.ne' 19))
      (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 59))
  have ml : 265^3 ≤ m := by
    change 265*(265*265) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 265 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 265 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 5 := by
    by_contra! h
    have low : 265^6 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 265) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 155858235*265^6).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 265 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 265) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd l d; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      (((((sm (i:=65) (by decide) (by decide)).mul_left ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 195 = 336 := by
        change sig (3*5*13) = _
        rw [sig_mul (by decide : Nat.Coprime (3*5) 13),sig_mul (by decide : Nat.Coprime 3 5)]
        rw [sig_prime (by norm_num : Nat.Prime 3),sig_prime (by norm_num : Nat.Prime 5),sig_prime (by norm_num : Nat.Prime 13)]
      rw [show 3*N = 195*19^e*23^f*31^g*59^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (195*19^e*23^f*31^g) (59^h) by
            apply Nat.Coprime.pow_right
            exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide)
              (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))),
          sig_mul (show Nat.Coprime (195*19^e*23^f) (31^g) by
            apply Nat.Coprime.pow_right
            exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))),
          sig_mul (show Nat.Coprime (195*19^e) (23^f) by
            apply Nat.Coprime.pow_right
            exact Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))),
          sig_mul (show Nat.Coprime 195 (19^e) by apply Nat.Coprime.pow_right; decide),base,
          sigSum (by norm_num : Nat.Prime 19),sigSum (by norm_num : Nat.Prime 23),
          sigSum (by norm_num : Nat.Prime 31),sigSum (by norm_num : Nat.Prime 59)]
      ring
    rw [sig_mul copV,sv]; unfold m; rw [sig_mul copP]
  have mult : 12 ∣ sig (3*N*m) := by
    rw [sigV]
    have x : 2 ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
  have ne : sig (3*N*m) ≠ 2*(3*N*m)+30 := by
    intro eq
    rw [sigV] at eq
    have lim : 3*N*265^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    obtain ⟨x,y,z⟩ := cert lim
    exact disallow P Q R hp hq hr ha hb hc sum top eq x y z
  let M := 19^(e-1)*23^(f-1)*31^(g-1)*59^(h-1)*m
  have en : 3*N*m = 155858235*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [em,en] at hw hd
  rw [en] at mult top ne
  have small : M < 3000000*3000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have le : r ≤ 3000000*p := by
    have lc : 265*(265*r) ≤ m := Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _))
      (Nat.mul_le_mul ((show 265 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) (Nat.le_self_pow hc.ne' _))
    clear * - lc hp dm small; omega
  have pw : p ≤ 3000000 := by
    have lc : p*(p*265) ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _)
      (Nat.mul_le_mul ((show p ≤ q by omega).trans (Nat.le_self_pow hb.ne' _))
        ((show 265 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
    by_contra! h
    have v := (Nat.mul_le_mul h (Nat.mul_le_mul_right 265 h)).trans lc
    clear * - v dm small; omega
  have bound : bounded (3000000*p) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (31171647*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 155858235*M = 31171647*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsJ certJ start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo h
  have oddN : Odd (31171647*M) := (show Odd 31171647 by decide).mul
    ((((((show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 59 by decide).pow).mul
      ((P.odd_of_ne_two (by omega)).pow.mul
        ((Q.odd_of_ne_two (by omega)).pow.mul (R.odd_of_ne_two (by omega)).pow)))
  rcases smallB pos h6 lo h oddN mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩
private lemma caseJ :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false)] 265 3 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩ := List.forall₂_cons_left_iff.mp hs6
  obtain rfl := List.forall₂_nil_left_iff.mp hs7
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,hr,_,R,_,hc,_⟩
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hd
  have en : n = 195*19^e3*23^e4*31^e5*59^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e3 e4 e5 e6 a b c he3 he4 he5 he6 ha hb hc top hw hd


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := caseJ
