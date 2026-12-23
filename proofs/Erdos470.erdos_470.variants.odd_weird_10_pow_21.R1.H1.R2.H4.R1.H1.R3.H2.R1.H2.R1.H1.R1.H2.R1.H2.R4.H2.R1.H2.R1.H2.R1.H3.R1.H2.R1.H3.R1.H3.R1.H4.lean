import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
    269 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 269 n)
    (cap : 10^21 ≤ 3*(N*(269+2*n)^a)*(269+2*n)^2 ∨
      D*(269+2*n)^3 ≤ N*(268+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 269+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (268+2*n) (by omega)
      rw [show 268+2*n+1 = 269+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (268+2*n)^3*z) eq
      have pos : 0 < (268+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-134) (by omega)
  rw [show 269+2*(k-134)=p by omega] at bad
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
    (hp : 269 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
private lemma z11111_269 : safe 46669415 46448640 1 269 64 :=
  scan_sound 46669415 46448640 1 269 [(1008333503,[(13,0),(202,502),(11,0),(202,502),(107,0),(47,0),(307,503),(179,0),(101,0),(197,0)]),(354176029,[(11,0),(19,0),(202,302),(5,0),(202,302),(23,0),(29,0),(43,0),(5,0),(303,303)]),(3,[]),(5,[]),(68282023,[(13,0),(5,0),(17,0),(303,303),(202,302),(23,0),(5,0),(303,303),(11,0),(67,0)]),(3,[]),(1013870507,[(11,0),(5,0),(202,802),(73,0),(202,502),(503,804),(5,0),(409,805),(89,0),(304,503)]),(1296361033,[(202,302),(1111,311),(202,302),(5,0),(202,302),(13,0),(23,0),(404,304),(5,0),(303,303)]),(3,[]),(7,[]),(17,[]),(3,[]),(2147227895,[(19,0),(47,0),(202,702),(53,0),(5,0),(11,0),(202,702),(13,0),(202,502)]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1101211777,[(303,303),(17,0),(5,0),(43,0),(31,0),(47,0),(61,0),(5,0)]),(3,[]),(65,[]),(1361702731,[(11,0),(127,0),(5,0),(1304,304),(202,302),(23,0),(202,302),(5,0)]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2668706617,[(11,0),(5,0),(303,303),(17,0),(517,307),(13,0),(5,0)]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1955715977,[(202,402),(404,404),(5,0),(307,403),(202,402),(11,0)]),(3176289103,[(31,0),(407,308),(89,0),(19,0),(61,0),(37,0),(11,0)]),(3,[]),(1960528019,[(43,0),(5,0),(403,509),(53,0),(29,0),(31,0)]),(5,[]),(3,[]),(54548693,[(31,0),(13,0),(19,0),(149,0),(11,0)]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(435148423,[(13,0),(411,308),(239,0),(5,0),(83,0)]),(3,[]),(13,[]),(95,[]),(3,[]),(2605490381,[(23,0),(803,405),(5,0),(404,404),(41,0)]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11111_397 : safe 46669415 46448640 1 397 64 :=
  scan_sound 46669415 46448640 1 397 [(2679420223,[(303,303),(5,0),(103,0),(202,302),(303,303)]),(3,[]),(82750979,[(61,0),(127,0),(43,0),(5,0)]),(13,[]),(3,[]),(11,[]),(1382284843,[(303,303),(29,0),(113,0),(202,302)]),(3,[]),(7,[]),(5,[]),(3,[]),(1717558193,[(202,402),(11,0),(53,0),(705,407)]),(1862624119,[(202,302),(41,0),(202,302),(5,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(393057341,[(5,0),(19,0),(11,0),(403,404)]),(155,[]),(3,[]),(19,[]),(2398570213,[(137,0),(202,302),(17,0),(53,0)]),(3,[]),(565856105,[(61,0),(202,402),(47,0),(13,0)]),(5,[]),(3,[]),(2711980403,[(19,0),(199,0),(304,503),(202,502)]),(11,[]),(3,[]),(5,[]),(4137324187,[(59,0),(504,304),(5,0),(71,0)]),(3,[]),(2343954047,[(47,0),(5,0),(411,705),(202,502)]),(3997994461,[(202,302),(11,0),(5,0),(17,0)]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3029111213,[(202,402),(47,0),(101,0),(803,407)]),(13,[]),(3,[]),(5,[]),(2211604309,[(5,0),(17,0),(805,311)]),(3,[]),(4491688025,[(19,0),(304,403),(83,0),(17,0)]),(17,[]),(3,[]),(7,[]),(4003109953,[(11,0),(109,0),(202,302)]),(3,[]),(1135969829,[(23,0),(5,0),(251,0)]),(5,[]),(3,[]),(4292767343,[(202,502),(109,0),(41,0)]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(719285723,[(67,0),(503,704)]),(223380217,[(5,0),(202,302)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11111_525 : safe 46669415 46448640 1 525 55 :=
  scan_sound 46669415 46448640 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(2696597263,[(53,0),(347,0),(5,0)]),(3,[]),(5,[]),(4700229169,[(5,0),(37,0),(303,303)]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1548332417,[(5,0),(13,0)]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(3375214579,[(5,0),(407,307)]),(3,[]),(7,[]),(11,[]),(3,[]),(5389561913,[(23,0),(5,0),(11,0)]),(19,[]),(3,[]),(3714293699,[(903,504),(5,0)]),(5,[]),(3,[]),(5561864453,[(705,405),(202,402),(131,0)]),(4212745195,[(97,0),(13,0)]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(1364878135,[(19,0),(13,0)]),(3,[]),(4773204155,[(11,0),(405,507)]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(4170572965,[(19,0),(89,0)]),(3,[])] (by decide)
private lemma blocked11111 : barrier 46669415 46448640 1 := block (n:=183) (join z11111_269 (join z11111_397 z11111_525)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11112_269 : safe 46669415 46448640 2 269 64 :=
  scan_sound 46669415 46448640 2 269 [(65,[]),(559324071955,[]),(3,[]),(5,[]),(95,[]),(3,[]),(198946306915,[]),(392288129131,[]),(3,[]),(7,[]),(17,[]),(3,[]),(660318182635,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(784396113787,[]),(3,[]),(95,[]),(606163495075,[]),(3,[]),(328888859227,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(255235368715,[]),(3,[]),(5,[]),(440444079571,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(457223537251,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(1002358611883,[]),(3,[]),(534648646579,[]),(5,[]),(3,[]),(977230562731,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11112_397 : safe 46669415 46448640 2 397 64 :=
  scan_sound 46669415 46448640 2 397 [(155,[]),(3,[]),(1333642013779,[]),(13,[]),(3,[]),(11,[]),(805822210147,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(147501010411,[]),(3,[]),(5,[]),(7,[]),(3,[]),(921440346067,[]),(884213884819,[]),(3,[]),(19,[]),(155,[]),(3,[]),(1478217606955,[]),(5,[]),(3,[]),(1777351290931,[]),(11,[]),(3,[]),(5,[]),(790965624643,[]),(3,[]),(304340462971,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(572448691699,[]),(13,[]),(3,[]),(5,[]),(1029163490659,[]),(3,[]),(1523434215883,[]),(17,[]),(3,[]),(7,[]),(1924341760507,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1330946742235,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(155,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11112_525 : safe 46669415 46448640 2 525 55 :=
  scan_sound 46669415 46448640 2 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1207481683483,[]),(3,[]),(5,[]),(321048617371,[]),(3,[]),(19,[]),(7,[]),(3,[]),(963441812539,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(2320079958691,[]),(265985152555,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(403128018187,[]),(19,[]),(3,[]),(2365421897683,[]),(5,[]),(3,[]),(2201192809987,[]),(65,[]),(3,[]),(5,[]),(65,[]),(3,[]),(13,[]),(3384893810539,[]),(3,[]),(829285584259,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1618971483331,[]),(3,[])] (by decide)
private lemma blocked11112 : barrier 46669415 46448640 2 := block (n:=183) (join z11112_269 (join z11112_397 z11112_525)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11113_269 : safe 46669415 46448640 3 269 52 :=
  scan_sound 46669415 46448640 3 269 [(81126257863463,[]),(116087824875709,[]),(3,[]),(5,[]),(70089274529119,[]),(3,[]),(65,[]),(160441373176561,[]),(3,[]),(7,[]),(17,[]),(3,[]),(46574996517071,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(65,[]),(50835714254011,[]),(3,[]),(3445,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(336591935002945,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(92859327506609,[]),(231150098223703,[]),(3,[]),(113322845534291,[]),(5,[]),(3,[]),(65,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)
private lemma blocked11113 : barrier 46669415 46448640 3 := block (n:=52) z11113_269 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11121_269 : safe 2473478995 2462638080 1 269 64 :=
  scan_sound 2473478995 2462638080 1 269 [(15206854051,[]),(110953949513,[]),(3,[]),(5,[]),(118031326955,[]),(3,[]),(105326259295,[]),(22481205317,[]),(3,[]),(7,[]),(17,[]),(3,[]),(112419697147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(58913056925,[]),(3,[]),(65,[]),(136418206079,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(133838665589,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(100358406277,[]),(47891480051,[]),(3,[]),(27619790503,[]),(5,[]),(3,[]),(40534624801,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(167215647563,[]),(3,[]),(13,[]),(95,[]),(3,[]),(65895063865,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11121_397 : safe 2473478995 2462638080 1 397 64 :=
  scan_sound 2473478995 2462638080 1 397 [(125406475811,[]),(3,[]),(197268253783,[]),(13,[]),(3,[]),(11,[]),(2045,[]),(3,[]),(7,[]),(5,[]),(3,[]),(115344807181,[]),(26144219771,[]),(3,[]),(5,[]),(7,[]),(3,[]),(204244014313,[]),(155,[]),(3,[]),(19,[]),(140224979441,[]),(3,[]),(139207882981,[]),(5,[]),(3,[]),(4371769351,[]),(11,[]),(3,[]),(5,[]),(52065029519,[]),(3,[]),(167074138723,[]),(82865282057,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(158210779801,[]),(13,[]),(3,[]),(5,[]),(87204097697,[]),(3,[]),(132833403925,[]),(17,[]),(3,[]),(7,[]),(118034302301,[]),(3,[]),(172822760497,[]),(5,[]),(3,[]),(153298407571,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(200408078287,[]),(141431150645,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11121_525 : safe 2473478995 2462638080 1 525 64 :=
  scan_sound 2473478995 2462638080 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(53942616755,[]),(3,[]),(5,[]),(93712977293,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(140641925533,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(270853833863,[]),(3,[]),(7,[]),(11,[]),(3,[]),(149360392309,[]),(19,[]),(3,[]),(153784405783,[]),(5,[]),(3,[]),(225284442001,[]),(190110259103,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(119098006331,[]),(3,[]),(280085695279,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(60896559281,[]),(3,[]),(5,[]),(7,[]),(3,[]),(239678390983,[]),(115,[]),(3,[]),(281906524225,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11121_653 : safe 2473478995 2462638080 1 653 16 :=
  scan_sound 2473478995 2462638080 1 653 [(201124300579,[]),(5,[]),(3,[]),(26162566141,[]),(231018111083,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(253277320679,[]),(3,[]),(48204710779,[]),(7,[]),(3,[]),(95,[])] (by decide)
private lemma blocked11121 : barrier 2473478995 2462638080 1 := block (n:=208) (join (join z11121_269 z11121_397) (join z11121_525 z11121_653)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11122_269 : safe 2473478995 2462638080 2 269 64 :=
  scan_sound 2473478995 2462638080 2 269 [(65,[]),(26521967427623,[]),(3,[]),(5,[]),(95,[]),(3,[]),(22513305604151,[]),(16353985544735,[]),(3,[]),(7,[]),(17,[]),(3,[]),(972920646815,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(5435030392559,[]),(3,[]),(95,[]),(28282908930167,[]),(3,[]),(31808870482511,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(8532448334399,[]),(3,[]),(5,[]),(39136014886631,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(56314558487351,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(22756938341471,[]),(3,[]),(28014766057799,[]),(5,[]),(3,[]),(17840216050271,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11122_397 : safe 2473478995 2462638080 2 397 64 :=
  scan_sound 2473478995 2462638080 2 397 [(155,[]),(3,[]),(62012628515687,[]),(13,[]),(3,[]),(11,[]),(2045,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(23072049142175,[]),(3,[]),(5,[]),(7,[]),(3,[]),(25092340134119,[]),(14222432596391,[]),(3,[]),(19,[]),(155,[]),(3,[]),(44405440042463,[]),(5,[]),(3,[]),(42069258251207,[]),(11,[]),(3,[]),(5,[]),(73193717162135,[]),(3,[]),(55525547609327,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(16395763348103,[]),(13,[]),(3,[]),(5,[]),(63098970049079,[]),(3,[]),(20017495650815,[]),(17,[]),(3,[]),(7,[]),(82295405592431,[]),(3,[]),(65,[]),(5,[]),(3,[]),(126584082553295,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(155,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11122_525 : safe 2473478995 2462638080 2 525 41 :=
  scan_sound 2473478995 2462638080 2 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(44854893772559,[]),(3,[]),(5,[]),(10262211105935,[]),(3,[]),(19,[]),(7,[]),(3,[]),(127133335727,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(41469161353847,[]),(50743741253855,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(2214677067839,[]),(19,[]),(3,[]),(10390722418919,[]),(5,[]),(3,[]),(109823235040343,[]),(65,[]),(3,[]),(5,[])] (by decide)
private lemma blocked11122 : barrier 2473478995 2462638080 2 := block (n:=169) (join z11122_269 (join z11122_397 z11122_525)) (by decide)
private lemma blocked11123 : barrier 2473478995 2462638080 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked11131 : barrier 131094386735 130520678400 1 := wide 21552261643 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11132 : barrier 131094386735 130520678400 2 := wide 21552261643 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11133 : barrier 131094386735 130520678400 3 := wide 21552261643 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11141 : barrier 6948002496955 6917596815360 1 := wide 32230132031 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11142 : barrier 6948002496955 6917596815360 2 := wide 32230132031 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11143 : barrier 6948002496955 6917596815360 3 := wide 32230132031 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11211_269 : safe 1446751865 1441359360 1 269 64 :=
  scan_sound 1446751865 1441359360 1 269 [(52232463713,[]),(22230506563,[]),(3,[]),(5,[]),(61873926265,[]),(3,[]),(50266572533,[]),(59193074839,[]),(3,[]),(7,[]),(17,[]),(3,[]),(83207817257,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(82818124639,[]),(3,[]),(65,[]),(52967019349,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(25792075607,[]),(50394351313,[]),(3,[]),(40944863501,[]),(5,[]),(3,[]),(1775048843,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(87597985945,[]),(3,[]),(13,[]),(95,[]),(3,[]),(26194776467,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11211_397 : safe 1446751865 1441359360 1 397 64 :=
  scan_sound 1446751865 1441359360 1 397 [(101736415969,[]),(3,[]),(64757336477,[]),(13,[]),(3,[]),(11,[]),(104870742133,[]),(3,[]),(7,[]),(5,[]),(3,[]),(38218768943,[]),(73320040873,[]),(3,[]),(5,[]),(7,[]),(3,[]),(67164377123,[]),(155,[]),(3,[]),(19,[]),(86606694523,[]),(3,[]),(14088595319,[]),(5,[]),(3,[]),(91849300013,[]),(11,[]),(3,[]),(5,[]),(13176333829,[]),(3,[]),(62182031777,[]),(46413988483,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(18518344883,[]),(13,[]),(3,[]),(5,[]),(79135992331,[]),(3,[]),(77535481991,[]),(17,[]),(3,[]),(7,[]),(28948828063,[]),(3,[]),(14842597691,[]),(5,[]),(3,[]),(11701097393,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(115089950405,[]),(1798287847,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11211_525 : safe 1446751865 1441359360 1 525 64 :=
  scan_sound 1446751865 1441359360 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(106538336017,[]),(3,[]),(5,[]),(140224798639,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(110568679007,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(138128970157,[]),(3,[]),(7,[]),(11,[]),(3,[]),(89900829863,[]),(19,[]),(3,[]),(163426603997,[]),(5,[]),(3,[]),(7416412763,[]),(33380329141,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(47193143785,[]),(3,[]),(112116061157,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(23636722363,[]),(3,[]),(5,[]),(7,[]),(3,[]),(97513497197,[]),(115,[]),(3,[]),(151855812587,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11211_653 : safe 1446751865 1441359360 1 653 64 :=
  scan_sound 1446751865 1441359360 1 653 [(18531758561,[]),(5,[]),(3,[]),(146135274623,[]),(169690762489,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(142285753549,[]),(3,[]),(55643097257,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(142056106975,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(83672257033,[]),(3,[]),(23,[]),(5,[]),(3,[]),(160522352003,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(57292780369,[]),(3,[]),(11,[]),(73683133423,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(129146781667,[]),(3,[]),(5,[]),(64922694937,[]),(3,[]),(5328507029,[]),(7,[]),(3,[]),(13,[]),(192568819693,[]),(3,[]),(70179679433,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11211_781 : safe 1446751865 1441359360 1 781 12 :=
  scan_sound 1446751865 1441359360 1 781 [(11,[]),(3,[]),(5,[]),(178196177407,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[])] (by decide)
private lemma blocked11211 : barrier 1446751865 1441359360 1 := block (n:=268) (join (join z11211_269 z11211_397) (join z11211_525 (join z11211_653 z11211_781))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11212_269 : safe 1446751865 1441359360 2 269 64 :=
  scan_sound 1446751865 1441359360 2 269 [(65,[]),(680036661133,[]),(3,[]),(5,[]),(95,[]),(3,[]),(17503240611901,[]),(371675482165,[]),(3,[]),(7,[]),(17,[]),(3,[]),(14653200303541,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(9125512118053,[]),(3,[]),(95,[]),(11264822727421,[]),(3,[]),(28052776434757,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(29671630061005,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(4909186596157,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(39575032485109,[]),(3,[]),(5822509150189,[]),(5,[]),(3,[]),(5785438278901,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11212_397 : safe 1446751865 1441359360 2 397 64 :=
  scan_sound 1446751865 1441359360 2 397 [(155,[]),(3,[]),(40076338968397,[]),(13,[]),(3,[]),(11,[]),(22458682742077,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(30268387937461,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19413673894861,[]),(38998247545357,[]),(3,[]),(19,[]),(4805,[]),(3,[]),(47568414367093,[]),(5,[]),(3,[]),(56036175090541,[]),(11,[]),(3,[]),(5,[]),(24328618665565,[]),(3,[]),(33024945112357,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17973405316525,[]),(13,[]),(3,[]),(5,[]),(43376242249789,[]),(3,[]),(36351395382997,[]),(17,[]),(3,[]),(7,[]),(30649044299941,[]),(3,[]),(65,[]),(5,[]),(3,[]),(964274277061,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(4805,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11212_525 : safe 1446751865 1441359360 2 525 64 :=
  scan_sound 1446751865 1441359360 2 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(46796635961989,[]),(3,[]),(5,[]),(7022537020165,[]),(3,[]),(19,[]),(7,[]),(3,[]),(68435935775845,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(82444918361341,[]),(47680151219317,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(33677125653397,[]),(19,[]),(3,[]),(37139718539725,[]),(5,[]),(3,[]),(86773846527901,[]),(65,[]),(3,[]),(5,[]),(65,[]),(3,[]),(13,[]),(105162672133429,[]),(3,[]),(65154659029021,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(55353514405597,[]),(3,[]),(5,[]),(7,[]),(3,[]),(68612301635053,[]),(111770707158469,[]),(3,[]),(92931535923325,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z11212_653 : safe 1446751865 1441359360 2 653 20 :=
  scan_sound 1446751865 1441359360 2 653 [(1235,[]),(5,[]),(3,[]),(65,[]),(6683686558165,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(43068108767917,[]),(3,[]),(81936775856821,[]),(7,[]),(3,[]),(118851421914709,[]),(5,[]),(3,[]),(13,[]),(95,[])] (by decide)
private lemma blocked11212 : barrier 1446751865 1441359360 2 := block (n:=212) (join (join z11212_269 z11212_397) (join z11212_525 z11212_653)) (by decide)
private lemma blocked11213 : barrier 1446751865 1441359360 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked11221 : barrier 76677848845 76418737920 1 := wide 8479774937 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11222 : barrier 76677848845 76418737920 2 := wide 8479774937 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11223 : barrier 76677848845 76418737920 3 := wide 8479774937 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11231 : barrier 4063925988785 4050219801600 1 := wide 541145575573 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11232 : barrier 4063925988785 4050219801600 2 := wide 541145575573 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11233 : barrier 4063925988785 4050219801600 3 := wide 541145575573 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11311 : barrier 44849307815 44683591680 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11312 : barrier 44849307815 44683591680 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11313 : barrier 44849307815 44683591680 3 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11321 : barrier 2377013314195 2369057832960 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11322 : barrier 2377013314195 2369057832960 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11323 : barrier 2377013314195 2369057832960 3 := common 65 (by decide) (by decide) (by decide)
private lemma blocked11411 : barrier 1390328542265 1385192793600 1 := wide 265314967597 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11412 : barrier 1390328542265 1385192793600 2 := wide 265314967597 (by decide) (by decide) (by decide) (by decide)
private lemma blocked11413 : barrier 1390328542265 1385192793600 3 := wide 265314967597 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_269 : safe 1073396545 1070254080 1 269 64 :=
  scan_sound 1073396545 1070254080 1 269 [(32532644761,[]),(37995307499,[]),(3,[]),(5,[]),(28920915953,[]),(3,[]),(6275368333,[]),(11675322527,[]),(3,[]),(7,[]),(17,[]),(3,[]),(31932385825,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(6356075303,[]),(3,[]),(65,[]),(40743601901,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(42411893039,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(799532383,[]),(70909165961,[]),(3,[]),(27716324581,[]),(5,[]),(3,[]),(9029563891,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(15722767121,[]),(3,[]),(13,[]),(95,[]),(3,[]),(34887561403,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_397 : safe 1073396545 1070254080 1 397 64 :=
  scan_sound 1073396545 1070254080 1 397 [(80399066393,[]),(3,[]),(29141940469,[]),(13,[]),(3,[]),(11,[]),(17675746061,[]),(3,[]),(7,[]),(5,[]),(3,[]),(20763506551,[]),(15989306273,[]),(3,[]),(5,[]),(7,[]),(3,[]),(7592660683,[]),(155,[]),(3,[]),(19,[]),(47502766691,[]),(3,[]),(79476212863,[]),(5,[]),(3,[]),(70419443461,[]),(11,[]),(3,[]),(5,[]),(61009695773,[]),(3,[]),(79384589785,[]),(20656195115,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(54278697691,[]),(13,[]),(3,[]),(5,[]),(74888833907,[]),(3,[]),(9468862735,[]),(17,[]),(3,[]),(7,[]),(89251095911,[]),(3,[]),(77099201827,[]),(5,[]),(3,[]),(17584182121,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(103402620637,[]),(56024887151,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_525 : safe 1073396545 1070254080 1 525 64 :=
  scan_sound 1073396545 1070254080 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(86460754889,[]),(3,[]),(5,[]),(68155082999,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(18035066407,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(119140658309,[]),(3,[]),(7,[]),(11,[]),(3,[]),(103098881071,[]),(19,[]),(3,[]),(54852644149,[]),(5,[]),(3,[]),(110728998211,[]),(55995882317,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(5577239009,[]),(3,[]),(119500764925,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(90385799843,[]),(3,[]),(5,[]),(7,[]),(3,[]),(60073855813,[]),(115,[]),(3,[]),(111033858643,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_653 : safe 1073396545 1070254080 1 653 64 :=
  scan_sound 1073396545 1070254080 1 653 [(49741781017,[]),(5,[]),(3,[]),(24427170631,[]),(21377922161,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(9425274533,[]),(3,[]),(92834227873,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(147876628391,[(113,0)]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(59920380161,[]),(3,[]),(23,[]),(5,[]),(3,[]),(132045873451,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(131062797833,[]),(3,[]),(11,[]),(94797611831,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(132958941323,[]),(3,[]),(5,[]),(157633617809,[]),(3,[]),(158388077101,[]),(7,[]),(3,[]),(13,[]),(122004547781,[]),(3,[]),(101428555201,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_781 : safe 1073396545 1070254080 1 781 64 :=
  scan_sound 1073396545 1070254080 1 781 [(11,[]),(3,[]),(5,[]),(116915842247,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(39035600701,[]),(37051148495,[]),(3,[]),(5,[]),(19,[]),(3,[]),(23334962257,[]),(90125050595,[]),(3,[]),(115,[]),(82941239081,[]),(3,[]),(7,[]),(5,[]),(3,[]),(178706696851,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(13519110833,[]),(3,[]),(65,[]),(51328371551,[]),(3,[]),(91225860955,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(105931998905,[]),(3,[]),(15763015573,[]),(65,[]),(3,[]),(20299867555,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(112678079471,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12111_909 : safe 1073396545 1070254080 1 909 58 :=
  scan_sound 1073396545 1070254080 1 909 [(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(119641871549,[]),(3,[]),(18980718457,[]),(23,[]),(3,[]),(53797079719,[]),(13,[]),(3,[]),(265,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(137642450963,[]),(3,[]),(46986277039,[]),(7,[]),(3,[]),(124394882485,[]),(11,[]),(3,[]),(52511505859,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(53924087393,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(168895243541,[]),(3,[]),(65,[]),(5,[]),(3,[]),(121591813951,[]),(25092401513,[]),(3,[])] (by decide)
private lemma blocked12111 : barrier 1073396545 1070254080 1 := block (n:=378) (join (join z12111_269 (join z12111_397 z12111_525)) (join z12111_653 (join z12111_781 z12111_909))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12112_269 : safe 1073396545 1070254080 2 269 64 :=
  scan_sound 1073396545 1070254080 2 269 [(65,[]),(9856775874917,[]),(3,[]),(5,[]),(95,[]),(3,[]),(9313160809109,[]),(6517722202829,[]),(3,[]),(7,[]),(17,[]),(3,[]),(8334151205453,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(2392440876605,[]),(3,[]),(95,[]),(16910652065621,[]),(3,[]),(17883564746333,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(8808755719469,[]),(3,[]),(5,[]),(15283947336101,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(26905361886101,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(19591210999181,[]),(3,[]),(7003093833413,[]),(5,[]),(3,[]),(4176082495373,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12112_397 : safe 1073396545 1070254080 2 397 64 :=
  scan_sound 1073396545 1070254080 2 397 [(155,[]),(3,[]),(2331411672869,[]),(13,[]),(3,[]),(11,[]),(19691020012949,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(31080747776333,[]),(3,[]),(5,[]),(7,[]),(3,[]),(33276911222693,[]),(23017874028005,[]),(3,[]),(19,[]),(155,[]),(3,[]),(25453421926925,[]),(5,[]),(3,[]),(1121186725445,[]),(11,[]),(3,[]),(5,[]),(29429427032501,[]),(3,[]),(29085791285309,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(8282168383109,[]),(13,[]),(3,[]),(5,[]),(5208205719701,[]),(3,[]),(20568474769517,[]),(17,[]),(3,[]),(7,[]),(29001536569277,[]),(3,[]),(65,[]),(5,[]),(3,[]),(23002349878493,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(155,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12112_525 : safe 1073396545 1070254080 2 525 64 :=
  scan_sound 1073396545 1070254080 2 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(14743141623965,[]),(3,[]),(5,[]),(4665149647133,[]),(3,[]),(19,[]),(7,[]),(3,[]),(22884087408509,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(59966815423829,[]),(34689873775373,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(8631862308653,[]),(19,[]),(3,[]),(52363863404453,[]),(5,[]),(3,[]),(68745470337269,[]),(65,[]),(3,[]),(5,[]),(65,[]),(3,[]),(13,[]),(64971692721101,[]),(3,[]),(23901244829045,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(20566926538805,[]),(3,[]),(5,[]),(7,[]),(3,[]),(6049299678917,[]),(47999635039709,[]),(3,[]),(11640057147605,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12112_653 : safe 1073396545 1070254080 2 653 47 :=
  scan_sound 1073396545 1070254080 2 653 [(1235,[]),(5,[]),(3,[]),(65,[]),(91154027638637,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(38330257742213,[]),(3,[]),(61094820130637,[]),(7,[]),(3,[]),(15169648866797,[]),(5,[]),(3,[]),(13,[]),(95,[]),(3,[]),(5,[]),(17,[]),(3,[]),(22165405178717,[]),(19,[]),(3,[]),(7,[]),(41932214587661,[]),(3,[]),(23,[]),(5,[]),(3,[]),(61785710250725,[]),(7,[]),(3,[]),(5,[]),(71033748319733,[]),(3,[]),(17,[]),(95,[]),(3,[]),(11,[]),(87273338569373,[]),(3,[]),(60011124662933,[]),(5,[])] (by decide)
private lemma blocked12112 : barrier 1073396545 1070254080 2 := block (n:=239) (join (join z12112_269 z12112_397) (join z12112_525 z12112_653)) (by decide)
private lemma blocked12113 : barrier 1073396545 1070254080 3 := block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12121_269 : safe 56890016885 56743285760 1 269 64 :=
  scan_sound 56890016885 56743285760 1 269 [(1349517640277,[]),(2542683266463,[]),(3,[]),(5,[]),(755974086733,[]),(3,[]),(2886353130233,[]),(1971937339395,[]),(3,[]),(7,[]),(17,[]),(3,[]),(207139995581,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(977609079147,[]),(3,[]),(65,[]),(2478428781273,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2231397900371,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(453355866563,[]),(3900099260037,[]),(3,[]),(288633552881,[]),(5,[]),(3,[]),(1082325136007,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(872901806829,[]),(3,[]),(13,[]),(95,[]),(3,[]),(4237403302703,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12121_397 : safe 56890016885 56743285760 1 397 64 :=
  scan_sound 56890016885 56743285760 1 397 [(204674522581,[]),(3,[]),(4324317994433,[]),(13,[]),(3,[]),(11,[]),(2045,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3051351832187,[]),(4081633424189,[]),(3,[]),(5,[]),(7,[]),(3,[]),(4753848398591,[]),(155,[]),(3,[]),(19,[]),(1955328314167,[]),(3,[]),(3005010341987,[]),(5,[]),(3,[]),(1115604520337,[]),(11,[]),(3,[]),(5,[]),(3910641643849,[]),(3,[]),(5090400707477,[]),(4917472344287,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1140977101007,[]),(13,[]),(3,[]),(5,[]),(4926248100359,[]),(3,[]),(816593599667,[]),(17,[]),(3,[]),(7,[]),(548964502187,[]),(3,[]),(186044586743,[]),(5,[]),(3,[]),(2305136278757,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(4088303577353,[]),(5537666162067,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12121_525 : safe 56890016885 56743285760 1 525 64 :=
  scan_sound 56890016885 56743285760 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(2760344727493,[]),(3,[]),(5,[]),(2634671612411,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(4447664664683,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(2995769091345,[]),(3,[]),(7,[]),(11,[]),(3,[]),(1495972390739,[]),(19,[]),(3,[]),(5589203067137,[]),(5,[]),(3,[]),(5445800859287,[]),(5772858847673,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(5401478479997,[]),(3,[]),(2565788781737,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(6069174565495,[]),(3,[]),(5,[]),(7,[]),(3,[]),(7004687696081,[]),(115,[]),(3,[]),(6114416996711,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12121_653 : safe 56890016885 56743285760 1 653 64 :=
  scan_sound 56890016885 56743285760 1 653 [(1741852851413,[]),(5,[]),(3,[]),(4860083041547,[]),(2264064778957,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(2617407527601,[]),(3,[]),(7469628256829,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(787967110123,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(2632727547677,[]),(3,[]),(23,[]),(5,[]),(3,[]),(7802287769567,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(8144092817669,[]),(3,[]),(11,[]),(1669557115707,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(3078583125439,[]),(3,[]),(5,[]),(3572712392045,[]),(3,[]),(3632255490329,[]),(7,[]),(3,[]),(13,[]),(5567452665937,[]),(3,[]),(3853257382109,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12121_781 : safe 56890016885 56743285760 1 781 64 :=
  scan_sound 56890016885 56743285760 1 781 [(11,[]),(3,[]),(5,[]),(7647552143499,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1524394654697,[]),(3823531175283,[]),(3,[]),(5,[]),(19,[]),(3,[]),(6046608033581,[]),(1096944200119,[]),(3,[]),(115,[]),(63765313957,[]),(3,[]),(7,[]),(5,[]),(3,[]),(8812698224807,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(2260657123341,[]),(3,[]),(65,[]),(4493459806147,[]),(3,[]),(7464259653455,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(4811389977845,[]),(3,[]),(6170036209121,[]),(65,[]),(3,[]),(35183999351,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(1887780263955,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12121_909 : safe 56890016885 56743285760 1 909 64 :=
  scan_sound 56890016885 56743285760 1 909 [(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(2699453688681,[]),(3,[]),(1070535920309,[]),(23,[]),(3,[]),(5259568677611,[]),(13,[]),(3,[]),(265,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(10403561019431,[]),(3,[]),(5312456565203,[]),(7,[]),(3,[]),(8791480000385,[]),(11,[]),(3,[]),(10296937346327,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(5500421470973,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(9382808198497,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1531990167587,[]),(4014511852261,[]),(3,[]),(5,[]),(13,[]),(3,[]),(6720055566311,[]),(2082219833097,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12121_1037 : safe 56890016885 56743285760 1 1037 63 :=
  scan_sound 56890016885 56743285760 1 1037 [(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(10881165471737,[]),(6216968744195,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2409551455421,[]),(95,[]),(3,[]),(11,[]),(687904290357,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(97199078511,[]),(3,[]),(65,[]),(9417806666141,[]),(3,[]),(4017010278089,[]),(7,[]),(3,[]),(115,[]),(5,[]),(3,[]),(5977927638797,[]),(11,[]),(3,[]),(5,[]),(65,[]),(3,[]),(19,[]),(5161465753019,[]),(3,[]),(7,[]),(12498379125417,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(12011295946799,[]),(12128239494865,[]),(3,[]),(13,[]),(19,[]),(3,[])] (by decide)
private lemma blocked12121 : barrier 56890016885 56743285760 1 := block (n:=447) (join (join z12121_269 (join z12121_397 z12121_525)) (join (join z12121_653 z12121_781) (join z12121_909 z12121_1037))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12122_269 : safe 56890016885 56743285760 2 269 4 :=
  scan_sound 56890016885 56743285760 2 269 [(65,[]),(472995532726897,[]),(3,[]),(5,[])] (by decide)
private lemma blocked12122 : barrier 56890016885 56743285760 2 := block (n:=4) z12122_269 (by decide)
private lemma blocked12123 : barrier 56890016885 56743285760 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked12131 : barrier 3015170894905 3007413964800 1 := wide 202534754861 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12132 : barrier 3015170894905 3007413964800 2 := wide 202534754861 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12133 : barrier 3015170894905 3007413964800 3 := wide 202534754861 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_269 : safe 33275292895 33211321920 1 269 64 :=
  scan_sound 33275292895 33211321920 1 269 [(342510120391,[]),(919158412469,[]),(3,[]),(5,[]),(1339220926703,[]),(3,[]),(1496969161171,[]),(1632097214081,[]),(3,[]),(7,[]),(17,[]),(3,[]),(449793654463,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(873945792761,[]),(3,[]),(65,[]),(1942195053683,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1646382969793,[]),(506849615831,[]),(3,[]),(2274572051323,[]),(5,[]),(3,[]),(614660273581,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1772773283663,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1400686308325,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_397 : safe 33275292895 33211321920 1 397 64 :=
  scan_sound 33275292895 33211321920 1 397 [(243656597831,[]),(3,[]),(691409303659,[]),(13,[]),(3,[]),(11,[]),(803422578131,[]),(3,[]),(7,[]),(5,[]),(3,[]),(680729947561,[]),(537393207359,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1143348783061,[]),(155,[]),(3,[]),(19,[]),(2479895553341,[]),(3,[]),(944326921633,[]),(5,[]),(3,[]),(1535281098331,[]),(11,[]),(3,[]),(5,[]),(1448581297475,[]),(3,[]),(457740716551,[]),(1042520698997,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(688646899141,[]),(13,[]),(3,[]),(5,[]),(2371752882221,[]),(3,[]),(3166277553937,[]),(17,[]),(3,[]),(7,[]),(1276287223481,[]),(3,[]),(1126108852861,[]),(5,[]),(3,[]),(1718389763191,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1966123722883,[]),(2181063790769,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_525 : safe 33275292895 33211321920 1 525 64 :=
  scan_sound 33275292895 33211321920 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1364685215639,[]),(3,[]),(5,[]),(2119271599145,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(2756681957881,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1534271625563,[]),(3,[]),(7,[]),(11,[]),(3,[]),(3657760976113,[]),(19,[]),(3,[]),(2290528936363,[]),(5,[]),(3,[]),(2268583410781,[]),(1342611136019,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(2744252680703,[]),(3,[]),(2115588724579,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(980287232765,[]),(3,[]),(5,[]),(7,[]),(3,[]),(4132452727195,[]),(115,[]),(3,[]),(628592857933,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_653 : safe 33275292895 33211321920 1 653 64 :=
  scan_sound 33275292895 33211321920 1 653 [(4288492618183,[]),(5,[]),(3,[]),(1020036678361,[]),(266665874543,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(85382767163,[]),(3,[]),(3391960670143,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(4180887824249,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(1019958164831,[]),(3,[]),(23,[]),(5,[]),(3,[]),(3323359116661,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(1626992813015,[]),(3,[]),(11,[]),(2880720907241,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(4120123684373,[]),(3,[]),(5,[]),(4122846099023,[]),(3,[]),(2321816661811,[]),(7,[]),(3,[]),(13,[]),(4302192535451,[]),(3,[]),(2558045626015,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_781 : safe 33275292895 33211321920 1 781 64 :=
  scan_sound 33275292895 33211321920 1 781 [(11,[]),(3,[]),(5,[]),(2460398169689,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3822635929891,[]),(4746958995281,[]),(3,[]),(5,[]),(19,[]),(3,[]),(5054164956943,[]),(1107224765117,[]),(3,[]),(115,[]),(1873143043511,[]),(3,[]),(7,[]),(5,[]),(3,[]),(679118539021,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(2051401107503,[]),(3,[]),(65,[]),(1877008465601,[]),(3,[]),(1498681537861,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(5089451843879,[]),(3,[]),(3756001136971,[]),(65,[]),(3,[]),(2925389945341,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(1540866605105,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_909 : safe 33275292895 33211321920 1 909 64 :=
  scan_sound 33275292895 33211321920 1 909 [(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(1741655995043,[]),(3,[]),(2343816206695,[]),(23,[]),(3,[]),(3326189684857,[]),(13,[]),(3,[]),(265,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(2452630751117,[]),(3,[]),(1739801648497,[]),(7,[]),(3,[]),(1662708047275,[]),(11,[]),(3,[]),(4414011426781,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(4350856764287,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(1568476637771,[]),(3,[]),(65,[]),(5,[]),(3,[]),(4734592078561,[]),(704060873207,[]),(3,[]),(5,[]),(13,[]),(3,[]),(3172857369805,[]),(6190365714563,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_1037 : safe 33275292895 33211321920 1 1037 64 :=
  scan_sound 33275292895 33211321920 1 1037 [(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(4871401595731,[]),(6885108705665,[]),(3,[]),(5,[]),(7,[]),(3,[]),(982811325631,[]),(95,[]),(3,[]),(11,[]),(1605645046631,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(3839223046565,[]),(3,[]),(65,[]),(3102387513695,[]),(3,[]),(950231662915,[]),(7,[]),(3,[]),(115,[]),(5,[]),(3,[]),(3555085178671,[]),(11,[]),(3,[]),(5,[]),(65,[]),(3,[]),(19,[]),(1367851359593,[]),(3,[]),(7,[]),(7481466870371,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(1786827152101,[]),(3713417852315,[]),(3,[]),(13,[]),(19,[]),(3,[]),(4230197499697,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_1165 : safe 33275292895 33211321920 1 1165 64 :=
  scan_sound 33275292895 33211321920 1 1165 [(5,[]),(3,[]),(7,[]),(6992024450009,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5657111717911,[]),(7,[]),(3,[]),(7336781429161,[]),(29,[]),(3,[]),(5363893268515,[]),(5,[]),(3,[]),(11,[]),(3674389249547,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(4762405304759,[]),(3,[]),(5173167186907,[]),(23,[]),(3,[]),(1529518815373,[]),(5,[]),(3,[]),(6135047543431,[]),(133196319605,[]),(3,[]),(5,[]),(6194644797743,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(85786020731,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1961557516561,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(2565698445175,[]),(6094373940581,[]),(3,[]),(6335597074825,[]),(5,[]),(3,[]),(406631573251,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_1293 : safe 33275292895 33211321920 1 1293 64 :=
  scan_sound 33275292895 33211321920 1 1293 [(3,[]),(5,[]),(8206146643307,[]),(3,[]),(155,[]),(4929350598173,[]),(3,[]),(5512810374529,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(5418662879341,[]),(505742594339,[]),(3,[]),(5,[]),(8797927228757,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(2121430196779,[]),(29,[]),(3,[]),(95,[]),(37,[]),(3,[]),(4091533539031,[]),(5,[]),(3,[]),(7,[]),(6558060365567,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(4661364790781,[]),(3,[]),(23,[]),(5,[]),(3,[]),(7684666453531,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_1421 : safe 33275292895 33211321920 1 1421 64 :=
  scan_sound 33275292895 33211321920 1 1421 [(7,[]),(6644528524085,[]),(3,[]),(5038835056345,[]),(65,[]),(3,[]),(7069682537683,[]),(5,[]),(3,[]),(916074221701,[]),(11,[]),(3,[]),(5,[]),(8792159515373,[]),(3,[]),(6960859868113,[]),(8480919307751,[]),(3,[]),(31,[]),(8976030377081,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(115,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1235,[]),(265,[]),(3,[]),(155,[]),(2232635269931,[]),(3,[]),(7134375009199,[]),(5,[]),(3,[]),(9615025788481,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2725574969389,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(621769399225,[]),(5,[]),(3,[]),(11,[]),(220904342753,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(9728601596621,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12211_1549 : safe 33275292895 33211321920 1 1549 6 :=
  scan_sound 33275292895 33211321920 1 1549 [(155,[]),(3,[]),(6214229921899,[]),(5,[]),(3,[]),(65,[])] (by decide)
private lemma blocked12211 : barrier 33275292895 33211321920 1 := block (n:=646) (join (join (join z12211_269 z12211_397) (join z12211_525 (join z12211_653 z12211_781))) (join (join z12211_909 (join z12211_1037 z12211_1165)) (join z12211_1293 (join z12211_1421 z12211_1549)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z12212_269 : safe 33275292895 33211321920 2 269 24 :=
  scan_sound 33275292895 33211321920 2 269 [(65,[]),(31095243065147,[]),(3,[]),(5,[]),(95,[]),(3,[]),(213967271355083,[]),(90426700949267,[]),(3,[]),(7,[]),(17,[]),(3,[]),(62853565143251,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(120292999832867,[]),(3,[]),(95,[]),(520991745186635,[]),(3,[])] (by decide)
private lemma blocked12212 : barrier 33275292895 33211321920 2 := block (n:=24) z12212_269 (by decide)
private lemma blocked12213 : barrier 33275292895 33211321920 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked12221 : barrier 1763590523435 1760815086240 1 := wide 324733002799 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12222 : barrier 1763590523435 1760815086240 2 := wide 324733002799 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12223 : barrier 1763590523435 1760815086240 3 := wide 324733002799 (by decide) (by decide) (by decide) (by decide)
private lemma blocked12311 : barrier 1031534079745 1029584424960 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked12312 : barrier 1031534079745 1029584424960 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked12313 : barrier 1031534079745 1029584424960 3 := common 65 (by decide) (by decide) (by decide)
private lemma blocked13111 : barrier 24688120535 24617779200 1 := common 265 (by decide) (by decide) (by decide)
private lemma blocked13112 : barrier 24688120535 24617779200 2 := common 265 (by decide) (by decide) (by decide)
private lemma blocked13113 : barrier 24688120535 24617779200 3 := common 265 (by decide) (by decide) (by decide)
private lemma blocked13121 : barrier 1308470388355 1305198182400 1 := common 265 (by decide) (by decide) (by decide)
private lemma blocked13122 : barrier 1308470388355 1305198182400 2 := common 265 (by decide) (by decide) (by decide)
private lemma blocked13123 : barrier 1308470388355 1305198182400 3 := common 265 (by decide) (by decide) (by decide)
private lemma blocked13211 : barrier 765331736585 763920460800 1 := common 265 (by decide) (by decide) (by decide)
private lemma blocked13212 : barrier 765331736585 763920460800 2 := common 265 (by decide) (by decide) (by decide)
private lemma blocked13213 : barrier 765331736585 763920460800 3 := common 265 (by decide) (by decide) (by decide)
private lemma blocked14111 : barrier 567826772305 566210856960 1 := wide 60966614645 (by decide) (by decide) (by decide) (by decide)
private lemma blocked14112 : barrier 567826772305 566210856960 2 := wide 60966614645 (by decide) (by decide) (by decide) (by decide)
private lemma blocked14113 : barrier 567826772305 566210856960 3 := wide 60966614645 (by decide) (by decide) (by decide) (by decide)
private lemma blocked15111 : barrier 13060015763015 13022851645440 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked15112 : barrier 13060015763015 13022851645440 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked15113 : barrier 13060015763015 13022851645440 3 := common 65 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_269 : safe 886718885 884846592 1 269 64 :=
  scan_sound 886718885 884846592 1 269 [(11234480165,[]),(143780604175,[]),(3,[]),(5,[]),(27833907613,[]),(3,[]),(197082625289,[]),(170376324019,[]),(3,[]),(7,[]),(17,[]),(3,[]),(68931561485,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(187770113947,[]),(3,[]),(13,[]),(147877841641,[]),(3,[]),(53,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(162831464707,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(152130797939,[]),(55244259157,[]),(3,[]),(110486422913,[]),(5,[]),(3,[]),(28737466487,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(2674386493,[]),(3,[]),(13,[]),(95,[]),(3,[]),(119921817503,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_397 : safe 886718885 884846592 1 397 64 :=
  scan_sound 886718885 884846592 1 397 [(119379325861,[]),(3,[]),(175917578321,[]),(13,[]),(3,[]),(11,[]),(3520707721,[]),(3,[]),(7,[]),(5,[]),(3,[]),(23633991083,[]),(355501024141,[]),(3,[]),(5,[]),(7,[]),(3,[]),(218315605103,[]),(31,[]),(3,[]),(19,[]),(15486561319,[]),(3,[]),(307749577235,[]),(5,[]),(3,[]),(35037887777,[]),(11,[]),(3,[]),(5,[]),(93653104729,[]),(3,[]),(357081408869,[]),(134854760527,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(70882615103,[]),(13,[]),(3,[]),(5,[]),(417784526839,[]),(3,[]),(282227075939,[]),(17,[]),(3,[]),(7,[]),(58870432987,[]),(3,[]),(104358008807,[]),(5,[]),(3,[]),(87899454389,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(351033361433,[]),(382455679555,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_525 : safe 886718885 884846592 1 525 64 :=
  scan_sound 886718885 884846592 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(390489451669,[]),(3,[]),(5,[]),(156922554667,[]),(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(320857265819,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(415251246241,[]),(3,[]),(7,[]),(11,[]),(3,[]),(507276922883,[]),(19,[]),(3,[]),(447379281809,[]),(5,[]),(3,[]),(33354382727,[]),(55042119625,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(359116889293,[]),(3,[]),(58341601721,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(86509342567,[]),(3,[]),(5,[]),(7,[]),(3,[]),(554432128097,[]),(23,[]),(3,[]),(35836104023,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_653 : safe 886718885 884846592 1 653 64 :=
  scan_sound 886718885 884846592 1 653 [(249073293989,[]),(5,[]),(3,[]),(55807591739,[]),(401609735197,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(303176797249,[]),(3,[]),(488986049165,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(208049543707,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(92816995693,[]),(3,[]),(23,[]),(5,[]),(3,[]),(20639897423,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(303925328341,[]),(3,[]),(11,[]),(52285412971,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(398470062895,[]),(3,[]),(5,[]),(534607907005,[]),(3,[]),(253190964521,[]),(7,[]),(3,[]),(13,[]),(59722388449,[]),(3,[]),(354762089261,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_781 : safe 886718885 884846592 1 781 64 :=
  scan_sound 886718885 884846592 1 781 [(11,[]),(3,[]),(5,[]),(609066068155,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(57718867193,[]),(245823002659,[]),(3,[]),(5,[]),(19,[]),(3,[]),(453310213757,[]),(430664798887,[]),(3,[]),(23,[]),(58813336693,[]),(3,[]),(7,[]),(5,[]),(3,[]),(57958365335,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(98048228701,[]),(3,[]),(13,[]),(136931159923,[]),(3,[]),(691935030719,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(618939966661,[]),(3,[]),(725109551729,[]),(13,[]),(3,[]),(150157934183,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(23432694979,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_909 : safe 886718885 884846592 1 909 64 :=
  scan_sound 886718885 884846592 1 909 [(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(266363722873,[]),(3,[]),(112078718597,[]),(23,[]),(3,[]),(341682872603,[]),(13,[]),(3,[]),(53,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(413675724823,[]),(3,[]),(546180321923,[]),(7,[]),(3,[]),(368751318545,[]),(11,[]),(3,[]),(149384578055,[]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(807517359949,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(143456842225,[]),(3,[]),(13,[]),(5,[]),(3,[]),(3340852691,[]),(720696166837,[]),(3,[]),(5,[]),(13,[]),(3,[]),(188486370263,[]),(61099270681,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_1037 : safe 886718885 884846592 1 1037 64 :=
  scan_sound 886718885 884846592 1 1037 [(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(34381111817,[]),(417966983347,[]),(3,[]),(5,[]),(7,[]),(3,[]),(91671579917,[]),(19,[]),(3,[]),(11,[]),(13786196485,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(910878637279,[]),(3,[]),(13,[]),(603890690029,[]),(3,[]),(672874909145,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(168986842205,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(701674180843,[]),(3,[]),(7,[]),(165156237241,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(190459090079,[]),(687037997665,[]),(3,[]),(13,[]),(19,[]),(3,[]),(555829257155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_1165 : safe 886718885 884846592 1 1165 64 :=
  scan_sound 886718885 884846592 1 1165 [(5,[]),(3,[]),(7,[]),(734692709179,[]),(3,[]),(5,[]),(11,[]),(3,[]),(849260449301,[]),(7,[]),(3,[]),(579951987371,[]),(29,[]),(3,[]),(60390124409,[]),(5,[]),(3,[]),(11,[]),(333140959537,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(140582913781,[]),(3,[]),(1055587351073,[]),(23,[]),(3,[]),(359225552663,[]),(5,[]),(3,[]),(68828944997,[]),(792916972879,[]),(3,[]),(5,[]),(234988191709,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(204775297537,[]),(3,[]),(7,[]),(5,[]),(3,[]),(168681255011,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(838777311413,[]),(48485557279,[]),(3,[]),(1118702212427,[]),(5,[]),(3,[]),(27139436825,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21111_1293 : safe 886718885 884846592 1 1293 64 :=
  scan_sound 886718885 884846592 1 1293 [(3,[]),(5,[]),(1037963506897,[]),(3,[]),(31,[]),(38286331591,[]),(3,[]),(1107372556211,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(127946111159,[]),(515485344505,[]),(3,[]),(5,[]),(1018886758639,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(879860872337,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(949131287381,[]),(5,[]),(3,[]),(7,[]),(579460702669,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(139740847207,[]),(3,[]),(23,[]),(5,[]),(3,[]),(183991173473,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[])] (by decide)
private lemma blocked21111 : barrier 886718885 884846592 1 := block (n:=576) (join (join (join z21111_269 z21111_397) (join z21111_525 z21111_653)) (join (join z21111_781 z21111_909) (join z21111_1037 (join z21111_1165 z21111_1293)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_269 : safe 886718885 884846592 2 269 64 :=
  scan_sound 886718885 884846592 2 269 [(13,[]),(58505509730305,[]),(3,[]),(5,[]),(19,[]),(3,[]),(56286888903025,[]),(19502142544201,[]),(3,[]),(7,[]),(17,[]),(3,[]),(6699952401097,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(33097194506233,[]),(3,[]),(19,[]),(71259659081521,[]),(3,[]),(68120830166425,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(39209701846057,[]),(3,[]),(5,[]),(5926628373313,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(30971463208561,[]),(19,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(13,[]),(3,[]),(13,[]),(72775527429385,[]),(3,[]),(88044572842465,[]),(5,[]),(3,[]),(54014853195529,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_397 : safe 886718885 884846592 2 397 64 :=
  scan_sound 886718885 884846592 2 397 [(31,[]),(3,[]),(48207964469953,[]),(13,[]),(3,[]),(11,[]),(41139735050353,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(3243496117705,[]),(3,[]),(5,[]),(7,[]),(3,[]),(132323676805441,[]),(158243968268929,[]),(3,[]),(19,[]),(31,[]),(3,[]),(30467428945801,[]),(5,[]),(3,[]),(56650483299169,[]),(11,[]),(3,[]),(5,[]),(152319250115089,[]),(3,[]),(57602356795897,[]),(19,[]),(3,[]),(19,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(115397024652961,[]),(13,[]),(3,[]),(5,[]),(22741896775537,[]),(3,[]),(96460408596073,[]),(17,[]),(3,[]),(7,[]),(15776904340345,[]),(3,[]),(13,[]),(5,[]),(3,[]),(68671725974041,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(31,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_525 : safe 886718885 884846592 2 525 64 :=
  scan_sound 886718885 884846592 2 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(191242668059353,[]),(3,[]),(5,[]),(41603610855769,[]),(3,[]),(19,[]),(7,[]),(3,[]),(99321069801529,[]),(13,[]),(3,[]),(31,[]),(5,[]),(3,[]),(262843139179825,[]),(236397921047689,[]),(3,[]),(5,[]),(19,[]),(3,[]),(7,[]),(11,[]),(3,[]),(53348955608617,[]),(19,[]),(3,[]),(168257439072577,[]),(5,[]),(3,[]),(253815973998673,[]),(13,[]),(3,[]),(5,[]),(13,[]),(3,[]),(13,[]),(156692341126729,[]),(3,[]),(64549670652625,[]),(19,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(118683666740881,[]),(3,[]),(5,[]),(7,[]),(3,[]),(323176216977889,[]),(219755257403161,[]),(3,[]),(183564924551857,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_653 : safe 886718885 884846592 2 653 64 :=
  scan_sound 886718885 884846592 2 653 [(4693,[]),(5,[]),(3,[]),(13,[]),(126337021446505,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(364268119807393,[]),(3,[]),(31391193623497,[]),(7,[]),(3,[]),(20590318284265,[]),(5,[]),(3,[]),(13,[]),(19,[]),(3,[]),(5,[]),(17,[]),(3,[]),(362516470861465,[]),(19,[]),(3,[]),(7,[]),(109040279397001,[]),(3,[]),(23,[]),(5,[]),(3,[]),(327493273871233,[]),(7,[]),(3,[]),(5,[]),(36368836258129,[]),(3,[]),(17,[]),(19,[]),(3,[]),(11,[]),(301913572654297,[]),(3,[]),(114842318449009,[]),(5,[]),(3,[]),(7,[]),(67942206026689,[]),(3,[]),(5,[]),(13,[]),(3,[]),(125704053419953,[]),(7,[]),(3,[]),(13,[]),(31,[]),(3,[]),(516411884283913,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21112_781 : safe 886718885 884846592 2 781 2 :=
  scan_sound 886718885 884846592 2 781 [(11,[]),(3,[])] (by decide)
private lemma blocked21112 : barrier 886718885 884846592 2 := block (n:=258) (join (join z21112_269 z21112_397) (join z21112_525 (join z21112_653 z21112_781))) (by decide)
private lemma blocked21113 : barrier 886718885 884846592 3 := block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_269 : safe 46996100905 46913255424 1 269 64 :=
  scan_sound 46996100905 46913255424 1 269 [(1441560288817,[]),(5528474072243,[]),(3,[]),(5,[]),(11565368717513,[]),(3,[]),(6853323428869,[]),(803640320327,[]),(3,[]),(7,[]),(17,[]),(3,[]),(12260833432441,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(3272602692239,[]),(3,[]),(13,[]),(3122637418085,[]),(3,[]),(53,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(12950877268823,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(9475110494215,[]),(1999914505889,[]),(3,[]),(15436439638429,[]),(5,[]),(3,[]),(2432679418747,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(3246936596201,[]),(3,[]),(13,[]),(95,[]),(3,[]),(2200867158787,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_397 : safe 46996100905 46913255424 1 397 64 :=
  scan_sound 46996100905 46913255424 1 397 [(9431323653041,[]),(3,[]),(17308989313837,[]),(13,[]),(3,[]),(11,[]),(2045,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3589131418207,[]),(18606386364665,[]),(3,[]),(5,[]),(7,[]),(3,[]),(10262997159571,[]),(31,[]),(3,[]),(19,[]),(2786998746731,[]),(3,[]),(7079971451431,[]),(5,[]),(3,[]),(852367675069,[]),(11,[]),(3,[]),(5,[]),(9278136980501,[]),(3,[]),(13353271797361,[]),(4409632018163,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3828267382819,[]),(13,[]),(3,[]),(5,[]),(4761058489595,[]),(3,[]),(21847998750775,[]),(17,[]),(3,[]),(7,[]),(3005446288079,[]),(3,[]),(18564581339947,[]),(5,[]),(3,[]),(2661418294657,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(12107751872725,[]),(4520526135191,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_525 : safe 46996100905 46913255424 1 525 64 :=
  scan_sound 46996100905 46913255424 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(5176750962401,[]),(3,[]),(5,[]),(7867694968799,[]),(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(5840899290511,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(19956906016829,[]),(3,[]),(7,[]),(11,[]),(3,[]),(4992136857175,[]),(19,[]),(3,[]),(27089271237997,[]),(5,[]),(3,[]),(3362081764939,[]),(18385303868357,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(8784173255993,[]),(3,[]),(24181075436533,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(12503452286123,[]),(3,[]),(5,[]),(7,[]),(3,[]),(12581673148669,[]),(23,[]),(3,[]),(3563369046235,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_653 : safe 46996100905 46913255424 1 653 64 :=
  scan_sound 46996100905 46913255424 1 653 [(21609113886385,[]),(5,[]),(3,[]),(3538632547759,[]),(24234485545289,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(5040831948125,[]),(3,[]),(18869792476153,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(6929575836431,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(1495261628249,[]),(3,[]),(23,[]),(5,[]),(3,[]),(2882384867827,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(26030897436449,[]),(3,[]),(11,[]),(5324615643167,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(27068004371027,[]),(3,[]),(5,[]),(11508304201577,[]),(3,[]),(28067558856613,[]),(7,[]),(3,[]),(13,[]),(235474530941,[]),(3,[]),(16053308659225,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_781 : safe 46996100905 46913255424 1 781 64 :=
  scan_sound 46996100905 46913255424 1 781 [(11,[]),(3,[]),(5,[]),(7716180665135,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(4832000827957,[]),(15414381933047,[]),(3,[]),(5,[]),(19,[]),(3,[]),(6823272324649,[]),(19889845852907,[]),(3,[]),(23,[]),(1450965762881,[]),(3,[]),(7,[]),(5,[]),(3,[]),(5014511912731,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(33871584251273,[]),(3,[]),(13,[]),(7781368313351,[]),(3,[]),(20108221996195,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(989719270481,[]),(3,[]),(26386756589773,[]),(13,[]),(3,[]),(16827413860267,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(39899330021399,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_909 : safe 46996100905 46913255424 1 909 64 :=
  scan_sound 46996100905 46913255424 1 909 [(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(37249419606965,[]),(3,[]),(31345527244561,[]),(23,[]),(3,[]),(26443218093583,[]),(13,[]),(3,[]),(53,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(36123686387867,[]),(3,[]),(6068666257111,[]),(7,[]),(3,[]),(14485290541549,[]),(11,[]),(3,[]),(25142063395531,[]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(25740173383097,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(6894151076429,[]),(3,[]),(13,[]),(5,[]),(3,[]),(9021335598823,[]),(15221669127041,[]),(3,[]),(5,[]),(13,[]),(3,[]),(28741667032411,[]),(6944337497813,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_1037 : safe 46996100905 46913255424 1 1037 64 :=
  scan_sound 46996100905 46913255424 1 1037 [(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(7370966330629,[]),(10865301361223,[]),(3,[]),(5,[]),(7,[]),(3,[]),(18362135049337,[]),(19,[]),(3,[]),(11,[]),(7506730347665,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(49919496885059,[]),(3,[]),(13,[]),(32736090583001,[]),(3,[]),(13325669065621,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(5983571597449,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(6927951048863,[]),(3,[]),(7,[]),(1116605622773,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(6085105239043,[]),(40972722579197,[]),(3,[]),(13,[]),(19,[]),(3,[]),(25429158183703,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_1165 : safe 46996100905 46913255424 1 1165 64 :=
  scan_sound 46996100905 46913255424 1 1165 [(5,[]),(3,[]),(7,[]),(16244882035631,[]),(3,[]),(5,[]),(11,[]),(3,[]),(8115631231585,[]),(7,[]),(3,[]),(4729578937183,[]),(29,[]),(3,[]),(33219456585397,[]),(5,[]),(3,[]),(11,[]),(45667256861837,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(35058778096577,[]),(3,[]),(9630358009789,[]),(23,[]),(3,[]),(379904848795,[]),(5,[]),(3,[]),(4380831098737,[]),(7741483186163,[]),(3,[]),(5,[]),(22210634708489,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(3321033600029,[]),(3,[]),(7,[]),(5,[]),(3,[]),(4290080756023,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(36287858171521,[]),(10429337093507,[]),(3,[]),(6215508619135,[]),(5,[]),(3,[]),(1927260881365,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_1293 : safe 46996100905 46913255424 1 1293 64 :=
  scan_sound 46996100905 46913255424 1 1293 [(3,[]),(5,[]),(31406340648365,[]),(3,[]),(31,[]),(37727902411403,[]),(3,[]),(53942558436679,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(9866646784699,[]),(28870931908661,[]),(3,[]),(5,[]),(32948868729107,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(2521247540845,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(18486962307745,[]),(5,[]),(3,[]),(7,[]),(24578329697849,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(1275875833259,[]),(3,[]),(23,[]),(5,[]),(3,[]),(9178679577085,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_1421 : safe 46996100905 46913255424 1 1421 64 :=
  scan_sound 46996100905 46913255424 1 1421 [(7,[]),(22231934202419,[]),(3,[]),(66452573314735,[]),(65,[]),(3,[]),(39850400590213,[]),(5,[]),(3,[]),(7975054164835,[]),(11,[]),(3,[]),(5,[]),(610290164795,[]),(3,[]),(21601691432311,[]),(64162348559633,[]),(3,[]),(31,[]),(9699046685711,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(7,[]),(3,[]),(247,[]),(53,[]),(3,[]),(31,[]),(12425613330413,[]),(3,[]),(1880171667721,[]),(5,[]),(3,[]),(7604012403079,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(50072926454011,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(64724148166351,[]),(5,[]),(3,[]),(11,[]),(25429861379303,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(67440279188315,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_1549 : safe 46996100905 46913255424 1 1549 64 :=
  scan_sound 46996100905 46913255424 1 1549 [(155,[]),(3,[]),(53597046677677,[]),(5,[]),(3,[]),(65,[]),(7,[]),(3,[]),(5,[]),(58131477832931,[]),(3,[]),(10439763745759,[]),(11,[]),(3,[]),(19,[]),(5691385660151,[]),(3,[]),(34822138457107,[]),(5,[]),(3,[]),(7,[]),(37,[]),(3,[]),(5,[]),(28797097817153,[]),(3,[]),(19327261670461,[]),(7,[]),(3,[]),(51637157158939,[]),(115,[]),(3,[]),(43992414853105,[]),(5,[]),(3,[]),(11253730440943,[]),(2412339445385,[]),(3,[]),(5,[]),(28019003451143,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(11,[]),(3,[]),(31,[]),(5,[]),(3,[]),(17,[]),(13,[]),(3,[]),(5,[]),(24564422887973,[]),(3,[]),(11,[]),(13,[]),(3,[]),(32840513908735,[]),(1173699605657,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21121_1677 : safe 46996100905 46913255424 1 1677 12 :=
  scan_sound 46996100905 46913255424 1 1677 [(3,[]),(23,[]),(41,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19,[]),(2185162578017,[]),(3,[]),(58651186581853,[]),(13300498485599,[])] (by decide)
private lemma blocked21121 : barrier 46996100905 46913255424 1 := block (n:=716) (join (join (join z21121_269 (join z21121_397 z21121_525)) (join z21121_653 (join z21121_781 z21121_909))) (join (join z21121_1037 (join z21121_1165 z21121_1293)) (join z21121_1421 (join z21121_1549 z21121_1677)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z21122_269 : safe 46996100905 46913255424 2 269 11 :=
  scan_sound 46996100905 46913255424 2 269 [(13,[]),(604261399018013,[]),(3,[]),(5,[]),(19,[]),(3,[]),(492646794269645,[]),(1803061925547845,[]),(3,[]),(7,[]),(17,[])] (by decide)
private lemma blocked21122 : barrier 46996100905 46913255424 2 := block (n:=11) z21122_269 (by decide)
private lemma blocked21123 : barrier 46996100905 46913255424 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked21131 : barrier 2490793347965 2486418923520 1 := wide 418250939689 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21132 : barrier 2490793347965 2486418923520 2 := wide 418250939689 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21133 : barrier 2490793347965 2486418923520 3 := wide 418250939689 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21211 : barrier 27488285435 27457895808 1 := wide 3873629311 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21212 : barrier 27488285435 27457895808 2 := wide 3873629311 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21213 : barrier 27488285435 27457895808 3 := wide 3873629311 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21221 : barrier 1456879128055 1455776957376 1 := wide 441865066403 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21222 : barrier 1456879128055 1455776957376 2 := wide 441865066403 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21223 : barrier 1456879128055 1455776957376 3 := wide 441865066403 (by decide) (by decide) (by decide) (by decide)
private lemma blocked21311 : barrier 852136848485 851222421504 1 := common 13 (by decide) (by decide) (by decide)
private lemma blocked21312 : barrier 852136848485 851222421504 2 := common 13 (by decide) (by decide) (by decide)
private lemma blocked21313 : barrier 852136848485 851222421504 3 := common 13 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_269 : safe 20394534355 20388340224 1 269 64 :=
  scan_sound 20394534355 20388340224 1 269 [(275319883555,[]),(2023675912649,[]),(3,[]),(5,[]),(509673157739,[]),(3,[]),(535648841695,[]),(3756823273157,[]),(3,[]),(7,[]),(17,[]),(3,[]),(5233229050747,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(5055944424221,[]),(3,[]),(13,[]),(5932715169023,[]),(3,[]),(53,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(4084722025973,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(4583117899525,[]),(872581222259,[]),(3,[]),(5319596340775,[]),(5,[]),(3,[]),(1127351393953,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(461143793867,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1272622084537,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_397 : safe 20394534355 20388340224 1 397 64 :=
  scan_sound 20394534355 20388340224 1 397 [(6640257459107,[]),(3,[]),(2785653319639,[]),(13,[]),(3,[]),(11,[]),(522645368927,[]),(3,[]),(7,[]),(5,[]),(3,[]),(254709235597,[]),(6503372990459,[]),(3,[]),(5,[]),(7,[]),(3,[]),(8006350765417,[]),(31,[]),(3,[]),(19,[]),(552227704433,[]),(3,[]),(6679391453029,[]),(5,[]),(3,[]),(8015467399,[]),(11,[]),(3,[]),(5,[]),(4312893267215,[]),(3,[]),(4286439330787,[]),(778654921865,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(984876854041,[]),(13,[]),(3,[]),(5,[]),(4793835488033,[]),(3,[]),(1814376241813,[]),(17,[]),(3,[]),(7,[]),(1999876347869,[]),(3,[]),(5135531862193,[]),(5,[]),(3,[]),(716536791571,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(7866554220367,[]),(6694334908085,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_525 : safe 20394534355 20388340224 1 525 64 :=
  scan_sound 20394534355 20388340224 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(5405379362867,[]),(3,[]),(5,[]),(1364882704397,[]),(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(8130801990685,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(10157934687239,[]),(3,[]),(7,[]),(11,[]),(3,[]),(9310924975861,[]),(19,[]),(3,[]),(4929801638551,[]),(5,[]),(3,[]),(2235110761489,[]),(6998612249375,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(6614886222011,[]),(3,[]),(8127794308783,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(10545926163761,[]),(3,[]),(5,[]),(7,[]),(3,[]),(7895806824007,[]),(23,[]),(3,[]),(6871737861313,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_653 : safe 20394534355 20388340224 1 653 64 :=
  scan_sound 20394534355 20388340224 1 653 [(1140951493795,[]),(5,[]),(3,[]),(2355348919933,[]),(2699049803243,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(4533619184999,[]),(3,[]),(1112429997307,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(11235908660381,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(1507716889883,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1295851138441,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(5865570268403,[]),(3,[]),(11,[]),(22913287373,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(10147869297833,[]),(3,[]),(5,[]),(4363442003531,[]),(3,[]),(1137206420671,[]),(7,[]),(3,[]),(13,[]),(687384532679,[]),(3,[]),(13183067021659,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_781 : safe 20394534355 20388340224 1 781 64 :=
  scan_sound 20394534355 20388340224 1 781 [(11,[]),(3,[]),(5,[]),(14993552234237,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1596704919919,[]),(4964661900245,[]),(3,[]),(5,[]),(19,[]),(3,[]),(12558485479051,[]),(9798356863985,[]),(3,[]),(23,[]),(3019011957587,[]),(3,[]),(7,[]),(5,[]),(3,[]),(510960475009,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(10239883011755,[]),(3,[]),(13,[]),(230383966469,[]),(3,[]),(5039546933401,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(238023288707,[]),(3,[]),(2999157703351,[]),(13,[]),(3,[]),(7969301558833,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(17196396521525,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_909 : safe 20394534355 20388340224 1 909 64 :=
  scan_sound 20394534355 20388340224 1 909 [(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(576933884399,[]),(3,[]),(9865237928899,[]),(23,[]),(3,[]),(12728062309789,[]),(13,[]),(3,[]),(53,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(13976966668289,[]),(3,[]),(19001398073461,[]),(7,[]),(3,[]),(8179136811031,[]),(11,[]),(3,[]),(2222650978705,[]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(9093046771259,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(2732330983223,[]),(3,[]),(13,[]),(5,[]),(3,[]),(2229362356645,[]),(6702282840083,[]),(3,[]),(5,[]),(13,[]),(3,[]),(10919815459393,[]),(5240307121487,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1037 : safe 20394534355 20388340224 1 1037 64 :=
  scan_sound 20394534355 20388340224 1 1037 [(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3102497419999,[]),(20330114533829,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13932759877243,[]),(19,[]),(3,[]),(11,[]),(3493758945347,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(6550125108857,[]),(3,[]),(13,[]),(10171198622363,[]),(3,[]),(4216474536847,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(639714412459,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(7322201329229,[]),(3,[]),(7,[]),(2548533855407,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(18578056125625,[]),(14737967597639,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19962876406069,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1165 : safe 20394534355 20388340224 1 1165 64 :=
  scan_sound 20394534355 20388340224 1 1165 [(5,[]),(3,[]),(7,[]),(17763076245629,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2060491580083,[]),(7,[]),(3,[]),(3432086276749,[]),(29,[]),(3,[]),(17302925012719,[]),(5,[]),(3,[]),(11,[]),(17446112932343,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(3612089786579,[]),(3,[]),(16456096493191,[]),(23,[]),(3,[]),(4200673581313,[]),(5,[]),(3,[]),(1430875279075,[]),(20421109301129,[]),(3,[]),(5,[]),(4376101258283,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(1588242231719,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1092752199061,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(22200404170003,[]),(419858250041,[]),(3,[]),(873989503213,[]),(5,[]),(3,[]),(3661684529743,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1293 : safe 20394534355 20388340224 1 1293 64 :=
  scan_sound 20394534355 20388340224 1 1293 [(3,[]),(5,[]),(9793076594519,[]),(3,[]),(31,[]),(13197663974609,[]),(3,[]),(24116185529029,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(3515056816225,[]),(18122016770927,[]),(3,[]),(5,[]),(10149529629929,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(8297537942935,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(503791279987,[]),(5,[]),(3,[]),(7,[]),(26247965735867,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(4713459558449,[]),(3,[]),(23,[]),(5,[]),(3,[]),(3946634537287,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1421 : safe 20394534355 20388340224 1 1421 64 :=
  scan_sound 20394534355 20388340224 1 1421 [(7,[]),(1432119997001,[]),(3,[]),(3515631653245,[]),(65,[]),(3,[]),(21423244402783,[]),(5,[]),(3,[]),(3205949890777,[]),(11,[]),(3,[]),(5,[]),(169680020705,[]),(3,[]),(13912105772629,[]),(25798652484035,[]),(3,[]),(31,[]),(4229127557021,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(7,[]),(3,[]),(247,[]),(53,[]),(3,[]),(31,[]),(344568697367,[]),(3,[]),(25639608105259,[]),(5,[]),(3,[]),(809909742469,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(18153455912737,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(21582008865757,[]),(5,[]),(3,[]),(11,[]),(732575566757,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(21500628169793,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1549 : safe 20394534355 20388340224 1 1549 64 :=
  scan_sound 20394534355 20388340224 1 1549 [(155,[]),(3,[]),(26888380970071,[]),(5,[]),(3,[]),(65,[]),(7,[]),(3,[]),(5,[]),(2220449242457,[]),(3,[]),(14408191116301,[]),(11,[]),(3,[]),(19,[]),(3785936846549,[]),(3,[]),(5720410836457,[]),(5,[]),(3,[]),(7,[]),(37,[]),(3,[]),(5,[]),(12232908636755,[]),(3,[]),(3439943682055,[]),(7,[]),(3,[]),(15684768147073,[]),(115,[]),(3,[]),(16699182174307,[]),(5,[]),(3,[]),(1807705548349,[]),(15839998600619,[]),(3,[]),(5,[]),(28736689105925,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(11,[]),(3,[]),(31,[]),(5,[]),(3,[]),(17,[]),(13,[]),(3,[]),(5,[]),(28351365413951,[]),(3,[]),(11,[]),(13,[]),(3,[]),(29240506483309,[]),(5239773139163,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1677 : safe 20394534355 20388340224 1 1677 64 :=
  scan_sound 20394534355 20388340224 1 1677 [(3,[]),(23,[]),(41,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19,[]),(34145333889203,[]),(3,[]),(27507205179751,[]),(6406985151629,[]),(3,[]),(13,[]),(5,[]),(3,[]),(95,[]),(29,[]),(3,[]),(5,[]),(17,[]),(3,[]),(34865726492287,[]),(32692987776101,[]),(3,[]),(11,[]),(7,[]),(3,[]),(8074094727451,[]),(5,[]),(3,[]),(37,[]),(13,[]),(3,[]),(5,[]),(437,[]),(3,[]),(17,[]),(33263635457951,[]),(3,[]),(7,[]),(6427120224281,[]),(3,[]),(41,[]),(5,[]),(3,[]),(29,[]),(7,[]),(3,[]),(5,[]),(31759922868791,[]),(3,[]),(13,[]),(35484294071729,[]),(3,[]),(2752078173349,[]),(1116110848787,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7,[]),(53,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1805 : safe 20394534355 20388340224 1 1805 64 :=
  scan_sound 20394534355 20388340224 1 1805 [(5,[]),(13,[]),(3,[]),(3134946765565,[]),(7,[]),(3,[]),(23,[]),(17,[]),(3,[]),(19,[]),(5,[]),(3,[]),(31,[]),(29783618331233,[]),(3,[]),(5,[]),(11,[]),(3,[]),(7,[]),(19,[]),(3,[]),(8755335245809,[]),(43,[]),(3,[]),(17,[]),(5,[]),(3,[]),(11,[]),(19,[]),(3,[]),(5,[]),(29526755992565,[]),(3,[]),(13,[]),(26431545715607,[]),(3,[]),(11074187356843,[]),(4386374205713,[]),(3,[]),(7,[]),(5,[]),(3,[]),(5059724634151,[]),(31,[]),(3,[]),(5,[]),(7,[]),(3,[]),(20080236257155,[]),(11,[]),(3,[]),(53,[]),(23,[]),(3,[]),(19457473619263,[]),(5,[]),(3,[]),(19,[]),(17,[]),(3,[]),(5,[]),(41,[]),(3,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_1933 : safe 20394534355 20388340224 1 1933 64 :=
  scan_sound 20394534355 20388340224 1 1933 [(12442947290531,[]),(3,[]),(13,[]),(7,[]),(3,[]),(29,[]),(5,[]),(3,[]),(65,[]),(4047346995929,[]),(3,[]),(5,[]),(19,[]),(3,[]),(37,[]),(13,[]),(3,[]),(7,[]),(11,[]),(3,[]),(34949278635787,[]),(5,[]),(3,[]),(5199949020517,[]),(7,[]),(3,[]),(5,[]),(21638878308269,[]),(3,[]),(11,[]),(35201840415503,[]),(3,[]),(24239689726435,[]),(6382157548169,[]),(3,[]),(33291141742525,[]),(5,[]),(3,[]),(7,[]),(1193802913157,[]),(3,[]),(5,[]),(34872517533863,[]),(3,[]),(43,[]),(7,[]),(3,[]),(13,[]),(2017034071043,[]),(3,[]),(19,[]),(5,[]),(3,[]),(3380390006449,[]),(13,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(13,[]),(3,[]),(11,[]),(29,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_2061 : safe 20394534355 20388340224 1 2061 64 :=
  scan_sound 20394534355 20388340224 1 2061 [(3,[]),(37931232293065,[]),(5,[]),(3,[]),(115,[]),(19,[]),(3,[]),(5,[]),(31,[]),(3,[]),(35865006034663,[]),(5891834105357,[]),(3,[]),(26334452816737,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(4243052741149,[]),(11,[]),(3,[]),(5,[]),(7,[]),(3,[]),(29088497189497,[]),(20625459802631,[]),(3,[]),(29,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(4936607269015,[]),(13,[]),(3,[]),(5,[]),(8493098662175,[]),(3,[]),(15873789565555,[]),(14479760407961,[]),(3,[]),(19,[]),(7,[]),(3,[]),(4474985183407,[]),(5,[]),(3,[]),(17,[]),(23,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(41,[]),(3,[]),(7,[]),(7530067330157,[]),(3,[]),(37,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_2189 : safe 20394534355 20388340224 1 2189 64 :=
  scan_sound 20394534355 20388340224 1 2189 [(11,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(31,[]),(19,[]),(3,[]),(23,[]),(47,[]),(3,[]),(11992900055803,[]),(5,[]),(3,[]),(7,[]),(538510315715,[]),(3,[]),(5,[]),(17,[]),(3,[]),(23,[]),(7,[]),(3,[]),(42060886309075,[]),(4740098055929,[]),(3,[]),(38814805090477,[]),(5,[]),(3,[]),(13,[]),(9336777635189,[]),(3,[]),(5,[]),(37,[]),(3,[]),(7,[]),(31,[]),(3,[]),(28553483939461,[]),(1354494932723,[]),(3,[]),(19008485700007,[]),(5,[]),(3,[]),(43,[]),(24544545118511,[]),(3,[]),(5,[]),(13,[]),(3,[]),(29,[]),(31,[]),(3,[]),(37040089006783,[]),(11,[]),(3,[]),(7,[]),(5,[]),(3,[]),(6167225853787,[]),(44166795784001,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_2317 : safe 20394534355 20388340224 1 2317 64 :=
  scan_sound 20394534355 20388340224 1 2317 [(7,[]),(3,[]),(11,[]),(23,[]),(3,[]),(13,[]),(17,[]),(3,[]),(41905585553203,[]),(5,[]),(3,[]),(65,[]),(9680782122875,[]),(3,[]),(5,[]),(38245525080533,[]),(3,[]),(32762202724585,[]),(13,[]),(3,[]),(29986815452299,[]),(7,[]),(3,[]),(17,[]),(5,[]),(3,[]),(23,[]),(28493513943341,[]),(3,[]),(5,[]),(29374979533967,[]),(3,[]),(34898095324003,[]),(9472942370825,[]),(3,[]),(7,[]),(5409579849899,[]),(3,[]),(19,[]),(5,[]),(3,[]),(4653764179609,[]),(7,[]),(3,[]),(5,[]),(29,[]),(3,[]),(41919801829909,[]),(19,[]),(3,[]),(403,[]),(41,[]),(3,[]),(40597035187249,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1219,[]),(3,[]),(48892246492879,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22111_2445 : safe 20394534355 20388340224 1 2445 47 :=
  scan_sound 20394534355 20388340224 1 2445 [(3,[]),(743099758153,[]),(31,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7219632490309,[]),(23,[]),(3,[]),(5,[]),(29371991021453,[]),(3,[]),(7,[]),(41500029736943,[]),(3,[]),(49415579237827,[]),(37,[]),(3,[]),(13,[]),(5,[]),(3,[]),(19,[]),(47,[]),(3,[]),(5,[]),(11,[]),(3,[]),(41,[]),(48419322844673,[]),(3,[]),(23,[]),(13,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(39437176320973,[]),(17,[]),(3,[]),(43,[])] (by decide)
private lemma blocked22111 : barrier 20394534355 20388340224 1 := block (n:=1135) (join (join (join (join z22111_269 z22111_397) (join z22111_525 z22111_653)) (join (join z22111_781 z22111_909) (join z22111_1037 (join z22111_1165 z22111_1293)))) (join (join (join z22111_1421 z22111_1549) (join z22111_1677 z22111_1805)) (join (join z22111_1933 z22111_2061) (join z22111_2189 (join z22111_2317 z22111_2445))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z22112_269 : safe 20394534355 20388340224 2 269 45 :=
  scan_sound 20394534355 20388340224 2 269 [(13,[]),(1018843749494183,[]),(3,[]),(5,[]),(19,[]),(3,[]),(904834123560887,[]),(506273701613471,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1460272051466783,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1829715663578735,[]),(3,[]),(19,[]),(1492065245525495,[]),(3,[]),(1894394998646735,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2000201465181119,[]),(3,[]),(5,[]),(1408216723410023,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[])] (by decide)
private lemma blocked22112 : barrier 20394534355 20388340224 2 := block (n:=45) z22112_269 (by decide)
private lemma blocked22113 : barrier 20394534355 20388340224 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked22121 : barrier 1080910320815 1080959593728 1 := abundantPrefix (by decide) (by decide)
private lemma blocked22122 : barrier 1080910320815 1080959593728 2 := abundantPrefix (by decide) (by decide)
private lemma blocked22123 : barrier 1080910320815 1080959593728 3 := abundantPrefix (by decide) (by decide)
private lemma blocked22211 : barrier 632230565005 632675682576 1 := abundantPrefix (by decide) (by decide)
private lemma blocked22212 : barrier 632230565005 632675682576 2 := abundantPrefix (by decide) (by decide)
private lemma blocked22213 : barrier 632230565005 632675682576 3 := abundantPrefix (by decide) (by decide)
private lemma blocked23111 : barrier 469074290165 468968693760 1 := common 265 (by decide) (by decide) (by decide)
private lemma blocked23112 : barrier 469074290165 468968693760 2 := common 265 (by decide) (by decide) (by decide)
private lemma blocked23113 : barrier 469074290165 468968693760 3 := common 265 (by decide) (by decide) (by decide)
private lemma blocked23211 : barrier 14541302995115 14552684778240 1 := abundantPrefix (by decide) (by decide)
private lemma blocked23212 : barrier 14541302995115 14552684778240 2 := abundantPrefix (by decide) (by decide)
private lemma blocked23213 : barrier 14541302995115 14552684778240 3 := abundantPrefix (by decide) (by decide)
private lemma blocked24111 : barrier 10788708673795 10786316825088 1 := wide 1527507997271 (by decide) (by decide) (by decide) (by decide)
private lemma blocked24112 : barrier 10788708673795 10786316825088 2 := wide 1527507997271 (by decide) (by decide) (by decide) (by decide)
private lemma blocked24113 : barrier 10788708673795 10786316825088 3 := wide 1527507997271 (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_269 : safe 16847658815 16814407680 1 269 64 :=
  scan_sound 16847658815 16814407680 1 269 [(503781139943,[]),(551362652821,[]),(3,[]),(5,[]),(568775185807,[]),(3,[]),(27883418099,[]),(69300535777,[]),(3,[]),(7,[]),(17,[]),(3,[]),(352608099167,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(97752707929,[]),(3,[]),(65,[]),(29545210003,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(750114791761,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(162076534049,[]),(795026808823,[]),(3,[]),(1031803682459,[]),(5,[]),(3,[]),(1078069740173,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1233446513263,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1140323439557,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_397 : safe 16847658815 16814407680 1 397 64 :=
  scan_sound 16847658815 16814407680 1 397 [(882497356903,[]),(3,[]),(691880745611,[]),(13,[]),(3,[]),(11,[]),(640903707763,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1140874966793,[]),(358845170143,[]),(3,[]),(5,[]),(7,[]),(3,[]),(533940686261,[]),(155,[]),(3,[]),(19,[]),(931555864093,[]),(3,[]),(1326204474881,[]),(5,[]),(3,[]),(166330956923,[]),(11,[]),(3,[]),(5,[]),(1488306277219,[]),(3,[]),(809906750375,[]),(771065292373,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(295764509093,[]),(13,[]),(3,[]),(5,[]),(1280242224397,[]),(3,[]),(1228033372529,[]),(17,[]),(3,[]),(7,[]),(1672059195673,[]),(3,[]),(179281824605,[]),(5,[]),(3,[]),(373074501143,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(297753266339,[]),(549120094993,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_525 : safe 16847658815 16814407680 1 525 64 :=
  scan_sound 16847658815 16814407680 1 525 [(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(734201693623,[]),(3,[]),(5,[]),(1641257829769,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1491159724121,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(649729220347,[]),(3,[]),(7,[]),(11,[]),(3,[]),(531392106065,[]),(19,[]),(3,[]),(616524039755,[]),(5,[]),(3,[]),(1435023622973,[]),(133362138163,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(1031191792543,[]),(3,[]),(1702195353731,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(566711723485,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1664652165179,[]),(115,[]),(3,[]),(692493291053,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_653 : safe 16847658815 16814407680 1 653 64 :=
  scan_sound 16847658815 16814407680 1 653 [(1792266092903,[]),(5,[]),(3,[]),(1148216957753,[]),(431231908111,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1420624663771,[]),(3,[]),(1621643661023,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(813242666713,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(262048244863,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1629374188373,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(62201465719,[]),(3,[]),(11,[]),(386198588233,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(2258566401013,[]),(3,[]),(5,[]),(1774179528175,[]),(3,[]),(397535544659,[]),(7,[]),(3,[]),(13,[]),(1773834379963,[]),(3,[]),(1459559839679,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_781 : safe 16847658815 16814407680 1 781 64 :=
  scan_sound 16847658815 16814407680 1 781 [(11,[]),(3,[]),(5,[]),(423885101497,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(468300660803,[]),(1518612277681,[]),(3,[]),(5,[]),(19,[]),(3,[]),(1530090285359,[]),(1287913831837,[]),(3,[]),(115,[]),(104893989463,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1658946412013,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(2147394689743,[]),(3,[]),(65,[]),(1459889585953,[]),(3,[]),(913082419493,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(1835136029383,[]),(3,[]),(2467224869867,[]),(65,[]),(3,[]),(1376089299677,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(361277732497,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_909 : safe 16847658815 16814407680 1 909 64 :=
  scan_sound 16847658815 16814407680 1 909 [(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(3049390340803,[]),(3,[]),(945702035975,[]),(23,[]),(3,[]),(887061810137,[]),(13,[]),(3,[]),(265,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(2549835958381,[]),(3,[]),(1893243146705,[]),(7,[]),(3,[]),(145646566859,[]),(11,[]),(3,[]),(1837043036861,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(410541113119,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(3084878614123,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3185622098753,[]),(2413705484311,[]),(3,[]),(5,[]),(13,[]),(3,[]),(268769316269,[]),(724266103459,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_1037 : safe 16847658815 16814407680 1 1037 64 :=
  scan_sound 16847658815 16814407680 1 1037 [(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1368580321523,[]),(758558304481,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1549454541407,[]),(95,[]),(3,[]),(11,[]),(282551001223,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(1504046195077,[]),(3,[]),(65,[]),(322497935359,[]),(3,[]),(1433770577891,[]),(7,[]),(3,[]),(115,[]),(5,[]),(3,[]),(1500493842383,[]),(11,[]),(3,[]),(5,[]),(65,[]),(3,[]),(19,[]),(2683477407433,[]),(3,[]),(7,[]),(3032991253123,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(1953521312453,[]),(2856034093627,[]),(3,[]),(13,[]),(19,[]),(3,[]),(814921671569,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_1165 : safe 16847658815 16814407680 1 1165 64 :=
  scan_sound 16847658815 16814407680 1 1165 [(5,[]),(3,[]),(7,[]),(2277351183673,[]),(3,[]),(5,[]),(11,[]),(3,[]),(969079148087,[]),(7,[]),(3,[]),(2886139727369,[]),(29,[]),(3,[]),(1682584989635,[]),(5,[]),(3,[]),(11,[]),(1347493243435,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(3522192625111,[]),(3,[]),(2729592966011,[]),(23,[]),(3,[]),(3288111504749,[]),(5,[]),(3,[]),(2407669725863,[]),(21854410069,[]),(3,[]),(5,[]),(1283647274575,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(2873144528923,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3124856617073,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(396408993047,[]),(2189811483973,[]),(3,[]),(1363426766057,[]),(5,[]),(3,[]),(1683000682403,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_1293 : safe 16847658815 16814407680 1 1293 64 :=
  scan_sound 16847658815 16814407680 1 1293 [(3,[]),(5,[]),(1470976547851,[]),(3,[]),(155,[]),(3913020871933,[]),(3,[]),(3658485560801,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(3245825515853,[]),(3696893618755,[]),(3,[]),(5,[]),(1467645431605,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(219449439563,[]),(29,[]),(3,[]),(95,[]),(37,[]),(3,[]),(4598839497719,[]),(5,[]),(3,[]),(7,[]),(1608777003679,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(4598441034973,[]),(3,[]),(23,[]),(5,[]),(3,[]),(2801425715003,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31111_1421 : safe 16847658815 16814407680 1 1421 50 :=
  scan_sound 16847658815 16814407680 1 1421 [(7,[]),(3941419856149,[]),(3,[]),(4676144321081,[]),(65,[]),(3,[]),(4357440065651,[]),(5,[]),(3,[]),(3375052219493,[]),(11,[]),(3,[]),(5,[]),(3448127024077,[]),(3,[]),(3072306133553,[]),(4730849713159,[]),(3,[]),(31,[]),(498158044633,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(115,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1235,[]),(265,[]),(3,[]),(155,[]),(4467184797643,[]),(3,[]),(465798327119,[]),(5,[]),(3,[]),(3780399136673,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1263268159757,[]),(17,[]),(3,[]),(37,[]),(7,[])] (by decide)
private lemma blocked31111 : barrier 16847658815 16814407680 1 := block (n:=626) (join (join (join z31111_269 z31111_397) (join z31111_525 (join z31111_653 z31111_781))) (join (join z31111_909 z31111_1037) (join z31111_1165 (join z31111_1293 z31111_1421)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma z31112_269 : safe 16847658815 16814407680 2 269 54 :=
  scan_sound 16847658815 16814407680 2 269 [(65,[]),(72836054995483,[]),(3,[]),(5,[]),(95,[]),(3,[]),(124833361441003,[]),(214517293528243,[]),(3,[]),(7,[]),(17,[]),(3,[]),(17210422594867,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(60918972207427,[]),(3,[]),(95,[]),(210922484714539,[]),(3,[]),(221277525385507,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(255590183215699,[]),(3,[]),(5,[]),(117378397778395,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(315732747034603,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[])] (by decide)
private lemma blocked31112 : barrier 16847658815 16814407680 2 := block (n:=54) z31112_269 (by decide)
private lemma blocked31113 : barrier 16847658815 16814407680 3 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked31121 : barrier 892925917195 891474984960 1 := wide 65411228207 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31122 : barrier 892925917195 891474984960 2 := wide 65411228207 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31123 : barrier 892925917195 891474984960 3 := wide 65411228207 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31211 : barrier 522277423265 521772088320 1 := wide 6177930469 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31212 : barrier 522277423265 521772088320 2 := wide 6177930469 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31213 : barrier 522277423265 521772088320 3 := wide 6177930469 (by decide) (by decide) (by decide) (by decide)
private lemma blocked31311 : barrier 16190600121215 16175460188160 1 := common 65 (by decide) (by decide) (by decide)
private lemma blocked31312 : barrier 16190600121215 16175460188160 2 := common 65 (by decide) (by decide) (by decide)
private lemma blocked31313 : barrier 16190600121215 16175460188160 3 := common 65 (by decide) (by decide) (by decide)
private lemma blocked32111 : barrier 387496152745 387431976960 1 := wide 63809752061 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32112 : barrier 387496152745 387431976960 2 := wide 63809752061 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32113 : barrier 387496152745 387431976960 3 := wide 63809752061 (by decide) (by decide) (by decide) (by decide)
private lemma blocked32211 : barrier 12012380735095 12022498535040 1 := abundantPrefix (by decide) (by decide)
private lemma blocked32212 : barrier 12012380735095 12022498535040 2 := abundantPrefix (by decide) (by decide)
private lemma blocked32213 : barrier 12012380735095 12022498535040 3 := abundantPrefix (by decide) (by decide)
private lemma blocked33111 : barrier 8912411513135 8911636070400 1 := common 265 (by decide) (by decide) (by decide)
private lemma blocked33112 : barrier 8912411513135 8911636070400 2 := common 265 (by decide) (by decide) (by decide)
private lemma blocked33113 : barrier 8912411513135 8911636070400 3 := common 265 (by decide) (by decide) (by decide)
private lemma blocked41111 : barrier 320105517485 319476068352 1 := wide 8853873337 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41112 : barrier 320105517485 319476068352 2 := wide 8853873337 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41113 : barrier 320105517485 319476068352 3 := wide 8853873337 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41121 : barrier 16965592426705 16938147846144 1 := wide 6518617442549 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41122 : barrier 16965592426705 16938147846144 2 := wide 6518617442549 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41123 : barrier 16965592426705 16938147846144 3 := wide 6518617442549 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41211 : barrier 9923271042035 9913741746048 1 := wide 9741407221159 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41212 : barrier 9923271042035 9913741746048 2 := wide 9741407221159 (by decide) (by decide) (by decide) (by decide)
private lemma blocked41213 : barrier 9923271042035 9913741746048 3 := wide 9741407221159 (by decide) (by decide) (by decide) (by decide)
private lemma blocked42111 : barrier 7362426902155 7361261074944 1 := wide 2679469589423 (by decide) (by decide) (by decide) (by decide)
private lemma blocked42112 : barrier 7362426902155 7361261074944 2 := wide 2679469589423 (by decide) (by decide) (by decide) (by decide)
private lemma blocked42113 : barrier 7362426902155 7361261074944 3 := wide 2679469589423 (by decide) (by decide) (by decide) (by decide)
private lemma blocked51111 : barrier 6082004832215 6070047621120 1 := wide 588937503619 (by decide) (by decide) (by decide) (by decide)
private lemma blocked51112 : barrier 6082004832215 6070047621120 2 := wide 588937503619 (by decide) (by decide) (by decide) (by decide)
private lemma blocked51113 : barrier 6082004832215 6070047621120 3 := wide 588937503619 (by decide) (by decide) (by decide) (by decide)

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
  | [] => 3*N*269^3 < 10^21 → barrier N D 1 ∧ barrier N D 2 ∧ barrier N D 3
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*269^3) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*269^3) :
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

private lemma row1111 : certified 46669415 46448640 [] := fun _ => ⟨blocked11111,blocked11112,blocked11113⟩

private lemma row1112 : certified 2473478995 2462638080 [] := fun _ => ⟨blocked11121,blocked11122,blocked11123⟩

private lemma row1113 : certified 131094386735 130520678400 [] := fun _ => ⟨blocked11131,blocked11132,blocked11133⟩

private lemma row1114 : certified 6948002496955 6917596815360 [] := fun _ => ⟨blocked11141,blocked11142,blocked11143⟩

private lemma row111 : certified 880555 860160 [53] := branch (takeCase row1111 (takeCase row1112 (takeCase row1113 (takeCase row1114 (capEnd (by decide))))))

private lemma row1121 : certified 1446751865 1441359360 [] := fun _ => ⟨blocked11211,blocked11212,blocked11213⟩

private lemma row1122 : certified 76677848845 76418737920 [] := fun _ => ⟨blocked11221,blocked11222,blocked11223⟩

private lemma row1123 : certified 4063925988785 4050219801600 [] := fun _ => ⟨blocked11231,blocked11232,blocked11233⟩

private lemma row112 : certified 27297205 26691840 [53] := branch (takeCase row1121 (takeCase row1122 (takeCase row1123 (capEnd (by decide)))))

private lemma row1131 : certified 44849307815 44683591680 [] := fun _ => ⟨blocked11311,blocked11312,blocked11313⟩

private lemma row1132 : certified 2377013314195 2369057832960 [] := fun _ => ⟨blocked11321,blocked11322,blocked11323⟩

private lemma row113 : certified 846213355 827473920 [53] := branch (takeCase row1131 (takeCase row1132 (capEnd (by decide))))

private lemma row1141 : certified 1390328542265 1385192793600 [] := fun _ => ⟨blocked11411,blocked11412,blocked11413⟩

private lemma row114 : certified 26232614005 25651718400 [53] := branch (takeCase row1141 (capEnd (by decide)))

private lemma row115 : certified 813211034155 795203297280 [53] := branch (capEnd (by decide))

private lemma row11 : certified 28405 26880 [31, 53] := branch (takeCase row111 (takeCase row112 (takeCase row113 (takeCase row114 (takeCase row115 (capEnd (by decide)))))))

private lemma row1211 : certified 1073396545 1070254080 [] := fun _ => ⟨blocked12111,blocked12112,blocked12113⟩

private lemma row1212 : certified 56890016885 56743285760 [] := fun _ => ⟨blocked12121,blocked12122,blocked12123⟩

private lemma row1213 : certified 3015170894905 3007413964800 [] := fun _ => ⟨blocked12131,blocked12132,blocked12133⟩

private lemma row121 : certified 20252765 19819520 [53] := branch (takeCase row1211 (takeCase row1212 (takeCase row1213 (capEnd (by decide)))))

private lemma row1221 : certified 33275292895 33211321920 [] := fun _ => ⟨blocked12211,blocked12212,blocked12213⟩

private lemma row1222 : certified 1763590523435 1760815086240 [] := fun _ => ⟨blocked12221,blocked12222,blocked12223⟩

private lemma row122 : certified 627835715 615024480 [53] := branch (takeCase row1221 (takeCase row1222 (capEnd (by decide))))

private lemma row1231 : certified 1031534079745 1029584424960 [] := fun _ => ⟨blocked12311,blocked12312,blocked12313⟩

private lemma row123 : certified 19462907165 19066378240 [53] := branch (takeCase row1231 (capEnd (by decide)))

private lemma row124 : certified 603350122115 591058344800 [53] := branch (capEnd (by decide))

private lemma row12 : certified 653315 619360 [31, 53] := branch (takeCase row121 (takeCase row122 (takeCase row123 (takeCase row124 (capEnd (by decide))))))

private lemma row1311 : certified 24688120535 24617779200 [] := fun _ => ⟨blocked13111,blocked13112,blocked13113⟩

private lemma row1312 : certified 1308470388355 1305198182400 [] := fun _ => ⟨blocked13121,blocked13122,blocked13123⟩

private lemma row131 : certified 465813595 455884800 [53] := branch (takeCase row1311 (takeCase row1312 (capEnd (by decide))))

private lemma row1321 : certified 765331736585 763920460800 [] := fun _ => ⟨blocked13211,blocked13212,blocked13213⟩

private lemma row132 : certified 14440221445 14146675200 [53] := branch (takeCase row1321 (capEnd (by decide)))

private lemma row133 : certified 447646864795 438561177600 [53] := branch (capEnd (by decide))

private lemma row134 : certified 13877052808645 13595410752000 [53] := branch (capEnd (by decide))

private lemma row13 : certified 15026245 14246400 [31, 53] := branch (takeCase row131 (takeCase row132 (takeCase row133 (takeCase row134 (capEnd (by decide))))))

private lemma row1411 : certified 567826772305 566210856960 [] := fun _ => ⟨blocked14111,blocked14112,blocked14113⟩

private lemma row141 : certified 10713712685 10485386240 [53] := branch (takeCase row1411 (capEnd (by decide)))

private lemma row142 : certified 332125093235 325374641760 [53] := branch (capEnd (by decide))

private lemma row143 : certified 10295877890285 10086941562880 [53] := branch (capEnd (by decide))

private lemma row14 : certified 345603635 327668320 [31, 53] := branch (takeCase row141 (takeCase row142 (takeCase row143 (capEnd (by decide)))))

private lemma row1511 : certified 13060015763015 13022851645440 [] := fun _ => ⟨blocked15111,blocked15112,blocked15113⟩

private lemma row151 : certified 246415391755 241163919360 [53] := branch (takeCase row1511 (capEnd (by decide)))

private lemma row152 : certified 7638877144405 7483617872640 [53] := branch (capEnd (by decide))

private lemma row15 : certified 7948883605 7536372480 [31, 53] := branch (takeCase row151 (takeCase row152 (capEnd (by decide))))

private lemma row161 : certified 5667554010365 5546770181120 [53] := branch (capEnd (by decide))

private lemma row16 : certified 182824322915 173336568160 [31, 53] := branch (takeCase row161 (capEnd (by decide)))

private lemma row17 : certified 4204959427045 3986741068800 [31, 53] := branch (capEnd (by decide))

private lemma row1 : certified 1235 1120 [23, 31, 53] := branch (takeCase row11 (takeCase row12 (takeCase row13 (takeCase row14 (takeCase row15 (takeCase row16 (takeCase row17 (capEnd (by decide)))))))))

private lemma row2111 : certified 886718885 884846592 [] := fun _ => ⟨blocked21111,blocked21112,blocked21113⟩

private lemma row2112 : certified 46996100905 46913255424 [] := fun _ => ⟨blocked21121,blocked21122,blocked21123⟩

private lemma row2113 : certified 2490793347965 2486418923520 [] := fun _ => ⟨blocked21131,blocked21132,blocked21133⟩

private lemma row211 : certified 16730545 16386048 [53] := branch (takeCase row2111 (takeCase row2112 (takeCase row2113 (capEnd (by decide)))))

private lemma row2121 : certified 27488285435 27457895808 [] := fun _ => ⟨blocked21211,blocked21212,blocked21213⟩

private lemma row2122 : certified 1456879128055 1455776957376 [] := fun _ => ⟨blocked21221,blocked21222,blocked21223⟩

private lemma row212 : certified 518646895 508479552 [53] := branch (takeCase row2121 (takeCase row2122 (capEnd (by decide))))

private lemma row2131 : certified 852136848485 851222421504 [] := fun _ => ⟨blocked21311,blocked21312,blocked21313⟩

private lemma row213 : certified 16078053745 15763378176 [53] := branch (takeCase row2131 (capEnd (by decide)))

private lemma row214 : certified 498419666095 488665235520 [53] := branch (capEnd (by decide))

private lemma row215 : certified 15451009648945 15148622813184 [53] := branch (capEnd (by decide))

private lemma row21 : certified 539695 512064 [31, 53] := branch (takeCase row211 (takeCase row212 (takeCase row213 (takeCase row214 (takeCase row215 (capEnd (by decide)))))))

private lemma row2211 : certified 20394534355 20388340224 [] := fun _ => ⟨blocked22111,blocked22112,blocked22113⟩

private lemma row2212 : certified 1080910320815 1080959593728 [] := fun _ => ⟨blocked22121,blocked22122,blocked22123⟩

private lemma row221 : certified 384802535 377561856 [53] := branch (takeCase row2211 (takeCase row2212 (capEnd (by decide))))

private lemma row2221 : certified 632230565005 632675682576 [] := fun _ => ⟨blocked22211,blocked22212,blocked22213⟩

private lemma row222 : certified 11928878585 11716216344 [53] := branch (takeCase row2221 (capEnd (by decide)))

private lemma row223 : certified 369795236135 363214505472 [53] := branch (capEnd (by decide))

private lemma row224 : certified 11463652320185 11259661468440 [53] := branch (capEnd (by decide))

private lemma row22 : certified 12412985 11798808 [31, 53] := branch (takeCase row221 (takeCase row222 (takeCase row223 (takeCase row224 (capEnd (by decide))))))

private lemma row2311 : certified 469074290165 468968693760 [] := fun _ => ⟨blocked23111,blocked23112,blocked23113⟩

private lemma row231 : certified 8850458305 8684605440 [53] := branch (takeCase row2311 (capEnd (by decide)))

private lemma row2321 : certified 14541302995115 14552684778240 [] := fun _ => ⟨blocked23211,blocked23212,blocked23213⟩

private lemma row232 : certified 274364207455 269494162560 [53] := branch (takeCase row2321 (capEnd (by decide)))

private lemma row233 : certified 8505290431105 8354590433280 [53] := branch (capEnd (by decide))

private lemma row23 : certified 285498655 271393920 [31, 53] := branch (takeCase row231 (takeCase row232 (takeCase row233 (capEnd (by decide)))))

private lemma row2411 : certified 10788708673795 10786316825088 [] := fun _ => ⟨blocked24111,blocked24112,blocked24113⟩

private lemma row241 : certified 203560541015 199746607872 [53] := branch (takeCase row2411 (capEnd (by decide)))

private lemma row242 : certified 6310376771465 6198386925528 [53] := branch (capEnd (by decide))

private lemma row24 : certified 6566469065 6242081496 [31, 53] := branch (takeCase row241 (takeCase row242 (capEnd (by decide))))

private lemma row251 : certified 4681892443345 4594172663808 [53] := branch (capEnd (by decide))

private lemma row25 : certified 151028788495 143567895744 [31, 53] := branch (takeCase row251 (capEnd (by decide)))

private lemma row26 : certified 3473662135385 3302061623448 [31, 53] := branch (capEnd (by decide))

private lemma row2 : certified 23465 21336 [23, 31, 53] := branch (takeCase row21 (takeCase row22 (takeCase row23 (takeCase row24 (takeCase row25 (takeCase row26 (capEnd (by decide))))))))

private lemma row3111 : certified 16847658815 16814407680 [] := fun _ => ⟨blocked31111,blocked31112,blocked31113⟩

private lemma row3112 : certified 892925917195 891474984960 [] := fun _ => ⟨blocked31121,blocked31122,blocked31123⟩

private lemma row311 : certified 317880355 311377920 [53] := branch (takeCase row3111 (takeCase row3112 (capEnd (by decide))))

private lemma row3121 : certified 522277423265 521772088320 [] := fun _ => ⟨blocked31211,blocked31212,blocked31213⟩

private lemma row312 : certified 9854291005 9662446080 [53] := branch (takeCase row3121 (capEnd (by decide)))

private lemma row3131 : certified 16190600121215 16175460188160 [] := fun _ => ⟨blocked31311,blocked31312,blocked31313⟩

private lemma row313 : certified 305483021155 299545559040 [53] := branch (takeCase row3131 (capEnd (by decide)))

private lemma row314 : certified 9469973655805 9285922060800 [53] := branch (capEnd (by decide))

private lemma row31 : certified 10254205 9730560 [31, 53] := branch (takeCase row311 (takeCase row312 (takeCase row313 (takeCase row314 (capEnd (by decide))))))

private lemma row3211 : certified 387496152745 387431976960 [] := fun _ => ⟨blocked32111,blocked32112,blocked32113⟩

private lemma row321 : certified 7311248165 7174666240 [53] := branch (takeCase row3211 (capEnd (by decide)))

private lemma row3221 : certified 12012380735095 12022498535040 [] := fun _ => ⟨blocked32211,blocked32212,blocked32213⟩

private lemma row322 : certified 226648693115 222638861760 [53] := branch (takeCase row3221 (capEnd (by decide)))

private lemma row323 : certified 7026109486565 6902028922880 [53] := branch (capEnd (by decide))

private lemma row32 : certified 235846715 224208320 [31, 53] := branch (takeCase row321 (takeCase row322 (takeCase row323 (capEnd (by decide)))))

private lemma row3311 : certified 8912411513135 8911636070400 [] := fun _ => ⟨blocked33111,blocked33112,blocked33113⟩

private lemma row331 : certified 168158707795 165030297600 [53] := branch (takeCase row3311 (capEnd (by decide)))

private lemma row332 : certified 5212919941645 5121096422400 [53] := branch (capEnd (by decide))

private lemma row33 : certified 5424474445 5157196800 [31, 53] := branch (takeCase row331 (takeCase row332 (capEnd (by decide))))

private lemma row341 : certified 3867650279285 3795709818880 [53] := branch (capEnd (by decide))

private lemma row34 : certified 124762912235 118615931840 [31, 53] := branch (takeCase row341 (capEnd (by decide)))

private lemma row35 : certified 2869546981405 2728166837760 [31, 53] := branch (capEnd (by decide))

private lemma row3 : certified 445835 405440 [23, 31, 53] := branch (takeCase row31 (takeCase row32 (takeCase row33 (takeCase row34 (takeCase row35 (capEnd (by decide)))))))

private lemma row4111 : certified 320105517485 319476068352 [] := fun _ => ⟨blocked41111,blocked41112,blocked41113⟩

private lemma row4112 : certified 16965592426705 16938147846144 [] := fun _ => ⟨blocked41121,blocked41122,blocked41123⟩

private lemma row411 : certified 6039726745 5916223488 [53] := branch (takeCase row4111 (takeCase row4112 (capEnd (by decide))))

private lemma row4121 : certified 9923271042035 9913741746048 [] := fun _ => ⟨blocked41211,blocked41212,blocked41213⟩

private lemma row412 : certified 187231529095 183587810112 [53] := branch (takeCase row4121 (capEnd (by decide)))

private lemma row413 : certified 5804177401945 5691406995456 [53] := branch (capEnd (by decide))

private lemma row41 : certified 194829895 184881984 [31, 53] := branch (takeCase row411 (takeCase row412 (takeCase row413 (capEnd (by decide)))))

private lemma row4211 : certified 7362426902155 7361261074944 [] := fun _ => ⟨blocked42111,blocked42112,blocked42113⟩

private lemma row421 : certified 138913715135 136319649536 [53] := branch (takeCase row4211 (capEnd (by decide)))

private lemma row422 : certified 4306325169185 4230169124664 [53] := branch (capEnd (by decide))

private lemma row42 : certified 4481087585 4259989048 [31, 53] := branch (takeCase row421 (takeCase row422 (capEnd (by decide))))

private lemma row431 : certified 3195015448105 3135598448640 [53] := branch (capEnd (by decide))

private lemma row43 : certified 103065014455 97987451520 [31, 53] := branch (takeCase row431 (capEnd (by decide)))

private lemma row44 : certified 2370495332465 2253719088376 [31, 53] := branch (capEnd (by decide))

private lemma row4 : certified 8470865 7703416 [23, 31, 53] := branch (takeCase row41 (takeCase row42 (takeCase row43 (takeCase row44 (capEnd (by decide))))))

private lemma row5111 : certified 6082004832215 6070047621120 [] := fun _ => ⟨blocked51111,blocked51112,blocked51113⟩

private lemma row511 : certified 114754808155 112408289280 [53] := branch (takeCase row5111 (capEnd (by decide)))

private lemma row512 : certified 3557399052805 3488169726720 [53] := branch (capEnd (by decide))

private lemma row51 : certified 3701768005 3512759040 [31, 53] := branch (takeCase row511 (takeCase row512 (capEnd (by decide))))

private lemma row521 : certified 2639360587565 2590074332160 [53] := branch (capEnd (by decide))

private lemma row52 : certified 85140664115 80939822880 [31, 53] := branch (takeCase row521 (capEnd (by decide)))

private lemma row53 : certified 1958235274645 1861762291200 [31, 53] := branch (capEnd (by decide))

private lemma row5 : certified 160946435 146364960 [23, 31, 53] := branch (takeCase row51 (takeCase row52 (takeCase row53 (capEnd (by decide)))))

private lemma row611 : certified 2180341354945 2135757539328 [53] := branch (capEnd (by decide))

private lemma row61 : certified 70333592095 66742423104 [31, 53] := branch (takeCase row611 (capEnd (by decide)))

private lemma row62 : certified 1617672618185 1537856665688 [31, 53] := branch (capEnd (by decide))

private lemma row6 : certified 3057982265 2780934296 [23, 31, 53] := branch (takeCase row61 (takeCase row62 (capEnd (by decide))))

private lemma row71 : certified 1336338249805 1268106040320 [31, 53] := branch (capEnd (by decide))

private lemma row7 : certified 58101663035 52837751680 [23, 31, 53] := branch (takeCase row71 (capEnd (by decide)))

private lemma row8 : certified 1103931597665 1003917281976 [23, 31, 53] := branch (capEnd (by decide))

private lemma row : certified 65 56 [19, 23, 31, 53] := branch (takeCase row1 (takeCase row2 (takeCase row3 (takeCase row4 (takeCase row5 (takeCase row6 (takeCase row7 (takeCase row8 (capEnd (by decide))))))))))

private def coinsJ : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 53, 57, 65, 69, 93, 95, 115, 155, 159, 195, 247, 265, 285, 299, 345, 403, 437, 465, 589, 689, 713, 741, 795, 897, 1007, 1209, 1219, 1235, 1311, 1495, 1643, 1767, 2015, 2067, 2139, 2185, 2945, 3021, 3445, 3565, 3657, 3705, 4485, 4929, 5035, 5681, 6045, 6095, 6555, 7657, 8215, 8835, 9269, 10335, 10695, 13091, 13547, 15105, 15847, 17043, 18285, 21359, 22971, 23161, 24645, 27807, 28405, 31217, 37789, 38285, 39273, 40641, 46345, 47541, 64077, 65455, 67735, 69483, 79235, 85215, 93651, 106795, 113367, 114855, 115805, 139035, 156085, 176111, 188945, 196365, 203205, 237705, 301093, 320385, 347415, 405821, 468255, 491257, 528333, 566835, 717991, 880555, 903279, 1217463, 1473771, 1505465, 2029105, 2153973, 2456285, 2641665, 3589955, 4516395, 6087315, 7368855, 9333883, 10769865, 28001649, 46669415]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certJ : testChain 140008245 31 31 96000000 0 0 coinsJ := by decide

set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 269 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (e f g h a b c : ℕ) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 195*19^e*23^f*31^g*53^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 65*19^e*23^f*31^g*53^h
  let D := 56*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 53 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 140008245 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 65 (Nat.le_self_pow he.ne' 19))
      (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 53))
  have ml : 269^3 ≤ m := by
    change 269*(269*269) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 269 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 269 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 5 := by
    by_contra! h
    have low : 269^6 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 269) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 140008245*269^6).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 269 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 269) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd l d; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      (((((sm (i:=65) (by decide) (by decide)).mul_left ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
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
      rw [show 3*N = 195*19^e*23^f*31^g*53^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (195*19^e*23^f*31^g) (53^h) by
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
          sigSum (by norm_num : Nat.Prime 31),sigSum (by norm_num : Nat.Prime 53)]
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
    have lim : 3*N*269^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    obtain ⟨x,y,z⟩ := cert lim
    exact disallow P Q R hp hq hr ha hb hc sum top eq x y z
  let M := 19^(e-1)*23^(f-1)*31^(g-1)*53^(h-1)*m
  have en : 3*N*m = 140008245*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [em,en] at hw hd
  rw [en] at mult top ne
  have small : M < 3000000*3000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have le : r ≤ 3000000*p := by
    have lc : 269*(269*r) ≤ m := Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _))
      (Nat.mul_le_mul ((show 269 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) (Nat.le_self_pow hc.ne' _))
    clear * - lc hp dm small; omega
  have pw : p ≤ 3000000 := by
    have lc : p*(p*269) ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _)
      (Nat.mul_le_mul ((show p ≤ q by omega).trans (Nat.le_self_pow hb.ne' _))
        ((show 269 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
    by_contra! h
    have v := (Nat.mul_le_mul h (Nat.mul_le_mul_right 269 h)).trans lc
    clear * - v dm small; omega
  have bound : bounded (3000000*p) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (28001649*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 140008245*M = 28001649*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsJ certJ start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo h
  have oddN : Odd (28001649*M) := (show Odd 28001649 by decide).mul
    ((((((show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 53 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false)] 349 3 (10 ^ 21) := by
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
  have en : n = 195*19^e3*23^e4*31^e5*53^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R (by omega) hq hr e3 e4 e5 e6 a b c he3 he4 he5 he6 ha hb hc top hw hd


private lemma case269 :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (269, 1, false)] 271 2 (10 ^ 21) := by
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
  obtain ⟨⟨q,b⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨r,c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hq,_,Q,_,hb,hr,_,R,_,hc,_⟩
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  intro n top hw hd
  have en : n = 195*19^e3*23^e4*31^e5*53^e6*269^e7*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ 269 q r (by norm_num) Q R (by decide) hq hr e3 e4 e5 e6 e7 b c he3 he4 he5 he6 he7 hb hc top hw hd



theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := ⟨case269,caseJ⟩
