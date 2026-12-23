import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
/-
Erdős 470, Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum argument.
We grow the interval using the first one or two remaining prime factors.
Excess 30 forces a short arithmetic progression once the smallest free
prime and the exponents in the prefix have been fixed. For the remaining
two prime powers, a large exponent sum gives a lower bound on the excess.
For smaller exponents we use polynomial congruences.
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

private def geomSum (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomSum x e + x^(e+1)

private lemma geomEq (x e : ℕ) : x*geomSum x e+1 = geomSum x e+x*x^e := by
  induction e with
  | zero => simp [geomSum,add_comm]
  | succ e ih =>
    rw [geomSum,pow_succ]
    nlinarith only [ih]

private lemma geomBig (x e : ℕ) : x^e ≤ geomSum x e := by
  cases e with
  | zero => simp [geomSum]
  | succ e => rw [geomSum]; omega

private lemma sigSum {x : ℕ} (X : x.Prime) (e : ℕ) : sig (x^e) = geomSum x e := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow (f:=fun i => i) X]
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [Finset.sum_range_succ,ih,geomSum]

private lemma geomRate {x u : ℕ} (h : u+1 ≤ x) (e : ℕ) :
    u*geomSum x e ≤ (u+1)*x^e := by
  have aux := Nat.mul_le_mul_left (x-(u+1)) (geomBig x e)
  have t := Nat.sub_add_cancel h
  nlinarith only [geomEq x e,aux,congrArg (fun i => i*geomSum x e) t,congrArg (fun i => i*x^e) t]

private lemma sig2 {p : ℕ} (P : p.Prime) : sig (p^2) = 1+p+p^2 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=2) (f := fun i => i) P)

private lemma sig3 {p : ℕ} (P : p.Prime) : sig (p^3) = 1+p+p^2+p^3 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=3) (f := fun i => i) P)


private def lowAd (m j : ℕ) : Prop :=
  (∃ x : ℕ, x^2 + m = x*j) ∨ (∃ x : ℕ, (x+1)*(x^3+m) = x^2*j) ∨
  (∃ x : ℕ, (x^4+m)*(1+x+x^2) = x^3*j) ∨ (∃ x : ℕ, x^2 = m)

private def rules (m j a b : ℕ) : Prop :=
  0 < a%100 ∧ 0 < a/100 ∧ 0 < b%100 ∧ 0 < b/100 ∧
  (∀ x : Fin (a%100), (x.val^2+m)%(a%100) ≠ (x.val*j)%(a%100)) ∧
  (∀ x : Fin (a/100), ((x.val+1)*(x.val^3+m))%(a/100) ≠ (x.val^2*j)%(a/100)) ∧
  (∀ x : Fin (b%100), ((x.val^4+m)*(1+x.val+x.val^2))%(b%100) ≠ (x.val^3*j)%(b%100)) ∧
  (∀ x : Fin (b/100), (x.val^2)%(b/100) ≠ m%(b/100))

private lemma noRoot {m j a b : ℕ} (ad : lowAd m j) (rules' : rules m j a b) : False := by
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
    ∃ j, sig (p^b*q^c) = 1 + p^b*q^c + j ∧ lowAd (p^b*q^c) j := by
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

private def admissible (m j : ℕ) := lowAd m j ∨ m^4 ≤ j^5

private lemma profile {p q b c : ℕ} (P : p.Prime) (Q : q.Prime) (pq : p < q)
    (bp : 0 < b) (cp : 0 < c) :
    ∃ j, sig (p^b*q^c) = 1 + p^b*q^c + j ∧ admissible (p^b*q^c) j := by
  by_cases lim : b+c ≤ 4
  · obtain ⟨j,eq,h⟩ := profileJ P Q pq bp cp lim
    exact ⟨j,eq,.inl h⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  let m := p^u*q^c
  have big : p^4 ≤ m := by
    have pl := Nat.pow_le_pow_right P.pos (by omega : 4 ≤ u+c)
    rw [pow_add] at pl
    exact pl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pq.le _))
  have hi : 1 < m := lt_of_lt_of_le Q.one_lt ((Nat.le_self_pow cp.ne' _).trans (Nat.le_mul_of_pos_left _ (pow_pos P.pos _)))
  have lt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right P.one_lt (show 0 < m by omega)
  have inc : ({1,m,p*m} : Finset ℕ) ⊆ (p*m).divisors := by
    intro z hz
    have ne : p*m ≠ 0 := by omega
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,ne⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,ne⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,ne⟩
  have bound : 1+(m+p*m) ≤ sig (p*m) := by
    have v := Finset.sum_le_sum_of_subset (f:=fun i : ℕ => i) inc
    simpa [sig,Finset.sum_insert,ne_of_lt hi,ne_of_lt lt,ne_of_lt (hi.trans lt)] using v
  have e : p^(u+1)*q^c=p*m := by unfold m;ring
  rw [e]
  refine ⟨sig (p*m)-(1+p*m),by omega,Or.inr ?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ big).trans (by rw [←pow_succ'];exact Nat.pow_le_pow_left (by omega) _)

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
    decide ((1 < x ∧ x < p ∧ x ∣ n) ∨ (A*n+5 < M*(1+n)) ∨ (rules n ((A*n+5)/M-(1+n)) x y ∧ ((A*n+5)/M-(1+n))^5 < n^4)) &&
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
      rcases of_decide_eq_true cmp with ⟨l,u,d⟩|bad|t
      · exact rg x l u d
      · exact bad.not_ge (eq.symm ▸ Nat.mul_le_mul_left M (show 1+m ≤ 1+m+j by omega))
      · rw [eq,Nat.mul_div_cancel_left _ pos,Nat.add_sub_cancel_left] at t
        exact noRoot (ad.resolve_right t.2.not_ge) t.1
    | succ k =>
      apply ih (n+period M) nxt k
      rw [hk,mul_add,mul_one]
      omega

private abbrev geom := geomSum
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
    75 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 75 n)
    (cap : 10^21 ≤ 3*(N*(75+2*n)^a)*(75+2*n)^2 ∨
      D*(75+2*n)^3 ≤ N*(74+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 75+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (74+2*n) (by omega)
      rw [show 74+2*n+1 = 75+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (74+2*n)^3*z) eq
      have pos : 0 < (74+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-37) (by omega)
  rw [show 75+2*(k-37)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (sum : a+b+c ≤ 7)
    (top : 3*N*(p^a*(q^b*r^c)) < 10^21)
    (eq : 6*D*(sig (p^a)*sig (q^b*r^c)) = 2*(3*N*(p^a*(q^b*r^c)))+30)
    (safe : ∀ a, 1≤a → a≤5 → barrier N D a) : False := by
  have s := safe a ha (by omega)
  obtain ⟨j,hj,ad⟩ := profile Q R (by omega) hb hc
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
  rw [sigSum P,hj] at eq
  refine s p (q^b*r^c) j hp P pm ?_ ?_ ?_ rg ad
  · intro u h
    rw [← hj,sig_mul (((Nat.coprime_primes Q R).mpr (show q ≠ r by omega)).pow_left b |>.pow_right c),
      sigSum Q,sigSum R]
    have val := Nat.mul_le_mul (geomRate h a) (Nat.mul_le_mul
      (geomRate (show u+1 ≤ q by omega) b) (geomRate (show u+1 ≤ r by omega) c))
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

private lemma abundantPrefix {N D a : ℕ} (hi : N+5 < D) : barrier N D a := by
  intro p m j hp _ _ _ _ eq _ _
  have good : p^a ≤ geom p a := geomBig p a
  have pos : 0 < geom p a := (pow_pos (by omega : 0 < p) a).trans_le good
  have gt := Nat.mul_le_mul (Nat.mul_le_mul (show N ≤ D by omega) good) (show m ≤ m+j by omega)
  rw [show 1+m+j=1+(m+j) by omega,mul_add,mul_one] at eq
  have f := Nat.mul_le_mul_left D (show 1≤geom p a from pos)
  rw [mul_one] at f
  omega
private def certified (N D : ℕ) : List ℕ → Prop
  | [] => 3*N*75^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*75^3) : certified N D xs := by
  induction xs generalizing N D with
  | nil =>
    intro h
    simp only [List.prod_nil, mul_one] at size
    exact False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    rw [List.prod_cons,← mul_assoc, mul_assoc 3 N x] at size
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : e ≠ 0) x)))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*75^3) :
    above N D x k xs := by
  intro e h hx
  apply vacant
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h)))))

private lemma takeCase {N D x k : ℕ} {xs : List ℕ}
    (here : certified (N*x^k) (D*geomSum x k) xs) (rest : above N D x (k+1) xs) :
    above N D x k xs := by
  intro e he hx
  rcases he.eq_or_lt with rfl|lt
  · exact here
  · exact rest _ lt hx

private lemma branch {N D x : ℕ} {xs : List ℕ}
    (h : above N D x 1 xs) : certified N D (x::xs) := h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_75 : safe 64280515 63651840 1 75 48 :=
  scan_sound 64280515 63651840 1 75 [(3,[]),(7,[]),(906726713,[(3,405),(3,405),(43,0),(11,0),(3,405),(3,405),(3,405),(3,405),(3,405),(31,0),(13,0),(3,405),(3,405),(3,405),(11,0),(19,0),(29,0),(3,405),(71,0),(3,405),(17,0),(3,405),(3,405),(13,0),(3,405),(11,0),(3,405),(3,405),(3,405),(3,405),(3,405),(3,405),(3,405),(23,0),(19,0),(3,405),(11,0),(17,0),(3,405),(3,405),(31,0),(3,405),(3,405),(3,405),(3,405),(29,0),(3,405),(11,0),(3,405),(13,0),(3,405),(53,0),(3,405),(19,0),(17,0),(3,405),(23,0),(3,405),(11,0),(3,405),(3,405),(3,405),(13,0),(3,405),(3,405)]),(3,[]),(292463149,[(5,305),(5,0),(31,0),(7,308),(13,0),(5,305),(5,0),(5,305),(7,308),(7,305),(11,0),(5,0),(19,0),(7,308),(7,305),(5,305),(5,0),(13,0),(17,0),(7,305),(5,305),(5,0),(61,0),(7,308),(7,305),(5,305),(5,0),(5,305),(7,308),(7,305),(13,0),(5,0),(11,0),(31,0),(7,305),(17,0),(5,0),(5,305),(7,308),(29,0),(5,305),(5,0),(5,305),(11,0),(23,0),(43,0),(5,0),(5,305),(7,308),(47,0),(19,0),(5,0),(17,0),(7,308),(11,0),(5,305),(5,0),(41,0)]),(5,[]),(3,[]),(208379503,[(4,304),(4,304),(73,0),(4,304),(23,0),(11,0),(43,0),(19,0),(4,304),(17,0),(4,304),(4,304),(83,0),(4,304),(4,304),(31,0),(11,0),(4,304),(13,0),(4,304),(4,304),(4,304),(4,304),(4,304),(4,304),(4,304),(17,0),(11,0),(4,304),(4,304),(4,304),(13,0),(59,0),(29,0),(4,304),(4,304),(4,304),(4,304),(11,0),(4,304),(47,0),(4,304),(4,304),(17,0),(13,0),(19,0),(31,0),(4,304),(4,304),(11,0),(23,0)]),(7,[]),(3,[]),(5,[]),(329258999,[(5,0),(3,1704),(3,504),(11,0),(3,1304),(5,0),(3,1304),(13,0),(67,0),(23,0),(5,0),(3,1104),(29,0),(3,504),(11,0),(5,0),(41,0),(3,504),(19,0),(3,1304),(5,0),(3,1104),(3,504),(3,504),(31,0),(5,0),(3,2304),(3,504),(3,504),(3,1304),(5,0),(17,0),(23,0),(13,0),(3,1304),(5,0),(11,0),(19,0),(3,504),(3,1704),(5,0),(29,0),(3,504)]),(3,[]),(323529547,[(4,304),(5,0),(4,304),(4,304),(13,0),(4,304),(5,0),(53,0),(4,304),(4,304),(11,0),(5,0),(79,0),(4,304),(4,304),(47,0),(5,0),(13,0),(4,304),(4,304),(4,304),(5,0),(4,304),(19,0),(4,304),(67,0),(5,0),(23,0),(4,304),(4,304),(13,0),(5,0),(11,0),(43,0),(4,304),(4,304),(5,0),(4,304),(4,304)]),(65,[]),(3,[]),(1079203717,[(1705,307),(202,302),(5,0),(202,302),(13,0),(11,0),(404,304),(5,0),(303,303),(17,0),(303,303),(202,302),(5,0),(202,302),(303,303),(19,0),(11,0),(5,0),(404,304),(47,0),(303,303),(202,302),(5,0),(29,0),(101,0),(71,0),(17,0),(5,0),(303,303),(202,302),(13,0),(202,302),(5,0),(103,0),(19,0),(202,302)]),(243723923,[(202,502),(309,503),(202,502),(703,504),(202,502),(97,0),(202,502),(47,0),(202,502),(403,505),(13,0),(504,504),(17,0),(305,503),(19,0),(903,504),(202,502),(405,513),(202,502),(304,503),(41,0),(23,0),(202,502),(13,0),(202,502),(305,503),(43,0),(1903,504),(202,502),(17,0),(202,502),(304,503),(202,502),(19,0)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(214392809,[(5,0),(404,404),(13,0),(103,0),(11,0),(5,0),(202,402),(17,0),(59,0),(304,403),(5,0),(703,407),(19,0),(23,0),(67,0),(5,0),(202,402),(109,0),(202,402),(505,407),(5,0),(304,403),(202,402),(703,407),(17,0)]),(3,[]),(510654301,[(5,0),(43,0),(404,304),(202,302),(19,0),(5,0),(13,0),(202,302),(23,0),(202,302),(5,0),(202,302),(303,303),(202,302),(79,0),(5,0),(31,0),(17,0),(303,303),(13,0),(5,0),(202,302),(303,303)]),(7,[]),(3,[]),(115,[]),(1290146213,[(17,0),(202,402),(11,0),(47,0),(23,0),(83,0),(13,0),(202,402),(101,0),(202,402),(307,403),(202,402),(403,404),(11,0),(705,405),(19,0),(31,0),(17,0),(703,407),(13,0),(404,404)]),(3,[]),(11,[]),(5,[]),(3,[]),(867785083,[(303,303),(59,0),(303,303),(101,0),(13,0),(202,302),(67,0),(19,0),(303,303),(202,302),(11,0),(113,0),(303,303),(202,302),(303,303),(29,0),(23,0),(13,0)]),(95,[]),(3,[]),(5,[]),(1374945731,[(31,0),(11,0),(17,0),(5,0),(43,0),(202,502),(405,508),(13,0),(5,0),(23,0),(403,509),(202,502),(11,0),(5,0),(307,803),(202,502),(903,504)]),(3,[]),(7,[]),(682817405,[(705,409),(67,0),(304,403),(202,402),(5,0),(202,402),(404,404),(11,0),(305,403),(5,0),(13,0),(202,402),(707,407),(202,402),(5,0)]),(3,[]),(824105617,[(202,302),(303,303),(5,0),(73,0),(202,302),(303,303),(202,302),(5,0),(103,0),(11,0),(19,0),(303,303),(5,0),(303,303)]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_171 : safe 64280515 63651840 1 171 48 :=
  scan_sound 64280515 63651840 1 171 [(3,[]),(1198186195,[(202,302),(1304,304),(19,0),(303,303),(5,0),(303,303),(202,302),(411,307),(11,0),(5,0),(167,0),(73,0),(202,302),(17,0)]),(5,[]),(3,[]),(775685773,[(137,0),(11,0),(202,302),(13,0),(202,302),(404,304),(67,0),(89,0),(17,0),(303,303),(202,302),(71,0)]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2147420713,[(59,0),(11,0),(5,0),(43,0),(202,302),(507,316),(202,302),(5,0),(139,0),(13,0),(23,0)]),(63771479,[(202,502),(5,0),(202,502),(131,0),(202,702),(305,503),(5,0),(11,0),(202,702),(407,707)]),(3,[]),(2258820523,[(137,0),(5,0),(23,0),(29,0),(202,302),(19,0),(5,0),(13,0),(17,0),(704,304),(202,302)]),(1158323633,[(17,0),(43,0),(202,402),(11,0),(13,0),(404,404),(202,402),(308,403),(202,402),(79,0)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(746857133,[(202,402),(403,404),(5,0),(507,405),(202,402),(304,403),(43,0),(5,0),(202,402)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(2650360649,[(202,402),(5,0),(11,0),(137,0),(202,402),(404,404),(5,0),(31,0),(13,0)]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1232918233,[(303,303),(202,302),(61,0),(202,302),(53,0),(202,302),(303,303)]),(1482681863,[(409,507),(202,1102),(5,0),(73,0),(403,509),(41,0),(504,1104)]),(3,[]),(5,[]),(13,[]),(3,[]),(3202514965,[(404,304),(202,302),(303,303),(202,302),(5,0),(41,0),(705,307)]),(11,[]),(3,[]),(720371095,[(202,302),(303,303),(19,0),(61,0),(5,0),(417,307)]),(7,[]),(3,[]),(2982624241,[(808,307),(202,302),(5,0),(202,302),(303,303),(101,0)]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_267 : safe 64280515 63651840 1 267 20 :=
  scan_sound 64280515 63651840 1 267 [(3,[]),(3225033523,[(13,0),(17,0),(202,302),(71,0),(202,302),(504,304)]),(110994425,[(202,402),(305,403),(31,0),(13,0),(5,0)]),(3,[]),(5,[]),(193704443,[(127,0),(5,0),(29,0),(19,0),(47,0)]),(3,[]),(3412953391,[(5,0),(303,303),(97,0),(11,0),(202,302),(5,0)]),(2678631989,[(202,402),(5,0),(13,0),(307,403),(17,0)]),(3,[]),(7,[]),(17,[]),(3,[]),(3464259595,[(11,0),(23,0),(303,303),(202,302),(5,0)]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_75 : safe 64280515 63651840 2 75 48 :=
  scan_sound 64280515 63651840 2 75 [(3,[]),(7,[]),(30313459703,[]),(3,[]),(95,[]),(5,[]),(3,[]),(5923535879,[]),(7,[]),(3,[]),(5,[]),(74032846679,[]),(3,[]),(10153970159,[]),(114814999175,[]),(3,[]),(65,[]),(39761627903,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(166845590423,[]),(3,[]),(106021528223,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(134699602727,[]),(3,[]),(5,[]),(30727622111,[]),(3,[]),(7,[]),(95,[]),(3,[]),(217435732487,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_171 : safe 64280515 63651840 2 171 48 :=
  scan_sound 64280515 63651840 2 171 [(3,[]),(109827689855,[]),(5,[]),(3,[]),(83815742399,[]),(202308877583,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(315781857815,[]),(3,[]),(95,[]),(107924284871,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(263645589719,[]),(3,[]),(365,[]),(430183614191,[]),(3,[]),(467321841191,[]),(5,[]),(3,[]),(95,[]),(511568911991,[]),(3,[]),(5,[]),(13,[]),(3,[]),(126467003951,[]),(11,[]),(3,[]),(304798623383,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_267 : safe 64280515 63651840 2 267 20 :=
  scan_sound 64280515 63651840 2 267 [(3,[]),(65,[]),(228203248247,[]),(3,[]),(5,[]),(95,[]),(3,[]),(6249708935,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(669015602543,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_75 : safe 64280515 63651840 3 75 48 :=
  scan_sound 64280515 63651840 3 75 [(3,[]),(7,[]),(3778054833113,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3445002261343,[]),(7,[]),(3,[]),(5,[]),(67976024759,[]),(3,[]),(13063622769091,[]),(65,[]),(3,[]),(13288248365869,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(5602266188009,[]),(3,[]),(19799316988597,[]),(7,[]),(3,[]),(115,[]),(19628948160653,[]),(3,[]),(11,[]),(5,[]),(3,[]),(33439680944083,[]),(1235,[]),(3,[]),(5,[]),(47003518216619,[]),(3,[]),(7,[]),(13259749053461,[]),(3,[]),(55788622301089,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_171 : safe 64280515 63651840 3 171 48 :=
  scan_sound 64280515 63651840 3 171 [(3,[]),(365,[]),(5,[]),(3,[]),(34016247727813,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5746205095849,[]),(29539510051031,[]),(3,[]),(41152891427299,[]),(19601456165633,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(36302013005861,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(4773902726921,[]),(3,[]),(95,[]),(1495,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(41442548798951,[]),(3,[]),(5,[]),(13,[]),(3,[]),(4022697197917,[]),(11,[]),(3,[]),(73242240077719,[]),(7,[]),(3,[]),(157259136162241,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_267 : safe 64280515 63651840 3 267 20 :=
  scan_sound 64280515 63651840 3 267 [(3,[]),(239663493115003,[]),(28544928686105,[]),(3,[]),(5,[]),(196263384919379,[]),(3,[]),(65,[]),(133744756762301,[]),(3,[]),(7,[]),(17,[]),(3,[]),(36074979363331,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_75 : safe 64280515 63651840 4 75 29 :=
  scan_sound 64280515 63651840 4 75 [(3,[]),(7,[]),(279953169942359,[]),(3,[]),(455925984516647,[]),(5,[]),(3,[]),(744102787447415,[]),(7,[]),(3,[]),(5,[]),(155,[]),(3,[]),(155,[]),(187581689792375,[]),(3,[]),(942742429401287,[]),(155,[]),(3,[]),(688842225930839,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1803800281678487,[]),(3,[]),(3646187908586087,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 64280515 63651840 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=116) (join z_1_1_1_1_1_1_75 (join z_1_1_1_1_1_1_171 z_1_1_1_1_1_1_267)) (by decide)
  · exact block (n:=116) (join z_1_1_1_1_1_2_75 (join z_1_1_1_1_1_2_171 z_1_1_1_1_1_2_267)) (by decide)
  · exact block (n:=116) (join z_1_1_1_1_1_3_75 (join z_1_1_1_1_1_3_171 z_1_1_1_1_1_3_267)) (by decide)
  · exact block (n:=29) z_1_1_1_1_1_4_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_75 : safe 4692477595 4647444480 1 75 48 :=
  scan_sound 4692477595 4647444480 1 75 [(3,[]),(7,[]),(50313823601,[]),(3,[]),(66568428229,[]),(5,[]),(3,[]),(8316524791,[]),(7,[]),(3,[]),(5,[]),(29325088319,[]),(3,[]),(23010096883,[]),(65,[]),(3,[]),(70713431389,[]),(82684604411,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(44529984161,[]),(3,[]),(71296198261,[]),(7,[]),(3,[]),(115,[]),(108839272061,[]),(3,[]),(11,[]),(5,[]),(3,[]),(111827620771,[]),(95,[]),(3,[]),(5,[]),(60981103019,[]),(3,[]),(7,[]),(143040472469,[]),(3,[]),(21396723721,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_171 : safe 4692477595 4647444480 1 171 48 :=
  scan_sound 4692477595 4647444480 1 171 [(3,[]),(147344514619,[]),(5,[]),(3,[]),(38718250021,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(69163317985,[]),(9672079007,[]),(3,[]),(19383948883,[]),(62011015721,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(83206084421,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(76711260929,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(155704246801,[]),(162465094607,[]),(3,[]),(5,[]),(13,[]),(3,[]),(98534414701,[]),(11,[]),(3,[]),(16681324255,[]),(7,[]),(3,[]),(115286027881,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_267 : safe 4692477595 4647444480 1 267 23 :=
  scan_sound 4692477595 4647444480 1 267 [(3,[]),(114704873371,[]),(136385586737,[]),(3,[]),(5,[]),(16470140963,[]),(3,[]),(59455270327,[]),(101949232781,[]),(3,[]),(7,[]),(17,[]),(3,[]),(42040561075,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(240105814181,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_75 : safe 4692477595 4647444480 2 75 48 :=
  scan_sound 4692477595 4647444480 2 75 [(3,[]),(7,[]),(1221879402047,[]),(3,[]),(95,[]),(5,[]),(3,[]),(4778668964303,[]),(7,[]),(3,[]),(5,[]),(6180905196191,[]),(3,[]),(7167351048311,[]),(2573386630223,[]),(3,[]),(65,[]),(435972563207,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(12357063838943,[]),(3,[]),(4871974263719,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(5076780636143,[]),(3,[]),(5,[]),(11474822270183,[]),(3,[]),(7,[]),(95,[]),(3,[]),(12688608872399,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_171 : safe 4692477595 4647444480 2 171 48 :=
  scan_sound 4692477595 4647444480 2 171 [(3,[]),(22666739306375,[]),(5,[]),(3,[]),(13929448623047,[]),(25153406567063,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(4405827481439,[]),(3,[]),(95,[]),(35335985681807,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(6231437486111,[]),(3,[]),(365,[]),(41249153752439,[]),(3,[]),(32371123303151,[]),(5,[]),(3,[]),(95,[]),(36166774671551,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21821307187895,[]),(11,[]),(3,[]),(30628333457375,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_267 : safe 4692477595 4647444480 2 267 23 :=
  scan_sound 4692477595 4647444480 2 267 [(3,[]),(65,[]),(14748864783551,[]),(3,[]),(5,[]),(95,[]),(3,[]),(6986002042703,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(41668597741559,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(52020551601863,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_75 : safe 4692477595 4647444480 3 75 37 :=
  scan_sound 4692477595 4647444480 3 75 [(3,[]),(7,[]),(403432908113681,[]),(3,[]),(65,[]),(5,[]),(3,[]),(364078264616551,[]),(7,[]),(3,[]),(5,[]),(266380208388863,[]),(3,[]),(134807235477931,[]),(65,[]),(3,[]),(48443682112453,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1152245465678753,[]),(3,[]),(493478721390349,[]),(7,[]),(3,[]),(115,[]),(2350880376538661,[]),(3,[]),(11,[]),(5,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 4692477595 4647444480 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=119) (join z_1_1_1_1_2_1_75 (join z_1_1_1_1_2_1_171 z_1_1_1_1_2_1_267)) (by decide)
  · exact block (n:=119) (join z_1_1_1_1_2_2_75 (join z_1_1_1_1_2_2_171 z_1_1_1_1_2_2_267)) (by decide)
  · exact block (n:=37) z_1_1_1_1_2_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 880555 860160 [73] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3183741608879 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_75 : safe 1992695965 1975196160 1 75 48 :=
  scan_sound 1992695965 1975196160 1 75 [(3,[]),(7,[]),(9216673703,[]),(3,[]),(17149232179,[]),(5,[]),(3,[]),(11732006833,[]),(7,[]),(3,[]),(5,[]),(9998775593,[]),(3,[]),(1795870549,[]),(65,[]),(3,[]),(6834369499,[]),(736264973,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(10063085303,[]),(3,[]),(16004069635,[]),(7,[]),(3,[]),(115,[]),(30532132283,[]),(3,[]),(11,[]),(5,[]),(3,[]),(29437453093,[]),(95,[]),(3,[]),(5,[]),(2242292189,[]),(3,[]),(7,[]),(15789819107,[]),(3,[]),(45879316303,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_171 : safe 1992695965 1975196160 1 171 48 :=
  scan_sound 1992695965 1975196160 1 171 [(3,[]),(44932062925,[]),(5,[]),(3,[]),(54694509523,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(23634414775,[]),(10580402633,[]),(3,[]),(37244282101,[]),(50825373743,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(32200661939,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(87927498647,[(202,702)]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(84500630023,[]),(58103799065,[]),(3,[]),(5,[]),(13,[]),(3,[]),(3026774347,[]),(11,[]),(3,[]),(23504298889,[]),(7,[]),(3,[]),(98779562479,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_267 : safe 1992695965 1975196160 1 267 37 :=
  scan_sound 1992695965 1975196160 1 267 [(3,[]),(7317994093,[]),(13951957223,[]),(3,[]),(5,[]),(76473821861,[]),(3,[]),(85122029809,[]),(50826266411,[]),(3,[]),(7,[]),(17,[]),(3,[]),(5027853973,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(113554029395,[]),(3,[]),(65,[]),(118364294609,[]),(3,[]),(104256899389,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_75 : safe 1992695965 1975196160 2 75 48 :=
  scan_sound 1992695965 1975196160 2 75 [(3,[]),(7,[]),(1952180529449,[]),(3,[]),(95,[]),(5,[]),(3,[]),(2248340037401,[]),(7,[]),(3,[]),(5,[]),(91450811849,[]),(3,[]),(3573538762289,[]),(1634632207001,[]),(3,[]),(65,[]),(4271631206177,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4337513577353,[]),(3,[]),(1137883405697,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(5640390930425,[]),(3,[]),(5,[]),(3678559222337,[]),(3,[]),(7,[]),(95,[]),(3,[]),(2509045882649,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_171 : safe 1992695965 1975196160 2 171 48 :=
  scan_sound 1992695965 1975196160 2 171 [(3,[]),(9643978005665,[]),(5,[]),(3,[]),(360788786273,[]),(8908130788625,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(6154432421129,[]),(3,[]),(95,[]),(426907700057,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(9723594113609,[]),(3,[]),(365,[]),(10665160432433,[]),(3,[]),(1713935372537,[]),(5,[]),(3,[]),(95,[]),(18836552569001,[]),(3,[]),(5,[]),(13,[]),(3,[]),(14539689105905,[]),(11,[]),(3,[]),(4369094707337,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_267 : safe 1992695965 1975196160 2 267 37 :=
  scan_sound 1992695965 1975196160 2 267 [(3,[]),(65,[]),(15565587008681,[]),(3,[]),(5,[]),(95,[]),(3,[]),(29466706613657,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(4351730240177,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(12323163207521,[]),(3,[]),(95,[]),(30645980747609,[]),(3,[]),(7997124259841,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(24391217708009,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_75 : safe 1992695965 1975196160 3 75 48 :=
  scan_sound 1992695965 1975196160 3 75 [(3,[]),(7,[]),(127775268265223,[]),(3,[]),(65,[]),(5,[]),(3,[]),(248177669145793,[]),(7,[]),(3,[]),(5,[]),(157351918959209,[]),(3,[]),(233771032711645,[]),(65,[]),(3,[]),(226058754274099,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(45965100758519,[]),(3,[]),(539105566110379,[]),(7,[]),(3,[]),(115,[]),(411339008649683,[]),(3,[]),(11,[]),(5,[]),(3,[]),(478033075577293,[]),(1235,[]),(3,[]),(5,[]),(1443212728188149,[]),(3,[]),(7,[]),(185577798968651,[]),(3,[]),(1563060264902719,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_171 : safe 1992695965 1975196160 3 171 3 :=
  scan_sound 1992695965 1975196160 3 171 [(3,[]),(365,[]),(5,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 1992695965 1975196160 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=133) (join z_1_1_1_2_1_1_75 (join z_1_1_1_2_1_1_171 z_1_1_1_2_1_1_267)) (by decide)
  · exact block (n:=133) (join z_1_1_1_2_1_2_75 (join z_1_1_1_2_1_2_171 z_1_1_1_2_1_2_267)) (by decide)
  · exact block (n:=51) (join z_1_1_1_2_1_3_75 z_1_1_1_2_1_3_171) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 27297205 26691840 [73] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 8792893505 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2010105535601 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [73] := branch (takeCase (fun _ _ _ _ => wide 269370254537 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8309997536129 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [73] := branch (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 73] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_75 : safe 1478451845 1466644480 1 75 48 :=
  scan_sound 1478451845 1466644480 1 75 [(3,[]),(7,[]),(395,[]),(3,[]),(2554361435,[]),(5,[]),(3,[]),(7207252841,[]),(7,[]),(3,[]),(5,[]),(12727386913,[]),(3,[]),(20291328749,[]),(65,[]),(3,[]),(19614051011,[]),(7364921061,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(26650845183,[]),(3,[]),(7556642987,[]),(7,[]),(3,[]),(115,[]),(7020434851,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1411087421,[]),(95,[]),(3,[]),(5,[]),(16282143541,[]),(3,[]),(7,[]),(10003377547,[]),(3,[]),(26056702871,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_171 : safe 1478451845 1466644480 1 171 48 :=
  scan_sound 1478451845 1466644480 1 171 [(3,[]),(2985476261,[]),(5,[]),(3,[]),(50483343611,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(36198903743,[]),(27066474177,[]),(3,[]),(44825388941,[]),(36064388471,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(29876144603,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(36013394847,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(12551505551,[]),(43630274449,[]),(3,[]),(5,[]),(13,[]),(3,[]),(38147690675,[]),(11,[]),(3,[]),(23992225409,[]),(7,[]),(3,[]),(48666698039,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_267 : safe 1478451845 1466644480 1 267 48 :=
  scan_sound 1478451845 1466644480 1 267 [(3,[]),(68628906821,[]),(8887301743,[]),(3,[]),(5,[]),(36636227517,[]),(3,[]),(66725308073,[]),(68403447699,[]),(3,[]),(7,[]),(17,[]),(3,[]),(9805773869,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(43415331963,[]),(3,[]),(65,[]),(55122196617,[]),(3,[]),(84425773973,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(77700058851,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(11049098579,[]),(84398690421,[]),(3,[]),(97050133025,[]),(5,[]),(3,[]),(45026213591,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_363 : safe 1478451845 1466644480 1 363 6 :=
  scan_sound 1478451845 1466644480 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(33916667997,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_75 : safe 1478451845 1466644480 2 75 48 :=
  scan_sound 1478451845 1466644480 2 75 [(3,[]),(7,[]),(395,[]),(3,[]),(95,[]),(5,[]),(3,[]),(944893354385,[]),(7,[]),(3,[]),(5,[]),(326397614785,[]),(3,[]),(441684126697,[]),(1247733939985,[]),(3,[]),(65,[]),(2413706896729,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(3356067954817,[]),(3,[]),(1388101215929,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(840638416753,[]),(3,[]),(5,[]),(3425387433337,[]),(3,[]),(7,[]),(95,[]),(3,[]),(7687442213777,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_171 : safe 1478451845 1466644480 2 171 48 :=
  scan_sound 1478451845 1466644480 2 171 [(3,[]),(2100001212121,[]),(5,[]),(3,[]),(5882965181081,[]),(9072494951881,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(7299249858049,[]),(3,[]),(95,[]),(4190321124817,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(6217443706177,[]),(3,[]),(365,[]),(13277288851177,[]),(3,[]),(10135034176625,[]),(5,[]),(3,[]),(95,[]),(15182416099489,[]),(3,[]),(5,[]),(13,[]),(3,[]),(13541306501545,[]),(11,[]),(3,[]),(8428381005185,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_267 : safe 1478451845 1466644480 2 267 48 :=
  scan_sound 1478451845 1466644480 2 267 [(3,[]),(65,[]),(327819717793,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13525767511057,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1167439424617,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(2096389142425,[]),(3,[]),(95,[]),(4891503862225,[]),(3,[]),(27281590495545,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(17959823684041,[]),(3,[]),(5,[]),(1917792493537,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(2550969878801,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_363 : safe 1478451845 1466644480 2 363 6 :=
  scan_sound 1478451845 1466644480 2 363 [(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(4745,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_75 : safe 1478451845 1466644480 3 75 48 :=
  scan_sound 1478451845 1466644480 3 75 [(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(181975710993401,[]),(7,[]),(3,[]),(5,[]),(148939648247393,[]),(3,[]),(236019042005813,[]),(65,[]),(3,[]),(165701554400603,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(592720335134463,[]),(3,[]),(149549759178515,[]),(7,[]),(3,[]),(115,[]),(719656405542651,[]),(3,[]),(11,[]),(5,[]),(3,[]),(493308299354021,[]),(1235,[]),(3,[]),(5,[]),(339230116359053,[]),(3,[]),(7,[]),(61073501805747,[]),(3,[]),(138471476121863,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_171 : safe 1478451845 1466644480 3 171 8 :=
  scan_sound 1478451845 1466644480 3 171 [(3,[]),(365,[]),(5,[]),(3,[]),(900513653833091,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_4_75 : safe 1478451845 1466644480 4 75 2 :=
  scan_sound 1478451845 1466644480 4 75 [(3,[]),(7,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1478451845 1466644480 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=150) (join (join z_1_1_2_1_1_1_75 z_1_1_2_1_1_1_171) (join z_1_1_2_1_1_1_267 z_1_1_2_1_1_1_363)) (by decide)
  · exact block (n:=150) (join (join z_1_1_2_1_1_2_75 z_1_1_2_1_1_2_171) (join z_1_1_2_1_1_2_267 z_1_1_2_1_1_2_363)) (by decide)
  · exact block (n:=56) (join z_1_1_2_1_1_3_75 z_1_1_2_1_1_3_171) (by decide)
  · exact block (n:=2) z_1_1_2_1_1_4_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 20252765 19819520 [73] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => wide 16390126969 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 110276651206697 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_75 : safe 45832007195 45511811520 1 75 48 :=
  scan_sound 45832007195 45511811520 1 75 [(3,[]),(7,[]),(395,[]),(3,[]),(572556319301,[]),(5,[]),(3,[]),(708231459191,[]),(7,[]),(3,[]),(5,[]),(457075749439,[]),(3,[]),(225563898611,[]),(65,[]),(3,[]),(491090453213,[]),(172432285051,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(59979670561,[]),(3,[]),(501176184821,[]),(7,[]),(3,[]),(115,[]),(365722549501,[]),(3,[]),(11,[]),(5,[]),(3,[]),(602641241891,[]),(95,[]),(3,[]),(5,[]),(1321805726635,[]),(3,[]),(7,[]),(444332747029,[]),(3,[]),(440230666121,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_171 : safe 45832007195 45511811520 1 171 48 :=
  scan_sound 45832007195 45511811520 1 171 [(3,[]),(716343373883,[]),(5,[]),(3,[]),(489435631781,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(445532597345,[]),(504019102879,[]),(3,[]),(1266423295955,[]),(355168764841,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1688503809733,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1612010472577,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(405411663761,[]),(808367640271,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1115378877677,[]),(11,[]),(3,[]),(832631036255,[]),(7,[]),(3,[]),(1702413841385,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_267 : safe 45832007195 45511811520 1 267 48 :=
  scan_sound 45832007195 45511811520 1 267 [(3,[]),(2119424549531,[]),(1855298625457,[]),(3,[]),(5,[]),(2474096394019,[]),(3,[]),(861610234295,[]),(1389762239245,[]),(3,[]),(7,[]),(17,[]),(3,[]),(2236784741171,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(2165498294821,[]),(3,[]),(65,[]),(690525028183,[]),(3,[]),(2761400067275,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(918548016461,[]),(3083193411691,[]),(3,[]),(3044801088191,[]),(5,[]),(3,[]),(2147165160521,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_363 : safe 45832007195 45511811520 1 363 33 :=
  scan_sound 45832007195 45511811520 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(418680887299,[]),(3,[]),(13,[]),(95,[]),(3,[]),(509657703713,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1916514114715,[]),(3,[]),(671324453999,[]),(13,[]),(3,[]),(11,[]),(467244101431,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3299549020181,[]),(1896207178291,[]),(3,[]),(5,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_75 : safe 45832007195 45511811520 2 75 48 :=
  scan_sound 45832007195 45511811520 2 75 [(3,[]),(7,[]),(395,[]),(3,[]),(95,[]),(5,[]),(3,[]),(18455071013839,[]),(7,[]),(3,[]),(5,[]),(73674352992799,[]),(3,[]),(65910906668407,[]),(41088273527887,[]),(3,[]),(65,[]),(83287695981703,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(74171322367519,[]),(3,[]),(121059546753703,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(124970376401839,[]),(3,[]),(5,[]),(152677240108711,[]),(3,[]),(7,[]),(95,[]),(3,[]),(149075293874191,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_171 : safe 45832007195 45511811520 2 171 48 :=
  scan_sound 45832007195 45511811520 2 171 [(3,[]),(245796755837575,[]),(5,[]),(3,[]),(109937862560263,[]),(250949676732439,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(61041166608607,[]),(3,[]),(95,[]),(207350807881423,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(415467535103263,[]),(3,[]),(365,[]),(30128913973303,[]),(3,[]),(104685604378927,[]),(5,[]),(3,[]),(95,[]),(361150909375231,[]),(3,[]),(5,[]),(13,[]),(3,[]),(259107067013815,[]),(11,[]),(3,[]),(363582403675615,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_267 : safe 45832007195 45511811520 2 267 13 :=
  scan_sound 45832007195 45511811520 2 267 [(3,[]),(65,[]),(364143323346367,[]),(3,[]),(5,[]),(95,[]),(3,[]),(594641186649103,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_3_75 : safe 45832007195 45511811520 3 75 10 :=
  scan_sound 45832007195 45511811520 3 75 [(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(617471275777511,[]),(7,[]),(3,[])] (by decide)

private lemma row_1_1_2_2_1 : certified 45832007195 45511811520 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=177) (join (join z_1_1_2_2_1_1_75 z_1_1_2_2_1_1_171) (join z_1_1_2_2_1_1_267 z_1_1_2_2_1_1_363)) (by decide)
  · exact block (n:=109) (join z_1_1_2_2_1_2_75 (join z_1_1_2_2_1_2_171 z_1_1_2_2_1_2_267)) (by decide)
  · exact block (n:=10) z_1_1_2_2_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_2 : certified 627835715 615024480 [73] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ _ _ _ => wide 608127383047 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [73] := branch (takeCase (fun _ _ _ _ => wide 1248998222559 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 73] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_75 : safe 34004392435 33735475200 1 75 48 :=
  scan_sound 34004392435 33735475200 1 75 [(3,[]),(7,[]),(8615047337,[]),(3,[]),(230284968541,[]),(5,[]),(3,[]),(445829191807,[]),(7,[]),(3,[]),(5,[]),(654737502599,[]),(3,[]),(626936822683,[]),(65,[]),(3,[]),(636425816629,[]),(735425397347,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(110762403929,[]),(3,[]),(509939848333,[]),(7,[]),(3,[]),(115,[]),(369919017557,[]),(3,[]),(11,[]),(5,[]),(3,[]),(317922727627,[]),(95,[]),(3,[]),(5,[]),(950131569299,[]),(3,[]),(7,[]),(69411107501,[]),(3,[]),(491159081089,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_171 : safe 34004392435 33735475200 1 171 48 :=
  scan_sound 34004392435 33735475200 1 171 [(3,[]),(463126507171,[]),(5,[]),(3,[]),(927287247037,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(218339929753,[]),(592726054631,[]),(3,[]),(558360520699,[]),(1194163650977,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(339748895453,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(40811494841,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1224664694857,[]),(628260132503,[]),(3,[]),(5,[]),(13,[]),(3,[]),(859673221573,[]),(11,[]),(3,[]),(140530474279,[]),(7,[]),(3,[]),(1093821381601,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_267 : safe 34004392435 33735475200 1 267 48 :=
  scan_sound 34004392435 33735475200 1 267 [(3,[]),(838266897667,[]),(1037829479273,[]),(3,[]),(5,[]),(664938915659,[]),(3,[]),(553810958143,[]),(1587853034981,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1979244702811,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(800703732029,[]),(3,[]),(65,[]),(70119592031,[]),(3,[]),(1638477146419,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1803591686933,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1716151260709,[]),(411222323027,[]),(3,[]),(850838719111,[]),(5,[]),(3,[]),(810795429697,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_363 : safe 34004392435 33735475200 1 363 8 :=
  scan_sound 34004392435 33735475200 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(554760830891,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_75 : safe 34004392435 33735475200 2 75 48 :=
  scan_sound 34004392435 33735475200 2 75 [(3,[]),(7,[]),(23576765090183,[]),(3,[]),(95,[]),(5,[]),(3,[]),(11277130826903,[]),(7,[]),(3,[]),(5,[]),(6993888467687,[]),(3,[]),(4024603413503,[]),(26402850011927,[]),(3,[]),(65,[]),(54563881315343,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(92315529636647,[]),(3,[]),(3396445366703,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(49287623625143,[]),(3,[]),(5,[]),(167021235806447,[]),(3,[]),(7,[]),(95,[]),(3,[]),(151892009345687,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_171 : safe 34004392435 33735475200 2 171 48 :=
  scan_sound 34004392435 33735475200 2 171 [(3,[]),(15899222951567,[]),(5,[]),(3,[]),(78416865775823,[]),(96469664787743,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(180030599174567,[]),(3,[]),(95,[]),(138175759356503,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(309036015606887,[]),(3,[]),(365,[]),(111906874308863,[]),(3,[]),(83827960392887,[]),(5,[]),(3,[]),(95,[]),(214544859222023,[]),(3,[]),(5,[]),(13,[]),(3,[]),(198803220239423,[]),(11,[]),(3,[]),(184173479802407,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_267 : safe 34004392435 33735475200 2 267 24 :=
  scan_sound 34004392435 33735475200 2 267 [(3,[]),(65,[]),(373486412409863,[]),(3,[]),(5,[]),(95,[]),(3,[]),(457280526528023,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(486043533049727,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(91852746955727,[]),(3,[]),(95,[]),(95129995957847,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_3_75 : safe 34004392435 33735475200 3 75 13 :=
  scan_sound 34004392435 33735475200 3 75 [(3,[]),(7,[]),(2432721259158857,[]),(3,[]),(65,[]),(5,[]),(3,[]),(4772974662585967,[]),(7,[]),(3,[]),(5,[]),(1867875916922951,[]),(3,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 34004392435 33735475200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=152) (join (join z_1_1_3_1_1_1_75 z_1_1_3_1_1_1_171) (join z_1_1_3_1_1_1_267 z_1_1_3_1_1_1_363)) (by decide)
  · exact block (n:=120) (join z_1_1_3_1_1_2_75 (join z_1_1_3_1_1_2_171 z_1_1_3_1_1_2_267)) (by decide)
  · exact block (n:=13) z_1_1_3_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 465813595 455884800 [73] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => wide 351301681391 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [73] := branch (takeCase (fun _ _ _ _ => wide 23450807033 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 10723035949361 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 73] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [73] := branch (takeCase (fun _ _ _ _ => wide 100568520305 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 10716609302761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [73] := branch (takeCase (fun _ _ _ _ => wide 4516399606255 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 73] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (capEnd (by decide)))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 73] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (capEnd (by decide))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [73] := branch (takeCase (fun _ _ _ _ => wide 37825806321249 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 73] := branch (takeCase row_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 31, 73] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_75 : safe 1221329785 1212567552 1 75 48 :=
  scan_sound 1221329785 1212567552 1 75 [(3,[]),(7,[]),(11054800643,[]),(3,[]),(46869847231,[]),(5,[]),(3,[]),(19349736373,[(29,0)]),(7,[]),(3,[]),(5,[]),(107308870925,[]),(3,[]),(84402282217,[]),(13,[]),(3,[]),(79329471751,[]),(5208827777,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(115112753359,[]),(7,[]),(3,[]),(23,[]),(31895162471,[]),(3,[]),(11,[]),(5,[]),(3,[]),(15854779897,[]),(19,[]),(3,[]),(5,[]),(89685446033,[]),(3,[]),(7,[]),(19045727279,[]),(3,[]),(89165330251,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_171 : safe 1221329785 1212567552 1 171 48 :=
  scan_sound 1221329785 1212567552 1 171 [(3,[]),(149785255489,[]),(5,[]),(3,[]),(10352423647,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(198481636435,[]),(182175592493,[]),(3,[]),(49735159561,[]),(14674086827,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(144888785471,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(204104108723,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(21025776355,[]),(253956079805,[]),(3,[]),(5,[]),(13,[]),(3,[]),(105992082487,[]),(11,[]),(3,[]),(263095223533,[]),(7,[]),(3,[]),(239305653355,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_267 : safe 1221329785 1212567552 1 267 48 :=
  scan_sound 1221329785 1212567552 1 267 [(3,[]),(36423146593,[]),(104022328643,[]),(3,[]),(5,[]),(245228573561,[]),(3,[]),(211704073717,[]),(193566192023,[]),(3,[]),(7,[]),(17,[]),(3,[]),(208297715497,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(205876715615,[]),(3,[]),(13,[]),(66060646997,[]),(3,[]),(102927597169,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(59347054247,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(294175986775,[]),(31089785297,[]),(3,[]),(347523342349,[]),(5,[]),(3,[]),(33858099595,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_363 : safe 1221329785 1212567552 1 363 28 :=
  scan_sound 1221329785 1212567552 1 363 [(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(245901649817,[]),(3,[]),(13,[]),(95,[]),(3,[]),(445465758355,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(430801218017,[]),(3,[]),(171755904157,[]),(13,[]),(3,[]),(11,[]),(10507628405,[]),(3,[]),(7,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_75 : safe 1221329785 1212567552 2 75 48 :=
  scan_sound 1221329785 1212567552 2 75 [(3,[]),(7,[]),(4578779661581,[]),(3,[]),(19,[]),(5,[]),(3,[]),(2941715552957,[]),(7,[]),(3,[]),(5,[]),(6232040901677,[]),(3,[]),(4451378778677,[]),(10297382101565,[]),(3,[]),(13,[]),(11292155424485,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(10485700426949,[]),(7,[]),(3,[]),(73,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(15082309663517,[]),(3,[]),(5,[]),(26371104197765,[]),(3,[]),(7,[]),(19,[]),(3,[]),(31207942096061,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_171 : safe 1221329785 1212567552 2 171 48 :=
  scan_sound 1221329785 1212567552 2 171 [(3,[]),(15865201253,[]),(5,[]),(3,[]),(34173916893989,[]),(36551585588885,[]),(3,[]),(5,[]),(11,[]),(3,[]),(403,[]),(29776708742765,[]),(3,[]),(19,[]),(31139917455869,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(57681785834669,[]),(3,[]),(73,[]),(47911972081973,[]),(3,[]),(60977346948125,[]),(5,[]),(3,[]),(19,[]),(26062335454349,[]),(3,[]),(5,[]),(13,[]),(3,[]),(3216996842741,[]),(11,[]),(3,[]),(60636648413165,[]),(7,[]),(3,[]),(13,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_267 : safe 1221329785 1212567552 2 267 48 :=
  scan_sound 1221329785 1212567552 2 267 [(3,[]),(13,[]),(69082719776909,[]),(3,[]),(5,[]),(19,[]),(3,[]),(20481472443197,[]),(73,[]),(3,[]),(7,[]),(17,[]),(3,[]),(6759297587381,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(25897258581029,[]),(3,[]),(19,[]),(84740068285949,[]),(3,[]),(96568638414149,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(20820458715797,[]),(3,[]),(5,[]),(51144011879117,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(132260967599165,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_363 : safe 1221329785 1212567552 2 363 28 :=
  scan_sound 1221329785 1212567552 2 363 [(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(949,[]),(3,[]),(13,[]),(32729087286773,[]),(3,[]),(157481467996397,[]),(5,[]),(3,[]),(95677834528757,[]),(17,[]),(3,[]),(5,[]),(31,[]),(3,[]),(15894803100749,[]),(13,[]),(3,[]),(11,[]),(168613289410109,[]),(3,[]),(7,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_75 : safe 1221329785 1212567552 3 75 48 :=
  scan_sound 1221329785 1212567552 3 75 [(3,[]),(7,[]),(58967975125475,[]),(3,[]),(65,[]),(5,[]),(3,[]),(138860647727365,[]),(7,[]),(3,[]),(5,[]),(92592665091917,[]),(3,[]),(979242614814097,[]),(65,[]),(3,[]),(200586092169151,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(2023958198688535,[]),(7,[]),(3,[]),(115,[]),(31119872020703,[]),(3,[]),(11,[]),(5,[]),(3,[]),(149030106382657,[]),(247,[]),(3,[]),(5,[]),(176268196696841,[]),(3,[]),(7,[]),(819498579030071,[]),(3,[]),(1018685603125243,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_171 : safe 1221329785 1212567552 3 171 12 :=
  scan_sound 1221329785 1212567552 3 171 [(3,[]),(365,[]),(5,[]),(3,[]),(239449508702407,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(7392061163305171,[]),(1228248800664749,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_4_75 : safe 1221329785 1212567552 4 75 3 :=
  scan_sound 1221329785 1212567552 4 75 [(3,[]),(7,[]),(22131617952791597,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1221329785 1212567552 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=172) (join (join z_1_2_1_1_1_1_75 z_1_2_1_1_1_1_171) (join z_1_2_1_1_1_1_267 z_1_2_1_1_1_1_363)) (by decide)
  · exact block (n:=172) (join (join z_1_2_1_1_1_2_75 z_1_2_1_1_1_2_171) (join z_1_2_1_1_1_2_267 z_1_2_1_1_1_2_363)) (by decide)
  · exact block (n:=60) (join z_1_2_1_1_1_3_75 z_1_2_1_1_1_3_171) (by decide)
  · exact block (n:=3) z_1_2_1_1_1_4_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 16730545 16386048 [73] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 77444531333 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 176268959721845 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_75 : safe 37861223335 37627486848 1 75 48 :=
  scan_sound 37861223335 37627486848 1 75 [(3,[]),(7,[]),(486674424989,[]),(3,[]),(263749221217,[]),(5,[]),(3,[]),(12593400235,[]),(7,[]),(3,[]),(5,[]),(2245929246035,[]),(3,[]),(3355100342263,[]),(13,[]),(3,[]),(3453917419033,[]),(698624049503,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(2748756008785,[]),(7,[]),(3,[]),(23,[]),(725963365049,[]),(3,[]),(11,[]),(5,[]),(3,[]),(865125892327,[]),(19,[]),(3,[]),(5,[]),(4866117713231,[]),(3,[]),(7,[]),(61355211761,[]),(3,[]),(93232141141,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_171 : safe 37861223335 37627486848 1 171 48 :=
  scan_sound 37861223335 37627486848 1 171 [(3,[]),(3835347347359,[]),(5,[]),(3,[]),(467881417537,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(4809578282317,[]),(2511447013427,[]),(3,[]),(3038044638679,[]),(916255222517,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(5780328657377,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1052521304813,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(1523643538621,[]),(5337761445539,[]),(3,[]),(5,[]),(13,[]),(3,[]),(4305691893481,[]),(11,[]),(3,[]),(8577278900851,[]),(7,[]),(3,[]),(1048102496821,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_267 : safe 37861223335 37627486848 1 267 48 :=
  scan_sound 37861223335 37627486848 1 267 [(3,[]),(467446279039,[]),(2156816858717,[]),(3,[]),(5,[]),(7999275933287,[]),(3,[]),(351875528299,[]),(7146003166601,[]),(3,[]),(7,[]),(17,[]),(3,[]),(6708966402487,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(2871674282945,[]),(3,[]),(13,[]),(5705647823627,[]),(3,[]),(9144522317935,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(331,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(63086989513,[]),(64234871567,[]),(3,[]),(1456896538963,[]),(5,[]),(3,[]),(1225648521493,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_363 : safe 37861223335 37627486848 1 363 48 :=
  scan_sound 37861223335 37627486848 1 363 [(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(7747609203527,[]),(3,[]),(13,[]),(95,[]),(3,[]),(7114226685709,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1394566321151,[]),(3,[]),(10608116287171,[]),(13,[]),(3,[]),(11,[]),(522349286891,[]),(3,[]),(7,[]),(5,[]),(3,[]),(105050471665,[]),(9888234258743,[]),(3,[]),(5,[]),(7,[]),(3,[]),(9418726297213,[]),(31,[]),(3,[]),(19,[]),(650534426405,[]),(3,[]),(2112387327145,[]),(5,[]),(3,[]),(1544133765427,[]),(11,[]),(3,[]),(5,[]),(17015510765915,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_459 : safe 37861223335 37627486848 1 459 13 :=
  scan_sound 37861223335 37627486848 1 459 [(3,[]),(4174919610175,[]),(10360625866781,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(711213473773,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_75 : safe 37861223335 37627486848 2 75 48 :=
  scan_sound 37861223335 37627486848 2 75 [(3,[]),(7,[]),(228549323685587,[]),(3,[]),(19,[]),(5,[]),(3,[]),(133034023763363,[]),(7,[]),(3,[]),(5,[]),(106496916410291,[]),(3,[]),(21930925963307,[]),(304961069142179,[]),(3,[]),(13,[]),(275215229026427,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(91295212818203,[]),(7,[]),(3,[]),(73,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(751811945110979,[]),(3,[]),(5,[]),(482830716120155,[]),(3,[]),(7,[]),(19,[]),(3,[]),(964260786700835,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_171 : safe 37861223335 37627486848 2 171 48 :=
  scan_sound 37861223335 37627486848 2 171 [(3,[]),(47762097951227,[]),(5,[]),(3,[]),(1054814583300923,[]),(800816160305099,[]),(3,[]),(5,[]),(11,[]),(3,[]),(403,[]),(952621078611059,[]),(3,[]),(19,[]),(493640549670755,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(827756448281267,[]),(3,[]),(73,[]),(866520446896043,[]),(3,[]),(1208525987829827,[]),(5,[]),(3,[]),(19,[]),(113765513340371,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1096923756663659,[]),(11,[]),(3,[]),(1851033404102003,[]),(7,[]),(3,[]),(13,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_267 : safe 37861223335 37627486848 2 267 20 :=
  scan_sound 37861223335 37627486848 2 267 [(3,[]),(13,[]),(2274441250297043,[]),(3,[]),(5,[]),(19,[]),(3,[]),(2042907315834659,[]),(73,[]),(3,[]),(7,[]),(17,[]),(3,[]),(74557426819499,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_3_75 : safe 37861223335 37627486848 3 75 12 :=
  scan_sound 37861223335 37627486848 3 75 [(3,[]),(7,[]),(2183927437800893,[]),(3,[]),(65,[]),(5,[]),(3,[]),(2893355688795739,[]),(7,[]),(3,[]),(5,[]),(2125999283196179,[])] (by decide)

private lemma row_1_2_1_2_1 : certified 37861223335 37627486848 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=205) (join (join z_1_2_1_2_1_1_75 z_1_2_1_2_1_1_171) (join z_1_2_1_2_1_1_267 (join z_1_2_1_2_1_1_363 z_1_2_1_2_1_1_459))) (by decide)
  · exact block (n:=116) (join z_1_2_1_2_1_2_75 (join z_1_2_1_2_1_2_171 z_1_2_1_2_1_2_267)) (by decide)
  · exact block (n:=12) z_1_2_1_2_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_2 : certified 518646895 508479552 [73] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ _ _ _ => wide 327984936347 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [73] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [73] := branch (takeCase (fun _ _ _ _ => wide 3173227005491 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 73] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [73] := branch (takeCase (fun _ _ _ _ => wide 11065896091 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1733946662851 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [73] := branch (takeCase (fun _ _ _ _ => wide 189765893461 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 29886334031245 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [73] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 73] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [73] := branch (takeCase (fun _ _ _ _ => wide 102740989469 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5035528179509 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [73] := branch (takeCase (fun _ _ _ _ => wide 186913087811 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 73] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (capEnd (by decide)))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [73] := branch (takeCase (fun _ _ _ _ => wide 7670551911403 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [73] := branch (takeCase (fun _ _ _ _ => wide 330039154628485 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 73] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (capEnd (by decide))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [73] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 73] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 31, 73] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_75 : safe 23205265915 23041966080 1 75 48 :=
  scan_sound 23205265915 23041966080 1 75 [(3,[]),(7,[]),(361339020113,[]),(3,[]),(8123137573,[]),(5,[]),(3,[]),(348700167703,[]),(7,[]),(3,[]),(5,[]),(228438655583,[]),(3,[]),(245125577875,[]),(65,[]),(3,[]),(24906974653,[]),(491461997723,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(150455065217,[]),(3,[]),(244079596501,[]),(7,[]),(3,[]),(115,[]),(627746130653,[]),(3,[]),(11,[]),(5,[]),(3,[]),(524685755203,[]),(95,[]),(3,[]),(5,[]),(360578963531,[]),(3,[]),(7,[]),(684255997685,[]),(3,[]),(592807772905,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_171 : safe 23205265915 23041966080 1 171 48 :=
  scan_sound 23205265915 23041966080 1 171 [(3,[]),(503042153179,[]),(5,[]),(3,[]),(483863335813,[]),(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(784109726401,[]),(147046012607,[]),(3,[]),(451021402099,[]),(891904780553,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(604601592485,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(49313996513,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(443375684593,[]),(1053970175471,[]),(3,[]),(5,[]),(13,[]),(3,[]),(932663560141,[]),(11,[]),(3,[]),(865164011263,[]),(7,[]),(3,[]),(209468165449,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_267 : safe 23205265915 23041966080 1 267 48 :=
  scan_sound 23205265915 23041966080 1 267 [(3,[]),(402151737403,[]),(652764490769,[]),(3,[]),(5,[]),(880624060355,[]),(3,[]),(1173062437591,[]),(1266547712237,[]),(3,[]),(7,[]),(17,[]),(3,[]),(575031573331,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1245471596549,[]),(3,[]),(65,[]),(1359730751735,[]),(3,[]),(847774302187,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1474717888925,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(682922740525,[]),(1127198491403,[]),(3,[]),(1223852196703,[]),(5,[]),(3,[]),(439970652073,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_363 : safe 23205265915 23041966080 1 363 32 :=
  scan_sound 23205265915 23041966080 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1269449279267,[]),(3,[]),(13,[]),(95,[]),(3,[]),(772216331137,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(766343320763,[]),(3,[]),(289700177551,[]),(13,[]),(3,[]),(11,[]),(541562852183,[]),(3,[]),(7,[]),(5,[]),(3,[]),(169754978293,[]),(1234702413779,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_75 : safe 23205265915 23041966080 2 75 48 :=
  scan_sound 23205265915 23041966080 2 75 [(3,[]),(7,[]),(4165952985695,[]),(3,[]),(95,[]),(5,[]),(3,[]),(33819944940527,[]),(7,[]),(3,[]),(5,[]),(30264818121407,[]),(3,[]),(14894974381463,[]),(38676448644719,[]),(3,[]),(65,[]),(19171408114727,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(3339874854143,[]),(3,[]),(58734216526535,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(69803019636239,[]),(3,[]),(5,[]),(25746278179847,[]),(3,[]),(7,[]),(95,[]),(3,[]),(67785866805743,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_171 : safe 23205265915 23041966080 2 171 48 :=
  scan_sound 23205265915 23041966080 2 171 [(3,[]),(22863068730023,[]),(5,[]),(3,[]),(115889478190823,[]),(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(160728790464383,[]),(3,[]),(95,[]),(157843477993391,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(44571505055807,[]),(3,[]),(365,[]),(3368656904855,[]),(3,[]),(141827981879567,[]),(5,[]),(3,[]),(95,[]),(89227780326623,[]),(3,[]),(5,[]),(13,[]),(3,[]),(12152468475863,[]),(11,[]),(3,[]),(37511240165375,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_267 : safe 23205265915 23041966080 2 267 40 :=
  scan_sound 23205265915 23041966080 2 267 [(3,[]),(65,[]),(240777877307615,[]),(3,[]),(5,[]),(95,[]),(3,[]),(60211798767983,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(302477893471511,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(137639664683495,[]),(3,[]),(95,[]),(441895145470895,[]),(3,[]),(279846029494343,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(286064018042807,[]),(3,[]),(5,[]),(403752844623263,[]),(3,[]),(11,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_75 : safe 23205265915 23041966080 3 75 17 :=
  scan_sound 23205265915 23041966080 3 75 [(3,[]),(7,[]),(803638500585713,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1827528427687303,[]),(7,[]),(3,[]),(5,[]),(3047832037658399,[]),(3,[]),(3958438447108171,[]),(65,[]),(3,[]),(4313403422721829,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 23205265915 23041966080 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=176) (join (join z_1_3_1_1_1_1_75 z_1_3_1_1_1_1_171) (join z_1_3_1_1_1_1_267 z_1_3_1_1_1_1_363)) (by decide)
  · exact block (n:=136) (join z_1_3_1_1_1_2_75 (join z_1_3_1_1_1_2_171 z_1_3_1_1_1_2_267)) (by decide)
  · exact block (n:=17) z_1_3_1_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 317880355 311377920 [73] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 191624872967 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [73] := branch (takeCase (fun _ _ _ _ => wide 120699424289 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9466826762009 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [73] := branch (takeCase (fun _ _ _ _ => wide 23487232161377 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 73] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (capEnd (by decide))))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [73] := branch (takeCase (fun _ _ _ _ => wide 60637647449 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 271050205585 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [73] := branch (takeCase (fun _ _ _ _ => wide 2719736982919 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 73] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [73] := branch (takeCase (fun _ _ _ _ => wide 1166422677263 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [73] := branch (takeCase (fun _ _ _ _ => wide 51006501962513 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 73] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (capEnd (by decide))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [73] := branch (takeCase (fun _ _ _ _ => wide 41016925340617 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 73] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 31, 73] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [73] := branch (takeCase (fun _ _ _ _ => wide 121348769765 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3509415531197 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [73] := branch (takeCase (fun _ _ _ _ => wide 1856622802043 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [73] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 73] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (capEnd (by decide)))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [73] := branch (takeCase (fun _ _ _ _ => wide 6195553569635 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 542579186583883 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [73] := branch (takeCase (fun _ _ _ _ => wide 92890347301165 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 73] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [73] := branch (takeCase (fun _ _ _ _ => wide 21040310830229 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 73] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 73] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [73] := branch (takeCase (fun _ _ _ _ => wide 904319096615 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 21413694340079 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [73] := branch (takeCase (fun _ _ _ _ => wide 9714188201465 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 73] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [73] := branch (takeCase (fun _ _ _ _ => wide 21639548470129 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 73] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 73] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [73] := branch (takeCase (fun _ _ _ _ => wide 156157537711901 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 73] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 73] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 31, 73] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_75 : safe 835646695 832020480 1 75 48 :=
  scan_sound 835646695 832020480 1 75 [(3,[]),(7,[]),(12811307741,[(7,0)]),(3,[]),(5874549409,[]),(5,[]),(3,[]),(10044341611,[]),(7,[]),(3,[]),(5,[]),(1039840019,[]),(3,[]),(3977456311,[]),(65,[]),(3,[]),(10062225241,[]),(6735765791,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4761701453,[]),(3,[]),(5856080017,[]),(7,[]),(3,[]),(115,[]),(3977107961,[]),(3,[]),(11,[]),(5,[]),(3,[]),(24292922791,[(13,0)]),(95,[]),(3,[]),(5,[]),(9068643599,[]),(3,[]),(7,[]),(4400154929,[]),(3,[]),(24012152725,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_171 : safe 835646695 832020480 1 171 48 :=
  scan_sound 835646695 832020480 1 171 [(3,[]),(2818425439,[]),(5,[]),(3,[]),(20305150081,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(24298606477,[]),(25828107251,[]),(3,[]),(17887293079,[]),(10203449141,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(4698858785,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(16561417517,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(8857809661,[]),(15517797731,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1162933801,[]),(11,[]),(3,[]),(42067306291,[(113,0)]),(7,[]),(3,[]),(11936894581,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_267 : safe 835646695 832020480 1 267 48 :=
  scan_sound 835646695 832020480 1 267 [(3,[]),(39511472191,[]),(25407720605,[]),(3,[]),(5,[]),(37388742695,[]),(3,[]),(24958329643,[]),(39399634121,[]),(3,[]),(7,[]),(17,[]),(3,[]),(15093443191,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(39560889089,[]),(3,[]),(65,[]),(45551203019,[]),(3,[]),(37793226799,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(48699662777,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(37952670217,[]),(10729078991,[]),(3,[]),(27116863507,[]),(5,[]),(3,[]),(35154437461,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_363 : safe 835646695 832020480 1 363 48 :=
  scan_sound 835646695 832020480 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(35387478023,[]),(3,[]),(13,[]),(95,[]),(3,[]),(52242258253,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(34366487231,[]),(3,[]),(45873642883,[]),(13,[]),(3,[]),(11,[]),(35816403371,[]),(3,[]),(7,[]),(5,[]),(3,[]),(24949550641,[]),(18762216695,[]),(3,[]),(5,[]),(7,[]),(3,[]),(45905192125,[]),(155,[]),(3,[]),(19,[]),(69094521701,[]),(3,[]),(67799016937,[]),(5,[]),(3,[]),(47587176691,[]),(11,[]),(3,[]),(5,[]),(26160814619,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_459 : safe 835646695 832020480 1 459 48 :=
  scan_sound 835646695 832020480 1 459 [(3,[]),(1997622271,[]),(63089127005,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(25597098541,[]),(13,[]),(3,[]),(5,[]),(48130126805,[]),(3,[]),(1460743897,[]),(17,[]),(3,[]),(7,[]),(68429813441,[]),(3,[]),(38429137573,[]),(5,[]),(3,[]),(9425906671,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(15329663323,[]),(18310859129,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(71374789775,[]),(3,[]),(5,[]),(17912668337,[]),(3,[]),(19,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_555 : safe 835646695 832020480 1 555 48 :=
  scan_sound 835646695 832020480 1 555 [(3,[]),(155,[]),(13,[]),(3,[]),(88472045569,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(30857762675,[]),(3,[]),(7,[]),(11,[]),(3,[]),(78626117305,[]),(19,[]),(3,[]),(68838018883,[]),(5,[]),(3,[]),(52672075141,[]),(33252063083,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(2012632247,[]),(3,[]),(96817015867,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(13798127909,[]),(3,[]),(5,[]),(7,[]),(3,[]),(56921660083,[]),(115,[]),(3,[]),(72578456053,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_651 : safe 835646695 832020480 1 651 20 :=
  scan_sound 835646695 832020480 1 651 [(3,[]),(86904766399,[]),(5,[]),(3,[]),(46861348321,[]),(34545123239,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(61831643219,[]),(3,[]),(108942363127,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_75 : safe 835646695 832020480 2 75 48 :=
  scan_sound 835646695 832020480 2 75 [(3,[]),(7,[]),(43450403603,[]),(3,[]),(95,[]),(5,[]),(3,[]),(592741413731,[]),(7,[]),(3,[]),(5,[]),(1153462155251,[]),(3,[]),(738741761771,[]),(978481810403,[]),(3,[]),(65,[]),(1440651061307,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1154512424243,[]),(3,[]),(102503896667,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(3174792658691,[]),(3,[]),(5,[]),(188027616923,[]),(3,[]),(7,[]),(95,[]),(3,[]),(4422549858659,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_171 : safe 835646695 832020480 2 171 48 :=
  scan_sound 835646695 832020480 2 171 [(3,[]),(4798726632635,[]),(5,[]),(3,[]),(3526827928571,[]),(4942084116107,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(1197615635891,[]),(3,[]),(95,[]),(2976007074851,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(8025186400115,[]),(3,[]),(365,[]),(2604650424299,[]),(3,[]),(543173189123,[]),(5,[]),(3,[]),(95,[]),(3045960176531,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7787757429803,[]),(11,[]),(3,[]),(10509920703539,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_267 : safe 835646695 832020480 2 267 48 :=
  scan_sound 835646695 832020480 2 267 [(3,[]),(65,[]),(84582211475,[]),(3,[]),(5,[]),(95,[]),(3,[]),(5781638060771,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(8884773974123,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(8682162295547,[]),(3,[]),(95,[]),(8635866851363,[]),(3,[]),(3873945159131,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(6897087138443,[]),(3,[]),(5,[]),(5408121341267,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(16305220420067,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_363 : safe 835646695 832020480 2 363 48 :=
  scan_sound 835646695 832020480 2 363 [(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(4745,[]),(3,[]),(13,[]),(10057890009899,[]),(3,[]),(11924735603507,[]),(5,[]),(3,[]),(3470657526059,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(17125086086099,[]),(13,[]),(3,[]),(11,[]),(13170335039459,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(19572741374315,[]),(3,[]),(5,[]),(7,[]),(3,[]),(11540813559635,[]),(30332951527187,[]),(3,[]),(19,[]),(155,[]),(3,[]),(2112820574891,[]),(5,[]),(3,[]),(11419131221939,[]),(11,[]),(3,[]),(5,[]),(4814336020163,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_459 : safe 835646695 832020480 2 459 48 :=
  scan_sound 835646695 832020480 2 459 [(3,[]),(18978066254075,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(29597784776051,[]),(13,[]),(3,[]),(5,[]),(25639616314595,[]),(3,[]),(38502054010187,[]),(17,[]),(3,[]),(7,[]),(21331453189499,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1078378849115,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(155,[]),(65,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(8490818804123,[]),(3,[]),(5,[]),(6573133868315,[]),(3,[]),(19,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_555 : safe 835646695 832020480 2 555 48 :=
  scan_sound 835646695 832020480 2 555 [(3,[]),(27140513398715,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(47759474913827,[]),(7485069568427,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(47566713604235,[]),(19,[]),(3,[]),(14254897635155,[]),(5,[]),(3,[]),(3752030532995,[]),(65,[]),(3,[]),(5,[]),(65,[]),(3,[]),(13,[]),(22895121005291,[]),(3,[]),(49284771650819,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(24689811622979,[]),(3,[]),(5,[]),(7,[]),(3,[]),(67184874715955,[]),(41147598639707,[]),(3,[]),(31541894894243,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_651 : safe 835646695 832020480 2 651 20 :=
  scan_sound 835646695 832020480 2 651 [(3,[]),(16055,[]),(5,[]),(3,[]),(65,[]),(29768948008523,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(15039444341363,[]),(3,[]),(27264176210795,[]),(7,[]),(3,[]),(26731924323275,[]),(5,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_75 : safe 835646695 832020480 3 75 48 :=
  scan_sound 835646695 832020480 3 75 [(3,[]),(7,[]),(30469078897661,[]),(3,[]),(65,[]),(5,[]),(3,[]),(63601001142811,[]),(7,[]),(3,[]),(5,[]),(133721596782803,[]),(3,[]),(34778158587151,[]),(65,[]),(3,[]),(197023367313313,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(117840771799373,[]),(3,[]),(206883282008905,[]),(7,[]),(3,[]),(115,[]),(43325868073601,[]),(3,[]),(11,[]),(5,[]),(3,[]),(117181100285791,[]),(1235,[]),(3,[]),(5,[]),(346051216026263,[]),(3,[]),(7,[]),(534712503999017,[]),(3,[]),(312037816249573,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_171 : safe 835646695 832020480 3 171 20 :=
  scan_sound 835646695 832020480 3 171 [(3,[]),(365,[]),(5,[]),(3,[]),(899428104141721,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1052848983675661,[]),(460230401558387,[]),(3,[]),(1232427921708463,[]),(277958209523141,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_75 : safe 835646695 832020480 4 75 6 :=
  scan_sound 835646695 832020480 4 75 [(3,[]),(7,[]),(4883550233585651,[]),(3,[]),(7477589510283779,[]),(5,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 835646695 832020480 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=308) (join (join z_2_1_1_1_1_1_75 (join z_2_1_1_1_1_1_171 z_2_1_1_1_1_1_267)) (join (join z_2_1_1_1_1_1_363 z_2_1_1_1_1_1_459) (join z_2_1_1_1_1_1_555 z_2_1_1_1_1_1_651))) (by decide)
  · exact block (n:=308) (join (join z_2_1_1_1_1_2_75 (join z_2_1_1_1_1_2_171 z_2_1_1_1_1_2_267)) (join (join z_2_1_1_1_1_2_363 z_2_1_1_1_1_2_459) (join z_2_1_1_1_1_2_555 z_2_1_1_1_1_2_651))) (by decide)
  · exact block (n:=68) (join z_2_1_1_1_1_3_75 z_2_1_1_1_1_3_171) (by decide)
  · exact block (n:=6) z_2_1_1_1_1_4_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 11447215 11243520 [73] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => wide 354848411 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 10151421314987 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_75 : safe 25905047545 25818635520 1 75 48 :=
  scan_sound 25905047545 25818635520 1 75 [(3,[]),(7,[]),(195884402051,[]),(3,[]),(170517513535,[]),(5,[]),(3,[]),(434382050101,[]),(7,[]),(3,[]),(5,[]),(284528855693,[]),(3,[]),(265591484521,[]),(65,[]),(3,[]),(151960320391,[]),(123495543041,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(482253108755,[]),(3,[]),(91482352975,[]),(7,[]),(3,[]),(115,[]),(5083512551,[]),(3,[]),(11,[]),(5,[]),(3,[]),(254264720761,[]),(95,[]),(3,[]),(5,[]),(745051514129,[]),(3,[]),(7,[]),(748038440111,[]),(3,[]),(640575521227,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_171 : safe 25905047545 25818635520 1 171 48 :=
  scan_sound 25905047545 25818635520 1 171 [(3,[]),(161324408257,[]),(5,[]),(3,[]),(260114552671,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(388140354259,[]),(261044885933,[]),(3,[]),(818564524681,[]),(711941498411,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(393149068991,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(213885761843,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(870203406691,[]),(748779870269,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1198660308151,[]),(11,[]),(3,[]),(24208049773,[]),(7,[]),(3,[]),(1095197867755,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_267 : safe 25905047545 25818635520 1 267 48 :=
  scan_sound 25905047545 25818635520 1 267 [(3,[]),(119530506721,[]),(133320207299,[]),(3,[]),(5,[]),(168200315129,[]),(3,[]),(445419070837,[]),(527262896663,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1265180828329,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(520827320543,[]),(3,[]),(65,[]),(1145932351445,[]),(3,[]),(1347762758641,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1209366327511,[]),(317914561361,[]),(3,[]),(295588133773,[]),(5,[]),(3,[]),(903822556171,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_363 : safe 25905047545 25818635520 1 363 48 :=
  scan_sound 25905047545 25818635520 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(878205184793,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1361024190739,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1574310365537,[]),(3,[]),(411950053405,[]),(13,[]),(3,[]),(11,[]),(967938003701,[]),(3,[]),(7,[]),(5,[]),(3,[]),(405418396591,[]),(1285422664745,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1696540032931,[]),(155,[]),(3,[]),(19,[]),(513277305851,[]),(3,[]),(1780528180471,[]),(5,[]),(3,[]),(453543615661,[]),(11,[]),(3,[]),(5,[]),(752218779269,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_459 : safe 25905047545 25818635520 1 459 48 :=
  scan_sound 25905047545 25818635520 1 459 [(3,[]),(957483154465,[]),(1739527397891,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1463920307251,[]),(13,[]),(3,[]),(5,[]),(1349788093835,[]),(3,[]),(1812676873735,[]),(17,[]),(3,[]),(7,[]),(1923067598111,[]),(3,[]),(2401275190459,[]),(5,[]),(3,[]),(296907620401,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2455861085509,[]),(832642018151,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(513536390033,[]),(3,[]),(5,[]),(1106801392943,[]),(3,[]),(19,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_555 : safe 25905047545 25818635520 1 555 48 :=
  scan_sound 25905047545 25818635520 1 555 [(3,[]),(155,[]),(13,[]),(3,[]),(2625125502943,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1454675090477,[]),(3,[]),(7,[]),(11,[]),(3,[]),(176330642983,[]),(19,[]),(3,[]),(1073661999709,[]),(5,[]),(3,[]),(2512354446811,[]),(1627809901877,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(441712130153,[]),(3,[]),(2994332705893,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(314675080763,[]),(3,[]),(5,[]),(7,[]),(3,[]),(850241427181,[]),(115,[]),(3,[]),(180282239851,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_651 : safe 25905047545 25818635520 1 651 48 :=
  scan_sound 25905047545 25818635520 1 651 [(3,[]),(354081755233,[]),(5,[]),(3,[]),(140234296831,[]),(214992604025,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(2862660132173,[]),(3,[]),(3381690868009,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(2984655494495,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(1839327174281,[]),(3,[]),(23,[]),(5,[]),(3,[]),(327180936451,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(921671331281,[]),(3,[]),(11,[]),(1913282059631,[]),(3,[]),(155,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_747 : safe 25905047545 25818635520 1 747 48 :=
  scan_sound 25905047545 25818635520 1 747 [(3,[]),(7,[]),(3013724688227,[]),(3,[]),(5,[]),(2461104921497,[]),(3,[]),(1552204430101,[]),(7,[]),(3,[]),(13,[]),(1731136763501,[]),(3,[]),(1554000229705,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(86246976383,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1461525239461,[]),(881570087879,[]),(3,[]),(5,[]),(19,[]),(3,[]),(928708840537,[]),(2004434886779,[]),(3,[]),(115,[]),(3711634973681,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1011554080171,[]),(29,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_843 : safe 25905047545 25818635520 1 843 28 :=
  scan_sound 25905047545 25818635520 1 843 [(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(3074135887289,[]),(3,[]),(65,[]),(287442510551,[]),(3,[]),(2897077323955,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(4043091401729,[]),(3,[]),(1075584080317,[]),(65,[]),(3,[]),(1145153069371,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_75 : safe 25905047545 25818635520 2 75 48 :=
  scan_sound 25905047545 25818635520 2 75 [(3,[]),(7,[]),(21978713831309,[]),(3,[]),(95,[]),(5,[]),(3,[]),(16969986990653,[]),(7,[]),(3,[]),(5,[]),(35830043089325,[]),(3,[]),(38426383133621,[]),(42539306067389,[]),(3,[]),(65,[]),(58056490454117,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(43877262300269,[]),(3,[]),(87544635607109,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(100921874508701,[]),(3,[]),(5,[]),(45243303569669,[]),(3,[]),(7,[]),(95,[]),(3,[]),(73332687564605,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_171 : safe 25905047545 25818635520 2 171 48 :=
  scan_sound 25905047545 25818635520 2 171 [(3,[]),(145665793857509,[]),(5,[]),(3,[]),(32478584960165,[]),(113089955686421,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(53137495727597,[]),(3,[]),(95,[]),(143526414336125,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(252186114049325,[]),(3,[]),(365,[]),(75131509058741,[]),(3,[]),(259188252926621,[]),(5,[]),(3,[]),(95,[]),(202351595549453,[]),(3,[]),(5,[]),(13,[]),(3,[]),(45876117802613,[]),(11,[]),(3,[]),(156635748289901,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_267 : safe 25905047545 25818635520 2 267 35 :=
  scan_sound 25905047545 25818635520 2 267 [(3,[]),(65,[]),(240713461538573,[]),(3,[]),(5,[]),(95,[]),(3,[]),(128687048795069,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(152721229898549,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(367507013890469,[]),(3,[]),(95,[]),(256430670161021,[]),(3,[]),(466891075614149,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_3_75 : safe 25905047545 25818635520 3 75 16 :=
  scan_sound 25905047545 25818635520 3 75 [(3,[]),(7,[]),(468311573092451,[]),(3,[]),(65,[]),(5,[]),(3,[]),(2843379082941061,[]),(7,[]),(3,[]),(5,[]),(1677462983323853,[]),(3,[]),(487787421390097,[]),(65,[]),(3,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 25905047545 25818635520 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=412) (join (join (join z_2_1_1_2_1_1_75 z_2_1_1_2_1_1_171) (join z_2_1_1_2_1_1_267 z_2_1_1_2_1_1_363)) (join (join z_2_1_1_2_1_1_459 z_2_1_1_2_1_1_555) (join z_2_1_1_2_1_1_651 (join z_2_1_1_2_1_1_747 z_2_1_1_2_1_1_843)))) (by decide)
  · exact block (n:=131) (join z_2_1_1_2_1_2_75 (join z_2_1_1_2_1_2_171 z_2_1_1_2_1_2_267)) (by decide)
  · exact block (n:=16) z_2_1_1_2_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 354863665 348900480 [73] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 278965734917 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [73] := branch (takeCase (fun _ _ _ _ => wide 502578452909 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [73] := branch (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 73] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_75 : safe 19219873985 19171138560 1 75 48 :=
  scan_sound 19219873985 19171138560 1 75 [(3,[]),(7,[]),(395,[]),(3,[]),(235626774023,[]),(5,[]),(3,[]),(85845421517,[]),(7,[]),(3,[]),(5,[]),(5717419621,[]),(3,[]),(344649307745,[]),(65,[]),(3,[]),(399069352463,[]),(273765329977,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(422690148667,[]),(3,[]),(372670596503,[]),(7,[]),(3,[]),(115,[]),(282812686447,[]),(3,[]),(11,[]),(5,[]),(3,[]),(172479564017,[]),(95,[]),(3,[]),(5,[]),(352666936777,[]),(3,[]),(7,[]),(432929986039,[]),(3,[]),(99750575411,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_171 : safe 19219873985 19171138560 1 171 48 :=
  scan_sound 19219873985 19171138560 1 171 [(3,[]),(508658883833,[]),(5,[]),(3,[]),(19549031207,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(101188317179,[]),(552379938949,[]),(3,[]),(107799055745,[]),(473067435667,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(261974822791,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(306749252443,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(880952188427,[]),(669138630805,[]),(3,[]),(5,[]),(13,[]),(3,[]),(596316230591,[]),(11,[]),(3,[]),(37605893957,[]),(7,[]),(3,[]),(356898689363,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_267 : safe 19219873985 19171138560 1 267 48 :=
  scan_sound 19219873985 19171138560 1 267 [(3,[]),(993088379417,[]),(442572338539,[]),(3,[]),(5,[]),(659662154353,[]),(3,[]),(344188685837,[]),(949542317599,[]),(3,[]),(7,[]),(17,[]),(3,[]),(21129366689,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(227713682599,[]),(3,[]),(65,[]),(682377895789,[]),(3,[]),(126936424361,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(530358738607,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(443937733343,[]),(535612407817,[]),(3,[]),(361771243877,[]),(5,[]),(3,[]),(1213203496307,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_363 : safe 19219873985 19171138560 1 363 48 :=
  scan_sound 19219873985 19171138560 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1012859479441,[]),(3,[]),(13,[]),(95,[]),(3,[]),(873129151547,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1146701050777,[]),(3,[]),(1479004497269,[]),(13,[]),(3,[]),(11,[]),(244796613517,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1148187781367,[]),(52592141857,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1044481364555,[]),(155,[]),(3,[]),(19,[]),(1131513278947,[]),(3,[]),(269838248447,[]),(5,[]),(3,[]),(1430385904517,[]),(11,[]),(3,[]),(5,[]),(100131585181,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_459 : safe 19219873985 19171138560 1 459 48 :=
  scan_sound 19219873985 19171138560 1 459 [(3,[]),(384758860889,[]),(862979832235,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1140763926107,[]),(13,[]),(3,[]),(5,[]),(481968263923,[]),(3,[]),(1706150444687,[]),(17,[]),(3,[]),(7,[]),(1619386011367,[]),(3,[]),(176547067043,[]),(5,[]),(3,[]),(1748774248937,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1368757782365,[]),(197302480111,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(430203480649,[]),(3,[]),(5,[]),(412783295095,[]),(3,[]),(19,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_555 : safe 19219873985 19171138560 1 555 48 :=
  scan_sound 19219873985 19171138560 1 555 [(3,[]),(155,[]),(13,[]),(3,[]),(2050056282023,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(842059147525,[]),(3,[]),(7,[]),(11,[]),(3,[]),(2105681056175,[]),(19,[]),(3,[]),(2122588643765,[]),(5,[]),(3,[]),(38103145667,[]),(754575004621,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(1260395351137,[]),(3,[]),(692961415037,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1692994689571,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1960663994309,[]),(115,[]),(3,[]),(339928535507,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_651 : safe 19219873985 19171138560 1 651 48 :=
  scan_sound 19219873985 19171138560 1 651 [(3,[]),(1655720765081,[]),(5,[]),(3,[]),(903531640007,[]),(846457345777,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(993199670053,[]),(3,[]),(1891438926113,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(2339381858599,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(2010090589057,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1517653677227,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(1543068161161,[]),(3,[]),(11,[]),(858226975927,[]),(3,[]),(155,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_747 : safe 19219873985 19171138560 1 747 48 :=
  scan_sound 19219873985 19171138560 1 747 [(3,[]),(7,[]),(2269212578827,[]),(3,[]),(5,[]),(2027463850513,[]),(3,[]),(1978222889645,[]),(7,[]),(3,[]),(13,[]),(724378064197,[]),(3,[]),(103363645505,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(2913431553607,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1455028475837,[]),(440575182415,[]),(3,[]),(5,[]),(19,[]),(3,[]),(269902739153,[]),(1125094916707,[]),(3,[]),(115,[]),(2828321734057,[]),(3,[]),(7,[]),(5,[]),(3,[]),(170335871507,[]),(29,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_843 : safe 19219873985 19171138560 1 843 48 :=
  scan_sound 19219873985 19171138560 1 843 [(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(10844804401,[]),(3,[]),(65,[]),(2042686562527,[]),(3,[]),(1905476294363,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(2733645401401,[]),(3,[]),(41574351893,[]),(65,[]),(3,[]),(1535837914403,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(993063463279,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(2772546188605,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_939 : safe 19219873985 19171138560 1 939 48 :=
  scan_sound 19219873985 19171138560 1 939 [(3,[]),(1543513560569,[]),(23,[]),(3,[]),(2582774015015,[]),(13,[]),(3,[]),(2856940770029,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(2058035173267,[]),(3,[]),(90886762031,[]),(7,[]),(3,[]),(391729513013,[]),(11,[]),(3,[]),(3521625591107,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(1025021907169,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(3530197553557,[]),(3,[]),(845,[]),(5,[]),(3,[]),(474378034367,[]),(365,[]),(3,[]),(5,[]),(13,[]),(3,[]),(55429476947,[]),(2287881975133,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1035 : safe 19219873985 19171138560 1 1035 48 :=
  scan_sound 19219873985 19171138560 1 1035 [(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3891988367117,[]),(3870609614623,[]),(3,[]),(5,[]),(7,[]),(3,[]),(73029721505,[]),(95,[]),(3,[]),(11,[]),(2839741099897,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(3357078503035,[]),(3,[]),(65,[]),(4000992559105,[]),(3,[]),(1150794835997,[]),(7,[]),(3,[]),(115,[]),(5,[]),(3,[]),(278950064177,[]),(11,[]),(3,[]),(5,[]),(65,[]),(3,[]),(19,[]),(1844883704119,[]),(3,[]),(7,[]),(2765950883197,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1131 : safe 19219873985 19171138560 1 1131 26 :=
  scan_sound 19219873985 19171138560 1 1131 [(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(460669107515,[]),(146460986821,[]),(3,[]),(13,[]),(19,[]),(3,[]),(3579977342063,[]),(5,[]),(3,[]),(7,[]),(3660795677383,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3732286738889,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_75 : safe 19219873985 19171138560 2 75 48 :=
  scan_sound 19219873985 19171138560 2 75 [(3,[]),(7,[]),(395,[]),(3,[]),(95,[]),(5,[]),(3,[]),(18806989858453,[]),(7,[]),(3,[]),(5,[]),(34209394342021,[]),(3,[]),(19661459886157,[]),(37356250164757,[]),(3,[]),(65,[]),(11008152198013,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(56355274859845,[]),(3,[]),(44393923472989,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(86000069121013,[]),(3,[]),(5,[]),(61195104103453,[]),(3,[]),(7,[]),(95,[]),(3,[]),(77464303355029,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_171 : safe 19219873985 19171138560 2 171 48 :=
  scan_sound 19219873985 19171138560 2 171 [(3,[]),(52996466327293,[]),(5,[]),(3,[]),(106183026601405,[]),(4892321435053,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(29286547758277,[]),(3,[]),(95,[]),(34384475141077,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(143059901842693,[]),(3,[]),(365,[]),(125724306324301,[]),(3,[]),(131185477093621,[]),(5,[]),(3,[]),(95,[]),(203923759103461,[]),(3,[]),(5,[]),(13,[]),(3,[]),(213290473002253,[]),(11,[]),(3,[]),(236503382875717,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_267 : safe 19219873985 19171138560 2 267 48 :=
  scan_sound 19219873985 19171138560 2 267 [(3,[]),(65,[]),(213039063984613,[]),(3,[]),(5,[]),(95,[]),(3,[]),(98742972252949,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(47155354345165,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(34298245834429,[]),(3,[]),(95,[]),(154026635291605,[]),(3,[]),(228419799184093,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(101273958391213,[]),(3,[]),(5,[]),(280296090705445,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(119967211488277,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_3_75 : safe 19219873985 19171138560 3 75 19 :=
  scan_sound 19219873985 19171138560 3 75 [(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1313639157007517,[]),(7,[]),(3,[]),(5,[]),(2524747840308901,[]),(3,[]),(1727159529168329,[]),(65,[]),(3,[]),(2733225119367431,[]),(65,[]),(3,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 19219873985 19171138560 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=554) (join (join (join z_2_1_2_1_1_1_75 (join z_2_1_2_1_1_1_171 z_2_1_2_1_1_1_267)) (join z_2_1_2_1_1_1_363 (join z_2_1_2_1_1_1_459 z_2_1_2_1_1_1_555))) (join (join z_2_1_2_1_1_1_651 (join z_2_1_2_1_1_1_747 z_2_1_2_1_1_1_843)) (join z_2_1_2_1_1_1_939 (join z_2_1_2_1_1_1_1035 z_2_1_2_1_1_1_1131)))) (by decide)
  · exact block (n:=144) (join z_2_1_2_1_1_2_75 (join z_2_1_2_1_1_2_171 z_2_1_2_1_1_2_267)) (by decide)
  · exact block (n:=19) z_2_1_2_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 263285945 259069440 [73] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => wide 257911431709 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [73] := branch (takeCase (fun _ _ _ _ => wide 53116957531 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4045306618099 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [73] := branch (takeCase (fun _ _ _ _ => wide 108576717041083 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 73] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_75 : safe 442057101655 440970854400 1 75 48 :=
  scan_sound 442057101655 440970854400 1 75 [(3,[]),(7,[]),(5860996673549,[]),(3,[]),(1574736160657,[]),(5,[]),(3,[]),(5529469815739,[]),(7,[]),(3,[]),(5,[]),(2989502824163,[]),(3,[]),(7633591900231,[]),(65,[]),(3,[]),(6691211395273,[]),(5170276073519,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2490264857213,[]),(3,[]),(8123284014721,[]),(7,[]),(3,[]),(115,[]),(869247152489,[]),(3,[]),(11,[]),(5,[]),(3,[]),(5824362292279,[]),(95,[]),(3,[]),(5,[]),(13896476046623,[]),(3,[]),(7,[]),(1087543702817,[]),(3,[]),(2734543454533,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_171 : safe 442057101655 440970854400 1 171 48 :=
  scan_sound 442057101655 440970854400 1 171 [(3,[]),(11491747630447,[]),(5,[]),(3,[]),(6163734177649,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(15811225860541,[]),(2735386771907,[]),(3,[]),(6495027265063,[]),(3939927232229,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(8459113603601,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(8315560435037,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(11856393516589,[]),(9656710046771,[]),(3,[]),(5,[]),(13,[]),(3,[]),(20030263925401,[]),(11,[]),(3,[]),(19159065760003,[]),(7,[]),(3,[]),(21840629998117,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_267 : safe 442057101655 440970854400 1 267 48 :=
  scan_sound 442057101655 440970854400 1 267 [(3,[]),(11655398196559,[]),(23624970409421,[]),(3,[]),(5,[]),(23322102372023,[]),(3,[]),(7935589881211,[]),(21852830355257,[]),(3,[]),(7,[]),(17,[]),(3,[]),(370232663047,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(23286131737073,[]),(3,[]),(65,[]),(9504117328667,[]),(3,[]),(25802218094143,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(10834292194601,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(6260005097593,[]),(14161606522079,[]),(3,[]),(21377965341667,[]),(5,[]),(3,[]),(19921071467269,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_363 : safe 442057101655 440970854400 1 363 48 :=
  scan_sound 442057101655 440970854400 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(15612967377047,[]),(3,[]),(13,[]),(95,[]),(3,[]),(14561017079677,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(3956517691343,[]),(3,[]),(6602024841811,[]),(13,[]),(3,[]),(11,[]),(30050706586619,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11397884709409,[]),(18434046557831,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13086703815661,[]),(155,[]),(3,[]),(19,[]),(37923491975189,[]),(3,[]),(38167967026777,[]),(5,[]),(3,[]),(19198435638979,[]),(11,[]),(3,[]),(5,[]),(14958270295403,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_459 : safe 442057101655 440970854400 1 459 48 :=
  scan_sound 442057101655 440970854400 1 459 [(3,[]),(15389403110671,[]),(37637003860877,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(789879609949,[]),(13,[]),(3,[]),(5,[]),(24258647445893,[]),(3,[]),(15826451601481,[]),(17,[]),(3,[]),(7,[]),(22002588522929,[]),(3,[]),(15253206842197,[]),(5,[]),(3,[]),(12366242270719,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3138424699051,[]),(11536740624617,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(27114897216671,[]),(3,[]),(5,[]),(8565635945633,[]),(3,[]),(19,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_555 : safe 442057101655 440970854400 1 555 48 :=
  scan_sound 442057101655 440970854400 1 555 [(3,[]),(155,[]),(13,[]),(3,[]),(40847215228657,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(48186114555203,[]),(3,[]),(7,[]),(11,[]),(3,[]),(30751969075753,[]),(19,[]),(3,[]),(10403044190227,[]),(5,[]),(3,[]),(42240442443829,[]),(48917974361531,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(47270348038727,[]),(3,[]),(21648594664843,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(48949580788181,[]),(3,[]),(5,[]),(7,[]),(3,[]),(52300655774851,[]),(115,[]),(3,[]),(37660682007973,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_651 : safe 442057101655 440970854400 1 651 48 :=
  scan_sound 442057101655 440970854400 1 651 [(3,[]),(30676983977167,[]),(5,[]),(3,[]),(3681670684369,[]),(6016149024311,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(53196154386467,[]),(3,[]),(49221725963143,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(24089132798321,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(30784616007719,[]),(3,[]),(23,[]),(5,[]),(3,[]),(40327673018509,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(64713103660127,[]),(3,[]),(11,[]),(27631387989089,[]),(3,[]),(155,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_747 : safe 442057101655 440970854400 1 747 48 :=
  scan_sound 442057101655 440970854400 1 747 [(3,[]),(7,[]),(24969870995501,[]),(3,[]),(5,[]),(37659492618263,[]),(3,[]),(40939014722011,[]),(7,[]),(3,[]),(13,[]),(30366777510659,[]),(3,[]),(14258703300967,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(66377823410513,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1844554649419,[]),(41380356171401,[]),(3,[]),(5,[]),(19,[]),(3,[]),(7237507197271,[]),(49276643636117,[]),(3,[]),(115,[]),(38904373569599,[]),(3,[]),(7,[]),(5,[]),(3,[]),(63837231673189,[]),(29,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_1_843 : safe 442057101655 440970854400 1 843 34 :=
  scan_sound 442057101655 440970854400 1 843 [(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(49004940356087,[]),(3,[]),(65,[]),(14296900622969,[]),(3,[]),(38631498757597,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(41806852022063,[]),(3,[]),(2830821911731,[]),(65,[]),(3,[]),(7363566231253,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(68479321038953,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_2_75 : safe 442057101655 440970854400 2 75 46 :=
  scan_sound 442057101655 440970854400 2 75 [(3,[]),(7,[]),(149208300025571,[]),(3,[]),(95,[]),(5,[]),(3,[]),(504254330554931,[]),(7,[]),(3,[]),(5,[]),(732209734079939,[]),(3,[]),(39268720373051,[]),(34597436766899,[]),(3,[]),(65,[]),(815464036694411,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(586275428800259,[]),(3,[]),(1040101531854251,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(1621375991561171,[]),(3,[]),(5,[]),(444160768371179,[]),(3,[]),(7,[]),(95,[]),(3,[])] (by decide)

private lemma row_2_1_3_1_1 : certified 442057101655 440970854400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=418) (join (join (join z_2_1_3_1_1_1_75 z_2_1_3_1_1_1_171) (join z_2_1_3_1_1_1_267 z_2_1_3_1_1_1_363)) (join (join z_2_1_3_1_1_1_459 z_2_1_3_1_1_1_555) (join z_2_1_3_1_1_1_651 (join z_2_1_3_1_1_1_747 z_2_1_3_1_1_1_843)))) (by decide)
  · exact block (n:=46) z_2_1_3_1_1_2_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [73] := branch (takeCase row_2_1_3_1_1 (takeCase (fun _ _ _ _ => wide 6385186892267 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [73] := branch (takeCase (fun _ _ _ _ => wide 1152192880541 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 73] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (capEnd (by decide)))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [73] := branch (takeCase (fun _ _ _ _ => wide 293376397045 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 79702124374861 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [73] := branch (takeCase (fun _ _ _ _ => wide 903055127179 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 73] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (capEnd (by decide))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [73] := branch (takeCase (fun _ _ _ _ => common 845 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 73] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 31, 73] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_75 : safe 15877287205 15849990144 1 75 48 :=
  scan_sound 15877287205 15849990144 1 75 [(3,[]),(7,[]),(13215893327,[]),(3,[]),(657272557819,[]),(5,[]),(3,[]),(123571341385,[]),(7,[]),(3,[]),(5,[]),(1040522612993,[]),(3,[]),(1430872934221,[]),(13,[]),(3,[]),(214770485347,[]),(222753588293,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(1412448405835,[]),(7,[]),(3,[]),(23,[]),(95541352259,[]),(3,[]),(11,[]),(5,[]),(3,[]),(452934323869,[]),(19,[]),(3,[]),(5,[]),(533233147541,[]),(3,[]),(7,[]),(2207511855659,[]),(3,[]),(1123913410231,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_171 : safe 15877287205 15849990144 1 171 48 :=
  scan_sound 15877287205 15849990144 1 171 [(3,[]),(231782839813,[]),(5,[]),(3,[]),(545972041627,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1707639023071,[]),(1708503373985,[]),(3,[]),(1337503514605,[]),(431523632279,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1741385913467,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3070624351679,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(69094752943,[]),(1473843300209,[]),(3,[]),(5,[]),(13,[]),(3,[]),(530303479891,[]),(11,[]),(3,[]),(2108719140961,[]),(7,[]),(3,[]),(2612769691735,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_267 : safe 15877287205 15849990144 1 267 48 :=
  scan_sound 15877287205 15849990144 1 267 [(3,[]),(689967809701,[]),(3846217741967,[]),(3,[]),(5,[]),(2880456534557,[]),(3,[]),(1057147585417,[]),(3430199479091,[]),(3,[]),(7,[]),(17,[]),(3,[]),(31693004941,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(475493047067,[]),(3,[]),(13,[]),(1180792416617,[]),(3,[]),(5022790429429,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(378382411907,[]),(3,[]),(5,[]),(169,[]),(3,[]),(11,[]),(7,[]),(3,[]),(2992673229043,[]),(982239378389,[]),(3,[]),(4941868474369,[]),(5,[]),(3,[]),(38581748215,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_363 : safe 15877287205 15849990144 1 363 48 :=
  scan_sound 15877287205 15849990144 1 363 [(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(552152086205,[]),(3,[]),(13,[]),(95,[]),(3,[]),(64967208223,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(2881020012581,[]),(3,[]),(4868985391825,[]),(13,[]),(3,[]),(11,[]),(790789376777,[]),(3,[]),(7,[]),(5,[]),(3,[]),(304965577003,[]),(538744216589,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1634052014575,[]),(31,[]),(3,[]),(19,[]),(767799195047,[]),(3,[]),(1657195936147,[]),(5,[]),(3,[]),(201138530209,[]),(11,[]),(3,[]),(5,[]),(1195716009689,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_459 : safe 15877287205 15849990144 1 459 48 :=
  scan_sound 15877287205 15849990144 1 459 [(3,[]),(3911814392293,[]),(5090136049103,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(369608238271,[]),(13,[]),(3,[]),(5,[]),(7567438530935,[]),(3,[]),(3655177882339,[]),(17,[]),(3,[]),(7,[]),(297874075739,[]),(3,[]),(4767030149479,[]),(5,[]),(3,[]),(67942307893,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(172246833817,[]),(4725596404163,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(2156473809173,[]),(3,[]),(5,[]),(8026813758635,[]),(3,[]),(19,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_555 : safe 15877287205 15849990144 1 555 48 :=
  scan_sound 15877287205 15849990144 1 555 [(3,[]),(31,[]),(13,[]),(3,[]),(7958605808155,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(6134464567073,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5699782582147,[]),(19,[]),(3,[]),(5890045336081,[]),(5,[]),(3,[]),(1855900776199,[]),(8801356351049,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(894111933773,[]),(3,[]),(4433883719737,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(2910818564327,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1807884766945,[]),(23,[]),(3,[]),(4580913467095,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_651 : safe 15877287205 15849990144 1 651 48 :=
  scan_sound 15877287205 15849990144 1 651 [(3,[]),(5471762992933,[]),(5,[]),(3,[]),(1315762544827,[]),(3141364243613,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(9238445156033,[]),(3,[]),(7162506855181,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(3283903972763,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(1537423805933,[]),(3,[]),(23,[]),(5,[]),(3,[]),(846197048527,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(6232308479573,[]),(3,[]),(11,[]),(1482260859371,[]),(3,[]),(31,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_747 : safe 15877287205 15849990144 1 747 48 :=
  scan_sound 15877287205 15849990144 1 747 [(3,[]),(7,[]),(6541632225455,[]),(3,[]),(5,[]),(4949046798653,[]),(3,[]),(7188061569961,[]),(7,[]),(3,[]),(13,[]),(510412369505,[]),(3,[]),(10937556790189,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(6080875324475,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2324205546361,[]),(8374147266467,[]),(3,[]),(5,[]),(19,[]),(3,[]),(12113560014589,[]),(7065241361447,[]),(3,[]),(23,[]),(354203707637,[]),(3,[]),(7,[]),(5,[]),(3,[]),(233232341527,[]),(29,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_843 : safe 15877287205 15849990144 1 843 48 :=
  scan_sound 15877287205 15849990144 1 843 [(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(11701601230301,[]),(3,[]),(13,[]),(1876570027763,[]),(3,[]),(5711467197247,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(9398047811909,[]),(3,[]),(10277124093169,[]),(13,[]),(3,[]),(1470312114151,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(2758804741187,[]),(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(13079504413433,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_939 : safe 15877287205 15849990144 1 939 48 :=
  scan_sound 15877287205 15849990144 1 939 [(3,[]),(14773401393925,[]),(23,[]),(3,[]),(1685653499035,[]),(13,[]),(3,[]),(2770835586793,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(13472948453783,[]),(3,[]),(6135723328003,[]),(7,[]),(3,[]),(10788406450321,[]),(11,[]),(3,[]),(11813448662407,[]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(1695326885837,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(486556542065,[]),(3,[]),(169,[]),(5,[]),(3,[]),(735194887507,[]),(73,[]),(3,[]),(5,[]),(13,[]),(3,[]),(10302676092247,[]),(12089934743705,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1035 : safe 15877287205 15849990144 1 1035 48 :=
  scan_sound 15877287205 15849990144 1 1035 [(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3261832343689,[]),(4639023239219,[]),(3,[]),(5,[]),(7,[]),(3,[]),(12305416529293,[]),(19,[]),(3,[]),(11,[]),(900022505093,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(4591887536735,[]),(3,[]),(13,[]),(13063725322349,[]),(3,[]),(11647761450073,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(312967574749,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(12403892782187,[]),(3,[]),(7,[]),(2381764556345,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1131 : safe 15877287205 15849990144 1 1131 48 :=
  scan_sound 15877287205 15849990144 1 1131 [(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(9846573943327,[]),(4834451422433,[]),(3,[]),(13,[]),(19,[]),(3,[]),(1920123016003,[]),(5,[]),(3,[]),(7,[]),(8302063374011,[]),(3,[]),(5,[]),(11,[]),(3,[]),(15071983393429,[]),(7,[]),(3,[]),(14602098802219,[]),(29,[]),(3,[]),(7044940259833,[]),(5,[]),(3,[]),(11,[]),(12101261214641,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(17131211240309,[]),(3,[]),(6484662981793,[]),(23,[]),(3,[]),(10246660558999,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1227 : safe 15877287205 15849990144 1 1227 48 :=
  scan_sound 15877287205 15849990144 1 1227 [(3,[]),(1802925043429,[]),(7122038833871,[]),(3,[]),(5,[]),(3996399743069,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(1573297065089,[]),(3,[]),(7,[]),(5,[]),(3,[]),(2764292050915,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(4789227449653,[]),(2040322152863,[]),(3,[]),(9738563434699,[]),(5,[]),(3,[]),(994649851801,[]),(19,[]),(3,[]),(5,[]),(14835100378961,[]),(3,[]),(31,[]),(2537480890439,[]),(3,[]),(7571733972787,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(676416907831,[]),(11075338045817,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1323 : safe 15877287205 15849990144 1 1323 48 :=
  scan_sound 15877287205 15849990144 1 1323 [(3,[]),(5,[]),(2057296125551,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(2044728747793,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(14160515925973,[]),(5,[]),(3,[]),(7,[]),(20908212890189,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(2161873749479,[]),(3,[]),(23,[]),(5,[]),(3,[]),(3820847344609,[]),(17,[]),(3,[]),(5,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1419 : safe 15877287205 15849990144 1 1419 48 :=
  scan_sound 15877287205 15849990144 1 1419 [(3,[]),(7,[]),(8096146797071,[]),(3,[]),(10254642296251,[]),(65,[]),(3,[]),(19087921596169,[]),(5,[]),(3,[]),(1512455526655,[]),(11,[]),(3,[]),(5,[]),(16948797239735,[]),(3,[]),(2645079028003,[]),(11721988069637,[]),(3,[]),(31,[]),(365,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(7,[]),(3,[]),(247,[]),(9764169691139,[]),(3,[]),(31,[]),(917765215889,[]),(3,[]),(18827599984477,[]),(5,[]),(3,[]),(4030463975539,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(23796865451383,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1515 : safe 15877287205 15849990144 1 1515 48 :=
  scan_sound 15877287205 15849990144 1 1515 [(3,[]),(37,[]),(7,[]),(3,[]),(23924700195931,[]),(5,[]),(3,[]),(11,[]),(18428992365395,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(17786851451735,[]),(3,[]),(7,[]),(155,[]),(3,[]),(17277733078609,[]),(5,[]),(3,[]),(65,[]),(7,[]),(3,[]),(5,[]),(4395210066047,[]),(3,[]),(17343398926507,[]),(11,[]),(3,[]),(19,[]),(3380453285027,[]),(3,[]),(4676636925295,[]),(5,[]),(3,[]),(7,[]),(37,[]),(3,[]),(5,[]),(16502131101173,[]),(3,[]),(5433803027233,[]),(7,[]),(3,[]),(12336696035095,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1611 : safe 15877287205 15849990144 1 1611 48 :=
  scan_sound 15877287205 15849990144 1 1611 [(3,[]),(3148300061029,[]),(5,[]),(3,[]),(2055876582139,[]),(8403192218333,[]),(3,[]),(5,[]),(19132544252915,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(11,[]),(3,[]),(31,[]),(5,[]),(3,[]),(17,[]),(13,[]),(3,[]),(5,[]),(9630728263721,[]),(3,[]),(11,[]),(13,[]),(3,[]),(17540813001547,[]),(53484182573,[]),(3,[]),(7,[]),(5,[]),(3,[]),(23,[]),(41,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19,[]),(20613992294549,[]),(3,[]),(9364886549185,[]),(1585352313899,[]),(3,[]),(13,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1707 : safe 15877287205 15849990144 1 1707 19 :=
  scan_sound 15877287205 15849990144 1 1707 [(3,[]),(95,[]),(29,[]),(3,[]),(5,[]),(17,[]),(3,[]),(16648272190441,[]),(7846231485587,[]),(3,[]),(11,[]),(7,[]),(3,[]),(23499872840173,[]),(5,[]),(3,[]),(37,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_75 : safe 15877287205 15849990144 2 75 48 :=
  scan_sound 15877287205 15849990144 2 75 [(3,[]),(7,[]),(4984688240897,[]),(3,[]),(19,[]),(5,[]),(3,[]),(103396216844657,[]),(7,[]),(3,[]),(5,[]),(53494966459553,[]),(3,[]),(62052754718921,[]),(104713995792113,[]),(3,[]),(13,[]),(15408524856377,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(255659749796249,[]),(7,[]),(3,[]),(73,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(216017587252049,[]),(3,[]),(5,[]),(59213911799897,[]),(3,[]),(7,[]),(19,[]),(3,[]),(415325919966065,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_171 : safe 15877287205 15849990144 2 171 48 :=
  scan_sound 15877287205 15849990144 2 171 [(3,[]),(307860828984761,[]),(5,[]),(3,[]),(490146817124729,[]),(313158345000617,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5239,[]),(18755038101473,[]),(3,[]),(19,[]),(363030024125873,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(682037850445601,[]),(3,[]),(73,[]),(603054132839369,[]),(3,[]),(114394256537681,[]),(5,[]),(3,[]),(19,[]),(904275017961089,[]),(3,[]),(5,[]),(13,[]),(3,[]),(31432580071049,[]),(11,[]),(3,[]),(269283194304353,[]),(7,[]),(3,[]),(13,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_267 : safe 15877287205 15849990144 2 267 48 :=
  scan_sound 15877287205 15849990144 2 267 [(3,[]),(13,[]),(453206234862209,[]),(3,[]),(5,[]),(19,[]),(3,[]),(896456247532529,[]),(73,[]),(3,[]),(7,[]),(17,[]),(3,[]),(264525083609417,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(980354364794489,[]),(3,[]),(19,[]),(767403579652529,[]),(3,[]),(434580274539545,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1553043560653481,[]),(3,[]),(5,[]),(1621151602025921,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(1076169758052593,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_363 : safe 15877287205 15849990144 2 363 9 :=
  scan_sound 15877287205 15849990144 2 363 [(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(949,[]),(3,[]),(13,[]),(2009862789256073,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_75 : safe 15877287205 15849990144 3 75 21 :=
  scan_sound 15877287205 15849990144 3 75 [(3,[]),(7,[]),(1224201574088111,[]),(3,[]),(65,[]),(5,[]),(3,[]),(2016216058965721,[]),(7,[]),(3,[]),(5,[]),(1319478031567937,[]),(3,[]),(33728465594005,[]),(65,[]),(3,[]),(1193577655314427,[]),(65,[]),(3,[]),(95,[]),(5,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 15877287205 15849990144 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=835) (join (join (join (join z_2_2_1_1_1_1_75 z_2_2_1_1_1_1_171) (join z_2_2_1_1_1_1_267 z_2_2_1_1_1_1_363)) (join (join z_2_2_1_1_1_1_459 z_2_2_1_1_1_1_555) (join z_2_2_1_1_1_1_651 (join z_2_2_1_1_1_1_747 z_2_2_1_1_1_1_843)))) (join (join (join z_2_2_1_1_1_1_939 z_2_2_1_1_1_1_1035) (join z_2_2_1_1_1_1_1131 z_2_2_1_1_1_1_1227)) (join (join z_2_2_1_1_1_1_1323 z_2_2_1_1_1_1_1419) (join z_2_2_1_1_1_1_1515 (join z_2_2_1_1_1_1_1611 z_2_2_1_1_1_1_1707))))) (by decide)
  · exact block (n:=153) (join (join z_2_2_1_1_1_2_75 z_2_2_1_1_1_2_171) (join z_2_2_1_1_1_2_267 z_2_2_1_1_1_2_363)) (by decide)
  · exact block (n:=21) z_2_2_1_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 217497085 214189056 [73] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 265234879577 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [73] := branch (takeCase (fun _ _ _ _ => wide 223287914687 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 14063707457159 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [73] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [73] := branch (takeCase (fun _ _ _ _ => wide 12602491890815 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 73] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 73] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 73] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 73] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 31, 73] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [73] := branch (takeCase (fun _ _ _ _ => wide 27327213371 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1092569570147 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [73] := branch (takeCase (fun _ _ _ _ => wide 1078673136485 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 95789390030141 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 73] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 73] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 73] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 73] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [73] := branch (takeCase (fun _ _ _ _ => wide 1007615967545 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 413711970756977 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [73] := branch (takeCase (fun _ _ _ _ => wide 28657433711399 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 73] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 73] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 73] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [73] := branch (takeCase (fun _ _ _ _ => wide 6267089040131 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 73] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 73] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 31, 73] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_75 : safe 10863407035 10820812800 1 75 48 :=
  scan_sound 10863407035 10820812800 1 75 [(3,[]),(7,[]),(34017292817,[]),(3,[]),(89219765221,[]),(5,[]),(3,[]),(116032134487,[]),(7,[]),(3,[]),(5,[]),(86025639839,[]),(3,[]),(218210967763,[]),(65,[]),(3,[]),(193717992829,[]),(233451227,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(142489791809,[]),(3,[]),(36902407573,[]),(7,[]),(3,[]),(115,[]),(293045639837,[]),(3,[]),(11,[]),(5,[]),(3,[]),(175627717507,[]),(95,[]),(3,[]),(5,[]),(246077109899,[]),(3,[]),(7,[]),(193549926581,[]),(3,[]),(191298466729,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_171 : safe 10863407035 10820812800 1 171 48 :=
  scan_sound 10863407035 10820812800 1 171 [(3,[]),(206730790171,[]),(5,[]),(3,[]),(211117781317,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(219472801153,[]),(228994839551,[]),(3,[]),(83268164659,[]),(130956390857,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(324088553573,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(160650328481,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(5448962737,[]),(57595082543,[]),(3,[]),(5,[]),(13,[]),(3,[]),(357593443213,[]),(11,[]),(3,[]),(460097238079,[]),(7,[]),(3,[]),(259516483081,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_267 : safe 10863407035 10820812800 1 267 48 :=
  scan_sound 10863407035 10820812800 1 267 [(3,[]),(177411111547,[]),(16432925393,[]),(3,[]),(5,[]),(15748837379,[]),(3,[]),(506566208023,[]),(139284569261,[]),(3,[]),(7,[]),(17,[]),(3,[]),(212337274771,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(356316732869,[]),(3,[]),(65,[]),(339170308151,[]),(3,[]),(491433924139,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(247419081053,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(205076281069,[]),(32504344907,[]),(3,[]),(646794975391,[]),(5,[]),(3,[]),(648897667177,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_363 : safe 10863407035 10820812800 1 363 48 :=
  scan_sound 10863407035 10820812800 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(665098549091,[]),(3,[]),(13,[]),(95,[]),(3,[]),(662752226881,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(369171015419,[]),(3,[]),(660494630863,[]),(13,[]),(3,[]),(11,[]),(798262514327,[]),(3,[]),(7,[]),(5,[]),(3,[]),(586037442997,[]),(720227943443,[]),(3,[]),(5,[]),(7,[]),(3,[]),(644617952113,[]),(155,[]),(3,[]),(19,[]),(382360484537,[]),(3,[]),(956382800461,[]),(5,[]),(3,[]),(635954148607,[]),(11,[]),(3,[]),(5,[]),(116636324039,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_459 : safe 10863407035 10820812800 1 459 48 :=
  scan_sound 10863407035 10820812800 1 459 [(3,[]),(707928829243,[]),(198157632401,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(12477856417,[]),(13,[]),(3,[]),(5,[]),(223765334249,[]),(3,[]),(243522317053,[]),(17,[]),(3,[]),(7,[]),(70874189957,[]),(3,[]),(310717630201,[]),(5,[]),(3,[]),(947094331627,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(64309099783,[]),(1129675302941,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(897202424843,[]),(3,[]),(5,[]),(396187178549,[]),(3,[]),(19,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_555 : safe 10863407035 10820812800 1 555 48 :=
  scan_sound 10863407035 10820812800 1 555 [(3,[]),(155,[]),(13,[]),(3,[]),(419769726661,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(878964151679,[]),(3,[]),(7,[]),(11,[]),(3,[]),(763930057309,[]),(19,[]),(3,[]),(233604589711,[]),(5,[]),(3,[]),(614353933657,[]),(872469921623,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(10548114131,[]),(3,[]),(653695501159,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1347150921593,[]),(3,[]),(5,[]),(7,[]),(3,[]),(120415753663,[]),(115,[]),(3,[]),(704686645129,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_651 : safe 10863407035 10820812800 1 651 48 :=
  scan_sound 10863407035 10820812800 1 651 [(3,[]),(357003165691,[]),(5,[]),(3,[]),(804522531877,[]),(1326516264323,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1057866320351,[]),(3,[]),(1395535637779,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(449625154373,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(425756274227,[]),(3,[]),(23,[]),(5,[]),(3,[]),(683748222097,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(1102015661771,[]),(3,[]),(11,[]),(1348697198837,[]),(3,[]),(155,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_747 : safe 10863407035 10820812800 1 747 9 :=
  scan_sound 10863407035 10820812800 1 747 [(3,[]),(7,[]),(957216183473,[]),(3,[]),(5,[]),(214648784099,[]),(3,[]),(974714240503,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_75 : safe 10863407035 10820812800 2 75 48 :=
  scan_sound 10863407035 10820812800 2 75 [(3,[]),(7,[]),(6853347225503,[]),(3,[]),(95,[]),(5,[]),(3,[]),(269173560623,[]),(7,[]),(3,[]),(5,[]),(17444884912127,[]),(3,[]),(3579435506903,[]),(23138547765167,[]),(3,[]),(65,[]),(1290081283943,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8346644017727,[]),(3,[]),(5368809074183,[]),(7,[]),(3,[]),(365,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(39888709191503,[]),(3,[]),(5,[]),(21577509947207,[]),(3,[]),(7,[]),(95,[]),(3,[]),(40243813098287,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_171 : safe 10863407035 10820812800 2 171 48 :=
  scan_sound 10863407035 10820812800 2 171 [(3,[]),(19721857347047,[]),(5,[]),(3,[]),(41118527066663,[]),(38405167008503,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(10908711576767,[]),(3,[]),(95,[]),(42250070329583,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(91047252809087,[]),(3,[]),(365,[]),(28200144638423,[]),(3,[]),(12562240004687,[]),(5,[]),(3,[]),(95,[]),(36595096402463,[]),(3,[]),(5,[]),(13,[]),(3,[]),(36374453088023,[]),(11,[]),(3,[]),(106290053444927,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_267 : safe 10863407035 10820812800 2 267 48 :=
  scan_sound 10863407035 10820812800 2 267 [(3,[]),(65,[]),(128128171013663,[]),(3,[]),(5,[]),(95,[]),(3,[]),(72185411680943,[]),(365,[]),(3,[]),(7,[]),(17,[]),(3,[]),(51526200089687,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(22335275963687,[]),(3,[]),(95,[]),(6597084638447,[]),(3,[]),(45954224298887,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(33091381475063,[]),(3,[]),(5,[]),(26557251142367,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(156887407107503,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_363 : safe 10863407035 10820812800 2 363 28 :=
  scan_sound 10863407035 10820812800 2 363 [(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(4745,[]),(3,[]),(13,[]),(98389270632983,[]),(3,[]),(134487933907007,[]),(5,[]),(3,[]),(110257668986903,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(331018157783903,[]),(13,[]),(3,[]),(11,[]),(358586766193583,[]),(3,[]),(7,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_75 : safe 10863407035 10820812800 3 75 26 :=
  scan_sound 10863407035 10820812800 3 75 [(3,[]),(7,[]),(838398869845937,[]),(3,[]),(65,[]),(5,[]),(3,[]),(445252139471047,[]),(7,[]),(3,[]),(5,[]),(329128537322591,[]),(3,[]),(951529286905483,[]),(65,[]),(3,[]),(495730505014501,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 10863407035 10820812800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=345) (join (join (join z_3_1_1_1_1_1_75 z_3_1_1_1_1_1_171) (join z_3_1_1_1_1_1_267 z_3_1_1_1_1_1_363)) (join (join z_3_1_1_1_1_1_459 z_3_1_1_1_1_1_555) (join z_3_1_1_1_1_1_651 z_3_1_1_1_1_1_747))) (by decide)
  · exact block (n:=172) (join (join z_3_1_1_1_1_2_75 z_3_1_1_1_1_2_171) (join z_3_1_1_1_1_2_267 z_3_1_1_1_1_2_363)) (by decide)
  · exact block (n:=26) z_3_1_1_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 148813795 146227200 [73] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 29459408711 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [73] := branch (takeCase (fun _ _ _ _ => wide 46453695713 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 388496575961 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [73] := branch (takeCase (fun _ _ _ _ => wide 17692172483873 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 73] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (capEnd (by decide))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [73] := branch (takeCase (fun _ _ _ _ => wide 36027000601 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3549991991377 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [73] := branch (takeCase (fun _ _ _ _ => wide 1385544444871 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 95001423003727 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 73] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [73] := branch (takeCase (fun _ _ _ _ => wide 855199141967 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 44023882808279 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [73] := branch (takeCase (fun _ _ _ _ => wide 24752969787857 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 73] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [73] := branch (takeCase (fun _ _ _ _ => wide 4975656471689 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 73] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 31, 73] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [73] := branch (takeCase (fun _ _ _ _ => wide 27998338469 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 606574385789 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [73] := branch (takeCase (fun _ _ _ _ => wide 1089145879739 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 64783303772003 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 73] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 73] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 73] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 73] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [73] := branch (takeCase (fun _ _ _ _ => wide 65834652263 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 45188330052911 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [73] := branch (takeCase (fun _ _ _ _ => wide 1999388310713 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 73] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 73] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 73] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [73] := branch (takeCase (fun _ _ _ _ => wide 13064789718749 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 73] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 73] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 73] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [73] := branch (takeCase (fun _ _ _ _ => wide 19581264251 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1611058174883 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [73] := branch (takeCase (fun _ _ _ _ => wide 138896003621 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8637520011005 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [73] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 73] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [73] := branch (takeCase (fun _ _ _ _ => wide 165634924605 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 15808030877269 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [73] := branch (takeCase (fun _ _ _ _ => wide 12896399638627 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 73] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [73] := branch (takeCase (fun _ _ _ _ => wide 12550171762379 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 73] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 73] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [73] := branch (takeCase (fun _ _ _ _ => wide 1640265856505 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 117906087783473 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [73] := branch (takeCase (fun _ _ _ _ => wide 78973734773351 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 73] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [73] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 73] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 73] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [73] := branch (takeCase (fun _ _ _ _ => wide 3920096807747 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 73] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 73] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 73] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [73] := branch (takeCase (fun _ _ _ _ => wide 300397804967 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 20500816408175 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [73] := branch (takeCase (fun _ _ _ _ => wide 4928594994041 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 73] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [73] := branch (takeCase (fun _ _ _ _ => wide 8394973759729 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 73] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 73] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [73] := branch (takeCase (fun _ _ _ _ => wide 9847914657437 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 73] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 73] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [73] := branch (takeCase (fun _ _ _ _ => wide 8502384202895 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 73] := branch (takeCase row_5_3_1_1 (capEnd (by decide)))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 73] := branch (takeCase row_5_3_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 73] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (capEnd (by decide)))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [73] := branch (takeCase (fun _ _ _ _ => wide 4110673195907 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [73] := branch (takeCase (fun _ _ _ _ => wide 132922776975389 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 73] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (capEnd (by decide))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [73] := branch (takeCase (fun _ _ _ _ => wide 54342458212213 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 73] := branch (takeCase row_6_1_2_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 73] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (capEnd (by decide))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [73] := branch (takeCase (fun _ _ _ _ => wide 302648663129297 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 73] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 73] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 73] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [73] := branch (takeCase (fun _ _ _ _ => wide 13467368320463 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 73] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 73] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 73] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 31, 73] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
private def start : Finset ℕ := {1,3,5,13,15,19,23,39,31}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 149 at hi
  have u : i ≤ 118 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{1,5,31},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{1,3,39},by decide,by decide⟩
  · exact ⟨{5,39},by decide,by decide⟩
  · exact ⟨{1,5,39},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{1,15,31},by decide,by decide⟩
  · exact ⟨{1,3,5,39},by decide,by decide⟩
  · exact ⟨{3,15,31},by decide,by decide⟩
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{1,19,31},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{1,13,39},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{1,3,13,39},by decide,by decide⟩
  · exact ⟨{3,15,39},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{1,19,39},by decide,by decide⟩
  · exact ⟨{1,5,15,39},by decide,by decide⟩
  · exact ⟨{3,19,39},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{1,23,39},by decide,by decide⟩
  · exact ⟨{1,5,19,39},by decide,by decide⟩
  · exact ⟨{3,23,39},by decide,by decide⟩
  · exact ⟨{1,3,23,39},by decide,by decide⟩
  · exact ⟨{5,23,39},by decide,by decide⟩
  · exact ⟨{1,5,23,39},by decide,by decide⟩
  · exact ⟨{15,23,31},by decide,by decide⟩
  · exact ⟨{39,31},by decide,by decide⟩
  · exact ⟨{1,39,31},by decide,by decide⟩
  · exact ⟨{1,13,19,39},by decide,by decide⟩
  · exact ⟨{3,39,31},by decide,by decide⟩
  · exact ⟨{1,3,39,31},by decide,by decide⟩
  · exact ⟨{5,39,31},by decide,by decide⟩
  · exact ⟨{1,5,39,31},by decide,by decide⟩
  · exact ⟨{15,23,39},by decide,by decide⟩
  · exact ⟨{1,15,23,39},by decide,by decide⟩
  · exact ⟨{1,3,5,39,31},by decide,by decide⟩
  · exact ⟨{3,15,23,39},by decide,by decide⟩
  · exact ⟨{19,23,39},by decide,by decide⟩
  · exact ⟨{1,19,23,39},by decide,by decide⟩
  · exact ⟨{13,39,31},by decide,by decide⟩
  · exact ⟨{1,13,39,31},by decide,by decide⟩
  · exact ⟨{15,39,31},by decide,by decide⟩
  · exact ⟨{1,15,39,31},by decide,by decide⟩
  · exact ⟨{1,3,13,39,31},by decide,by decide⟩
  · exact ⟨{3,15,39,31},by decide,by decide⟩
  · exact ⟨{19,39,31},by decide,by decide⟩
  · exact ⟨{1,19,39,31},by decide,by decide⟩
  · exact ⟨{1,5,15,39,31},by decide,by decide⟩
  · exact ⟨{3,19,39,31},by decide,by decide⟩
  · exact ⟨{23,39,31},by decide,by decide⟩
  · exact ⟨{1,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,19,39,31},by decide,by decide⟩
  · exact ⟨{3,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,23,39,31},by decide,by decide⟩
  · exact ⟨{5,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,15,19,23,39},by decide,by decide⟩
  · exact ⟨{3,5,23,39,31},by decide,by decide⟩
  · exact ⟨{13,19,39,31},by decide,by decide⟩
  · exact ⟨{1,13,19,39,31},by decide,by decide⟩
  · exact ⟨{15,19,39,31},by decide,by decide⟩
  · exact ⟨{1,15,19,39,31},by decide,by decide⟩
  · exact ⟨{13,23,39,31},by decide,by decide⟩
  · exact ⟨{1,13,23,39,31},by decide,by decide⟩
  · exact ⟨{15,23,39,31},by decide,by decide⟩
  · exact ⟨{1,15,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,13,23,39,31},by decide,by decide⟩
  · exact ⟨{3,15,23,39,31},by decide,by decide⟩
  · exact ⟨{19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39,31},by decide,by decide⟩
  · exact ⟨{3,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,19,23,39,31},by decide,by decide⟩
  · exact ⟨{5,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,19,23,39,31},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 73, 93, 95, 115, 155, 195, 219, 247, 285, 299, 345, 365, 403, 437, 465, 589, 713, 741, 897, 949, 1095, 1209, 1235, 1311, 1387, 1495, 1679, 1767, 2015, 2139, 2185, 2263, 2847, 2945, 3565, 3705, 4161, 4485, 4745, 5037, 5681, 6045, 6555, 6789, 6935, 7657, 8395, 8835, 9269, 10695, 11315, 13547, 14235, 17043, 18031, 20805, 21827, 22971, 25185, 27807, 28405, 29419, 31901, 33945, 38285, 40641, 42997, 46345, 52049, 54093, 65481, 67735, 85215, 88257, 90155, 95703, 109135, 114855, 128991, 139035, 147095, 156147, 159505, 176111, 203205, 214985, 260245, 270465, 327405, 414713, 441285, 478515, 528333, 558961, 644955, 676637, 780735, 880555, 988931, 1244139, 1676883, 2029911, 2073565, 2641665, 2794805, 2966793, 3383185, 4944655, 6220695, 8384415, 10149555, 12856103, 14833965, 38568309, 64280515]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 192841545 31 31 189069495 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*31^g*73^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*31^g*73^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 73 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 192841545 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 73))
  have ml : 75^3 ≤ m := by
    change 75*(75*75) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 75 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 75 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 75^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 75) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 192841545*75^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 75 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 75) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=73) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*31^g*73^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (73^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 13),
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 31),
        sigSum (by norm_num : Nat.Prime 73)]
      ring
    rw [sig_mul copV,sv]; unfold m; rw [sig_mul copP]
  have mult : 12 ∣ sig (3*N*m) := by
    rw [sigV]
    have x : 2 ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
  have ne : sig (3*N*m) ≠ 2*(3*N*m)+30 := by
    intro eq
    rw [sigV] at eq
    have lim : 3*N*75^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*73^(h-1)*m
  have en : 3*N*m = 192841545*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel hd0,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [em,en] at hw hd
  rw [en] at mult top ne
  have small : M < 3000000*3000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have chain : p*q*r ≤ M := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) (Nat.mul_le_mul
      (Nat.le_self_pow hb.ne' _) (Nat.le_self_pow hc.ne' _))).trans dm
  have pl : 0 < p := by omega
  have ql : 0 < q := by omega
  have pq : 75*75 ≤ p*q := Nat.mul_le_mul hp (by omega)
  have dr : p*q ∣ M := dvd_mul_of_dvd_right
    (show p*q ∣ p^a*(q^b*r^c) from Nat.mul_dvd_mul (dvd_pow_self _ ha.ne')
        (dvd_mul_of_dvd_left (dvd_pow_self _ hb.ne') _)) _
  obtain ⟨t,dt,tp,tu,le⟩ : ∃ t, t ∣ M ∧ 0 < t ∧ t ≤ 3000000 ∧ r ≤ 3000000*t := by
    by_cases hq : p*q ≤ 3000000
    · refine ⟨p*q,dr,by omega,hq,?_⟩
      have hh := (Nat.mul_le_mul_right r pq).trans chain
      clear * - hh pq top;omega
    · refine ⟨1,one_dvd _,by decide,by decide,?_⟩
      have hh := (Nat.mul_le_mul_right r (show 3000000 ≤ p*q by omega)).trans chain
      clear * - hh small;omega
  have bound : bounded (3000000*t) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 13) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 73) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (38568309*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 192841545*M = 38568309*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (38568309*M) := (show Odd 38568309 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 73 by decide).pow).mul
      ((P.odd_of_ne_two (by omega)).pow.mul ((Q.odd_of_ne_two (by omega)).pow.mul (R.odd_of_ne_two (by omega)).pow)))
  have tight : E < 50 := by omega
  rcases smallB pos h6 tight hE oddN mult ne with rfl|rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩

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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (73, 1, false)] 75 3 (10 ^ 21) := by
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
  have eq1 : 1 = e1 := g1 rfl
  subst e0 e1
  intro n top hw hd
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*73^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := caseJ
