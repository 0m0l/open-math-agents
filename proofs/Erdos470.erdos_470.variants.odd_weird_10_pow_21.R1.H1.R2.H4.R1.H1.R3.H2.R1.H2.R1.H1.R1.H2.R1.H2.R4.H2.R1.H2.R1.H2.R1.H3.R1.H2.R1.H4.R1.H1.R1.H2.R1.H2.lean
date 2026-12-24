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
    81 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 81 n)
    (cap : 10^21 ≤ 3*(N*(81+2*n)^a)*(81+2*n)^2 ∨
      D*(81+2*n)^3 ≤ N*(80+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 81+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (80+2*n) (by omega)
      rw [show 80+2*n+1 = 81+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (80+2*n)^3*z) eq
      have pos : 0 < (80+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-40) (by omega)
  rw [show 81+2*(k-40)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 81 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*81^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*81^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*81^3) :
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
private lemma z_1_1_1_1_1_1_81 : safe 69563845 68812800 1 81 48 :=
  scan_sound 69563845 68812800 1 81 [(3,[]),(134889883,[(67,0),(4,304),(4,304),(4,304),(11,0),(4,304),(29,0),(4,304),(4,304),(59,0),(4,304),(4,304),(4,304),(23,0),(4,304),(11,0),(17,0),(13,0),(4,304),(4,304),(4,304),(4,304),(4,304),(19,0),(53,0),(41,0),(11,0),(4,304),(37,0),(4,304),(13,0),(4,304),(4,304),(17,0),(4,304),(29,0),(23,0),(11,0),(4,304),(4,304),(4,304),(4,304),(19,0),(13,0),(47,0),(4,304),(4,304),(4,304),(11,0),(4,304)]),(5,[]),(3,[]),(978456361,[(11,311),(11,0),(19,316),(31,0),(29,0),(23,0),(13,316),(11,311),(11,311),(11,311),(13,0),(19,0),(11,0),(13,316),(43,0),(17,316),(23,316),(29,316),(17,0),(11,311),(11,311),(17,316),(11,311),(11,0),(47,0),(67,0),(13,316),(13,316),(23,0),(11,311),(19,0),(37,0),(13,316),(29,0),(11,0),(17,0),(13,0),(13,316),(17,316),(13,316),(11,311),(79,0),(11,311),(19,316)]),(7,[]),(3,[]),(5,[]),(1346957537,[(11,0),(404,404),(202,402),(23,0),(19,0),(403,404),(41,0),(705,408),(17,0),(304,403),(202,402),(11,0),(202,402),(13,0),(31,0),(308,403),(202,402),(53,0),(73,0),(67,0),(202,402),(304,403),(11,0),(19,0),(202,402),(17,0),(13,0),(29,0),(202,402),(403,404),(202,402),(507,405),(202,402),(11,0),(202,402),(503,409),(202,402)]),(3,[]),(738749869,[(31,0),(404,304),(202,302),(303,303),(202,302),(19,0),(202,302),(513,305),(202,302),(303,303),(11,0),(303,303),(13,0),(404,304),(202,302),(303,303),(202,302),(303,303),(202,302),(1308,305),(23,0),(11,0),(202,302),(29,0),(19,0),(13,0),(202,302),(47,0),(202,302),(67,0),(202,302),(31,0),(11,0),(303,303)]),(65,[]),(3,[]),(936561667,[(101,0),(11,0),(31,0),(29,0),(59,0),(202,302),(23,0),(202,302),(303,303),(202,302),(303,303),(13,0),(11,0),(202,302),(17,0),(202,302),(303,303),(67,0),(53,0),(202,302),(303,303),(43,0),(303,303),(11,0),(13,0),(202,302),(303,303),(202,302),(303,303),(23,0)]),(779983781,[(19,0),(307,403),(73,0),(403,404),(202,402),(89,0),(13,0),(43,0),(202,402),(23,0),(202,402),(17,0),(202,402),(305,403),(79,0),(61,0),(202,402),(708,405),(31,0),(13,0),(202,402),(29,0),(41,0),(404,404),(202,402),(53,0),(202,402),(37,0),(17,0)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1161419327,[(202,502),(405,507),(11,0),(304,503),(202,502),(43,0),(202,502),(29,0),(202,502),(309,503),(17,0),(37,0),(202,502),(11,0),(202,502),(13,0),(202,502),(403,505),(19,0),(504,504),(23,0),(59,0)]),(3,[]),(524185579,[(202,302),(303,303),(202,302),(37,0),(13,0),(303,303),(202,302),(303,303),(202,302),(704,304),(202,302),(303,303),(71,0),(303,303),(17,0),(411,323),(89,0),(13,0),(202,302),(41,0)]),(7,[]),(3,[]),(115,[]),(324509411,[(11,0),(19,0),(202,702),(313,703),(202,702),(503,704),(17,0),(409,708),(202,702),(304,703),(23,0),(11,0),(43,0),(704,704),(59,0),(37,0),(202,702),(89,0)]),(3,[]),(11,[]),(5,[]),(3,[]),(1385261821,[(202,302),(303,303),(202,302),(19,0),(202,302),(303,303),(13,0),(11,0),(17,0),(41,0),(202,302),(303,303),(202,302),(61,0),(202,302),(708,305)]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(364539083,[(59,0),(304,503),(83,0),(403,505),(202,502),(704,504),(151,0),(79,0),(11,0),(13,0),(29,0),(405,505),(17,0)]),(3,[]),(1285398487,[(202,302),(11,0),(202,302),(303,303),(13,0),(29,0),(202,302),(23,0),(67,0),(61,0),(202,302),(704,304)]),(13,[]),(3,[]),(1919559013,[(202,302),(13,0),(37,0),(43,0),(11,0),(19,0),(202,302),(303,303),(89,0),(41,0),(202,302),(404,304)]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_177 : safe 69563845 68812800 1 177 48 :=
  scan_sound 69563845 68812800 1 177 [(3,[]),(936277051,[(504,304),(11,0),(59,0),(202,302),(17,0),(202,302),(37,0),(13,0),(303,303),(202,302),(303,303)]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2012756479,[(19,0),(202,302),(303,303),(13,0),(303,303),(59,0),(704,304),(11,0),(303,303),(101,0)]),(979887233,[(17,0),(404,404),(202,402),(71,0),(19,0),(67,0),(83,0),(905,411),(11,0)]),(3,[]),(2252833357,[(181,0),(202,302),(303,303),(59,0),(303,303),(53,0),(1105,307),(202,302),(303,303)]),(802066871,[(202,702),(13,0),(43,0),(79,0),(127,0),(307,703),(202,702),(11,0),(202,702)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1524806939,[(17,0),(29,0),(403,805),(202,802),(1904,804),(202,802),(305,803),(11,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(693034463,[(37,0),(17,0),(83,0),(403,505),(202,502),(13,0),(202,502)]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(690863311,[(61,0),(41,0),(37,0),(149,0),(202,302),(13,0)]),(1073908049,[(202,402),(404,404),(29,0),(73,0),(13,0),(403,404)]),(3,[]),(5,[]),(13,[]),(3,[]),(717051379,[(202,302),(17,0),(202,302),(19,0),(202,302)]),(11,[]),(3,[]),(726336577,[(19,0),(197,0),(705,307),(202,302),(13,0)]),(7,[]),(3,[]),(1145249143,[(202,302),(303,303),(202,302),(411,307),(107,0)]),(5,[]),(3,[]),(1253851141,[(303,303),(202,302),(37,0),(29,0),(17,0)]),(1408021679,[(31,0),(19,0),(304,703),(202,702),(403,705)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_273 : safe 69563845 68812800 1 273 2 :=
  scan_sound 69563845 68812800 1 273 [(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_81 : safe 69563845 68812800 2 81 48 :=
  scan_sound 69563845 68812800 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(53830953809,[]),(7,[]),(3,[]),(5,[]),(117226913921,[]),(3,[]),(86652440489,[]),(77260419281,[]),(3,[]),(65,[]),(20447966489,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(220374713921,[]),(3,[]),(175619204729,[]),(7,[]),(3,[]),(203483791601,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(511617329,[]),(3,[]),(5,[]),(25908948281,[]),(3,[]),(7,[]),(95,[]),(3,[]),(377004596561,[]),(13,[]),(3,[]),(86671390361,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_177 : safe 69563845 68812800 2 177 48 :=
  scan_sound 69563845 68812800 2 177 [(3,[]),(296505438809,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(124974470081,[]),(3,[]),(95,[]),(39404165009,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(120919540481,[]),(3,[]),(622609224761,[]),(573457308329,[]),(3,[]),(640319606321,[]),(5,[]),(3,[]),(95,[]),(662969585249,[]),(3,[]),(5,[]),(13,[]),(3,[]),(145512045929,[]),(11,[]),(3,[]),(821673444161,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(963705098849,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_273 : safe 69563845 68812800 2 273 2 :=
  scan_sound 69563845 68812800 2 273 [(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_81 : safe 69563845 68812800 3 81 48 :=
  scan_sound 69563845 68812800 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(5419100070841,[]),(7,[]),(3,[]),(5,[]),(1701470090273,[]),(3,[]),(4947018040309,[]),(65,[]),(3,[]),(4959861045403,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(7173002451263,[]),(3,[]),(5962706195539,[]),(7,[]),(3,[]),(115,[]),(4542551788091,[]),(3,[]),(11,[]),(5,[]),(3,[]),(6460284523621,[]),(1235,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(9880445329907,[]),(3,[]),(63224067782983,[]),(13,[]),(3,[]),(50361228939037,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_177 : safe 69563845 68812800 3 177 48 :=
  scan_sound 69563845 68812800 3 177 [(3,[]),(7644937187011,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(42954773071999,[]),(6492253770497,[]),(3,[]),(77083721359573,[]),(16112013655271,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(120610904560739,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(37547270035487,[]),(3,[]),(95,[]),(1495,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(117754135766129,[]),(3,[]),(5,[]),(13,[]),(3,[]),(123685474301419,[]),(11,[]),(3,[]),(144049055564353,[]),(7,[]),(3,[]),(227868088480807,[]),(5,[]),(3,[]),(226396512784381,[]),(159575888369039,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_273 : safe 69563845 68812800 3 273 2 :=
  scan_sound 69563845 68812800 3 273 [(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_81 : safe 69563845 68812800 4 81 25 :=
  scan_sound 69563845 68812800 4 81 [(3,[]),(283218087508529,[]),(5,[]),(3,[]),(314222578012769,[]),(7,[]),(3,[]),(5,[]),(155,[]),(3,[]),(155,[]),(1071250290380129,[]),(3,[]),(1551139014882449,[]),(155,[]),(3,[]),(1314287497821569,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(3408329126594369,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 69563845 68812800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=98) (join z_1_1_1_1_1_1_81 (join z_1_1_1_1_1_1_177 z_1_1_1_1_1_1_273)) (by decide)
  · exact block (n:=98) (join z_1_1_1_1_1_2_81 (join z_1_1_1_1_1_2_177 z_1_1_1_1_1_2_273)) (by decide)
  · exact block (n:=98) (join z_1_1_1_1_1_3_81 (join z_1_1_1_1_1_3_177 z_1_1_1_1_1_3_273)) (by decide)
  · exact block (n:=25) z_1_1_1_1_1_4_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_81 : safe 5495543755 5437071360 1 81 48 :=
  scan_sound 5495543755 5437071360 1 81 [(3,[]),(64629025525,[]),(5,[]),(3,[]),(39965467399,[]),(7,[]),(3,[]),(5,[]),(12925599695,[]),(3,[]),(17775400771,[]),(65,[]),(3,[]),(56474351629,[]),(23055127499,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8913328913,[]),(3,[]),(73421173669,[]),(7,[]),(3,[]),(115,[]),(131905658669,[]),(3,[]),(11,[]),(5,[]),(3,[]),(5042938099,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(91723026629,[]),(3,[]),(93927816697,[]),(13,[]),(3,[]),(110281375243,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_177 : safe 5495543755 5437071360 1 177 48 :=
  scan_sound 5495543755 5437071360 1 177 [(3,[]),(8389461589,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(208515927889,[(5,0)]),(10778331695,[]),(3,[]),(206934356131,[]),(38474765849,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(185411837813,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(10537653617,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(169258965889,[]),(116344280159,[]),(3,[]),(5,[]),(13,[]),(3,[]),(91607048989,[]),(11,[]),(3,[]),(200206909039,[]),(7,[]),(3,[]),(51306913369,[]),(5,[]),(3,[]),(147108131179,[]),(101442489761,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_273 : safe 5495543755 5437071360 1 273 4 :=
  scan_sound 5495543755 5437071360 1 273 [(3,[]),(5,[]),(105494867315,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_81 : safe 5495543755 5437071360 2 81 48 :=
  scan_sound 5495543755 5437071360 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(2575934771807,[]),(7,[]),(3,[]),(5,[]),(4848095129135,[]),(3,[]),(7778094987911,[]),(2838745437407,[]),(3,[]),(65,[]),(12679831048727,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(15760949894255,[]),(3,[]),(18220850664119,[]),(7,[]),(3,[]),(3340246670015,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(18360581504639,[]),(3,[]),(5,[]),(12985439694839,[]),(3,[]),(7,[]),(95,[]),(3,[]),(19506847088735,[]),(13,[]),(3,[]),(10900840413335,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_177 : safe 5495543755 5437071360 2 177 48 :=
  scan_sound 5495543755 5437071360 2 177 [(3,[]),(29808836161751,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(456882525935,[]),(3,[]),(95,[]),(8966661706271,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(18199222191023,[]),(3,[]),(47084280740087,[]),(20028728745863,[]),(3,[]),(41450591422847,[]),(5,[]),(3,[]),(95,[]),(27372328847951,[]),(3,[]),(5,[]),(13,[]),(3,[]),(52985162580167,[]),(11,[]),(3,[]),(71572977413999,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(71785826862671,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_273 : safe 5495543755 5437071360 2 273 4 :=
  scan_sound 5495543755 5437071360 2 273 [(3,[]),(5,[]),(95,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_81 : safe 5495543755 5437071360 3 81 32 :=
  scan_sound 5495543755 5437071360 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(751741104001399,[]),(7,[]),(3,[]),(5,[]),(165411409557647,[]),(3,[]),(760226248884859,[]),(65,[]),(3,[]),(1343881404269557,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1911745836641297,[]),(3,[]),(1215040292652733,[]),(7,[]),(3,[]),(115,[]),(2785150671622229,[]),(3,[]),(11,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 5495543755 5437071360 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=100) (join z_1_1_1_1_2_1_81 (join z_1_1_1_1_2_1_177 z_1_1_1_1_2_1_273)) (by decide)
  · exact block (n:=100) (join z_1_1_1_1_2_2_81 (join z_1_1_1_1_2_2_177 z_1_1_1_1_2_2_273)) (by decide)
  · exact block (n:=32) z_1_1_1_1_2_3_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 880555 860160 [79] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 40065358049 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2230474880975 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_81 : safe 2156479195 2135347200 1 81 48 :=
  scan_sound 2156479195 2135347200 1 81 [(3,[]),(18798403333,[]),(5,[]),(3,[]),(8116373431,[]),(7,[]),(3,[]),(5,[]),(20338315007,[]),(3,[]),(28843796659,[]),(65,[]),(3,[]),(18605172637,[]),(11681438651,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4766458337,[]),(3,[]),(45437019829,[]),(7,[]),(3,[]),(115,[]),(56045729981,[]),(3,[]),(11,[]),(5,[]),(3,[]),(49217397091,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(67873721813,[]),(3,[]),(35764963657,[]),(13,[]),(3,[]),(56875350523,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_177 : safe 2156479195 2135347200 1 177 48 :=
  scan_sound 2156479195 2135347200 1 177 [(3,[]),(63944530021,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(8034781729,[]),(78915856223,[]),(3,[]),(37225340947,[]),(14853921641,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(47146498949,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(28392319553,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(71693036881,[]),(53625440399,[]),(3,[]),(5,[]),(13,[]),(3,[]),(64100278189,[]),(11,[]),(3,[]),(2611318687,[]),(7,[]),(3,[]),(21346047913,[]),(5,[]),(3,[]),(6543256411,[]),(31860685169,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_273 : safe 2156479195 2135347200 1 273 17 :=
  scan_sound 2156479195 2135347200 1 273 [(3,[]),(5,[]),(74047100387,[]),(3,[]),(95693081719,[]),(9581790413,[]),(3,[]),(7,[]),(17,[]),(3,[]),(107437010803,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_81 : safe 2156479195 2135347200 2 81 48 :=
  scan_sound 2156479195 2135347200 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(375614793359,[]),(7,[]),(3,[]),(5,[]),(1968106027871,[]),(3,[]),(3765811803959,[]),(217556009231,[]),(3,[]),(65,[]),(2901938226119,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(6348004412831,[]),(3,[]),(1331916760679,[]),(7,[]),(3,[]),(1098811088111,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(9126812621999,[]),(3,[]),(5,[]),(9782582978471,[]),(3,[]),(7,[]),(95,[]),(3,[]),(4445720614031,[]),(13,[]),(3,[]),(3960309158471,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_177 : safe 2156479195 2135347200 2 177 48 :=
  scan_sound 2156479195 2135347200 2 177 [(3,[]),(4870902869639,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(4062629232671,[]),(3,[]),(95,[]),(8489951142479,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(8708299184351,[]),(3,[]),(21398683398311,[]),(20546999532599,[]),(3,[]),(6270259300271,[]),(5,[]),(3,[]),(95,[]),(2437498945919,[]),(3,[]),(5,[]),(13,[]),(3,[]),(3578928841079,[]),(11,[]),(3,[]),(26252315943071,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(3335304539519,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_273 : safe 2156479195 2135347200 2 273 17 :=
  scan_sound 2156479195 2135347200 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(20802982636559,[]),(5930332174391,[]),(3,[]),(7,[]),(17,[]),(3,[]),(12415174727351,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_81 : safe 2156479195 2135347200 3 81 46 :=
  scan_sound 2156479195 2135347200 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(292539723350311,[]),(7,[]),(3,[]),(5,[]),(95548621800383,[]),(3,[]),(203921563642219,[]),(65,[]),(3,[]),(131678121003013,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(687598646133473,[]),(3,[]),(346916130559309,[]),(7,[]),(3,[]),(115,[]),(185239849321061,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1233876787120891,[]),(1235,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(1727964837729197,[]),(3,[]),(1997166452818393,[]),(13,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 2156479195 2135347200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=113) (join z_1_1_1_2_1_1_81 (join z_1_1_1_2_1_1_177 z_1_1_1_2_1_1_273)) (by decide)
  · exact block (n:=113) (join z_1_1_1_2_1_2_81 (join z_1_1_1_2_1_2_177 z_1_1_1_2_1_2_273)) (by decide)
  · exact block (n:=46) z_1_1_1_2_1_3_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 27297205 26691840 [79] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 9009357233 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 74295125759 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [79] := branch (takeCase (fun _ _ _ _ => wide 323593972319 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 22530655932401 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [79] := branch (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 79] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

private lemma row_1_1_2_1 : certified 20252765 19819520 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [79] := branch (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 79] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_81 : safe 36799274005 36470784000 1 81 48 :=
  scan_sound 36799274005 36470784000 1 81 [(3,[]),(305670823147,[]),(5,[]),(3,[]),(331779187609,[]),(7,[]),(3,[]),(5,[]),(181543252433,[]),(3,[]),(301026203101,[]),(65,[]),(3,[]),(39144364243,[]),(310384405589,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(256284477263,[]),(3,[]),(72062899771,[]),(7,[]),(3,[]),(115,[]),(432308379059,[]),(3,[]),(11,[]),(5,[]),(3,[]),(223143407149,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(64896492827,[]),(3,[]),(849014496103,[]),(13,[]),(3,[]),(485386902037,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_177 : safe 36799274005 36470784000 1 177 48 :=
  scan_sound 36799274005 36470784000 1 177 [(3,[]),(1239526606219,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(126414973711,[]),(884906675057,[]),(3,[]),(238530756733,[]),(511625334599,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(158819702891,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(818980712687,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(754387316959,[]),(709022896961,[]),(3,[]),(5,[]),(13,[]),(3,[]),(323215987651,[]),(11,[]),(3,[]),(1772344422193,[]),(7,[]),(3,[]),(387345227527,[]),(5,[]),(3,[]),(1883959208629,[]),(1249702218431,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_273 : safe 36799274005 36470784000 1 273 32 :=
  scan_sound 36799274005 36470784000 1 273 [(3,[]),(5,[]),(991115792813,[]),(3,[]),(406298018521,[]),(821539062947,[]),(3,[]),(7,[]),(17,[]),(3,[]),(135731548957,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1040622412043,[]),(3,[]),(65,[]),(2140618747577,[]),(3,[]),(427668136453,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(536246563571,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_81 : safe 36799274005 36470784000 2 81 48 :=
  scan_sound 36799274005 36470784000 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(2080923407681,[]),(7,[]),(3,[]),(5,[]),(3544049477489,[]),(3,[]),(73662336818201,[]),(5134009156289,[]),(3,[]),(65,[]),(12666239875721,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(110934254014769,[]),(3,[]),(77264434968041,[]),(7,[]),(3,[]),(89458569212129,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(41782545421601,[]),(3,[]),(5,[]),(39011540193449,[]),(3,[]),(7,[]),(95,[]),(3,[]),(119243058227009,[]),(13,[]),(3,[]),(72782047093769,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_177 : safe 36799274005 36470784000 2 177 48 :=
  scan_sound 36799274005 36470784000 2 177 [(3,[]),(127275535573961,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(23576956585649,[]),(3,[]),(95,[]),(206966719446401,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(313238218064369,[]),(3,[]),(216376089184169,[]),(349727244449561,[]),(3,[]),(182046130367009,[]),(5,[]),(3,[]),(95,[]),(276737076688721,[]),(3,[]),(5,[]),(13,[]),(3,[]),(217285500669401,[]),(11,[]),(3,[]),(321556970176049,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(11966544116561,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_273 : safe 36799274005 36470784000 2 273 18 :=
  scan_sound 36799274005 36470784000 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(93486578223041,[]),(250879601085209,[]),(3,[]),(7,[]),(17,[]),(3,[]),(204553240810649,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(9575580520649,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_3_81 : safe 36799274005 36470784000 3 81 9 :=
  scan_sound 36799274005 36470784000 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(3353895118085929,[]),(7,[]),(3,[]),(5,[]),(2415693653541137,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 36799274005 36470784000 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=128) (join z_1_1_3_1_1_1_81 (join z_1_1_3_1_1_1_177 z_1_1_3_1_1_1_273)) (by decide)
  · exact block (n:=114) (join z_1_1_3_1_1_2_81 (join z_1_1_3_1_1_2_177 z_1_1_3_1_1_2_273)) (by decide)
  · exact block (n:=9) z_1_1_3_1_1_3_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 465813595 455884800 [79] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => wide 183773001599 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 21157610756561 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [79] := branch (takeCase (fun _ _ _ _ => wide 206471869871 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4722302558369 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 79] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [79] := branch (takeCase (fun _ _ _ _ => wide 80613394167 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5112155127001 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [79] := branch (takeCase (fun _ _ _ _ => wide 1145338413097 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 79] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [79] := branch (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [79] := branch (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 79] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (capEnd (by decide))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [79] := branch (takeCase (fun _ _ _ _ => wide 20208381309063 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 79] := branch (takeCase row_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 31, 79] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_81 : safe 1321713055 1310883840 1 81 48 :=
  scan_sound 1321713055 1310883840 1 81 [(3,[]),(11321227609,[]),(5,[]),(3,[]),(2303849299,[]),(7,[]),(3,[]),(5,[]),(7606038971,[]),(3,[]),(13633393471,[]),(65,[]),(3,[]),(12104426065,[]),(9650216039,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(17716100041,[]),(7,[]),(3,[]),(115,[]),(25825501169,[]),(3,[]),(11,[]),(5,[]),(3,[]),(6760426159,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(41002641257,[]),(3,[]),(12352258477,[]),(13,[]),(3,[]),(35983500199,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_177 : safe 1321713055 1310883840 1 177 48 :=
  scan_sound 1321713055 1310883840 1 177 [(3,[]),(14195740729,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(48322991077,[]),(36194083739,[]),(3,[]),(32158679071,[]),(28842181709,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(27206838233,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3127401605,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(37090967509,[]),(21740086667,[]),(3,[]),(5,[]),(13,[]),(3,[]),(53931200161,[]),(11,[]),(3,[]),(55065361627,[]),(7,[]),(3,[]),(23562092941,[]),(5,[]),(3,[]),(54445126279,[]),(38237250677,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_273 : safe 1321713055 1310883840 1 273 47 :=
  scan_sound 1321713055 1310883840 1 273 [(3,[]),(5,[]),(62612050223,[]),(3,[]),(69048662803,[]),(26414149697,[]),(3,[]),(7,[]),(17,[]),(3,[]),(57587688703,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(4591148729,[]),(3,[]),(65,[]),(11284555187,[]),(3,[]),(30470463223,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(35833526705,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(16888171393,[]),(49462071959,[]),(3,[]),(30215001787,[]),(5,[]),(3,[]),(43622181229,[]),(19,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_81 : safe 1321713055 1310883840 2 81 48 :=
  scan_sound 1321713055 1310883840 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(1867540462475,[]),(7,[]),(3,[]),(5,[]),(138732083099,[]),(3,[]),(2023283015891,[]),(1600279990283,[]),(3,[]),(65,[]),(3077524247459,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(1066446178499,[]),(7,[]),(3,[]),(123695039339,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(1415722041899,[]),(3,[]),(5,[]),(2448718675715,[]),(3,[]),(7,[]),(95,[]),(3,[]),(7258878935435,[]),(13,[]),(3,[]),(4984815762467,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_177 : safe 1321713055 1310883840 2 177 48 :=
  scan_sound 1321713055 1310883840 2 177 [(3,[]),(4671761729891,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(7151778848603,[]),(3,[]),(95,[]),(7739956209227,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(12270666242843,[]),(3,[]),(8492373367811,[]),(6166929451475,[]),(3,[]),(7717156940075,[]),(5,[]),(3,[]),(95,[]),(493262114363,[]),(3,[]),(5,[]),(13,[]),(3,[]),(9138988807187,[]),(11,[]),(3,[]),(11195617239515,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(16805652576827,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_273 : safe 1321713055 1310883840 2 273 47 :=
  scan_sound 1321713055 1310883840 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(2325102413579,[]),(2180990862803,[]),(3,[]),(7,[]),(17,[]),(3,[]),(21755042238035,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(9338414102627,[]),(3,[]),(95,[]),(23629678025291,[]),(3,[]),(7939266018371,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(22931757289331,[]),(3,[]),(5,[]),(28169525658107,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(2388754159115,[]),(19,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_81 : safe 1321713055 1310883840 3 81 48 :=
  scan_sound 1321713055 1310883840 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(24558069022339,[]),(7,[]),(3,[]),(5,[]),(120525752732027,[]),(3,[]),(234037972106455,[]),(65,[]),(3,[]),(109942614722137,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(102543153210049,[]),(7,[]),(3,[]),(115,[]),(94290852127289,[]),(3,[]),(11,[]),(5,[]),(3,[]),(496909300078759,[]),(1235,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(196527495271073,[]),(3,[]),(168103088771197,[]),(13,[]),(3,[]),(391193345079823,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_177 : safe 1321713055 1310883840 3 177 7 :=
  scan_sound 1321713055 1310883840 3 177 [(3,[]),(551441623747729,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1321713055 1310883840 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=143) (join z_1_2_1_1_1_1_81 (join z_1_2_1_1_1_1_177 z_1_2_1_1_1_1_273)) (by decide)
  · exact block (n:=143) (join z_1_2_1_1_1_2_81 (join z_1_2_1_1_1_2_177 z_1_2_1_1_1_2_273)) (by decide)
  · exact block (n:=55) (join z_1_2_1_1_1_3_81 z_1_2_1_1_1_3_177) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 16730545 16386048 [79] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 10487535797 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 647759358395 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_81 : safe 40973104705 40678364160 1 81 48 :=
  scan_sound 40973104705 40678364160 1 81 [(3,[]),(600554424199,[]),(5,[]),(3,[]),(421304110669,[]),(7,[]),(3,[]),(5,[]),(77066320613,[]),(3,[]),(1518094561,[]),(65,[]),(3,[]),(121871339407,[]),(172330443449,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(1019185317655,[]),(7,[]),(3,[]),(115,[]),(979725016559,[]),(3,[]),(11,[]),(5,[]),(3,[]),(173024811889,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(687930849143,[]),(3,[]),(760897148083,[]),(13,[]),(3,[]),(466453691257,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_177 : safe 40973104705 40678364160 1 177 48 :=
  scan_sound 40973104705 40678364160 1 177 [(3,[]),(990772524199,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1008774290299,[]),(737388987653,[]),(3,[]),(854900066305,[]),(761190161939,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1214985480455,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(684230016731,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(498994049419,[]),(412145972501,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1990123211071,[]),(11,[]),(3,[]),(217315734469,[]),(7,[]),(3,[]),(1593813768403,[]),(5,[]),(3,[]),(1533040408729,[]),(1968497981675,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_273 : safe 40973104705 40678364160 1 273 48 :=
  scan_sound 40973104705 40678364160 1 273 [(3,[]),(5,[]),(2127517988081,[]),(3,[]),(1475910831757,[]),(1525218628511,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1029616498465,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(536340821543,[]),(3,[]),(65,[]),(923017979885,[]),(3,[]),(397925416489,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(730260955231,[]),(2134596490889,[]),(3,[]),(876874487269,[]),(5,[]),(3,[]),(1052852294899,[]),(19,[]),(3,[]),(5,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_369 : safe 40973104705 40678364160 1 369 24 :=
  scan_sound 40973104705 40678364160 1 369 [(3,[]),(7,[]),(1853643178001,[]),(3,[]),(13,[]),(95,[]),(3,[]),(197185902523,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(2385060534809,[]),(3,[]),(968872333813,[]),(13,[]),(3,[]),(11,[]),(1681813574669,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_81 : safe 40973104705 40678364160 2 81 48 :=
  scan_sound 40973104705 40678364160 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(9905390530325,[]),(7,[]),(3,[]),(5,[]),(16045012306181,[]),(3,[]),(29018832305357,[]),(43909241485973,[]),(3,[]),(65,[]),(51793871375357,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(125989667514077,[]),(7,[]),(3,[]),(64484655760181,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(4194999557237,[]),(3,[]),(5,[]),(35810658270365,[]),(3,[]),(7,[]),(95,[]),(3,[]),(218879195785493,[]),(13,[]),(3,[]),(131712514551677,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_177 : safe 40973104705 40678364160 2 177 48 :=
  scan_sound 40973104705 40678364160 2 177 [(3,[]),(119430440063549,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(123048115963205,[]),(3,[]),(95,[]),(94426730143829,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(377778804240773,[]),(3,[]),(201107767218077,[]),(295577521052621,[]),(3,[]),(369950450197877,[]),(5,[]),(3,[]),(95,[]),(315345216508517,[]),(3,[]),(5,[]),(13,[]),(3,[]),(18600145285517,[]),(11,[]),(3,[]),(431810639881925,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(289299721321061,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_273 : safe 40973104705 40678364160 2 273 14 :=
  scan_sound 40973104705 40678364160 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(96476642117525,[]),(402816177910733,[]),(3,[]),(7,[]),(17,[]),(3,[]),(452577776696141,[]),(5,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_3_81 : safe 40973104705 40678364160 3 81 8 :=
  scan_sound 40973104705 40678364160 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(3712570370950429,[]),(7,[]),(3,[]),(5,[])] (by decide)

private lemma row_1_2_1_2_1 : certified 40973104705 40678364160 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=168) (join (join z_1_2_1_2_1_1_81 z_1_2_1_2_1_1_177) (join z_1_2_1_2_1_1_273 z_1_2_1_2_1_1_369)) (by decide)
  · exact block (n:=110) (join z_1_2_1_2_1_2_81 (join z_1_2_1_2_1_2_177 z_1_2_1_2_1_2_273)) (by decide)
  · exact block (n:=8) z_1_2_1_2_1_3_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_2 : certified 518646895 508479552 [79] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ _ _ _ => wide 2925530931371 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 19274602822373 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [79] := branch (takeCase (fun _ _ _ _ => wide 3382536715781 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 79] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 79 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 79 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [79] := branch (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 79] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [79] := branch (takeCase (fun _ _ _ _ => wide 129632325419 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4109195452517 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [79] := branch (takeCase (fun _ _ _ _ => wide 2078961942389 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 79] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [79] := branch (takeCase (fun _ _ _ _ => wide 1474845823501 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [79] := branch (takeCase (fun _ _ _ _ => wide 27693150545107 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 79] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (capEnd (by decide))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [79] := branch (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 79] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 31, 79] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_81 : safe 25112548045 24910233600 1 81 48 :=
  scan_sound 25112548045 24910233600 1 81 [(3,[]),(106037200483,[]),(5,[]),(3,[]),(18280228801,[]),(7,[]),(3,[]),(5,[]),(205063130297,[]),(3,[]),(406779706789,[]),(65,[]),(3,[]),(533151664267,[]),(60632909021,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(251634966887,[]),(3,[]),(187665737779,[]),(7,[]),(3,[]),(115,[]),(474784057451,[]),(3,[]),(11,[]),(5,[]),(3,[]),(612777055861,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(551098745363,[]),(3,[]),(814506782527,[]),(13,[]),(3,[]),(504613963933,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_177 : safe 25112548045 24910233600 1 177 48 :=
  scan_sound 25112548045 24910233600 1 177 [(3,[]),(74217484291,[]),(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(601355488039,[]),(263727370073,[]),(3,[]),(410211121477,[]),(513890874911,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(664301874659,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(913983517703,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(599649996151,[]),(507684217769,[]),(3,[]),(5,[]),(13,[]),(3,[]),(255147496699,[]),(11,[]),(3,[]),(2608511257,[]),(7,[]),(3,[]),(243505785823,[]),(5,[]),(3,[]),(426095761981,[]),(519135898199,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_273 : safe 25112548045 24910233600 1 273 48 :=
  scan_sound 25112548045 24910233600 1 273 [(3,[]),(5,[]),(1180593284597,[]),(3,[]),(520660416769,[]),(994834817243,[]),(3,[]),(7,[]),(17,[]),(3,[]),(302843157733,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1478167754627,[]),(3,[]),(65,[]),(1157944817633,[]),(3,[]),(930284235277,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(209073782699,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1265849925787,[]),(1721968942061,[]),(3,[]),(28065444793,[]),(5,[]),(3,[]),(1613219487871,[]),(19,[]),(3,[]),(5,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_369 : safe 25112548045 24910233600 1 369 2 :=
  scan_sound 25112548045 24910233600 1 369 [(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_81 : safe 25112548045 24910233600 2 81 48 :=
  scan_sound 25112548045 24910233600 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(39524069520809,[]),(7,[]),(3,[]),(5,[]),(15420675509081,[]),(3,[]),(33954604176449,[]),(29709236739881,[]),(3,[]),(65,[]),(36903901818929,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(11416203471641,[]),(3,[]),(10896217967249,[]),(7,[]),(3,[]),(57255852886601,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(4466242332809,[]),(3,[]),(5,[]),(7481726370641,[]),(3,[]),(7,[]),(95,[]),(3,[]),(111959134066601,[]),(13,[]),(3,[]),(26109964776881,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_177 : safe 25112548045 24910233600 2 177 48 :=
  scan_sound 25112548045 24910233600 2 177 [(3,[]),(50903461092209,[]),(71495,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(132877921737881,[]),(3,[]),(95,[]),(126779323267049,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(205549584181721,[]),(3,[]),(151780724380241,[]),(136559606425409,[]),(3,[]),(263177988605321,[]),(5,[]),(3,[]),(95,[]),(285940476350009,[]),(3,[]),(5,[]),(13,[]),(3,[]),(219454239751169,[]),(11,[]),(3,[]),(155300777599001,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(60834912154169,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_273 : safe 25112548045 24910233600 2 273 34 :=
  scan_sound 25112548045 24910233600 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(316501529668649,[]),(194602999585601,[]),(3,[]),(7,[]),(17,[]),(3,[]),(194486075588801,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(386433162989681,[]),(3,[]),(95,[]),(103231643874281,[]),(3,[]),(303092866316561,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(522490538729249,[]),(3,[]),(5,[]),(313824875856761,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_81 : safe 25112548045 24910233600 3 81 13 :=
  scan_sound 25112548045 24910233600 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(2831920371414481,[]),(7,[]),(3,[]),(5,[]),(87369036172793,[]),(3,[]),(4082716373897389,[]),(65,[]),(3,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 25112548045 24910233600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=146) (join (join z_1_3_1_1_1_1_81 z_1_3_1_1_1_1_177) (join z_1_3_1_1_1_1_273 z_1_3_1_1_1_1_369)) (by decide)
  · exact block (n:=130) (join z_1_3_1_1_1_2_81 (join z_1_3_1_1_1_2_177 z_1_3_1_1_1_2_273)) (by decide)
  · exact block (n:=13) z_1_3_1_1_1_3_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 317880355 311377920 [79] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 221425845527 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 14903951668409 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [79] := branch (takeCase (fun _ _ _ _ => wide 47540078279 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6263383470089 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 79] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [79] := branch (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 79] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [79] := branch (takeCase (fun _ _ _ _ => wide 2453225359241 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [79] := branch (takeCase (fun _ _ _ _ => wide 53796498170711 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 79] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (capEnd (by decide))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [79] := branch (takeCase (fun _ _ _ _ => wide 14377924335967 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 79] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 31, 79] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [79] := branch (takeCase (fun _ _ _ _ => wide 20318610083 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 10546337453933 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [79] := branch (takeCase (fun _ _ _ _ => wide 2115323644157 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 79] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (capEnd (by decide)))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 79] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [79] := branch (takeCase (fun _ _ _ _ => wide 45225663833459 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 79] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 79] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [79] := branch (takeCase (fun _ _ _ _ => wide 598298625329 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [79] := branch (takeCase (fun _ _ _ _ => wide 43363573694639 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 79] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 79] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 79] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [79] := branch (takeCase (fun _ _ _ _ => wide 14313645618731 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 79] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 79] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 31, 79] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_81 : safe 904329985 899481600 1 81 48 :=
  scan_sound 904329985 899481600 1 81 [(3,[]),(12199769671,[(31,0)]),(5,[]),(3,[]),(2123769997,[]),(7,[]),(3,[]),(5,[]),(16280972069,[(3,405)]),(3,[]),(2363038753,[]),(65,[]),(3,[]),(2946754639,[]),(17627679737,[(7,0)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2199397499,[]),(3,[]),(21011741143,[(17,0)]),(7,[]),(3,[]),(115,[]),(22468521647,[]),(3,[]),(11,[]),(5,[]),(3,[]),(4745751217,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(16025883191,[]),(3,[]),(21174649459,[]),(13,[]),(3,[]),(20989316281,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_177 : safe 904329985 899481600 1 177 48 :=
  scan_sound 904329985 899481600 1 177 [(3,[]),(3679021927,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1040470843,[]),(4461700421,[]),(3,[]),(10115005249,[]),(23034586067,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(24340305863,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(13824339611,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(31794748747,[]),(43050228053,[(202,402)]),(3,[]),(5,[]),(13,[]),(3,[]),(16195464703,[]),(11,[]),(3,[]),(20248269829,[]),(7,[]),(3,[]),(5138804371,[]),(5,[]),(3,[]),(43135453657,[]),(4695022763,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_273 : safe 904329985 899481600 1 273 48 :=
  scan_sound 904329985 899481600 1 273 [(3,[]),(5,[]),(46165611569,[]),(3,[]),(10990123213,[]),(25623269471,[]),(3,[]),(7,[]),(17,[]),(3,[]),(45463233121,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(44727200999,[]),(3,[]),(65,[]),(49259803181,[]),(3,[]),(43992703849,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(49366969583,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(59537227039,[]),(30995100617,[]),(3,[]),(38338143781,[]),(5,[]),(3,[]),(28262609587,[]),(19,[]),(3,[]),(5,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_369 : safe 904329985 899481600 1 369 48 :=
  scan_sound 904329985 899481600 1 369 [(3,[]),(7,[]),(47603890001,[]),(3,[]),(13,[]),(95,[]),(3,[]),(43355807611,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(6424922969,[]),(3,[]),(31587591733,[]),(13,[]),(3,[]),(11,[]),(255413837,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65638839607,[]),(54262324193,[]),(3,[]),(5,[]),(7,[]),(3,[]),(72225948043,[]),(155,[]),(3,[]),(19,[]),(8163232547,[]),(3,[]),(37600642111,[]),(5,[]),(3,[]),(58729013317,[]),(11,[]),(3,[]),(5,[]),(14943869789,[]),(3,[]),(51660561433,[]),(44350345451,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_465 : safe 904329985 899481600 1 465 47 :=
  scan_sound 904329985 899481600 1 465 [(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(69314800027,[]),(13,[]),(3,[]),(5,[]),(65838614579,[]),(3,[]),(39750378703,[]),(17,[]),(3,[]),(7,[]),(65282064167,[]),(3,[]),(9974300131,[]),(5,[]),(3,[]),(30282202537,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65367862813,[]),(79594900271,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(85917515273,[]),(3,[]),(5,[]),(30902929079,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_81 : safe 904329985 899481600 2 81 48 :=
  scan_sound 904329985 899481600 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(535409460053,[]),(7,[]),(3,[]),(5,[]),(102475067717,[]),(3,[]),(140670257933,[]),(1700673519317,[]),(3,[]),(65,[]),(2069849078333,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(246836485637,[]),(3,[]),(59277621533,[]),(7,[]),(3,[]),(2409000953717,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(2268560761013,[]),(3,[]),(5,[]),(3491105942237,[]),(3,[]),(7,[]),(95,[]),(3,[]),(4775080344917,[]),(13,[]),(3,[]),(2749659799997,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_177 : safe 904329985 899481600 2 177 48 :=
  scan_sound 904329985 899481600 2 177 [(3,[]),(1842875440253,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(4879590556037,[]),(3,[]),(95,[]),(1793796870293,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(5444935507397,[]),(3,[]),(1073304612317,[]),(7444340277773,[]),(3,[]),(1001655736757,[]),(5,[]),(3,[]),(95,[]),(1788654100133,[]),(3,[]),(5,[]),(13,[]),(3,[]),(8859918147533,[]),(11,[]),(3,[]),(6997613743877,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(4538956149413,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_273 : safe 904329985 899481600 2 273 48 :=
  scan_sound 904329985 899481600 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(2459842799573,[]),(7734924158477,[]),(3,[]),(7,[]),(17,[]),(3,[]),(5787378642317,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(13470410034557,[]),(3,[]),(95,[]),(7985573403797,[]),(3,[]),(9117724652957,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1443433406573,[]),(3,[]),(5,[]),(7247546680037,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(21924121917653,[]),(19,[]),(3,[]),(5,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_369 : safe 904329985 899481600 2 369 48 :=
  scan_sound 904329985 899481600 2 369 [(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(18558872455373,[]),(3,[]),(10416221448197,[]),(5,[]),(3,[]),(19228305330893,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(19128224335973,[]),(13,[]),(3,[]),(11,[]),(4294179883733,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(6181772813453,[]),(3,[]),(5,[]),(7,[]),(3,[]),(26860823118053,[]),(25600666935077,[]),(3,[]),(19,[]),(155,[]),(3,[]),(16229265296717,[]),(5,[]),(3,[]),(9574134019973,[]),(11,[]),(3,[]),(5,[]),(5330450806517,[]),(3,[]),(7751855417213,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_465 : safe 904329985 899481600 2 465 47 :=
  scan_sound 904329985 899481600 2 465 [(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(40478341507013,[]),(13,[]),(3,[]),(5,[]),(40374333150677,[]),(3,[]),(2351659273133,[]),(17,[]),(3,[]),(7,[]),(34412375303933,[]),(3,[]),(65,[]),(5,[]),(3,[]),(45612200285213,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(155,[]),(65,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(17728176007133,[]),(3,[]),(5,[]),(24469903867997,[]),(3,[]),(19,[]),(7,[]),(3,[]),(16019881307837,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_81 : safe 904329985 899481600 3 81 48 :=
  scan_sound 904329985 899481600 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(103824770308957,[]),(7,[]),(3,[]),(5,[]),(163517252709221,[]),(3,[]),(41141376348553,[]),(65,[]),(3,[]),(160376777673031,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(163546165469051,[]),(3,[]),(87481534967263,[]),(7,[]),(3,[]),(115,[]),(215131114396007,[]),(3,[]),(11,[]),(5,[]),(3,[]),(540928765605817,[]),(1235,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(410006404016639,[]),(3,[]),(632703924073891,[]),(13,[]),(3,[]),(141706508416849,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_177 : safe 904329985 899481600 3 177 15 :=
  scan_sound 904329985 899481600 3 177 [(3,[]),(595038733215247,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(618784054623163,[]),(1099970510499269,[]),(3,[]),(311578119596521,[]),(252789340028867,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_81 : safe 904329985 899481600 4 81 2 :=
  scan_sound 904329985 899481600 4 81 [(3,[]),(5528641092351413,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 904329985 899481600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=239) (join (join z_2_1_1_1_1_1_81 z_2_1_1_1_1_1_177) (join z_2_1_1_1_1_1_273 (join z_2_1_1_1_1_1_369 z_2_1_1_1_1_1_465))) (by decide)
  · exact block (n:=239) (join (join z_2_1_1_1_1_2_81 z_2_1_1_1_1_2_177) (join z_2_1_1_1_1_2_273 (join z_2_1_1_1_1_2_369 z_2_1_1_1_1_2_465))) (by decide)
  · exact block (n:=63) (join z_2_1_1_1_1_3_81 z_2_1_1_1_1_3_177) (by decide)
  · exact block (n:=2) z_2_1_1_1_1_4_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 11447215 11243520 [79] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => wide 2144532587 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 875357238053 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 61921869956171 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_81 : safe 28034229535 27912038400 1 81 48 :=
  scan_sound 28034229535 27912038400 1 81 [(3,[]),(467411641561,[]),(5,[]),(3,[]),(349718405587,[]),(7,[]),(3,[]),(5,[]),(200940211259,[]),(3,[]),(539312544703,[]),(65,[]),(3,[]),(479645692369,[]),(20257489127,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(192594829349,[]),(3,[]),(257793888073,[]),(7,[]),(3,[]),(115,[]),(315086356337,[]),(3,[]),(11,[]),(5,[]),(3,[]),(396595977007,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(680216038121,[]),(3,[]),(614183183149,[]),(13,[]),(3,[]),(430637258791,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_177 : safe 28034229535 27912038400 1 177 48 :=
  scan_sound 28034229535 27912038400 1 177 [(3,[]),(221597887417,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(363749103973,[]),(535955684891,[]),(3,[]),(38638766239,[]),(86556497357,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(989105812313,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(842656682501,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(946569399637,[]),(1001857800203,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1103616202273,[]),(11,[]),(3,[]),(1203748255579,[]),(7,[]),(3,[]),(1095033631501,[]),(5,[]),(3,[]),(648006301447,[]),(430721688053,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_273 : safe 28034229535 27912038400 1 273 48 :=
  scan_sound 28034229535 27912038400 1 273 [(3,[]),(5,[]),(1142066700719,[]),(3,[]),(739888343443,[]),(1412872669121,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1233493757311,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(520446597689,[]),(3,[]),(65,[]),(1440538342451,[]),(3,[]),(426896403319,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(925707019009,[]),(1622505840407,[]),(3,[]),(1933498372411,[]),(5,[]),(3,[]),(1865450007277,[]),(19,[]),(3,[]),(5,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_369 : safe 28034229535 27912038400 1 369 48 :=
  scan_sound 28034229535 27912038400 1 369 [(3,[]),(7,[]),(1141857397391,[]),(3,[]),(13,[]),(95,[]),(3,[]),(483636774181,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(596959618439,[]),(3,[]),(2115600817963,[]),(13,[]),(3,[]),(11,[]),(2265523115027,[]),(3,[]),(7,[]),(5,[]),(3,[]),(376853022697,[]),(977564980223,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1331871031573,[]),(155,[]),(3,[]),(19,[]),(272196928637,[]),(3,[]),(780145129441,[]),(5,[]),(3,[]),(1013729678107,[]),(11,[]),(3,[]),(5,[]),(601233126659,[]),(3,[]),(1062686260423,[]),(1809876133301,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_465 : safe 28034229535 27912038400 1 465 48 :=
  scan_sound 28034229535 27912038400 1 465 [(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(849895814917,[]),(13,[]),(3,[]),(5,[]),(1286928835949,[]),(3,[]),(1590696723793,[]),(17,[]),(3,[]),(7,[]),(658763710457,[]),(3,[]),(1652631730621,[]),(5,[]),(3,[]),(1448306211127,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1757542734403,[]),(363950994161,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(691883609303,[]),(3,[]),(5,[]),(327653041769,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_561 : safe 28034229535 27912038400 1 561 48 :=
  scan_sound 28034229535 27912038400 1 561 [(3,[]),(976054138681,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(2615445460379,[]),(3,[]),(7,[]),(11,[]),(3,[]),(705166886449,[]),(19,[]),(3,[]),(560834659051,[]),(5,[]),(3,[]),(2852578080157,[]),(67411893203,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(581713655231,[]),(3,[]),(2354233777699,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(395,[]),(3,[]),(5,[]),(7,[]),(3,[]),(157348478683,[]),(115,[]),(3,[]),(799634948749,[]),(11,[]),(3,[]),(3619926708871,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_657 : safe 28034229535 27912038400 1 657 16 :=
  scan_sound 28034229535 27912038400 1 657 [(3,[]),(2229452170777,[]),(710895887663,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1776047898491,[]),(3,[]),(1422858748159,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_81 : safe 28034229535 27912038400 2 81 48 :=
  scan_sound 28034229535 27912038400 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(28893445643,[]),(7,[]),(3,[]),(5,[]),(48761640204827,[]),(3,[]),(18107650778963,[]),(15954501964427,[]),(3,[]),(65,[]),(41106731340323,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(19981744788827,[]),(3,[]),(32321892441923,[]),(7,[]),(3,[]),(77769292778987,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(5226304750763,[]),(3,[]),(5,[]),(95228153216387,[]),(3,[]),(7,[]),(95,[]),(3,[]),(27466716742667,[]),(13,[]),(3,[]),(18458542119587,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_177 : safe 28034229535 27912038400 2 177 48 :=
  scan_sound 28034229535 27912038400 2 177 [(3,[]),(50275777810403,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(77015446147547,[]),(3,[]),(95,[]),(174179970263243,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(75336768245147,[]),(3,[]),(213697109869187,[]),(153354418944083,[]),(3,[]),(105137369336747,[]),(5,[]),(3,[]),(95,[]),(163594737903803,[]),(3,[]),(5,[]),(13,[]),(3,[]),(130444380371603,[]),(11,[]),(3,[]),(339186669945947,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(6656457911483,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_273 : safe 28034229535 27912038400 2 273 29 :=
  scan_sound 28034229535 27912038400 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(406591714019723,[]),(156803994737747,[]),(3,[]),(7,[]),(17,[]),(3,[]),(238668828261587,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(62971963061987,[]),(3,[]),(95,[]),(154482931713227,[]),(3,[]),(203305255742147,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_3_81 : safe 28034229535 27912038400 3 81 12 :=
  scan_sound 28034229535 27912038400 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(966093554009347,[]),(7,[]),(3,[]),(5,[]),(3882944943748091,[]),(3,[]),(987528288860503,[]),(65,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 28034229535 27912038400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=304) (join (join z_2_1_1_2_1_1_81 (join z_2_1_1_2_1_1_177 z_2_1_1_2_1_1_273)) (join (join z_2_1_1_2_1_1_369 z_2_1_1_2_1_1_465) (join z_2_1_1_2_1_1_561 z_2_1_1_2_1_1_657))) (by decide)
  · exact block (n:=125) (join z_2_1_1_2_1_2_81 (join z_2_1_1_2_1_2_177 z_2_1_1_2_1_2_273)) (by decide)
  · exact block (n:=12) z_2_1_1_2_1_3_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 354863665 348900480 [79] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 238197635765 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3418483221563 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [79] := branch (takeCase (fun _ _ _ _ => wide 4846287355163 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 79] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

private lemma row_2_1_2_1 : certified 263285945 259069440 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [79] := branch (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 79] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (capEnd (by decide))))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [79] := branch (takeCase (fun _ _ _ _ => wide 39519613877 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6369594820283 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [79] := branch (takeCase (fun _ _ _ _ => wide 1289394135467 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 79] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (capEnd (by decide)))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [79] := branch (takeCase (fun _ _ _ _ => wide 120503262739 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [79] := branch (takeCase (fun _ _ _ _ => wide 54951273319309 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 79] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (capEnd (by decide))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [79] := branch (takeCase (fun _ _ _ _ => common 66755 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 79] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 31, 79] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_81 : safe 17182269715 17135124480 1 81 48 :=
  scan_sound 17182269715 17135124480 1 81 [(3,[]),(29790977917,[]),(5,[]),(3,[]),(49961994463,[]),(7,[]),(3,[]),(5,[]),(237189529319,[]),(3,[]),(237025100155,[]),(65,[]),(3,[]),(192602494549,[]),(36078566723,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(187139506093,[]),(7,[]),(3,[]),(115,[]),(133074961013,[]),(3,[]),(11,[]),(5,[]),(3,[]),(102293596843,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(335081361869,[]),(3,[]),(306123931681,[]),(13,[]),(3,[]),(516104311171,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_177 : safe 17182269715 17135124480 1 177 48 :=
  scan_sound 17182269715 17135124480 1 177 [(3,[]),(421151021533,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(556604740921,[]),(656169001031,[]),(3,[]),(277145684443,[]),(468374684993,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(200903493629,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(125117380697,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(322305459433,[]),(726778346999,[]),(3,[]),(5,[]),(13,[]),(3,[]),(278224113637,[]),(11,[]),(3,[]),(646087741063,[]),(7,[]),(3,[]),(105254168449,[]),(5,[]),(3,[]),(847806661603,[]),(433164760073,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_273 : safe 17182269715 17135124480 1 273 48 :=
  scan_sound 17182269715 17135124480 1 273 [(3,[]),(5,[]),(209054894891,[]),(3,[]),(105244000159,[]),(411551969285,[]),(3,[]),(7,[]),(17,[]),(3,[]),(175953930811,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(556288918109,[]),(3,[]),(65,[]),(38863506623,[]),(3,[]),(1004642784787,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(214624064309,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(178259765317,[]),(719749025843,[]),(3,[]),(408752961511,[]),(5,[]),(3,[]),(306212935393,[]),(19,[]),(3,[]),(5,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_369 : safe 17182269715 17135124480 1 369 48 :=
  scan_sound 17182269715 17135124480 1 369 [(3,[]),(7,[]),(1240302927755,[]),(3,[]),(13,[]),(95,[]),(3,[]),(272421773305,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1039273487459,[]),(3,[]),(411973818775,[]),(13,[]),(3,[]),(11,[]),(772526113823,[]),(3,[]),(7,[]),(5,[]),(3,[]),(888061690573,[]),(227807738555,[]),(3,[]),(5,[]),(7,[]),(3,[]),(387878115241,[]),(155,[]),(3,[]),(19,[]),(282885802673,[]),(3,[]),(1447067183269,[]),(5,[]),(3,[]),(150724335943,[]),(11,[]),(3,[]),(5,[]),(496442541263,[]),(3,[]),(1487800971427,[]),(1108117141193,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_465 : safe 17182269715 17135124480 1 465 48 :=
  scan_sound 17182269715 17135124480 1 465 [(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(202026447193,[]),(13,[]),(3,[]),(5,[]),(1351032544097,[]),(3,[]),(1203252279253,[]),(17,[]),(3,[]),(7,[]),(483475025693,[]),(3,[]),(1404204819697,[]),(5,[]),(3,[]),(727603272403,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1772577750799,[]),(1576441381877,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(164633486579,[]),(3,[]),(5,[]),(1821783350093,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_561 : safe 17182269715 17135124480 1 561 48 :=
  scan_sound 17182269715 17135124480 1 561 [(3,[]),(1130525692765,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1224246826439,[]),(3,[]),(7,[]),(11,[]),(3,[]),(841340539957,[]),(19,[]),(3,[]),(1841656106071,[]),(5,[]),(3,[]),(1996699789393,[]),(481263295199,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(1055934661499,[]),(3,[]),(1298956384879,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(395,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1823752061959,[]),(115,[]),(3,[]),(1766318904577,[]),(11,[]),(3,[]),(1942517038435,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_657 : safe 17182269715 17135124480 1 657 48 :=
  scan_sound 17182269715 17135124480 1 657 [(3,[]),(646077478333,[]),(626909736107,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(328177176359,[]),(3,[]),(1357504371643,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(1965066566621,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(2296143006683,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1669745266633,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(111177341363,[]),(3,[]),(11,[]),(1697919324173,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(34231531241,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_753 : safe 17182269715 17135124480 1 753 48 :=
  scan_sound 17182269715 17135124480 1 753 [(3,[]),(5,[]),(2283754520843,[]),(3,[]),(2187889769599,[]),(7,[]),(3,[]),(13,[]),(2391464050823,[]),(3,[]),(1200777720859,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(965809274429,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2012402882863,[]),(340967913749,[]),(3,[]),(5,[]),(19,[]),(3,[]),(1338449473867,[]),(2556458616881,[]),(3,[]),(115,[]),(1981752653843,[]),(3,[]),(7,[]),(5,[]),(3,[]),(990763580353,[]),(29,[]),(3,[]),(5,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_849 : safe 17182269715 17135124480 1 849 48 :=
  scan_sound 17182269715 17135124480 1 849 [(3,[]),(23,[]),(143459020139,[]),(3,[]),(65,[]),(80419449413,[]),(3,[]),(1281340049113,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(1419044319299,[]),(3,[]),(2461302176887,[]),(65,[]),(3,[]),(178922054257,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(2790533481845,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(977618341295,[]),(3,[]),(3174858196099,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_945 : safe 17182269715 17135124480 1 945 48 :=
  scan_sound 17182269715 17135124480 1 945 [(3,[]),(395,[]),(13,[]),(3,[]),(103182992191,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(2891280310337,[]),(3,[]),(2849906546101,[]),(7,[]),(3,[]),(2565749051863,[]),(11,[]),(3,[]),(2880588793297,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(1323043058939,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(995085469943,[]),(3,[]),(845,[]),(5,[]),(3,[]),(1112984400613,[]),(1058086436051,[]),(3,[]),(5,[]),(13,[]),(3,[]),(823966859905,[]),(613969973519,[]),(3,[]),(17,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1041 : safe 17182269715 17135124480 1 1041 26 :=
  scan_sound 17182269715 17135124480 1 1041 [(3,[]),(7,[]),(5,[]),(3,[]),(133119875743,[]),(2518304133893,[]),(3,[]),(5,[]),(7,[]),(3,[]),(348669955387,[]),(95,[]),(3,[]),(11,[]),(1163545529603,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(2284440026297,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_81 : safe 17182269715 17135124480 2 81 48 :=
  scan_sound 17182269715 17135124480 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(5405942279159,[]),(7,[]),(3,[]),(5,[]),(20717715514439,[]),(3,[]),(19405449194591,[]),(17175918162551,[]),(3,[]),(65,[]),(29843366839919,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(24694215501839,[]),(7,[]),(3,[]),(46447121267543,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(16277453899031,[]),(3,[]),(5,[]),(41534070007631,[]),(3,[]),(7,[]),(95,[]),(3,[]),(90001191193079,[]),(13,[]),(3,[]),(82558844252399,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_177 : safe 17182269715 17135124480 2 177 48 :=
  scan_sound 17182269715 17135124480 2 177 [(3,[]),(35867125605167,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(115599524289287,[]),(3,[]),(95,[]),(130859596730807,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(18070110754247,[]),(3,[]),(125239007082575,[]),(12310761371999,[]),(3,[]),(68454010030103,[]),(5,[]),(3,[]),(95,[]),(98084766821735,[]),(3,[]),(5,[]),(13,[]),(3,[]),(196424358173855,[]),(11,[]),(3,[]),(215393135560583,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(174163408275815,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_273 : safe 17182269715 17135124480 2 273 48 :=
  scan_sound 17182269715 17135124480 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(167069155362167,[]),(27954933417311,[]),(3,[]),(7,[]),(17,[]),(3,[]),(136064799248351,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(254209532628527,[]),(3,[]),(95,[]),(193233525118391,[]),(3,[]),(241959170115983,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(96113373490559,[]),(3,[]),(5,[]),(304086310584359,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(433787087081591,[]),(19,[]),(3,[]),(5,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_369 : safe 17182269715 17135124480 2 369 3 :=
  scan_sound 17182269715 17135124480 2 369 [(3,[]),(7,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_81 : safe 17182269715 17135124480 3 81 17 :=
  scan_sound 17182269715 17135124480 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(399365282907343,[]),(7,[]),(3,[]),(5,[]),(1449288807105959,[]),(3,[]),(3089501132231539,[]),(65,[]),(3,[]),(90399752781949,[]),(65,[]),(3,[]),(95,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 17182269715 17135124480 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=506) (join (join (join z_2_2_1_1_1_1_81 z_2_2_1_1_1_1_177) (join z_2_2_1_1_1_1_273 (join z_2_2_1_1_1_1_369 z_2_2_1_1_1_1_465))) (join (join z_2_2_1_1_1_1_561 (join z_2_2_1_1_1_1_657 z_2_2_1_1_1_1_753)) (join z_2_2_1_1_1_1_849 (join z_2_2_1_1_1_1_945 z_2_2_1_1_1_1_1041)))) (by decide)
  · exact block (n:=147) (join (join z_2_2_1_1_1_2_81 z_2_2_1_1_1_2_177) (join z_2_2_1_1_1_2_273 z_2_2_1_1_1_2_369)) (by decide)
  · exact block (n:=17) z_2_2_1_1_1_3_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 217497085 214189056 [79] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 1039983427913 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 14463681156839 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [79] := branch (takeCase (fun _ _ _ _ => wide 51355253657 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 27156366958967 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [79] := branch (takeCase (fun _ _ _ _ => wide 88069578991577 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 79] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 79 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [79] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [79] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 79] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [79] := branch (takeCase (fun _ _ _ _ => wide 803229304343 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [79] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 79] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [79] := branch (takeCase (fun _ _ _ _ => wide 11351940143617 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 79] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 31, 79] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [79] := branch (takeCase (fun _ _ _ _ => wide 62326197053 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3724207254707 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [79] := branch (takeCase (fun _ _ _ _ => wide 1478294853923 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 79] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [79] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 79] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [79] := branch (takeCase (fun _ _ _ _ => wide 11853268699757 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 79] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 79] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [79] := branch (takeCase (fun _ _ _ _ => wide 940877222255 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 321557720299745 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [79] := branch (takeCase (fun _ _ _ _ => wide 12993689426609 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 79] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 79] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 79] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [79] := branch (takeCase (fun _ _ _ _ => wide 15284140076213 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 79] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 79] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 31, 79] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_81 : safe 11756289805 11698176000 1 81 48 :=
  scan_sound 11756289805 11698176000 1 81 [(3,[]),(79022974627,[]),(5,[]),(3,[]),(2402429569,[]),(7,[]),(3,[]),(5,[]),(67955276153,[]),(3,[]),(30887555941,[]),(65,[]),(3,[]),(216107701963,[]),(161228526749,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(32633097383,[]),(3,[]),(61855466611,[]),(7,[]),(3,[]),(115,[]),(245600911019,[]),(3,[]),(11,[]),(5,[]),(3,[]),(331653318709,[]),(95,[]),(3,[]),(5,[]),(395,[]),(3,[]),(7,[]),(232519386707,[]),(3,[]),(27506666623,[]),(13,[]),(3,[]),(136664295517,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_177 : safe 11756289805 11698176000 1 177 48 :=
  scan_sound 11756289805 11698176000 1 177 [(3,[]),(328220608579,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(21698446951,[]),(46421619737,[]),(3,[]),(270012770053,[]),(321804344159,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(292724829731,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(474173642567,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(163004916919,[]),(306573649001,[]),(3,[]),(5,[]),(13,[]),(3,[]),(396483237691,[]),(11,[]),(3,[]),(45785738713,[]),(7,[]),(3,[]),(67212370207,[]),(5,[]),(3,[]),(622320251389,[]),(317667109271,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_273 : safe 11756289805 11698176000 1 273 48 :=
  scan_sound 11756289805 11698176000 1 273 [(3,[]),(5,[]),(226762078133,[]),(3,[]),(128599911361,[]),(46490028827,[]),(3,[]),(7,[]),(17,[]),(3,[]),(47538422437,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(70656896963,[]),(3,[]),(65,[]),(488772257,[]),(3,[]),(379473984973,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(491644216811,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(630092675803,[]),(409411950509,[]),(3,[]),(558618648697,[]),(5,[]),(3,[]),(612941335999,[]),(19,[]),(3,[]),(5,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_369 : safe 11756289805 11698176000 1 369 48 :=
  scan_sound 11756289805 11698176000 1 369 [(3,[]),(7,[]),(103692812117,[]),(3,[]),(13,[]),(95,[]),(3,[]),(852942959527,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(718317443453,[]),(3,[]),(101073341641,[]),(13,[]),(3,[]),(11,[]),(768598128449,[]),(3,[]),(7,[]),(5,[]),(3,[]),(246423270739,[]),(402135990821,[]),(3,[]),(5,[]),(7,[]),(3,[]),(693853227511,[]),(155,[]),(3,[]),(19,[]),(965120244719,[]),(3,[]),(606295012987,[]),(5,[]),(3,[]),(407072496409,[]),(11,[]),(3,[]),(5,[]),(773090157713,[]),(3,[]),(452688395581,[]),(828621922007,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_465 : safe 11756289805 11698176000 1 465 48 :=
  scan_sound 11756289805 11698176000 1 465 [(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(892536094279,[]),(13,[]),(3,[]),(5,[]),(305408334143,[]),(3,[]),(1130607928651,[]),(17,[]),(3,[]),(7,[]),(1149053401859,[]),(3,[]),(332643977647,[]),(5,[]),(3,[]),(1060564398349,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(847852311121,[]),(1043877178667,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1201860606701,[]),(3,[]),(5,[]),(1073697467603,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_561 : safe 11756289805 11698176000 1 561 23 :=
  scan_sound 11756289805 11698176000 1 561 [(3,[]),(208328883907,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(630758305433,[]),(3,[]),(7,[]),(11,[]),(3,[]),(210046584043,[]),(19,[]),(3,[]),(680283017737,[]),(5,[]),(3,[]),(1234934407759,[]),(572651559041,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_81 : safe 11756289805 11698176000 2 81 48 :=
  scan_sound 11756289805 11698176000 2 81 [(3,[]),(95,[]),(5,[]),(3,[]),(9892977276521,[]),(7,[]),(3,[]),(5,[]),(11333507559449,[]),(3,[]),(16145919850241,[]),(10966726377449,[]),(3,[]),(65,[]),(24150678546161,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(28198903635929,[]),(3,[]),(23923152800081,[]),(7,[]),(3,[]),(5400919950089,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(48636162036041,[]),(3,[]),(5,[]),(38397422817809,[]),(3,[]),(7,[]),(95,[]),(3,[]),(31578571249769,[]),(13,[]),(3,[]),(68795436911729,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_177 : safe 11756289805 11698176000 2 177 48 :=
  scan_sound 11756289805 11698176000 2 177 [(3,[]),(21678004798001,[]),(395,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(13212839358809,[]),(3,[]),(95,[]),(38333965084841,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(49218671423129,[]),(3,[]),(27408606765329,[]),(108732273625601,[]),(3,[]),(92748493712969,[]),(5,[]),(3,[]),(95,[]),(95479357594361,[]),(3,[]),(5,[]),(13,[]),(3,[]),(101939643739841,[]),(11,[]),(3,[]),(100132021998809,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(66931340836601,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_273 : safe 11756289805 11698176000 2 273 48 :=
  scan_sound 11756289805 11698176000 2 273 [(3,[]),(5,[]),(95,[]),(3,[]),(15014004968681,[]),(74292973485569,[]),(3,[]),(7,[]),(17,[]),(3,[]),(12789215118209,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(126072692258609,[]),(3,[]),(95,[]),(208026789176489,[]),(3,[]),(157031186569169,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(134723744819681,[]),(3,[]),(5,[]),(210416137797689,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(94735257117161,[]),(19,[]),(3,[]),(5,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_369 : safe 11756289805 11698176000 2 369 21 :=
  scan_sound 11756289805 11698176000 2 369 [(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(178248141323201,[]),(3,[]),(148883141431769,[]),(5,[]),(3,[]),(107275290013121,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(350993059904441,[]),(13,[]),(3,[]),(11,[]),(13759008553961,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_81 : safe 11756289805 11698176000 3 81 22 :=
  scan_sound 11756289805 11698176000 3 81 [(3,[]),(65,[]),(5,[]),(3,[]),(419353779692689,[]),(7,[]),(3,[]),(5,[]),(500087475743417,[]),(3,[]),(346877720927341,[]),(65,[]),(3,[]),(2298370500052387,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 11756289805 11698176000 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=263) (join (join z_3_1_1_1_1_1_81 (join z_3_1_1_1_1_1_177 z_3_1_1_1_1_1_273)) (join z_3_1_1_1_1_1_369 (join z_3_1_1_1_1_1_465 z_3_1_1_1_1_1_561))) (by decide)
  · exact block (n:=165) (join (join z_3_1_1_1_1_2_81 z_3_1_1_1_1_2_177) (join z_3_1_1_1_1_2_273 z_3_1_1_1_1_2_369)) (by decide)
  · exact block (n:=22) z_3_1_1_1_1_3_81 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 148813795 146227200 [79] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 62034056279 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 12345270657401 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [79] := branch (takeCase (fun _ _ _ _ => wide 4350114311 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4460827125449 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [79] := branch (takeCase (fun _ _ _ _ => wide 61833181073351 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 79] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (capEnd (by decide))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [79] := branch (takeCase (fun _ _ _ _ => common 5135 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 79] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [79] := branch (takeCase (fun _ _ _ _ => wide 656828870729 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 86423240165351 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [79] := branch (takeCase (fun _ _ _ _ => wide 27646336311959 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 79] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [79] := branch (takeCase (fun _ _ _ _ => wide 10292783230623 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 79] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 31, 79] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [79] := branch (takeCase (fun _ _ _ _ => wide 32938210019 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 426011556653 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [79] := branch (takeCase (fun _ _ _ _ => wide 966597186749 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 53991356197043 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 79] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [79] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 79] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [79] := branch (takeCase (fun _ _ _ _ => wide 11543789613491 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 79] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 79] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [79] := branch (takeCase (fun _ _ _ _ => wide 127839927281 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 48324018663359 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [79] := branch (takeCase (fun _ _ _ _ => wide 24112257991151 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 79] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 79] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 79] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [79] := branch (takeCase (fun _ _ _ _ => wide 13936362273899 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 79] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 79] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 79] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [79] := branch (takeCase (fun _ _ _ _ => wide 13858906877 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1896406649075 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [79] := branch (takeCase (fun _ _ _ _ => wide 323987556707 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 39012450565037 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [79] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 79] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 79] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [79] := branch (takeCase (fun _ _ _ _ => wide 10387948594733 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 79] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 79] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [79] := branch (takeCase (fun _ _ _ _ => wide 294486266543 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 197104150620065 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [79] := branch (takeCase (fun _ _ _ _ => wide 16246372562801 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 79] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 79] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 79] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [79] := branch (takeCase (fun _ _ _ _ => wide 9096347962997 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 79] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 79] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 79] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [79] := branch (takeCase (fun _ _ _ _ => wide 385820590769 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 22147398954239 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [79] := branch (takeCase (fun _ _ _ _ => wide 8720680096559 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 79] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 79] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 79] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [79] := branch (takeCase (fun _ _ _ _ => wide 77537047211 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 79] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 79] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 79] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [79] := branch (takeCase (fun _ _ _ _ => wide 1630084792373 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 79] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [79] := branch (takeCase (fun _ _ _ _ => common 395 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 79] := branch (takeCase row_6_1_2_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 79] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (capEnd (by decide))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [79] := branch (takeCase (fun _ _ _ _ => wide 62432930797463 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 79] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 79] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 79] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [79] := branch (takeCase (fun _ _ _ _ => wide 34648926932681 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 79] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 79] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 79] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 31, 79] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 79, 93, 95, 115, 155, 195, 237, 247, 285, 299, 345, 395, 403, 437, 465, 589, 713, 741, 897, 1027, 1185, 1209, 1235, 1311, 1495, 1501, 1767, 1817, 2015, 2139, 2185, 2449, 2945, 3081, 3565, 3705, 4485, 4503, 5135, 5451, 5681, 6045, 6555, 7347, 7505, 7657, 8835, 9085, 9269, 10695, 12245, 13547, 15405, 17043, 19513, 22515, 22971, 23621, 27255, 27807, 28405, 31837, 34523, 36735, 38285, 40641, 46345, 46531, 56327, 58539, 67735, 70863, 85215, 95511, 97565, 103569, 114855, 118105, 139035, 139593, 159185, 168981, 172615, 176111, 203205, 232655, 281635, 292695, 354315, 448799, 477555, 517845, 528333, 604903, 697965, 732251, 844905, 880555, 1070213, 1346397, 1814709, 2196753, 2243995, 2641665, 3024515, 3210639, 3661255, 5351065, 6731985, 9073545, 10983765, 13912769, 16053195, 41738307, 69563845]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 208691535 31 31 204185265 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 81 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*31^g*79^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*31^g*79^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 79 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 208691535 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 79))
  have ml : 81^3 ≤ m := by
    change 81*(81*81) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 81 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 81 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 81^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 81) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 208691535*81^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 81 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 81) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=79) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*31^g*79^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (79^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 13),
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 31),
        sigSum (by norm_num : Nat.Prime 79)]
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
    have lim : 3*N*81^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*79^(h-1)*m
  have en : 3*N*m = 208691535*M := by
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
  have pq : 81*81 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 79) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (41738307*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 208691535*M = 41738307*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (41738307*M) := (show Odd 41738307 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 79 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (79, 1, false)] 81 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*79^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := caseJ
