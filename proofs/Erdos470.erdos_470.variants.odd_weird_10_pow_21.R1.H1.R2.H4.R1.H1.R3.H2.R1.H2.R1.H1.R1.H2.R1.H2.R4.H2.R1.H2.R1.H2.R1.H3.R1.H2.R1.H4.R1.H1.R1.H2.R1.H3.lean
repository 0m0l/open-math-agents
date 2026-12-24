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
    85 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 85 n)
    (cap : 10^21 ≤ 3*(N*(85+2*n)^a)*(85+2*n)^2 ∨
      D*(85+2*n)^3 ≤ N*(84+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 85+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (84+2*n) (by omega)
      rw [show 84+2*n+1 = 85+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (84+2*n)^3*z) eq
      have pos : 0 < (84+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-42) (by omega)
  rw [show 85+2*(k-42)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 85 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*85^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*85^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*85^3) :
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
private lemma z_1_1_1_1_1_1_85 : safe 73086065 72253440 1 85 48 :=
  scan_sound 73086065 72253440 1 85 [(5,[]),(3,[]),(522404573,[(11,0),(403,404),(23,0),(507,408),(17,0),(304,403),(53,0),(803,405),(41,0),(13,0),(202,402),(11,0),(202,402),(403,404),(19,0),(705,405),(202,402),(304,403),(202,402),(903,408),(202,402),(17,0),(11,0),(309,403),(202,402),(23,0),(202,402),(1305,405),(202,402),(61,0),(202,402),(503,405),(202,402),(11,0),(202,402),(13,0),(59,0),(403,404),(17,0)]),(7,[]),(3,[]),(5,[]),(574366453,[(11,0),(5,0),(303,303),(19,0),(23,0),(202,302),(5,0),(17,0),(303,303),(202,302),(303,303),(5,0),(404,304),(202,302),(37,0),(202,302),(5,0),(202,302),(1105,308),(13,0),(303,303),(5,0),(11,0),(29,0),(17,0),(202,302),(5,0),(23,0),(47,0),(73,0),(505,307),(5,0),(13,0)]),(3,[]),(1204618673,[(403,404),(11,0),(5,0),(43,0),(304,403),(202,402),(19,0),(5,0),(404,404),(29,0),(308,403),(23,0),(5,0),(202,402),(905,407),(71,0),(73,0),(5,0),(503,405),(202,402),(13,0),(202,402),(5,0),(11,0),(403,404),(19,0),(31,0),(5,0),(304,403),(202,402),(503,407)]),(65,[]),(3,[]),(935300543,[(503,704),(5,0),(13,0),(19,0),(304,503),(11,0),(5,0),(202,702),(704,504),(47,0),(31,0),(5,0),(903,704),(67,0),(405,508),(13,0),(5,0),(202,702),(403,513),(202,502),(504,704),(5,0),(19,0),(202,502),(1103,504),(202,702),(5,0)]),(1204766473,[(29,0),(202,302),(53,0),(17,0),(303,303),(202,302),(43,0),(71,0),(303,303),(13,0),(303,303),(19,0),(705,305),(202,302),(303,303),(202,302),(41,0),(202,302),(404,304),(202,302),(17,0),(37,0),(13,0),(202,302),(805,308),(202,302),(303,303)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1795233451,[(202,302),(303,303),(17,0),(5,0),(202,302),(303,303),(202,302),(13,0),(5,0),(109,0),(11,0),(303,303),(202,302),(5,0),(202,302),(704,304),(107,0),(53,0),(5,0),(17,0)]),(3,[]),(1514501063,[(13,0),(304,1103),(5,0),(403,1105),(202,502),(47,0),(17,0),(5,0),(19,0),(903,504),(202,502),(405,1105),(5,0),(13,0),(202,502),(403,509),(202,1102),(5,0),(202,1102)]),(7,[]),(3,[]),(115,[]),(1700547103,[(23,0),(202,302),(504,304),(17,0),(53,0),(19,0),(303,303),(11,0),(13,0),(202,302),(303,303),(202,302),(303,303),(202,302),(1104,304),(43,0),(41,0)]),(3,[]),(11,[]),(5,[]),(3,[]),(1539863873,[(43,0),(89,0),(23,0),(53,0),(11,0),(13,0),(202,402),(404,404),(202,402),(305,403),(29,0),(403,404),(37,0),(509,405)]),(95,[]),(3,[]),(5,[]),(1232213401,[(303,303),(202,302),(505,307),(5,0),(31,0),(202,302),(303,303),(11,0),(5,0),(202,302),(113,0),(13,0),(303,303)]),(3,[]),(7,[]),(1011851815,[(303,303),(202,302),(79,0),(31,0),(5,0),(202,302),(11,0),(202,302),(1904,304),(5,0),(73,0),(23,0)]),(3,[]),(855742499,[(5,0),(903,804),(202,502),(31,0),(11,0),(5,0),(202,802),(403,507),(202,502),(504,804),(5,0)]),(13,[]),(3,[]),(2411295689,[(17,0),(5,0),(13,0),(202,402),(304,403),(202,402),(5,0),(202,402),(73,0),(31,0),(11,0)]),(5,[]),(3,[]),(1582102103,[(19,0),(89,0),(11,0),(37,0),(71,0),(73,0),(83,0),(23,0),(307,503),(202,502)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_181 : safe 73086065 72253440 1 181 41 :=
  scan_sound 73086065 72253440 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2767376747,[(405,705),(5,0),(304,703),(13,0),(109,0),(11,0),(5,0),(202,702),(41,0)]),(631893781,[(29,0),(23,0),(5,0),(19,0),(303,303),(11,0),(705,305),(5,0)]),(3,[]),(2081883857,[(202,402),(503,407),(5,0),(181,0),(202,402),(305,403),(13,0),(5,0)]),(1058561923,[(202,302),(303,303),(202,302),(79,0),(11,0),(113,0),(202,302),(303,303)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2809968823,[(303,303),(202,302),(5,0),(137,0),(193,0),(29,0),(303,303)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1105343179,[(31,0),(5,0),(202,302),(11,0),(137,0),(303,303)]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(180024443,[(202,502),(151,0),(202,502),(405,505),(43,0)]),(610851877,[(303,303),(5,0),(303,303),(202,302),(517,311)]),(3,[]),(5,[]),(13,[]),(3,[]),(2784286319,[(11,0),(17,0),(31,0),(5,0),(202,1902)]),(11,[]),(3,[]),(1641048533,[(83,0),(5,0),(41,0),(17,0),(202,402)]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_85 : safe 73086065 72253440 2 85 48 :=
  scan_sound 73086065 72253440 2 85 [(5,[]),(3,[]),(15637292581,[]),(7,[]),(3,[]),(5,[]),(115912506133,[]),(3,[]),(17472507229,[]),(99471956389,[]),(3,[]),(65,[]),(114999154573,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(79285375957,[]),(3,[]),(79269172333,[]),(7,[]),(3,[]),(154646035525,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(180126771589,[]),(3,[]),(5,[]),(187548877357,[]),(3,[]),(7,[]),(95,[]),(3,[]),(223222824997,[]),(13,[]),(3,[]),(199045936909,[]),(5,[]),(3,[]),(402426592717,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_181 : safe 73086065 72253440 2 181 41 :=
  scan_sound 73086065 72253440 2 181 [(172745024701,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(325076217685,[]),(3,[]),(95,[]),(306107344741,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(36404490133,[]),(3,[]),(688293639469,[]),(282939815005,[]),(3,[]),(658280477317,[]),(5,[]),(3,[]),(95,[]),(763508772469,[]),(3,[]),(5,[]),(13,[]),(3,[]),(208770567709,[]),(11,[]),(3,[]),(76219651285,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_85 : safe 73086065 72253440 3 85 48 :=
  scan_sound 73086065 72253440 3 85 [(5,[]),(3,[]),(1156122278573,[]),(7,[]),(3,[]),(5,[]),(13248302303029,[]),(3,[]),(1801195863449,[]),(65,[]),(3,[]),(4485029200439,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(10986821517739,[]),(3,[]),(5130679985231,[]),(7,[]),(3,[]),(115,[]),(38300543927383,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21748886032073,[]),(1235,[]),(3,[]),(5,[]),(17219974638289,[]),(3,[]),(7,[]),(2684740211311,[]),(3,[]),(63984055789139,[]),(13,[]),(3,[]),(27425359936481,[]),(5,[]),(3,[]),(53372193523583,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_181 : safe 73086065 72253440 3 181 41 :=
  scan_sound 73086065 72253440 3 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(54705933877739,[]),(36495217901461,[]),(3,[]),(64831853300729,[]),(16123518878323,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(104077653372319,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(143884771351051,[]),(3,[]),(95,[]),(1495,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(42043043538373,[]),(3,[]),(5,[]),(13,[]),(3,[]),(187092322283975,[]),(11,[]),(3,[]),(235155924959189,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_85 : safe 73086065 72253440 4 85 22 :=
  scan_sound 73086065 72253440 4 85 [(5,[]),(3,[]),(460062287274613,[]),(7,[]),(3,[]),(5,[]),(155,[]),(3,[]),(155,[]),(1082756111087989,[]),(3,[]),(655833988794469,[]),(155,[]),(3,[]),(2018793635298325,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(585394839218389,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 73086065 72253440 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=89) (join z_1_1_1_1_1_1_85 z_1_1_1_1_1_1_181) (by decide)
  · exact block (n:=89) (join z_1_1_1_1_1_2_85 z_1_1_1_1_1_2_181) (by decide)
  · exact block (n:=89) (join z_1_1_1_1_1_3_85 z_1_1_1_1_1_3_181) (by decide)
  · exact block (n:=22) z_1_1_1_1_1_4_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 880555 860160 [83] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3810687145247 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_85 : safe 2265668015 2242114560 1 85 48 :=
  scan_sound 2265668015 2242114560 1 85 [(5,[]),(3,[]),(38150061443,[]),(7,[]),(3,[]),(5,[]),(32821647979,[]),(3,[]),(39105011759,[]),(65,[]),(3,[]),(31128809057,[]),(23004386263,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(54459623413,[]),(3,[]),(48511043417,[]),(7,[]),(3,[]),(115,[]),(7457920513,[]),(3,[]),(11,[]),(5,[]),(3,[]),(33531713183,[]),(95,[]),(3,[]),(5,[]),(41482748743,[]),(3,[]),(7,[]),(43422113017,[]),(3,[]),(52972361597,[]),(13,[]),(3,[]),(27946780439,[]),(5,[]),(3,[]),(12655473353,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_181 : safe 2265668015 2242114560 1 181 48 :=
  scan_sound 2265668015 2242114560 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(56796566837,[]),(18963341899,[]),(3,[]),(55094037263,[]),(70737634333,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(44765295721,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(35841198037,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(30079553573,[]),(11755324219,[]),(3,[]),(5,[]),(13,[]),(3,[]),(18286669745,[]),(11,[]),(3,[]),(78485823371,[]),(7,[]),(3,[]),(12234904925,[]),(5,[]),(3,[]),(65132628983,[]),(98063589061,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_277 : safe 2265668015 2242114560 1 277 6 :=
  scan_sound 2265668015 2242114560 1 277 [(51310865695,[]),(3,[]),(65616193859,[]),(13138586449,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_85 : safe 2265668015 2242114560 2 85 48 :=
  scan_sound 2265668015 2242114560 2 85 [(5,[]),(3,[]),(2243324173627,[]),(7,[]),(3,[]),(5,[]),(129350101579,[]),(3,[]),(2372975046403,[]),(681127722427,[]),(3,[]),(65,[]),(3885001585363,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4076324738443,[]),(3,[]),(4079485274611,[]),(7,[]),(3,[]),(6557015345947,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(8049211601371,[]),(3,[]),(5,[]),(6554059334707,[]),(3,[]),(7,[]),(95,[]),(3,[]),(4498544096059,[]),(13,[]),(3,[]),(7270019711827,[]),(5,[]),(3,[]),(4263132129427,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_181 : safe 2265668015 2242114560 2 181 48 :=
  scan_sound 2265668015 2242114560 2 181 [(12004694966179,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(14212669606411,[]),(3,[]),(95,[]),(13589719425019,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(20793078707659,[]),(3,[]),(12537871061299,[]),(9041433656323,[]),(3,[]),(12602930928859,[]),(5,[]),(3,[]),(95,[]),(22531497110251,[]),(3,[]),(5,[]),(13,[]),(3,[]),(9964528406083,[]),(11,[]),(3,[]),(16560071488651,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(8882790741739,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_277 : safe 2265668015 2242114560 2 277 6 :=
  scan_sound 2265668015 2242114560 2 277 [(95,[]),(3,[]),(28301768976571,[]),(27066549164035,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_85 : safe 2265668015 2242114560 3 85 44 :=
  scan_sound 2265668015 2242114560 3 85 [(5,[]),(3,[]),(193697272929203,[]),(7,[]),(3,[]),(5,[]),(176353846427179,[]),(3,[]),(456456647437127,[]),(65,[]),(3,[]),(357575121640169,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(692705708186869,[]),(3,[]),(823260491568593,[]),(7,[]),(3,[]),(115,[]),(535416611034313,[]),(3,[]),(11,[]),(5,[]),(3,[]),(223377312322583,[]),(1235,[]),(3,[]),(5,[]),(1160615503554319,[]),(3,[]),(7,[]),(645831971947441,[]),(3,[]),(916067079881549,[]),(13,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 2265668015 2242114560 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=102) (join z_1_1_1_2_1_1_85 (join z_1_1_1_2_1_1_181 z_1_1_1_2_1_1_277)) (by decide)
  · exact block (n:=102) (join z_1_1_1_2_1_2_85 (join z_1_1_1_2_1_2_181 z_1_1_1_2_1_2_277)) (by decide)
  · exact block (n:=44) z_1_1_1_2_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 27297205 26691840 [83] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 1235 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [83] := branch (takeCase (fun _ _ _ _ => wide 99323898187 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [83] := branch (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 83] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_85 : safe 1680979495 1664839680 1 85 48 :=
  scan_sound 1680979495 1664839680 1 85 [(5,[]),(3,[]),(25268222251,[]),(7,[]),(3,[]),(5,[]),(22847844563,[]),(3,[]),(6837443959,[]),(65,[]),(3,[]),(9534767257,[]),(30254319071,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(12962203277,[]),(3,[]),(4036331473,[]),(7,[]),(3,[]),(115,[]),(17688068921,[]),(3,[]),(11,[]),(5,[]),(3,[]),(30311298151,[]),(95,[]),(3,[]),(5,[]),(2820724175,[]),(3,[]),(7,[]),(45218310257,[]),(3,[]),(39509574613,[]),(13,[]),(3,[]),(2409723679,[]),(5,[]),(3,[]),(12061287361,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_181 : safe 1680979495 1664839680 1 181 48 :=
  scan_sound 1680979495 1664839680 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(8730417613,[]),(51063167411,[]),(3,[]),(53552093527,[]),(53649699701,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(26195611745,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(9102147437,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(12460550461,[]),(17847660323,[]),(3,[]),(5,[]),(13,[]),(3,[]),(36873239401,[]),(11,[]),(3,[]),(63857315059,[]),(7,[]),(3,[]),(8862288565,[]),(5,[]),(3,[]),(40889476351,[]),(334219997,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_277 : safe 1680979495 1664839680 1 277 18 :=
  scan_sound 1680979495 1664839680 1 277 [(59333226215,[]),(3,[]),(44006297323,[]),(7699464713,[]),(3,[]),(7,[]),(17,[]),(3,[]),(8343538999,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(49157801537,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_85 : safe 1680979495 1664839680 2 85 48 :=
  scan_sound 1680979495 1664839680 2 85 [(5,[]),(3,[]),(1217465038115,[]),(7,[]),(3,[]),(5,[]),(1385835269555,[]),(3,[]),(249711231659,[]),(3242158194083,[]),(3,[]),(65,[]),(3295716210683,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4858560443123,[]),(3,[]),(657611984411,[]),(7,[]),(3,[]),(3865944347651,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(4591356422339,[]),(3,[]),(5,[]),(6488687142491,[]),(3,[]),(7,[]),(95,[]),(3,[]),(2269756005155,[]),(13,[]),(3,[]),(4986828514427,[]),(5,[]),(3,[]),(5352675765179,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_181 : safe 1680979495 1664839680 2 181 48 :=
  scan_sound 1680979495 1664839680 2 181 [(9741505634891,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(6552148837235,[]),(3,[]),(95,[]),(811436377571,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(9099312422195,[]),(3,[]),(4124540140379,[]),(755508704171,[]),(3,[]),(2497929062339,[]),(5,[]),(3,[]),(95,[]),(7186371805523,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7541704835051,[]),(11,[]),(3,[]),(18021297166835,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(5575928978771,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_277 : safe 1680979495 1664839680 2 277 18 :=
  scan_sound 1680979495 1664839680 2 277 [(95,[]),(3,[]),(2745290017955,[]),(16782723035051,[]),(3,[]),(7,[]),(17,[]),(3,[]),(261578767403,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(2665695347387,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_85 : safe 1680979495 1664839680 3 85 48 :=
  scan_sound 1680979495 1664839680 3 85 [(5,[]),(3,[]),(172309075194331,[]),(7,[]),(3,[]),(5,[]),(169663427565203,[]),(3,[]),(250620649885135,[]),(65,[]),(3,[]),(157785220039393,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(602754182796173,[]),(3,[]),(735664319277193,[]),(7,[]),(3,[]),(115,[]),(244350649255361,[]),(3,[]),(11,[]),(5,[]),(3,[]),(258920691717151,[]),(1235,[]),(3,[]),(5,[]),(969456447001943,[]),(3,[]),(7,[]),(841180802899817,[]),(3,[]),(456996374205733,[]),(13,[]),(3,[]),(1281781310105287,[]),(5,[]),(3,[]),(1286168938343641,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_181 : safe 1680979495 1664839680 3 181 1 :=
  scan_sound 1680979495 1664839680 3 181 [(65,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1680979495 1664839680 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=114) (join z_1_1_2_1_1_1_85 (join z_1_1_2_1_1_1_181 z_1_1_2_1_1_1_277)) (by decide)
  · exact block (n:=114) (join z_1_1_2_1_1_2_85 (join z_1_1_2_1_1_2_181 z_1_1_2_1_1_2_277)) (by decide)
  · exact block (n:=49) (join z_1_1_2_1_1_3_85 z_1_1_2_1_1_3_181) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 20252765 19819520 [83] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [83] := branch (takeCase (fun _ _ _ _ => wide 2007746093 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 1235 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [83] := branch (takeCase (fun _ _ _ _ => wide 3129478435949 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 83] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_85 : safe 38662528385 38294323200 1 85 48 :=
  scan_sound 38662528385 38294323200 1 85 [(5,[]),(3,[]),(112124667917,[]),(7,[]),(3,[]),(5,[]),(415232618149,[]),(3,[]),(454143912353,[]),(65,[]),(3,[]),(341925151439,[]),(185706184057,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(242246095099,[]),(3,[]),(348738338903,[]),(7,[]),(3,[]),(115,[]),(113116862767,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1123280293937,[]),(95,[]),(3,[]),(5,[]),(1047408136969,[]),(3,[]),(7,[]),(971921533111,[]),(3,[]),(413897294579,[]),(13,[]),(3,[]),(1059887128121,[]),(5,[]),(3,[]),(1107024579047,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_181 : safe 38662528385 38294323200 1 181 48 :=
  scan_sound 38662528385 38294323200 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(510094303163,[]),(460363126981,[]),(3,[]),(716859898049,[]),(375359304787,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(682145203783,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(98395704091,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(321510392267,[]),(364350530773,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1497992974463,[]),(11,[]),(3,[]),(1536152102789,[]),(7,[]),(3,[]),(615765352211,[]),(5,[]),(3,[]),(1979430636377,[]),(1381900734763,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_277 : safe 38662528385 38294323200 1 277 19 :=
  scan_sound 38662528385 38294323200 1 277 [(1747132103089,[]),(3,[]),(136413567053,[]),(462480327391,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1249230016481,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(852427819879,[]),(3,[]),(65,[]),(1162702447021,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_85 : safe 38662528385 38294323200 2 85 48 :=
  scan_sound 38662528385 38294323200 2 85 [(5,[]),(3,[]),(42391268462293,[]),(7,[]),(3,[]),(5,[]),(33033095029957,[]),(3,[]),(12028231486093,[]),(42263085599317,[]),(3,[]),(65,[]),(65588145144253,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(121875068531077,[]),(3,[]),(46337623904413,[]),(7,[]),(3,[]),(82571873526517,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(55805207198773,[]),(3,[]),(5,[]),(10643566027357,[]),(3,[]),(7,[]),(95,[]),(3,[]),(28060293351637,[]),(13,[]),(3,[]),(7237644216637,[]),(5,[]),(3,[]),(31379204555773,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_181 : safe 38662528385 38294323200 2 181 48 :=
  scan_sound 38662528385 38294323200 2 181 [(28971823680493,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(253930455110917,[]),(3,[]),(95,[]),(94158043773973,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21137190408517,[]),(3,[]),(236423128409437,[]),(309034591175053,[]),(3,[]),(130627956978997,[]),(5,[]),(3,[]),(95,[]),(76319333147173,[]),(3,[]),(5,[]),(13,[]),(3,[]),(304370194808653,[]),(11,[]),(3,[]),(366079919153797,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(500479007110693,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_277 : safe 38662528385 38294323200 2 277 14 :=
  scan_sound 38662528385 38294323200 2 277 [(95,[]),(3,[]),(472000450376533,[]),(251502944118157,[]),(3,[]),(7,[]),(17,[]),(3,[]),(586461800557837,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_3_85 : safe 38662528385 38294323200 3 85 7 :=
  scan_sound 38662528385 38294323200 3 85 [(5,[]),(3,[]),(2186605762515677,[]),(7,[]),(3,[]),(5,[]),(1545579654385381,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 38662528385 38294323200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=115) (join z_1_1_3_1_1_1_85 (join z_1_1_3_1_1_1_181 z_1_1_3_1_1_1_277)) (by decide)
  · exact block (n:=110) (join z_1_1_3_1_1_2_85 (join z_1_1_3_1_1_2_181 z_1_1_3_1_1_2_277)) (by decide)
  · exact block (n:=7) z_1_1_3_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 465813595 455884800 [83] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [83] := branch (takeCase (fun _ _ _ _ => wide 111573190363 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 83] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [83] := branch (takeCase (fun _ _ _ _ => wide 53483699651 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [83] := branch (takeCase (fun _ _ _ _ => wide 4367408857181 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 83] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 83] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [83] := branch (takeCase (fun _ _ _ _ => wide 70772666109587 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 83] := branch (takeCase row_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 31, 83] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_85 : safe 1388635235 1376428032 1 85 48 :=
  scan_sound 1388635235 1376428032 1 85 [(5,[]),(3,[]),(18184023887,[]),(7,[]),(3,[]),(5,[]),(30533730775,[]),(3,[]),(130335212459,[]),(13,[]),(3,[]),(124184439077,[]),(15352616947,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(73568304125,[]),(7,[]),(3,[]),(23,[]),(19782747973,[]),(3,[]),(11,[]),(5,[]),(3,[]),(6150334427,[]),(19,[]),(3,[]),(5,[]),(183562731811,[]),(3,[]),(7,[]),(170219233309,[]),(3,[]),(109931112881,[]),(13,[]),(3,[]),(95807197235,[]),(5,[]),(3,[]),(39353393453,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_181 : safe 1388635235 1376428032 1 181 48 :=
  scan_sound 1388635235 1376428032 1 181 [(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(177752212553,[]),(163443919159,[]),(3,[]),(240754598411,[]),(37528629457,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(78631100749,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(101681498473,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(22908491513,[]),(308878338535,[]),(3,[]),(5,[]),(13,[]),(3,[]),(79590339509,[]),(11,[]),(3,[]),(11663653751,[]),(7,[]),(3,[]),(67040843537,[]),(5,[]),(3,[]),(64870086803,[]),(339900426265,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_277 : safe 1388635235 1376428032 1 277 32 :=
  scan_sound 1388635235 1376428032 1 277 [(167605112923,[]),(3,[]),(118499095055,[]),(252104132053,[]),(3,[]),(7,[]),(17,[]),(3,[]),(49240332395,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(157844378029,[]),(3,[]),(13,[]),(216797446447,[]),(3,[]),(426526741955,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(83,[]),(3,[]),(5,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_85 : safe 1388635235 1376428032 2 85 48 :=
  scan_sound 1388635235 1376428032 2 85 [(5,[]),(3,[]),(3618462439399,[]),(7,[]),(3,[]),(5,[]),(785205128503,[]),(3,[]),(1258609756879,[]),(7808892667495,[]),(3,[]),(13,[]),(10959058795999,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(19519057086847,[]),(7,[]),(3,[]),(9329945537863,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(8851547935495,[]),(3,[]),(5,[]),(3349378596031,[]),(3,[]),(7,[]),(19,[]),(3,[]),(11118751577575,[]),(13,[]),(3,[]),(24594211844191,[]),(5,[]),(3,[]),(35285436892831,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_181 : safe 1388635235 1376428032 2 181 48 :=
  scan_sound 1388635235 1376428032 2 181 [(44738907824623,[]),(3,[]),(5,[]),(11,[]),(3,[]),(403,[]),(8403804491767,[]),(3,[]),(19,[]),(45052013001127,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(51994487887543,[]),(3,[]),(2565390908863,[]),(54035247097807,[]),(3,[]),(23878832948743,[]),(5,[]),(3,[]),(19,[]),(66100765407319,[]),(3,[]),(5,[]),(13,[]),(3,[]),(69238200590095,[]),(11,[]),(3,[]),(32229177377911,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(46265123451991,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_277 : safe 1388635235 1376428032 2 277 32 :=
  scan_sound 1388635235 1376428032 2 277 [(19,[]),(3,[]),(79496052083047,[]),(68528636613583,[]),(3,[]),(7,[]),(17,[]),(3,[]),(15808721167951,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(118131499499935,[]),(3,[]),(19,[]),(46085253373351,[]),(3,[]),(3974372459263,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(113033758551535,[]),(3,[]),(5,[]),(2705060198167,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_85 : safe 1388635235 1376428032 3 85 48 :=
  scan_sound 1388635235 1376428032 3 85 [(5,[]),(3,[]),(130801149801023,[]),(7,[]),(3,[]),(5,[]),(152439879423127,[]),(3,[]),(92100212111651,[]),(65,[]),(3,[]),(175735522468301,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(203149303261781,[]),(7,[]),(3,[]),(115,[]),(681466381687597,[]),(3,[]),(11,[]),(5,[]),(3,[]),(265199647222067,[]),(247,[]),(3,[]),(5,[]),(305120441331211,[]),(3,[]),(7,[]),(892472419354549,[]),(3,[]),(840820850034881,[]),(13,[]),(3,[]),(512990153824955,[]),(5,[]),(3,[]),(1385681561665637,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_181 : safe 1388635235 1376428032 3 181 4 :=
  scan_sound 1388635235 1376428032 3 181 [(13,[]),(3,[]),(5,[]),(11,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1388635235 1376428032 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=128) (join z_1_2_1_1_1_1_85 (join z_1_2_1_1_1_1_181 z_1_2_1_1_1_1_277)) (by decide)
  · exact block (n:=128) (join z_1_2_1_1_1_2_85 (join z_1_2_1_1_1_2_181 z_1_2_1_1_1_2_277)) (by decide)
  · exact block (n:=52) (join z_1_2_1_1_1_3_85 z_1_2_1_1_1_3_181) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 16730545 16386048 [83] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [83] := branch (takeCase (fun _ _ _ _ => wide 33166083241 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [83] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 247 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [83] := branch (takeCase (fun _ _ _ _ => wide 6346980405481 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 83] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [83] := branch (takeCase (fun _ _ _ _ => wide 20850260129 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [83] := branch (takeCase (fun _ _ _ _ => wide 911940964895 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [83] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 83] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [83] := branch (takeCase (fun _ _ _ _ => wide 2679432199 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [83] := branch (takeCase (fun _ _ _ _ => wide 1360557890329 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 83] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [83] := branch (takeCase (fun _ _ _ _ => wide 8729415595409 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [83] := branch (takeCase (fun _ _ _ _ => wide 47268761833871 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 83] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (capEnd (by decide))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [83] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 83] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 31, 83] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_85 : safe 26384069465 26155745280 1 85 48 :=
  scan_sound 26384069465 26155745280 1 85 [(5,[]),(3,[]),(467944346453,[]),(7,[]),(3,[]),(5,[]),(346946918317,[]),(3,[]),(325644587273,[]),(65,[]),(3,[]),(81222502631,[]),(66294367393,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(462703673587,[]),(3,[]),(227349624239,[]),(7,[]),(3,[]),(115,[]),(680476800583,[]),(3,[]),(11,[]),(5,[]),(3,[]),(619710611993,[]),(95,[]),(3,[]),(5,[]),(481444215985,[]),(3,[]),(7,[]),(280407475471,[]),(3,[]),(252390641579,[]),(13,[]),(3,[]),(859945186145,[]),(5,[]),(3,[]),(932294721983,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_181 : safe 26384069465 26155745280 1 181 48 :=
  scan_sound 26384069465 26155745280 1 181 [(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(30711975347,[]),(946793455309,[]),(3,[]),(198501057833,[]),(636185464843,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(738542978335,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(650101807123,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(460545926723,[]),(1103476322653,[]),(3,[]),(5,[]),(13,[]),(3,[]),(757898823191,[]),(11,[]),(3,[]),(440746847117,[]),(7,[]),(3,[]),(1013795838155,[]),(5,[]),(3,[]),(772641830273,[]),(521056367779,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_277 : safe 26384069465 26155745280 1 277 35 :=
  scan_sound 26384069465 26155745280 1 277 [(564687570841,[]),(3,[]),(311064550805,[]),(161876471671,[]),(3,[]),(7,[]),(17,[]),(3,[]),(165599920457,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1009447460671,[]),(3,[]),(65,[]),(760996099573,[]),(3,[]),(1530620307857,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(415,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_85 : safe 26384069465 26155745280 2 85 48 :=
  scan_sound 26384069465 26155745280 2 85 [(5,[]),(3,[]),(29733231340381,[]),(7,[]),(3,[]),(5,[]),(14905772198605,[]),(3,[]),(2695246019029,[]),(6413964350173,[]),(3,[]),(65,[]),(52651451563141,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(26820696475021,[]),(3,[]),(22567674615397,[]),(7,[]),(3,[]),(26464844721277,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(4664325539773,[]),(3,[]),(5,[]),(33477022735909,[]),(3,[]),(7,[]),(95,[]),(3,[]),(89217160934749,[]),(13,[]),(3,[]),(3349277634565,[]),(5,[]),(3,[]),(160141932308677,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_181 : safe 26384069465 26155745280 2 181 48 :=
  scan_sound 26384069465 26155745280 2 181 [(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(182998874903821,[]),(3,[]),(95,[]),(52462342568605,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(9442207042381,[]),(3,[]),(197124492794149,[]),(62953373403349,[]),(3,[]),(115003917838525,[]),(5,[]),(3,[]),(95,[]),(183939593713453,[]),(3,[]),(5,[]),(13,[]),(3,[]),(311390105689237,[]),(11,[]),(3,[]),(208512242785933,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(194844408261421,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_277 : safe 26384069465 26155745280 2 277 30 :=
  scan_sound 26384069465 26155745280 2 277 [(95,[]),(3,[]),(271282279228381,[]),(294013903523029,[]),(3,[]),(7,[]),(17,[]),(3,[]),(97469816070229,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(410945591001541,[]),(3,[]),(95,[]),(448386227824285,[]),(3,[]),(351415401801445,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(106809910791733,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_85 : safe 26384069465 26155745280 3 85 10 :=
  scan_sound 26384069465 26155745280 3 85 [(5,[]),(3,[]),(1501423235383973,[]),(7,[]),(3,[]),(5,[]),(2073118253715949,[]),(3,[]),(2124533362992305,[]),(65,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 26384069465 26155745280 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=131) (join z_1_3_1_1_1_1_85 (join z_1_3_1_1_1_1_181 z_1_3_1_1_1_1_277)) (by decide)
  · exact block (n:=126) (join z_1_3_1_1_1_2_85 (join z_1_3_1_1_1_2_181 z_1_3_1_1_1_2_277)) (by decide)
  · exact block (n:=10) z_1_3_1_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 317880355 311377920 [83] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [83] := branch (takeCase (fun _ _ _ _ => wide 55214115283 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 83] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [83] := branch (takeCase (fun _ _ _ _ => wide 117298810619 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [83] := branch (takeCase (fun _ _ _ _ => wide 1344850459301 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 83] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [83] := branch (takeCase (fun _ _ _ _ => wide 464389149373 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [83] := branch (takeCase (fun _ _ _ _ => wide 62606047883683 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 83] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (capEnd (by decide))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [83] := branch (takeCase (fun _ _ _ _ => wide 49136027399243 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 83] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 31, 83] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [83] := branch (takeCase (fun _ _ _ _ => wide 351218153695 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [83] := branch (takeCase (fun _ _ _ _ => wide 2544236654401 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [83] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 83] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (capEnd (by decide)))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [83] := branch (takeCase (fun _ _ _ _ => wide 6529804096121 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [83] := branch (takeCase (fun _ _ _ _ => wide 78334990250087 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 83] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [83] := branch (takeCase (fun _ _ _ _ => wide 33072644004847 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 83] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 83] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [83] := branch (takeCase (fun _ _ _ _ => wide 1746095338885 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [83] := branch (takeCase (fun _ _ _ _ => wide 33574573830619 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 83] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [83] := branch (takeCase (fun _ _ _ _ => wide 7985550900419 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 83] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 83] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [83] := branch (takeCase (fun _ _ _ _ => wide 94319441532679 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 83] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 83] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 31, 83] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_85 : safe 950118845 944455680 1 85 48 :=
  scan_sound 950118845 944455680 1 85 [(5,[]),(3,[]),(14925187601,[(3,409)]),(7,[]),(3,[]),(5,[]),(4440525961,[]),(3,[]),(6239604533,[]),(65,[]),(3,[]),(16767731195,[]),(16241715181,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(17893067671,[]),(3,[]),(20270922275,[]),(7,[]),(3,[]),(115,[]),(17805114331,[]),(3,[]),(11,[]),(5,[]),(3,[]),(15684700421,[]),(95,[]),(3,[]),(5,[]),(433503421,[]),(3,[]),(7,[]),(2617027075,[]),(3,[]),(7282277615,[]),(13,[]),(3,[]),(24390227885,[]),(5,[]),(3,[]),(26890408691,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_181 : safe 950118845 944455680 1 181 48 :=
  scan_sound 950118845 944455680 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26708132183,[]),(28760695081,[]),(3,[]),(2911333589,[]),(17676331471,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(35918243539,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(24664535095,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(43423079591,[]),(24295878265,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21723469163,[]),(11,[]),(3,[]),(41444562665,[]),(7,[]),(3,[]),(48492817295,[]),(5,[]),(3,[]),(26046131021,[]),(46001831815,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_277 : safe 950118845 944455680 1 277 48 :=
  scan_sound 950118845 944455680 1 277 [(8360521861,[]),(3,[]),(44321734481,[]),(51257120587,[]),(3,[]),(7,[]),(17,[]),(3,[]),(23645762165,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(12764803699,[]),(3,[]),(65,[]),(19662971953,[]),(3,[]),(48730524701,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(415,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(5340291851,[]),(45962957821,[]),(3,[]),(23370228617,[]),(5,[]),(3,[]),(14260130351,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_373 : safe 950118845 944455680 1 373 48 :=
  scan_sound 950118845 944455680 1 373 [(6562226725,[]),(3,[]),(13,[]),(95,[]),(3,[]),(48923452055,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(18925423309,[]),(3,[]),(42829917401,[]),(13,[]),(3,[]),(11,[]),(42587013841,[]),(3,[]),(7,[]),(5,[]),(3,[]),(68073982211,[]),(44558707189,[]),(3,[]),(5,[]),(7,[]),(3,[]),(36301420007,[]),(155,[]),(3,[]),(19,[]),(46393346911,[]),(3,[]),(46278035627,[]),(5,[]),(3,[]),(72284436521,[]),(11,[]),(3,[]),(5,[]),(46088740129,[]),(3,[]),(22635104909,[]),(76456569031,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_469 : safe 950118845 944455680 1 469 17 :=
  scan_sound 950118845 944455680 1 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(11823367991,[]),(13,[]),(3,[]),(5,[]),(62877210031,[]),(3,[]),(29197073531,[]),(17,[]),(3,[]),(7,[]),(8979829171,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_85 : safe 950118845 944455680 2 85 48 :=
  scan_sound 950118845 944455680 2 85 [(5,[]),(3,[]),(1253621686393,[]),(7,[]),(3,[]),(5,[]),(1488422247721,[]),(3,[]),(109326884497,[]),(1434117292537,[]),(3,[]),(65,[]),(1436011042177,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(981940496617,[]),(3,[]),(2076662394337,[]),(7,[]),(3,[]),(510295631641,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(515030776153,[]),(3,[]),(5,[]),(3973444510369,[]),(3,[]),(7,[]),(95,[]),(3,[]),(2924330623609,[]),(13,[]),(3,[]),(3524065628929,[]),(5,[]),(3,[]),(5605551670465,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_181 : safe 950118845 944455680 2 181 48 :=
  scan_sound 950118845 944455680 2 181 [(4153868245873,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(5825233572457,[]),(3,[]),(95,[]),(2643331716793,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3017140814761,[]),(3,[]),(6406192390561,[]),(498517729681,[]),(3,[]),(3600492930649,[]),(5,[]),(3,[]),(95,[]),(3314191091209,[]),(3,[]),(5,[]),(13,[]),(3,[]),(4902707819089,[]),(11,[]),(3,[]),(8866412047849,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(2986153159177,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_277 : safe 950118845 944455680 2 277 48 :=
  scan_sound 950118845 944455680 2 277 [(95,[]),(3,[]),(7038748974841,[]),(9095471535505,[]),(3,[]),(7,[]),(17,[]),(3,[]),(4042806801169,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(15024395160001,[]),(3,[]),(95,[]),(166290641593,[]),(3,[]),(10863232902241,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(4101087399793,[]),(3,[]),(5,[]),(7317971722057,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(16917842281465,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_373 : safe 950118845 944455680 2 373 48 :=
  scan_sound 950118845 944455680 2 373 [(65,[]),(3,[]),(13,[]),(23033531420497,[]),(3,[]),(3746039692009,[]),(5,[]),(3,[]),(24647910334801,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(3863696937673,[]),(13,[]),(3,[]),(11,[]),(13682516229625,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(14759750071825,[]),(3,[]),(5,[]),(7,[]),(3,[]),(30752064730441,[]),(29661918285961,[]),(3,[]),(19,[]),(155,[]),(3,[]),(36358002077137,[]),(5,[]),(3,[]),(11127210262633,[]),(11,[]),(3,[]),(5,[]),(25714970487961,[]),(3,[]),(24896932965313,[]),(95,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_469 : safe 950118845 944455680 2 469 17 :=
  scan_sound 950118845 944455680 2 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(20487791400361,[]),(13,[]),(3,[]),(5,[]),(32298846315769,[]),(3,[]),(33758534024113,[]),(17,[]),(3,[]),(7,[]),(20451319963969,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_85 : safe 950118845 944455680 3 85 48 :=
  scan_sound 950118845 944455680 3 85 [(5,[]),(3,[]),(128027924012321,[]),(7,[]),(3,[]),(5,[]),(109165814870473,[]),(3,[]),(195460075455677,[]),(65,[]),(3,[]),(221261880030803,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(48713034588823,[]),(3,[]),(119108930732747,[]),(7,[]),(3,[]),(115,[]),(331991740684531,[]),(3,[]),(11,[]),(5,[]),(3,[]),(29437487144621,[]),(1235,[]),(3,[]),(5,[]),(278400771236053,[]),(3,[]),(7,[]),(225440299516267,[]),(3,[]),(878442196453343,[]),(13,[]),(3,[]),(711671701742117,[]),(5,[]),(3,[]),(1032640398636731,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_181 : safe 950118845 944455680 3 181 12 :=
  scan_sound 950118845 944455680 3 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(57599171138519,[]),(1184793409475497,[]),(3,[]),(9258010940573,[]),(60354509958271,[]),(3,[]),(7,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 950118845 944455680 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=209) (join (join z_2_1_1_1_1_1_85 z_2_1_1_1_1_1_181) (join z_2_1_1_1_1_1_277 (join z_2_1_1_1_1_1_373 z_2_1_1_1_1_1_469))) (by decide)
  · exact block (n:=209) (join (join z_2_1_1_1_1_2_85 z_2_1_1_1_1_2_181) (join z_2_1_1_1_1_2_277 (join z_2_1_1_1_1_2_373 z_2_1_1_1_1_2_469))) (by decide)
  · exact block (n:=60) (join z_2_1_1_1_1_3_85 z_2_1_1_1_1_3_181) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 11447215 11243520 [83] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_85 : safe 29453684195 29307640320 1 85 48 :=
  scan_sound 29453684195 29307640320 1 85 [(5,[]),(3,[]),(190311336911,[]),(7,[]),(3,[]),(5,[]),(240361355863,[]),(3,[]),(503374131755,[]),(65,[]),(3,[]),(372269510309,[]),(590435513971,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(442874930569,[]),(3,[]),(672404096381,[]),(7,[]),(3,[]),(115,[]),(387942094021,[]),(3,[]),(11,[]),(5,[]),(3,[]),(360332147291,[]),(95,[]),(3,[]),(5,[]),(810968187811,[]),(3,[]),(7,[]),(245380125085,[]),(3,[]),(469330815281,[]),(13,[]),(3,[]),(81032763059,[]),(5,[]),(3,[]),(1034760780461,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_181 : safe 29453684195 29307640320 1 181 48 :=
  scan_sound 29453684195 29307640320 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(769782527945,[]),(320277553591,[]),(3,[]),(148640035979,[]),(590855004241,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(457355881165,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(987355753705,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(158424117881,[]),(873821050471,[]),(3,[]),(5,[]),(13,[]),(3,[]),(131794252085,[]),(11,[]),(3,[]),(653791658999,[]),(7,[]),(3,[]),(276085560977,[]),(5,[]),(3,[]),(896435529491,[]),(1391445447577,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_277 : safe 29453684195 29307640320 1 277 48 :=
  scan_sound 29453684195 29307640320 1 277 [(971101584091,[]),(3,[]),(204457619087,[]),(626575405909,[]),(3,[]),(7,[]),(17,[]),(3,[]),(195243709163,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(32374737709,[]),(3,[]),(65,[]),(1036378846639,[]),(3,[]),(476903547971,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(137365,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(898648950677,[]),(1398363093091,[]),(3,[]),(978420885335,[]),(5,[]),(3,[]),(883305184241,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_373 : safe 29453684195 29307640320 1 373 48 :=
  scan_sound 29453684195 29307640320 1 373 [(557326668091,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1964754218633,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1505093359507,[]),(3,[]),(2029866763271,[]),(13,[]),(3,[]),(11,[]),(965068930831,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1910937055901,[]),(1279562394475,[]),(3,[]),(5,[]),(7,[]),(3,[]),(756309029177,[]),(155,[]),(3,[]),(19,[]),(540217126081,[]),(3,[]),(911271001589,[]),(5,[]),(3,[]),(2015107716791,[]),(11,[]),(3,[]),(5,[]),(1325418993343,[]),(3,[]),(1760335640531,[]),(2710376153689,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_469 : safe 29453684195 29307640320 1 469 48 :=
  scan_sound 29453684195 29307640320 1 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2434426484201,[]),(13,[]),(3,[]),(5,[]),(2058583586929,[]),(3,[]),(2397563631653,[]),(17,[]),(3,[]),(7,[]),(263823272941,[]),(3,[]),(864518761217,[]),(5,[]),(3,[]),(649600571651,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3012236352767,[]),(275924883013,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(2610640528675,[]),(3,[]),(5,[]),(591978335005,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(2459630861357,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_565 : safe 29453684195 29307640320 1 565 20 :=
  scan_sound 29453684195 29307640320 1 565 [(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1791592210231,[]),(3,[]),(7,[]),(11,[]),(3,[]),(2175971373701,[]),(19,[]),(3,[]),(3288442189511,[]),(5,[]),(3,[]),(1607366431841,[]),(1639195736527,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_85 : safe 29453684195 29307640320 2 85 48 :=
  scan_sound 29453684195 29307640320 2 85 [(5,[]),(3,[]),(29068994979943,[]),(7,[]),(3,[]),(5,[]),(35989118002615,[]),(3,[]),(9092731833679,[]),(29272052706535,[]),(3,[]),(65,[]),(3519160924255,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(15574521121783,[]),(3,[]),(41813578012159,[]),(7,[]),(3,[]),(66327919378375,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(9837313689991,[]),(3,[]),(5,[]),(80878310822719,[]),(3,[]),(7,[]),(95,[]),(3,[]),(88415853347431,[]),(13,[]),(3,[]),(27186133913311,[]),(5,[]),(3,[]),(149815730171167,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_181 : safe 29453684195 29307640320 2 181 48 :=
  scan_sound 29453684195 29307640320 2 181 [(94590168692335,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(200731783593079,[]),(3,[]),(95,[]),(135001029614119,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(123446000702263,[]),(3,[]),(230376733800511,[]),(128782515316303,[]),(3,[]),(196698692829319,[]),(5,[]),(3,[]),(95,[]),(316148425373911,[]),(3,[]),(5,[]),(13,[]),(3,[]),(321343108170127,[]),(11,[]),(3,[]),(266425484269303,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(138435582679,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_277 : safe 29453684195 29307640320 2 277 25 :=
  scan_sound 29453684195 29307640320 2 277 [(95,[]),(3,[]),(412579586989543,[]),(253577593215055,[]),(3,[]),(7,[]),(17,[]),(3,[]),(391420927194319,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(540095086364191,[]),(3,[]),(95,[]),(220742933561383,[]),(3,[]),(557258142381439,[]),(11,[]),(3,[]),(17,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_3_85 : safe 29453684195 29307640320 3 85 9 :=
  scan_sound 29453684195 29307640320 3 85 [(5,[]),(3,[]),(111517434340031,[]),(7,[]),(3,[]),(5,[]),(2160723239471383,[]),(3,[]),(4498870328784803,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 29453684195 29307640320 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=260) (join (join z_2_1_1_2_1_1_85 (join z_2_1_1_2_1_1_181 z_2_1_1_2_1_1_277)) (join z_2_1_1_2_1_1_373 (join z_2_1_1_2_1_1_469 z_2_1_1_2_1_1_565))) (by decide)
  · exact block (n:=121) (join z_2_1_1_2_1_2_85 (join z_2_1_1_2_1_2_181 z_2_1_1_2_1_2_277)) (by decide)
  · exact block (n:=9) z_2_1_1_2_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 354863665 348900480 [83] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 1235 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [83] := branch (takeCase (fun _ _ _ _ => wide 2444158906039 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 83] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_85 : safe 21852733435 21761832960 1 85 48 :=
  scan_sound 21852733435 21761832960 1 85 [(5,[]),(3,[]),(300462270487,[]),(7,[]),(3,[]),(5,[]),(134970313823,[]),(3,[]),(10602811027,[]),(65,[]),(3,[]),(322402423741,[]),(232953288347,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(426259349633,[]),(3,[]),(512517624277,[]),(7,[]),(3,[]),(115,[]),(409374406877,[]),(3,[]),(11,[]),(5,[]),(3,[]),(322310165827,[]),(95,[]),(3,[]),(5,[]),(673148836427,[]),(3,[]),(7,[]),(564847635701,[]),(3,[]),(434872998121,[]),(13,[]),(3,[]),(473226689755,[]),(5,[]),(3,[]),(234737144197,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_181 : safe 21852733435 21761832960 1 181 48 :=
  scan_sound 21852733435 21761832960 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(821572915393,[]),(612264014015,[]),(3,[]),(256238322163,[]),(750926413577,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(321993574565,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(394524394721,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(101507502577,[]),(131980484591,[]),(3,[]),(5,[]),(13,[]),(3,[]),(641827485133,[]),(11,[]),(3,[]),(1047109058815,[]),(7,[]),(3,[]),(672515875657,[]),(5,[]),(3,[]),(1047384017467,[]),(593689244177,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_277 : safe 21852733435 21761832960 1 277 48 :=
  scan_sound 21852733435 21761832960 1 277 [(1208418814403,[]),(3,[]),(394966369495,[]),(73852530413,[]),(3,[]),(7,[]),(17,[]),(3,[]),(475582152019,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1043973201413,[]),(3,[]),(65,[]),(1134118916855,[]),(3,[]),(151743082987,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(415,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1148197533997,[]),(1339806172427,[]),(3,[]),(1392634584415,[]),(5,[]),(3,[]),(1042313557417,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_373 : safe 21852733435 21761832960 1 373 48 :=
  scan_sound 21852733435 21761832960 1 373 [(565831534883,[]),(3,[]),(13,[]),(95,[]),(3,[]),(695538254209,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(390880302779,[]),(3,[]),(244796702863,[]),(13,[]),(3,[]),(11,[]),(1416211631447,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1702035506677,[]),(1190109118931,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1851200326321,[]),(155,[]),(3,[]),(19,[]),(1216025908217,[]),(3,[]),(946890720397,[]),(5,[]),(3,[]),(566428488127,[]),(11,[]),(3,[]),(5,[]),(1547938191239,[]),(3,[]),(581820271867,[]),(1260083921,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_469 : safe 21852733435 21761832960 1 469 48 :=
  scan_sound 21852733435 21761832960 1 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1199890646497,[]),(13,[]),(3,[]),(5,[]),(2067740966441,[]),(3,[]),(1641259237693,[]),(17,[]),(3,[]),(7,[]),(852453703877,[]),(3,[]),(1336393265209,[]),(5,[]),(3,[]),(1252815010987,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1520588624839,[]),(320078251613,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1245903523787,[]),(3,[]),(5,[]),(1416707629685,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1210855028485,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_565 : safe 21852733435 21761832960 1 565 48 :=
  scan_sound 21852733435 21761832960 1 565 [(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1382152065599,[]),(3,[]),(7,[]),(11,[]),(3,[]),(2489212962973,[]),(19,[]),(3,[]),(1109655652687,[]),(5,[]),(3,[]),(2384239834777,[]),(2529167079959,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(201657614483,[]),(3,[]),(1855589851687,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(2305706182841,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1100829934207,[]),(115,[]),(3,[]),(1053003947209,[]),(11,[]),(3,[]),(1938809663419,[]),(5,[]),(3,[]),(488957981797,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_661 : safe 21852733435 21761832960 1 661 30 :=
  scan_sound 21852733435 21761832960 1 661 [(1769365722947,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(2168617074335,[]),(3,[]),(1879412624083,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(884242457477,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(1542751564787,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1270080175057,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_85 : safe 21852733435 21761832960 2 85 48 :=
  scan_sound 21852733435 21761832960 2 85 [(5,[]),(3,[]),(2028253408751,[]),(7,[]),(3,[]),(5,[]),(16734311593151,[]),(3,[]),(42788220944279,[]),(23278657556591,[]),(3,[]),(65,[]),(45313068506663,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(64646384256767,[]),(3,[]),(37382767572167,[]),(7,[]),(3,[]),(70550169892943,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(31133595299855,[]),(3,[]),(5,[]),(3585259560455,[]),(3,[]),(7,[]),(95,[]),(3,[]),(42419283297263,[]),(13,[]),(3,[]),(86187745189031,[]),(5,[]),(3,[]),(127503915008231,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_181 : safe 21852733435 21761832960 2 181 48 :=
  scan_sound 21852733435 21761832960 2 181 [(69576574176695,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(78116493748607,[]),(3,[]),(95,[]),(163169579053487,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(216194552328767,[]),(3,[]),(175776228208391,[]),(219280043017367,[]),(3,[]),(189716216914703,[]),(5,[]),(3,[]),(95,[]),(206806966535903,[]),(3,[]),(5,[]),(13,[]),(3,[]),(110515075168727,[]),(11,[]),(3,[]),(140041604934143,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(67453096387295,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_277 : safe 21852733435 21761832960 2 277 38 :=
  scan_sound 21852733435 21761832960 2 277 [(95,[]),(3,[]),(317270637800303,[]),(66430555291799,[]),(3,[]),(7,[]),(17,[]),(3,[]),(152575096661783,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(130986611389415,[]),(3,[]),(95,[]),(387513537635759,[]),(3,[]),(163015390007879,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(392019644742071,[]),(3,[]),(5,[]),(481466330879903,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_3_85 : safe 21852733435 21761832960 3 85 12 :=
  scan_sound 21852733435 21761832960 3 85 [(5,[]),(3,[]),(896328430450567,[]),(7,[]),(3,[]),(5,[]),(1482535095159071,[]),(3,[]),(2414232411091531,[]),(65,[]),(3,[]),(2220193335969061,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 21852733435 21761832960 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=318) (join (join z_2_1_2_1_1_1_85 (join z_2_1_2_1_1_1_181 z_2_1_2_1_1_1_277)) (join (join z_2_1_2_1_1_1_373 z_2_1_2_1_1_1_469) (join z_2_1_2_1_1_1_565 z_2_1_2_1_1_1_661))) (by decide)
  · exact block (n:=134) (join z_2_1_2_1_1_2_85 (join z_2_1_2_1_1_2_181 z_2_1_2_1_1_2_277)) (by decide)
  · exact block (n:=12) z_2_1_2_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 263285945 259069440 [83] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [83] := branch (takeCase (fun _ _ _ _ => wide 119942286881 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 83] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [83] := branch (takeCase (fun _ _ _ _ => wide 26816940121 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [83] := branch (takeCase (fun _ _ _ _ => wide 1270030698631 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 83] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (capEnd (by decide)))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [83] := branch (takeCase (fun _ _ _ _ => wide 425142716687 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [83] := branch (takeCase (fun _ _ _ _ => wide 32502992188241 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 83] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (capEnd (by decide))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [83] := branch (takeCase (fun _ _ _ _ => common 845 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 83] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 31, 83] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_85 : safe 18052258055 17991880704 1 85 48 :=
  scan_sound 18052258055 17991880704 1 85 [(5,[]),(3,[]),(161079548363,[]),(7,[]),(3,[]),(5,[]),(681986559091,[]),(3,[]),(1444838567063,[]),(13,[]),(3,[]),(3835178873,[]),(327288535039,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(1728704987057,[]),(7,[]),(3,[]),(23,[]),(325511732761,[]),(3,[]),(11,[]),(5,[]),(3,[]),(332404016519,[]),(19,[]),(3,[]),(5,[]),(1020243724783,[]),(3,[]),(7,[]),(19295276113,[]),(3,[]),(2635951473461,[]),(13,[]),(3,[]),(925885923647,[]),(5,[]),(3,[]),(422036077985,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_181 : safe 18052258055 17991880704 1 181 48 :=
  scan_sound 18052258055 17991880704 1 181 [(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1716934871597,[]),(596510857555,[]),(3,[]),(2975949155447,[]),(343817453269,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(3300854240833,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(2389677423565,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(580769500061,[]),(2355428958403,[]),(3,[]),(5,[]),(13,[]),(3,[]),(3831109955657,[]),(11,[]),(3,[]),(3368668710035,[]),(7,[]),(3,[]),(192835218965,[]),(5,[]),(3,[]),(452994642719,[]),(2276590893373,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_277 : safe 18052258055 17991880704 1 277 48 :=
  scan_sound 18052258055 17991880704 1 277 [(698293358599,[]),(3,[]),(4402492086155,[]),(637968458473,[]),(3,[]),(7,[]),(17,[]),(3,[]),(4179446850647,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(3979007463457,[]),(3,[]),(13,[]),(14302010155,[]),(3,[]),(2485876762895,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(83,[]),(3,[]),(5,[]),(169,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1814888620073,[]),(964695170479,[]),(3,[]),(2636335921523,[]),(5,[]),(3,[]),(172542050549,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_373 : safe 18052258055 17991880704 1 373 48 :=
  scan_sound 18052258055 17991880704 1 373 [(5801624628199,[]),(3,[]),(13,[]),(95,[]),(3,[]),(3390685400045,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1391801509279,[]),(3,[]),(2147396392163,[]),(13,[]),(3,[]),(11,[]),(664195495435,[]),(3,[]),(7,[]),(5,[]),(3,[]),(332820091217,[]),(6515659521751,[]),(3,[]),(5,[]),(7,[]),(3,[]),(3918757197149,[]),(31,[]),(3,[]),(19,[]),(1183071004933,[]),(3,[]),(6107118835721,[]),(5,[]),(3,[]),(293031568979,[]),(11,[]),(3,[]),(5,[]),(3559668333691,[]),(3,[]),(6328099921631,[]),(3334552539901,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_469 : safe 18052258055 17991880704 1 469 48 :=
  scan_sound 18052258055 17991880704 1 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(533175986381,[]),(13,[]),(3,[]),(5,[]),(4459430174581,[]),(3,[]),(3588072337145,[]),(17,[]),(3,[]),(7,[]),(1642085719009,[]),(3,[]),(7256944898117,[]),(5,[]),(3,[]),(384043879631,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(8136916394939,[]),(3550448532889,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(3709347410287,[]),(3,[]),(5,[]),(8363586868177,[]),(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(2647932138785,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_565 : safe 18052258055 17991880704 1 565 48 :=
  scan_sound 18052258055 17991880704 1 565 [(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(8080219364563,[]),(3,[]),(7,[]),(11,[]),(3,[]),(1365262168793,[]),(19,[]),(3,[]),(9999747980963,[]),(5,[]),(3,[]),(1671316809509,[]),(6100439282635,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(9764067694231,[]),(3,[]),(9050901852827,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1199918964421,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1934669129747,[]),(23,[]),(3,[]),(309972248981,[]),(11,[]),(3,[]),(11651101330079,[]),(5,[]),(3,[]),(2037445572353,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_661 : safe 18052258055 17991880704 1 661 48 :=
  scan_sound 18052258055 17991880704 1 661 [(1382538801031,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(9182885036467,[]),(3,[]),(5526213022679,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(5820485584801,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(2135649138295,[]),(3,[]),(23,[]),(5,[]),(3,[]),(478919548925,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(3128888894767,[]),(3,[]),(11,[]),(2540356372369,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(7344779421085,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_757 : safe 18052258055 17991880704 1 757 48 :=
  scan_sound 18052258055 17991880704 1 757 [(12720920587111,[]),(3,[]),(10105403606507,[]),(7,[]),(3,[]),(13,[]),(691337625235,[]),(3,[]),(12703729664951,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(9281039837569,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1674619500635,[]),(10030613440825,[]),(3,[]),(5,[]),(19,[]),(3,[]),(1435160567975,[]),(13788269245573,[]),(3,[]),(23,[]),(415,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1558641735509,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_853 : safe 18052258055 17991880704 1 853 22 :=
  scan_sound 18052258055 17991880704 1 853 [(4367888842567,[]),(3,[]),(13,[]),(568342530601,[]),(3,[]),(4064597437517,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(10903096289023,[]),(3,[]),(11711035810115,[]),(13,[]),(3,[]),(9840702929861,[]),(7,[]),(3,[]),(19,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_85 : safe 18052258055 17991880704 2 85 48 :=
  scan_sound 18052258055 17991880704 2 85 [(5,[]),(3,[]),(115209078085315,[]),(7,[]),(3,[]),(5,[]),(122073780100435,[]),(3,[]),(128118455456587,[]),(16237579583299,[]),(3,[]),(13,[]),(35212783058587,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(67416275042491,[]),(7,[]),(3,[]),(105100166715811,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(245788204222051,[]),(3,[]),(5,[]),(136837845266683,[]),(3,[]),(7,[]),(19,[]),(3,[]),(327202336439491,[]),(13,[]),(3,[]),(273721137056539,[]),(5,[]),(3,[]),(262965253261915,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_181 : safe 18052258055 17991880704 2 181 48 :=
  scan_sound 18052258055 17991880704 2 181 [(134987921764075,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5239,[]),(531313768803091,[]),(3,[]),(19,[]),(272866500071299,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(453940460571859,[]),(3,[]),(338782033307131,[]),(138397065020491,[]),(3,[]),(673548588930403,[]),(5,[]),(3,[]),(19,[]),(644216378371315,[]),(3,[]),(5,[]),(13,[]),(3,[]),(917576162691211,[]),(11,[]),(3,[]),(865502167843219,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(1010360586299635,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_277 : safe 18052258055 17991880704 2 277 46 :=
  scan_sound 18052258055 17991880704 2 277 [(19,[]),(3,[]),(129570526133827,[]),(742586486947915,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1540666930347211,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(521109281730907,[]),(3,[]),(19,[]),(966110523712387,[]),(3,[]),(1406138702643259,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1926868704520939,[]),(3,[]),(5,[]),(1218305279395507,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(372859505362243,[]),(19,[]),(3,[]),(5,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_85 : safe 18052258055 17991880704 3 85 15 :=
  scan_sound 18052258055 17991880704 3 85 [(5,[]),(3,[]),(2239163622087803,[]),(7,[]),(3,[]),(5,[]),(1929646258313779,[]),(3,[]),(4272554695270895,[]),(65,[]),(3,[]),(4068609414559937,[]),(65,[]),(3,[]),(95,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 18052258055 17991880704 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=406) (join (join (join z_2_2_1_1_1_1_85 z_2_2_1_1_1_1_181) (join z_2_2_1_1_1_1_277 z_2_2_1_1_1_1_373)) (join (join z_2_2_1_1_1_1_469 z_2_2_1_1_1_1_565) (join z_2_2_1_1_1_1_661 (join z_2_2_1_1_1_1_757 z_2_2_1_1_1_1_853)))) (by decide)
  · exact block (n:=142) (join z_2_2_1_1_1_2_85 (join z_2_2_1_1_1_2_181 z_2_2_1_1_1_2_277)) (by decide)
  · exact block (n:=15) z_2_2_1_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 217497085 214189056 [83] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [83] := branch (takeCase (fun _ _ _ _ => wide 525189989005 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [83] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [83] := branch (takeCase (fun _ _ _ _ => wide 35987879140813 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 83] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [83] := branch (takeCase (fun _ _ _ _ => wide 351865095653 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [83] := branch (takeCase (fun _ _ _ _ => wide 10674226343723 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [83] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 83] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [83] := branch (takeCase (fun _ _ _ _ => wide 1431963523939 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [83] := branch (takeCase (fun _ _ _ _ => wide 43837341786685 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 83] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [83] := branch (takeCase (fun _ _ _ _ => wide 92216900407445 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 83] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 31, 83] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [83] := branch (takeCase (fun _ _ _ _ => wide 53202582145 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [83] := branch (takeCase (fun _ _ _ _ => wide 810541201759 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 83] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [83] := branch (takeCase (fun _ _ _ _ => wide 1423646408999 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [83] := branch (takeCase (fun _ _ _ _ => wide 6289385179001 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 83] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [83] := branch (takeCase (fun _ _ _ _ => wide 34174143496561 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 83] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 83] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [83] := branch (takeCase (fun _ _ _ _ => wide 4469645526427 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [83] := branch (takeCase (fun _ _ _ _ => wide 78404117619589 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 83] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [83] := branch (takeCase (fun _ _ _ _ => wide 18999820452125 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 83] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 83] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [83] := branch (takeCase (fun _ _ _ _ => wide 10624602453337 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 83] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 83] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 31, 83] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_85 : safe 12351544985 12283084800 1 85 48 :=
  scan_sound 12351544985 12283084800 1 85 [(5,[]),(3,[]),(150191058197,[]),(7,[]),(3,[]),(5,[]),(160952083309,[]),(3,[]),(92797475273,[]),(65,[]),(3,[]),(58803246119,[]),(218418589537,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(254041746739,[]),(3,[]),(266312738543,[]),(7,[]),(3,[]),(115,[]),(32894355847,[]),(3,[]),(11,[]),(5,[]),(3,[]),(258377152217,[]),(95,[]),(3,[]),(5,[]),(203402007409,[]),(3,[]),(7,[]),(92797189711,[]),(3,[]),(147650393579,[]),(13,[]),(3,[]),(295123824161,[]),(5,[]),(3,[]),(309358403327,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_181 : safe 12351544985 12283084800 1 181 48 :=
  scan_sound 12351544985 12283084800 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(92363966963,[]),(154922467981,[]),(3,[]),(398486021609,[]),(259502997067,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39878978143,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(227167935571,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(229228310147,[]),(117848547613,[]),(3,[]),(5,[]),(13,[]),(3,[]),(160719754583,[]),(11,[]),(3,[]),(590842421069,[]),(7,[]),(3,[]),(252249020171,[]),(5,[]),(3,[]),(75170875457,[]),(538508788963,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_277 : safe 12351544985 12283084800 1 277 48 :=
  scan_sound 12351544985 12283084800 1 277 [(8170019929,[]),(3,[]),(356106512213,[]),(151122953911,[]),(3,[]),(7,[]),(17,[]),(3,[]),(698293156361,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(16461929599,[]),(3,[]),(65,[]),(334596130741,[]),(3,[]),(583490889809,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(415,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(601688674679,[]),(273263261617,[]),(3,[]),(440891233901,[]),(5,[]),(3,[]),(395667410987,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_373 : safe 12351544985 12283084800 1 373 48 :=
  scan_sound 12351544985 12283084800 1 373 [(569943198841,[]),(3,[]),(13,[]),(95,[]),(3,[]),(828073779251,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(770085832129,[]),(3,[]),(82037678333,[]),(13,[]),(3,[]),(11,[]),(784142670037,[]),(3,[]),(7,[]),(5,[]),(3,[]),(613399222607,[]),(960876982153,[]),(3,[]),(5,[]),(7,[]),(3,[]),(443657182403,[]),(155,[]),(3,[]),(19,[]),(400787960347,[]),(3,[]),(779203544471,[]),(5,[]),(3,[]),(439462098317,[]),(11,[]),(3,[]),(5,[]),(609312094309,[]),(3,[]),(259619247233,[]),(738986591011,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_469 : safe 12351544985 12283084800 1 469 36 :=
  scan_sound 12351544985 12283084800 1 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1043683839827,[]),(13,[]),(3,[]),(5,[]),(327830864299,[]),(3,[]),(529694770343,[]),(17,[]),(3,[]),(7,[]),(839981951167,[]),(3,[]),(58046608091,[]),(5,[]),(3,[]),(290649275537,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(145582725413,[]),(594760702471,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_85 : safe 12351544985 12283084800 2 85 48 :=
  scan_sound 12351544985 12283084800 2 85 [(5,[]),(3,[]),(18900524620573,[]),(7,[]),(3,[]),(5,[]),(10840911801997,[]),(3,[]),(25140598993813,[]),(24555871265437,[]),(3,[]),(65,[]),(26569662667333,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(25808838867277,[]),(3,[]),(39733892914213,[]),(7,[]),(3,[]),(13294886286397,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(52309423079293,[]),(3,[]),(5,[]),(9834867241957,[]),(3,[]),(7,[]),(95,[]),(3,[]),(60268376630557,[]),(13,[]),(3,[]),(2474809191877,[]),(5,[]),(3,[]),(61414050608773,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_181 : safe 12351544985 12283084800 2 181 48 :=
  scan_sound 12351544985 12283084800 2 181 [(9843124276213,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(41917790595277,[]),(3,[]),(95,[]),(56400723581533,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(109858891140877,[]),(3,[]),(42573797273317,[]),(113513956197013,[]),(3,[]),(70373629141117,[]),(5,[]),(3,[]),(95,[]),(63998041678573,[]),(3,[]),(5,[]),(13,[]),(3,[]),(24458816644693,[]),(11,[]),(3,[]),(96147471372877,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(14668479878893,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_277 : safe 12351544985 12283084800 2 277 48 :=
  scan_sound 12351544985 12283084800 2 277 [(95,[]),(3,[]),(157919372096413,[]),(57119083202197,[]),(3,[]),(7,[]),(17,[]),(3,[]),(100560485464597,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(206755938733957,[]),(3,[]),(95,[]),(2962556061277,[]),(3,[]),(91921309944997,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(232159043457013,[]),(3,[]),(5,[]),(202844283703597,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(274692408093853,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_373 : safe 12351544985 12283084800 2 373 17 :=
  scan_sound 12351544985 12283084800 2 373 [(65,[]),(3,[]),(13,[]),(211675951642453,[]),(3,[]),(99628697834317,[]),(5,[]),(3,[]),(142518195802453,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(382244669780653,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_85 : safe 12351544985 12283084800 3 85 19 :=
  scan_sound 12351544985 12283084800 3 85 [(5,[]),(3,[]),(370002224019557,[]),(7,[]),(3,[]),(5,[]),(1389702565154221,[]),(3,[]),(1060550846626673,[]),(65,[]),(3,[]),(1690882781272031,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 12351544985 12283084800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=228) (join (join z_3_1_1_1_1_1_85 z_3_1_1_1_1_1_181) (join z_3_1_1_1_1_1_277 (join z_3_1_1_1_1_1_373 z_3_1_1_1_1_1_469))) (by decide)
  · exact block (n:=161) (join (join z_3_1_1_1_1_2_85 z_3_1_1_1_1_2_181) (join z_3_1_1_1_1_2_277 z_3_1_1_1_1_2_373)) (by decide)
  · exact block (n:=19) z_3_1_1_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 148813795 146227200 [83] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [83] := branch (takeCase (fun _ _ _ _ => wide 25264971283 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [83] := branch (takeCase (fun _ _ _ _ => wide 27917914455763 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 83] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (capEnd (by decide))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [83] := branch (takeCase (fun _ _ _ _ => wide 42939109691 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [83] := branch (takeCase (fun _ _ _ _ => wide 282410741861 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 83] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [83] := branch (takeCase (fun _ _ _ _ => wide 850766039677 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [83] := branch (takeCase (fun _ _ _ _ => wide 36003262173667 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 83] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [83] := branch (takeCase (fun _ _ _ _ => wide 17459415216779 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 83] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 31, 83] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_85 : safe 234679354715 233992765440 1 85 48 :=
  scan_sound 234679354715 233992765440 1 85 [(5,[]),(3,[]),(1837761188663,[]),(7,[]),(3,[]),(5,[]),(68024729215,[]),(3,[]),(4688657044019,[]),(65,[]),(3,[]),(4842992346653,[]),(1620773767483,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(1576502423861,[]),(7,[]),(3,[]),(115,[]),(1395538167613,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2793778070243,[]),(95,[]),(3,[]),(5,[]),(6337476687595,[]),(3,[]),(7,[]),(667524163669,[]),(3,[]),(2652383878601,[]),(13,[]),(3,[]),(3863719864187,[]),(5,[]),(3,[]),(2913797077733,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_181 : safe 234679354715 233992765440 1 181 48 :=
  scan_sound 234679354715 233992765440 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(290346011297,[]),(2930364335839,[]),(3,[]),(8574111570323,[]),(1680278716393,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(9384772414981,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(4795067005633,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(10523799324113,[]),(9482240450575,[]),(3,[]),(5,[]),(13,[]),(3,[]),(2171936843309,[]),(11,[]),(3,[]),(2479594163999,[]),(7,[]),(3,[]),(6351968640041,[]),(5,[]),(3,[]),(122649749723,[]),(5910259343857,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_277 : safe 234679354715 233992765440 1 277 48 :=
  scan_sound 234679354715 233992765440 1 277 [(3152735024995,[]),(3,[]),(2253824276471,[]),(6117841741,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1384310110451,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(6816582088549,[]),(3,[]),(65,[]),(9440598221335,[]),(3,[]),(12240109267595,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(415,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13683114130829,[]),(790479292843,[]),(3,[]),(3032625225599,[]),(5,[]),(3,[]),(7647456600713,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_373 : safe 234679354715 233992765440 1 373 48 :=
  scan_sound 234679354715 233992765440 1 373 [(11417968167619,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1927782179681,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(7818658522459,[]),(3,[]),(739790101679,[]),(13,[]),(3,[]),(11,[]),(78378512503,[]),(3,[]),(7,[]),(5,[]),(3,[]),(7249307615573,[]),(10362933288307,[]),(3,[]),(5,[]),(7,[]),(3,[]),(14101782570641,[]),(155,[]),(3,[]),(19,[]),(18402277971673,[]),(3,[]),(15566804040941,[]),(5,[]),(3,[]),(19406807115743,[]),(11,[]),(3,[]),(5,[]),(19002362602663,[]),(3,[]),(17265011110811,[]),(4439393202865,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_469 : safe 234679354715 233992765440 1 469 48 :=
  scan_sound 234679354715 233992765440 1 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21078400080833,[]),(13,[]),(3,[]),(5,[]),(12810022427401,[]),(3,[]),(13727035065245,[]),(17,[]),(3,[]),(7,[]),(14522087686693,[]),(3,[]),(18480590056217,[]),(5,[]),(3,[]),(16995045870923,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(11754700298471,[]),(15383659365565,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(5552591731819,[]),(3,[]),(5,[]),(8915594554837,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(16830272188517,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_565 : safe 234679354715 233992765440 1 565 48 :=
  scan_sound 234679354715 233992765440 1 565 [(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(5329438349407,[]),(3,[]),(7,[]),(11,[]),(3,[]),(3480233459453,[]),(19,[]),(3,[]),(1645209509231,[]),(5,[]),(3,[]),(21496473609593,[]),(6424327501111,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(16975659492403,[]),(3,[]),(24228831775559,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(13599688881049,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23580556746911,[]),(115,[]),(3,[]),(18533745681833,[]),(11,[]),(3,[]),(15655298211419,[]),(5,[]),(3,[]),(11852674212293,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_661 : safe 234679354715 233992765440 1 661 48 :=
  scan_sound 234679354715 233992765440 1 661 [(11546356782307,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(26198080059583,[]),(3,[]),(17464016922227,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(9213761154277,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(12787093793683,[]),(3,[]),(23,[]),(5,[]),(3,[]),(14245570409393,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(33130885353259,[]),(3,[]),(11,[]),(34037239660693,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(24121444632529,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_757 : safe 234679354715 233992765440 1 757 48 :=
  scan_sound 234679354715 233992765440 1 757 [(34411031464003,[]),(3,[]),(22122924156887,[]),(7,[]),(3,[]),(13,[]),(24763980517663,[]),(3,[]),(16881442618835,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(7650760408645,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(28092147275783,[]),(21343890773725,[]),(3,[]),(5,[]),(19,[]),(3,[]),(9391802442371,[]),(30979220320345,[]),(3,[]),(115,[]),(415,[]),(3,[]),(7,[]),(5,[]),(3,[]),(15474479610473,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_853 : safe 234679354715 233992765440 1 853 48 :=
  scan_sound 234679354715 233992765440 1 853 [(9274726847395,[]),(3,[]),(65,[]),(34700936204173,[]),(3,[]),(31944974093633,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(24172119471163,[]),(3,[]),(28696330707599,[]),(65,[]),(3,[]),(28459481990297,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(38352574972477,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(7183253045383,[]),(3,[]),(2296908583547,[]),(23,[]),(3,[]),(12059942446565,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_949 : safe 234679354715 233992765440 1 949 38 :=
  scan_sound 234679354715 233992765440 1 949 [(13,[]),(3,[]),(4914731785367,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(35261475459817,[]),(3,[]),(28558443297917,[]),(7,[]),(3,[]),(7884142935791,[]),(11,[]),(3,[]),(35221885787897,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(20968333250995,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(24605881262863,[]),(3,[]),(845,[]),(5,[]),(3,[]),(3711046992173,[]),(26282956439371,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_2_85 : safe 234679354715 233992765440 2 85 48 :=
  scan_sound 234679354715 233992765440 2 85 [(5,[]),(3,[]),(166202836844047,[]),(7,[]),(3,[]),(5,[]),(228036541623007,[]),(3,[]),(224055805362871,[]),(55451547748495,[]),(3,[]),(65,[]),(419226862466887,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(292647673719271,[]),(7,[]),(3,[]),(799103630402671,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(536201261880367,[]),(3,[]),(5,[]),(793235600141095,[]),(3,[]),(7,[]),(95,[]),(3,[]),(1141709180210191,[]),(13,[]),(3,[]),(1201258955802055,[]),(5,[]),(3,[]),(1201592135840263,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_2_181 : safe 234679354715 233992765440 2 181 7 :=
  scan_sound 234679354715 233992765440 2 181 [(1526656034936023,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(896620902502303,[])] (by decide)

private lemma row_3_2_1_1_1 : certified 234679354715 233992765440 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=470) (join (join (join z_3_2_1_1_1_1_85 z_3_2_1_1_1_1_181) (join z_3_2_1_1_1_1_277 (join z_3_2_1_1_1_1_373 z_3_2_1_1_1_1_469))) (join (join z_3_2_1_1_1_1_565 z_3_2_1_1_1_1_661) (join z_3_2_1_1_1_1_757 (join z_3_2_1_1_1_1_853 z_3_2_1_1_1_1_949)))) (by decide)
  · exact block (n:=55) (join z_3_2_1_1_1_2_85 z_3_2_1_1_1_2_181) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [83] := branch (takeCase row_3_2_1_1_1 (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [83] := branch (takeCase (fun _ _ _ _ => wide 710888189953 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 83] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [83] := branch (takeCase (fun _ _ _ _ => wide 984795758393 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [83] := branch (takeCase (fun _ _ _ _ => wide 18541420930727 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 83] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [83] := branch (takeCase (fun _ _ _ _ => wide 24392307850543 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 83] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 83] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [83] := branch (takeCase (fun _ _ _ _ => wide 111474774853 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [83] := branch (takeCase (fun _ _ _ _ => wide 4727080984603 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 83] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [83] := branch (takeCase (fun _ _ _ _ => wide 995637732611 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 83] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 83] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [83] := branch (takeCase (fun _ _ _ _ => wide 5742145272391 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 83] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 83] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 83] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [83] := branch (takeCase (fun _ _ _ _ => wide 19640716609 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [83] := branch (takeCase (fun _ _ _ _ => wide 977031689887 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [83] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 83] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [83] := branch (takeCase (fun _ _ _ _ => wide 116336475239 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [83] := branch (takeCase (fun _ _ _ _ => wide 17998018957433 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 83] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [83] := branch (takeCase (fun _ _ _ _ => wide 4827784489009 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 83] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 83] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [83] := branch (takeCase (fun _ _ _ _ => wide 2746359578587 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 19 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [83] := branch (takeCase (fun _ _ _ _ => wide 13026309988933 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 83] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [83] := branch (takeCase (fun _ _ _ _ => wide 37720122724061 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 83] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 83] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [83] := branch (takeCase (fun _ _ _ _ => wide 4790966180377 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 83] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 83] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 83] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [83] := branch (takeCase (fun _ _ _ _ => wide 360319025413 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [83] := branch (takeCase (fun _ _ _ _ => wide 6326836919899 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 83] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [83] := branch (takeCase (fun _ _ _ _ => wide 5890651917635 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 83] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 83] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [83] := branch (takeCase (fun _ _ _ _ => wide 25099278019975 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 83] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 83] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 83] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [83] := branch (takeCase (fun _ _ _ _ => wide 2353546268377 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 83] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 83] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [83] := branch (takeCase (fun _ _ _ _ => wide 300104367065827 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 83] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 83] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 83] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [83] := branch (takeCase (fun _ _ _ _ => wide 45820705590013 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 83] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 83] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 83] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 31, 83] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 83, 93, 95, 115, 155, 195, 247, 249, 285, 299, 345, 403, 415, 437, 465, 589, 713, 741, 897, 1079, 1209, 1235, 1245, 1311, 1495, 1577, 1767, 1909, 2015, 2139, 2185, 2573, 2945, 3237, 3565, 3705, 4485, 4731, 5395, 5681, 5727, 6045, 6555, 7657, 7719, 7885, 8835, 9269, 9545, 10695, 12865, 13547, 16185, 17043, 20501, 22971, 23655, 24817, 27807, 28405, 28635, 33449, 36271, 38285, 38595, 40641, 46345, 48887, 59179, 61503, 67735, 74451, 85215, 100347, 102505, 108813, 114855, 124085, 139035, 146661, 167245, 176111, 177537, 181355, 203205, 244435, 295895, 307515, 372255, 471523, 501735, 528333, 544065, 635531, 733305, 769327, 880555, 887685, 1124401, 1414569, 1906593, 2307981, 2357615, 2641665, 3177655, 3373203, 3846635, 5622005, 7072845, 9532965, 11539905, 14617213, 16866015, 43851639, 73086065]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 219258195 31 31 214262445 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 85 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*31^g*83^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*31^g*83^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 83 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 219258195 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 83))
  have ml : 85^3 ≤ m := by
    change 85*(85*85) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 85 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 85 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 85^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 85) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 219258195*85^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 85 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 85) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=83) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*31^g*83^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (83^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 13),
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 31),
        sigSum (by norm_num : Nat.Prime 83)]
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
    have lim : 3*N*85^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*83^(h-1)*m
  have en : 3*N*m = 219258195*M := by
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
  have pq : 85*85 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 83) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (43851639*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 219258195*M = 43851639*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (43851639*M) := (show Odd 43851639 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 83 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (83, 1, false)] 85 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*83^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := caseJ
