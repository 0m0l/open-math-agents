import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
    111 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 111 n)
    (cap : 10^21 ≤ 3*(N*(111+2*n)^a)*(111+2*n)^2 ∨
      D*(111+2*n)^3 ≤ N*(110+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 111+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (110+2*n) (by omega)
      rw [show 110+2*n+1 = 111+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (110+2*n)^3*z) eq
      have pos : 0 < (110+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-55) (by omega)
  rw [show 111+2*(k-55)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 111 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*111^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*111^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*111^3) :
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
private lemma z_1_1_1_1_1_1_111 : safe 62519405 61931520 1 111 48 :=
  scan_sound 62519405 61931520 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1019358343,[(202,302),(113,0),(202,302),(5,0),(11,0),(303,303),(202,302),(17,0),(5,0),(303,303),(202,302),(13,0),(19,0),(5,0),(202,302),(11,0),(202,302),(47,0),(5,0),(504,304),(202,302),(303,303),(202,302),(5,0),(13,0),(405,305),(11,0)]),(3,[]),(1010547155,[(403,505),(202,702),(904,704),(202,502),(5,0),(53,0),(23,0),(202,702),(19,0),(5,0),(13,0),(202,702),(403,707),(202,502),(5,0),(202,502),(31,0),(202,702),(109,0),(5,0),(43,0),(202,702),(29,0),(13,0),(5,0)]),(7,[]),(3,[]),(115,[]),(1316311819,[(202,302),(13,0),(71,0),(23,0),(29,0),(31,0),(43,0),(423,307),(11,0),(97,0),(202,302),(303,303),(202,302),(504,304),(13,0),(67,0),(17,0),(303,303),(37,0),(11,0),(202,302),(303,303)]),(3,[]),(11,[]),(5,[]),(3,[]),(892956629,[(37,0),(79,0),(11,0),(202,402),(304,403),(89,0),(17,0),(13,0),(29,0),(202,402),(23,0),(19,0),(403,404),(11,0),(505,411),(202,402),(31,0),(202,402),(503,405)]),(95,[]),(3,[]),(5,[]),(1426692877,[(5,0),(404,304),(137,0),(13,0),(71,0),(5,0),(202,302),(505,305),(19,0),(11,0),(5,0),(61,0),(202,302),(404,304),(37,0),(5,0),(13,0),(131,0)]),(3,[]),(7,[]),(367466419,[(19,0),(504,304),(11,0),(5,0),(13,0),(31,0),(29,0),(405,305),(5,0),(303,303),(202,302),(303,303),(202,302),(5,0),(202,302),(17,0)]),(3,[]),(1137147743,[(202,702),(41,0),(202,502),(5,0),(11,0),(13,0),(202,702),(304,503),(5,0),(29,0),(202,702),(59,0),(202,502),(5,0),(202,502)]),(13,[]),(3,[]),(1832295677,[(23,0),(5,0),(202,402),(13,0),(103,0),(37,0),(5,0),(304,403),(127,0),(11,0),(202,402),(5,0),(202,402),(305,403),(31,0)]),(5,[]),(3,[]),(1509312419,[(202,802),(504,804),(13,0),(37,0),(61,0),(703,804),(53,0),(405,811),(11,0),(31,0),(202,802),(23,0),(73,0),(17,0)]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1096982087,[(403,1105),(29,0),(13,0),(5,0),(309,503),(202,1302),(11,0),(202,502),(5,0),(202,502),(59,0),(17,0)]),(1488907321,[(5,0),(303,303),(202,302),(404,304),(202,302),(5,0),(202,302),(17,0),(202,302),(505,305),(5,0),(303,303)]),(3,[]),(1593227429,[(202,402),(5,0),(202,402),(305,403),(67,0),(13,0),(5,0),(508,407),(202,402),(304,403),(202,402)]),(1051388479,[(303,303),(19,0),(11,0),(17,0),(303,303),(101,0),(303,303),(202,302),(31,0),(202,302),(13,0)]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_207 : safe 62519405 61931520 1 207 48 :=
  scan_sound 62519405 61931520 1 207 [(3,[]),(11,[]),(1676069251,[(11,0),(5,0),(303,303),(23,0),(303,303),(202,302),(5,0),(73,0),(29,0),(19,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(484551463,[(31,0),(405,305),(5,0),(303,303),(61,0),(303,303),(202,302),(5,0)]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1578178199,[(202,5302),(29,0),(17,0),(1103,1104),(202,1302),(11,0),(31,0),(61,0)]),(2015819401,[(101,0),(5,0),(19,0),(61,0),(707,307),(17,0),(5,0),(202,302)]),(3,[]),(5,[]),(13,[]),(3,[]),(470568347,[(59,0),(13,0),(407,505),(5,0),(304,503),(19,0)]),(11,[]),(3,[]),(103030265,[(31,0),(202,402),(507,405),(11,0),(5,0),(89,0)]),(7,[]),(3,[]),(609036287,[(202,1902),(5,0),(23,0),(79,0),(202,502),(37,0)]),(5,[]),(3,[]),(1070643869,[(11,0),(304,403),(101,0),(503,407),(83,0),(404,404)]),(2494617463,[(5,0),(303,303),(202,302),(37,0),(202,302),(5,0)]),(3,[]),(5,[]),(3154874197,[(5,0),(202,302),(17,0),(19,0),(151,0),(5,0)]),(3,[]),(3069059297,[(23,0),(202,402),(79,0),(5,0),(403,404),(202,402)]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(3295422533,[(503,416),(202,402),(5,0),(197,0),(305,403)]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_303 : safe 62519405 61931520 1 303 8 :=
  scan_sound 62519405 61931520 1 303 [(3,[]),(5,[]),(1695178531,[(13,0),(61,0),(5,0),(59,0)]),(3,[]),(65,[]),(1317766081,[(5,0),(29,0),(11,0),(303,303)]),(3,[]),(299683949,[(11,0),(5,0),(311,403),(29,0)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_111 : safe 62519405 61931520 2 111 48 :=
  scan_sound 62519405 61931520 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(75669032953,[]),(3,[]),(104231370865,[]),(7,[]),(3,[]),(140652611881,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(219914018665,[]),(3,[]),(5,[]),(206264164657,[]),(3,[]),(7,[]),(95,[]),(3,[]),(317239487113,[]),(13,[]),(3,[]),(349098379153,[]),(5,[]),(3,[]),(254966314321,[]),(71674433281,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(410501894521,[]),(3,[]),(95,[]),(188885713609,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_207 : safe 62519405 61931520 2 207 48 :=
  scan_sound 62519405 61931520 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(492809107129,[]),(3,[]),(417871368241,[]),(588044748577,[]),(3,[]),(509549698153,[]),(5,[]),(3,[]),(95,[]),(319375593241,[]),(3,[]),(5,[]),(13,[]),(3,[]),(372795081697,[]),(11,[]),(3,[]),(748454290681,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(716509311769,[]),(3,[]),(5,[]),(95,[]),(3,[]),(331681672969,[]),(706468182817,[]),(3,[]),(7,[]),(17,[]),(3,[]),(113454657697,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_303 : safe 62519405 61931520 2 303 8 :=
  scan_sound 62519405 61931520 2 303 [(3,[]),(5,[]),(127772789329,[]),(3,[]),(95,[]),(1026877882057,[]),(3,[]),(219129159409,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_111 : safe 62519405 61931520 3 111 48 :=
  scan_sound 62519405 61931520 3 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(11823219995527,[]),(3,[]),(1848158060795,[]),(7,[]),(3,[]),(115,[]),(29593952660899,[]),(3,[]),(11,[]),(5,[]),(3,[]),(25715247813629,[]),(1235,[]),(3,[]),(5,[]),(9825403743397,[]),(3,[]),(7,[]),(39627336497563,[]),(3,[]),(48096126431567,[]),(13,[]),(3,[]),(46142849592053,[]),(5,[]),(3,[]),(55684981959659,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(72505850583239,[]),(19130376570553,[]),(3,[]),(68639598141677,[]),(36350828752879,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_207 : safe 62519405 61931520 3 207 48 :=
  scan_sound 62519405 61931520 3 207 [(3,[]),(11,[]),(84070373784715,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(66177722008423,[]),(3,[]),(95,[]),(1495,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(123938328096937,[]),(3,[]),(5,[]),(13,[]),(3,[]),(49298085122003,[]),(11,[]),(3,[]),(11306117704697,[]),(7,[]),(3,[]),(88948785290543,[]),(5,[]),(3,[]),(115946450103509,[]),(9116929456471,[]),(3,[]),(5,[]),(30922751862397,[]),(3,[]),(65,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(300061641461453,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_303 : safe 62519405 61931520 3 303 8 :=
  scan_sound 62519405 61931520 3 303 [(3,[]),(5,[]),(65,[]),(3,[]),(65,[]),(59414528539153,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_111 : safe 62519405 61931520 4 111 11 :=
  scan_sound 62519405 61931520 4 111 [(3,[]),(786369635859769,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(3116375735240953,[]),(3,[]),(347752357667881,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 62519405 61931520 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=104) (join z_1_1_1_1_1_1_111 (join z_1_1_1_1_1_1_207 z_1_1_1_1_1_1_303)) (by decide)
  · exact block (n:=104) (join z_1_1_1_1_1_2_111 (join z_1_1_1_1_1_2_207 z_1_1_1_1_1_2_303)) (by decide)
  · exact block (n:=104) (join z_1_1_1_1_1_3_111 (join z_1_1_1_1_1_3_207 z_1_1_1_1_1_3_303)) (by decide)
  · exact block (n:=11) z_1_1_1_1_1_4_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_111 : safe 4438877755 4397998080 1 111 48 :=
  scan_sound 4438877755 4397998080 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(19299619265,[]),(3,[]),(20375514133,[]),(7,[]),(3,[]),(115,[]),(14444125469,[]),(3,[]),(11,[]),(5,[]),(3,[]),(54857226499,[]),(95,[]),(3,[]),(5,[]),(124289968139,[]),(3,[]),(7,[]),(131489640245,[]),(3,[]),(61869845545,[]),(13,[]),(3,[]),(144165633691,[]),(5,[]),(3,[]),(138684622789,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(123947807233,[]),(38777827199,[]),(3,[]),(137023553971,[]),(5492210249,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_207 : safe 4438877755 4397998080 1 207 48 :=
  scan_sound 4438877755 4397998080 1 207 [(3,[]),(11,[]),(176280741605,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(6573542945,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(202574933809,[]),(5936581295,[]),(3,[]),(5,[]),(13,[]),(3,[]),(146842510861,[]),(11,[]),(3,[]),(170028158911,[]),(7,[]),(3,[]),(125814697609,[]),(5,[]),(3,[]),(180865803259,[]),(207684679505,[]),(3,[]),(5,[]),(109078461827,[]),(3,[]),(119426945431,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(140797642003,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_303 : safe 4438877755 4397998080 1 303 11 :=
  scan_sound 4438877755 4397998080 1 303 [(3,[]),(5,[]),(23066006597,[]),(3,[]),(65,[]),(182283823031,[]),(3,[]),(15862077355,[]),(11,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_111 : safe 4438877755 4397998080 2 111 48 :=
  scan_sound 4438877755 4397998080 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(5414814830015,[]),(3,[]),(5456184380807,[]),(7,[]),(3,[]),(8085264184079,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(17098696280783,[]),(3,[]),(5,[]),(4412656035527,[]),(3,[]),(7,[]),(95,[]),(3,[]),(14836650940079,[]),(13,[]),(3,[]),(15014698835303,[]),(5,[]),(3,[]),(18148703535527,[]),(7151402992247,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(5750325911615,[]),(3,[]),(95,[]),(31698888277103,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_207 : safe 4438877755 4397998080 2 207 48 :=
  scan_sound 4438877755 4397998080 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(19114802008319,[]),(3,[]),(23637859205063,[]),(22847608035671,[]),(3,[]),(44740819084751,[]),(5,[]),(3,[]),(95,[]),(37605101741471,[]),(3,[]),(5,[]),(13,[]),(3,[]),(41406138955415,[]),(11,[]),(3,[]),(5976524476607,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(11189192335775,[]),(3,[]),(5,[]),(95,[]),(3,[]),(14016212577839,[]),(67373963502935,[]),(3,[]),(7,[]),(17,[]),(3,[]),(57706904544215,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_303 : safe 4438877755 4397998080 2 303 11 :=
  scan_sound 4438877755 4397998080 2 303 [(3,[]),(5,[]),(68580463051943,[]),(3,[]),(95,[]),(46468582350959,[]),(3,[]),(23528404671239,[]),(11,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_111 : safe 4438877755 4397998080 3 111 20 :=
  scan_sound 4438877755 4397998080 3 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1331821933187777,[]),(3,[]),(1983259769972653,[]),(7,[]),(3,[]),(115,[]),(2016089004364229,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2589129247641499,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 4438877755 4397998080 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=107) (join z_1_1_1_1_2_1_111 (join z_1_1_1_1_2_1_207 z_1_1_1_1_2_1_303)) (by decide)
  · exact block (n:=107) (join z_1_1_1_1_2_2_111 (join z_1_1_1_1_2_2_207 z_1_1_1_1_2_2_303)) (by decide)
  · exact block (n:=20) z_1_1_1_1_2_3_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 880555 860160 [71] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 10981208521 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3486064498031 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_111 : safe 1938101555 1921812480 1 111 48 :=
  scan_sound 1938101555 1921812480 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(25783608985,[]),(3,[]),(14668414925,[]),(7,[]),(3,[]),(115,[]),(42571186069,[]),(3,[]),(11,[]),(5,[]),(3,[]),(30943371659,[]),(95,[]),(3,[]),(5,[]),(11999330131,[]),(3,[]),(7,[]),(7553664493,[]),(3,[]),(55862253761,[]),(13,[]),(3,[]),(33769131875,[]),(5,[]),(3,[]),(12358326269,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(40584150233,[]),(61201959079,[]),(3,[]),(47612853947,[]),(9068925409,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_207 : safe 1938101555 1921812480 1 207 48 :=
  scan_sound 1938101555 1921812480 1 207 [(3,[]),(11,[]),(33203362333,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21081936889,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(53352970889,[]),(83831452759,[]),(3,[]),(5,[]),(13,[]),(3,[]),(34337428229,[]),(11,[]),(3,[]),(34253651687,[]),(7,[]),(3,[]),(53605194785,[]),(5,[]),(3,[]),(64934899139,[]),(43467496873,[]),(3,[]),(5,[]),(69514592779,[]),(3,[]),(56605720319,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(79222422299,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_303 : safe 1938101555 1921812480 1 303 27 :=
  scan_sound 1938101555 1921812480 1 303 [(3,[]),(5,[]),(79746265213,[]),(3,[]),(65,[]),(116882239519,[]),(3,[]),(114510134771,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(78125664101,[]),(73618467859,[]),(3,[]),(86140044359,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_111 : safe 1938101555 1921812480 2 111 48 :=
  scan_sound 1938101555 1921812480 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2477068236007,[]),(3,[]),(2085299051887,[]),(7,[]),(3,[]),(6283462825399,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(8001391681399,[]),(3,[]),(5,[]),(1708082986159,[]),(3,[]),(7,[]),(95,[]),(3,[]),(676902258775,[]),(13,[]),(3,[]),(3827112608335,[]),(5,[]),(3,[]),(7222182364303,[]),(1609388836063,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(6006855383911,[]),(3,[]),(95,[]),(7196153618455,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_207 : safe 1938101555 1921812480 2 207 48 :=
  scan_sound 1938101555 1921812480 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(16870759003687,[]),(3,[]),(460683281839,[]),(12280387825855,[]),(3,[]),(17930606494327,[]),(5,[]),(3,[]),(95,[]),(19446093394375,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19124924300287,[]),(11,[]),(3,[]),(25461220308967,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(26944660665799,[]),(3,[]),(5,[]),(95,[]),(3,[]),(22289007799255,[]),(4519709545663,[]),(3,[]),(7,[]),(17,[]),(3,[]),(4642714738495,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_303 : safe 1938101555 1921812480 2 303 27 :=
  scan_sound 1938101555 1921812480 2 303 [(3,[]),(5,[]),(20505049909135,[]),(3,[]),(95,[]),(20912375149591,[]),(3,[]),(4432642809583,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(37719454348423,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_111 : safe 1938101555 1921812480 3 111 33 :=
  scan_sound 1938101555 1921812480 3 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(616047285370777,[]),(3,[]),(406444911670181,[]),(7,[]),(3,[]),(115,[]),(430654855025149,[]),(3,[]),(11,[]),(5,[]),(3,[]),(20747671132259,[]),(1235,[]),(3,[]),(5,[]),(1282981248576187,[]),(3,[]),(7,[]),(546613079598853,[]),(3,[]),(356438629951697,[]),(13,[]),(3,[]),(954767417811563,[]),(5,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 1938101555 1921812480 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=123) (join z_1_1_1_2_1_1_111 (join z_1_1_1_2_1_1_207 z_1_1_1_2_1_1_303)) (by decide)
  · exact block (n:=123) (join z_1_1_1_2_1_2_111 (join z_1_1_1_2_1_2_207 z_1_1_1_2_1_2_303)) (by decide)
  · exact block (n:=33) z_1_1_1_2_1_3_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 27297205 26691840 [71] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 20984233313 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1273752862999 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [71] := branch (takeCase (fun _ _ _ _ => wide 246176086951 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 12816103188641 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [71] := branch (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 71] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_111 : safe 1437946315 1427005440 1 111 48 :=
  scan_sound 1437946315 1427005440 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(29130951953,[]),(3,[]),(24616209829,[]),(7,[]),(3,[]),(115,[]),(8859584813,[]),(3,[]),(11,[]),(5,[]),(3,[]),(19355399923,[]),(95,[]),(3,[]),(5,[]),(7425732731,[]),(3,[]),(7,[]),(26051898053,[]),(3,[]),(37520703481,[]),(13,[]),(3,[]),(35457238027,[]),(5,[]),(3,[]),(45815513173,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(8276509009,[]),(50465593391,[]),(3,[]),(51460449955,[]),(21447989273,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_207 : safe 1437946315 1427005440 1 207 48 :=
  scan_sound 1437946315 1427005440 1 207 [(3,[]),(11,[]),(60449462645,[(61,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(35552167793,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(66340728193,[]),(62855643743,[]),(3,[]),(5,[]),(13,[]),(3,[]),(36521012509,[]),(11,[]),(3,[]),(61167914095,[]),(7,[]),(3,[]),(73855852633,[]),(5,[]),(3,[]),(22656939883,[]),(55423541153,[]),(3,[]),(5,[]),(60421489523,[]),(3,[]),(1000344007,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(46586533891,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_303 : safe 1437946315 1427005440 1 303 46 :=
  scan_sound 1437946315 1427005440 1 303 [(3,[]),(5,[]),(47767885013,[]),(3,[]),(65,[]),(28205394407,[]),(3,[]),(34891784731,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(13643135981,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(41863419517,[]),(77201336123,[]),(3,[]),(61244743375,[]),(5,[]),(3,[]),(39300221113,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(31656503507,[]),(3,[]),(13,[]),(95,[]),(3,[]),(36461977105,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_111 : safe 1437946315 1427005440 2 111 48 :=
  scan_sound 1437946315 1427005440 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(37945018991,[]),(3,[]),(2101095035063,[]),(7,[]),(3,[]),(985292064959,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(2753186851967,[]),(3,[]),(5,[]),(1186825006583,[]),(3,[]),(7,[]),(95,[]),(3,[]),(642103684703,[]),(13,[]),(3,[]),(2582677321367,[]),(5,[]),(3,[]),(7660484931287,[]),(2361185157287,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(8763300775151,[]),(3,[]),(95,[]),(7081508257823,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_207 : safe 1437946315 1427005440 2 207 48 :=
  scan_sound 1437946315 1427005440 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(8729645715887,[]),(3,[]),(8219784959735,[]),(9175699766663,[]),(3,[]),(1312882718591,[]),(5,[]),(3,[]),(95,[]),(4220071032911,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17164569452231,[]),(11,[]),(3,[]),(10672227564911,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(9283868013647,[]),(3,[]),(5,[]),(95,[]),(3,[]),(9420729867743,[]),(4380724849031,[]),(3,[]),(7,[]),(17,[]),(3,[]),(13060138110983,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_303 : safe 1437946315 1427005440 2 303 46 :=
  scan_sound 1437946315 1427005440 2 303 [(3,[]),(5,[]),(19080181440983,[]),(3,[]),(95,[]),(13413587461151,[]),(3,[]),(14058833516087,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(24576479014055,[]),(3,[]),(5,[]),(14728743329039,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(20993434415327,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(36478883789255,[]),(3,[]),(11139604441199,[]),(5,[]),(3,[]),(830465570759,[]),(17,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_111 : safe 1437946315 1427005440 3 111 39 :=
  scan_sound 1437946315 1427005440 3 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(321476980956689,[]),(3,[]),(570119969149117,[]),(7,[]),(3,[]),(115,[]),(675290305120853,[]),(3,[]),(11,[]),(5,[]),(3,[]),(528028403885323,[]),(1235,[]),(3,[]),(5,[]),(514909805810339,[]),(3,[]),(7,[]),(1073851068932381,[]),(3,[]),(60232549229449,[]),(13,[]),(3,[]),(1215810740398291,[]),(5,[]),(3,[]),(641875562898253,[]),(65,[]),(3,[]),(5,[]),(11,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1437946315 1427005440 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=142) (join z_1_1_2_1_1_1_111 (join z_1_1_2_1_1_1_207 z_1_1_2_1_1_1_303)) (by decide)
  · exact block (n:=142) (join z_1_1_2_1_1_2_111 (join z_1_1_2_1_1_2_207 z_1_1_2_1_1_2_303)) (by decide)
  · exact block (n:=39) z_1_1_2_1_1_3_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_111 : safe 102094188365 101337205760 1 111 48 :=
  scan_sound 102094188365 101337205760 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2443729456103,[]),(3,[]),(5092672691,[]),(7,[]),(3,[]),(115,[]),(2440975157483,[]),(3,[]),(11,[]),(5,[]),(3,[]),(570061479413,[]),(95,[]),(3,[]),(5,[]),(2847629292589,[]),(3,[]),(7,[]),(1395210256019,[]),(3,[]),(560317906367,[]),(13,[]),(3,[]),(777065038877,[]),(5,[]),(3,[]),(2835281052803,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(130827589031,[]),(326895641817,[]),(3,[]),(2298442727621,[]),(3181776098463,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_207 : safe 102094188365 101337205760 1 207 48 :=
  scan_sound 102094188365 101337205760 1 207 [(3,[]),(11,[]),(3967895929443,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(2389278363271,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(108623040503,[]),(940789123369,[]),(3,[]),(5,[]),(13,[]),(3,[]),(2271965363579,[]),(11,[]),(3,[]),(2133279631001,[]),(7,[]),(3,[]),(226326194783,[]),(5,[]),(3,[]),(3981980843453,[]),(712046574807,[]),(3,[]),(5,[]),(1894524073333,[]),(3,[]),(2646085153409,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1536653651045,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_303 : safe 102094188365 101337205760 1 303 48 :=
  scan_sound 102094188365 101337205760 1 303 [(3,[]),(5,[]),(51554352131,[]),(3,[]),(65,[]),(3564927435105,[]),(3,[]),(6104202708365,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(3319018012715,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(3639548631323,[]),(6216176168813,[]),(3,[]),(7099743017273,[]),(5,[]),(3,[]),(621059706623,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1969414796565,[]),(3,[]),(13,[]),(95,[]),(3,[]),(2910093226727,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(2408043441469,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_399 : safe 102094188365 101337205760 1 399 3 :=
  scan_sound 102094188365 101337205760 1 399 [(3,[]),(395893219721,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_2_111 : safe 102094188365 101337205760 2 111 48 :=
  scan_sound 102094188365 101337205760 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(167738222184601,[]),(3,[]),(5472866839569,[]),(7,[]),(3,[]),(206275595250633,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(150957318484489,[]),(3,[]),(5,[]),(340302794661073,[]),(3,[]),(7,[]),(95,[]),(3,[]),(415716001019177,[]),(13,[]),(3,[]),(464076058155825,[]),(5,[]),(3,[]),(441675198746865,[]),(443779663293601,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(177931134822937,[]),(3,[]),(95,[]),(362820193800553,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_2_207 : safe 102094188365 101337205760 2 207 17 :=
  scan_sound 102094188365 101337205760 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(687690718319449,[]),(3,[]),(922505470754769,[]),(210147075901633,[]),(3,[]),(52944504071945,[]),(5,[]),(3,[]),(95,[])] (by decide)

private lemma row_1_1_2_1_2 : certified 102094188365 101337205760 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=147) (join (join z_1_1_2_1_2_1_111 z_1_1_2_1_2_1_207) (join z_1_1_2_1_2_1_303 z_1_1_2_1_2_1_399)) (by decide)
  · exact block (n:=65) (join z_1_1_2_1_2_2_111 z_1_1_2_1_2_2_207) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 20252765 19819520 [71] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ _ _ _ => wide 1357105834271 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_111 : safe 44576335765 44281762560 1 111 48 :=
  scan_sound 44576335765 44281762560 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(142388169935,[]),(3,[]),(254592742843,[]),(7,[]),(3,[]),(115,[]),(626815983923,[]),(3,[]),(11,[]),(5,[]),(3,[]),(543735157933,[]),(95,[]),(3,[]),(5,[]),(1044251104805,[]),(3,[]),(7,[]),(736427163803,[]),(3,[]),(953826239719,[]),(13,[]),(3,[]),(1113332833429,[]),(5,[]),(3,[]),(234413541643,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1133327716495,[]),(1238138493425,[]),(3,[]),(106988551933,[]),(1508599312583,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_207 : safe 44576335765 44281762560 1 207 48 :=
  scan_sound 44576335765 44281762560 1 207 [(3,[]),(11,[]),(375653937131,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1703987832431,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(535747993183,[]),(224894203841,[]),(3,[]),(5,[]),(13,[]),(3,[]),(856908377923,[]),(11,[]),(3,[]),(409109894065,[]),(7,[]),(3,[]),(762449275015,[]),(5,[]),(3,[]),(449331319093,[]),(1466489255999,[]),(3,[]),(5,[]),(427529861165,[]),(3,[]),(2155145944921,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(904189606813,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_303 : safe 44576335765 44281762560 1 303 48 :=
  scan_sound 44576335765 44281762560 1 303 [(3,[]),(5,[]),(239376673931,[]),(3,[]),(65,[]),(2213574426425,[]),(3,[]),(1351692974725,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(2433578783203,[]),(192805708133,[]),(3,[]),(881015015761,[]),(5,[]),(3,[]),(2647971564583,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(425291184845,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1488649837519,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1584369002165,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_399 : safe 44576335765 44281762560 1 399 27 :=
  scan_sound 44576335765 44281762560 1 399 [(3,[]),(2822765686561,[]),(13,[]),(3,[]),(11,[]),(2862785522393,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3599142288283,[]),(1980327644957,[]),(3,[]),(5,[]),(7,[]),(3,[]),(3776830464415,[]),(155,[]),(3,[]),(19,[]),(3442838343383,[]),(3,[]),(1120295502979,[]),(5,[]),(3,[]),(1875768456433,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_111 : safe 44576335765 44281762560 2 111 48 :=
  scan_sound 44576335765 44281762560 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(27535800066737,[]),(3,[]),(138011363525225,[]),(7,[]),(3,[]),(81212301363041,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(84351262646177,[]),(3,[]),(5,[]),(209496167437097,[]),(3,[]),(7,[]),(95,[]),(3,[]),(218895024624833,[]),(13,[]),(3,[]),(11359562671241,[]),(5,[]),(3,[]),(272796411336521,[]),(43882514329721,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(188865241610033,[]),(3,[]),(95,[]),(267113526004481,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_207 : safe 44576335765 44281762560 2 207 44 :=
  scan_sound 44576335765 44281762560 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(93812061849713,[]),(3,[]),(340262889616169,[]),(238116422694809,[]),(3,[]),(199259819520161,[]),(5,[]),(3,[]),(95,[]),(258358705889489,[]),(3,[]),(5,[]),(13,[]),(3,[]),(237037478929241,[]),(11,[]),(3,[]),(62744162784689,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(273769287380177,[]),(3,[]),(5,[]),(95,[]),(3,[]),(80645547112001,[]),(413381916277913,[]),(3,[]),(7,[]),(17,[]),(3,[]),(382707931744793,[])] (by decide)

private lemma row_1_1_2_2_1 : certified 44576335765 44281762560 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=171) (join (join z_1_1_2_2_1_1_111 z_1_1_2_2_1_1_207) (join z_1_1_2_2_1_1_303 z_1_1_2_2_1_1_399)) (by decide)
  · exact block (n:=92) (join z_1_1_2_2_1_2_111 z_1_1_2_2_1_2_207) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_2 : certified 627835715 615024480 [71] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ _ _ _ => wide 559670245831 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 25210186039553 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [71] := branch (takeCase (fun _ _ _ _ => wide 6035957372657 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 71] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_111 : safe 33072765245 32823705600 1 111 48 :=
  scan_sound 33072765245 32823705600 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(36626050327,[]),(3,[]),(535831173539,[]),(7,[]),(3,[]),(115,[]),(384654124891,[]),(3,[]),(11,[]),(5,[]),(3,[]),(628918029701,[]),(95,[]),(3,[]),(5,[]),(350338043197,[]),(3,[]),(7,[]),(380535863683,[]),(3,[]),(1074123700847,[]),(13,[]),(3,[]),(456062025773,[]),(5,[]),(3,[]),(190141282931,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(4556112599,[]),(908878520233,[]),(3,[]),(554256070997,[]),(756250236751,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_207 : safe 33072765245 32823705600 1 207 48 :=
  scan_sound 33072765245 32823705600 1 207 [(3,[]),(11,[]),(660225015379,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1040130515383,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(153943434791,[]),(1216535311609,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1630790478059,[]),(11,[]),(3,[]),(1386273043817,[]),(7,[]),(3,[]),(1578247616783,[]),(5,[]),(3,[]),(420840399821,[]),(1292710394119,[]),(3,[]),(5,[]),(28926555397,[]),(3,[]),(950381994449,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1736733839093,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_303 : safe 33072765245 32823705600 1 303 48 :=
  scan_sound 33072765245 32823705600 1 303 [(3,[]),(5,[]),(1091426900467,[]),(3,[]),(65,[]),(1349537937073,[]),(3,[]),(1194587376797,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(596668711579,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(2265016534667,[]),(1725352395901,[]),(3,[]),(813889524233,[]),(5,[]),(3,[]),(400916590511,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1477164594853,[]),(3,[]),(13,[]),(95,[]),(3,[]),(472876631063,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(561666671437,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_111 : safe 33072765245 32823705600 2 111 48 :=
  scan_sound 33072765245 32823705600 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(50281036285801,[]),(3,[]),(92010691049569,[]),(7,[]),(3,[]),(42625996127641,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(79031767134169,[]),(3,[]),(5,[]),(39584400756001,[]),(3,[]),(7,[]),(95,[]),(3,[]),(51394517788921,[]),(13,[]),(3,[]),(193554199981441,[]),(5,[]),(3,[]),(23772906700609,[]),(204441525374449,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(19309469954281,[]),(3,[]),(95,[]),(200846545714489,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_207 : safe 33072765245 32823705600 2 207 48 :=
  scan_sound 33072765245 32823705600 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(60119794434601,[]),(3,[]),(132816626388001,[]),(318247272277009,[]),(3,[]),(51880744049881,[]),(5,[]),(3,[]),(95,[]),(114383894377609,[]),(3,[]),(5,[]),(13,[]),(3,[]),(257364226381009,[]),(11,[]),(3,[]),(209286633327721,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(278365539326089,[]),(3,[]),(5,[]),(95,[]),(3,[]),(417448705222009,[]),(199879678122001,[]),(3,[]),(7,[]),(17,[]),(3,[]),(360349496653201,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_303 : safe 33072765245 32823705600 2 303 7 :=
  scan_sound 33072765245 32823705600 2 303 [(3,[]),(5,[]),(208825746277441,[]),(3,[]),(95,[]),(257848193907001,[]),(3,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 33072765245 32823705600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=144) (join z_1_1_3_1_1_1_111 (join z_1_1_3_1_1_1_207 z_1_1_3_1_1_1_303)) (by decide)
  · exact block (n:=103) (join z_1_1_3_1_1_2_111 (join z_1_1_3_1_1_2_207 z_1_1_3_1_1_2_303)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 465813595 455884800 [71] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => wide 299616826319 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23227583675449 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [71] := branch (takeCase (fun _ _ _ _ => wide 186379735159 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8182989813329 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 71] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [71] := branch (takeCase (fun _ _ _ _ => wide 145461126527 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7714773967113 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [71] := branch (takeCase (fun _ _ _ _ => wide 4148686055585 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 71] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 71] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 31, 71] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_111 : safe 1187868695 1179795456 1 111 48 :=
  scan_sound 1187868695 1179795456 1 111 [(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(148880496449,[]),(7,[]),(3,[]),(23,[]),(8004988969,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17824603511,[]),(19,[]),(3,[]),(5,[]),(178706127967,[]),(3,[]),(7,[]),(78627388897,[]),(3,[]),(21498586373,[]),(13,[]),(3,[]),(49354485935,[]),(5,[]),(3,[]),(24170146865,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(187057026941,[]),(8393810947,[]),(3,[]),(211255995239,[]),(31131921061,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_207 : safe 1187868695 1179795456 1 207 48 :=
  scan_sound 1187868695 1179795456 1 207 [(3,[]),(11,[]),(164137639633,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(146163028765,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(21064157165,[]),(20615207539,[]),(3,[]),(5,[]),(13,[]),(3,[]),(76292455769,[]),(11,[]),(3,[]),(230850274115,[]),(7,[]),(3,[]),(155872620005,[]),(5,[]),(3,[]),(40240779407,[]),(233883017101,[]),(3,[]),(5,[]),(285242699767,[]),(3,[]),(203349393851,[]),(71,[]),(3,[]),(7,[]),(17,[]),(3,[]),(140613595463,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_303 : safe 1187868695 1179795456 1 303 48 :=
  scan_sound 1187868695 1179795456 1 303 [(3,[]),(5,[]),(326972909233,[]),(3,[]),(13,[]),(12556054363,[]),(3,[]),(184208588159,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(15352040425,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(174280350521,[]),(43274234911,[]),(3,[]),(83946370595,[]),(5,[]),(3,[]),(74991361733,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(427703130583,[]),(3,[]),(13,[]),(95,[]),(3,[]),(108661699901,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(44473010959,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_399 : safe 1187868695 1179795456 1 399 21 :=
  scan_sound 1187868695 1179795456 1 399 [(3,[]),(298317971603,[]),(13,[]),(3,[]),(11,[]),(17616521275,[]),(3,[]),(7,[]),(5,[]),(3,[]),(29855650529,[]),(107597132743,[]),(3,[]),(5,[]),(7,[]),(3,[]),(180914171309,[]),(31,[]),(3,[]),(19,[]),(83212193749,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_111 : safe 1187868695 1179795456 2 111 48 :=
  scan_sound 1187868695 1179795456 2 111 [(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(3996302161387,[]),(7,[]),(3,[]),(19441912877395,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(19628470086163,[]),(3,[]),(5,[]),(11472725322283,[]),(3,[]),(7,[]),(19,[]),(3,[]),(11754727577203,[]),(13,[]),(3,[]),(34503471593035,[]),(5,[]),(3,[]),(21974372452747,[]),(20277017599771,[]),(3,[]),(5,[]),(11,[]),(3,[]),(403,[]),(15009034506691,[]),(3,[]),(19,[]),(15740127765811,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_207 : safe 1187868695 1179795456 2 207 48 :=
  scan_sound 1187868695 1179795456 2 207 [(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(17619122945923,[]),(3,[]),(1422242406187,[]),(1610442082939,[]),(3,[]),(57812686297363,[]),(5,[]),(3,[]),(19,[]),(45775551992227,[]),(3,[]),(5,[]),(13,[]),(3,[]),(47656712483515,[]),(11,[]),(3,[]),(6091066662979,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(19788026731939,[]),(3,[]),(5,[]),(19,[]),(3,[]),(74277790552051,[]),(78997987165819,[]),(3,[]),(7,[]),(17,[]),(3,[]),(83371849231099,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_303 : safe 1187868695 1179795456 2 303 48 :=
  scan_sound 1187868695 1179795456 2 303 [(3,[]),(5,[]),(52988645769355,[]),(3,[]),(19,[]),(15223031347507,[]),(3,[]),(47919346871659,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(106877363870491,[]),(3,[]),(5,[]),(59314551732067,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(88083737634547,[]),(19,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(13,[]),(3,[]),(13,[]),(71675901882811,[]),(3,[]),(38840644120387,[]),(5,[]),(3,[]),(134856835004347,[]),(17,[]),(3,[]),(5,[]),(31,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_399 : safe 1187868695 1179795456 2 399 21 :=
  scan_sound 1187868695 1179795456 2 399 [(3,[]),(154517995802083,[]),(13,[]),(3,[]),(11,[]),(94102683428083,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(96153461935099,[]),(3,[]),(5,[]),(7,[]),(3,[]),(80213196319075,[]),(59575417824547,[]),(3,[]),(19,[]),(31,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_111 : safe 1187868695 1179795456 3 111 42 :=
  scan_sound 1187868695 1179795456 3 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(206114798774393,[]),(7,[]),(3,[]),(115,[]),(7024335613489,[]),(3,[]),(11,[]),(5,[]),(3,[]),(437301946138031,[]),(247,[]),(3,[]),(5,[]),(852858334406503,[]),(3,[]),(7,[]),(292688031441241,[]),(3,[]),(354872655858005,[]),(13,[]),(3,[]),(377579803007447,[]),(5,[]),(3,[]),(1143882848636873,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5737994338034429,[]),(197456935513987,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1187868695 1179795456 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=165) (join (join z_1_2_1_1_1_1_111 z_1_2_1_1_1_1_207) (join z_1_2_1_1_1_1_303 z_1_2_1_1_1_1_399)) (by decide)
  · exact block (n:=165) (join (join z_1_2_1_1_1_2_111 z_1_2_1_1_1_2_207) (join z_1_2_1_1_1_2_303 z_1_2_1_1_1_2_399)) (by decide)
  · exact block (n:=42) z_1_2_1_1_1_3_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 16730545 16386048 [71] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 21251765285 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 17012628019 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [71] := branch (takeCase (fun _ _ _ _ => wide 13333317469 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 383953782971 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 28549888601965 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [71] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [71] := branch (takeCase (fun _ _ _ _ => wide 6494686845085 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 71] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [71] := branch (takeCase (fun _ _ _ _ => wide 6187465397 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1784779498531 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 18816194554949 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [71] := branch (takeCase (fun _ _ _ _ => wide 790823256683 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3323032187053 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [71] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 71] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [71] := branch (takeCase (fun _ _ _ _ => wide 50102554387 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3336743951573 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [71] := branch (takeCase (fun _ _ _ _ => wide 3667514234509 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 71] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [71] := branch (takeCase (fun _ _ _ _ => wide 13547048796773 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 71] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 31, 71] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_111 : safe 22569505205 22419210240 1 111 48 :=
  scan_sound 22569505205 22419210240 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(97659326575,[]),(3,[]),(428329975259,[]),(7,[]),(3,[]),(115,[]),(11551387219,[]),(3,[]),(11,[]),(5,[]),(3,[]),(419738632589,[]),(95,[]),(3,[]),(5,[]),(659270300677,[]),(3,[]),(7,[]),(552202899643,[]),(3,[]),(356937865607,[]),(13,[]),(3,[]),(322165225589,[]),(5,[]),(3,[]),(27005637419,[]),(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(436038269999,[]),(218572089937,[]),(3,[]),(867682507229,[]),(842649006439,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_207 : safe 22569505205 22419210240 1 207 48 :=
  scan_sound 22569505205 22419210240 1 207 [(3,[]),(11,[]),(334526392843,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(469980947983,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(783417169919,[]),(1030169135137,[]),(3,[]),(5,[]),(13,[]),(3,[]),(294506164835,[]),(11,[]),(3,[]),(297993967121,[]),(7,[]),(3,[]),(287615371559,[]),(5,[]),(3,[]),(98979484949,[]),(1150214608351,[]),(3,[]),(5,[]),(1069778269453,[]),(3,[]),(1004765101241,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(221438982269,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_303 : safe 22569505205 22419210240 1 303 48 :=
  scan_sound 22569505205 22419210240 1 303 [(3,[]),(5,[]),(680815115947,[]),(3,[]),(65,[]),(532676070553,[]),(3,[]),(249653752421,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(130127534995,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1181383776515,[]),(869763800389,[]),(3,[]),(1496791520177,[]),(5,[]),(3,[]),(1213985812679,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(655026757549,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1190736297839,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1444227399829,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_399 : safe 22569505205 22419210240 1 399 26 :=
  scan_sound 22569505205 22419210240 1 399 [(3,[]),(637064449409,[]),(13,[]),(3,[]),(11,[]),(594937818169,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1693780379579,[]),(1027407920125,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1680827962175,[]),(155,[]),(3,[]),(19,[]),(438355262839,[]),(3,[]),(1578819442595,[]),(5,[]),(3,[]),(1033561495889,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_111 : safe 22569505205 22419210240 2 111 48 :=
  scan_sound 22569505205 22419210240 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(42133843933201,[]),(3,[]),(49498040344009,[]),(7,[]),(3,[]),(64768574984641,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(62951242329601,[]),(3,[]),(5,[]),(53756983156873,[]),(3,[]),(7,[]),(95,[]),(3,[]),(56455480794145,[]),(13,[]),(3,[]),(69819663083497,[]),(5,[]),(3,[]),(1020012015529,[]),(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(57468793601425,[]),(3,[]),(95,[]),(8125936937569,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_207 : safe 22569505205 22419210240 2 207 48 :=
  scan_sound 22569505205 22419210240 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(49945633525969,[]),(3,[]),(200479191791497,[]),(112400401574137,[]),(3,[]),(8187785650945,[]),(5,[]),(3,[]),(95,[]),(212572472277553,[]),(3,[]),(5,[]),(13,[]),(3,[]),(241518412670905,[]),(11,[]),(3,[]),(49036560827665,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(183551691849265,[]),(3,[]),(5,[]),(95,[]),(3,[]),(307123985706145,[]),(73844497595641,[]),(3,[]),(7,[]),(17,[]),(3,[]),(136610935543417,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_303 : safe 22569505205 22419210240 2 303 23 :=
  scan_sound 22569505205 22419210240 2 303 [(3,[]),(5,[]),(161919566920873,[]),(3,[]),(95,[]),(78312003208801,[]),(3,[]),(434152414869577,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(159562491079129,[]),(3,[]),(5,[]),(139773624006001,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 22569505205 22419210240 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=170) (join (join z_1_3_1_1_1_1_111 z_1_3_1_1_1_1_207) (join z_1_3_1_1_1_1_303 z_1_3_1_1_1_1_399)) (by decide)
  · exact block (n:=119) (join z_1_3_1_1_1_2_111 (join z_1_3_1_1_1_2_207 z_1_3_1_1_1_2_303)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 317880355 311377920 [71] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 145858945511 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9562586218849 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [71] := branch (takeCase (fun _ _ _ _ => wide 70751818447 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5933901706553 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 71] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [71] := branch (takeCase (fun _ _ _ _ => wide 40356913943 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2813239676593 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [71] := branch (takeCase (fun _ _ _ _ => wide 2618238202889 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 71] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [71] := branch (takeCase (fun _ _ _ _ => wide 844115858689 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 71] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 31, 71] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [71] := branch (takeCase (fun _ _ _ _ => wide 252590803147 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4910356719965 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [71] := branch (takeCase (fun _ _ _ _ => wide 57529471957 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 71] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [71] := branch (takeCase (fun _ _ _ _ => wide 7909912246637 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 71] := branch (takeCase row_1_4_2_1 (capEnd (by decide)))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [71] := branch (takeCase (fun _ _ _ _ => wide 17040006365467 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 71] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 71] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [71] := branch (takeCase (fun _ _ _ _ => wide 673311988585 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 71] := branch (takeCase row_1_5_1_1 (capEnd (by decide)))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [71] := branch (takeCase (fun _ _ _ _ => wide 28596619325567 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 71] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 71] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [71] := branch (takeCase (fun _ _ _ _ => wide 77051229912595 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 71] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 71] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 31, 71] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_111 : safe 812752265 809533440 1 111 48 :=
  scan_sound 812752265 809533440 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(3258017251,[]),(3,[]),(19131681119,[(97,0)]),(7,[]),(3,[]),(115,[]),(15812804983,[]),(3,[]),(11,[]),(5,[]),(3,[]),(19760870633,[]),(95,[]),(3,[]),(5,[]),(17260693249,[]),(3,[]),(7,[]),(21446772415,[]),(3,[]),(26327381531,[(3,504)]),(13,[]),(3,[]),(16873481393,[]),(5,[]),(3,[]),(9475246703,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(23487147683,[]),(1474438621,[]),(3,[]),(31924051193,[(3,405)]),(29481333883,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_207 : safe 812752265 809533440 1 207 48 :=
  scan_sound 812752265 809533440 1 207 [(3,[]),(11,[]),(4038917071,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(34962839299,[(11,0)]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(31971894323,[]),(33736783213,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21851337287,[]),(11,[]),(3,[]),(41095065245,[(202,402)]),(7,[]),(3,[]),(22775036219,[]),(5,[]),(3,[]),(34039886033,[]),(43749216403,[(73,0)]),(3,[]),(5,[]),(24459948649,[]),(3,[]),(29734132517,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(42391700249,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_303 : safe 812752265 809533440 1 303 48 :=
  scan_sound 812752265 809533440 1 303 [(3,[]),(5,[]),(6376906735,[]),(3,[]),(65,[]),(49957056901,[(31,0)]),(3,[]),(48869054945,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(46433271223,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1349189735,[]),(55593652033,[(71,0)]),(3,[]),(19516680125,[]),(5,[]),(3,[]),(51970511963,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1132737673,[]),(3,[]),(13,[]),(95,[]),(3,[]),(36468148451,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(61301704273,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_399 : safe 812752265 809533440 1 399 48 :=
  scan_sound 812752265 809533440 1 399 [(3,[]),(30053917517,[]),(13,[]),(3,[]),(11,[]),(52433855653,[]),(3,[]),(7,[]),(5,[]),(3,[]),(8545735103,[]),(64118739097,[]),(3,[]),(5,[]),(7,[]),(3,[]),(20271617651,[]),(155,[]),(3,[]),(19,[]),(69953867083,[]),(3,[]),(64224544391,[]),(5,[]),(3,[]),(12669683933,[]),(11,[]),(3,[]),(5,[]),(38908478773,[]),(3,[]),(12413640977,[]),(29243773651,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(11085232643,[]),(13,[]),(3,[]),(5,[]),(40861523419,[]),(3,[]),(58440597143,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_495 : safe 812752265 809533440 1 495 48 :=
  scan_sound 812752265 809533440 1 495 [(3,[]),(7,[]),(31971086383,[]),(3,[]),(62817090059,[]),(5,[]),(3,[]),(78146408993,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(12686397941,[]),(26958731767,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(48631740289,[]),(3,[]),(5,[]),(84093089599,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(27086326511,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(30775065181,[]),(3,[]),(7,[]),(11,[]),(3,[]),(13537163447,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_591 : safe 812752265 809533440 1 591 48 :=
  scan_sound 812752265 809533440 1 591 [(3,[]),(42068325773,[]),(5,[]),(3,[]),(96342749483,[]),(4483171045,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(86622876889,[]),(3,[]),(81928352021,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(74957304715,[]),(3,[]),(5,[]),(7,[]),(3,[]),(453034781,[]),(115,[]),(3,[]),(40800384443,[]),(11,[]),(3,[]),(57619837265,[]),(5,[]),(3,[]),(6332688143,[]),(40801856233,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(80736248701,[]),(3,[]),(23110708121,[]),(7,[]),(3,[]),(95,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_687 : safe 812752265 809533440 1 687 35 :=
  scan_sound 812752265 809533440 1 687 [(3,[]),(13,[]),(86475415663,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(355,[]),(3,[]),(23,[]),(5,[]),(3,[]),(89910138323,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(17948360641,[]),(3,[]),(11,[]),(109381353343,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(36031588915,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_111 : safe 812752265 809533440 2 111 48 :=
  scan_sound 812752265 809533440 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1568052406429,[]),(3,[]),(22140634357,[]),(7,[]),(3,[]),(1430100740749,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(1727419787725,[]),(3,[]),(5,[]),(2533092636853,[]),(3,[]),(7,[]),(95,[]),(3,[]),(3663842294125,[]),(13,[]),(3,[]),(3204400283797,[]),(5,[]),(3,[]),(3381255222613,[]),(4567961196997,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(4376332832797,[]),(3,[]),(95,[]),(775680369325,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_207 : safe 812752265 809533440 2 207 48 :=
  scan_sound 812752265 809533440 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3451139029597,[]),(3,[]),(8197081621429,[]),(6988623759973,[]),(3,[]),(5742466472653,[]),(5,[]),(3,[]),(95,[]),(1147869625405,[]),(3,[]),(5,[]),(13,[]),(3,[]),(6236176648741,[]),(11,[]),(3,[]),(6005219742109,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(717314863165,[]),(3,[]),(5,[]),(95,[]),(3,[]),(5547956596717,[]),(1804716297829,[]),(3,[]),(7,[]),(17,[]),(3,[]),(2728974154213,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_303 : safe 812752265 809533440 2 303 48 :=
  scan_sound 812752265 809533440 2 303 [(3,[]),(5,[]),(1284004093525,[]),(3,[]),(95,[]),(2734447513261,[]),(3,[]),(9710860189045,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(7258436181445,[]),(3,[]),(5,[]),(18165590732413,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(16830015305965,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(1090657413925,[]),(3,[]),(20868774535837,[]),(5,[]),(3,[]),(5519241848101,[]),(17,[]),(3,[]),(5,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_399 : safe 812752265 809533440 2 399 48 :=
  scan_sound 812752265 809533440 2 399 [(3,[]),(3475173074941,[]),(13,[]),(3,[]),(11,[]),(9366813293293,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(23804093528293,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23565720992893,[]),(16819572005053,[]),(3,[]),(19,[]),(155,[]),(3,[]),(23888856574885,[]),(5,[]),(3,[]),(29287777588765,[]),(11,[]),(3,[]),(5,[]),(17333199060493,[]),(3,[]),(32423687497813,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(32164648809565,[]),(13,[]),(3,[]),(5,[]),(27822105898477,[]),(3,[]),(3289929375493,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_495 : safe 812752265 809533440 2 495 48 :=
  scan_sound 812752265 809533440 2 495 [(3,[]),(7,[]),(36519740509141,[]),(3,[]),(65,[]),(5,[]),(3,[]),(18325072791541,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(155,[]),(65,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(12964834971061,[]),(3,[]),(5,[]),(21150999380533,[]),(3,[]),(19,[]),(7,[]),(3,[]),(15541166482837,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(43824914343085,[]),(17233499622565,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(14537124790213,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_591 : safe 812752265 809533440 2 591 48 :=
  scan_sound 812752265 809533440 2 591 [(3,[]),(3500243440765,[]),(5,[]),(3,[]),(28968416529229,[]),(65,[]),(3,[]),(5,[]),(65,[]),(3,[]),(13,[]),(58157940934501,[]),(3,[]),(45359321648077,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(25789476137101,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13579868846749,[]),(60484224002293,[]),(3,[]),(61537222712365,[]),(11,[]),(3,[]),(16055,[]),(5,[]),(3,[]),(65,[]),(27004149261829,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(22531390508893,[]),(3,[]),(65539235575525,[]),(7,[]),(3,[]),(69387918022789,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_687 : safe 812752265 809533440 2 687 35 :=
  scan_sound 812752265 809533440 2 687 [(3,[]),(13,[]),(95,[]),(3,[]),(5,[]),(17,[]),(3,[]),(25934641345141,[]),(19,[]),(3,[]),(7,[]),(44029195010725,[]),(3,[]),(23,[]),(5,[]),(3,[]),(43941815897533,[]),(7,[]),(3,[]),(5,[]),(43389185822797,[]),(3,[]),(17,[]),(95,[]),(3,[]),(11,[]),(87479663380405,[]),(3,[]),(65079487207405,[]),(5,[]),(3,[]),(7,[]),(82028966132989,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_111 : safe 812752265 809533440 3 111 48 :=
  scan_sound 812752265 809533440 3 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(188774571149539,[]),(3,[]),(106522479639335,[]),(7,[]),(3,[]),(115,[]),(305855031396463,[]),(3,[]),(11,[]),(5,[]),(3,[]),(190096721344433,[]),(1235,[]),(3,[]),(5,[]),(115261763461369,[]),(3,[]),(7,[]),(285072385379911,[]),(3,[]),(378703325873099,[]),(13,[]),(3,[]),(309419608126601,[]),(5,[]),(3,[]),(233908018537943,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(711578302968611,[]),(110653638527581,[]),(3,[]),(1217008164785249,[]),(829137817679083,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_207 : safe 812752265 809533440 3 207 2 :=
  scan_sound 812752265 809533440 3 207 [(3,[]),(11,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 812752265 809533440 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=323) (join (join z_2_1_1_1_1_1_111 (join z_2_1_1_1_1_1_207 z_2_1_1_1_1_1_303)) (join (join z_2_1_1_1_1_1_399 z_2_1_1_1_1_1_495) (join z_2_1_1_1_1_1_591 z_2_1_1_1_1_1_687))) (by decide)
  · exact block (n:=323) (join (join z_2_1_1_1_1_2_111 (join z_2_1_1_1_1_2_207 z_2_1_1_1_1_2_303)) (join (join z_2_1_1_1_1_2_399 z_2_1_1_1_1_2_495) (join z_2_1_1_1_1_2_591 z_2_1_1_1_1_2_687))) (by decide)
  · exact block (n:=50) (join z_2_1_1_1_1_3_111 z_2_1_1_1_1_3_207) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 11447215 11243520 [71] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => wide 5716204283 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 611636497837 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_111 : safe 25195320215 25120834560 1 111 48 :=
  scan_sound 25195320215 25120834560 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(117680689597,[]),(3,[]),(331468897985,[]),(7,[]),(3,[]),(115,[]),(154654397353,[]),(3,[]),(11,[]),(5,[]),(3,[]),(605216932343,[]),(95,[]),(3,[]),(5,[]),(443045489887,[]),(3,[]),(7,[]),(354549343585,[]),(3,[]),(635834243717,[]),(13,[]),(3,[]),(4434962735,[]),(5,[]),(3,[]),(226753047473,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(696089424125,[]),(161624887939,[]),(3,[]),(262498990055,[]),(30263955493,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_207 : safe 25195320215 25120834560 1 207 48 :=
  scan_sound 25195320215 25120834560 1 207 [(3,[]),(11,[]),(417141853777,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(44670287005,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(275776555373,[]),(1118548658419,[]),(3,[]),(5,[]),(13,[]),(3,[]),(908968106201,[]),(11,[]),(3,[]),(426540267971,[]),(7,[]),(3,[]),(581174072165,[]),(5,[]),(3,[]),(1309060913423,[]),(359491408141,[]),(3,[]),(5,[]),(1115559339127,[]),(3,[]),(887555945531,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1344739907015,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_303 : safe 25195320215 25120834560 1 303 48 :=
  scan_sound 25195320215 25120834560 1 303 [(3,[]),(5,[]),(26949035569,[]),(3,[]),(65,[]),(600503704027,[]),(3,[]),(1000058230271,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1062846027449,[]),(173451971743,[]),(3,[]),(893287079075,[]),(5,[]),(3,[]),(1478402561093,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1026448232023,[]),(3,[]),(13,[]),(95,[]),(3,[]),(616630718141,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(341905462159,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_399 : safe 25195320215 25120834560 1 399 48 :=
  scan_sound 25195320215 25120834560 1 399 [(3,[]),(192029818643,[]),(13,[]),(3,[]),(11,[]),(1776131590843,[]),(3,[]),(7,[]),(5,[]),(3,[]),(742937729633,[]),(430750251079,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1230591135533,[]),(155,[]),(3,[]),(19,[]),(143729073493,[]),(3,[]),(1248564583577,[]),(5,[]),(3,[]),(657379360643,[]),(11,[]),(3,[]),(5,[]),(1133512648747,[]),(3,[]),(390541371599,[]),(580054845133,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(938110679453,[]),(13,[]),(3,[]),(5,[]),(530258123461,[]),(3,[]),(748679778953,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_495 : safe 25195320215 25120834560 1 495 48 :=
  scan_sound 25195320215 25120834560 1 495 [(3,[]),(7,[]),(1063217540593,[]),(3,[]),(1367279696021,[]),(5,[]),(3,[]),(717288283583,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2456294099819,[]),(2114748816169,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1754248813663,[]),(3,[]),(5,[]),(1907077424353,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1990665165617,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(478808432131,[]),(3,[]),(7,[]),(11,[]),(3,[]),(1496591578217,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_591 : safe 25195320215 25120834560 1 591 48 :=
  scan_sound 25195320215 25120834560 1 591 [(3,[]),(40233254099,[]),(5,[]),(3,[]),(1518143135093,[]),(2583631535227,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(1342433725447,[]),(3,[]),(491234146379,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(576964751125,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2158845422915,[]),(115,[]),(3,[]),(2555776714469,[]),(11,[]),(3,[]),(3050805805199,[]),(5,[]),(3,[]),(275213888273,[]),(2118273227767,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(2506101573859,[]),(3,[]),(2036299388231,[]),(7,[]),(3,[]),(95,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_687 : safe 25195320215 25120834560 1 687 48 :=
  scan_sound 25195320215 25120834560 1 687 [(3,[]),(13,[]),(3227876091313,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(355,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1641265439693,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(3524433976351,[]),(3,[]),(11,[]),(2253727818913,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(2186594452333,[]),(3,[]),(5,[]),(1547063188951,[]),(3,[]),(2178578540699,[]),(7,[]),(3,[]),(13,[]),(1130592472003,[]),(3,[]),(436944657191,[]),(5,[]),(3,[]),(19,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_783 : safe 25195320215 25120834560 1 783 48 :=
  scan_sound 25195320215 25120834560 1 783 [(3,[]),(5,[]),(1031969703313,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2467547300363,[]),(2628591542473,[]),(3,[]),(5,[]),(19,[]),(3,[]),(2717656403735,[]),(131853623509,[]),(3,[]),(115,[]),(2680679174143,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3962556919973,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(332199987127,[]),(3,[]),(65,[]),(469655564473,[]),(3,[]),(478772901149,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(3325131793135,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_879 : safe 25195320215 25120834560 1 879 48 :=
  scan_sound 25195320215 25120834560 1 879 [(3,[]),(502557616499,[]),(65,[]),(3,[]),(419870317589,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(4354832171689,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(4461464033419,[]),(3,[]),(1690152769583,[]),(23,[]),(3,[]),(2590701914801,[]),(13,[]),(3,[]),(4691500169819,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(2707951728421,[]),(3,[]),(749075405801,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_975 : safe 25195320215 25120834560 1 975 20 :=
  scan_sound 25195320215 25120834560 1 975 [(3,[]),(158761162835,[]),(11,[]),(3,[]),(1787186184437,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(4957742646151,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(1997610315763,[]),(3,[]),(845,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_111 : safe 25195320215 25120834560 2 111 48 :=
  scan_sound 25195320215 25120834560 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(17631638202307,[]),(3,[]),(70499415965803,[]),(7,[]),(3,[]),(8189707856851,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(97854383841427,[]),(3,[]),(5,[]),(105958085973163,[]),(3,[]),(7,[]),(95,[]),(3,[]),(11369405575411,[]),(13,[]),(3,[]),(24325357420747,[]),(5,[]),(3,[]),(62274131572747,[]),(15777436964251,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(37706481214531,[]),(3,[]),(95,[]),(35772599199667,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_207 : safe 25195320215 25120834560 2 207 48 :=
  scan_sound 25195320215 25120834560 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(160805939490307,[]),(3,[]),(196674536187307,[]),(139988306115835,[]),(3,[]),(5524538242963,[]),(5,[]),(3,[]),(95,[]),(130209846072355,[]),(3,[]),(5,[]),(13,[]),(3,[]),(131714438877499,[]),(11,[]),(3,[]),(27584511980227,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(265315956979747,[]),(3,[]),(5,[]),(95,[]),(3,[]),(130910169681523,[]),(258519593268475,[]),(3,[]),(7,[]),(17,[]),(3,[]),(316358838288763,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_303 : safe 25195320215 25120834560 2 303 19 :=
  scan_sound 25195320215 25120834560 2 303 [(3,[]),(5,[]),(461870164561675,[]),(3,[]),(95,[]),(175753232286643,[]),(3,[]),(34403768246251,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(179952276819427,[]),(3,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 25195320215 25120834560 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=452) (join (join (join z_2_1_1_2_1_1_111 z_2_1_1_2_1_1_207) (join z_2_1_1_2_1_1_303 (join z_2_1_1_2_1_1_399 z_2_1_1_2_1_1_495))) (join (join z_2_1_1_2_1_1_591 z_2_1_1_2_1_1_687) (join z_2_1_1_2_1_1_783 (join z_2_1_1_2_1_1_879 z_2_1_1_2_1_1_975)))) (by decide)
  · exact block (n:=115) (join z_2_1_1_2_1_2_111 (join z_2_1_1_2_1_2_207 z_2_1_1_2_1_2_303)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 354863665 348900480 [71] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 69401941925 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 17177546651827 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [71] := branch (takeCase (fun _ _ _ _ => wide 2324546898307 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 71] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_111 : safe 18693302095 18652999680 1 111 48 :=
  scan_sound 18693302095 18652999680 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(121670220821,[]),(3,[]),(191086249465,[]),(7,[]),(3,[]),(115,[]),(474886391201,[]),(3,[]),(11,[]),(5,[]),(3,[]),(555433571071,[]),(95,[]),(3,[]),(5,[]),(479750228135,[]),(3,[]),(7,[]),(417598156697,[]),(3,[]),(103786469533,[]),(13,[]),(3,[]),(364261660279,[]),(5,[]),(3,[]),(19048834921,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(635920658773,[]),(32782749227,[]),(3,[]),(299546207599,[]),(396193327421,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_207 : safe 18693302095 18652999680 1 207 48 :=
  scan_sound 18693302095 18652999680 1 207 [(3,[]),(11,[]),(73798565129,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(537708144629,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(734475407941,[]),(20773602587,[]),(3,[]),(5,[]),(13,[]),(3,[]),(291283946833,[]),(11,[]),(3,[]),(690872165227,[]),(7,[]),(3,[]),(982693823101,[]),(5,[]),(3,[]),(56361082711,[]),(901263287525,[]),(3,[]),(5,[]),(251391160703,[]),(3,[]),(419738863651,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(445252740175,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_303 : safe 18693302095 18652999680 1 303 48 :=
  scan_sound 18693302095 18652999680 1 303 [(3,[]),(5,[]),(734915948009,[]),(3,[]),(65,[]),(784093356227,[]),(3,[]),(742707050695,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(79142736737,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(269527704625,[]),(119550151271,[]),(3,[]),(592584058699,[]),(5,[]),(3,[]),(209640936541,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(808850003039,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1166187417877,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(930958460375,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_399 : safe 18693302095 18652999680 1 399 48 :=
  scan_sound 18693302095 18652999680 1 399 [(3,[]),(1145154564667,[]),(13,[]),(3,[]),(11,[]),(251692292771,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1232023887001,[]),(940394681039,[]),(3,[]),(5,[]),(7,[]),(3,[]),(121117189,[]),(155,[]),(3,[]),(19,[]),(1379166193901,[]),(3,[]),(791981884177,[]),(5,[]),(3,[]),(1284805264171,[]),(11,[]),(3,[]),(5,[]),(125011773587,[]),(3,[]),(744889882903,[]),(639423159461,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(923490876661,[]),(13,[]),(3,[]),(5,[]),(545402930909,[]),(3,[]),(1104333505921,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_495 : safe 18693302095 18652999680 1 495 48 :=
  scan_sound 18693302095 18652999680 1 495 [(3,[]),(7,[]),(1443151505321,[]),(3,[]),(657460705837,[]),(5,[]),(3,[]),(401600129671,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(515911129555,[]),(1301116223777,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1969094724647,[]),(3,[]),(5,[]),(1152257463065,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1781000289001,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(2101679009195,[]),(3,[]),(7,[]),(11,[]),(3,[]),(1653500989537,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_591 : safe 18693302095 18652999680 1 591 48 :=
  scan_sound 18693302095 18652999680 1 591 [(3,[]),(1843394443771,[]),(5,[]),(3,[]),(1536670814221,[]),(1944430851683,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(1666014075023,[]),(3,[]),(1882374825907,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(2230496689325,[]),(3,[]),(5,[]),(7,[]),(3,[]),(657202463467,[]),(115,[]),(3,[]),(1401217907197,[]),(11,[]),(3,[]),(2163405140695,[]),(5,[]),(3,[]),(704534229961,[]),(1842318077183,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(929689854347,[]),(3,[]),(209358799,[]),(7,[]),(3,[]),(95,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_687 : safe 18693302095 18652999680 1 687 48 :=
  scan_sound 18693302095 18652999680 1 687 [(3,[]),(13,[]),(1427594199401,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(355,[]),(3,[]),(23,[]),(5,[]),(3,[]),(564176671141,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(450949590503,[]),(3,[]),(11,[]),(2672068670681,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(1446290472005,[]),(3,[]),(5,[]),(1751568379871,[]),(3,[]),(1880467444099,[]),(7,[]),(3,[]),(13,[]),(1346043112811,[]),(3,[]),(1786122413743,[]),(5,[]),(3,[]),(19,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_783 : safe 18693302095 18652999680 1 783 48 :=
  scan_sound 18693302095 18652999680 1 783 [(3,[]),(5,[]),(1509541960265,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1367151864691,[]),(1376218743233,[]),(3,[]),(5,[]),(19,[]),(3,[]),(2825768107807,[]),(1559680847981,[]),(3,[]),(115,[]),(354312458951,[]),(3,[]),(7,[]),(5,[]),(3,[]),(936491713981,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(781457877695,[]),(3,[]),(65,[]),(277662572081,[]),(3,[]),(1998244166773,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(293819808311,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_879 : safe 18693302095 18652999680 1 879 48 :=
  scan_sound 18693302095 18652999680 1 879 [(3,[]),(670957472155,[]),(65,[]),(3,[]),(358196445613,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(2643164986529,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(2962908532211,[]),(3,[]),(1885344480631,[]),(23,[]),(3,[]),(1112758750825,[]),(13,[]),(3,[]),(315515559235,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(1062028859453,[]),(3,[]),(550261541857,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_975 : safe 18693302095 18652999680 1 975 48 :=
  scan_sound 18693302095 18652999680 1 975 [(3,[]),(962319108475,[]),(11,[]),(3,[]),(3358002919309,[]),(5,[]),(3,[]),(23,[]),(155,[]),(3,[]),(5,[]),(1307348870159,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(180148388891,[]),(3,[]),(845,[]),(5,[]),(3,[]),(3277634053201,[]),(1821336593543,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1649098830205,[]),(923144692691,[]),(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3730365191971,[]),(3907475071985,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1042310609743,[]),(95,[]),(3,[]),(11,[]),(1311168005111,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1071 : safe 18693302095 18652999680 1 1071 48 :=
  scan_sound 18693302095 18652999680 1 1071 [(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(2292414167765,[]),(3,[]),(65,[]),(685488327407,[]),(3,[]),(2341878134035,[]),(7,[]),(3,[]),(115,[]),(5,[]),(3,[]),(4079453054911,[]),(11,[]),(3,[]),(5,[]),(65,[]),(3,[]),(19,[]),(797697251417,[]),(3,[]),(7,[]),(407867888051,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(527450411029,[]),(815891565803,[]),(3,[]),(13,[]),(19,[]),(3,[]),(1774642837921,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1167 : safe 18693302095 18652999680 1 1167 48 :=
  scan_sound 18693302095 18652999680 1 1167 [(3,[]),(7,[]),(589065211337,[]),(3,[]),(5,[]),(11,[]),(3,[]),(504366980263,[]),(7,[]),(3,[]),(4004992295833,[]),(29,[]),(3,[]),(2212755452659,[]),(5,[]),(3,[]),(11,[]),(3254058482651,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(3544746530375,[]),(3,[]),(4298558464555,[]),(23,[]),(3,[]),(670562352445,[]),(5,[]),(3,[]),(2747087495191,[]),(3536081402789,[]),(3,[]),(5,[]),(1349892081215,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(4265351098571,[]),(3,[]),(7,[]),(5,[]),(3,[]),(605412048001,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1263 : safe 18693302095 18652999680 1 1263 48 :=
  scan_sound 18693302095 18652999680 1 1263 [(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(355,[]),(3618285230741,[]),(3,[]),(2254835060857,[]),(5,[]),(3,[]),(1433268111571,[]),(95,[]),(3,[]),(5,[]),(2930842127291,[]),(3,[]),(155,[]),(2430547393997,[]),(3,[]),(179245744369,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(419201752861,[]),(1802673313139,[]),(3,[]),(5,[]),(1206965728133,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1359 : safe 18693302095 18652999680 1 1359 16 :=
  scan_sound 18693302095 18652999680 1 1359 [(3,[]),(3951689357563,[]),(29,[]),(3,[]),(95,[]),(37,[]),(3,[]),(3386661969511,[]),(5,[]),(3,[]),(7,[]),(4883741593487,[]),(3,[]),(5,[]),(19,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_111 : safe 18693302095 18652999680 2 111 48 :=
  scan_sound 18693302095 18652999680 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8517653313899,[]),(3,[]),(57027665596115,[]),(7,[]),(3,[]),(49856097107195,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(1219600707515,[]),(3,[]),(5,[]),(23742977925395,[]),(3,[]),(7,[]),(95,[]),(3,[]),(74404734189851,[]),(13,[]),(3,[]),(62793364137011,[]),(5,[]),(3,[]),(31107557674355,[]),(91721670124163,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(125092849266155,[]),(3,[]),(95,[]),(102216248646107,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_207 : safe 18693302095 18652999680 2 207 48 :=
  scan_sound 18693302095 18652999680 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(67254722563499,[]),(3,[]),(111662058319379,[]),(144256608262883,[]),(3,[]),(183583089198779,[]),(5,[]),(3,[]),(95,[]),(58400770635467,[]),(3,[]),(5,[]),(13,[]),(3,[]),(121438742970659,[]),(11,[]),(3,[]),(87643001579627,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(36894485095115,[]),(3,[]),(5,[]),(95,[]),(3,[]),(186996328595099,[]),(136077689562851,[]),(3,[]),(7,[]),(17,[]),(3,[]),(107450895611747,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_303 : safe 18693302095 18652999680 2 303 32 :=
  scan_sound 18693302095 18652999680 2 303 [(3,[]),(5,[]),(67006763625587,[]),(3,[]),(95,[]),(131110184811995,[]),(3,[]),(183504928455251,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(21363491458691,[]),(3,[]),(5,[]),(129919354035851,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(48836454456731,[]),(19,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_3_111 : safe 18693302095 18652999680 3 111 1 :=
  scan_sound 18693302095 18652999680 3 111 [(3,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 18693302095 18652999680 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=640) (join (join (join z_2_1_2_1_1_1_111 (join z_2_1_2_1_1_1_207 z_2_1_2_1_1_1_303)) (join (join z_2_1_2_1_1_1_399 z_2_1_2_1_1_1_495) (join z_2_1_2_1_1_1_591 z_2_1_2_1_1_1_687))) (join (join z_2_1_2_1_1_1_783 (join z_2_1_2_1_1_1_879 z_2_1_2_1_1_1_975)) (join (join z_2_1_2_1_1_1_1071 z_2_1_2_1_1_1_1167) (join z_2_1_2_1_1_1_1263 z_2_1_2_1_1_1_1359)))) (by decide)
  · exact block (n:=128) (join z_2_1_2_1_1_2_111 (join z_2_1_2_1_1_2_207 z_2_1_2_1_1_2_303)) (by decide)
  · exact block (n:=1) z_2_1_2_1_1_3_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 263285945 259069440 [71] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => wide 1206665917 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7623522776795 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_1_111 : safe 579492364945 578825896320 1 111 48 :=
  scan_sound 579492364945 578825896320 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(5423644159307,[]),(3,[]),(4798510801639,[]),(7,[]),(3,[]),(115,[]),(5505092277311,[]),(3,[]),(11,[]),(5,[]),(3,[]),(15523411230241,[]),(95,[]),(3,[]),(5,[]),(7084533974393,[]),(3,[]),(7,[]),(5595080207687,[]),(3,[]),(8289341348803,[]),(13,[]),(3,[]),(18958722835369,[]),(5,[]),(3,[]),(10108434321271,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(19277629755403,[]),(7128255865205,[]),(3,[]),(21031653591217,[]),(20261815001891,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_1_207 : safe 579492364945 578825896320 1 207 48 :=
  scan_sound 579492364945 578825896320 1 207 [(3,[]),(11,[]),(1947707952599,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(20481611543915,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(6873254750491,[]),(23416269503621,[]),(3,[]),(5,[]),(13,[]),(3,[]),(28760498167951,[]),(11,[]),(3,[]),(18172880870965,[]),(7,[]),(3,[]),(11337944787427,[]),(5,[]),(3,[]),(30043000580041,[]),(3580604148347,[]),(3,[]),(5,[]),(20973975733409,[]),(3,[]),(4145299734397,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(26994227198929,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_1_303 : safe 579492364945 578825896320 1 303 48 :=
  scan_sound 579492364945 578825896320 1 303 [(3,[]),(5,[]),(16714681849079,[]),(3,[]),(65,[]),(26619333781469,[]),(3,[]),(24367657234009,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(33310346053039,[]),(32749272608441,[]),(3,[]),(26974926478165,[]),(5,[]),(3,[]),(41143396139011,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(33319266961601,[]),(3,[]),(13,[]),(95,[]),(3,[]),(36309159049291,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(38953087401545,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_1_399 : safe 579492364945 578825896320 1 399 48 :=
  scan_sound 579492364945 578825896320 1 399 [(3,[]),(5127156048229,[]),(13,[]),(3,[]),(11,[]),(21168894251261,[]),(3,[]),(7,[]),(5,[]),(3,[]),(32731982766151,[]),(9947556096593,[]),(3,[]),(5,[]),(7,[]),(3,[]),(6828265380187,[]),(155,[]),(3,[]),(19,[]),(48075512125811,[]),(3,[]),(15188496028879,[]),(5,[]),(3,[]),(22129455073141,[]),(11,[]),(3,[]),(5,[]),(33198008303885,[]),(3,[]),(39632372329225,[]),(39292652079803,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(43973850435691,[]),(13,[]),(3,[]),(5,[]),(53229637625219,[]),(3,[]),(33989694021727,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_1_495 : safe 579492364945 578825896320 1 495 48 :=
  scan_sound 579492364945 578825896320 1 495 [(3,[]),(7,[]),(42856315745591,[]),(3,[]),(5188029150259,[]),(5,[]),(3,[]),(40972685728921,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(30034064764621,[]),(2505220440767,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(48766456220921,[]),(3,[]),(5,[]),(29954610483143,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(20856238231543,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(53470672300277,[]),(3,[]),(7,[]),(11,[]),(3,[]),(29708855411071,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_1_591 : safe 579492364945 578825896320 1 591 48 :=
  scan_sound 579492364945 578825896320 1 591 [(3,[]),(31802432183461,[]),(5,[]),(3,[]),(37228458219091,[]),(24286802636093,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(12705086772881,[]),(3,[]),(48755340168685,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(15009845274035,[]),(3,[]),(5,[]),(7,[]),(3,[]),(7573318282165,[]),(115,[]),(3,[]),(69400061936227,[]),(11,[]),(3,[]),(28794150700873,[]),(5,[]),(3,[]),(1417640346391,[]),(9166290384161,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(77723674860821,[]),(3,[]),(23470406848849,[]),(7,[]),(3,[]),(95,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_1_687 : safe 579492364945 578825896320 1 687 48 :=
  scan_sound 579492364945 578825896320 1 687 [(3,[]),(13,[]),(14135414221175,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(355,[]),(3,[]),(23,[]),(5,[]),(3,[]),(8544726085051,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(68142574757945,[]),(3,[]),(11,[]),(79028924598791,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(55453524780827,[]),(3,[]),(5,[]),(39143923206209,[]),(3,[]),(77037543421981,[]),(7,[]),(3,[]),(13,[]),(47846094820661,[]),(3,[]),(40005031394161,[]),(5,[]),(3,[]),(19,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_1_783 : safe 579492364945 578825896320 1 783 25 :=
  scan_sound 579492364945 578825896320 1 783 [(3,[]),(5,[]),(69256408161431,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2532810463021,[]),(92622706438175,[]),(3,[]),(5,[]),(19,[]),(3,[]),(43100179958785,[]),(23570240607731,[]),(3,[]),(115,[]),(49809748833881,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_2_1_2_111 : safe 579492364945 578825896320 2 111 22 :=
  scan_sound 579492364945 578825896320 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(945093114086453,[]),(3,[]),(1497545826591821,[]),(7,[]),(3,[]),(1849084765267493,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(204183806356325,[]),(3,[])] (by decide)

private lemma row_2_1_2_2_1 : certified 579492364945 578825896320 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=361) (join (join (join z_2_1_2_2_1_1_111 z_2_1_2_2_1_1_207) (join z_2_1_2_2_1_1_303 z_2_1_2_2_1_1_399)) (join (join z_2_1_2_2_1_1_495 z_2_1_2_2_1_1_591) (join z_2_1_2_2_1_1_687 z_2_1_2_2_1_1_783))) (by decide)
  · exact block (n:=22) z_2_1_2_2_1_2_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [71] := branch (takeCase row_2_1_2_2_1 (takeCase (fun _ _ _ _ => wide 4213992810835 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 71] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [71] := branch (takeCase (fun _ _ _ _ => wide 66398758093 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1839130677323 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [71] := branch (takeCase (fun _ _ _ _ => wide 2547306870163 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 71] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [71] := branch (takeCase (fun _ _ _ _ => wide 492364844219 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 71] := branch (takeCase row_2_1_4_1 (capEnd (by decide)))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [71] := branch (takeCase (fun _ _ _ _ => common 845 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 71] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 31, 71] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_111 : safe 15442293035 15421612032 1 111 48 :=
  scan_sound 15442293035 15421612032 1 111 [(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(587322176261,[]),(7,[]),(3,[]),(23,[]),(151448079757,[]),(3,[]),(11,[]),(5,[]),(3,[]),(367950425747,[]),(19,[]),(3,[]),(5,[]),(918131148571,[]),(3,[]),(7,[]),(1987689753637,[]),(3,[]),(490633577177,[]),(13,[]),(3,[]),(691837651115,[]),(5,[]),(3,[]),(220990042037,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1054890805553,[]),(2776133935183,[]),(3,[]),(59889928259,[]),(293324543737,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_207 : safe 15442293035 15421612032 1 207 48 :=
  scan_sound 15442293035 15421612032 1 207 [(3,[]),(11,[]),(1118911096021,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(766312401745,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(180223201121,[]),(3454380352639,[]),(3,[]),(5,[]),(13,[]),(3,[]),(3557234479997,[]),(11,[]),(3,[]),(3825942973583,[]),(7,[]),(3,[]),(3876222228281,[]),(5,[]),(3,[]),(171819159563,[]),(2523513535873,[]),(3,[]),(5,[]),(2507044743955,[]),(3,[]),(1063106154215,[]),(71,[]),(3,[]),(7,[]),(17,[]),(3,[]),(735029333411,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_303 : safe 15442293035 15421612032 1 303 48 :=
  scan_sound 15442293035 15421612032 1 303 [(3,[]),(5,[]),(871700378677,[]),(3,[]),(13,[]),(3347280636679,[]),(3,[]),(4287453856955,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1697078552653,[]),(3,[]),(5,[]),(169,[]),(3,[]),(11,[]),(7,[]),(3,[]),(5170331013341,[]),(694416664027,[]),(3,[]),(5401454596847,[]),(5,[]),(3,[]),(269472297881,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(1434212017267,[]),(3,[]),(13,[]),(95,[]),(3,[]),(15826308593,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1915195266187,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_399 : safe 15442293035 15421612032 1 399 48 :=
  scan_sound 15442293035 15421612032 1 399 [(3,[]),(1302455155487,[]),(13,[]),(3,[]),(11,[]),(770516930407,[]),(3,[]),(7,[]),(5,[]),(3,[]),(684036855077,[]),(681226844707,[]),(3,[]),(5,[]),(7,[]),(3,[]),(3674030922785,[]),(31,[]),(3,[]),(19,[]),(319007839465,[]),(3,[]),(5435545613885,[]),(5,[]),(3,[]),(1349306929487,[]),(11,[]),(3,[]),(5,[]),(6134327533207,[]),(3,[]),(1610840925899,[]),(3898138884673,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1026424208465,[]),(13,[]),(3,[]),(5,[]),(1291268699161,[]),(3,[]),(1540686594029,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_495 : safe 15442293035 15421612032 1 495 48 :=
  scan_sound 15442293035 15421612032 1 495 [(3,[]),(7,[]),(337639066357,[]),(3,[]),(6148073999657,[]),(5,[]),(3,[]),(9545364347,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(7301231998679,[]),(982650102541,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(2315324171419,[]),(3,[]),(5,[]),(4500208257445,[]),(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(522884431157,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(218336102863,[]),(3,[]),(7,[]),(11,[]),(3,[]),(212409737549,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_591 : safe 15442293035 15421612032 1 591 48 :=
  scan_sound 15442293035 15421612032 1 591 [(3,[]),(8958917666783,[]),(5,[]),(3,[]),(11973008777,[]),(5780334542887,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(4568295345379,[]),(3,[]),(8410528562999,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1128174034345,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1006640330255,[]),(23,[]),(3,[]),(151237884089,[]),(11,[]),(3,[]),(9406074559883,[]),(5,[]),(3,[]),(1540781700245,[]),(10075866554515,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1585127481391,[]),(3,[]),(9331898782499,[]),(7,[]),(3,[]),(19,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_687 : safe 15442293035 15421612032 1 687 48 :=
  scan_sound 15442293035 15421612032 1 687 [(3,[]),(13,[]),(1267943309749,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(355,[]),(3,[]),(23,[]),(5,[]),(3,[]),(262726159169,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(2036853080923,[]),(3,[]),(11,[]),(435499870309,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(6190515384673,[]),(3,[]),(5,[]),(6035148061171,[]),(3,[]),(7785929141447,[]),(7,[]),(3,[]),(13,[]),(2095996628623,[]),(3,[]),(6697150255235,[]),(5,[]),(3,[]),(19,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_783 : safe 15442293035 15421612032 1 783 48 :=
  scan_sound 15442293035 15421612032 1 783 [(3,[]),(5,[]),(9651559078165,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1711342401527,[]),(6317214279469,[]),(3,[]),(5,[]),(19,[]),(3,[]),(1052821821491,[]),(10779183089257,[]),(3,[]),(23,[]),(1199482394299,[]),(3,[]),(7,[]),(5,[]),(3,[]),(113098881401,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(13082355084115,[]),(3,[]),(13,[]),(297033007837,[]),(3,[]),(9099163010513,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(9821703799147,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_879 : safe 15442293035 15421612032 1 879 48 :=
  scan_sound 15442293035 15421612032 1 879 [(3,[]),(8422039047935,[]),(13,[]),(3,[]),(3370866228905,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(11958075259021,[]),(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(8150726027383,[]),(3,[]),(11034877141931,[]),(23,[]),(3,[]),(9134496844469,[]),(13,[]),(3,[]),(11856954969479,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(8707055720953,[]),(3,[]),(3311772137165,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_975 : safe 15442293035 15421612032 1 975 48 :=
  scan_sound 15442293035 15421612032 1 975 [(3,[]),(895795994975,[]),(11,[]),(3,[]),(11706886926089,[]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(5976146137699,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(1102332712831,[]),(3,[]),(169,[]),(5,[]),(3,[]),(1676567600765,[]),(14743016555899,[]),(3,[]),(5,[]),(13,[]),(3,[]),(3581778598457,[]),(15680824260823,[]),(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1526652129767,[]),(1177164232093,[]),(3,[]),(5,[]),(7,[]),(3,[]),(15586715588771,[]),(19,[]),(3,[]),(11,[]),(3076460857387,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1071 : safe 15442293035 15421612032 1 1071 48 :=
  scan_sound 15442293035 15421612032 1 1071 [(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(1018891162801,[]),(3,[]),(13,[]),(2065410301891,[]),(3,[]),(12095113392407,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(2041619113043,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(10508572771813,[]),(3,[]),(7,[]),(1082559611191,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(12348129648881,[]),(13666986366991,[]),(3,[]),(13,[]),(19,[]),(3,[]),(12831749878157,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1167 : safe 15442293035 15421612032 1 1167 48 :=
  scan_sound 15442293035 15421612032 1 1167 [(3,[]),(7,[]),(6633756558997,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2274577443611,[]),(7,[]),(3,[]),(9121500909605,[]),(29,[]),(3,[]),(12912931359095,[]),(5,[]),(3,[]),(11,[]),(8982813586495,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(14867032183867,[]),(3,[]),(11715952632911,[]),(23,[]),(3,[]),(1126812310265,[]),(5,[]),(3,[]),(3643704689099,[]),(12117115743553,[]),(3,[]),(5,[]),(17217887625427,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(972031377007,[]),(3,[]),(7,[]),(5,[]),(3,[]),(286298745581,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1263 : safe 15442293035 15421612032 1 1263 48 :=
  scan_sound 15442293035 15421612032 1 1263 [(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(71,[]),(3750490839409,[]),(3,[]),(3342716152709,[]),(5,[]),(3,[]),(3849529285079,[]),(19,[]),(3,[]),(5,[]),(10937847305887,[]),(3,[]),(31,[]),(12844806838345,[]),(3,[]),(16529148677789,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(2689709786969,[]),(11339461720567,[]),(3,[]),(5,[]),(11674137655201,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1359 : safe 15442293035 15421612032 1 1359 48 :=
  scan_sound 15442293035 15421612032 1 1359 [(3,[]),(16606425258719,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(17510651349467,[]),(5,[]),(3,[]),(7,[]),(14284556261347,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(303637659817,[]),(3,[]),(23,[]),(5,[]),(3,[]),(2165779351823,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(19003685669377,[]),(3,[]),(10767517044629,[]),(65,[]),(3,[]),(11579220546407,[]),(5,[]),(3,[]),(43307516945,[]),(11,[]),(3,[]),(5,[]),(15906077132761,[]),(3,[]),(5452906124717,[]),(8402741278123,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1455 : safe 15442293035 15421612032 1 1455 48 :=
  scan_sound 15442293035 15421612032 1 1455 [(3,[]),(31,[]),(1116413205685,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(7,[]),(3,[]),(247,[]),(11409133725901,[]),(3,[]),(31,[]),(2130285462367,[]),(3,[]),(10722503793107,[]),(5,[]),(3,[]),(2743020740957,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(611486316569,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(22879161872117,[]),(5,[]),(3,[]),(11,[]),(12071093571709,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(10835317070905,[]),(3,[]),(7,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1551 : safe 15442293035 15421612032 1 1551 48 :=
  scan_sound 15442293035 15421612032 1 1551 [(3,[]),(3840994781087,[]),(5,[]),(3,[]),(65,[]),(7,[]),(3,[]),(5,[]),(13884933037201,[]),(3,[]),(10424431062437,[]),(11,[]),(3,[]),(19,[]),(3401320534573,[]),(3,[]),(15951899707553,[]),(5,[]),(3,[]),(7,[]),(37,[]),(3,[]),(5,[]),(12271557546427,[]),(3,[]),(11347600215503,[]),(7,[]),(3,[]),(14517859990649,[]),(115,[]),(3,[]),(6888757137227,[]),(5,[]),(3,[]),(3112718087765,[]),(16018793272915,[]),(3,[]),(5,[]),(5880658300381,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(11,[]),(3,[]),(31,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1647 : safe 15442293035 15421612032 1 1647 48 :=
  scan_sound 15442293035 15421612032 1 1647 [(3,[]),(17,[]),(13,[]),(3,[]),(5,[]),(5040298889287,[]),(3,[]),(11,[]),(13,[]),(3,[]),(1761644423429,[]),(351223293955,[]),(3,[]),(7,[]),(5,[]),(3,[]),(23,[]),(41,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19,[]),(18148887690523,[]),(3,[]),(16359568204847,[]),(5207631045157,[]),(3,[]),(13,[]),(5,[]),(3,[]),(95,[]),(29,[]),(3,[]),(5,[]),(17,[]),(3,[]),(11818502033543,[]),(17907302462269,[]),(3,[]),(11,[]),(7,[]),(3,[]),(4670986935875,[]),(5,[]),(3,[]),(37,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1743 : safe 15442293035 15421612032 1 1743 48 :=
  scan_sound 15442293035 15421612032 1 1743 [(3,[]),(5,[]),(437,[]),(3,[]),(17,[]),(13662501831847,[]),(3,[]),(7,[]),(4796682891601,[]),(3,[]),(41,[]),(5,[]),(3,[]),(29,[]),(7,[]),(3,[]),(5,[]),(22084330326655,[]),(3,[]),(13,[]),(4895207584297,[]),(3,[]),(13527740131709,[]),(3228548104315,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7,[]),(5192185764823,[]),(3,[]),(5,[]),(13,[]),(3,[]),(27624501591317,[]),(7,[]),(3,[]),(23,[]),(17,[]),(3,[]),(19,[]),(5,[]),(3,[]),(31,[]),(4528353397081,[]),(3,[]),(5,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1839 : safe 15442293035 15421612032 1 1839 48 :=
  scan_sound 15442293035 15421612032 1 1839 [(3,[]),(7,[]),(19,[]),(3,[]),(17930492480105,[]),(43,[]),(3,[]),(17,[]),(5,[]),(3,[]),(11,[]),(19,[]),(3,[]),(5,[]),(18461140319821,[]),(3,[]),(13,[]),(19558943603935,[]),(3,[]),(28791788572499,[]),(4983118037641,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1859288414447,[]),(31,[]),(3,[]),(5,[]),(7,[]),(3,[]),(27216354993515,[]),(11,[]),(3,[]),(14658578250869,[]),(23,[]),(3,[]),(19797117980999,[]),(5,[]),(3,[]),(19,[]),(17,[]),(3,[]),(5,[]),(41,[]),(3,[]),(23,[]),(1451522738827,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1935 : safe 15442293035 15421612032 1 1935 48 :=
  scan_sound 15442293035 15421612032 1 1935 [(3,[]),(13,[]),(7,[]),(3,[]),(29,[]),(5,[]),(3,[]),(65,[]),(9333158422033,[]),(3,[]),(5,[]),(19,[]),(3,[]),(37,[]),(13,[]),(3,[]),(7,[]),(11,[]),(3,[]),(26116934178995,[]),(5,[]),(3,[]),(5350707530813,[]),(7,[]),(3,[]),(5,[]),(71,[]),(3,[]),(11,[]),(3940682671255,[]),(3,[]),(20446162050251,[]),(3163205230657,[]),(3,[]),(14068460282837,[]),(5,[]),(3,[]),(7,[]),(28116758598493,[]),(3,[]),(5,[]),(26695422480751,[]),(3,[]),(43,[]),(7,[]),(3,[]),(169,[]),(3759354644971,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2031 : safe 15442293035 15421612032 1 2031 48 :=
  scan_sound 15442293035 15421612032 1 2031 [(3,[]),(19,[]),(5,[]),(3,[]),(1610874360617,[]),(13,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(13,[]),(3,[]),(11,[]),(29,[]),(3,[]),(20945233163393,[]),(5,[]),(3,[]),(115,[]),(19,[]),(3,[]),(5,[]),(31,[]),(3,[]),(16904673488303,[]),(29912189960101,[]),(3,[]),(21591092218457,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(5009011962677,[]),(11,[]),(3,[]),(5,[]),(7,[]),(3,[]),(24648462964913,[]),(27224925974479,[]),(3,[]),(29,[]),(13,[]),(3,[]),(11,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2127 : safe 15442293035 15421612032 1 2127 48 :=
  scan_sound 15442293035 15421612032 1 2127 [(3,[]),(355,[]),(13,[]),(3,[]),(5,[]),(23499340203559,[]),(3,[]),(22188905317595,[]),(7083500108497,[]),(3,[]),(19,[]),(7,[]),(3,[]),(28445439526199,[]),(5,[]),(3,[]),(17,[]),(23,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(41,[]),(3,[]),(7,[]),(6023339473669,[]),(3,[]),(37,[]),(5,[]),(3,[]),(11,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(31,[]),(19,[]),(3,[]),(23,[]),(47,[]),(3,[]),(30847565883683,[]),(5,[]),(3,[]),(7,[]),(5973719044267,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2223 : safe 15442293035 15421612032 1 2223 9 :=
  scan_sound 15442293035 15421612032 1 2223 [(3,[]),(5,[]),(17,[]),(3,[]),(23,[]),(7,[]),(3,[]),(4380558538811,[]),(4778929934641,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_111 : safe 15442293035 15421612032 2 111 48 :=
  scan_sound 15442293035 15421612032 2 111 [(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(9948009191383,[]),(7,[]),(3,[]),(169406289895135,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(317243021355679,[]),(3,[]),(5,[]),(210255462452503,[]),(3,[]),(7,[]),(19,[]),(3,[]),(128581505519743,[]),(13,[]),(3,[]),(163058753348023,[]),(5,[]),(3,[]),(284081457508855,[]),(176883877185991,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5239,[]),(377128172270863,[]),(3,[]),(19,[]),(435692392147519,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_207 : safe 15442293035 15421612032 2 207 48 :=
  scan_sound 15442293035 15421612032 2 207 [(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(507154282039759,[]),(3,[]),(648984185607703,[]),(320047633214119,[]),(3,[]),(303810379920799,[]),(5,[]),(3,[]),(19,[]),(674978106391663,[]),(3,[]),(5,[]),(13,[]),(3,[]),(703998473372647,[]),(11,[]),(3,[]),(150048690077071,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(119069961189487,[]),(3,[]),(5,[]),(19,[]),(3,[]),(363751590096895,[]),(213438486230695,[]),(3,[]),(7,[]),(17,[]),(3,[]),(681534230375719,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_303 : safe 15442293035 15421612032 2 303 41 :=
  scan_sound 15442293035 15421612032 2 303 [(3,[]),(5,[]),(1006258453275895,[]),(3,[]),(19,[]),(314628627172927,[]),(3,[]),(570898543070551,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(581678840886727,[]),(3,[]),(5,[]),(368588876376367,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(370376924463871,[]),(19,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(13,[]),(3,[]),(13,[]),(140885627608807,[]),(3,[]),(2181472304900239,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_111 : safe 15442293035 15421612032 3 111 3 :=
  scan_sound 15442293035 15421612032 3 111 [(3,[]),(95,[]),(5,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 15442293035 15421612032 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=1065) (join (join (join (join z_2_2_1_1_1_1_111 z_2_2_1_1_1_1_207) (join z_2_2_1_1_1_1_303 (join z_2_2_1_1_1_1_399 z_2_2_1_1_1_1_495))) (join (join z_2_2_1_1_1_1_591 (join z_2_2_1_1_1_1_687 z_2_2_1_1_1_1_783)) (join z_2_2_1_1_1_1_879 (join z_2_2_1_1_1_1_975 z_2_2_1_1_1_1_1071)))) (join (join (join z_2_2_1_1_1_1_1167 (join z_2_2_1_1_1_1_1263 z_2_2_1_1_1_1_1359)) (join z_2_2_1_1_1_1_1455 (join z_2_2_1_1_1_1_1551 z_2_2_1_1_1_1_1647))) (join (join z_2_2_1_1_1_1_1743 (join z_2_2_1_1_1_1_1839 z_2_2_1_1_1_1_1935)) (join z_2_2_1_1_1_1_2031 (join z_2_2_1_1_1_1_2127 z_2_2_1_1_1_1_2223))))) (by decide)
  · exact block (n:=137) (join z_2_2_1_1_1_2_111 (join z_2_2_1_1_1_2_207 z_2_2_1_1_1_2_303)) (by decide)
  · exact block (n:=3) z_2_2_1_1_1_3_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 217497085 214189056 [71] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 658539801209 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6766942942015 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [71] := branch (takeCase (fun _ _ _ _ => wide 35423443345 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23513947987559 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [71] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 71] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 71] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 71] := branch (takeCase row_2_2_3_1 (capEnd (by decide)))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 71] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 31, 71] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [71] := branch (takeCase (fun _ _ _ _ => wide 4960173589 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1256887630019 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [71] := branch (takeCase (fun _ _ _ _ => wide 477904206667 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 71] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (capEnd (by decide))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 71] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 71] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 71] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [71] := branch (takeCase (fun _ _ _ _ => wide 4192513064503 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [71] := branch (takeCase (fun _ _ _ _ => wide 147221674569193 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 71] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 71] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 71] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [71] := branch (takeCase (fun _ _ _ _ => wide 8198553114061 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 71] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 71] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 31, 71] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_111 : safe 10565779445 10528358400 1 111 48 :=
  scan_sound 10565779445 10528358400 1 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(88190652847,[]),(3,[]),(84919150619,[]),(7,[]),(3,[]),(115,[]),(37069955731,[]),(3,[]),(11,[]),(5,[]),(3,[]),(167847032141,[]),(95,[]),(3,[]),(5,[]),(68307841477,[]),(3,[]),(7,[]),(136042783483,[]),(3,[]),(32266820807,[]),(13,[]),(3,[]),(123967695413,[]),(5,[]),(3,[]),(30668331371,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(141191007599,[]),(151379998993,[]),(3,[]),(55763626397,[]),(204504833191,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_207 : safe 10565779445 10528358400 1 207 48 :=
  scan_sound 10565779445 10528358400 1 207 [(3,[]),(11,[]),(175509919819,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(106124615503,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(212215309631,[]),(274131096289,[]),(3,[]),(5,[]),(13,[]),(3,[]),(70796448419,[]),(11,[]),(3,[]),(271140615377,[]),(7,[]),(3,[]),(294882657383,[]),(5,[]),(3,[]),(198646005461,[]),(435921193759,[]),(3,[]),(5,[]),(474004703437,[]),(3,[]),(126363298169,[]),(355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(421041406013,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_303 : safe 10565779445 10528358400 1 303 48 :=
  scan_sound 10565779445 10528358400 1 303 [(3,[]),(5,[]),(370921055467,[]),(3,[]),(65,[]),(457886507353,[]),(3,[]),(534356162597,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(578767519699,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(335275536707,[]),(419789294341,[]),(3,[]),(312433175153,[]),(5,[]),(3,[]),(245448991751,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(466618362733,[]),(3,[]),(13,[]),(95,[]),(3,[]),(717484638383,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(585477868117,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_399 : safe 10565779445 10528358400 1 399 48 :=
  scan_sound 10565779445 10528358400 1 399 [(3,[]),(813225467969,[]),(13,[]),(3,[]),(11,[]),(306671614201,[]),(3,[]),(7,[]),(5,[]),(3,[]),(368301922811,[]),(722785903549,[]),(3,[]),(5,[]),(7,[]),(3,[]),(360627146879,[]),(155,[]),(3,[]),(19,[]),(618592949431,[]),(3,[]),(364433631203,[]),(5,[]),(3,[]),(100017383441,[]),(11,[]),(3,[]),(5,[]),(187082565577,[]),(3,[]),(662026231829,[]),(175835268703,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(866565525071,[]),(13,[]),(3,[]),(5,[]),(1024865727367,[]),(3,[]),(113384926259,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_495 : safe 10565779445 10528358400 1 495 48 :=
  scan_sound 10565779445 10528358400 1 495 [(3,[]),(7,[]),(166373672491,[]),(3,[]),(406662841463,[]),(5,[]),(3,[]),(163311878501,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(17957091209,[]),(684923338003,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(126352245829,[]),(3,[]),(5,[]),(1109804725627,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(387918838763,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1113236389777,[]),(3,[]),(7,[]),(11,[]),(3,[]),(1142454478547,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_591 : safe 10565779445 10528358400 1 591 48 :=
  scan_sound 10565779445 10528358400 1 591 [(3,[]),(224525921153,[]),(5,[]),(3,[]),(1213932269591,[]),(841501622329,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(430172129533,[]),(3,[]),(418059676457,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1167987278839,[]),(3,[]),(5,[]),(7,[]),(3,[]),(578652601169,[]),(115,[]),(3,[]),(912979759847,[]),(11,[]),(3,[]),(1347091587413,[]),(5,[]),(3,[]),(91534631051,[]),(771615802189,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(328081384753,[]),(3,[]),(233412520637,[]),(7,[]),(3,[]),(95,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_687 : safe 10565779445 10528358400 1 687 48 :=
  scan_sound 10565779445 10528358400 1 687 [(3,[]),(13,[]),(33590396779,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(355,[]),(3,[]),(23,[]),(5,[]),(3,[]),(721396290911,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(1469865319813,[]),(3,[]),(11,[]),(1372667334331,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(427860902719,[]),(3,[]),(5,[]),(23368418797,[]),(3,[]),(1140275361689,[]),(7,[]),(3,[]),(13,[]),(625423012561,[]),(3,[]),(586322151773,[]),(5,[]),(3,[]),(19,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_783 : safe 10565779445 10528358400 1 783 32 :=
  scan_sound 10565779445 10528358400 1 783 [(3,[]),(5,[]),(311947283467,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1086456490601,[]),(426262383859,[]),(3,[]),(5,[]),(19,[]),(3,[]),(225712279469,[]),(1497189028663,[]),(3,[]),(115,[]),(599181878821,[]),(3,[]),(7,[]),(5,[]),(3,[]),(807953173031,[]),(29,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_111 : safe 10565779445 10528358400 2 111 48 :=
  scan_sound 10565779445 10528358400 2 111 [(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(32661950224081,[]),(3,[]),(2685042079369,[]),(7,[]),(3,[]),(22083776484481,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(15314962292929,[]),(3,[]),(5,[]),(40435017992521,[]),(3,[]),(7,[]),(95,[]),(3,[]),(21083539826401,[]),(13,[]),(3,[]),(40538438326441,[]),(5,[]),(3,[]),(19555003101289,[]),(54820506344089,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(69360922147921,[]),(3,[]),(95,[]),(20881608729889,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_207 : safe 10565779445 10528358400 2 207 48 :=
  scan_sound 10565779445 10528358400 2 207 [(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(44229514657681,[]),(3,[]),(43117808836681,[]),(46524547990969,[]),(3,[]),(63133174142401,[]),(5,[]),(3,[]),(95,[]),(120075238945009,[]),(3,[]),(5,[]),(13,[]),(3,[]),(56106138866809,[]),(11,[]),(3,[]),(22266968122321,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(92933571130609,[]),(3,[]),(5,[]),(95,[]),(3,[]),(117239370569569,[]),(23867312773561,[]),(3,[]),(7,[]),(17,[]),(3,[]),(179722764292921,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_303 : safe 10565779445 10528358400 2 303 48 :=
  scan_sound 10565779445 10528358400 2 303 [(3,[]),(5,[]),(71105090534761,[]),(3,[]),(95,[]),(201670560203041,[]),(3,[]),(78058901631241,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(220880600690329,[]),(3,[]),(5,[]),(134656379968561,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(113501425615969,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(37447526562169,[]),(3,[]),(307659368855761,[]),(5,[]),(3,[]),(302336045046649,[]),(17,[]),(3,[]),(5,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_399 : safe 10565779445 10528358400 2 399 12 :=
  scan_sound 10565779445 10528358400 2 399 [(3,[]),(21353449561009,[]),(13,[]),(3,[]),(11,[]),(51779968077409,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(260557350456889,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_111 : safe 10565779445 10528358400 3 111 8 :=
  scan_sound 10565779445 10528358400 3 111 [(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 10565779445 10528358400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=368) (join (join (join z_3_1_1_1_1_1_111 z_3_1_1_1_1_1_207) (join z_3_1_1_1_1_1_303 z_3_1_1_1_1_1_399)) (join (join z_3_1_1_1_1_1_495 z_3_1_1_1_1_1_591) (join z_3_1_1_1_1_1_687 z_3_1_1_1_1_1_783))) (by decide)
  · exact block (n:=156) (join (join z_3_1_1_1_1_2_111 z_3_1_1_1_1_2_207) (join z_3_1_1_1_1_2_303 z_3_1_1_1_1_2_399)) (by decide)
  · exact block (n:=8) z_3_1_1_1_1_3_111 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 148813795 146227200 [71] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 22289542439 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6326537583649 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [71] := branch (takeCase (fun _ _ _ _ => wide 25393736719 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2802633939449 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 71] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [71] := branch (takeCase (fun _ _ _ _ => wide 4297765463 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1814585601393 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [71] := branch (takeCase (fun _ _ _ _ => wide 1459193033 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 71] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [71] := branch (takeCase (fun _ _ _ _ => wide 276750813121 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [71] := branch (takeCase (fun _ _ _ _ => wide 9733479644191 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 71] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [71] := branch (takeCase (fun _ _ _ _ => wide 23423004820967 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 71] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 31, 71] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [71] := branch (takeCase (fun _ _ _ _ => wide 26605602571 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2428312537373 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 71] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 71] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 71] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 71] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [71] := branch (takeCase (fun _ _ _ _ => wide 545439362089 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 71] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 71] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 71] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [71] := branch (takeCase (fun _ _ _ _ => wide 14260083327571 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 71] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 71] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 71] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [71] := branch (takeCase (fun _ _ _ _ => wide 9722783701 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1152960655619 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [71] := branch (takeCase (fun _ _ _ _ => wide 611744464267 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [71] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 71] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [71] := branch (takeCase (fun _ _ _ _ => wide 103424683763 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5910236257781 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [71] := branch (takeCase (fun _ _ _ _ => wide 134320049069 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 71] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [71] := branch (takeCase (fun _ _ _ _ => wide 4451731309957 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 71] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 71] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [71] := branch (takeCase (fun _ _ _ _ => wide 572497134967 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 44900068965713 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 71] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [71] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 71] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 71] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [71] := branch (takeCase (fun _ _ _ _ => wide 8415408716173 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 71] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 71] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 71] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [71] := branch (takeCase (fun _ _ _ _ => wide 144707996905 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 17047084732751 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [71] := branch (takeCase (fun _ _ _ _ => wide 10480976366071 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 71] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [71] := branch (takeCase (fun _ _ _ _ => wide 4826666146559 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 71] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 71] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [71] := branch (takeCase (fun _ _ _ _ => wide 12870476248723 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 71] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 71] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 71] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [71] := branch (takeCase (fun _ _ _ _ => wide 1741356903757 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 71] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 71] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 71] := branch (takeCase row_6_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 31, 71] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (capEnd (by decide))))))))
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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 71, 93, 95, 115, 155, 195, 213, 247, 285, 299, 345, 355, 403, 437, 465, 589, 713, 741, 897, 923, 1065, 1209, 1235, 1311, 1349, 1495, 1633, 1767, 2015, 2139, 2185, 2201, 2769, 2945, 3565, 3705, 4047, 4485, 4615, 4899, 5681, 6045, 6555, 6603, 6745, 7657, 8165, 8835, 9269, 10695, 11005, 13547, 13845, 17043, 17537, 20235, 21229, 22971, 24495, 27807, 28405, 28613, 31027, 33015, 38285, 40641, 41819, 46345, 50623, 52611, 63687, 67735, 85215, 85839, 87685, 93081, 106145, 114855, 125457, 139035, 143065, 151869, 155135, 176111, 203205, 209095, 253115, 263055, 318435, 403351, 429195, 465405, 528333, 543647, 627285, 658099, 759345, 880555, 961837, 1210053, 1630941, 1974297, 2016755, 2641665, 2718235, 2885511, 3290495, 4809185, 6050265, 8154705, 9871485, 12503881, 14427555, 37511643, 62519405]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 187558215 31 31 184030905 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 111 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*31^g*71^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*31^g*71^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 71 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 187558215 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 71))
  have ml : 111^3 ≤ m := by
    change 111*(111*111) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 111 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 111 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 111^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 111) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 187558215*111^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 111 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 111) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=71) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*31^g*71^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (71^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 13),
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 31),
        sigSum (by norm_num : Nat.Prime 71)]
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
    have lim : 3*N*111^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*71^(h-1)*m
  have en : 3*N*m = 187558215*M := by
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
  have pq : 111*111 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 71) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (37511643*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 187558215*M = 37511643*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (37511643*M) := (show Odd 37511643 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 71 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (71, 1, false)] 111 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*71^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := caseJ
