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
    129 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 129 n)
    (cap : 10^21 ≤ 3*(N*(129+2*n)^a)*(129+2*n)^2 ∨
      D*(129+2*n)^3 ≤ N*(128+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 129+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (128+2*n) (by omega)
      rw [show 128+2*n+1 = 129+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (128+2*n)^3*z) eq
      have pos : 0 < (128+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-64) (by omega)
  rw [show 129+2*(k-64)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 129 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*129^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*129^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*129^3) :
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
private lemma z_1_1_1_1_1_1_129 : safe 58997185 58490880 1 129 48 :=
  scan_sound 58997185 58490880 1 129 [(3,[]),(1206449815,[(202,302),(405,305),(43,0),(303,303),(5,0),(303,303),(19,0),(504,304),(202,302),(5,0),(29,0),(303,303),(202,302),(23,0),(5,0),(37,0),(202,302),(13,0),(202,302),(5,0),(202,302),(303,303),(31,0),(59,0),(5,0),(19,0),(202,302),(303,303)]),(7,[]),(3,[]),(115,[]),(1087191407,[(202,502),(403,507),(127,0),(11,0),(202,502),(31,0),(37,0),(903,504),(202,502),(13,0),(103,0),(304,503),(202,502),(403,505),(11,0),(504,504),(19,0),(29,0),(61,0),(83,0),(23,0),(405,519),(13,0),(67,0),(202,502)]),(3,[]),(11,[]),(5,[]),(3,[]),(1658017777,[(11,0),(29,0),(202,302),(303,303),(202,302),(404,304),(202,302),(303,303),(202,302),(19,0),(202,302),(11,0),(13,0),(23,0),(107,0),(303,303),(202,302),(404,304),(202,302),(43,0),(202,302),(303,303)]),(95,[]),(3,[]),(5,[]),(458704073,[(5,0),(37,0),(304,403),(41,0),(903,405),(5,0),(11,0),(202,402),(307,403),(202,402),(5,0),(31,0),(707,409),(202,402),(19,0),(5,0),(29,0),(11,0),(61,0)]),(3,[]),(7,[]),(426460919,[(5,0),(13,0),(202,502),(304,503),(202,1302),(5,0),(202,1102),(904,504),(59,0),(305,1703),(5,0),(11,0),(202,502),(405,508),(13,0),(5,0),(151,0),(403,509)]),(3,[]),(100745779,[(13,0),(303,303),(5,0),(31,0),(11,0),(303,303),(202,302),(5,0),(202,302),(109,0),(131,0),(303,303),(5,0),(13,0),(53,0),(11,0),(202,302)]),(13,[]),(3,[]),(1221493753,[(404,304),(5,0),(37,0),(11,0),(107,0),(59,0),(5,0),(202,302),(67,0),(202,302),(113,0),(5,0),(41,0),(19,0),(11,0),(202,302)]),(5,[]),(3,[]),(1885969447,[(23,0),(202,302),(13,0),(101,0),(11,0),(202,302),(19,0),(29,0),(303,303),(202,302),(303,303),(202,302),(411,305),(202,302),(41,0)]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(141004027,[(5,0),(504,304),(202,302),(11,0),(13,0),(5,0),(202,302),(19,0),(202,302),(303,303),(5,0),(303,303),(202,302)]),(822643589,[(5,0),(202,402),(67,0),(202,402),(403,404),(5,0),(103,0),(202,402),(41,0),(13,0),(5,0),(11,0),(37,0)]),(3,[]),(547511425,[(19,0),(202,302),(29,0),(151,0),(5,0),(13,0),(303,303),(89,0),(705,305),(5,0),(23,0),(202,302)]),(1112103827,[(1304,504),(202,502),(305,503),(202,502),(127,0),(137,0),(13,0),(61,0),(304,503),(11,0),(403,507),(202,502)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1266630791,[(13,0),(29,0),(5,0),(23,0),(202,1702),(504,1304),(41,0),(5,0),(11,0),(503,1104),(202,1702)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(228204635,[(37,0),(703,504),(31,0),(23,0),(5,0),(41,0),(67,0),(43,0),(13,0)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_225 : safe 58997185 58490880 1 225 48 :=
  scan_sound 58997185 58490880 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1879452427,[(37,0),(303,303),(202,302),(13,0),(11,0),(704,304),(19,0),(303,303),(107,0)]),(1686295445,[(29,0),(202,402),(307,403),(202,402),(5,0),(13,0),(505,405),(202,402)]),(3,[]),(5,[]),(13,[]),(3,[]),(2012748991,[(13,0),(202,302),(5,0),(97,0),(303,303),(61,0),(151,0),(5,0)]),(11,[]),(3,[]),(2380065349,[(811,305),(202,302),(5,0),(47,0),(303,303),(89,0),(404,304),(5,0)]),(7,[]),(3,[]),(295622227,[(303,303),(202,302),(5,0),(23,0),(303,303),(202,302),(59,0)]),(5,[]),(3,[]),(2002528537,[(303,303),(19,0),(11,0),(13,0),(404,304),(202,302),(303,303)]),(1917215339,[(107,0),(5,0),(73,0),(37,0),(202,702),(23,0),(5,0)]),(3,[]),(5,[]),(2772181361,[(149,0),(5,0),(227,0),(53,0),(41,0),(703,405),(5,0)]),(3,[]),(3092990221,[(523,305),(31,0),(5,0),(202,302),(303,303),(202,302),(404,304)]),(590870303,[(202,702),(5,0),(89,0),(193,0),(61,0),(403,707)]),(3,[]),(7,[]),(17,[]),(3,[]),(466578337,[(202,302),(37,0),(5,0),(11,0),(202,302)]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(2365783463,[(5,0),(305,503),(202,702),(703,704),(202,502)]),(3,[]),(65,[]),(2770270829,[(5,0),(31,0),(29,0),(403,404),(202,402)]),(3,[]),(2368648873,[(5,0),(705,307),(13,0),(313,0),(19,0)]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_321 : safe 58997185 58490880 1 321 14 :=
  scan_sound 58997185 58490880 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(336250799,[(61,0),(5,0),(407,511),(59,0)]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(3805926367,[(37,0),(47,0),(202,302),(5,0)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_129 : safe 58997185 58490880 2 129 48 :=
  scan_sound 58997185 58490880 2 129 [(3,[]),(97666297181,[]),(7,[]),(3,[]),(130019592629,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(98435486453,[]),(3,[]),(5,[]),(112589147933,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(322347415445,[]),(13,[]),(3,[]),(3567836669,[]),(5,[]),(3,[]),(214923217085,[]),(258658882733,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(200427354053,[]),(3,[]),(95,[]),(437662980821,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(354464621573,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_225 : safe 58997185 58490880 2 225 48 :=
  scan_sound 58997185 58490880 2 225 [(3,[]),(151516500509,[]),(215267271245,[]),(3,[]),(215180938229,[]),(5,[]),(3,[]),(95,[]),(43729730789,[]),(3,[]),(5,[]),(13,[]),(3,[]),(556812906509,[]),(11,[]),(3,[]),(589515990341,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(147569938661,[]),(3,[]),(5,[]),(95,[]),(3,[]),(271724249621,[]),(17273390669,[]),(3,[]),(7,[]),(17,[]),(3,[]),(156502306253,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1053141563837,[]),(3,[]),(95,[]),(735895693013,[]),(3,[]),(239458912733,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_321 : safe 58997185 58490880 2 321 14 :=
  scan_sound 58997185 58490880 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(185536985261,[]),(3,[]),(5,[]),(1303040815397,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_129 : safe 58997185 58490880 3 129 48 :=
  scan_sound 58997185 58490880 3 129 [(3,[]),(21432789480607,[]),(7,[]),(3,[]),(115,[]),(24248383113767,[]),(3,[]),(11,[]),(5,[]),(3,[]),(29678975446777,[]),(1235,[]),(3,[]),(5,[]),(27892334968961,[]),(3,[]),(7,[]),(36085647218879,[]),(3,[]),(53325561409891,[]),(13,[]),(3,[]),(58846277889169,[]),(5,[]),(3,[]),(17129527060687,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(11152754120059,[]),(33780574761989,[]),(3,[]),(66897186970921,[]),(87491921585027,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(62043119895791,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(101705566765979,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_225 : safe 58997185 58490880 3 225 48 :=
  scan_sound 58997185 58490880 3 225 [(3,[]),(95,[]),(1495,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(78212603001653,[]),(3,[]),(5,[]),(13,[]),(3,[]),(47186372662423,[]),(11,[]),(3,[]),(114717678395461,[]),(7,[]),(3,[]),(63501027030979,[]),(5,[]),(3,[]),(167215297499377,[]),(139737197029067,[]),(3,[]),(5,[]),(55991456608121,[]),(3,[]),(65,[]),(99583963329719,[]),(3,[]),(7,[]),(17,[]),(3,[]),(70153717022089,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(65,[]),(193448661057149,[]),(3,[]),(65,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_321 : safe 58997185 58490880 3 321 14 :=
  scan_sound 58997185 58490880 3 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(172302008445671,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(142098990081271,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_129 : safe 58997185 58490880 4 129 3 :=
  scan_sound 58997185 58490880 4 129 [(3,[]),(2971461281892533,[]),(7,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 58997185 58490880 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=110) (join z_1_1_1_1_1_1_129 (join z_1_1_1_1_1_1_225 z_1_1_1_1_1_1_321)) (by decide)
  · exact block (n:=110) (join z_1_1_1_1_1_2_129 (join z_1_1_1_1_1_2_225 z_1_1_1_1_1_2_321)) (by decide)
  · exact block (n:=110) (join z_1_1_1_1_1_3_129 (join z_1_1_1_1_1_3_225 z_1_1_1_1_1_3_321)) (by decide)
  · exact block (n:=3) z_1_1_1_1_1_4_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 880555 860160 [67] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 27782655197 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 260980644959 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_129 : safe 1828912735 1815045120 1 129 48 :=
  scan_sound 1828912735 1815045120 1 129 [(3,[]),(46086617737,[]),(7,[]),(3,[]),(115,[]),(4375424177,[]),(3,[]),(11,[]),(5,[]),(3,[]),(48471197167,[]),(95,[]),(3,[]),(5,[]),(19110913559,[]),(3,[]),(7,[]),(4345855529,[]),(3,[]),(33282485101,[]),(13,[]),(3,[]),(25581426919,[]),(5,[]),(3,[]),(41320964857,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(41416091557,[]),(32951807963,[]),(3,[]),(32470689631,[]),(68762658317,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(35591049881,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(80167036997,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_225 : safe 1828912735 1815045120 1 225 48 :=
  scan_sound 1828912735 1815045120 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(75966695317,[]),(64849673675,[]),(3,[]),(5,[]),(13,[]),(3,[]),(15826898785,[]),(11,[]),(3,[]),(44356872475,[]),(7,[]),(3,[]),(26599584589,[]),(5,[]),(3,[]),(24581238727,[]),(8786420789,[]),(3,[]),(5,[]),(9783415919,[]),(3,[]),(87307411795,[]),(32749566209,[]),(3,[]),(7,[]),(17,[]),(3,[]),(82921415743,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(77832204665,[]),(3,[]),(65,[]),(78826767347,[]),(3,[]),(88509382711,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_321 : safe 1828912735 1815045120 1 321 37 :=
  scan_sound 1828912735 1815045120 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(40422044737,[]),(37856324567,[]),(3,[]),(128288619259,[(202,302)]),(5,[]),(3,[]),(81030284077,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(15714880847,[]),(3,[]),(13,[]),(95,[]),(3,[]),(61781099365,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_129 : safe 1828912735 1815045120 2 129 48 :=
  scan_sound 1828912735 1815045120 2 129 [(3,[]),(4155328155395,[]),(7,[]),(3,[]),(2639371450283,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(6218653736555,[]),(3,[]),(5,[]),(7502524023107,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(8666757162443,[]),(13,[]),(3,[]),(3978844278371,[]),(5,[]),(3,[]),(1440547223459,[]),(3847311681971,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(10148362608539,[]),(3,[]),(95,[]),(12775851638411,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(7004302809947,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_225 : safe 1828912735 1815045120 2 225 48 :=
  scan_sound 1828912735 1815045120 2 225 [(3,[]),(16868116742723,[]),(19107116452883,[]),(3,[]),(3448724170091,[]),(5,[]),(3,[]),(95,[]),(2353600856699,[]),(3,[]),(5,[]),(13,[]),(3,[]),(13916540425811,[]),(11,[]),(3,[]),(9441229366811,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(12249181210235,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13517526583115,[]),(2125524579347,[]),(3,[]),(7,[]),(17,[]),(3,[]),(25565682904211,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(23446991013539,[]),(3,[]),(95,[]),(10101277157003,[]),(3,[]),(18255315943043,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_321 : safe 1828912735 1815045120 2 321 37 :=
  scan_sound 1828912735 1815045120 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(20803307656763,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13480705358411,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(24259861846355,[]),(3,[]),(48034089733403,[]),(5,[]),(3,[]),(52783076859731,[]),(17,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_129 : safe 1828912735 1815045120 3 129 25 :=
  scan_sound 1828912735 1815045120 3 129 [(3,[]),(463922151701377,[]),(7,[]),(3,[]),(115,[]),(137376719295737,[]),(3,[]),(11,[]),(5,[]),(3,[]),(607876401147367,[]),(1235,[]),(3,[]),(5,[]),(578815709780831,[]),(3,[]),(7,[]),(1218079091790689,[]),(3,[]),(99961916167741,[]),(13,[]),(3,[]),(1526299233066319,[]),(5,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 1828912735 1815045120 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=133) (join z_1_1_1_2_1_1_129 (join z_1_1_1_2_1_1_225 z_1_1_1_2_1_1_321)) (by decide)
  · exact block (n:=133) (join z_1_1_1_2_1_2_129 (join z_1_1_1_2_1_2_225 z_1_1_1_2_1_2_321)) (by decide)
  · exact block (n:=25) z_1_1_1_2_1_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 27297205 26691840 [67] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 238422725507 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 2015 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [67] := branch (takeCase (fun _ _ _ _ => wide 346940424923 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [67] := branch (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 67] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_129 : safe 1356935255 1347727360 1 129 48 :=
  scan_sound 1356935255 1347727360 1 129 [(3,[]),(30896475521,[]),(7,[]),(3,[]),(115,[]),(19228463209,[]),(3,[]),(11,[]),(5,[]),(3,[]),(28249433399,[]),(95,[]),(3,[]),(5,[]),(13215952415,[]),(3,[]),(7,[]),(41579109409,[]),(3,[]),(31053882437,[]),(13,[]),(3,[]),(9120593519,[]),(5,[]),(3,[]),(35260448369,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(7134897341,[]),(23499044547,[]),(3,[]),(26324864807,[]),(17900786149,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(10577156369,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(52835493981,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_225 : safe 1356935255 1347727360 1 225 48 :=
  scan_sound 1356935255 1347727360 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(64167375149,[(29,0)]),(25603230003,[]),(3,[]),(5,[]),(13,[]),(3,[]),(2800470425,[]),(11,[]),(3,[]),(25194415619,[]),(7,[]),(3,[]),(8354669861,[]),(5,[]),(3,[]),(18322869839,[]),(59311730893,[]),(3,[]),(5,[]),(28700063671,[]),(3,[]),(56717537915,[]),(8530009657,[]),(3,[]),(7,[]),(17,[]),(3,[]),(8387915015,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(25546053873,[]),(3,[]),(65,[]),(83539970075,[]),(3,[]),(62561580863,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_321 : safe 1356935255 1347727360 1 321 48 :=
  scan_sound 1356935255 1347727360 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(46120606761,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(7385538425,[]),(2792607199,[]),(3,[]),(26364899555,[]),(5,[]),(3,[]),(76235410949,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(53903161751,[]),(3,[]),(13,[]),(95,[]),(3,[]),(85984154237,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(95057750223,[]),(3,[]),(335,[]),(13,[]),(3,[]),(11,[]),(22569187579,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_417 : safe 1356935255 1347727360 1 417 13 :=
  scan_sound 1356935255 1347727360 1 417 [(3,[]),(44205322529,[]),(50797342599,[]),(3,[]),(5,[]),(7,[]),(3,[]),(61518776045,[]),(155,[]),(3,[]),(19,[]),(27320361749,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_129 : safe 1356935255 1347727360 2 129 48 :=
  scan_sound 1356935255 1347727360 2 129 [(3,[]),(855577707179,[]),(7,[]),(3,[]),(4323821479955,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(4574270484691,[]),(3,[]),(5,[]),(1433798260459,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(2001741854003,[]),(13,[]),(3,[]),(2829477772043,[]),(5,[]),(3,[]),(7995825213003,[]),(6805539792859,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(1098990212227,[]),(3,[]),(95,[]),(10311130735603,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(9676389954115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_225 : safe 1356935255 1347727360 2 225 48 :=
  scan_sound 1356935255 1347727360 2 225 [(3,[]),(5525948681195,[]),(7130856778555,[]),(3,[]),(4023459794899,[]),(5,[]),(3,[]),(95,[]),(11373113273443,[]),(3,[]),(5,[]),(13,[]),(3,[]),(14492005331835,[]),(11,[]),(3,[]),(12815770698499,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(5895727372387,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13396195491507,[]),(1789208217403,[]),(3,[]),(7,[]),(17,[]),(3,[]),(8294903229371,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(15229224146251,[]),(3,[]),(95,[]),(18238165649395,[]),(3,[]),(16496523942443,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_321 : safe 1356935255 1347727360 2 321 48 :=
  scan_sound 1356935255 1347727360 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(9295682855899,[]),(3,[]),(5,[]),(22994071118371,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(20992788374963,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(11117896688251,[]),(3,[]),(35959304860163,[]),(5,[]),(3,[]),(29135358433403,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(9054383437987,[]),(13,[]),(3,[]),(11,[]),(15596320637875,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_417 : safe 1356935255 1347727360 2 417 13 :=
  scan_sound 1356935255 1347727360 2 417 [(3,[]),(65,[]),(41424934812859,[]),(3,[]),(5,[]),(7,[]),(3,[]),(335,[]),(17007420604387,[]),(3,[]),(19,[]),(10385,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_129 : safe 1356935255 1347727360 3 129 31 :=
  scan_sound 1356935255 1347727360 3 129 [(3,[]),(414911791856825,[]),(7,[]),(3,[]),(115,[]),(22953190097009,[]),(3,[]),(11,[]),(5,[]),(3,[]),(635211890156399,[]),(1235,[]),(3,[]),(5,[]),(190802121984807,[]),(3,[]),(7,[]),(557394891419033,[]),(3,[]),(413110893247637,[]),(13,[]),(3,[]),(1194731340528023,[]),(5,[]),(3,[]),(231144801474569,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1356935255 1347727360 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=157) (join (join z_1_1_2_1_1_1_129 z_1_1_2_1_1_1_225) (join z_1_1_2_1_1_1_321 z_1_1_2_1_1_1_417)) (by decide)
  · exact block (n:=157) (join (join z_1_1_2_1_1_2_129 z_1_1_2_1_1_2_225) (join z_1_1_2_1_1_2_321 z_1_1_2_1_1_2_417)) (by decide)
  · exact block (n:=31) z_1_1_2_1_1_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 20252765 19819520 [67] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 386865651499 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_129 : safe 42064992905 41821664640 1 129 48 :=
  scan_sound 42064992905 41821664640 1 129 [(3,[]),(996806321759,[]),(7,[]),(3,[]),(115,[]),(1017904448119,[]),(3,[]),(11,[]),(5,[]),(3,[]),(630172241129,[]),(95,[]),(3,[]),(5,[]),(410423460865,[]),(3,[]),(7,[]),(1126040394175,[]),(3,[]),(524685115163,[]),(13,[]),(3,[]),(1388078964401,[]),(5,[]),(3,[]),(63350267759,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1509771751331,[]),(1098359151325,[]),(3,[]),(1352207804921,[]),(541190016379,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1422480498895,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(460140353539,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_225 : safe 42064992905 41821664640 1 225 48 :=
  scan_sound 42064992905 41821664640 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(291027008819,[]),(794567222125,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1026504278855,[]),(11,[]),(3,[]),(389957586077,[]),(7,[]),(3,[]),(538488774203,[]),(5,[]),(3,[]),(456329414609,[]),(119869858195,[]),(3,[]),(5,[]),(651080899177,[]),(3,[]),(142512770597,[]),(783224328871,[]),(3,[]),(7,[]),(17,[]),(3,[]),(554435961113,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(149624035567,[]),(3,[]),(65,[]),(2191233974149,[]),(3,[]),(549663867617,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_321 : safe 42064992905 41821664640 1 321 48 :=
  scan_sound 42064992905 41821664640 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(419415145319,[]),(2599790948929,[]),(3,[]),(2392003035581,[]),(5,[]),(3,[]),(685822190939,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1313081880457,[]),(3,[]),(13,[]),(95,[]),(3,[]),(2384025332195,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1366224673873,[]),(3,[]),(335,[]),(13,[]),(3,[]),(11,[]),(1347613068709,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_417 : safe 42064992905 41821664640 1 417 48 :=
  scan_sound 42064992905 41821664640 1 417 [(3,[]),(66589682879,[]),(3127420516249,[]),(3,[]),(5,[]),(7,[]),(3,[]),(465059250035,[]),(155,[]),(3,[]),(19,[]),(1367172519499,[]),(3,[]),(463337229191,[]),(5,[]),(3,[]),(223093348829,[]),(11,[]),(3,[]),(5,[]),(1630216184629,[]),(3,[]),(379057062929,[]),(282900898771,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2437630651139,[]),(13,[]),(3,[]),(5,[]),(422986558171,[]),(3,[]),(1066677664151,[]),(17,[]),(3,[]),(7,[]),(2810612325679,[]),(3,[]),(4166331111179,[]),(5,[]),(3,[]),(775068348449,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_513 : safe 42064992905 41821664640 1 513 3 :=
  scan_sound 42064992905 41821664640 1 513 [(3,[]),(5,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_129 : safe 42064992905 41821664640 2 129 48 :=
  scan_sound 42064992905 41821664640 2 129 [(3,[]),(112470854165749,[]),(7,[]),(3,[]),(82450827248269,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(162203824908493,[]),(3,[]),(5,[]),(134196455442613,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(72077346521965,[]),(13,[]),(3,[]),(7616472222613,[]),(5,[]),(3,[]),(204137132569045,[]),(114965561857861,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(259258363437469,[]),(3,[]),(95,[]),(28483273167661,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(194055862618717,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_225 : safe 42064992905 41821664640 2 225 37 :=
  scan_sound 42064992905 41821664640 2 225 [(3,[]),(205123776128821,[]),(60095966379493,[]),(3,[]),(117864175605325,[]),(5,[]),(3,[]),(95,[]),(192834524161213,[]),(3,[]),(5,[]),(13,[]),(3,[]),(395649467018149,[]),(11,[]),(3,[]),(371795497619485,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(556983007828669,[]),(3,[]),(5,[]),(95,[]),(3,[]),(152963736727789,[]),(345396073460197,[]),(3,[]),(7,[]),(17,[]),(3,[]),(187942572439525,[]),(5,[]),(3,[])] (by decide)

private lemma row_1_1_2_2_1 : certified 42064992905 41821664640 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=195) (join (join z_1_1_2_2_1_1_129 z_1_1_2_2_1_1_225) (join z_1_1_2_2_1_1_321 (join z_1_1_2_2_1_1_417 z_1_1_2_2_1_1_513))) (by decide)
  · exact block (n:=85) (join z_1_1_2_2_1_2_129 z_1_1_2_2_1_2_225) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_2 : certified 627835715 615024480 [67] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 2015 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [67] := branch (takeCase (fun _ _ _ _ => wide 3227534567261 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 67] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_129 : safe 31209510865 31000166400 1 129 48 :=
  scan_sound 31209510865 31000166400 1 129 [(3,[]),(483753215527,[]),(7,[]),(3,[]),(115,[]),(485350310783,[]),(3,[]),(11,[]),(5,[]),(3,[]),(310466975713,[]),(95,[]),(3,[]),(5,[]),(681734430521,[]),(3,[]),(7,[]),(740701712519,[]),(3,[]),(996504337411,[]),(13,[]),(3,[]),(40969763689,[]),(5,[]),(3,[]),(908917342903,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(241028158027,[]),(285175266869,[]),(3,[]),(564712326001,[]),(534672875363,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(783883501847,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(757159808939,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_225 : safe 31209510865 31000166400 1 225 48 :=
  scan_sound 31209510865 31000166400 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(898646376283,[]),(1401135035717,[]),(3,[]),(5,[]),(13,[]),(3,[]),(907852407247,[]),(11,[]),(3,[]),(522471796981,[]),(7,[]),(3,[]),(300081196579,[]),(5,[]),(3,[]),(80005377673,[]),(998255288507,[]),(3,[]),(5,[]),(1407724996961,[]),(3,[]),(419201293117,[]),(260646385199,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1525148565649,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(331715562551,[]),(3,[]),(65,[]),(78108186269,[]),(3,[]),(1695194370841,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_321 : safe 31209510865 31000166400 1 321 48 :=
  scan_sound 31209510865 31000166400 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(756988145087,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1204935952111,[]),(471863080313,[]),(3,[]),(114817984789,[]),(5,[]),(3,[]),(148544895043,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(610548400769,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1493984340619,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(803180460041,[]),(3,[]),(335,[]),(13,[]),(3,[]),(11,[]),(1232445077693,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_417 : safe 31209510865 31000166400 1 417 15 :=
  scan_sound 31209510865 31000166400 1 417 [(3,[]),(1845230265223,[]),(1083741995537,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1003070189467,[]),(155,[]),(3,[]),(19,[]),(1191439951283,[]),(3,[]),(464165315599,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_129 : safe 31209510865 31000166400 2 129 48 :=
  scan_sound 31209510865 31000166400 2 129 [(3,[]),(84419417647757,[]),(7,[]),(3,[]),(11516523063653,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(125480834473637,[]),(3,[]),(5,[]),(153756163731533,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(19641435363653,[]),(13,[]),(3,[]),(176761429553453,[]),(5,[]),(3,[]),(167610334949357,[]),(68347740343517,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(122982350153333,[]),(3,[]),(95,[]),(182505994061957,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(70778804833973,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_225 : safe 31209510865 31000166400 2 225 48 :=
  scan_sound 31209510865 31000166400 2 225 [(3,[]),(10866564170573,[]),(4377550774397,[]),(3,[]),(258873196529573,[]),(5,[]),(3,[]),(95,[]),(297411660020117,[]),(3,[]),(5,[]),(13,[]),(3,[]),(278582548927037,[]),(11,[]),(3,[]),(369043067567093,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(331498071821717,[]),(3,[]),(5,[]),(95,[]),(3,[]),(306495327026117,[]),(377626216547453,[]),(3,[]),(7,[]),(17,[]),(3,[]),(243534196438013,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(165704098943213,[]),(3,[]),(95,[]),(172663292646533,[]),(3,[]),(474550379380493,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_321 : safe 31209510865 31000166400 2 321 1 :=
  scan_sound 31209510865 31000166400 2 321 [(3,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 31209510865 31000166400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=159) (join (join z_1_1_3_1_1_1_129 z_1_1_3_1_1_1_225) (join z_1_1_3_1_1_1_321 z_1_1_3_1_1_1_417)) (by decide)
  · exact block (n:=97) (join z_1_1_3_1_1_2_129 (join z_1_1_3_1_1_2_225 z_1_1_3_1_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 465813595 455884800 [67] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8868107153933 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [67] := branch (takeCase (fun _ _ _ _ => wide 87880707947 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 67] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [67] := branch (takeCase (fun _ _ _ _ => wide 125099288019 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [67] := branch (takeCase (fun _ _ _ _ => wide 1874958148429 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 67] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 67] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 31, 67] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_129 : safe 1120946515 1114251264 1 129 48 :=
  scan_sound 1120946515 1114251264 1 129 [(3,[]),(84809394157,[]),(7,[]),(3,[]),(23,[]),(5634172085,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31713898603,[(13,0)]),(19,[]),(3,[]),(5,[]),(153361062707,[]),(3,[]),(7,[]),(175893438989,[]),(3,[]),(2074032481,[]),(13,[]),(3,[]),(110516004163,[]),(5,[]),(3,[]),(14484323869,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(194468047993,[]),(181598988551,[]),(3,[]),(207210285979,[]),(9355503233,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(84550276157,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(227641276313,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_225 : safe 1120946515 1114251264 1 225 48 :=
  scan_sound 1120946515 1114251264 1 225 [(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(8610265129,[]),(219525292727,[]),(3,[]),(5,[]),(13,[]),(3,[]),(203862916645,[]),(11,[]),(3,[]),(21768431431,[]),(7,[]),(3,[]),(113267448001,[]),(5,[]),(3,[]),(6879563683,[]),(63445913417,[]),(3,[]),(5,[]),(262837989611,[]),(3,[]),(115623786079,[]),(861668933,[]),(3,[]),(7,[]),(17,[]),(3,[]),(16994608123,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(264236697245,[]),(3,[]),(13,[]),(138326813567,[]),(3,[]),(155386551763,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_321 : safe 1120946515 1114251264 1 321 48 :=
  scan_sound 1120946515 1114251264 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(298507740533,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(223835573893,[]),(32504365043,[]),(3,[]),(54673590439,[]),(5,[]),(3,[]),(76721471521,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(293716778315,[]),(3,[]),(13,[]),(95,[]),(3,[]),(81339901753,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(290083805219,[]),(3,[]),(67,[]),(13,[]),(3,[]),(11,[]),(69205760735,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_417 : safe 1120946515 1114251264 1 417 43 :=
  scan_sound 1120946515 1114251264 1 417 [(3,[]),(68288041741,[]),(453780411515,[]),(3,[]),(5,[]),(7,[]),(3,[]),(307933674217,[]),(31,[]),(3,[]),(19,[]),(7773992945,[]),(3,[]),(444983281381,[]),(5,[]),(3,[]),(55714669063,[]),(11,[]),(3,[]),(5,[]),(270553003919,[]),(3,[]),(380317035619,[]),(12261212681,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(66824482969,[]),(13,[]),(3,[]),(5,[]),(320938337441,[]),(3,[]),(174882640405,[]),(17,[]),(3,[]),(7,[]),(87020675933,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_129 : safe 1120946515 1114251264 2 129 48 :=
  scan_sound 1120946515 1114251264 2 129 [(3,[]),(12558174087887,[]),(7,[]),(3,[]),(12538289756183,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(8046295814615,[]),(3,[]),(5,[]),(23320935709199,[]),(3,[]),(7,[]),(1273,[]),(3,[]),(22612027076279,[]),(13,[]),(3,[]),(31763208399791,[]),(5,[]),(3,[]),(4941119213039,[]),(15332190851135,[]),(3,[]),(5,[]),(11,[]),(3,[]),(403,[]),(19421520647111,[]),(3,[]),(19,[]),(40781335316087,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(10168048942727,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_225 : safe 1120946515 1114251264 2 225 48 :=
  scan_sound 1120946515 1114251264 2 225 [(3,[]),(46620620073743,[]),(23862999801887,[]),(3,[]),(5365653427415,[]),(5,[]),(3,[]),(19,[]),(9482301447719,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7681892193119,[]),(11,[]),(3,[]),(37395913605191,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(22700073351719,[]),(3,[]),(5,[]),(19,[]),(3,[]),(32044541020727,[]),(17432046717983,[]),(3,[]),(7,[]),(17,[]),(3,[]),(88939171772063,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(57909692995823,[]),(3,[]),(19,[]),(42957010389623,[]),(3,[]),(98806496054351,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_321 : safe 1120946515 1114251264 2 321 48 :=
  scan_sound 1120946515 1114251264 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(37036920593471,[]),(3,[]),(5,[]),(33994837655783,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(120399085262135,[]),(19,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(13,[]),(3,[]),(13,[]),(85253908637279,[]),(3,[]),(123313442612039,[]),(5,[]),(3,[]),(145579451249759,[]),(17,[]),(3,[]),(5,[]),(31,[]),(3,[]),(7461949289831,[]),(13,[]),(3,[]),(11,[]),(86432920361783,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_417 : safe 1120946515 1114251264 2 417 43 :=
  scan_sound 1120946515 1114251264 2 417 [(3,[]),(13,[]),(25246996939679,[]),(3,[]),(5,[]),(7,[]),(3,[]),(67,[]),(191452283259815,[]),(3,[]),(19,[]),(2077,[]),(3,[]),(8707567665119,[]),(5,[]),(3,[]),(57265695458759,[]),(11,[]),(3,[]),(5,[]),(96944053189271,[]),(3,[]),(210583364728559,[]),(19,[]),(3,[]),(19,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(170570334792839,[]),(13,[]),(3,[]),(5,[]),(248739235775543,[]),(3,[]),(265836339477503,[]),(17,[]),(3,[]),(7,[]),(66910016014703,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_129 : safe 1120946515 1114251264 3 129 35 :=
  scan_sound 1120946515 1114251264 3 129 [(3,[]),(36694986228421,[]),(7,[]),(3,[]),(115,[]),(148756264704029,[]),(3,[]),(11,[]),(5,[]),(3,[]),(164982436179523,[]),(247,[]),(3,[]),(5,[]),(297973468272539,[]),(3,[]),(7,[]),(79970819723813,[]),(3,[]),(856431973192561,[]),(13,[]),(3,[]),(868830784773451,[]),(5,[]),(3,[]),(532848701907925,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(6943956750422521,[]),(1443576470007431,[]),(3,[]),(461030131477843,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1120946515 1114251264 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=187) (join (join z_1_2_1_1_1_1_129 z_1_2_1_1_1_1_225) (join z_1_2_1_1_1_1_321 z_1_2_1_1_1_1_417)) (by decide)
  · exact block (n:=187) (join (join z_1_2_1_1_1_2_129 z_1_2_1_1_1_2_225) (join z_1_2_1_1_1_2_321 z_1_2_1_1_1_2_417)) (by decide)
  · exact block (n:=35) z_1_2_1_1_1_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 16730545 16386048 [67] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => common 31 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 912214809935 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [67] := branch (takeCase (fun _ _ _ _ => wide 23388217817 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 31 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [67] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 403 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [67] := branch (takeCase (fun _ _ _ _ => wide 4571845065497 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 67] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_129 : safe 25781769845 25674206208 1 129 48 :=
  scan_sound 25781769845 25674206208 1 129 [(3,[]),(2504866555547,[]),(7,[]),(3,[]),(23,[]),(612639073555,[]),(3,[]),(11,[]),(5,[]),(3,[]),(205880306381,[]),(19,[]),(3,[]),(5,[]),(2676466383685,[]),(3,[]),(7,[]),(2117070520699,[]),(3,[]),(3269206492487,[]),(13,[]),(3,[]),(2602863537077,[]),(5,[]),(3,[]),(650722697195,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3142311035375,[]),(2136256822417,[]),(3,[]),(4917043732253,[]),(524427826471,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(5260027248331,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(539828888527,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_225 : safe 25781769845 25674206208 1 225 48 :=
  scan_sound 25781769845 25674206208 1 225 [(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(1041666388415,[]),(3004502601313,[]),(3,[]),(5,[]),(13,[]),(3,[]),(2853910424867,[]),(11,[]),(3,[]),(101979975761,[]),(7,[]),(3,[]),(3528477842663,[]),(5,[]),(3,[]),(1350408300629,[]),(1597752682399,[]),(3,[]),(5,[]),(6917096838733,[]),(3,[]),(6042924603641,[]),(1441822079491,[]),(3,[]),(7,[]),(17,[]),(3,[]),(4722899418557,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(6477997316971,[]),(3,[]),(13,[]),(290604478681,[]),(3,[]),(2359340032421,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_321 : safe 25781769845 25674206208 1 321 48 :=
  scan_sound 25781769845 25674206208 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(5334093582931,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1593785490371,[]),(1574647200901,[]),(3,[]),(1502982890993,[]),(5,[]),(3,[]),(1519056555143,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(8310377414893,[]),(3,[]),(13,[]),(95,[]),(3,[]),(4758967129391,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(4579891936213,[]),(3,[]),(67,[]),(13,[]),(3,[]),(11,[]),(467962583161,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_417 : safe 25781769845 25674206208 1 417 48 :=
  scan_sound 25781769845 25674206208 1 417 [(3,[]),(896380553339,[]),(4597501712701,[]),(3,[]),(5,[]),(7,[]),(3,[]),(5661479632127,[]),(31,[]),(3,[]),(19,[]),(1027952190775,[]),(3,[]),(8836611134051,[]),(5,[]),(3,[]),(224424829841,[]),(11,[]),(3,[]),(5,[]),(4769268877129,[]),(3,[]),(9279851295125,[]),(1959935869663,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2369575097039,[]),(13,[]),(3,[]),(5,[]),(11838646631431,[]),(3,[]),(6619909713587,[]),(17,[]),(3,[]),(7,[]),(2467853286571,[]),(3,[]),(2954770601207,[]),(5,[]),(3,[]),(519679441637,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_513 : safe 25781769845 25674206208 1 513 48 :=
  scan_sound 25781769845 25674206208 1 513 [(3,[]),(5,[]),(11,[]),(3,[]),(8358399184649,[]),(11744590733203,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(2052362079685,[]),(3,[]),(5,[]),(7280624010235,[]),(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(11567931978347,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(6133190728465,[]),(3,[]),(7,[]),(11,[]),(3,[]),(11268694464851,[]),(19,[]),(3,[]),(12529134909185,[]),(5,[]),(3,[]),(196513730711,[]),(8195874078649,[]),(3,[]),(5,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_609 : safe 25781769845 25674206208 1 609 48 :=
  scan_sound 25781769845 25674206208 1 609 [(3,[]),(13,[]),(13792821212797,[]),(3,[]),(9006562482857,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(14339830436983,[]),(3,[]),(5,[]),(7,[]),(3,[]),(3648333713105,[]),(23,[]),(3,[]),(10431299996519,[]),(11,[]),(3,[]),(4514289162965,[]),(5,[]),(3,[]),(2318424622859,[]),(3455679185101,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(10073552312497,[]),(3,[]),(9285523198013,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(5916616150507,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_705 : safe 25781769845 25674206208 1 705 7 :=
  scan_sound 25781769845 25674206208 1 705 [(3,[]),(7,[]),(3439649244445,[]),(3,[]),(23,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_129 : safe 25781769845 25674206208 2 129 48 :=
  scan_sound 25781769845 25674206208 2 129 [(3,[]),(280885333705225,[]),(7,[]),(3,[]),(170685267443713,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(547209540988993,[]),(3,[]),(5,[]),(238418078135497,[]),(3,[]),(7,[]),(1273,[]),(3,[]),(269773079892577,[]),(13,[]),(3,[]),(434575027266601,[]),(5,[]),(3,[]),(83271397032937,[]),(244314514973209,[]),(3,[]),(5,[]),(11,[]),(3,[]),(403,[]),(523942998451153,[]),(3,[]),(19,[]),(701544514224289,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(893425191742225,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_225 : safe 25781769845 25674206208 2 225 48 :=
  scan_sound 25781769845 25674206208 2 225 [(3,[]),(134292568954825,[]),(605999232193849,[]),(3,[]),(1302005862971713,[]),(5,[]),(3,[]),(19,[]),(1001345286567025,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1141288549231609,[]),(11,[]),(3,[]),(977091154939729,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(1120817631021169,[]),(3,[]),(5,[]),(19,[]),(3,[]),(694329703123681,[]),(1559059835839801,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1884267668533945,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(311345521894633,[]),(3,[]),(19,[]),(1533646355234977,[]),(3,[]),(1038412294535305,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_321 : safe 25781769845 25674206208 2 321 9 :=
  scan_sound 25781769845 25674206208 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2116063713437209,[]),(3,[]),(5,[]),(1854708853360561,[])] (by decide)

private lemma row_1_2_2_1_1 : certified 25781769845 25674206208 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=295) (join (join z_1_2_2_1_1_1_129 (join z_1_2_2_1_1_1_225 z_1_2_2_1_1_1_321)) (join (join z_1_2_2_1_1_1_417 z_1_2_2_1_1_1_513) (join z_1_2_2_1_1_1_609 z_1_2_2_1_1_1_705))) (by decide)
  · exact block (n:=105) (join z_1_2_2_1_1_2_129 (join z_1_2_2_1_1_2_225 z_1_2_2_1_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_2_1 : certified 384802535 377561856 [67] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ _ _ _ => common 31 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6106691014537 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [67] := branch (takeCase (fun _ _ _ _ => wide 156047872879 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 31 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [67] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 67] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [67] := branch (takeCase (fun _ _ _ _ => wide 50916119255 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [67] := branch (takeCase (fun _ _ _ _ => wide 2383738679369 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 67] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [67] := branch (takeCase (fun _ _ _ _ => wide 9979290212161 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 67] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 31, 67] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_129 : safe 21297983785 21173698560 1 129 48 :=
  scan_sound 21297983785 21173698560 1 129 [(3,[]),(271826696191,[]),(7,[]),(3,[]),(115,[]),(525986705687,[]),(3,[]),(11,[]),(5,[]),(3,[]),(290317027657,[]),(95,[]),(3,[]),(5,[]),(83584900193,[]),(3,[]),(7,[]),(193105467743,[]),(3,[]),(576250484539,[]),(13,[]),(3,[]),(501188824081,[]),(5,[]),(3,[]),(296309976847,[]),(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(70169225923,[]),(154444061117,[]),(3,[]),(795074561881,[]),(139700689307,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(812444877935,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(415590356771,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_225 : safe 21297983785 21173698560 1 225 48 :=
  scan_sound 21297983785 21173698560 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(608896239187,[]),(847841480525,[]),(3,[]),(5,[]),(13,[]),(3,[]),(819900465127,[]),(11,[]),(3,[]),(353194617469,[]),(7,[]),(3,[]),(566856967771,[]),(5,[]),(3,[]),(156084814897,[]),(195467638451,[]),(3,[]),(5,[]),(100056831689,[]),(3,[]),(212352627205,[]),(997735373639,[]),(3,[]),(7,[]),(17,[]),(3,[]),(385503697273,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(798184313999,[]),(3,[]),(65,[]),(8778648677,[]),(3,[]),(801325654849,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_321 : safe 21297983785 21173698560 1 321 48 :=
  scan_sound 21297983785 21173698560 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(729153750359,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1211804957191,[]),(617190276257,[]),(3,[]),(991251214237,[]),(5,[]),(3,[]),(805955325307,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1349063771369,[]),(3,[]),(13,[]),(95,[]),(3,[]),(228176747779,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(965188397489,[]),(3,[]),(335,[]),(13,[]),(3,[]),(11,[]),(205160729477,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_417 : safe 21297983785 21173698560 1 417 48 :=
  scan_sound 21297983785 21173698560 1 417 [(3,[]),(13187843167,[]),(574122587897,[]),(3,[]),(5,[]),(7,[]),(3,[]),(867275198611,[]),(155,[]),(3,[]),(19,[]),(1141786644587,[]),(3,[]),(1574031256615,[]),(5,[]),(3,[]),(1854842887357,[]),(11,[]),(3,[]),(5,[]),(1648146346517,[]),(3,[]),(1565648964721,[]),(1679525679347,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1020977633827,[]),(13,[]),(3,[]),(5,[]),(90128230139,[]),(3,[]),(1327214443063,[]),(17,[]),(3,[]),(7,[]),(542834662607,[]),(3,[]),(1393548035371,[]),(5,[]),(3,[]),(1000487220097,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_513 : safe 21297983785 21173698560 1 513 1 :=
  scan_sound 21297983785 21173698560 1 513 [(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_129 : safe 21297983785 21173698560 2 129 48 :=
  scan_sound 21297983785 21173698560 2 129 [(3,[]),(16834033949141,[]),(7,[]),(3,[]),(48882406617197,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(92140249089965,[]),(3,[]),(5,[]),(97824719025557,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(53462779368269,[]),(13,[]),(3,[]),(10192855748981,[]),(5,[]),(3,[]),(88292335062581,[]),(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(128138692090877,[]),(3,[]),(95,[]),(159696545690765,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(98615202864701,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_225 : safe 21297983785 21173698560 2 225 48 :=
  scan_sound 21297983785 21173698560 2 225 [(3,[]),(212063239372949,[]),(216828994214213,[]),(3,[]),(173685423986861,[]),(5,[]),(3,[]),(95,[]),(139610884961309,[]),(3,[]),(5,[]),(13,[]),(3,[]),(183034351960325,[]),(11,[]),(3,[]),(260031891811709,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(212323960498205,[]),(3,[]),(5,[]),(95,[]),(3,[]),(84165031999949,[]),(251868949568837,[]),(3,[]),(7,[]),(17,[]),(3,[]),(289851370592453,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(397286485448501,[]),(3,[]),(95,[]),(94315082080397,[]),(3,[]),(236319398838869,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_321 : safe 21297983785 21173698560 2 321 17 :=
  scan_sound 21297983785 21173698560 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(126596688859301,[]),(3,[]),(5,[]),(227736317378141,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 21297983785 21173698560 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=193) (join (join z_1_3_1_1_1_1_129 z_1_3_1_1_1_1_225) (join z_1_3_1_1_1_1_321 (join z_1_3_1_1_1_1_417 z_1_3_1_1_1_1_513))) (by decide)
  · exact block (n:=113) (join z_1_3_1_1_1_2_129 (join z_1_3_1_1_1_2_225 z_1_3_1_1_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 317880355 311377920 [67] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 18023798271317 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [67] := branch (takeCase (fun _ _ _ _ => wide 74745062627 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 67] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [67] := branch (takeCase (fun _ _ _ _ => wide 42680614283 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [67] := branch (takeCase (fun _ _ _ _ => wide 2628340335637 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 67] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [67] := branch (takeCase (fun _ _ _ _ => wide 1651187065517 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 67] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 31, 67] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [67] := branch (takeCase (fun _ _ _ _ => wide 317473090607 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 31 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [67] := branch (takeCase (fun _ _ _ _ => wide 2943566697713 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 67] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [67] := branch (takeCase (fun _ _ _ _ => wide 6616094234537 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 67] := branch (takeCase row_1_4_2_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 67] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (capEnd (by decide))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [67] := branch (takeCase (fun _ _ _ _ => wide 934970826485 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 67] := branch (takeCase row_1_5_1_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 67] := branch (takeCase row_1_5_1 (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [67] := branch (takeCase (fun _ _ _ _ => wide 29373059093975 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 67] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 67] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 31, 67] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_129 : safe 766963405 764559360 1 129 48 :=
  scan_sound 766963405 764559360 1 129 [(3,[]),(19352372275,[(4,304)]),(7,[]),(3,[]),(115,[]),(7246513259,[]),(3,[]),(11,[]),(5,[]),(3,[]),(14416026229,[]),(95,[]),(3,[]),(5,[]),(16466980013,[]),(3,[]),(7,[]),(12070870547,[]),(3,[]),(698841919,[]),(13,[]),(3,[]),(4869516445,[]),(5,[]),(3,[]),(4772924419,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1072166695,[]),(21174117209,[]),(3,[]),(27264286021,[]),(24394613279,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(20986776035,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21412618247,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_225 : safe 766963405 764559360 1 225 48 :=
  scan_sound 766963405 764559360 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(8104474999,[]),(7518205865,[]),(3,[]),(5,[]),(13,[]),(3,[]),(15510032635,[]),(11,[]),(3,[]),(20099419417,[]),(7,[]),(3,[]),(10560354271,[]),(5,[]),(3,[]),(19035668029,[]),(14920603223,[]),(3,[]),(5,[]),(21852170741,[]),(3,[]),(27988438273,[]),(34254003419,[]),(3,[]),(7,[]),(17,[]),(3,[]),(39436247269,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(36529116035,[]),(3,[]),(65,[]),(24189987809,[]),(3,[]),(13406670349,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_321 : safe 766963405 764559360 1 321 48 :=
  scan_sound 766963405 764559360 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(39845428139,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(22593600667,[]),(32881410029,[]),(3,[]),(46630422457,[]),(5,[]),(3,[]),(39027551359,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(45686307221,[]),(3,[]),(13,[]),(95,[]),(3,[]),(57719731303,[(5,0)]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(3942286781,[]),(3,[]),(335,[]),(13,[]),(3,[]),(11,[]),(54628505729,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_417 : safe 766963405 764559360 1 417 48 :=
  scan_sound 766963405 764559360 1 417 [(3,[]),(26366250259,[]),(29931946085,[]),(3,[]),(5,[]),(7,[]),(3,[]),(51002044087,[]),(155,[]),(3,[]),(19,[]),(32012998319,[]),(3,[]),(41593143355,[]),(5,[]),(3,[]),(7082723929,[]),(11,[]),(3,[]),(5,[]),(10856819153,[]),(3,[]),(24939305341,[]),(20649122711,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(52924499719,[]),(13,[]),(3,[]),(5,[]),(64200136703,[]),(3,[]),(41189421835,[]),(17,[]),(3,[]),(7,[]),(48983043779,[]),(3,[]),(60139426927,[]),(5,[]),(3,[]),(44469784909,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_513 : safe 766963405 764559360 1 513 48 :=
  scan_sound 766963405 764559360 1 513 [(3,[]),(5,[]),(11,[]),(3,[]),(60396734353,[]),(79077724907,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(74237506349,[]),(3,[]),(5,[]),(23857390739,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(57703244419,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(78937832921,[]),(3,[]),(7,[]),(11,[]),(3,[]),(767744683,[]),(19,[]),(3,[]),(77115862345,[]),(5,[]),(3,[]),(33223800079,[]),(76841454017,[]),(3,[]),(5,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_609 : safe 766963405 764559360 1 609 48 :=
  scan_sound 766963405 764559360 1 609 [(3,[]),(13,[]),(26097598373,[]),(3,[]),(25589870641,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1034088431,[]),(3,[]),(5,[]),(7,[]),(3,[]),(34180032409,[]),(115,[]),(3,[]),(49238858335,[]),(11,[]),(3,[]),(84414665917,[]),(5,[]),(3,[]),(7951238179,[]),(49636726901,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(99672008825,[]),(3,[]),(94941609829,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(75473234435,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_705 : safe 766963405 764559360 1 705 48 :=
  scan_sound 766963405 764559360 1 705 [(3,[]),(7,[]),(59182119749,[]),(3,[]),(23,[]),(5,[]),(3,[]),(53327159959,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(58928694893,[]),(3,[]),(11,[]),(54515922899,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(7390922615,[]),(3,[]),(5,[]),(46011975701,[]),(3,[]),(93305021473,[]),(7,[]),(3,[]),(13,[]),(60424493849,[]),(3,[]),(66803542789,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(12628388771,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_801 : safe 766963405 764559360 1 801 48 :=
  scan_sound 766963405 764559360 1 801 [(3,[]),(11,[]),(5,[]),(3,[]),(75633203569,[]),(118084020683,[]),(3,[]),(5,[]),(19,[]),(3,[]),(106172100565,[]),(121683519791,[]),(3,[]),(115,[]),(100296027149,[]),(3,[]),(7,[]),(5,[]),(3,[]),(59937667999,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(14936465333,[]),(3,[]),(65,[]),(6181845659,[]),(3,[]),(65351172487,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(1948489181,[]),(3,[]),(118642469161,[]),(65,[]),(3,[]),(91344971503,[]),(7,[]),(3,[]),(19,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_897 : safe 766963405 764559360 1 897 30 :=
  scan_sound 766963405 764559360 1 897 [(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(5160771947,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(335,[]),(3,[]),(48866023837,[]),(23,[]),(3,[]),(102329727235,[]),(13,[]),(3,[]),(94108869985,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_129 : safe 766963405 764559360 2 129 48 :=
  scan_sound 766963405 764559360 2 129 [(3,[]),(197582634641,[]),(7,[]),(3,[]),(2436876754505,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(2850513534089,[]),(3,[]),(5,[]),(1705194977105,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(3746978671529,[]),(13,[]),(3,[]),(1306325985713,[]),(5,[]),(3,[]),(1381339402097,[]),(1563506319137,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(5512262611097,[]),(3,[]),(95,[]),(2921915763689,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(7473027431897,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_225 : safe 766963405 764559360 2 225 48 :=
  scan_sound 766963405 764559360 2 225 [(3,[]),(6365684598353,[]),(2569199622977,[]),(3,[]),(5697352669577,[]),(5,[]),(3,[]),(95,[]),(5491535585849,[]),(3,[]),(5,[]),(13,[]),(3,[]),(5946127052801,[]),(11,[]),(3,[]),(1191806104601,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(9795226764857,[]),(3,[]),(5,[]),(95,[]),(3,[]),(11017549627433,[]),(11289104748353,[]),(3,[]),(7,[]),(17,[]),(3,[]),(8223262766273,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(12734816928881,[]),(3,[]),(95,[]),(4573410985961,[]),(3,[]),(3063756582161,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_321 : safe 766963405 764559360 2 321 48 :=
  scan_sound 766963405 764559360 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(13858631439137,[]),(3,[]),(5,[]),(10181872326521,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(1594507597097,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(6685570170113,[]),(3,[]),(6595341152537,[]),(5,[]),(3,[]),(16826751119105,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(7253520249593,[]),(13,[]),(3,[]),(11,[]),(12650060541737,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_417 : safe 766963405 764559360 2 417 48 :=
  scan_sound 766963405 764559360 2 417 [(3,[]),(65,[]),(3925903984577,[]),(3,[]),(5,[]),(7,[]),(3,[]),(335,[]),(10431673132217,[]),(3,[]),(19,[]),(10385,[]),(3,[]),(11398974280577,[]),(5,[]),(3,[]),(26696214298265,[]),(11,[]),(3,[]),(5,[]),(28174802070473,[]),(3,[]),(13886714906225,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(33405849694169,[]),(13,[]),(3,[]),(5,[]),(6574844339753,[]),(3,[]),(8934820490081,[]),(17,[]),(3,[]),(7,[]),(7247509554161,[]),(3,[]),(65,[]),(5,[]),(3,[]),(17502337877393,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_513 : safe 766963405 764559360 2 513 48 :=
  scan_sound 766963405 764559360 2 513 [(3,[]),(5,[]),(11,[]),(3,[]),(155,[]),(65,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(8148957292625,[]),(3,[]),(5,[]),(20763796038353,[]),(3,[]),(19,[]),(7,[]),(3,[]),(46178013211313,[]),(13,[]),(3,[]),(155,[]),(5,[]),(3,[]),(32203172849129,[]),(44615083581569,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7,[]),(11,[]),(3,[]),(38759197134113,[]),(19,[]),(3,[]),(2337833076089,[]),(5,[]),(3,[]),(8454652682249,[]),(65,[]),(3,[]),(5,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_609 : safe 766963405 764559360 2 609 48 :=
  scan_sound 766963405 764559360 2 609 [(3,[]),(13,[]),(34748209321025,[]),(3,[]),(33068424623753,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(35841744495689,[]),(3,[]),(5,[]),(7,[]),(3,[]),(4059349444889,[]),(52254042706577,[]),(3,[]),(52434240743273,[]),(11,[]),(3,[]),(16055,[]),(5,[]),(3,[]),(65,[]),(19158239520353,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(56821635575513,[]),(3,[]),(1975780371905,[]),(7,[]),(3,[]),(17209325258465,[]),(5,[]),(3,[]),(13,[]),(95,[]),(3,[]),(5,[]),(17,[]),(3,[]),(25699214704145,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_705 : safe 766963405 764559360 2 705 48 :=
  scan_sound 766963405 764559360 2 705 [(3,[]),(7,[]),(14219049606785,[]),(3,[]),(23,[]),(5,[]),(3,[]),(61438033311161,[]),(7,[]),(3,[]),(5,[]),(43563773673737,[]),(3,[]),(17,[]),(95,[]),(3,[]),(11,[]),(73687423212113,[]),(3,[]),(38908562786345,[]),(5,[]),(3,[]),(7,[]),(83969290626041,[]),(3,[]),(5,[]),(65,[]),(3,[]),(1959574719593,[]),(7,[]),(3,[]),(13,[]),(155,[]),(3,[]),(5100795627521,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(38608082351921,[]),(3,[]),(7,[]),(13,[]),(3,[]),(49668582301265,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_801 : safe 766963405 764559360 2 801 6 :=
  scan_sound 766963405 764559360 2 801 [(3,[]),(11,[]),(5,[]),(3,[]),(1235,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_129 : safe 766963405 764559360 3 129 42 :=
  scan_sound 766963405 764559360 3 129 [(3,[]),(27421491228763,[]),(7,[]),(3,[]),(115,[]),(224246128226819,[]),(3,[]),(11,[]),(5,[]),(3,[]),(285052741731229,[]),(1235,[]),(3,[]),(5,[]),(267500175388997,[]),(3,[]),(7,[]),(337191391214843,[]),(3,[]),(146553031043887,[]),(13,[]),(3,[]),(792830472337813,[]),(5,[]),(3,[]),(622634172315979,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(86400067994023,[]),(567416266952153,[]),(3,[]),(339528995155597,[]),(79020813270479,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(179495426645483,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 766963405 764559360 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=414) (join (join (join z_2_1_1_1_1_1_129 z_2_1_1_1_1_1_225) (join z_2_1_1_1_1_1_321 z_2_1_1_1_1_1_417)) (join (join z_2_1_1_1_1_1_513 z_2_1_1_1_1_1_609) (join z_2_1_1_1_1_1_705 (join z_2_1_1_1_1_1_801 z_2_1_1_1_1_1_897)))) (by decide)
  · exact block (n:=342) (join (join (join z_2_1_1_1_1_2_129 z_2_1_1_1_1_2_225) (join z_2_1_1_1_1_2_321 z_2_1_1_1_1_2_417)) (join (join z_2_1_1_1_1_2_513 z_2_1_1_1_1_2_609) (join z_2_1_1_1_1_2_705 z_2_1_1_1_1_2_801))) (by decide)
  · exact block (n:=42) z_2_1_1_1_1_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 11447215 11243520 [67] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 188571343889 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_129 : safe 23775865555 23725232640 1 129 48 :=
  scan_sound 23775865555 23725232640 1 129 [(3,[]),(297367021933,[]),(7,[]),(3,[]),(115,[]),(86900261429,[]),(3,[]),(11,[]),(5,[]),(3,[]),(266411457259,[]),(95,[]),(3,[]),(5,[]),(483318674867,[]),(3,[]),(7,[]),(247954320269,[]),(3,[]),(301456236769,[]),(13,[]),(3,[]),(22096851907,[]),(5,[]),(3,[]),(388765923229,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(44161992697,[]),(398378144135,[]),(3,[]),(361481757211,[]),(387845099009,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(163841975741,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(792946869017,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_225 : safe 23775865555 23725232640 1 225 48 :=
  scan_sound 23775865555 23725232640 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(503205845929,[]),(1067372241719,[]),(3,[]),(5,[]),(13,[]),(3,[]),(951686773669,[]),(11,[]),(3,[]),(152130082759,[]),(7,[]),(3,[]),(210038325313,[]),(5,[]),(3,[]),(773065639459,[]),(1046109954761,[]),(3,[]),(5,[]),(285758534507,[]),(3,[]),(208640721631,[]),(885053971397,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1311116774011,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(871568148509,[]),(3,[]),(65,[]),(969924360191,[]),(3,[]),(908738241619,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_321 : safe 23775865555 23725232640 1 321 48 :=
  scan_sound 23775865555 23725232640 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(420266593285,[]),(444805702259,[]),(3,[]),(1051325288743,[]),(5,[]),(3,[]),(1140736026529,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1078380273611,[]),(3,[]),(13,[]),(95,[]),(3,[]),(167125131961,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(884606124707,[]),(3,[]),(335,[]),(13,[]),(3,[]),(11,[]),(1653290582879,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_417 : safe 23775865555 23725232640 1 417 48 :=
  scan_sound 23775865555 23725232640 1 417 [(3,[]),(1084742898829,[]),(1363616263931,[]),(3,[]),(5,[]),(7,[]),(3,[]),(449201012329,[]),(155,[]),(3,[]),(19,[]),(399768881009,[]),(3,[]),(1419289803877,[]),(5,[]),(3,[]),(1439002791559,[]),(11,[]),(3,[]),(5,[]),(956958875663,[]),(3,[]),(261807486691,[]),(1871143310729,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2145926298649,[]),(13,[]),(3,[]),(5,[]),(1913857817633,[]),(3,[]),(656049850261,[]),(17,[]),(3,[]),(7,[]),(643440012509,[]),(3,[]),(562855256497,[]),(5,[]),(3,[]),(222575596819,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_513 : safe 23775865555 23725232640 1 513 48 :=
  scan_sound 23775865555 23725232640 1 513 [(3,[]),(5,[]),(11,[]),(3,[]),(1528666655311,[]),(1974679970741,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(2531851846451,[]),(3,[]),(5,[]),(692253109517,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1646637599005,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(293087878919,[]),(3,[]),(7,[]),(11,[]),(3,[]),(2386957507573,[]),(19,[]),(3,[]),(2816650262935,[]),(5,[]),(3,[]),(1508795125009,[]),(1235635623455,[]),(3,[]),(5,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_609 : safe 23775865555 23725232640 1 609 48 :=
  scan_sound 23775865555 23725232640 1 609 [(3,[]),(13,[]),(2415047788475,[]),(3,[]),(2096200291759,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1240672732721,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2456228777287,[]),(115,[]),(3,[]),(1210108833217,[]),(11,[]),(3,[]),(917077473187,[]),(5,[]),(3,[]),(2362051261309,[]),(3077615863019,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1277056516199,[]),(3,[]),(3217068868603,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(941329545629,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_705 : safe 23775865555 23725232640 1 705 48 :=
  scan_sound 23775865555 23725232640 1 705 [(3,[]),(7,[]),(1964112161819,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1781244472969,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(1025613846515,[]),(3,[]),(11,[]),(1682312460749,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(1656113679785,[]),(3,[]),(5,[]),(3505690713419,[]),(3,[]),(2629264766911,[]),(7,[]),(3,[]),(13,[]),(14411803079,[]),(3,[]),(3290887001179,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(3112495066109,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_801 : safe 23775865555 23725232640 1 801 48 :=
  scan_sound 23775865555 23725232640 1 801 [(3,[]),(11,[]),(5,[]),(3,[]),(1173977479279,[]),(3269258836181,[]),(3,[]),(5,[]),(19,[]),(3,[]),(47899139467,[]),(3376822052081,[]),(3,[]),(115,[]),(3867674436179,[]),(3,[]),(7,[]),(5,[]),(3,[]),(570229212289,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(547708709291,[]),(3,[]),(65,[]),(3646922509829,[]),(3,[]),(3439915417,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(3915023894147,[]),(3,[]),(3181796770231,[]),(65,[]),(3,[]),(1706428026673,[]),(7,[]),(3,[]),(19,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_897 : safe 23775865555 23725232640 1 897 48 :=
  scan_sound 23775865555 23725232640 1 897 [(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(3124435948853,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(335,[]),(3,[]),(3600182430403,[]),(23,[]),(3,[]),(2946787287709,[]),(13,[]),(3,[]),(3584544726655,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(3200298989825,[]),(3,[]),(611576540533,[]),(7,[]),(3,[]),(2657651656471,[]),(11,[]),(3,[]),(4115715451537,[]),(5,[]),(3,[]),(23,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_993 : safe 23775865555 23725232640 1 993 48 :=
  scan_sound 23775865555 23725232640 1 993 [(3,[]),(5,[]),(1457798374715,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(164527696439,[]),(3,[]),(845,[]),(5,[]),(3,[]),(4302791571109,[]),(4217912434451,[]),(3,[]),(5,[]),(13,[]),(3,[]),(4161804512065,[]),(1368519331919,[]),(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3846317665759,[]),(3780983238341,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2711875175803,[]),(95,[]),(3,[]),(11,[]),(1602954088259,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(1211875413881,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_1089 : safe 23775865555 23725232640 1 1089 48 :=
  scan_sound 23775865555 23725232640 1 1089 [(3,[]),(65,[]),(223627707803,[]),(3,[]),(5038052635279,[]),(7,[]),(3,[]),(115,[]),(5,[]),(3,[]),(3744246604459,[]),(11,[]),(3,[]),(5,[]),(65,[]),(3,[]),(19,[]),(831890025293,[]),(3,[]),(7,[]),(794030919599,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(1016526785977,[]),(5274341985095,[]),(3,[]),(13,[]),(19,[]),(3,[]),(4861937182261,[]),(5,[]),(3,[]),(7,[]),(4414399167869,[]),(3,[]),(5,[]),(11,[]),(3,[]),(706387686835,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_1185 : safe 23775865555 23725232640 1 1185 48 :=
  scan_sound 23775865555 23725232640 1 1185 [(3,[]),(3389864560525,[]),(29,[]),(3,[]),(170899754479,[]),(5,[]),(3,[]),(11,[]),(2593527977207,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(2940746031059,[]),(3,[]),(1387119532423,[]),(23,[]),(3,[]),(2559305175553,[]),(5,[]),(3,[]),(3724053170659,[]),(4694387589257,[]),(3,[]),(5,[]),(757165312811,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(3731322350759,[]),(3,[]),(7,[]),(5,[]),(3,[]),(4826476014229,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(9882593299,[]),(3446356716089,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_1281 : safe 23775865555 23725232640 1 1281 48 :=
  scan_sound 23775865555 23725232640 1 1281 [(3,[]),(4335210722797,[]),(5,[]),(3,[]),(1414110854479,[]),(95,[]),(3,[]),(5,[]),(4266845461079,[]),(3,[]),(155,[]),(2969771421137,[]),(3,[]),(1692843927493,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(1248985573729,[]),(3588719389295,[]),(3,[]),(5,[]),(3050738202089,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(4472286996631,[]),(29,[]),(3,[]),(95,[]),(37,[]),(3,[]),(239379927667,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_1377 : safe 23775865555 23725232640 1 1377 16 :=
  scan_sound 23775865555 23725232640 1 1377 [(3,[]),(7,[]),(1242829839035,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(2320173871409,[]),(3,[]),(23,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_129 : safe 23775865555 23725232640 2 129 48 :=
  scan_sound 23775865555 23725232640 2 129 [(3,[]),(79823334006095,[]),(7,[]),(3,[]),(47982932520599,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(36187555670615,[]),(3,[]),(5,[]),(4288036817039,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(74815305753911,[]),(13,[]),(3,[]),(120210121631279,[]),(5,[]),(3,[]),(46125667664495,[]),(13700099143871,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(156791603959367,[]),(3,[]),(95,[]),(28291296414455,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1634766631175,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_225 : safe 23775865555 23725232640 2 225 48 :=
  scan_sound 23775865555 23725232640 2 225 [(3,[]),(13066016773007,[]),(120917552477855,[]),(3,[]),(258435712688471,[]),(5,[]),(3,[]),(95,[]),(262385340403367,[]),(3,[]),(5,[]),(13,[]),(3,[]),(101368968972767,[]),(11,[]),(3,[]),(173977630578887,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(66809282705063,[]),(3,[]),(5,[]),(95,[]),(3,[]),(63787457337527,[]),(285672718117535,[]),(3,[]),(7,[]),(17,[]),(3,[]),(263472001055519,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(193608944556911,[]),(3,[]),(95,[]),(374999926617335,[]),(3,[]),(134308295188175,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_321 : safe 23775865555 23725232640 2 321 12 :=
  scan_sound 23775865555 23725232640 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(333530374535015,[]),(3,[]),(11,[]),(7,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 23775865555 23725232640 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=640) (join (join (join z_2_1_1_2_1_1_129 (join z_2_1_1_2_1_1_225 z_2_1_1_2_1_1_321)) (join (join z_2_1_1_2_1_1_417 z_2_1_1_2_1_1_513) (join z_2_1_1_2_1_1_609 z_2_1_1_2_1_1_705))) (join (join z_2_1_1_2_1_1_801 (join z_2_1_1_2_1_1_897 z_2_1_1_2_1_1_993)) (join (join z_2_1_1_2_1_1_1089 z_2_1_1_2_1_1_1185) (join z_2_1_1_2_1_1_1281 z_2_1_1_2_1_1_1377)))) (by decide)
  · exact block (n:=108) (join z_2_1_1_2_1_2_129 (join z_2_1_1_2_1_2_225 z_2_1_1_2_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 354863665 348900480 [67] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5597649289679 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 2015 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [67] := branch (takeCase (fun _ _ _ _ => wide 17103566471 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 67] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_129 : safe 17640158315 17616721920 1 129 48 :=
  scan_sound 17640158315 17616721920 1 129 [(3,[]),(337649750597,[]),(7,[]),(3,[]),(115,[]),(176268984013,[]),(3,[]),(11,[]),(5,[]),(3,[]),(265646327123,[]),(95,[]),(3,[]),(5,[]),(446320541659,[]),(3,[]),(7,[]),(43274769253,[]),(3,[]),(294990737177,[]),(13,[]),(3,[]),(366631777643,[]),(5,[]),(3,[]),(632115829493,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(78177934193,[]),(152362094095,[]),(3,[]),(2611473155,[]),(30701161273,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(274286762005,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(254534215057,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_225 : safe 17640158315 17616721920 1 225 48 :=
  scan_sound 17640158315 17616721920 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(361091419553,[]),(849959534143,[]),(3,[]),(5,[]),(13,[]),(3,[]),(541753008317,[]),(11,[]),(3,[]),(552548342351,[]),(7,[]),(3,[]),(555456109433,[]),(5,[]),(3,[]),(202546652363,[]),(779218355137,[]),(3,[]),(5,[]),(560504496595,[]),(3,[]),(380245529255,[]),(181097594845,[]),(3,[]),(7,[]),(17,[]),(3,[]),(829248739427,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(349098180469,[]),(3,[]),(65,[]),(1072762848967,[]),(3,[]),(233230001531,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_321 : safe 17640158315 17616721920 1 321 48 :=
  scan_sound 17640158315 17616721920 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(705201260941,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(539670910493,[]),(737318010523,[]),(3,[]),(752798107823,[]),(5,[]),(3,[]),(150885650393,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1314122580787,[]),(3,[]),(13,[]),(95,[]),(3,[]),(708403941425,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(982844590411,[]),(3,[]),(335,[]),(13,[]),(3,[]),(11,[]),(590130160423,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_417 : safe 17640158315 17616721920 1 417 48 :=
  scan_sound 17640158315 17616721920 1 417 [(3,[]),(1401719381093,[]),(389526349027,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1133339839073,[]),(155,[]),(3,[]),(19,[]),(194337842473,[]),(3,[]),(222583223165,[]),(5,[]),(3,[]),(112872689423,[]),(11,[]),(3,[]),(5,[]),(723264847447,[]),(3,[]),(675030096779,[]),(69021134977,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1560672491153,[]),(13,[]),(3,[]),(5,[]),(1186318119001,[]),(3,[]),(811086899501,[]),(17,[]),(3,[]),(7,[]),(1492189406773,[]),(3,[]),(663971900777,[]),(5,[]),(3,[]),(476059997243,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_513 : safe 17640158315 17616721920 1 513 48 :=
  scan_sound 17640158315 17616721920 1 513 [(3,[]),(5,[]),(11,[]),(3,[]),(637137082007,[]),(727183348813,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1459602492763,[]),(3,[]),(5,[]),(75117539557,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(800406308981,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(165627807631,[]),(3,[]),(7,[]),(11,[]),(3,[]),(1019200979597,[]),(19,[]),(3,[]),(1960797682079,[]),(5,[]),(3,[]),(1041910076873,[]),(542817895399,[]),(3,[]),(5,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_609 : safe 17640158315 17616721920 1 609 48 :=
  scan_sound 17640158315 17616721920 1 609 [(3,[]),(13,[]),(1410303453091,[]),(3,[]),(304812201719,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1347056721385,[]),(3,[]),(5,[]),(7,[]),(3,[]),(652747723727,[]),(115,[]),(3,[]),(65685675257,[]),(11,[]),(3,[]),(350424465995,[]),(5,[]),(3,[]),(628181907413,[]),(500410926931,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1616927208943,[]),(3,[]),(1871015644643,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(219895516405,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_705 : safe 17640158315 17616721920 1 705 48 :=
  scan_sound 17640158315 17616721920 1 705 [(3,[]),(7,[]),(936017009923,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1987646538113,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(809369476123,[]),(3,[]),(11,[]),(1792347766693,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(2567800319905,[]),(3,[]),(5,[]),(1178500585651,[]),(3,[]),(1099376113799,[]),(7,[]),(3,[]),(13,[]),(1983766662223,[]),(3,[]),(741114819395,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(434504088661,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_801 : safe 17640158315 17616721920 1 801 48 :=
  scan_sound 17640158315 17616721920 1 801 [(3,[]),(11,[]),(5,[]),(3,[]),(35599343543,[]),(453655634029,[]),(3,[]),(5,[]),(19,[]),(3,[]),(2806307387123,[]),(1443783538345,[]),(3,[]),(115,[]),(2467973175163,[]),(3,[]),(7,[]),(5,[]),(3,[]),(872873987513,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(2384093962771,[]),(3,[]),(65,[]),(900786735133,[]),(3,[]),(1387903795217,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(509627518507,[]),(3,[]),(956566063295,[]),(65,[]),(3,[]),(1516801801961,[]),(7,[]),(3,[]),(19,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_897 : safe 17640158315 17616721920 1 897 48 :=
  scan_sound 17640158315 17616721920 1 897 [(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(2146520902093,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(335,[]),(3,[]),(1365574951019,[]),(23,[]),(3,[]),(944591197685,[]),(13,[]),(3,[]),(2993267812679,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(2999914647097,[]),(3,[]),(438788872205,[]),(7,[]),(3,[]),(112177279775,[]),(11,[]),(3,[]),(2337887799113,[]),(5,[]),(3,[]),(23,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_993 : safe 17640158315 17616721920 1 993 48 :=
  scan_sound 17640158315 17616721920 1 993 [(3,[]),(5,[]),(3027779157283,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(2349794894143,[]),(3,[]),(845,[]),(5,[]),(3,[]),(1239408184253,[]),(1892136060475,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1434701782649,[]),(2811021748375,[]),(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(2692836070823,[]),(2770729913053,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1304932574051,[]),(95,[]),(3,[]),(11,[]),(1981919167723,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(292129703665,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1089 : safe 17640158315 17616721920 1 1089 48 :=
  scan_sound 17640158315 17616721920 1 1089 [(3,[]),(65,[]),(1159583294083,[]),(3,[]),(2352624132311,[]),(7,[]),(3,[]),(115,[]),(5,[]),(3,[]),(391488404243,[]),(11,[]),(3,[]),(5,[]),(65,[]),(3,[]),(19,[]),(973967891749,[]),(3,[]),(7,[]),(278416029943,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(3381278040881,[]),(3898884658639,[]),(3,[]),(13,[]),(19,[]),(3,[]),(3169634583245,[]),(5,[]),(3,[]),(7,[]),(3452065155541,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2505256018907,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1185 : safe 17640158315 17616721920 1 1185 48 :=
  scan_sound 17640158315 17616721920 1 1185 [(3,[]),(2869676480357,[]),(29,[]),(3,[]),(224803000631,[]),(5,[]),(3,[]),(11,[]),(139109072383,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(1544473883899,[]),(3,[]),(2204131332623,[]),(23,[]),(3,[]),(1960068501305,[]),(5,[]),(3,[]),(3158407366283,[]),(1235723641729,[]),(3,[]),(5,[]),(1817271007123,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(3591988991023,[]),(3,[]),(7,[]),(5,[]),(3,[]),(777973511213,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(1760872099643,[]),(2686044634033,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1281 : safe 17640158315 17616721920 1 1281 48 :=
  scan_sound 17640158315 17616721920 1 1281 [(3,[]),(2635708795589,[]),(5,[]),(3,[]),(2412695525783,[]),(95,[]),(3,[]),(5,[]),(3985144309855,[]),(3,[]),(155,[]),(2180347216009,[]),(3,[]),(3612967306205,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(2718595470233,[]),(1333685907895,[]),(3,[]),(5,[]),(2819519874529,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(4592074960031,[]),(29,[]),(3,[]),(95,[]),(37,[]),(3,[]),(3452841607835,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1377 : safe 17640158315 17616721920 1 1377 48 :=
  scan_sound 17640158315 17616721920 1 1377 [(3,[]),(7,[]),(4794830369443,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(2967602954473,[]),(3,[]),(23,[]),(5,[]),(3,[]),(4387236456143,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(268036665409,[]),(3,[]),(3687057715925,[]),(65,[]),(3,[]),(1004667057959,[]),(5,[]),(3,[]),(3521126108753,[]),(11,[]),(3,[]),(5,[]),(4463690216473,[]),(3,[]),(4514305060589,[]),(616568328811,[]),(3,[]),(31,[]),(1887522514933,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1473 : safe 17640158315 17616721920 1 1473 48 :=
  scan_sound 17640158315 17616721920 1 1473 [(3,[]),(5,[]),(7,[]),(3,[]),(1235,[]),(4514675255821,[]),(3,[]),(155,[]),(1432512828703,[]),(3,[]),(1185066180755,[]),(5,[]),(3,[]),(4360894383773,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2287077258329,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(1337311652405,[]),(5,[]),(3,[]),(11,[]),(3274316922301,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(2388507844729,[]),(3,[]),(7,[]),(155,[]),(3,[]),(3061271300447,[]),(5,[]),(3,[]),(65,[]),(7,[]),(3,[]),(5,[]),(2113300645585,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1569 : safe 17640158315 17616721920 1 1569 48 :=
  scan_sound 17640158315 17616721920 1 1569 [(3,[]),(266764973285,[]),(11,[]),(3,[]),(19,[]),(2708655262573,[]),(3,[]),(4912325564129,[]),(5,[]),(3,[]),(7,[]),(37,[]),(3,[]),(5,[]),(353512596091,[]),(3,[]),(4021146102671,[]),(7,[]),(3,[]),(335,[]),(115,[]),(3,[]),(1035173028875,[]),(5,[]),(3,[]),(747571448213,[]),(4574466071827,[]),(3,[]),(5,[]),(2309239354141,[]),(3,[]),(7,[]),(23,[]),(3,[]),(65,[]),(11,[]),(3,[]),(31,[]),(5,[]),(3,[]),(17,[]),(13,[]),(3,[]),(5,[]),(1861223181319,[]),(3,[]),(11,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1665 : safe 17640158315 17616721920 1 1665 48 :=
  scan_sound 17640158315 17616721920 1 1665 [(3,[]),(1281216555077,[]),(92852505283,[]),(3,[]),(7,[]),(5,[]),(3,[]),(23,[]),(41,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19,[]),(1464179586523,[]),(3,[]),(1289672800751,[]),(5479399868773,[]),(3,[]),(13,[]),(5,[]),(3,[]),(95,[]),(29,[]),(3,[]),(5,[]),(17,[]),(3,[]),(5199686569031,[]),(2059330408573,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1210294239491,[]),(5,[]),(3,[]),(37,[]),(4355,[]),(3,[]),(5,[]),(2185,[]),(3,[]),(17,[]),(3153334966375,[]),(3,[]),(7,[]),(2555904953233,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1761 : safe 17640158315 17616721920 1 1761 48 :=
  scan_sound 17640158315 17616721920 1 1761 [(3,[]),(41,[]),(5,[]),(3,[]),(29,[]),(7,[]),(3,[]),(5,[]),(1386889102399,[]),(3,[]),(13,[]),(127271211625,[]),(3,[]),(5552092812989,[]),(1839552115003,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7,[]),(852907604887,[]),(3,[]),(5,[]),(13,[]),(3,[]),(5787222556757,[]),(7,[]),(3,[]),(23,[]),(17,[]),(3,[]),(95,[]),(5,[]),(3,[]),(31,[]),(5430526301593,[]),(3,[]),(5,[]),(11,[]),(3,[]),(7,[]),(19,[]),(3,[]),(5228982647465,[]),(43,[]),(3,[]),(17,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1857 : safe 17640158315 17616721920 1 1857 48 :=
  scan_sound 17640158315 17616721920 1 1857 [(3,[]),(11,[]),(95,[]),(3,[]),(5,[]),(2036961099661,[]),(3,[]),(65,[]),(1972128558751,[]),(3,[]),(1069632570899,[]),(1275180677833,[]),(3,[]),(7,[]),(5,[]),(3,[]),(3489088327343,[]),(31,[]),(3,[]),(5,[]),(7,[]),(3,[]),(3102956233259,[]),(11,[]),(3,[]),(5149710571445,[]),(23,[]),(3,[]),(5538214849799,[]),(5,[]),(3,[]),(19,[]),(17,[]),(3,[]),(5,[]),(41,[]),(3,[]),(115,[]),(3495372738379,[]),(3,[]),(13,[]),(7,[]),(3,[]),(29,[]),(5,[]),(3,[]),(65,[]),(258228121681,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_1953 : safe 17640158315 17616721920 1 1953 48 :=
  scan_sound 17640158315 17616721920 1 1953 [(3,[]),(5,[]),(19,[]),(3,[]),(37,[]),(13,[]),(3,[]),(7,[]),(11,[]),(3,[]),(926877108083,[]),(5,[]),(3,[]),(5039778302333,[]),(7,[]),(3,[]),(5,[]),(2552798681989,[]),(3,[]),(11,[]),(5250645873751,[]),(3,[]),(4368026087819,[]),(201519814273,[]),(3,[]),(2020288861973,[]),(5,[]),(3,[]),(7,[]),(1609788217501,[]),(3,[]),(5,[]),(2613535487791,[]),(3,[]),(43,[]),(7,[]),(3,[]),(845,[]),(6030847309483,[]),(3,[]),(19,[]),(5,[]),(3,[]),(5004590183273,[]),(13,[]),(3,[]),(5,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_2049 : safe 17640158315 17616721920 1 2049 48 :=
  scan_sound 17640158315 17616721920 1 2049 [(3,[]),(7,[]),(65,[]),(3,[]),(11,[]),(29,[]),(3,[]),(1281011530433,[]),(5,[]),(3,[]),(115,[]),(19,[]),(3,[]),(5,[]),(31,[]),(3,[]),(7137990988655,[]),(5235635652325,[]),(3,[]),(6373687809689,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1003849350773,[]),(11,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1279603264241,[]),(436487867791,[]),(3,[]),(29,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3988286853023,[]),(65,[]),(3,[]),(5,[]),(5353663285735,[]),(3,[]),(6632227638683,[]),(335,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_2145 : safe 17640158315 17616721920 1 2145 48 :=
  scan_sound 17640158315 17616721920 1 2145 [(3,[]),(19,[]),(7,[]),(3,[]),(6058542066935,[]),(5,[]),(3,[]),(17,[]),(115,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(41,[]),(3,[]),(7,[]),(5242998413893,[]),(3,[]),(37,[]),(5,[]),(3,[]),(11,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(31,[]),(95,[]),(3,[]),(115,[]),(47,[]),(3,[]),(2395183227875,[]),(5,[]),(3,[]),(7,[]),(1667070180715,[]),(3,[]),(5,[]),(17,[]),(3,[]),(23,[]),(7,[]),(3,[]),(3213501155579,[]),(6063888147313,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_2241 : safe 17640158315 17616721920 1 2241 9 :=
  scan_sound 17640158315 17616721920 1 2241 [(3,[]),(6326622758021,[]),(5,[]),(3,[]),(13,[]),(3901539661069,[]),(3,[]),(5,[]),(37,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_129 : safe 17640158315 17616721920 2 129 48 :=
  scan_sound 17640158315 17616721920 2 129 [(3,[]),(6724742023063,[]),(7,[]),(3,[]),(4756858826911,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(31184271561823,[]),(3,[]),(5,[]),(75500033948887,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(14448195713599,[]),(13,[]),(3,[]),(44845352526199,[]),(5,[]),(3,[]),(20705147978167,[]),(64486159273351,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(59475554613967,[]),(3,[]),(95,[]),(45651100556287,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(135242424625039,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_225 : safe 17640158315 17616721920 2 225 48 :=
  scan_sound 17640158315 17616721920 2 225 [(3,[]),(141543438110167,[]),(94702681695847,[]),(3,[]),(24534377846623,[]),(5,[]),(3,[]),(95,[]),(148666715658799,[]),(3,[]),(5,[]),(13,[]),(3,[]),(129080146593703,[]),(11,[]),(3,[]),(17189147284303,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(36588906391087,[]),(3,[]),(5,[]),(95,[]),(3,[]),(105011786291647,[]),(53702907222631,[]),(3,[]),(7,[]),(17,[]),(3,[]),(55242063954151,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(302959232226487,[]),(3,[]),(95,[]),(84517123641343,[]),(3,[]),(43221445694743,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_321 : safe 17640158315 17616721920 2 321 25 :=
  scan_sound 17640158315 17616721920 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(295950136295815,[]),(3,[]),(5,[]),(135209240737519,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(268438120684735,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 17640158315 17616721920 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=1065) (join (join (join (join z_2_1_2_1_1_1_129 z_2_1_2_1_1_1_225) (join z_2_1_2_1_1_1_321 (join z_2_1_2_1_1_1_417 z_2_1_2_1_1_1_513))) (join (join z_2_1_2_1_1_1_609 (join z_2_1_2_1_1_1_705 z_2_1_2_1_1_1_801)) (join z_2_1_2_1_1_1_897 (join z_2_1_2_1_1_1_993 z_2_1_2_1_1_1_1089)))) (join (join (join z_2_1_2_1_1_1_1185 (join z_2_1_2_1_1_1_1281 z_2_1_2_1_1_1_1377)) (join z_2_1_2_1_1_1_1473 (join z_2_1_2_1_1_1_1569 z_2_1_2_1_1_1_1665))) (join (join z_2_1_2_1_1_1_1761 (join z_2_1_2_1_1_1_1857 z_2_1_2_1_1_1_1953)) (join z_2_1_2_1_1_1_2049 (join z_2_1_2_1_1_1_2145 z_2_1_2_1_1_1_2241))))) (by decide)
  · exact block (n:=121) (join z_2_1_2_1_1_2_129 (join z_2_1_2_1_1_2_225 z_2_1_2_1_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 263285945 259069440 [67] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6493340833303 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [67] := branch (takeCase (fun _ _ _ _ => wide 3542778385 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 67] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [67] := branch (takeCase (fun _ _ _ _ => wide 1415584649 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [67] := branch (takeCase (fun _ _ _ _ => wide 778453413719 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 67] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [67] := branch (takeCase (fun _ _ _ _ => wide 1451306018143 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 67] := branch (takeCase row_2_1_4_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 31, 67] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_129 : safe 14572304695 14564855808 1 129 48 :=
  scan_sound 14572304695 14564855808 1 129 [(3,[]),(1915346415457,[]),(7,[]),(3,[]),(23,[]),(52717495625,[]),(3,[]),(11,[]),(5,[]),(3,[]),(114476883031,[]),(19,[]),(3,[]),(5,[]),(138515535935,[]),(3,[]),(7,[]),(1955364104705,[]),(3,[]),(1286862615973,[]),(13,[]),(3,[]),(2057021568655,[]),(5,[]),(3,[]),(351111520849,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2411750283037,[]),(1594822317155,[]),(3,[]),(400209004615,[]),(349198675781,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(955282696433,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1413581989565,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_225 : safe 14572304695 14564855808 1 225 48 :=
  scan_sound 14572304695 14564855808 1 225 [(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(491128796557,[]),(228753479891,[]),(3,[]),(5,[]),(13,[]),(3,[]),(2055275845753,[]),(11,[]),(3,[]),(2315704990627,[]),(7,[]),(3,[]),(32957028997,[]),(5,[]),(3,[]),(142026863215,[]),(1578546086189,[]),(3,[]),(5,[]),(889934274263,[]),(3,[]),(3347901106459,[]),(1015479785753,[]),(3,[]),(7,[]),(17,[]),(3,[]),(4169978391079,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(297517329617,[]),(3,[]),(13,[]),(3201807166139,[]),(3,[]),(757607308639,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_321 : safe 14572304695 14564855808 1 321 48 :=
  scan_sound 14572304695 14564855808 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(817704909065,[]),(3,[]),(5,[]),(169,[]),(3,[]),(11,[]),(7,[]),(3,[]),(4246352671321,[]),(147781558271,[]),(3,[]),(3216114518659,[]),(5,[]),(3,[]),(987128457061,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(1687223764151,[]),(3,[]),(13,[]),(95,[]),(3,[]),(655118486749,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1067641003247,[]),(3,[]),(67,[]),(13,[]),(3,[]),(11,[]),(487267803035,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_417 : safe 14572304695 14564855808 1 417 48 :=
  scan_sound 14572304695 14564855808 1 417 [(3,[]),(42794622721,[]),(2249045892263,[]),(3,[]),(5,[]),(7,[]),(3,[]),(5318609212237,[]),(31,[]),(3,[]),(19,[]),(1158390774389,[]),(3,[]),(803503658041,[]),(5,[]),(3,[]),(1037417066851,[]),(11,[]),(3,[]),(5,[]),(5516641850123,[]),(3,[]),(6226463552047,[]),(1733787553517,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(742750192573,[]),(13,[]),(3,[]),(5,[]),(6734978055653,[]),(3,[]),(2444258988073,[]),(17,[]),(3,[]),(7,[]),(999724420241,[]),(3,[]),(792093916597,[]),(5,[]),(3,[]),(329672520991,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_513 : safe 14572304695 14564855808 1 513 48 :=
  scan_sound 14572304695 14564855808 1 513 [(3,[]),(5,[]),(11,[]),(3,[]),(1188925838923,[]),(3326220692681,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(6501124630463,[]),(3,[]),(5,[]),(333130750337,[]),(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(1758521639377,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(7082940129251,[]),(3,[]),(7,[]),(11,[]),(3,[]),(6458337705481,[]),(19,[]),(3,[]),(5278154178739,[]),(5,[]),(3,[]),(244395617941,[]),(6625800352091,[]),(3,[]),(5,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_609 : safe 14572304695 14564855808 1 609 48 :=
  scan_sound 14572304695 14564855808 1 609 [(3,[]),(13,[]),(1692590934119,[]),(3,[]),(1049545645867,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(5260593030197,[]),(3,[]),(5,[]),(7,[]),(3,[]),(409977071395,[]),(23,[]),(3,[]),(7758748450309,[]),(11,[]),(3,[]),(8328490357231,[]),(5,[]),(3,[]),(1156770254257,[]),(5428947773015,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(4980728602307,[]),(3,[]),(1973443527079,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(2856800783441,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_705 : safe 14572304695 14564855808 1 705 48 :=
  scan_sound 14572304695 14564855808 1 705 [(3,[]),(7,[]),(1837618696775,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1499250559981,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(694247075711,[]),(3,[]),(11,[]),(1636764803393,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(1300075523981,[]),(3,[]),(5,[]),(4408420338743,[]),(3,[]),(9829289318779,[]),(7,[]),(3,[]),(13,[]),(492119971235,[]),(3,[]),(10798627355527,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(7547428894769,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_801 : safe 14572304695 14564855808 1 801 48 :=
  scan_sound 14572304695 14564855808 1 801 [(3,[]),(11,[]),(5,[]),(3,[]),(1658145110251,[]),(5562573641321,[]),(3,[]),(5,[]),(19,[]),(3,[]),(7790319336823,[]),(1286292860405,[]),(3,[]),(23,[]),(1020613568351,[]),(3,[]),(7,[]),(5,[]),(3,[]),(644032413637,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(7049033525783,[]),(3,[]),(13,[]),(385148206169,[]),(3,[]),(1941718232893,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(3469576351823,[]),(3,[]),(939674743123,[]),(13,[]),(3,[]),(6649375732021,[]),(7,[]),(3,[]),(19,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_897 : safe 14572304695 14564855808 1 897 48 :=
  scan_sound 14572304695 14564855808 1 897 [(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(8387544134729,[]),(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(67,[]),(3,[]),(13608947922319,[]),(23,[]),(3,[]),(10698126680401,[]),(13,[]),(3,[]),(11381511871291,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(10922694620741,[]),(3,[]),(9699310634377,[]),(7,[]),(3,[]),(8215310801971,[]),(11,[]),(3,[]),(11915076043285,[]),(5,[]),(3,[]),(23,[]),(31,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_993 : safe 14572304695 14564855808 1 993 48 :=
  scan_sound 14572304695 14564855808 1 993 [(3,[]),(5,[]),(79633539047,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(2924621754323,[]),(3,[]),(169,[]),(5,[]),(3,[]),(967985612665,[]),(14669179412255,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11172517388677,[]),(11923119632459,[]),(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(20009119771,[]),(7354810255385,[]),(3,[]),(5,[]),(7,[]),(3,[]),(438278756647,[]),(19,[]),(3,[]),(11,[]),(1114710278159,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(7423910812829,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1089 : safe 14572304695 14564855808 1 1089 48 :=
  scan_sound 14572304695 14564855808 1 1089 [(3,[]),(13,[]),(4510962518471,[]),(3,[]),(3129214931851,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(434675060503,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(14369885311169,[]),(3,[]),(7,[]),(2658635888939,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(1874970338269,[]),(9436145770787,[]),(3,[]),(13,[]),(19,[]),(3,[]),(13493632710985,[]),(5,[]),(3,[]),(7,[]),(12170287921073,[]),(3,[]),(5,[]),(11,[]),(3,[]),(15665977535551,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1185 : safe 14572304695 14564855808 1 1185 48 :=
  scan_sound 14572304695 14564855808 1 1185 [(3,[]),(8329221520897,[]),(29,[]),(3,[]),(8095704919147,[]),(5,[]),(3,[]),(11,[]),(5753337675155,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(13596792526559,[]),(3,[]),(6481314285667,[]),(23,[]),(3,[]),(15218084356933,[]),(5,[]),(3,[]),(1492525723951,[]),(10099314918893,[]),(3,[]),(5,[]),(10330416697751,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(1800504332291,[]),(3,[]),(7,[]),(5,[]),(3,[]),(2459194466089,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(18422696162335,[]),(671362536029,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1281 : safe 14572304695 14564855808 1 1281 48 :=
  scan_sound 14572304695 14564855808 1 1281 [(3,[]),(3936338009569,[]),(5,[]),(3,[]),(1826031910219,[]),(19,[]),(3,[]),(5,[]),(12171784984691,[]),(3,[]),(31,[]),(3306648265301,[]),(3,[]),(3315651095833,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(3822541553701,[]),(11340246463211,[]),(3,[]),(5,[]),(17618438858957,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(6172664125363,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(18802041918463,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1377 : safe 14572304695 14564855808 1 1377 48 :=
  scan_sound 14572304695 14564855808 1 1377 [(3,[]),(7,[]),(10878366463847,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(2337572014901,[]),(3,[]),(23,[]),(5,[]),(3,[]),(3416560721443,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(15422034015149,[]),(3,[]),(12688583019697,[]),(65,[]),(3,[]),(2881901269915,[]),(5,[]),(3,[]),(1762065268861,[]),(11,[]),(3,[]),(5,[]),(5671930402469,[]),(3,[]),(3494673138409,[]),(20208873865103,[]),(3,[]),(31,[]),(1425769712465,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1473 : safe 14572304695 14564855808 1 1473 48 :=
  scan_sound 14572304695 14564855808 1 1473 [(3,[]),(5,[]),(7,[]),(3,[]),(247,[]),(10344437026697,[]),(3,[]),(31,[]),(3530222810675,[]),(3,[]),(12929212847767,[]),(5,[]),(3,[]),(1138284878041,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(11282000064997,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(21438808940689,[]),(5,[]),(3,[]),(11,[]),(2467664351609,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(12884008303493,[]),(3,[]),(7,[]),(155,[]),(3,[]),(6812592764275,[]),(5,[]),(3,[]),(65,[]),(7,[]),(3,[]),(5,[]),(12408059154173,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1569 : safe 14572304695 14564855808 1 1569 48 :=
  scan_sound 14572304695 14564855808 1 1569 [(3,[]),(21841453231489,[]),(11,[]),(3,[]),(19,[]),(2586097706345,[]),(3,[]),(882347894221,[]),(5,[]),(3,[]),(7,[]),(37,[]),(3,[]),(5,[]),(14965878277727,[]),(3,[]),(15958270473187,[]),(7,[]),(3,[]),(67,[]),(115,[]),(3,[]),(18032240603311,[]),(5,[]),(3,[]),(2001755552881,[]),(19069997619479,[]),(3,[]),(5,[]),(10978223008601,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(11,[]),(3,[]),(31,[]),(5,[]),(3,[]),(17,[]),(13,[]),(3,[]),(5,[]),(3687493719803,[]),(3,[]),(11,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1665 : safe 14572304695 14564855808 1 1665 48 :=
  scan_sound 14572304695 14564855808 1 1665 [(3,[]),(15496299834721,[]),(98848251143,[]),(3,[]),(7,[]),(5,[]),(3,[]),(23,[]),(41,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19,[]),(20293834823231,[]),(3,[]),(1398905139907,[]),(2114271078401,[]),(3,[]),(13,[]),(5,[]),(3,[]),(95,[]),(29,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13603060015675,[]),(11943884311865,[]),(3,[]),(11,[]),(7,[]),(3,[]),(9761471505991,[]),(5,[]),(3,[]),(37,[]),(871,[]),(3,[]),(5,[]),(437,[]),(3,[]),(17,[]),(24638560730075,[]),(3,[]),(7,[]),(4875998336189,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1761 : safe 14572304695 14564855808 1 1761 48 :=
  scan_sound 14572304695 14564855808 1 1761 [(3,[]),(41,[]),(5,[]),(3,[]),(29,[]),(7,[]),(3,[]),(5,[]),(3645206464211,[]),(3,[]),(13,[]),(14631930199733,[]),(3,[]),(342670308985,[]),(1745788968479,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7,[]),(20549184755531,[]),(3,[]),(5,[]),(13,[]),(3,[]),(4457819900977,[]),(7,[]),(3,[]),(23,[]),(17,[]),(3,[]),(19,[]),(5,[]),(3,[]),(31,[]),(19979093252645,[]),(3,[]),(5,[]),(11,[]),(3,[]),(7,[]),(19,[]),(3,[]),(23183679103477,[]),(43,[]),(3,[]),(17,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1857 : safe 14572304695 14564855808 1 1857 48 :=
  scan_sound 14572304695 14564855808 1 1857 [(3,[]),(11,[]),(19,[]),(3,[]),(5,[]),(25511129831177,[]),(3,[]),(13,[]),(12555054313907,[]),(3,[]),(11899270782487,[]),(3641067532181,[]),(3,[]),(7,[]),(5,[]),(3,[]),(196344977539,[]),(31,[]),(3,[]),(5,[]),(7,[]),(3,[]),(21860899365967,[]),(11,[]),(3,[]),(25732236443665,[]),(23,[]),(3,[]),(8325410989051,[]),(5,[]),(3,[]),(19,[]),(17,[]),(3,[]),(5,[]),(41,[]),(3,[]),(23,[]),(1637104188143,[]),(3,[]),(13,[]),(7,[]),(3,[]),(29,[]),(5,[]),(3,[]),(65,[]),(5746833062525,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_1953 : safe 14572304695 14564855808 1 1953 48 :=
  scan_sound 14572304695 14564855808 1 1953 [(3,[]),(5,[]),(19,[]),(3,[]),(37,[]),(13,[]),(3,[]),(7,[]),(11,[]),(3,[]),(16291858748407,[]),(5,[]),(3,[]),(1568464302649,[]),(7,[]),(3,[]),(5,[]),(13249189076897,[]),(3,[]),(11,[]),(9989511422219,[]),(3,[]),(1227438166063,[]),(3321363528941,[]),(3,[]),(8655633562609,[]),(5,[]),(3,[]),(7,[]),(24726903530201,[]),(3,[]),(5,[]),(7748410214147,[]),(3,[]),(43,[]),(7,[]),(3,[]),(169,[]),(3770934562511,[]),(3,[]),(19,[]),(5,[]),(3,[]),(3267007237045,[]),(13,[]),(3,[]),(5,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2049 : safe 14572304695 14564855808 1 2049 48 :=
  scan_sound 14572304695 14564855808 1 2049 [(3,[]),(7,[]),(13,[]),(3,[]),(11,[]),(29,[]),(3,[]),(10661863533613,[]),(5,[]),(3,[]),(115,[]),(19,[]),(3,[]),(5,[]),(31,[]),(3,[]),(21454817263171,[]),(20478782379905,[]),(3,[]),(19622699910949,[]),(95,[]),(3,[]),(7,[]),(5,[]),(3,[]),(5732343594961,[]),(11,[]),(3,[]),(5,[]),(7,[]),(3,[]),(22501074702493,[]),(16847830511075,[]),(3,[]),(29,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(150527069875,[]),(13,[]),(3,[]),(5,[]),(26214580674395,[]),(3,[]),(10064819524351,[]),(67,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2145 : safe 14572304695 14564855808 1 2145 48 :=
  scan_sound 14572304695 14564855808 1 2145 [(3,[]),(19,[]),(7,[]),(3,[]),(29758057696555,[]),(5,[]),(3,[]),(17,[]),(23,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(41,[]),(3,[]),(7,[]),(5535494838113,[]),(3,[]),(37,[]),(5,[]),(3,[]),(11,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(31,[]),(19,[]),(3,[]),(23,[]),(47,[]),(3,[]),(23176608890791,[]),(5,[]),(3,[]),(7,[]),(29856833748623,[]),(3,[]),(5,[]),(17,[]),(3,[]),(23,[]),(7,[]),(3,[]),(11052564663007,[]),(3127918968605,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2241 : safe 14572304695 14564855808 1 2241 48 :=
  scan_sound 14572304695 14564855808 1 2241 [(3,[]),(28561137505441,[]),(5,[]),(3,[]),(13,[]),(10882083233417,[]),(3,[]),(5,[]),(37,[]),(3,[]),(7,[]),(31,[]),(3,[]),(22634949511129,[]),(2163783675263,[]),(3,[]),(29600433341443,[]),(5,[]),(3,[]),(43,[]),(22580054381483,[]),(3,[]),(5,[]),(13,[]),(3,[]),(29,[]),(31,[]),(3,[]),(15395104016251,[]),(11,[]),(3,[]),(7,[]),(5,[]),(3,[]),(6555781699975,[]),(4256461636229,[]),(3,[]),(5,[]),(7,[]),(3,[]),(11,[]),(23,[]),(3,[]),(13,[]),(17,[]),(3,[]),(3668327873215,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2337 : safe 14572304695 14564855808 1 2337 48 :=
  scan_sound 14572304695 14564855808 1 2337 [(3,[]),(65,[]),(6559642178087,[]),(3,[]),(5,[]),(24064164672617,[]),(3,[]),(9557389679821,[]),(13,[]),(3,[]),(28473218571127,[]),(7,[]),(3,[]),(17,[]),(5,[]),(3,[]),(23,[]),(21556423421729,[]),(3,[]),(5,[]),(17669008995467,[]),(3,[]),(9460532113327,[]),(24546770090093,[]),(3,[]),(7,[]),(1961793472535,[]),(3,[]),(19,[]),(5,[]),(3,[]),(2802542419261,[]),(7,[]),(3,[]),(5,[]),(29,[]),(3,[]),(67,[]),(19,[]),(3,[]),(403,[]),(41,[]),(3,[]),(31309156908853,[]),(5,[]),(3,[]),(7,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2433 : safe 14572304695 14564855808 1 2433 48 :=
  scan_sound 14572304695 14564855808 1 2433 [(3,[]),(5,[]),(23,[]),(3,[]),(30135224334283,[]),(7,[]),(3,[]),(9864407869357,[]),(31,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3300216918937,[]),(23,[]),(3,[]),(5,[]),(3404687722241,[]),(3,[]),(7,[]),(33146614689131,[]),(3,[]),(23700737233807,[]),(37,[]),(3,[]),(13,[]),(5,[]),(3,[]),(19,[]),(47,[]),(3,[]),(5,[]),(11,[]),(3,[]),(41,[]),(33522206262341,[]),(3,[]),(23,[]),(13,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2529 : safe 14572304695 14564855808 1 2529 48 :=
  scan_sound 14572304695 14564855808 1 2529 [(3,[]),(11712463803457,[]),(17,[]),(3,[]),(43,[]),(7162806269993,[]),(3,[]),(3443853056653,[]),(5,[]),(3,[]),(2636079542071,[]),(23738848601525,[]),(3,[]),(5,[]),(16959912262943,[]),(3,[]),(13,[]),(11,[]),(3,[]),(17,[]),(7,[]),(3,[]),(31,[]),(5,[]),(3,[]),(3076381674289,[]),(29,[]),(3,[]),(5,[]),(13,[]),(3,[]),(28364644139773,[]),(75352545347,[]),(3,[]),(7,[]),(23,[]),(3,[]),(19,[]),(5,[]),(3,[]),(6354090626323,[]),(7,[]),(3,[]),(5,[]),(5161118769083,[]),(3,[]),(437,[]),(43,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2625 : safe 14572304695 14564855808 1 2625 48 :=
  scan_sound 14572304695 14564855808 1 2625 [(3,[]),(37,[]),(11,[]),(3,[]),(22544975765899,[]),(5,[]),(3,[]),(7,[]),(19,[]),(3,[]),(5,[]),(372199528085,[]),(3,[]),(11,[]),(7,[]),(3,[]),(33487673855875,[]),(95,[]),(3,[]),(5342557076581,[]),(5,[]),(3,[]),(17,[]),(21265208113421,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(25640959678457,[]),(3,[]),(14243199128029,[]),(2444583546659,[]),(3,[]),(37901644058887,[]),(5,[]),(3,[]),(5976885335881,[]),(37,[]),(3,[]),(5,[]),(7344621024689,[]),(3,[]),(34452374563285,[]),(23,[]),(3,[]),(11,[]),(3064089497981,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2721 : safe 14572304695 14564855808 1 2721 48 :=
  scan_sound 14572304695 14564855808 1 2721 [(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(27521524931561,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31014540575479,[]),(13,[]),(3,[]),(41,[]),(6134040736991,[]),(3,[]),(574685460067,[]),(5,[]),(3,[]),(31,[]),(11,[]),(3,[]),(5,[]),(15877277807597,[]),(3,[]),(17,[]),(47,[]),(3,[]),(29074153852891,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(6995154834149,[]),(3,[]),(5,[]),(31787311492559,[]),(3,[]),(36440838216403,[]),(10582030829969,[]),(3,[]),(7,[]),(53,[]),(3,[]),(29,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_2817 : safe 14572304695 14564855808 1 2817 11 :=
  scan_sound 14572304695 14564855808 1 2817 [(3,[]),(7065071639521,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(19,[]),(13,[]),(3,[]),(40074592956631,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_129 : safe 14572304695 14564855808 2 129 48 :=
  scan_sound 14572304695 14564855808 2 129 [(3,[]),(36856701686603,[]),(7,[]),(3,[]),(22610400295859,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(137770591108211,[]),(3,[]),(5,[]),(114636965998475,[]),(3,[]),(7,[]),(1273,[]),(3,[]),(228822288225491,[]),(13,[]),(3,[]),(384125275987883,[]),(5,[]),(3,[]),(328235063798507,[]),(374902818030203,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5239,[]),(76454059805219,[]),(3,[]),(19,[]),(439310009637779,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(287034580762595,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_225 : safe 14572304695 14564855808 2 225 48 :=
  scan_sound 14572304695 14564855808 2 225 [(3,[]),(142375171708043,[]),(467798321035739,[]),(3,[]),(257107991812979,[]),(5,[]),(3,[]),(19,[]),(369224153503235,[]),(3,[]),(5,[]),(13,[]),(3,[]),(35056279800347,[]),(11,[]),(3,[]),(181899973716131,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(777513890722307,[]),(3,[]),(5,[]),(19,[]),(3,[]),(140246492536403,[]),(1073057142498779,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1126490055551579,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(735029559042539,[]),(3,[]),(19,[]),(1189282776661907,[]),(3,[]),(256935819348683,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_321 : safe 14572304695 14564855808 2 321 34 :=
  scan_sound 14572304695 14564855808 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1045006101175931,[]),(3,[]),(5,[]),(1091206801990595,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(908118020216147,[]),(19,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(13,[]),(3,[]),(13,[]),(1252448082897179,[]),(3,[]),(872987566069667,[]),(5,[]),(3,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 14572304695 14564855808 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=1355) (join (join (join (join z_2_2_1_1_1_1_129 (join z_2_2_1_1_1_1_225 z_2_2_1_1_1_1_321)) (join (join z_2_2_1_1_1_1_417 z_2_2_1_1_1_1_513) (join z_2_2_1_1_1_1_609 z_2_2_1_1_1_1_705))) (join (join z_2_2_1_1_1_1_801 (join z_2_2_1_1_1_1_897 z_2_2_1_1_1_1_993)) (join (join z_2_2_1_1_1_1_1089 z_2_2_1_1_1_1_1185) (join z_2_2_1_1_1_1_1281 z_2_2_1_1_1_1_1377)))) (join (join (join z_2_2_1_1_1_1_1473 (join z_2_2_1_1_1_1_1569 z_2_2_1_1_1_1_1665)) (join (join z_2_2_1_1_1_1_1761 z_2_2_1_1_1_1_1857) (join z_2_2_1_1_1_1_1953 z_2_2_1_1_1_1_2049))) (join (join (join z_2_2_1_1_1_1_2145 z_2_2_1_1_1_1_2241) (join z_2_2_1_1_1_1_2337 z_2_2_1_1_1_1_2433)) (join (join z_2_2_1_1_1_1_2529 z_2_2_1_1_1_1_2625) (join z_2_2_1_1_1_1_2721 z_2_2_1_1_1_1_2817))))) (by decide)
  · exact block (n:=130) (join z_2_2_1_1_1_2_129 (join z_2_2_1_1_1_2_225 z_2_2_1_1_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 217497085 214189056 [67] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => common 31 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 12720583327691 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 67] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 67] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 67] := branch (takeCase row_2_2_3_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 31, 67] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [67] := branch (takeCase (fun _ _ _ _ => wide 16774232369 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 67] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (capEnd (by decide))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 67] := branch (takeCase row_2_3_2_1 (capEnd (by decide)))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 67] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 67] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [67] := branch (takeCase (fun _ _ _ _ => wide 2836122473003 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 67] := branch (takeCase row_2_4_1_1 (capEnd (by decide)))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 67] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 67] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [67] := branch (takeCase (fun _ _ _ _ => wide 12495136733321 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 67] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 67] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 31, 67] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_129 : safe 9970524265 9943449600 1 129 48 :=
  scan_sound 9970524265 9943449600 1 129 [(3,[]),(224814794047,[]),(7,[]),(3,[]),(115,[]),(172502614103,[]),(3,[]),(11,[]),(5,[]),(3,[]),(115011879433,[]),(95,[]),(3,[]),(5,[]),(89213835041,[]),(3,[]),(7,[]),(225772613279,[]),(3,[]),(177923623291,[]),(13,[]),(3,[]),(254105316049,[]),(5,[]),(3,[]),(215724140623,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(359475122947,[]),(27976798589,[]),(3,[]),(7582411801,[]),(360933381083,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(347003913647,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(149224114019,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_225 : safe 9970524265 9943449600 1 225 48 :=
  scan_sound 9970524265 9943449600 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(39250541203,[]),(173033476877,[]),(3,[]),(5,[]),(13,[]),(3,[]),(37183867687,[]),(11,[]),(3,[]),(492290634301,[]),(7,[]),(3,[]),(510232162459,[]),(5,[]),(3,[]),(192120126193,[]),(488066446067,[]),(3,[]),(5,[]),(434834698121,[]),(3,[]),(83193163717,[]),(7709617799,[]),(3,[]),(7,[]),(17,[]),(3,[]),(576048911929,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(599568084431,[]),(3,[]),(65,[]),(446846013989,[]),(3,[]),(324734338561,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_321 : safe 9970524265 9943449600 1 321 48 :=
  scan_sound 9970524265 9943449600 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(636507636887,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(587397766471,[]),(482739464033,[]),(3,[]),(691428134749,[]),(5,[]),(3,[]),(305987448763,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(659685848489,[]),(3,[]),(13,[]),(95,[]),(3,[]),(282950153539,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(175691563121,[]),(3,[]),(335,[]),(13,[]),(3,[]),(11,[]),(231918758213,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_417 : safe 9970524265 9943449600 1 417 48 :=
  scan_sound 9970524265 9943449600 1 417 [(3,[]),(728349923743,[]),(751937901497,[]),(3,[]),(5,[]),(7,[]),(3,[]),(783429006547,[]),(155,[]),(3,[]),(19,[]),(746176005803,[]),(3,[]),(243549939559,[]),(5,[]),(3,[]),(380983006333,[]),(11,[]),(3,[]),(5,[]),(397368597461,[]),(3,[]),(690257081137,[]),(460161006899,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(221857729123,[]),(13,[]),(3,[]),(5,[]),(146244725051,[]),(3,[]),(228391985527,[]),(17,[]),(3,[]),(7,[]),(656455443983,[]),(3,[]),(935171017579,[]),(5,[]),(3,[]),(547054274113,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_513 : safe 9970524265 9943449600 1 513 48 :=
  scan_sound 9970524265 9943449600 1 513 [(3,[]),(5,[]),(11,[]),(3,[]),(636965224597,[]),(77148678359,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(396029089697,[]),(3,[]),(5,[]),(157063294751,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(152091031759,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(126108153341,[]),(3,[]),(7,[]),(11,[]),(3,[]),(382157479831,[]),(19,[]),(3,[]),(715006514989,[]),(5,[]),(3,[]),(1087362246283,[]),(493377474437,[]),(3,[]),(5,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_609 : safe 9970524265 9943449600 1 609 48 :=
  scan_sound 9970524265 9943449600 1 609 [(3,[]),(13,[]),(482655092729,[]),(3,[]),(795859895221,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(726811374827,[]),(3,[]),(5,[]),(7,[]),(3,[]),(829538457277,[]),(115,[]),(3,[]),(811352030491,[]),(11,[]),(3,[]),(338159864689,[]),(5,[]),(3,[]),(229520513263,[]),(205082114057,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(947837141789,[]),(3,[]),(1009705504441,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(162459893327,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_705 : safe 9970524265 9943449600 1 705 48 :=
  scan_sound 9970524265 9943449600 1 705 [(3,[]),(7,[]),(960986341913,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1261026107443,[]),(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(1273111848929,[]),(3,[]),(11,[]),(1445573361503,[]),(3,[]),(155,[]),(5,[]),(3,[]),(7,[]),(1144037212307,[]),(3,[]),(5,[]),(92260277801,[]),(3,[]),(173261970277,[]),(7,[]),(3,[]),(13,[]),(193560082493,[]),(3,[]),(1165941154009,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(695169973871,[]),(3,[]),(7,[]),(13,[]),(3,[]),(95,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_801 : safe 9970524265 9943449600 1 801 48 :=
  scan_sound 9970524265 9943449600 1 801 [(3,[]),(11,[]),(5,[]),(3,[]),(444191015413,[]),(134135087927,[]),(3,[]),(5,[]),(19,[]),(3,[]),(1213694588137,[]),(1451335549739,[]),(3,[]),(115,[]),(720455375873,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1111384019803,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(269513215049,[]),(3,[]),(65,[]),(1461946651463,[]),(3,[]),(1127928499939,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(106584516881,[]),(3,[]),(1749828430477,[]),(65,[]),(3,[]),(4172695531,[]),(7,[]),(3,[]),(19,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_897 : safe 9970524265 9943449600 1 897 48 :=
  scan_sound 9970524265 9943449600 1 897 [(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(1770993307991,[]),(3,[]),(95,[]),(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(155,[]),(7,[]),(3,[]),(5,[]),(335,[]),(3,[]),(1818252463057,[]),(23,[]),(3,[]),(421243406671,[]),(13,[]),(3,[]),(50285089189,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(157592087771,[]),(3,[]),(729742936087,[]),(7,[]),(3,[]),(253801442221,[]),(11,[]),(3,[]),(1756418048779,[]),(5,[]),(3,[]),(23,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_993 : safe 9970524265 9943449600 1 993 48 :=
  scan_sound 9970524265 9943449600 1 993 [(3,[]),(5,[]),(1321070786681,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(1820029926413,[]),(3,[]),(845,[]),(5,[]),(3,[]),(151829576743,[]),(56289303617,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1064774896027,[]),(797522634389,[]),(3,[]),(17,[]),(65,[]),(3,[]),(7,[]),(5,[]),(3,[]),(892478376133,[]),(1404830834567,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1541159929657,[]),(95,[]),(3,[]),(11,[]),(121994899793,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(343125147011,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1089 : safe 9970524265 9943449600 1 1089 8 :=
  scan_sound 9970524265 9943449600 1 1089 [(3,[]),(65,[]),(1270289087129,[]),(3,[]),(1988633930581,[]),(7,[]),(3,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_129 : safe 9970524265 9943449600 2 129 48 :=
  scan_sound 9970524265 9943449600 2 129 [(3,[]),(3177471775637,[]),(7,[]),(3,[]),(30499695070253,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(11861020119917,[]),(3,[]),(5,[]),(33883271757653,[]),(3,[]),(7,[]),(6365,[]),(3,[]),(24056818374413,[]),(13,[]),(3,[]),(56992091554613,[]),(5,[]),(3,[]),(37656048898037,[]),(45151741395557,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(68860223308733,[]),(3,[]),(95,[]),(39501372794957,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(79402306827773,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_225 : safe 9970524265 9943449600 2 225 48 :=
  scan_sound 9970524265 9943449600 2 225 [(3,[]),(100364366023253,[]),(98870393325317,[]),(3,[]),(34820942439533,[]),(5,[]),(3,[]),(95,[]),(72458428920797,[]),(3,[]),(5,[]),(13,[]),(3,[]),(96121676889797,[]),(11,[]),(3,[]),(102552696370493,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(31299069110237,[]),(3,[]),(5,[]),(95,[]),(3,[]),(136275881467277,[]),(125488539618053,[]),(3,[]),(7,[]),(17,[]),(3,[]),(11169281205893,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(48604588873973,[]),(3,[]),(95,[]),(68192296129613,[]),(3,[]),(143794139896853,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_321 : safe 9970524265 9943449600 2 321 48 :=
  scan_sound 9970524265 9943449600 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(189744889038437,[]),(3,[]),(5,[]),(189830414544413,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(18281876113037,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(183266945499077,[]),(3,[]),(82334396687933,[]),(5,[]),(3,[]),(236681709615557,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(216272666433437,[]),(13,[]),(3,[]),(11,[]),(80636643362957,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_417 : safe 9970524265 9943449600 2 417 6 :=
  scan_sound 9970524265 9943449600 2 417 [(3,[]),(65,[]),(25162053240197,[]),(3,[]),(5,[]),(7,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 9970524265 9943449600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=488) (join (join (join z_3_1_1_1_1_1_129 z_3_1_1_1_1_1_225) (join z_3_1_1_1_1_1_321 (join z_3_1_1_1_1_1_417 z_3_1_1_1_1_1_513))) (join (join z_3_1_1_1_1_1_609 (join z_3_1_1_1_1_1_705 z_3_1_1_1_1_1_801)) (join z_3_1_1_1_1_1_897 (join z_3_1_1_1_1_1_993 z_3_1_1_1_1_1_1089)))) (by decide)
  · exact block (n:=150) (join (join z_3_1_1_1_1_2_129 z_3_1_1_1_1_2_225) (join z_3_1_1_1_1_2_321 z_3_1_1_1_1_2_417)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 148813795 146227200 [67] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 265585624853 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [67] := branch (takeCase (fun _ _ _ _ => wide 23875675427 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 67] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [67] := branch (takeCase (fun _ _ _ _ => wide 36054961099 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 67] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (capEnd (by decide))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [67] := branch (takeCase (fun _ _ _ _ => wide 12883684973 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 67] := branch (takeCase row_3_1_3_1 (capEnd (by decide)))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [67] := branch (takeCase (fun _ _ _ _ => wide 16690993378331 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 67] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 31, 67] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [67] := branch (takeCase (fun _ _ _ _ => wide 28659653999 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 67] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (capEnd (by decide))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 67] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 67] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 67] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 67] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 67] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 67] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 67] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 67] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 67] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [67] := branch (takeCase (fun _ _ _ _ => wide 383922161 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [67] := branch (takeCase (fun _ _ _ _ => wide 293969099759 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [67] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 67] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [67] := branch (takeCase (fun _ _ _ _ => wide 66712014135 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 67] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [67] := branch (takeCase (fun _ _ _ _ => wide 11502597844961 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 67] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 67] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [67] := branch (takeCase (fun _ _ _ _ => wide 1060706556011 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 67] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 67] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 67] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [67] := branch (takeCase (fun _ _ _ _ => abundantPrefix (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 67] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 67] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 67] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [67] := branch (takeCase (fun _ _ _ _ => wide 79871447669 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [67] := branch (takeCase (fun _ _ _ _ => wide 2123870797547 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 67] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [67] := branch (takeCase (fun _ _ _ _ => wide 2803090705747 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 67] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 67] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [67] := branch (takeCase (fun _ _ _ _ => wide 15606333228119 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 67] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 67] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 67] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [67] := branch (takeCase (fun _ _ _ _ => wide 890132503049 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 67] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 67] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 67] := branch (takeCase row_6_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 31, 67] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (capEnd (by decide))))))))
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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 67, 69, 93, 95, 115, 155, 195, 201, 247, 285, 299, 335, 345, 403, 437, 465, 589, 713, 741, 871, 897, 1005, 1209, 1235, 1273, 1311, 1495, 1541, 1767, 2015, 2077, 2139, 2185, 2613, 2945, 3565, 3705, 3819, 4355, 4485, 4623, 5681, 6045, 6231, 6365, 6555, 7657, 7705, 8835, 9269, 10385, 10695, 13065, 13547, 16549, 17043, 19095, 20033, 22971, 23115, 27001, 27807, 28405, 29279, 31155, 38285, 39463, 40641, 46345, 47771, 49647, 60099, 67735, 81003, 82745, 85215, 87837, 100165, 114855, 118389, 135005, 139035, 143313, 146395, 176111, 197315, 203205, 238855, 248235, 300495, 380627, 405015, 439185, 513019, 528333, 591945, 621023, 716565, 880555, 907649, 1141881, 1539057, 1863069, 1903135, 2565095, 2641665, 2722947, 3105115, 4538245, 5709405, 7695285, 9315345, 11799437, 13614735, 35398311, 58997185]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 176991555 31 31 173953725 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 129 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*31^g*67^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*31^g*67^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 67 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 176991555 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 67))
  have ml : 129^3 ≤ m := by
    change 129*(129*129) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 129 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 129 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 129^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 129) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 176991555*129^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 129 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 129) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=67) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*31^g*67^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (67^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 13),
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 31),
        sigSum (by norm_num : Nat.Prime 67)]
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
    have lim : 3*N*129^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*67^(h-1)*m
  have en : 3*N*m = 176991555*M := by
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
  have pq : 129*129 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 67) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (35398311*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 176991555*M = 35398311*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (35398311*M) := (show Odd 35398311 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 67 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (67, 1, false)] 129 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*67^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := caseJ
