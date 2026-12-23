import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
    91 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 91 n)
    (cap : 10^21 ≤ 3*(N*(91+2*n)^a)*(91+2*n)^2 ∨
      D*(91+2*n)^3 ≤ N*(90+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 91+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (90+2*n) (by omega)
      rw [show 90+2*n+1 = 91+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (90+2*n)^3*z) eq
      have pos : 0 < (90+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-45) (by omega)
  rw [show 91+2*(k-45)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 91 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*91^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*91^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*91^3) :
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
private lemma z_1_1_1_1_1_1_91 : safe 78369395 77414400 1 91 48 :=
  scan_sound 78369395 77414400 1 91 [(7,[]),(3,[]),(5,[]),(909576967,[(43,0),(202,302),(1104,304),(202,302),(303,303),(17,0),(11,0),(71,0),(405,305),(61,0),(303,303),(37,0),(13,0),(89,0),(19,0),(202,302),(303,303),(11,0),(31,0),(202,302),(23,0),(202,302),(17,0),(202,302),(303,303),(13,0),(504,304),(202,302),(11,0)]),(3,[]),(914024219,[(503,804),(202,802),(19,0),(202,802),(13,0),(11,0),(47,0),(202,802),(904,804),(202,802),(309,803),(202,802),(23,0),(202,802),(89,0),(202,802),(11,0),(13,0),(403,805),(202,802),(31,0),(19,0),(307,803),(202,802),(903,804),(59,0),(405,807)]),(65,[]),(3,[]),(94414517,[(11,0),(13,0),(905,405),(202,402),(43,0),(202,402),(703,407),(53,0),(404,404),(202,402),(79,0),(11,0),(403,404),(202,402),(13,0),(17,0),(304,403),(83,0),(703,405),(31,0),(404,404),(202,402),(11,0)]),(1145233891,[(303,303),(61,0),(19,0),(73,0),(79,0),(13,0),(303,303),(202,302),(405,305),(202,302),(31,0),(43,0),(303,303),(17,0),(504,304),(202,302),(23,0),(202,302),(13,0),(41,0),(407,305),(19,0),(303,303)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1570291417,[(13,0),(43,0),(19,0),(303,303),(31,0),(705,305),(53,0),(303,303),(202,302),(11,0),(202,302),(404,304),(202,302),(13,0),(17,0),(109,0),(41,0)]),(3,[]),(1210322189,[(107,0),(403,404),(202,402),(807,407),(43,0),(304,403),(17,0),(903,405),(13,0),(404,404),(202,402),(307,403),(202,402),(403,404),(202,402),(505,408)]),(7,[]),(3,[]),(115,[]),(90500821,[(11,0),(202,302),(303,303),(202,302),(404,304),(113,0),(303,303),(17,0),(303,303),(202,302),(13,0),(11,0),(31,0),(202,302)]),(3,[]),(11,[]),(5,[]),(3,[]),(180025931,[(202,702),(309,703),(79,0),(13,0),(43,0),(405,705),(11,0),(304,703),(202,702),(403,705),(17,0),(704,704)]),(95,[]),(3,[]),(5,[]),(1451493907,[(419,308),(202,302),(11,0),(202,302),(41,0),(19,0),(504,304),(29,0),(303,303),(43,0),(303,303)]),(3,[]),(7,[]),(475740973,[(17,0),(303,303),(11,0),(303,303),(202,302),(73,0),(202,302),(109,0),(37,0),(303,303)]),(3,[]),(1988528897,[(308,403),(11,0),(403,404),(202,402),(705,405),(71,0),(163,0),(202,402),(19,0),(13,0)]),(13,[]),(3,[]),(1431449123,[(17,0),(19,0),(305,503),(202,502),(703,504),(11,0),(79,0),(163,0),(23,0)]),(5,[]),(3,[]),(897184061,[(403,404),(11,0),(23,0),(53,0),(29,0),(19,0),(703,408),(202,402)]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_187 : safe 78369395 77414400 1 187 30 :=
  scan_sound 78369395 77414400 1 187 [(11,[]),(3,[]),(888481049,[(202,402),(11,0),(13,0),(97,0),(23,0),(503,409),(202,402)]),(236052583,[(303,303),(17,0),(303,303),(43,0),(23,0),(109,0),(11,0)]),(3,[]),(223871867,[(202,502),(504,504),(17,0),(305,503),(19,0),(13,0),(53,0)]),(936168481,[(29,0),(1907,307),(137,0),(303,303),(167,0),(11,0),(202,302)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2959833949,[(202,302),(17,0),(202,302),(11,0),(29,0),(179,0),(13,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1407517753,[(17,0),(11,0),(508,305),(107,0),(179,0)]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3396677321,[(17,0),(43,0),(13,0),(808,405),(67,0)]),(92542999,[(202,302),(303,303),(202,302),(131,0)]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_91 : safe 78369395 77414400 2 91 48 :=
  scan_sound 78369395 77414400 2 91 [(7,[]),(3,[]),(5,[]),(121880552551,[]),(3,[]),(56801939839,[]),(138985405591,[]),(3,[]),(65,[]),(51063101839,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(203469477031,[]),(3,[]),(30203455279,[]),(7,[]),(3,[]),(216801151351,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(25299573559,[]),(3,[]),(5,[]),(325086215791,[]),(3,[]),(7,[]),(95,[]),(3,[]),(148626695191,[]),(13,[]),(3,[]),(317247026191,[]),(5,[]),(3,[]),(472455667279,[]),(320801129119,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_187 : safe 78369395 77414400 2 187 30 :=
  scan_sound 78369395 77414400 2 187 [(11,[]),(3,[]),(2015,[]),(433002103591,[]),(3,[]),(95,[]),(167301657559,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(627771762151,[]),(3,[]),(664701710191,[]),(100765466239,[]),(3,[]),(694841458231,[]),(5,[]),(3,[]),(95,[]),(457705924999,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_91 : safe 78369395 77414400 3 91 48 :=
  scan_sound 78369395 77414400 3 91 [(7,[]),(3,[]),(5,[]),(5574444136903,[]),(3,[]),(4793459130899,[]),(65,[]),(3,[]),(9732893959133,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(9000996984793,[]),(3,[]),(27800079623909,[]),(7,[]),(3,[]),(115,[]),(31796909034301,[]),(3,[]),(11,[]),(5,[]),(3,[]),(11012981757731,[]),(1235,[]),(3,[]),(5,[]),(20033986236283,[]),(3,[]),(7,[]),(57538086711877,[]),(3,[]),(31847890173713,[]),(13,[]),(3,[]),(53661780792107,[]),(5,[]),(3,[]),(15927618437621,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_187 : safe 78369395 77414400 3 187 30 :=
  scan_sound 78369395 77414400 3 187 [(11,[]),(3,[]),(28109245446809,[]),(96976559969767,[]),(3,[]),(50746994020403,[]),(37266207392881,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(4343104714069,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(156276574475257,[]),(3,[]),(95,[]),(1495,[]),(3,[]),(5785,[]),(5,[]),(3,[]),(65,[]),(172717917557239,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_91 : safe 78369395 77414400 4 91 19 :=
  scan_sound 78369395 77414400 4 91 [(7,[]),(3,[]),(5,[]),(155,[]),(3,[]),(155,[]),(1005806943568519,[]),(3,[]),(990656459923159,[]),(155,[]),(3,[]),(953571274288999,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2513466630355879,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 78369395 77414400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=78) (join z_1_1_1_1_1_1_91 z_1_1_1_1_1_1_187) (by decide)
  · exact block (n:=78) (join z_1_1_1_1_1_2_91 z_1_1_1_1_1_2_187) (by decide)
  · exact block (n:=78) (join z_1_1_1_1_1_3_91 z_1_1_1_1_1_3_187) (by decide)
  · exact block (n:=19) z_1_1_1_1_1_4_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_91 : safe 6974876155 6890741760 1 91 48 :=
  scan_sound 6974876155 6890741760 1 91 [(7,[]),(3,[]),(5,[]),(104281324127,[]),(3,[]),(62054438035,[]),(65,[]),(3,[]),(140722695613,[]),(23716383899,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(172732637825,[]),(3,[]),(102822149077,[]),(7,[]),(3,[]),(115,[]),(68468863709,[]),(3,[]),(11,[]),(5,[]),(3,[]),(103275731779,[]),(95,[]),(3,[]),(5,[]),(210898546763,[]),(3,[]),(7,[]),(10904852213,[]),(3,[]),(197708729065,[]),(13,[]),(3,[]),(236115587803,[]),(5,[]),(3,[]),(45315423109,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_187 : safe 6974876155 6890741760 1 187 31 :=
  scan_sound 6974876155 6890741760 1 187 [(11,[]),(3,[]),(260316836545,[]),(233283866303,[]),(3,[]),(180570785779,[]),(69016613129,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(264171885221,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(188551505633,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(126661448689,[]),(162700234223,[]),(3,[]),(5,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_91 : safe 6974876155 6890741760 2 91 48 :=
  scan_sound 6974876155 6890741760 2 91 [(7,[]),(3,[]),(5,[]),(11570715726527,[]),(3,[]),(10184653145495,[]),(5036766127727,[]),(3,[]),(65,[]),(7670776368167,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8403268656383,[]),(3,[]),(132340208327,[]),(7,[]),(3,[]),(13136032652879,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(14196082099727,[]),(3,[]),(5,[]),(19599358999559,[]),(3,[]),(7,[]),(95,[]),(3,[]),(21515961203183,[]),(13,[]),(3,[]),(33657532009127,[]),(5,[]),(3,[]),(8450165751527,[]),(43496502082487,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_187 : safe 6974876155 6890741760 2 187 31 :=
  scan_sound 6974876155 6890741760 2 187 [(11,[]),(3,[]),(2015,[]),(34784123604863,[]),(3,[]),(95,[]),(45186610982831,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(53111110946879,[]),(3,[]),(49142770922759,[]),(37665569135255,[]),(3,[]),(69235689693455,[]),(5,[]),(3,[]),(95,[]),(55145337134303,[]),(3,[]),(5,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_91 : safe 6974876155 6890741760 3 91 23 :=
  scan_sound 6974876155 6890741760 3 91 [(7,[]),(3,[]),(5,[]),(1099912657651487,[]),(3,[]),(841764513900619,[]),(65,[]),(3,[]),(890872870383397,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1622562370888577,[]),(3,[]),(782543153703277,[]),(7,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 6974876155 6890741760 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=79) (join z_1_1_1_1_2_1_91 z_1_1_1_1_2_1_187) (by decide)
  · exact block (n:=79) (join z_1_1_1_1_2_2_91 z_1_1_1_1_2_2_187) (by decide)
  · exact block (n:=23) z_1_1_1_1_2_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 880555 860160 [89] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 41645590039 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 10768802778095 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_91 : safe 2429451245 2402265600 1 91 48 :=
  scan_sound 2429451245 2402265600 1 91 [(7,[]),(3,[]),(5,[]),(27928492057,[]),(3,[]),(47077555589,[]),(65,[]),(3,[]),(14182616747,[]),(37486627261,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(50143265287,[]),(3,[]),(7711309139,[]),(7,[]),(3,[]),(115,[]),(40007434891,[]),(3,[]),(11,[]),(5,[]),(3,[]),(52864546901,[]),(95,[]),(3,[]),(5,[]),(43860657037,[]),(3,[]),(7,[]),(70477933363,[]),(3,[]),(61977186527,[]),(13,[]),(3,[]),(73341474173,[]),(5,[]),(3,[]),(22102346531,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_187 : safe 2429451245 2402265600 1 187 41 :=
  scan_sound 2429451245 2402265600 1 187 [(11,[]),(3,[]),(62641427399,[]),(72492559033,[]),(3,[]),(83517287717,[]),(19542997951,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(78217221379,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(86469841063,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(93868397591,[]),(56164291849,[]),(3,[]),(5,[]),(13,[]),(3,[]),(120987206939,[(202,702)]),(11,[]),(3,[]),(100585870457,[]),(7,[]),(3,[]),(103190661503,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_91 : safe 2429451245 2402265600 2 91 48 :=
  scan_sound 2429451245 2402265600 2 91 [(7,[]),(3,[]),(5,[]),(3138369952441,[]),(3,[]),(1167358304929,[]),(1548962814601,[]),(3,[]),(65,[]),(1094243103889,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4766887004281,[]),(3,[]),(3381260533489,[]),(7,[]),(3,[]),(8176714628521,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(10125163948009,[]),(3,[]),(5,[]),(11406392506801,[]),(3,[]),(7,[]),(95,[]),(3,[]),(3963030499081,[]),(13,[]),(3,[]),(6693235879441,[]),(5,[]),(3,[]),(12440820888529,[]),(2315353895809,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_187 : safe 2429451245 2402265600 2 187 41 :=
  scan_sound 2429451245 2402265600 2 187 [(11,[]),(3,[]),(2015,[]),(4347298861561,[]),(3,[]),(95,[]),(9994974118729,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(17018257026361,[]),(3,[]),(19366873460401,[]),(356742910369,[]),(3,[]),(9359376824041,[]),(5,[]),(3,[]),(95,[]),(1219078817689,[]),(3,[]),(5,[]),(13,[]),(3,[]),(10954543260769,[]),(11,[]),(3,[]),(19882221976441,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_91 : safe 2429451245 2402265600 3 91 39 :=
  scan_sound 2429451245 2402265600 3 91 [(7,[]),(3,[]),(5,[]),(209269073901913,[]),(3,[]),(39946250502029,[]),(65,[]),(3,[]),(231109746035843,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(669783830743303,[]),(3,[]),(30738531117179,[]),(7,[]),(3,[]),(115,[]),(1094148660398371,[]),(3,[]),(11,[]),(5,[]),(3,[]),(394092114456701,[]),(1235,[]),(3,[]),(5,[]),(1389336067251493,[]),(3,[]),(7,[]),(2035639766544667,[]),(3,[]),(1432700937468623,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 2429451245 2402265600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=89) (join z_1_1_1_2_1_1_91 z_1_1_1_2_1_1_187) (by decide)
  · exact block (n:=89) (join z_1_1_1_2_1_2_91 z_1_1_1_2_1_2_187) (by decide)
  · exact block (n:=39) z_1_1_1_2_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 27297205 26691840 [89] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 36962104097 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3503822053129 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [89] := branch (takeCase (fun _ _ _ _ => wide 1319316409 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 25816538308961 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [89] := branch (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 89] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_91 : safe 1802496085 1783756800 1 91 48 :=
  scan_sound 1802496085 1783756800 1 91 [(7,[]),(3,[]),(5,[]),(29190275729,[]),(3,[]),(10465103773,[]),(65,[]),(3,[]),(5717287699,[]),(38885175317,[(17,0)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(15850937999,[]),(3,[]),(1859407483,[]),(7,[]),(3,[]),(115,[]),(9985904627,[]),(3,[]),(11,[]),(5,[]),(3,[]),(5700309997,[]),(95,[]),(3,[]),(5,[]),(51523938149,[]),(3,[]),(7,[]),(26305004891,[]),(3,[]),(13096789159,[]),(13,[]),(3,[]),(39306120661,[]),(5,[]),(3,[]),(52278581707,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_187 : safe 1802496085 1783756800 1 187 48 :=
  scan_sound 1802496085 1783756800 1 187 [(11,[]),(3,[]),(58475057743,[]),(25639478321,[]),(3,[]),(4702560829,[]),(6688243847,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(19840750763,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(24231542831,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(51961476127,[]),(53247404033,[]),(3,[]),(5,[]),(13,[]),(3,[]),(79035036163,[]),(11,[]),(3,[]),(50037889009,[]),(7,[]),(3,[]),(85797724231,[]),(5,[]),(3,[]),(50543019637,[]),(76050937343,[]),(3,[]),(5,[]),(61127837549,[]),(3,[]),(95750007193,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_283 : safe 1802496085 1783756800 1 283 3 :=
  scan_sound 1802496085 1783756800 1 283 [(23117966051,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_91 : safe 1802496085 1783756800 2 91 48 :=
  scan_sound 1802496085 1783756800 2 91 [(7,[]),(3,[]),(5,[]),(2704954359857,[]),(3,[]),(2972375804633,[]),(3000683095937,[]),(3,[]),(65,[]),(1750137068873,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(5673581015537,[]),(3,[]),(1177064925353,[]),(7,[]),(3,[]),(2468504622497,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(8176737913313,[]),(3,[]),(5,[]),(5819226897257,[]),(3,[]),(7,[]),(95,[]),(3,[]),(3886185942017,[]),(13,[]),(3,[]),(9324439533257,[]),(5,[]),(3,[]),(10760790007433,[]),(1091341414073,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_187 : safe 1802496085 1783756800 2 187 48 :=
  scan_sound 1802496085 1783756800 2 187 [(11,[]),(3,[]),(2015,[]),(3448868577137,[]),(3,[]),(95,[]),(7627589227073,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(17015831913137,[]),(3,[]),(16391194952297,[]),(14371637560793,[]),(3,[]),(1790433685217,[]),(5,[]),(3,[]),(95,[]),(1776839755793,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7405142758553,[]),(11,[]),(3,[]),(21165297850097,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(21588998347793,[]),(3,[]),(5,[]),(95,[]),(3,[]),(18569320131713,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_283 : safe 1802496085 1783756800 2 283 3 :=
  scan_sound 1802496085 1783756800 2 283 [(8456161696217,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_91 : safe 1802496085 1783756800 3 91 45 :=
  scan_sound 1802496085 1783756800 3 91 [(7,[]),(3,[]),(5,[]),(291053199774161,[]),(3,[]),(29892185100133,[]),(65,[]),(3,[]),(283626333462571,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(200182431214991,[]),(3,[]),(736315295732323,[]),(7,[]),(3,[]),(115,[]),(382573277654987,[]),(3,[]),(11,[]),(5,[]),(3,[]),(359829292432597,[]),(1235,[]),(3,[]),(5,[]),(591866232194621,[]),(3,[]),(7,[]),(1296828721143299,[]),(3,[]),(525104247819031,[]),(13,[]),(3,[]),(410459848490509,[]),(5,[]),(3,[]),(567543468124627,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1802496085 1783756800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=99) (join z_1_1_2_1_1_1_91 (join z_1_1_2_1_1_1_187 z_1_1_2_1_1_1_283)) (by decide)
  · exact block (n:=99) (join z_1_1_2_1_1_2_91 (join z_1_1_2_1_1_2_187 z_1_1_2_1_1_2_283)) (by decide)
  · exact block (n:=45) z_1_1_2_1_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 20252765 19819520 [89] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => wide 5713371737 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1160815094273 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_2 : certified 627835715 615024480 [89] := branch (takeCase (fun _ _ _ _ => wide 1938732143 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 189016733095 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [89] := branch (takeCase (fun _ _ _ _ => wide 6560484342383 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 89] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_91 : safe 41457409955 41029632000 1 91 48 :=
  scan_sound 41457409955 41029632000 1 91 [(7,[]),(3,[]),(5,[]),(75807597463,[]),(3,[]),(310045960811,[]),(65,[]),(3,[]),(602338063973,[]),(655277158579,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(215686686793,[]),(3,[]),(47738494781,[]),(7,[]),(3,[]),(115,[]),(802533743749,[]),(3,[]),(11,[]),(5,[]),(3,[]),(551509891739,[]),(95,[]),(3,[]),(5,[]),(451383485923,[]),(3,[]),(7,[]),(808616053597,[]),(3,[]),(299251010033,[]),(13,[]),(3,[]),(979877771507,[]),(5,[]),(3,[]),(228028518509,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_187 : safe 41457409955 41029632000 1 187 48 :=
  scan_sound 41457409955 41029632000 1 187 [(11,[]),(3,[]),(1540226640521,[]),(1469162734327,[]),(3,[]),(872998133963,[]),(120165308689,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(909811701901,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(908248889257,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1862096398649,[]),(649190952871,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1319555491061,[]),(11,[]),(3,[]),(63990285623,[]),(7,[]),(3,[]),(806305615697,[]),(5,[]),(3,[]),(256064584019,[]),(1557917860441,[]),(3,[]),(5,[]),(1232906396443,[]),(3,[]),(1891804807631,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_283 : safe 41457409955 41029632000 1 283 4 :=
  scan_sound 41457409955 41029632000 1 283 [(839791050517,[]),(3,[]),(7,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_91 : safe 41457409955 41029632000 2 91 48 :=
  scan_sound 41457409955 41029632000 2 91 [(7,[]),(3,[]),(5,[]),(58271657068279,[]),(3,[]),(4694341012111,[]),(34409269488679,[]),(3,[]),(65,[]),(43919311651231,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(54501455426359,[]),(3,[]),(45020770194751,[]),(7,[]),(3,[]),(153592112646919,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(6754255552711,[]),(3,[]),(5,[]),(47589251315839,[]),(3,[]),(7,[]),(95,[]),(3,[]),(212769965349799,[]),(13,[]),(3,[]),(41166401123359,[]),(5,[]),(3,[]),(108683726322271,[]),(192860236728751,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_187 : safe 41457409955 41029632000 2 187 48 :=
  scan_sound 41457409955 41029632000 2 187 [(11,[]),(3,[]),(2015,[]),(252231811430839,[]),(3,[]),(95,[]),(290133584932711,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(164946468515959,[]),(3,[]),(275840489855359,[]),(249997582608271,[]),(3,[]),(65518079865799,[]),(5,[]),(3,[]),(95,[]),(196648356305431,[]),(3,[]),(5,[]),(13,[]),(3,[]),(60679026978511,[]),(11,[]),(3,[]),(494647936618039,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(555092612085271,[]),(3,[]),(5,[]),(95,[]),(3,[]),(48074508627751,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_283 : safe 41457409955 41029632000 2 283 4 :=
  scan_sound 41457409955 41029632000 2 283 [(42368599667599,[]),(3,[]),(7,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_3_91 : safe 41457409955 41029632000 3 91 3 :=
  scan_sound 41457409955 41029632000 3 91 [(7,[]),(3,[]),(5,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 41457409955 41029632000 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=100) (join z_1_1_3_1_1_1_91 (join z_1_1_3_1_1_1_187 z_1_1_3_1_1_1_283)) (by decide)
  · exact block (n:=100) (join z_1_1_3_1_1_2_91 (join z_1_1_3_1_1_2_187 z_1_1_3_1_1_2_283)) (by decide)
  · exact block (n:=3) z_1_1_3_1_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 465813595 455884800 [89] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => wide 48758230799 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 52767395028391 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [89] := branch (takeCase (fun _ _ _ _ => wide 223646440681 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 14137234935569 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 89] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [89] := branch (takeCase (fun _ _ _ _ => wide 158030692577 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 15232871240649 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [89] := branch (takeCase (fun _ _ _ _ => wide 4467813443327 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 89] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 89] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 31, 89] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_91 : safe 1489018505 1474744320 1 91 48 :=
  scan_sound 1489018505 1474744320 1 91 [(7,[]),(3,[]),(5,[]),(13643878333,[]),(3,[]),(21829340633,[]),(65,[]),(3,[]),(25021228823,[]),(26104516849,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(26029957727,[]),(7,[]),(3,[]),(115,[]),(12046369399,[]),(3,[]),(11,[]),(5,[]),(3,[]),(37981238249,[]),(95,[]),(3,[]),(5,[]),(28414791169,[]),(3,[]),(7,[]),(15440609215,[]),(3,[]),(29955978011,[]),(13,[]),(3,[]),(37642754993,[]),(5,[]),(3,[]),(9618084719,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_187 : safe 1489018505 1474744320 1 187 48 :=
  scan_sound 1489018505 1474744320 1 187 [(11,[]),(3,[]),(25784198051,[]),(22769242333,[]),(3,[]),(26795535353,[]),(57710776699,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(62088930511,[(11,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(37913586691,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(26825623859,[]),(70179557485,[]),(3,[]),(5,[]),(13,[]),(3,[]),(43324662599,[]),(11,[]),(3,[]),(54198368669,[]),(7,[]),(3,[]),(11485140539,[]),(5,[]),(3,[]),(63240841169,[]),(18015901075,[]),(3,[]),(5,[]),(49742082409,[]),(3,[]),(22973546021,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_283 : safe 1489018505 1474744320 1 283 15 :=
  scan_sound 1489018505 1474744320 1 283 [(6400359079,[]),(3,[]),(7,[]),(17,[]),(3,[]),(82945126937,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(74051447023,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_91 : safe 1489018505 1474744320 2 91 48 :=
  scan_sound 1489018505 1474744320 2 91 [(7,[]),(3,[]),(5,[]),(931811142877,[]),(3,[]),(672974048869,[]),(418493295085,[]),(3,[]),(65,[]),(630006728725,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(1755322312693,[]),(7,[]),(3,[]),(534481474957,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(6606696453325,[]),(3,[]),(5,[]),(5699528608693,[]),(3,[]),(7,[]),(95,[]),(3,[]),(6030022112365,[]),(13,[]),(3,[]),(2085852152725,[]),(5,[]),(3,[]),(7385881417813,[]),(8752204725445,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_187 : safe 1489018505 1474744320 2 187 48 :=
  scan_sound 1489018505 1474744320 2 187 [(11,[]),(3,[]),(2015,[]),(7010007161629,[]),(3,[]),(95,[]),(949373197741,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(12234700477789,[]),(3,[]),(11597584049845,[]),(8441423641957,[]),(3,[]),(14860693947853,[]),(5,[]),(3,[]),(95,[]),(373411305277,[]),(3,[]),(5,[]),(13,[]),(3,[]),(9719241792805,[]),(11,[]),(3,[]),(2222243159197,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(2838729444157,[]),(3,[]),(5,[]),(95,[]),(3,[]),(23277218331373,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_283 : safe 1489018505 1474744320 2 283 15 :=
  scan_sound 1489018505 1474744320 2 283 [(7351896113509,[]),(3,[]),(7,[]),(17,[]),(3,[]),(2276975250661,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(27230323847509,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_91 : safe 1489018505 1474744320 3 91 48 :=
  scan_sound 1489018505 1474744320 3 91 [(7,[]),(3,[]),(5,[]),(129734754557437,[]),(3,[]),(128423882470913,[]),(65,[]),(3,[]),(234649266416207,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(352117546585127,[]),(7,[]),(3,[]),(115,[]),(504042236055919,[]),(3,[]),(11,[]),(5,[]),(3,[]),(37623313321649,[]),(1235,[]),(3,[]),(5,[]),(295736730251257,[]),(3,[]),(7,[]),(967086809530183,[]),(3,[]),(571920789541067,[]),(13,[]),(3,[]),(698169658995593,[]),(5,[]),(3,[]),(1432433276389079,[]),(65,[]),(3,[]),(5,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1489018505 1474744320 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=111) (join z_1_2_1_1_1_1_91 (join z_1_2_1_1_1_1_187 z_1_2_1_1_1_1_283)) (by decide)
  · exact block (n:=111) (join z_1_2_1_1_1_2_91 (join z_1_2_1_1_1_2_187 z_1_2_1_1_1_2_283)) (by decide)
  · exact block (n:=48) z_1_2_1_1_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 16730545 16386048 [89] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 121024452581 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 721985260141 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_91 : safe 46159573655 45763159680 1 91 48 :=
  scan_sound 46159573655 45763159680 1 91 [(7,[]),(3,[]),(5,[]),(360674374051,[]),(3,[]),(585264871943,[]),(65,[]),(3,[]),(610441462793,[]),(566492752879,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(494412813761,[]),(7,[]),(3,[]),(115,[]),(224960041129,[]),(3,[]),(11,[]),(5,[]),(3,[]),(924873029879,[]),(95,[]),(3,[]),(5,[]),(557461920991,[]),(3,[]),(7,[]),(1060382555233,[]),(3,[]),(965270710661,[]),(13,[]),(3,[]),(1237163007023,[]),(5,[]),(3,[]),(484549694129,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_187 : safe 46159573655 45763159680 1 187 48 :=
  scan_sound 46159573655 45763159680 1 187 [(11,[]),(3,[]),(366701542397,[]),(244438963843,[]),(3,[]),(1503189384167,[]),(559112808229,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(421994590033,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1672117847965,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1805881031789,[]),(1400027712499,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1432494215129,[]),(11,[]),(3,[]),(1994149913027,[]),(7,[]),(3,[]),(1725443142245,[]),(5,[]),(3,[]),(913440936719,[]),(2263248067597,[]),(3,[]),(5,[]),(703610828407,[]),(3,[]),(2305761102395,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_283 : safe 46159573655 45763159680 1 283 33 :=
  scan_sound 46159573655 45763159680 1 283 [(889792455289,[]),(3,[]),(7,[]),(17,[]),(3,[]),(67362216647,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(454961623345,[]),(3,[]),(65,[]),(2060729497819,[]),(3,[]),(1446937072127,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(286354545593,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_91 : safe 46159573655 45763159680 2 91 48 :=
  scan_sound 46159573655 45763159680 2 91 [(7,[]),(3,[]),(5,[]),(22606850536195,[]),(3,[]),(74026482112507,[]),(40689389187955,[]),(3,[]),(65,[]),(102150584845387,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(118551876879979,[]),(7,[]),(3,[]),(43196526173011,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(130139049442963,[]),(3,[]),(5,[]),(14212632862891,[]),(3,[]),(7,[]),(95,[]),(3,[]),(254237012389747,[]),(13,[]),(3,[]),(130672240965067,[]),(5,[]),(3,[]),(65144033750923,[]),(142278404473627,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_187 : safe 46159573655 45763159680 2 187 48 :=
  scan_sound 46159573655 45763159680 2 187 [(11,[]),(3,[]),(2015,[]),(174254574384451,[]),(3,[]),(95,[]),(288470863658419,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(286243954342915,[]),(3,[]),(394373013667627,[]),(110099642275963,[]),(3,[]),(454230484646803,[]),(5,[]),(3,[]),(95,[]),(332560993979299,[]),(3,[]),(5,[]),(13,[]),(3,[]),(571590561654331,[]),(11,[]),(3,[]),(29466591431491,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(494317685376547,[]),(3,[]),(5,[]),(95,[]),(3,[]),(357277773154675,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_283 : safe 46159573655 45763159680 2 283 5 :=
  scan_sound 46159573655 45763159680 2 283 [(680826618945019,[]),(3,[]),(7,[]),(17,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_3_91 : safe 46159573655 45763159680 3 91 2 :=
  scan_sound 46159573655 45763159680 3 91 [(7,[]),(3,[])] (by decide)

private lemma row_1_2_1_2_1 : certified 46159573655 45763159680 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=129) (join z_1_2_1_2_1_1_91 (join z_1_2_1_2_1_1_187 z_1_2_1_2_1_1_283)) (by decide)
  · exact block (n:=101) (join z_1_2_1_2_1_2_91 (join z_1_2_1_2_1_2_187 z_1_2_1_2_1_2_283)) (by decide)
  · exact block (n:=2) z_1_2_1_2_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_2 : certified 518646895 508479552 [89] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ _ _ _ => wide 427351209851 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1636758251251 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [89] := branch (takeCase (fun _ _ _ _ => wide 377959752451 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 89] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_91 : safe 34247425615 33980567040 1 91 48 :=
  scan_sound 34247425615 33980567040 1 91 [(7,[]),(3,[]),(5,[]),(565706686283,[]),(3,[]),(677475234703,[]),(65,[]),(3,[]),(136065456385,[]),(333337166903,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(400620737785,[]),(7,[]),(3,[]),(115,[]),(379714716833,[]),(3,[]),(11,[]),(5,[]),(3,[]),(57755761663,[]),(95,[]),(3,[]),(5,[]),(902205888935,[]),(3,[]),(7,[]),(245421180569,[]),(3,[]),(953012650909,[]),(13,[]),(3,[]),(837464014711,[]),(5,[]),(3,[]),(189313689193,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_187 : safe 34247425615 33980567040 1 187 48 :=
  scan_sound 34247425615 33980567040 1 187 [(11,[]),(3,[]),(431900279893,[]),(1236197337899,[]),(3,[]),(1284163727983,[]),(1177068209213,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(777857192969,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(792196864757,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(469365593413,[]),(1434353698331,[]),(3,[]),(5,[]),(13,[]),(3,[]),(572667440209,[]),(11,[]),(3,[]),(1591566577771,[]),(7,[]),(3,[]),(915853917565,[]),(5,[]),(3,[]),(621661321303,[]),(1537432684517,[]),(3,[]),(5,[]),(706851105407,[]),(3,[]),(1352602019107,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_283 : safe 34247425615 33980567040 1 283 48 :=
  scan_sound 34247425615 33980567040 1 283 [(545664373745,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1410211030351,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1787848338665,[]),(3,[]),(65,[]),(655689334211,[]),(3,[]),(1635832095175,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(936719077985,[]),(3,[]),(5,[]),(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(2250948250417,[]),(2032334959463,[]),(3,[]),(1383755195467,[]),(5,[]),(3,[]),(2254762151773,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1074264277343,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_379 : safe 34247425615 33980567040 1 379 3 :=
  scan_sound 34247425615 33980567040 1 379 [(95,[]),(3,[]),(1520240075797,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_91 : safe 34247425615 33980567040 2 91 48 :=
  scan_sound 34247425615 33980567040 2 91 [(7,[]),(3,[]),(5,[]),(40181511848747,[]),(3,[]),(5534437541603,[]),(1002766728347,[]),(3,[]),(65,[]),(12373917381299,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(44188689858515,[]),(7,[]),(3,[]),(10105566178811,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(74450211136187,[]),(3,[]),(5,[]),(2262575633939,[]),(3,[]),(7,[]),(95,[]),(3,[]),(73826107882523,[]),(13,[]),(3,[]),(132018754524467,[]),(5,[]),(3,[]),(196917152733299,[]),(221096470587779,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_187 : safe 34247425615 33980567040 2 187 48 :=
  scan_sound 34247425615 33980567040 2 187 [(11,[]),(3,[]),(2015,[]),(59905130325227,[]),(3,[]),(95,[]),(228595306775771,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(100410672879275,[]),(3,[]),(44448349695251,[]),(211753385966051,[]),(3,[]),(353798119964603,[]),(5,[]),(3,[]),(95,[]),(257988447016907,[]),(3,[]),(5,[]),(13,[]),(3,[]),(404610788619299,[]),(11,[]),(3,[]),(250052896196459,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(240856120520651,[]),(3,[]),(5,[]),(95,[]),(3,[]),(399659404590491,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_283 : safe 34247425615 33980567040 2 283 16 :=
  scan_sound 34247425615 33980567040 2 283 [(289214136400355,[]),(3,[]),(7,[]),(17,[]),(3,[]),(244694909929571,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(165388291495283,[]),(3,[]),(95,[]),(558314514532571,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_3_91 : safe 34247425615 33980567040 3 91 5 :=
  scan_sound 34247425615 33980567040 3 91 [(7,[]),(3,[]),(5,[]),(2714759657503499,[]),(3,[])] (by decide)

private lemma row_1_2_2_1_1 : certified 34247425615 33980567040 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=147) (join (join z_1_2_2_1_1_1_91 z_1_2_2_1_1_1_187) (join z_1_2_2_1_1_1_283 z_1_2_2_1_1_1_379)) (by decide)
  · exact block (n:=112) (join z_1_2_2_1_1_2_91 (join z_1_2_2_1_1_2_187 z_1_2_2_1_1_2_283)) (by decide)
  · exact block (n:=5) z_1_2_2_1_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_2_1 : certified 384802535 377561856 [89] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ _ _ _ => wide 886093468003 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6672879266843 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [89] := branch (takeCase (fun _ _ _ _ => wide 55075516133 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 15581738491861 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 89] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [89] := branch (takeCase (fun _ _ _ _ => wide 122873282509 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9075134426261 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [89] := branch (takeCase (fun _ _ _ _ => wide 1475951748499 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 89] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [89] := branch (takeCase (fun _ _ _ _ => wide 465259499963 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 89] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 89] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 31, 89] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_91 : safe 28291351595 28024012800 1 91 48 :=
  scan_sound 28291351595 28024012800 1 91 [(7,[]),(3,[]),(5,[]),(371284126447,[]),(3,[]),(5641474019,[]),(65,[]),(3,[]),(467957056877,[]),(399414727531,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(42440307697,[]),(3,[]),(704136943109,[]),(7,[]),(3,[]),(115,[]),(760384645261,[]),(3,[]),(11,[]),(5,[]),(3,[]),(805273236371,[]),(95,[]),(3,[]),(5,[]),(577675248667,[]),(3,[]),(7,[]),(622293348133,[]),(3,[]),(255124599257,[]),(13,[]),(3,[]),(215368938923,[]),(5,[]),(3,[]),(30612267701,[]),(11765,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_187 : safe 28291351595 28024012800 1 187 48 :=
  scan_sound 28291351595 28024012800 1 187 [(11,[]),(3,[]),(463926845489,[]),(198800918863,[]),(3,[]),(28839435587,[]),(626883388921,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1019852552149,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1229780664913,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(219916056161,[]),(1190628924799,[]),(3,[]),(5,[]),(13,[]),(3,[]),(57201606269,[]),(11,[]),(3,[]),(390453245327,[]),(7,[]),(3,[]),(615157147193,[]),(5,[]),(3,[]),(1177376513291,[]),(540742681729,[]),(3,[]),(5,[]),(118118903827,[]),(3,[]),(766036107239,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_283 : safe 28291351595 28024012800 1 283 17 :=
  scan_sound 28291351595 28024012800 1 283 [(263042708893,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1624506319523,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1090100520757,[]),(3,[]),(65,[]),(1662811708423,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_91 : safe 28291351595 28024012800 2 91 48 :=
  scan_sound 28291351595 28024012800 2 91 [(7,[]),(3,[]),(5,[]),(14020629933391,[]),(3,[]),(41097575839399,[]),(37465438572031,[]),(3,[]),(65,[]),(4901233388599,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(30950539367311,[]),(3,[]),(47546037745879,[]),(7,[]),(3,[]),(23569401984991,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(110929366270879,[]),(3,[]),(5,[]),(103499250380311,[]),(3,[]),(7,[]),(95,[]),(3,[]),(57759185881471,[]),(13,[]),(3,[]),(153140163732151,[]),(5,[]),(3,[]),(64122493973239,[]),(905,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_187 : safe 28291351595 28024012800 2 187 48 :=
  scan_sound 28291351595 28024012800 2 187 [(11,[]),(3,[]),(2015,[]),(120829799251471,[]),(3,[]),(95,[]),(44580989575999,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(115343604888271,[]),(3,[]),(2177244247831,[]),(290012877216679,[]),(3,[]),(222162085392031,[]),(5,[]),(3,[]),(95,[]),(57923853714799,[]),(3,[]),(5,[]),(13,[]),(3,[]),(273136212825319,[]),(11,[]),(3,[]),(232036572374671,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(133431000564079,[]),(3,[]),(5,[]),(95,[]),(3,[]),(365775551924479,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_283 : safe 28291351595 28024012800 2 283 17 :=
  scan_sound 28291351595 28024012800 2 283 [(158115340830631,[]),(3,[]),(7,[]),(17,[]),(3,[]),(414945108024871,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(14840467310071,[]),(3,[]),(95,[]),(289005746898751,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_91 : safe 28291351595 28024012800 3 91 7 :=
  scan_sound 28291351595 28024012800 3 91 [(7,[]),(3,[]),(5,[]),(2839320781179823,[]),(3,[]),(303678000806939,[]),(65,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 28291351595 28024012800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=113) (join z_1_3_1_1_1_1_91 (join z_1_3_1_1_1_1_187 z_1_3_1_1_1_1_283)) (by decide)
  · exact block (n:=113) (join z_1_3_1_1_1_2_91 (join z_1_3_1_1_1_2_187 z_1_3_1_1_1_2_283)) (by decide)
  · exact block (n:=7) z_1_3_1_1_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 317880355 311377920 [89] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 349728116519 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 28232596691839 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [89] := branch (takeCase (fun _ _ _ _ => wide 139691491729 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6131229940217 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 89] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [89] := branch (takeCase (fun _ _ _ _ => wide 105037857353 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5852757371761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [89] := branch (takeCase (fun _ _ _ _ => wide 3421538179223 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 89] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [89] := branch (takeCase (fun _ _ _ _ => wide 720123477151 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 89] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [89] := branch (takeCase (fun _ _ _ _ => wide 48331213612217 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 89] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 31, 89] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [89] := branch (takeCase (fun _ _ _ _ => wide 20827545877 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 46641745764125 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [89] := branch (takeCase (fun _ _ _ _ => wide 3127694166475 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 89] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [89] := branch (takeCase (fun _ _ _ _ => wide 1375077064115 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [89] := branch (takeCase (fun _ _ _ _ => wide 63072681736829 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 89] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [89] := branch (takeCase (fun _ _ _ _ => wide 25769699728069 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 89] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 89] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [89] := branch (takeCase (fun _ _ _ _ => wide 1091852492599 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [89] := branch (takeCase (fun _ _ _ _ => wide 25008898156009 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 89] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [89] := branch (takeCase (fun _ _ _ _ => wide 39051926398433 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 89] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 89] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [89] := branch (takeCase (fun _ _ _ _ => wide 26479807094989 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 89] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 89] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 31, 89] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_91 : safe 1018802135 1011916800 1 91 48 :=
  scan_sound 1018802135 1011916800 1 91 [(7,[]),(3,[]),(5,[]),(16977272419,[(11,0)]),(3,[]),(12096934343,[]),(65,[]),(3,[]),(15277125449,[]),(5141298607,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(15115025149,[]),(3,[]),(23787012353,[]),(7,[]),(3,[]),(115,[]),(24648560617,[]),(3,[]),(11,[]),(5,[]),(3,[]),(10579637687,[]),(95,[]),(3,[]),(5,[]),(1697712799,[]),(3,[]),(7,[]),(26656260001,[]),(3,[]),(27879228869,[]),(13,[]),(3,[]),(26280602351,[]),(5,[]),(3,[]),(19592755697,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_187 : safe 1018802135 1011916800 1 187 48 :=
  scan_sound 1018802135 1011916800 1 187 [(11,[]),(3,[]),(14458235453,[]),(18469327171,[]),(3,[]),(2324850599,[]),(22973064037,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(38317606033,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(27891703261,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(47444934317,[(41,0)]),(21520665523,[]),(3,[]),(5,[]),(13,[]),(3,[]),(46657032473,[]),(11,[]),(3,[]),(35834462339,[]),(7,[]),(3,[]),(46384273061,[]),(5,[]),(3,[]),(11683320527,[]),(38735883853,[]),(3,[]),(5,[]),(168781879,[]),(3,[]),(20514189563,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_283 : safe 1018802135 1011916800 1 283 48 :=
  scan_sound 1018802135 1011916800 1 283 [(33077171641,[]),(3,[]),(7,[]),(17,[]),(3,[]),(4402017671,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(37444883569,[]),(3,[]),(65,[]),(20717467291,[]),(3,[]),(26113844159,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(54557301673,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(21018130169,[]),(25566997087,[]),(3,[]),(64351607651,[]),(5,[]),(3,[]),(1346785157,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(27608242711,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_379 : safe 1018802135 1011916800 1 379 32 :=
  scan_sound 1018802135 1011916800 1 379 [(95,[]),(3,[]),(54590142461,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(8719822159,[]),(3,[]),(55970359763,[]),(13,[]),(3,[]),(11,[]),(36794685307,[]),(3,[]),(7,[]),(5,[]),(3,[]),(70997922977,[]),(33877825543,[]),(3,[]),(5,[]),(7,[]),(3,[]),(10081137773,[]),(155,[]),(3,[]),(19,[]),(60608519317,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_91 : safe 1018802135 1011916800 2 91 48 :=
  scan_sound 1018802135 1011916800 2 91 [(7,[]),(3,[]),(5,[]),(1604265534787,[]),(3,[]),(1121886652603,[]),(486422749747,[]),(3,[]),(65,[]),(346676018443,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(371081340547,[]),(3,[]),(371576674603,[]),(7,[]),(3,[]),(2310302517907,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(3225737204563,[]),(3,[]),(5,[]),(4051555523947,[]),(3,[]),(7,[]),(95,[]),(3,[]),(4479579654067,[]),(13,[]),(3,[]),(1817023373707,[]),(5,[]),(3,[]),(3679218468043,[]),(4617952138843,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_187 : safe 1018802135 1011916800 2 187 48 :=
  scan_sound 1018802135 1011916800 2 187 [(11,[]),(3,[]),(26195,[]),(5381434633987,[]),(3,[]),(95,[]),(7786899629683,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(4820523707587,[]),(3,[]),(3031967183467,[]),(832211487163,[]),(3,[]),(10160334570067,[]),(5,[]),(3,[]),(95,[]),(2029764302563,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7736567996923,[]),(11,[]),(3,[]),(4066936192387,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(13210876576483,[]),(3,[]),(5,[]),(95,[]),(3,[]),(1903150719283,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_283 : safe 1018802135 1011916800 2 283 48 :=
  scan_sound 1018802135 1011916800 2 283 [(5606778144187,[]),(3,[]),(7,[]),(17,[]),(3,[]),(14713790908987,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(17451831598027,[]),(3,[]),(95,[]),(13445441567347,[]),(3,[]),(5317005439147,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(16385918956123,[]),(3,[]),(5,[]),(18376968121507,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(9370507221043,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_379 : safe 1018802135 1011916800 2 379 32 :=
  scan_sound 1018802135 1011916800 2 379 [(17638048489723,[]),(3,[]),(12367296121987,[]),(5,[]),(3,[]),(21859298166523,[]),(17,[]),(3,[]),(5,[]),(155,[]),(3,[]),(7244493333283,[]),(13,[]),(3,[]),(11,[]),(22496581391923,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(26180989455163,[]),(3,[]),(5,[]),(7,[]),(3,[]),(14057569697443,[]),(7862553553507,[]),(3,[]),(19,[]),(155,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_91 : safe 1018802135 1011916800 3 91 48 :=
  scan_sound 1018802135 1011916800 3 91 [(7,[]),(3,[]),(5,[]),(181492700420131,[]),(3,[]),(180074442597023,[]),(65,[]),(3,[]),(101739256852241,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(190032857380861,[]),(3,[]),(150916732384313,[]),(7,[]),(3,[]),(115,[]),(309200190241777,[]),(3,[]),(11,[]),(5,[]),(3,[]),(474260138850287,[]),(1235,[]),(3,[]),(5,[]),(619793758970791,[]),(3,[]),(7,[]),(504863143605529,[]),(3,[]),(672896367572501,[]),(13,[]),(3,[]),(152100935932439,[]),(5,[]),(3,[]),(430544621479817,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_187 : safe 1018802135 1011916800 3 187 7 :=
  scan_sound 1018802135 1011916800 3 187 [(11,[]),(3,[]),(1147447350228413,[]),(1347030303653059,[]),(3,[]),(736719382823231,[]),(542576042350837,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 1018802135 1011916800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=176) (join (join z_2_1_1_1_1_1_91 z_2_1_1_1_1_1_187) (join z_2_1_1_1_1_1_283 z_2_1_1_1_1_1_379)) (by decide)
  · exact block (n:=176) (join (join z_2_1_1_1_1_2_91 z_2_1_1_1_1_2_187) (join z_2_1_1_1_1_2_283 z_2_1_1_1_1_2_379)) (by decide)
  · exact block (n:=55) (join z_2_1_1_1_1_3_91 z_2_1_1_1_1_3_187) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_91 : safe 90673390015 90071838720 1 91 48 :=
  scan_sound 90673390015 90071838720 1 91 [(7,[]),(3,[]),(5,[]),(222482726171,[]),(3,[]),(648156675871,[]),(65,[]),(3,[]),(1883592132721,[]),(250875432263,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(911779273541,[]),(3,[]),(556654751977,[]),(7,[]),(3,[]),(115,[]),(472777161233,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2480660464783,[]),(95,[]),(3,[]),(5,[]),(2163786998711,[]),(3,[]),(7,[]),(2128124399753,[]),(3,[]),(2408097948493,[]),(13,[]),(3,[]),(388400020615,[]),(5,[]),(3,[]),(781761008473,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_187 : safe 90673390015 90071838720 1 187 48 :=
  scan_sound 90673390015 90071838720 1 187 [(11,[]),(3,[]),(2664615337093,[]),(277960616699,[]),(3,[]),(1172852246527,[]),(2631363082733,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2919521001209,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(2070277257509,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(2281416296053,[]),(1749709261547,[]),(3,[]),(5,[]),(13,[]),(3,[]),(565262040769,[]),(11,[]),(3,[]),(527251696699,[]),(7,[]),(3,[]),(955376475949,[]),(5,[]),(3,[]),(2575450433383,[]),(2621454679829,[]),(3,[]),(5,[]),(3319844969231,[]),(3,[]),(3100521329011,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_283 : safe 90673390015 90071838720 1 283 48 :=
  scan_sound 90673390015 90071838720 1 283 [(4545220940897,[]),(3,[]),(7,[]),(17,[]),(3,[]),(5189120305375,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(859759374809,[]),(3,[]),(65,[]),(2636197163027,[]),(3,[]),(1250548228567,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(3372549704657,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(2117699426209,[]),(2901808990583,[]),(3,[]),(4387339477531,[]),(5,[]),(3,[]),(4300766135053,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(4305287962607,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_379 : safe 90673390015 90071838720 1 379 37 :=
  scan_sound 90673390015 90071838720 1 379 [(95,[]),(3,[]),(4119315767365,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(5347316786663,[]),(3,[]),(258669180427,[]),(13,[]),(3,[]),(11,[]),(5853919804403,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1450951060873,[]),(1806057115487,[]),(3,[]),(5,[]),(7,[]),(3,[]),(3329522381365,[]),(155,[]),(3,[]),(19,[]),(4707042612893,[]),(3,[]),(7394917415041,[]),(5,[]),(3,[]),(1737964351483,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_91 : safe 90673390015 90071838720 2 91 48 :=
  scan_sound 90673390015 90071838720 2 91 [(7,[]),(3,[]),(5,[]),(41348053335803,[]),(3,[]),(8273050226483,[]),(79399732610411,[]),(3,[]),(65,[]),(22381765508099,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(211273868603963,[]),(3,[]),(159765288424739,[]),(7,[]),(3,[]),(242821911057611,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(362086464883595,[]),(3,[]),(5,[]),(365174883996515,[]),(3,[]),(7,[]),(95,[]),(3,[]),(265735944443627,[]),(13,[]),(3,[]),(94451783427203,[]),(5,[]),(3,[]),(331250045483459,[]),(513226639341011,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_187 : safe 90673390015 90071838720 2 187 30 :=
  scan_sound 90673390015 90071838720 2 187 [(11,[]),(3,[]),(26195,[]),(361338015338171,[]),(3,[]),(95,[]),(646325557416875,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(220069811184251,[]),(3,[]),(573626973950051,[]),(291256970627123,[]),(3,[]),(698933046248075,[]),(5,[]),(3,[]),(95,[]),(182221244463515,[]),(3,[]),(5,[])] (by decide)

private lemma row_2_1_1_1_2 : certified 90673390015 90071838720 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=181) (join (join z_2_1_1_1_2_1_91 z_2_1_1_1_2_1_187) (join z_2_1_1_1_2_1_283 z_2_1_1_1_2_1_379)) (by decide)
  · exact block (n:=78) (join z_2_1_1_1_2_2_91 z_2_1_1_1_2_2_187) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 11447215 11243520 [89] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ _ _ _ => wide 1374652346803 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_91 : safe 31582866185 31401043200 1 91 48 :=
  scan_sound 31582866185 31401043200 1 91 [(7,[]),(3,[]),(5,[]),(2407051069,[]),(3,[]),(222803007833,[]),(65,[]),(3,[]),(15916381079,[]),(651020125297,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(791166726499,[]),(3,[]),(193640297183,[]),(7,[]),(3,[]),(115,[]),(149061327607,[]),(3,[]),(11,[]),(5,[]),(3,[]),(146222550377,[]),(95,[]),(3,[]),(5,[]),(10047443329,[]),(3,[]),(7,[]),(866097707071,[]),(3,[]),(1007510095259,[]),(13,[]),(3,[]),(1015258446641,[]),(5,[]),(3,[]),(25934024687,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_187 : safe 31582866185 31401043200 1 187 48 :=
  scan_sound 31582866185 31401043200 1 187 [(11,[]),(3,[]),(1102659230243,[]),(1087197757021,[]),(3,[]),(206614966649,[]),(1158814559227,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(990998402383,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(610987635331,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(260646467507,[]),(82898173933,[]),(3,[]),(5,[]),(13,[]),(3,[]),(621995310023,[]),(11,[]),(3,[]),(1032084545309,[]),(7,[]),(3,[]),(1477047230651,[]),(5,[]),(3,[]),(141227131217,[]),(1173522514963,[]),(3,[]),(5,[]),(285742186729,[]),(3,[]),(174754688933,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_283 : safe 31582866185 31401043200 1 283 48 :=
  scan_sound 31582866185 31401043200 1 283 [(294419237671,[]),(3,[]),(7,[]),(17,[]),(3,[]),(624659510681,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(990824174959,[]),(3,[]),(65,[]),(993099178501,[]),(3,[]),(640723482209,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(764396911079,[]),(1313970403777,[]),(3,[]),(73141795901,[]),(5,[]),(3,[]),(1540123689947,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1177769412361,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_379 : safe 31582866185 31401043200 1 379 48 :=
  scan_sound 31582866185 31401043200 1 379 [(95,[]),(3,[]),(1028432172131,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1244480729809,[]),(3,[]),(1452391084493,[]),(13,[]),(3,[]),(11,[]),(2435295663397,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1197274229567,[]),(2088627003673,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1432866433523,[]),(155,[]),(3,[]),(19,[]),(1052316591307,[]),(3,[]),(2443514036231,[]),(5,[]),(3,[]),(2448710384477,[]),(11,[]),(3,[]),(5,[]),(2849829197749,[]),(3,[]),(70310787473,[]),(908028343891,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_475 : safe 31582866185 31401043200 1 475 23 :=
  scan_sound 31582866185 31401043200 1 475 [(5,[]),(3,[]),(16771405187,[]),(13,[]),(3,[]),(5,[]),(2592438889819,[]),(3,[]),(694470558743,[]),(17,[]),(3,[]),(7,[]),(2584062673327,[]),(3,[]),(407916128651,[]),(5,[]),(3,[]),(1457516468897,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_91 : safe 31582866185 31401043200 2 91 48 :=
  scan_sound 31582866185 31401043200 2 91 [(7,[]),(3,[]),(5,[]),(30834748582237,[]),(3,[]),(25928275202533,[]),(66154673684077,[]),(3,[]),(65,[]),(42881014663573,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(46415636346397,[]),(3,[]),(95533662916213,[]),(7,[]),(3,[]),(91118867633677,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(14896918259533,[]),(3,[]),(5,[]),(28512851243317,[]),(3,[]),(7,[]),(95,[]),(3,[]),(164287716839917,[]),(13,[]),(3,[]),(140059748674837,[]),(5,[]),(3,[]),(56500305049813,[]),(170194003834693,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_187 : safe 31582866185 31401043200 2 187 48 :=
  scan_sound 31582866185 31401043200 2 187 [(11,[]),(3,[]),(26195,[]),(129424658488477,[]),(3,[]),(95,[]),(177389432578093,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(134628192986077,[]),(3,[]),(208758737540917,[]),(229866613227493,[]),(3,[]),(27491428194637,[]),(5,[]),(3,[]),(95,[]),(336813275425213,[]),(3,[]),(5,[]),(13,[]),(3,[]),(89007346367653,[]),(11,[]),(3,[]),(219455056963357,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(164843098542013,[]),(3,[]),(5,[]),(95,[]),(3,[]),(474605442664813,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_283 : safe 31582866185 31401043200 2 283 19 :=
  scan_sound 31582866185 31401043200 2 283 [(100745728474597,[]),(3,[]),(7,[]),(17,[]),(3,[]),(367869682731877,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(332427619850197,[]),(3,[]),(95,[]),(355200557427757,[]),(3,[]),(578019725338357,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_3_91 : safe 31582866185 31401043200 3 91 6 :=
  scan_sound 31582866185 31401043200 3 91 [(7,[]),(3,[]),(5,[]),(5181934741419901,[]),(3,[]),(1415051796088193,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 31582866185 31401043200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=215) (join (join z_2_1_1_2_1_1_91 z_2_1_1_2_1_1_187) (join z_2_1_1_2_1_1_283 (join z_2_1_1_2_1_1_379 z_2_1_1_2_1_1_475))) (by decide)
  · exact block (n:=115) (join z_2_1_1_2_1_2_91 (join z_2_1_1_2_1_2_187 z_2_1_1_2_1_2_283)) (by decide)
  · exact block (n:=6) z_2_1_1_2_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 354863665 348900480 [89] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 46548809573 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2109860851693 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [89] := branch (takeCase (fun _ _ _ _ => wide 172616339293 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 89] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_91 : safe 23432449105 23316249600 1 91 48 :=
  scan_sound 23432449105 23316249600 1 91 [(7,[]),(3,[]),(5,[]),(224117309333,[]),(3,[]),(402879472081,[]),(65,[]),(3,[]),(363291207583,[]),(467003156009,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(27313116683,[]),(3,[]),(557733645991,[]),(7,[]),(3,[]),(115,[]),(490340782079,[]),(3,[]),(11,[]),(5,[]),(3,[]),(9259260769,[]),(95,[]),(3,[]),(5,[]),(301592022713,[]),(3,[]),(7,[]),(601240295687,[]),(3,[]),(447221069443,[]),(13,[]),(3,[]),(653444002537,[]),(5,[]),(3,[]),(409424266039,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_187 : safe 23432449105 23316249600 1 187 48 :=
  scan_sound 23432449105 23316249600 1 187 [(11,[]),(3,[]),(611931957451,[]),(251811909557,[]),(3,[]),(330258734833,[]),(770862197219,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(58873012631,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(790449124907,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(389758946779,[]),(952344989381,[]),(3,[]),(5,[]),(13,[]),(3,[]),(277265536591,[]),(11,[]),(3,[]),(862063469173,[]),(7,[]),(3,[]),(1038465890467,[]),(5,[]),(3,[]),(1094665008649,[]),(969815768891,[]),(3,[]),(5,[]),(643357641953,[]),(3,[]),(928830625981,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_283 : safe 23432449105 23316249600 1 283 48 :=
  scan_sound 23432449105 23316249600 1 283 [(517272259247,[]),(3,[]),(7,[]),(17,[]),(3,[]),(749555379217,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(550777687223,[]),(3,[]),(65,[]),(1204635921437,[]),(3,[]),(912406059673,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(372776135231,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(145727925103,[]),(942615864569,[]),(3,[]),(302092087957,[]),(5,[]),(3,[]),(1057555608259,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1385996033537,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_379 : safe 23432449105 23316249600 1 379 48 :=
  scan_sound 23432449105 23316249600 1 379 [(95,[]),(3,[]),(1095314022667,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(871967260553,[]),(3,[]),(951464064421,[]),(13,[]),(3,[]),(11,[]),(1034304859709,[]),(3,[]),(7,[]),(5,[]),(3,[]),(842009889799,[]),(1546203540881,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1471378169371,[]),(155,[]),(3,[]),(19,[]),(1473712867379,[]),(3,[]),(101389912207,[]),(5,[]),(3,[]),(1034388300469,[]),(11,[]),(3,[]),(5,[]),(1611564596813,[]),(3,[]),(773369668681,[]),(1467985551227,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_475 : safe 23432449105 23316249600 1 475 48 :=
  scan_sound 23432449105 23316249600 1 475 [(5,[]),(3,[]),(1853382410539,[]),(13,[]),(3,[]),(5,[]),(1759585448003,[]),(3,[]),(2020410977311,[]),(17,[]),(3,[]),(7,[]),(1937219164919,[]),(3,[]),(1005109763827,[]),(5,[]),(3,[]),(154701269209,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2205778537741,[]),(2333870556287,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1423177773881,[]),(3,[]),(5,[]),(2188333192583,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1166656102327,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_571 : safe 23432449105 23316249600 1 571 17 :=
  scan_sound 23432449105 23316249600 1 571 [(65,[]),(3,[]),(5,[]),(1258688348213,[]),(3,[]),(7,[]),(11,[]),(3,[]),(579671768383,[]),(19,[]),(3,[]),(1483022400997,[]),(5,[]),(3,[]),(427367404819,[]),(2257725651581,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_91 : safe 23432449105 23316249600 2 91 48 :=
  scan_sound 23432449105 23316249600 2 91 [(7,[]),(3,[]),(5,[]),(31645922576309,[]),(3,[]),(29754692321021,[]),(35068703498309,[]),(3,[]),(65,[]),(47284504768301,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4069212726389,[]),(3,[]),(5988666646541,[]),(7,[]),(3,[]),(64935413225189,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(83233988859941,[]),(3,[]),(5,[]),(53255462796749,[]),(3,[]),(7,[]),(95,[]),(3,[]),(47595974195909,[]),(13,[]),(3,[]),(113184734240429,[]),(5,[]),(3,[]),(38659821521261,[]),(41411281392221,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_187 : safe 23432449105 23316249600 2 187 48 :=
  scan_sound 23432449105 23316249600 2 187 [(11,[]),(3,[]),(26195,[]),(36228716124149,[]),(3,[]),(95,[]),(26488321214981,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(43706749142069,[]),(3,[]),(20739767670989,[]),(233198552251901,[]),(3,[]),(204161097932069,[]),(5,[]),(3,[]),(95,[]),(190827659989781,[]),(3,[]),(5,[]),(13,[]),(3,[]),(57107597580221,[]),(11,[]),(3,[]),(283929771222389,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(158432538909461,[]),(3,[]),(5,[]),(95,[]),(3,[]),(136720781910341,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_283 : safe 23432449105 23316249600 2 283 32 :=
  scan_sound 23432449105 23316249600 2 283 [(91711442872829,[]),(3,[]),(7,[]),(17,[]),(3,[]),(137173773483389,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(319011470487149,[]),(3,[]),(95,[]),(287920794975749,[]),(3,[]),(299566390182029,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(511075833778781,[]),(3,[]),(5,[]),(276723613337429,[]),(3,[]),(11,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_3_91 : safe 23432449105 23316249600 3 91 9 :=
  scan_sound 23432449105 23316249600 3 91 [(7,[]),(3,[]),(5,[]),(3044748907914197,[]),(3,[]),(3679992347619001,[]),(65,[]),(3,[]),(3798330070194967,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 23432449105 23316249600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=257) (join (join z_2_1_2_1_1_1_91 (join z_2_1_2_1_1_1_187 z_2_1_2_1_1_1_283)) (join z_2_1_2_1_1_1_379 (join z_2_1_2_1_1_1_475 z_2_1_2_1_1_1_571))) (by decide)
  · exact block (n:=128) (join z_2_1_2_1_1_2_91 (join z_2_1_2_1_1_2_187 z_2_1_2_1_1_2_283)) (by decide)
  · exact block (n:=9) z_2_1_2_1_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 263285945 259069440 [89] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => wide 237204935293 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 30478538655941 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [89] := branch (takeCase (fun _ _ _ _ => wide 56900348171 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1665883856755 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 89] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [89] := branch (takeCase (fun _ _ _ _ => wide 19947198547 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4510674356363 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [89] := branch (takeCase (fun _ _ _ _ => wide 3326126447437 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 89] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [89] := branch (takeCase (fun _ _ _ _ => wide 664439410469 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [89] := branch (takeCase (fun _ _ _ _ => wide 52217692272059 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 89] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (capEnd (by decide))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [89] := branch (takeCase (fun _ _ _ _ => common 845 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 89] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 31, 89] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_91 : safe 19357240565 19277015040 1 91 48 :=
  scan_sound 19357240565 19277015040 1 91 [(7,[]),(3,[]),(5,[]),(101105259121,[]),(3,[]),(351786722813,[]),(65,[]),(3,[]),(306117465779,[]),(144798943093,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(148322870555,[]),(7,[]),(3,[]),(115,[]),(175400241043,[]),(3,[]),(11,[]),(5,[]),(3,[]),(175272247373,[]),(95,[]),(3,[]),(5,[]),(20621677765,[]),(3,[]),(7,[]),(314008559611,[]),(3,[]),(260407250375,[]),(13,[]),(3,[]),(355939663157,[]),(5,[]),(3,[]),(402421311083,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_187 : safe 19357240565 19277015040 1 187 48 :=
  scan_sound 19357240565 19277015040 1 187 [(11,[]),(3,[]),(292602025583,[]),(239749283857,[]),(3,[]),(253629887645,[]),(62456704423,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(626288428363,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(611327871055,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(141694246463,[]),(690545191393,[]),(3,[]),(5,[]),(13,[]),(3,[]),(512595912611,[]),(11,[]),(3,[]),(973358107601,[]),(7,[]),(3,[]),(530546808167,[]),(5,[]),(3,[]),(785036837333,[]),(870207955999,[]),(3,[]),(5,[]),(783687316429,[]),(3,[]),(933607893113,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_283 : safe 19357240565 19277015040 1 283 48 :=
  scan_sound 19357240565 19277015040 1 283 [(303797003395,[]),(3,[]),(7,[]),(17,[]),(3,[]),(459013458749,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(882193535467,[]),(3,[]),(65,[]),(1174059610201,[]),(3,[]),(431048133413,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(908008645843,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(973958768195,[]),(93057248773,[]),(3,[]),(705306743153,[]),(5,[]),(3,[]),(1138189686023,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(722911397485,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_379 : safe 19357240565 19277015040 1 379 48 :=
  scan_sound 19357240565 19277015040 1 379 [(95,[]),(3,[]),(1409927498159,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1338201230677,[]),(3,[]),(1282837350209,[]),(13,[]),(3,[]),(11,[]),(81856686073,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1364423972603,[]),(214398480061,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1003440261503,[]),(155,[]),(3,[]),(19,[]),(1047402845623,[]),(3,[]),(835689127139,[]),(5,[]),(3,[]),(1138792947473,[]),(11,[]),(3,[]),(5,[]),(1362127865545,[]),(3,[]),(1225012552469,[]),(557041262431,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_475 : safe 19357240565 19277015040 1 475 48 :=
  scan_sound 19357240565 19277015040 1 475 [(5,[]),(3,[]),(1355296962383,[]),(13,[]),(3,[]),(5,[]),(142244242567,[]),(3,[]),(1442217201971,[]),(17,[]),(3,[]),(7,[]),(152390849323,[]),(3,[]),(887400007031,[]),(5,[]),(3,[]),(1509922440293,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1324673238665,[]),(1759978627603,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(954855458629,[]),(3,[]),(5,[]),(1049992983163,[]),(3,[]),(19,[]),(7,[]),(3,[]),(155,[]),(13,[]),(3,[]),(1027932326123,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_571 : safe 19357240565 19277015040 1 571 48 :=
  scan_sound 19357240565 19277015040 1 571 [(65,[]),(3,[]),(5,[]),(99062859409,[]),(3,[]),(7,[]),(11,[]),(3,[]),(2156239268819,[]),(19,[]),(3,[]),(1357399351937,[]),(5,[]),(3,[]),(648941932823,[]),(934263308089,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(2314473001981,[]),(3,[]),(1489133836841,[]),(155,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1283291710711,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1776431112785,[]),(115,[]),(3,[]),(1355765621735,[]),(11,[]),(3,[]),(1582603125845,[]),(5,[]),(3,[]),(868921003403,[]),(926088552013,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_667 : safe 19357240565 19277015040 1 667 28 :=
  scan_sound 19357240565 19277015040 1 667 [(23,[]),(3,[]),(11,[]),(1147751513137,[]),(3,[]),(630621820349,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(2540324246635,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(1921957864093,[]),(3,[]),(23,[]),(5,[]),(3,[]),(16213913183,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_91 : safe 19357240565 19277015040 2 91 48 :=
  scan_sound 19357240565 19277015040 2 91 [(7,[]),(3,[]),(5,[]),(4570529561617,[]),(3,[]),(37954008943033,[]),(1994037678433,[]),(3,[]),(65,[]),(43227682508329,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(31158704082313,[]),(7,[]),(3,[]),(11470076146561,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(2516877248449,[]),(3,[]),(5,[]),(61344725557321,[]),(3,[]),(7,[]),(95,[]),(3,[]),(56390868409825,[]),(13,[]),(3,[]),(38798064215977,[]),(5,[]),(3,[]),(98214482849641,[]),(69756496804249,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_187 : safe 19357240565 19277015040 2 187 48 :=
  scan_sound 19357240565 19277015040 2 187 [(11,[]),(3,[]),(26195,[]),(67287293662033,[]),(3,[]),(95,[]),(63090923004961,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(84323482572433,[]),(3,[]),(183660755605321,[]),(200559006676153,[]),(3,[]),(32157445776577,[]),(5,[]),(3,[]),(95,[]),(76115831578609,[]),(3,[]),(5,[]),(13,[]),(3,[]),(210888408785785,[]),(11,[]),(3,[]),(208744982250193,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(229102098488305,[]),(3,[]),(5,[]),(95,[]),(3,[]),(235260041436769,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_283 : safe 19357240565 19277015040 2 283 40 :=
  scan_sound 19357240565 19277015040 2 283 [(285166883360953,[]),(3,[]),(7,[]),(17,[]),(3,[]),(36192774128185,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(147365117148265,[]),(3,[]),(95,[]),(357434234552353,[]),(3,[]),(18748712980489,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(354545126286745,[]),(3,[]),(5,[]),(279239753386801,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(138708199017313,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_91 : safe 19357240565 19277015040 3 91 11 :=
  scan_sound 19357240565 19277015040 3 91 [(7,[]),(3,[]),(5,[]),(1304202052479409,[]),(3,[]),(3128034063645893,[]),(65,[]),(3,[]),(2669383852302539,[]),(65,[]),(3,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 19357240565 19277015040 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=316) (join (join z_2_2_1_1_1_1_91 (join z_2_2_1_1_1_1_187 z_2_2_1_1_1_1_283)) (join (join z_2_2_1_1_1_1_379 z_2_2_1_1_1_1_475) (join z_2_2_1_1_1_1_571 z_2_2_1_1_1_1_667))) (by decide)
  · exact block (n:=136) (join z_2_2_1_1_1_2_91 (join z_2_2_1_1_1_2_187 z_2_2_1_1_1_2_283)) (by decide)
  · exact block (n:=11) z_2_2_1_1_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 217497085 214189056 [89] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 1534045204793 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 29994636164065 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [89] := branch (takeCase (fun _ _ _ _ => wide 26914904527 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8314021443047 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 89] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [89] := branch (takeCase (fun _ _ _ _ => wide 17720737367 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5419461393967 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [89] := branch (takeCase (fun _ _ _ _ => wide 672833407553 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 89] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [89] := branch (takeCase (fun _ _ _ _ => wide 294612242113 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [89] := branch (takeCase (fun _ _ _ _ => wide 35562382286623 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 89] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [89] := branch (takeCase (fun _ _ _ _ => wide 2742245978087 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 89] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 31, 89] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [89] := branch (takeCase (fun _ _ _ _ => wide 22396163083 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 712190216963 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [89] := branch (takeCase (fun _ _ _ _ => wide 1300841322133 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 89] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [89] := branch (takeCase (fun _ _ _ _ => wide 1557807743021 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [89] := branch (takeCase (fun _ _ _ _ => wide 22502615611571 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 89] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [89] := branch (takeCase (fun _ _ _ _ => wide 28699938625627 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 89] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 89] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [89] := branch (takeCase (fun _ _ _ _ => wide 1217483565865 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [89] := branch (takeCase (fun _ _ _ _ => wide 40276856602615 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 89] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [89] := branch (takeCase (fun _ _ _ _ => wide 12913830142655 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 89] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 89] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [89] := branch (takeCase (fun _ _ _ _ => wide 23241331500883 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 89] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 89] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 31, 89] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_91 : safe 13244427755 13160448000 1 91 48 :=
  scan_sound 13244427755 13160448000 1 91 [(7,[]),(3,[]),(5,[]),(86726183983,[]),(3,[]),(165172924451,[]),(65,[]),(3,[]),(133624226093,[]),(21300775339,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(306568116913,[]),(3,[]),(335543342021,[]),(7,[]),(3,[]),(115,[]),(329335135309,[]),(3,[]),(11,[]),(5,[]),(3,[]),(339735762899,[]),(95,[]),(3,[]),(5,[]),(289062231643,[]),(3,[]),(7,[]),(420877698277,[]),(3,[]),(360613721753,[]),(13,[]),(3,[]),(226513476587,[]),(5,[]),(3,[]),(183100900469,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_187 : safe 13244427755 13160448000 1 187 48 :=
  scan_sound 13244427755 13160448000 1 187 [(11,[]),(3,[]),(441972037361,[]),(211414168207,[]),(3,[]),(360691230083,[]),(421029937849,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(140013531541,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(523208741137,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(440430162209,[]),(489220344511,[]),(3,[]),(5,[]),(13,[]),(3,[]),(423148848701,[]),(11,[]),(3,[]),(240719515343,[]),(7,[]),(3,[]),(144675926777,[]),(5,[]),(3,[]),(206380354379,[]),(569775593281,[]),(3,[]),(5,[]),(341963617363,[]),(3,[]),(55771327271,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_283 : safe 13244427755 13160448000 1 283 48 :=
  scan_sound 13244427755 13160448000 1 283 [(665594139997,[]),(3,[]),(7,[]),(17,[]),(3,[]),(48959623907,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(80935528693,[]),(3,[]),(65,[]),(101550784327,[]),(3,[]),(667040478203,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(41478129421,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(852039314333,[]),(16079932699,[]),(3,[]),(395813387567,[]),(5,[]),(3,[]),(670648416089,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(250578507187,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_379 : safe 13244427755 13160448000 1 379 47 :=
  scan_sound 13244427755 13160448000 1 379 [(95,[]),(3,[]),(56793394097,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(132785319883,[]),(3,[]),(746240768351,[]),(13,[]),(3,[]),(11,[]),(974594608039,[]),(3,[]),(7,[]),(5,[]),(3,[]),(348466720229,[]),(232149720931,[]),(3,[]),(5,[]),(7,[]),(3,[]),(732295613921,[]),(155,[]),(3,[]),(19,[]),(842221348009,[]),(3,[]),(558597781757,[]),(5,[]),(3,[]),(620106867599,[]),(11,[]),(3,[]),(5,[]),(328038461143,[]),(3,[]),(544529134091,[]),(66172363777,[]),(3,[]),(65,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_91 : safe 13244427755 13160448000 2 91 48 :=
  scan_sound 13244427755 13160448000 2 91 [(7,[]),(3,[]),(5,[]),(24805380855439,[]),(3,[]),(14873462821351,[]),(23428463762239,[]),(3,[]),(65,[]),(11822914065271,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(37210378611919,[]),(3,[]),(7256238675991,[]),(7,[]),(3,[]),(32938279611679,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(7873151305951,[]),(3,[]),(5,[]),(45169269882199,[]),(3,[]),(7,[]),(95,[]),(3,[]),(52830987335359,[]),(13,[]),(3,[]),(43557021526519,[]),(5,[]),(3,[]),(73346111187511,[]),(6321720528391,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_187 : safe 13244427755 13160448000 2 187 48 :=
  scan_sound 13244427755 13160448000 2 187 [(11,[]),(3,[]),(26195,[]),(72385918744399,[]),(3,[]),(95,[]),(71039290957951,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(32034133064719,[]),(3,[]),(42356803896919,[]),(60168964257511,[]),(3,[]),(40044888404959,[]),(5,[]),(3,[]),(95,[]),(65778025514671,[]),(3,[]),(5,[]),(13,[]),(3,[]),(166350870618151,[]),(11,[]),(3,[]),(162090626613199,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(110761870312111,[]),(3,[]),(5,[]),(95,[]),(3,[]),(56031466198591,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_283 : safe 13244427755 13160448000 2 283 48 :=
  scan_sound 13244427755 13160448000 2 283 [(143592623907559,[]),(3,[]),(7,[]),(17,[]),(3,[]),(67965481687399,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(10303505497399,[]),(3,[]),(95,[]),(173672407729279,[]),(3,[]),(164231152151959,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(104058563049991,[]),(3,[]),(5,[]),(2993108378479,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(11044767025471,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_379 : safe 13244427755 13160448000 2 379 10 :=
  scan_sound 13244427755 13160448000 2 379 [(195134045231911,[]),(3,[]),(194981428644559,[]),(5,[]),(3,[]),(29416846965031,[]),(17,[]),(3,[]),(5,[]),(155,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_91 : safe 13244427755 13160448000 3 91 15 :=
  scan_sound 13244427755 13160448000 3 91 [(7,[]),(3,[]),(5,[]),(1583286018587887,[]),(3,[]),(964433144911451,[]),(65,[]),(3,[]),(2113269140481557,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 13244427755 13160448000 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=191) (join (join z_3_1_1_1_1_1_91 z_3_1_1_1_1_1_187) (join z_3_1_1_1_1_1_283 z_3_1_1_1_1_1_379)) (by decide)
  · exact block (n:=154) (join (join z_3_1_1_1_1_2_91 z_3_1_1_1_1_2_187) (join z_3_1_1_1_1_2_283 z_3_1_1_1_1_2_379)) (by decide)
  · exact block (n:=15) z_3_1_1_1_1_3_91 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 148813795 146227200 [89] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 203996678759 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 16903463536831 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [89] := branch (takeCase (fun _ _ _ _ => wide 37511050321 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6129879827129 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [89] := branch (takeCase (fun _ _ _ _ => wide 70368894575761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 89] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (capEnd (by decide))))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [89] := branch (takeCase (fun _ _ _ _ => wide 43360656137 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2748987861553 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [89] := branch (takeCase (fun _ _ _ _ => wide 576329440727 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 89] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [89] := branch (takeCase (fun _ _ _ _ => wide 205104497119 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [89] := branch (takeCase (fun _ _ _ _ => wide 6111180291649 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 89] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [89] := branch (takeCase (fun _ _ _ _ => wide 26400655896953 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 89] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 31, 89] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [89] := branch (takeCase (fun _ _ _ _ => wide 4323130069 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3753134784221 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [89] := branch (takeCase (fun _ _ _ _ => wide 1034758821259 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 89] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [89] := branch (takeCase (fun _ _ _ _ => wide 188853712883 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [89] := branch (takeCase (fun _ _ _ _ => wide 12887193294893 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 89] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [89] := branch (takeCase (fun _ _ _ _ => wide 6464540141701 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 89] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 89] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [89] := branch (takeCase (fun _ _ _ _ => wide 814111196791 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 41265266287439 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [89] := branch (takeCase (fun _ _ _ _ => wide 23986905595561 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 89] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [89] := branch (takeCase (fun _ _ _ _ => wide 10302338451617 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 89] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 89] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [89] := branch (takeCase (fun _ _ _ _ => wide 14834020922509 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 89] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 89] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 89] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [89] := branch (takeCase (fun _ _ _ _ => wide 11447337547 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1560823522115 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [89] := branch (takeCase (fun _ _ _ _ => wide 526199227477 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [89] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 89] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [89] := branch (takeCase (fun _ _ _ _ => wide 137432782829 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 55256547731893 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [89] := branch (takeCase (fun _ _ _ _ => wide 16656380786579 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 89] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [89] := branch (takeCase (fun _ _ _ _ => wide 4896274539163 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 89] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 89] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [89] := branch (takeCase (fun _ _ _ _ => wide 127120045033 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 231603503583761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [89] := branch (takeCase (fun _ _ _ _ => wide 5708515762231 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 89] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [89] := branch (takeCase (fun _ _ _ _ => wide 5868706766591 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 89] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 89] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [89] := branch (takeCase (fun _ _ _ _ => wide 6852595874707 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 89] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 89] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 89] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [89] := branch (takeCase (fun _ _ _ _ => wide 31471672759 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 31992303406223 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [89] := branch (takeCase (fun _ _ _ _ => wide 12704027893609 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 89] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [89] := branch (takeCase (fun _ _ _ _ => wide 7397616345953 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 89] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 89] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [89] := branch (takeCase (fun _ _ _ _ => wide 6458840238157 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 89] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 89] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 89] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [89] := branch (takeCase (fun _ _ _ _ => wide 4313112199123 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 89] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 89] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 89] := branch (takeCase row_6_1 (capEnd (by decide)))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [89] := branch (takeCase (fun _ _ _ _ => wide 38170323044191 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 89] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 89] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 89] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 31, 89] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 89, 93, 95, 115, 155, 195, 247, 267, 285, 299, 345, 403, 437, 445, 465, 589, 713, 741, 897, 1157, 1209, 1235, 1311, 1335, 1495, 1691, 1767, 2015, 2047, 2139, 2185, 2759, 2945, 3471, 3565, 3705, 4485, 5073, 5681, 5785, 6045, 6141, 6555, 7657, 8277, 8455, 8835, 9269, 10235, 10695, 13547, 13795, 17043, 17355, 21983, 22971, 25365, 26611, 27807, 28405, 30705, 35867, 38285, 38893, 40641, 41385, 46345, 52421, 63457, 65949, 67735, 79833, 85215, 107601, 109915, 114855, 116679, 133055, 139035, 157263, 176111, 179335, 190371, 194465, 203205, 262105, 317285, 329745, 399165, 505609, 528333, 538005, 583395, 681473, 786315, 824941, 880555, 951855, 1205683, 1516827, 2044419, 2474823, 2528045, 2641665, 3407365, 3617049, 4124705, 6028415, 7584135, 10222095, 12374115, 15673879, 18085245, 47021637, 78369395]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 235108185 31 31 229378215 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 91 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*31^g*89^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*31^g*89^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 89 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 235108185 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 89))
  have ml : 91^3 ≤ m := by
    change 91*(91*91) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 91 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 91 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 91^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 91) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 235108185*91^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 91 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 91) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=89) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*31^g*89^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (89^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 13),
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 31),
        sigSum (by norm_num : Nat.Prime 89)]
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
    have lim : 3*N*91^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*89^(h-1)*m
  have en : 3*N*m = 235108185*M := by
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
  have pq : 91*91 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 89) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (47021637*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 235108185*M = 47021637*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (47021637*M) := (show Odd 47021637 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 89 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (89, 1, false)] 91 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*89^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := caseJ
