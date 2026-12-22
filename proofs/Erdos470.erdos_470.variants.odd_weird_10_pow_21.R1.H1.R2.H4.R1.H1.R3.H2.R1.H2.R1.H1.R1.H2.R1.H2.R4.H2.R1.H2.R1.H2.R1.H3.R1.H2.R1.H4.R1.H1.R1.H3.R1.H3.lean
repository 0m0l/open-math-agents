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
private lemma z_1_1_1_1_1_1_129 : safe 85413835 84295680 1 129 48 :=
  scan_sound 85413835 84295680 1 129 [(3,[]),(692857765,[(59,0),(404,304),(19,0),(303,303),(5,0),(303,303),(23,0),(67,0),(202,302),(5,0),(53,0),(303,303),(17,0)]),(7,[]),(3,[]),(115,[]),(794646317,[(202,402),(404,404),(202,402),(11,0),(13,0),(403,404),(202,402),(905,407),(202,402),(29,0),(202,402),(503,405)]),(3,[]),(11,[]),(5,[]),(3,[]),(1198434547,[(202,302),(11,0),(23,0),(411,313),(97,0),(13,0),(202,302),(17,0),(202,302),(504,304)]),(95,[]),(3,[]),(5,[]),(1105367675,[(29,0),(139,0),(13,0),(202,502),(5,0),(11,0),(704,804),(202,802),(305,503)]),(3,[]),(7,[]),(1171212485,[(11,0),(202,402),(905,407),(23,0),(5,0),(202,402),(803,411),(202,402),(59,0)]),(3,[]),(1599870457,[(202,302),(29,0),(202,302),(5,0),(202,302),(303,303),(202,302),(17,0)]),(13,[]),(3,[]),(1380664843,[(202,302),(5,0),(202,302),(405,308),(11,0),(23,0),(5,0),(303,303)]),(5,[]),(3,[]),(2444262997,[(202,302),(13,0),(202,302),(17,0),(202,302),(303,303),(202,302)]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2720737105,[(37,0),(23,0),(202,302),(13,0),(5,0),(11,0),(31,0)]),(485,[]),(3,[]),(788330659,[(17,0),(29,0),(5,0),(19,0),(103,0),(303,303)]),(761769497,[(11,0),(202,402),(17,0),(109,0),(803,405),(29,0)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(3388741493,[(404,404),(202,402),(109,0),(5,0),(403,404),(29,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3704450417,[(202,402),(403,404),(5,0),(13,0),(23,0)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_225 : safe 85413835 84295680 1 225 2 :=
  scan_sound 85413835 84295680 1 225 [(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_129 : safe 85413835 84295680 2 129 48 :=
  scan_sound 85413835 84295680 2 129 [(3,[]),(68257634999,[]),(7,[]),(3,[]),(129978745535,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(80610920063,[]),(3,[]),(5,[]),(220226336759,[]),(3,[]),(7,[]),(95,[]),(3,[]),(141543843935,[]),(13,[]),(3,[]),(364651602071,[]),(5,[]),(3,[]),(461148322007,[]),(417737452199,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(214939369199,[]),(3,[]),(95,[]),(96891927071,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(320140381103,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_225 : safe 85413835 84295680 2 225 2 :=
  scan_sound 85413835 84295680 2 225 [(3,[]),(18370896119,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_129 : safe 85413835 84295680 3 129 48 :=
  scan_sound 85413835 84295680 3 129 [(3,[]),(23233261780669,[]),(7,[]),(3,[]),(115,[]),(18600729413717,[]),(3,[]),(11,[]),(5,[]),(3,[]),(44987732846347,[]),(1235,[]),(3,[]),(5,[]),(51578426795171,[]),(3,[]),(7,[]),(24585101233949,[]),(3,[]),(68593521154441,[]),(13,[]),(3,[]),(29156561607379,[]),(5,[]),(3,[]),(71302654603597,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(86115779268817,[]),(485,[]),(3,[]),(129504397166491,[]),(103669333611497,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(57886789167533,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(35992941264689,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_225 : safe 85413835 84295680 3 225 2 :=
  scan_sound 85413835 84295680 3 225 [(3,[]),(95,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 85413835 84295680 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=50) (join z_1_1_1_1_1_1_129 z_1_1_1_1_1_1_225) (by decide)
  · exact block (n:=50) (join z_1_1_1_1_1_2_129 z_1_1_1_1_1_2_225) (by decide)
  · exact block (n:=50) (join z_1_1_1_1_1_3_129 z_1_1_1_1_1_3_225) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_129 : safe 8285141995 8177541120 1 129 48 :=
  scan_sound 8285141995 8177541120 1 129 [(3,[]),(71792755141,[]),(7,[]),(3,[]),(115,[]),(144988568141,[]),(3,[]),(11,[]),(5,[]),(3,[]),(49091754451,[]),(95,[]),(3,[]),(5,[]),(164305186907,[]),(3,[]),(7,[]),(106583110373,[]),(3,[]),(163731168409,[]),(13,[]),(3,[]),(249773444587,[]),(5,[]),(3,[]),(248911696501,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(59721010417,[]),(485,[]),(3,[]),(253216647043,[]),(271399151801,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(72818212757,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(38008440593,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_225 : safe 8285141995 8177541120 1 225 3 :=
  scan_sound 8285141995 8177541120 1 225 [(3,[]),(95,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_129 : safe 8285141995 8177541120 2 129 48 :=
  scan_sound 8285141995 8177541120 2 129 [(3,[]),(14040624566807,[]),(7,[]),(3,[]),(9764431591199,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(1555459519199,[]),(3,[]),(5,[]),(10557491656535,[]),(3,[]),(7,[]),(95,[]),(3,[]),(7267984171199,[]),(13,[]),(3,[]),(44078324237303,[]),(5,[]),(3,[]),(30546407130167,[]),(45372338563079,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(16521669280079,[]),(3,[]),(95,[]),(51901110659711,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(36742346745359,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_225 : safe 8285141995 8177541120 2 225 3 :=
  scan_sound 8285141995 8177541120 2 225 [(3,[]),(5767687798871,[]),(485,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_129 : safe 8285141995 8177541120 3 129 2 :=
  scan_sound 8285141995 8177541120 3 129 [(3,[]),(2057816808508381,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 8285141995 8177541120 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=51) (join z_1_1_1_1_2_1_129 z_1_1_1_1_2_1_225) (by decide)
  · exact block (n:=51) (join z_1_1_1_1_2_2_129 z_1_1_1_1_2_2_225) (by decide)
  · exact block (n:=2) z_1_1_1_1_2_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 880555 860160 [97] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 44271244847 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 155 (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_129 : safe 2647828885 2615800320 1 129 48 :=
  scan_sound 2647828885 2615800320 1 129 [(3,[]),(27169162171,[]),(7,[]),(3,[]),(115,[]),(22022387507,[]),(3,[]),(11,[]),(5,[]),(3,[]),(50073073837,[]),(95,[]),(3,[]),(5,[]),(74086114853,[]),(3,[]),(7,[]),(51812731547,[]),(3,[]),(49468999399,[]),(13,[]),(3,[]),(68020471957,[]),(5,[]),(3,[]),(80172659467,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(18272791183,[]),(485,[]),(3,[]),(51719007997,[]),(21849676487,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(37814296043,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(37571797103,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_225 : safe 2647828885 2615800320 1 225 12 :=
  scan_sound 2647828885 2615800320 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(86575757407,[]),(119882227649,[]),(3,[]),(5,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_129 : safe 2647828885 2615800320 2 129 48 :=
  scan_sound 2647828885 2615800320 2 129 [(3,[]),(4529966847593,[]),(7,[]),(3,[]),(6572102326625,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(3226681443233,[]),(3,[]),(5,[]),(9182327544617,[]),(3,[]),(7,[]),(95,[]),(3,[]),(693110515649,[]),(13,[]),(3,[]),(6475871891081,[]),(5,[]),(3,[]),(13677471130697,[]),(8520692044409,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(8699439128369,[]),(3,[]),(95,[]),(16166901995009,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(17407134878321,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_225 : safe 2647828885 2615800320 2 225 12 :=
  scan_sound 2647828885 2615800320 2 225 [(3,[]),(1715842295849,[]),(485,[]),(3,[]),(19521867677345,[]),(5,[]),(3,[]),(95,[]),(20717514406865,[]),(3,[]),(5,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_129 : safe 2647828885 2615800320 3 129 19 :=
  scan_sound 2647828885 2615800320 3 129 [(3,[]),(613676151403939,[]),(7,[]),(3,[]),(115,[]),(1300167512054027,[]),(3,[]),(11,[]),(5,[]),(3,[]),(103894992313237,[]),(1235,[]),(3,[]),(5,[]),(1989373646514941,[]),(3,[]),(7,[]),(337746931808579,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 2647828885 2615800320 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=60) (join z_1_1_1_2_1_1_129 z_1_1_1_2_1_1_225) (by decide)
  · exact block (n:=60) (join z_1_1_1_2_1_2_129 z_1_1_1_2_1_2_225) (by decide)
  · exact block (n:=19) z_1_1_1_2_1_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 27297205 26691840 [97] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 27415005521 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1479924196337 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_3 : certified 846213355 827473920 [97] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [97] := branch (takeCase (fun _ _ _ _ => wide 402646677233 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [97] := branch (takeCase (fun _ _ _ _ => common 95 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [31, 97] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_129 : safe 1964518205 1942312960 1 129 48 :=
  scan_sound 1964518205 1942312960 1 129 [(3,[]),(40986463139,[]),(7,[]),(3,[]),(115,[]),(45491300699,[]),(3,[]),(11,[]),(5,[]),(3,[]),(43872115589,[]),(95,[]),(3,[]),(5,[]),(7204457277,[]),(3,[]),(7,[]),(19269970819,[]),(3,[]),(14872613999,[]),(13,[]),(3,[]),(43174886957,[]),(5,[]),(3,[]),(27209165939,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(40973110487,[]),(485,[]),(3,[]),(25432930133,[]),(70621589839,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(79904976979,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3431246775,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_225 : safe 1964518205 1942312960 1 225 20 :=
  scan_sound 1964518205 1942312960 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(11211345959,[]),(73697856249,[]),(3,[]),(5,[]),(13,[]),(3,[]),(78407125739,[]),(11,[]),(3,[]),(54493191017,[]),(7,[]),(3,[]),(333419279,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_129 : safe 1964518205 1942312960 2 129 48 :=
  scan_sound 1964518205 1942312960 2 129 [(3,[]),(1809279376993,[]),(7,[]),(3,[]),(3902901455769,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(1144779269593,[]),(3,[]),(5,[]),(5736675875617,[]),(3,[]),(7,[]),(95,[]),(3,[]),(4414122032889,[]),(13,[]),(3,[]),(11328191492993,[]),(5,[]),(3,[]),(1815031874881,[]),(7110459157489,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(5477948815081,[]),(3,[]),(95,[]),(9164964352825,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(12930158250025,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_225 : safe 1964518205 1942312960 2 225 20 :=
  scan_sound 1964518205 1942312960 2 225 [(3,[]),(9066444679713,[]),(485,[]),(3,[]),(2979618151129,[]),(5,[]),(3,[]),(95,[]),(8584966410889,[]),(3,[]),(5,[]),(13,[]),(3,[]),(5295206083281,[]),(11,[]),(3,[]),(16520396962409,[]),(7,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_129 : safe 1964518205 1942312960 3 129 24 :=
  scan_sound 1964518205 1942312960 3 129 [(3,[]),(104586316040267,[]),(7,[]),(3,[]),(115,[]),(803363069735539,[]),(3,[]),(11,[]),(5,[]),(3,[]),(57695114073389,[]),(1235,[]),(3,[]),(5,[]),(936488318184277,[]),(3,[]),(7,[]),(555238085580523,[]),(3,[]),(827981178492767,[]),(13,[]),(3,[]),(1603287621014693,[]),(5,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1964518205 1942312960 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=68) (join z_1_1_2_1_1_1_129 z_1_1_2_1_1_1_225) (by decide)
  · exact block (n:=68) (join z_1_1_2_1_1_2_129 z_1_1_2_1_1_2_225) (by decide)
  · exact block (n:=24) z_1_1_2_1_1_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 20252765 19819520 [97] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => wide 10209952009 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1336607658409 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_129 : safe 60900064355 60272399040 1 129 48 :=
  scan_sound 60900064355 60272399040 1 129 [(3,[]),(1521438921725,[]),(7,[]),(3,[]),(115,[]),(80303438149,[]),(3,[]),(11,[]),(5,[]),(3,[]),(510978685019,[]),(95,[]),(3,[]),(5,[]),(1702827915811,[]),(3,[]),(7,[]),(710399157277,[]),(3,[]),(471061466033,[]),(13,[]),(3,[]),(389504460851,[]),(5,[]),(3,[]),(1655704861229,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1819025898569,[]),(485,[]),(3,[]),(365549197835,[]),(1148869314769,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2120787341389,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1288152392041,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_225 : safe 60900064355 60272399040 1 225 33 :=
  scan_sound 60900064355 60272399040 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(383623862009,[]),(647639560807,[]),(3,[]),(5,[]),(13,[]),(3,[]),(2148962084021,[]),(11,[]),(3,[]),(1067641241207,[]),(7,[]),(3,[]),(1205538621713,[]),(5,[]),(3,[]),(137841299219,[]),(3248481143833,[]),(3,[]),(5,[]),(2513423340763,[]),(3,[]),(1619674979471,[]),(1568103707605,[]),(3,[]),(7,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_129 : safe 60900064355 60272399040 2 129 48 :=
  scan_sound 60900064355 60272399040 2 129 [(3,[]),(37073342254591,[]),(7,[]),(3,[]),(28275502654663,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(225553078790023,[]),(3,[]),(5,[]),(86778377454655,[]),(3,[]),(7,[]),(95,[]),(3,[]),(125141386169383,[]),(13,[]),(3,[]),(151006769011615,[]),(5,[]),(3,[]),(151053295954783,[]),(247928524845487,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(23622053315383,[]),(3,[]),(95,[]),(240536501881639,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(398060484069559,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_225 : safe 60900064355 60272399040 2 225 24 :=
  scan_sound 60900064355 60272399040 2 225 [(3,[]),(411039716572735,[]),(485,[]),(3,[]),(520589661914503,[]),(5,[]),(3,[]),(95,[]),(286289930268823,[]),(3,[]),(5,[]),(13,[]),(3,[]),(318682854916303,[]),(11,[]),(3,[]),(423796746594871,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(232730125041175,[])] (by decide)

private lemma row_1_1_2_2_1 : certified 60900064355 60272399040 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=81) (join z_1_1_2_2_1_1_129 z_1_1_2_2_1_1_225) (by decide)
  · exact block (n:=72) (join z_1_1_2_2_1_2_129 z_1_1_2_2_1_2_225) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_2 : certified 627835715 615024480 [97] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ _ _ _ => wide 122463169399 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [97] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [97] := branch (takeCase (fun _ _ _ _ => wide 8836994691831 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [31, 97] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_1 : certified 465813595 455884800 [97] := branch (takeCase (fun _ _ _ _ => wide 692903807 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 864075213791 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [97] := branch (takeCase (fun _ _ _ _ => wide 223694140577 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 25542246836801 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [97] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 97] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [97] := branch (takeCase (fun _ _ _ _ => wide 129301583065 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 15583222300537 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [97] := branch (takeCase (fun _ _ _ _ => wide 4732640503303 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 97] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [97] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 97] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 31, 97] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_129 : safe 1622862865 1605832704 1 129 48 :=
  scan_sound 1622862865 1605832704 1 129 [(3,[]),(153794448487,[]),(7,[]),(3,[]),(23,[]),(3352425407,[]),(3,[]),(11,[]),(5,[]),(3,[]),(26902376353,[]),(19,[]),(3,[]),(5,[]),(114844492025,[]),(3,[]),(7,[]),(257742888647,[]),(3,[]),(175912569667,[]),(13,[]),(3,[]),(57700299049,[]),(5,[]),(3,[]),(10174915831,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(127576969099,[]),(97,[]),(3,[]),(86129563441,[]),(46207506083,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(118924348247,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(26083505387,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_225 : safe 1622862865 1605832704 1 225 30 :=
  scan_sound 1622862865 1605832704 1 225 [(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(48095590555,[]),(65127404549,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19232783887,[]),(11,[]),(3,[]),(155810661301,[]),(7,[]),(3,[]),(16157144419,[]),(5,[]),(3,[]),(8382471241,[]),(216865538555,[]),(3,[]),(5,[]),(282140655905,[]),(3,[]),(62714248189,[]),(299003689583,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_129 : safe 1622862865 1605832704 2 129 48 :=
  scan_sound 1622862865 1605832704 2 129 [(3,[]),(874391504717,[]),(7,[]),(3,[]),(28552251351077,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(4479830193509,[]),(3,[]),(5,[]),(14071641111821,[]),(3,[]),(7,[]),(19,[]),(3,[]),(18803642726405,[]),(13,[]),(3,[]),(45962254407149,[]),(5,[]),(3,[]),(22267627594925,[]),(6883982177693,[]),(3,[]),(5,[]),(11,[]),(3,[]),(403,[]),(51732826155317,[]),(3,[]),(19,[]),(61234805139269,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(24760969904501,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_225 : safe 1622862865 1605832704 2 225 30 :=
  scan_sound 1622862865 1605832704 2 225 [(3,[]),(57522247057421,[]),(97,[]),(3,[]),(3540384357989,[]),(5,[]),(3,[]),(19,[]),(64008868430933,[]),(3,[]),(5,[]),(13,[]),(3,[]),(53859705516797,[]),(11,[]),(3,[]),(79169951858357,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(115944659089493,[]),(3,[]),(5,[]),(19,[]),(3,[]),(88075203775109,[]),(84108876567869,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_129 : safe 1622862865 1605832704 3 129 28 :=
  scan_sound 1622862865 1605832704 3 129 [(3,[]),(1304287765708783,[]),(7,[]),(3,[]),(115,[]),(471793821151991,[]),(3,[]),(11,[]),(5,[]),(3,[]),(365543618481193,[]),(247,[]),(3,[]),(5,[]),(572412628253489,[]),(3,[]),(7,[]),(176252715547151,[]),(3,[]),(154322076666739,[]),(13,[]),(3,[]),(54676265079361,[]),(5,[]),(3,[]),(855591995208991,[]),(13,[]),(3,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1622862865 1605832704 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=78) (join z_1_2_1_1_1_1_129 z_1_2_1_1_1_1_225) (by decide)
  · exact block (n:=78) (join z_1_2_1_1_1_2_129 z_1_2_1_1_1_2_225) (by decide)
  · exact block (n:=28) z_1_2_1_1_1_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 16730545 16386048 [97] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 55083481301 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1676446706933 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_2 : certified 518646895 508479552 [97] := branch (takeCase (fun _ _ _ _ => wide 8857804715 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1017815761931 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [97] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [97] := branch (takeCase (fun _ _ _ _ => wide 7292887058795 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [31, 97] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 384802535 377561856 [97] := branch (takeCase (fun _ _ _ _ => wide 26450911507 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1031911806451 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [97] := branch (takeCase (fun _ _ _ _ => wide 399845552605 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 104406842817541 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [97] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 97] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [97] := branch (takeCase (fun _ _ _ _ => wide 15579261029 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7251483838085 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [97] := branch (takeCase (fun _ _ _ _ => wide 4089172775675 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 97] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [97] := branch (takeCase (fun _ _ _ _ => wide 9660534898915 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 97] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 31, 97] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_129 : safe 30834394435 30515036160 1 129 48 :=
  scan_sound 30834394435 30515036160 1 129 [(3,[]),(633521362141,[]),(7,[]),(3,[]),(115,[]),(523121109797,[]),(3,[]),(11,[]),(5,[]),(3,[]),(460159660027,[]),(95,[]),(3,[]),(5,[]),(318228173891,[]),(3,[]),(7,[]),(571601929469,[]),(3,[]),(995134688785,[]),(13,[]),(3,[]),(398015801683,[]),(5,[]),(3,[]),(393266433037,[]),(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(414570795433,[]),(485,[]),(3,[]),(376293055531,[]),(1187922051377,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1227167789,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(423390708425,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_225 : safe 30834394435 30515036160 1 225 32 :=
  scan_sound 30834394435 30515036160 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(674508113497,[]),(437401439879,[]),(3,[]),(5,[]),(13,[]),(3,[]),(662101565845,[]),(11,[]),(3,[]),(1543572280855,[]),(7,[]),(3,[]),(922051313521,[]),(5,[]),(3,[]),(73835656627,[]),(1497115575161,[]),(3,[]),(5,[]),(1315262548091,[]),(3,[]),(940393641391,[]),(370804637621,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_129 : safe 30834394435 30515036160 2 129 48 :=
  scan_sound 30834394435 30515036160 2 129 [(3,[]),(88012063840031,[]),(7,[]),(3,[]),(83313912952295,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(53917372294055,[]),(3,[]),(5,[]),(30429055394399,[]),(3,[]),(7,[]),(95,[]),(3,[]),(94497613879943,[]),(13,[]),(3,[]),(55627542729215,[]),(5,[]),(3,[]),(30162679144511,[]),(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2015,[]),(158269397375639,[]),(3,[]),(95,[]),(232346473391687,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(276125837830487,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_225 : safe 30834394435 30515036160 2 225 32 :=
  scan_sound 30834394435 30515036160 2 225 [(3,[]),(131457235182431,[]),(485,[]),(3,[]),(159173497665191,[]),(5,[]),(3,[]),(95,[]),(233403577485047,[]),(3,[]),(5,[]),(13,[]),(3,[]),(197086248010415,[]),(11,[]),(3,[]),(29422073528087,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(390664197006071,[]),(3,[]),(5,[]),(95,[]),(3,[]),(116030701166087,[]),(164889599287151,[]),(3,[]),(7,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 30834394435 30515036160 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=80) (join z_1_3_1_1_1_1_129 z_1_3_1_1_1_1_225) (by decide)
  · exact block (n:=80) (join z_1_3_1_1_1_2_129 z_1_3_1_1_1_2_225) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 317880355 311377920 [97] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 378334347383 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [97] := branch (takeCase (fun _ _ _ _ => wide 7639000073 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7168179318953 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [97] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 97] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [97] := branch (takeCase (fun _ _ _ _ => wide 98712255233 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2886624034465 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [97] := branch (takeCase (fun _ _ _ _ => wide 3959211333727 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 97] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [97] := branch (takeCase (fun _ _ _ _ => wide 1788382172327 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 97] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 31, 97] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [97] := branch (takeCase (fun _ _ _ _ => wide 339805718381 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 52000947419789 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [97] := branch (takeCase (fun _ _ _ _ => wide 15902581868531 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 97] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [97] := branch (takeCase (fun _ _ _ _ => wide 3934658063131 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 97] := branch (takeCase row_1_4_2_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 97] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (capEnd (by decide))))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [97] := branch (takeCase (fun _ _ _ _ => wide 2071651592831 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 97] := branch (takeCase row_1_5_1_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 97] := branch (takeCase row_1_5_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 31, 97] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_129 : safe 1110379855 1101864960 1 129 48 :=
  scan_sound 1110379855 1101864960 1 129 [(3,[]),(26855988217,[(31,0)]),(7,[]),(3,[]),(115,[]),(14326549409,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3440856319,[]),(95,[]),(3,[]),(5,[]),(20780266151,[]),(3,[]),(7,[]),(17089660313,[]),(3,[]),(28477539997,[]),(13,[]),(3,[]),(2008137847,[]),(5,[]),(3,[]),(35920125289,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2912677717,[]),(485,[]),(3,[]),(37128322927,[]),(2077988669,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(44701725449,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(13689267701,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_225 : safe 1110379855 1101864960 1 225 48 :=
  scan_sound 1110379855 1101864960 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(31936983109,[]),(5002241819,[]),(3,[]),(5,[]),(13,[]),(3,[]),(49258591057,[]),(11,[]),(3,[]),(38477342059,[]),(7,[]),(3,[]),(50319159421,[]),(5,[]),(3,[]),(30611736919,[]),(36714021605,[]),(3,[]),(5,[]),(31605189503,[]),(3,[]),(13762296355,[]),(10584486641,[]),(3,[]),(7,[]),(17,[]),(3,[]),(17084137039,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(58804741097,[]),(3,[]),(65,[]),(42200691395,[]),(3,[]),(28796183239,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_321 : safe 1110379855 1101864960 1 321 35 :=
  scan_sound 1110379855 1101864960 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2277267809,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(64430492209,[]),(37398025319,[]),(3,[]),(27005651275,[]),(5,[]),(3,[]),(35920462429,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(57810071135,[]),(3,[]),(13,[]),(95,[]),(3,[]),(25535909653,[]),(5,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_129 : safe 1110379855 1101864960 2 129 48 :=
  scan_sound 1110379855 1101864960 2 129 [(3,[]),(261553918163,[]),(7,[]),(3,[]),(1099372187387,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(4783764197819,[]),(3,[]),(5,[]),(5155128267539,[]),(3,[]),(7,[]),(95,[]),(3,[]),(2274611143451,[]),(13,[]),(3,[]),(2175210231347,[]),(5,[]),(3,[]),(2987356577651,[]),(1469435483267,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(5555637297131,[]),(3,[]),(95,[]),(5917506997211,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(10931118157739,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_225 : safe 1110379855 1101864960 2 225 48 :=
  scan_sound 1110379855 1101864960 2 225 [(3,[]),(7581337845779,[]),(485,[]),(3,[]),(5575931250875,[]),(5,[]),(3,[]),(95,[]),(10842835568843,[]),(3,[]),(5,[]),(13,[]),(3,[]),(11236578755363,[]),(11,[]),(3,[]),(12622469872235,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(12340052899019,[]),(3,[]),(5,[]),(95,[]),(3,[]),(15435901882523,[]),(10156501420259,[]),(3,[]),(7,[]),(17,[]),(3,[]),(8911150115171,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(8160513711731,[]),(3,[]),(95,[]),(13762847096795,[]),(3,[]),(6710666038355,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_321 : safe 1110379855 1101864960 2 321 35 :=
  scan_sound 1110379855 1101864960 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(3723175956611,[]),(3,[]),(5,[]),(605495627915,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(28276273450907,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(18166592899619,[]),(3,[]),(26356029206891,[]),(5,[]),(3,[]),(16855960682531,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_129 : safe 1110379855 1101864960 3 129 35 :=
  scan_sound 1110379855 1101864960 3 129 [(3,[]),(170295475133809,[]),(7,[]),(3,[]),(115,[]),(172576033197929,[]),(3,[]),(11,[]),(5,[]),(3,[]),(191642178233719,[]),(1235,[]),(3,[]),(5,[]),(822208099801967,[]),(3,[]),(7,[]),(301799224915793,[]),(3,[]),(692349036438637,[]),(13,[]),(3,[]),(764456911973983,[]),(5,[]),(3,[]),(580353063478849,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(203874456723157,[]),(485,[]),(3,[]),(933197886166087,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 1110379855 1101864960 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=131) (join z_2_1_1_1_1_1_129 (join z_2_1_1_1_1_1_225 z_2_1_1_1_1_1_321)) (by decide)
  · exact block (n:=131) (join z_2_1_1_1_1_2_129 (join z_2_1_1_1_1_2_225 z_2_1_1_1_1_2_321)) (by decide)
  · exact block (n:=35) z_2_1_1_1_1_3_129 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 11447215 11243520 [97] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => wide 14484214859 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 724278977579 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_129 : safe 34421775505 34192247040 1 129 48 :=
  scan_sound 34421775505 34192247040 1 129 [(3,[]),(451720140007,[]),(7,[]),(3,[]),(115,[]),(464489471039,[]),(3,[]),(11,[]),(5,[]),(3,[]),(247897321249,[]),(95,[]),(3,[]),(5,[]),(765528560249,[]),(3,[]),(7,[]),(239695074119,[]),(3,[]),(301765085635,[]),(13,[]),(3,[]),(465383239849,[]),(5,[]),(3,[]),(974243206519,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(701221294603,[]),(485,[]),(3,[]),(410353025713,[]),(783546334499,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1021208237015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1079473063787,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_225 : safe 34421775505 34192247040 1 225 48 :=
  scan_sound 34421775505 34192247040 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1551994016539,[]),(681896320901,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1427446675087,[]),(11,[]),(3,[]),(551634748213,[]),(7,[]),(3,[]),(1230643375075,[]),(5,[]),(3,[]),(508722850249,[]),(615342525563,[]),(3,[]),(5,[]),(1178122309793,[]),(3,[]),(314114242429,[]),(1451426499311,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1176757734865,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1107190108919,[]),(3,[]),(65,[]),(1531929050333,[]),(3,[]),(414477489241,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_321 : safe 34421775505 34192247040 1 321 48 :=
  scan_sound 34421775505 34192247040 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1655,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(835538833327,[]),(2356253912249,[]),(3,[]),(1104599950165,[]),(5,[]),(3,[]),(2285857947139,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(932656824257,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1035325651531,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1672669686089,[]),(3,[]),(36448882789,[]),(13,[]),(3,[]),(11,[]),(2006747608829,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_417 : safe 34421775505 34192247040 1 417 16 :=
  scan_sound 34421775505 34192247040 1 417 [(3,[]),(2379606199879,[]),(308612674385,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1051777745755,[]),(155,[]),(3,[]),(19,[]),(2607043204979,[]),(3,[]),(547219929295,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_129 : safe 34421775505 34192247040 2 129 48 :=
  scan_sound 34421775505 34192247040 2 129 [(3,[]),(23761317728717,[]),(7,[]),(3,[]),(57897332159909,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(114061175149541,[]),(3,[]),(5,[]),(61959790233485,[]),(3,[]),(7,[]),(95,[]),(3,[]),(6424667025029,[]),(13,[]),(3,[]),(140592236910701,[]),(5,[]),(3,[]),(64589057831981,[]),(8609804921117,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(5835433500341,[]),(3,[]),(95,[]),(135558843078341,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(269134715719157,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_225 : safe 34421775505 34192247040 2 225 45 :=
  scan_sound 34421775505 34192247040 2 225 [(3,[]),(182531117540237,[]),(485,[]),(3,[]),(45855333205733,[]),(5,[]),(3,[]),(95,[]),(256421357741525,[]),(3,[]),(5,[]),(13,[]),(3,[]),(122710327820669,[]),(11,[]),(3,[]),(325471307563061,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(325285153408469,[]),(3,[]),(5,[]),(95,[]),(3,[]),(471946579911941,[]),(106082068546493,[]),(3,[]),(7,[]),(17,[]),(3,[]),(281137432642109,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(144069331536173,[]),(3,[]),(95,[]),(175025328239813,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 34421775505 34192247040 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=160) (join (join z_2_1_1_2_1_1_129 z_2_1_1_2_1_1_225) (join z_2_1_1_2_1_1_321 z_2_1_1_2_1_1_417)) (by decide)
  · exact block (n:=93) (join z_2_1_1_2_1_2_129 z_2_1_1_2_1_2_225) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 354863665 348900480 [97] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 472818447701 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [97] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [97] := branch (takeCase (fun _ _ _ _ => wide 3785200469621 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [31, 97] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_129 : safe 25538736665 25388805120 1 129 48 :=
  scan_sound 25538736665 25388805120 1 129 [(3,[]),(341806808687,[]),(7,[]),(3,[]),(115,[]),(53999467783,[]),(3,[]),(11,[]),(5,[]),(3,[]),(162495032153,[]),(95,[]),(3,[]),(5,[]),(307776873457,[]),(3,[]),(7,[]),(477191034319,[]),(3,[]),(360800643947,[]),(13,[]),(3,[]),(453071181473,[]),(5,[]),(3,[]),(619492404863,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(219119903603,[]),(485,[]),(3,[]),(348076548713,[]),(41290515403,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(573575125471,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(552000349651,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_225 : safe 25538736665 25388805120 1 225 48 :=
  scan_sound 25538736665 25388805120 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(636062781443,[]),(279428472733,[]),(3,[]),(5,[]),(13,[]),(3,[]),(377700372695,[]),(11,[]),(3,[]),(928779709901,[]),(7,[]),(3,[]),(1276317359243,[]),(5,[]),(3,[]),(1122358773953,[]),(1126367237731,[]),(3,[]),(5,[]),(1036086816985,[]),(3,[]),(846200670677,[]),(422121558583,[]),(3,[]),(7,[]),(17,[]),(3,[]),(347578738313,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(292131630079,[]),(3,[]),(65,[]),(118040844853,[]),(3,[]),(48986714321,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_321 : safe 25538736665 25388805120 1 321 48 :=
  scan_sound 25538736665 25388805120 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1034731046215,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(376108383479,[]),(1332267669553,[]),(3,[]),(1265760619757,[]),(5,[]),(3,[]),(1782989956523,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(419836850425,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1740945447347,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1004145737281,[]),(3,[]),(636356104061,[]),(13,[]),(3,[]),(11,[]),(291979899733,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_417 : safe 25538736665 25388805120 1 417 47 :=
  scan_sound 25538736665 25388805120 1 417 [(3,[]),(228295602383,[]),(1463314189321,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2049226432067,[]),(155,[]),(3,[]),(19,[]),(2142817419163,[]),(3,[]),(1125660483863,[]),(5,[]),(3,[]),(885138519053,[]),(11,[]),(3,[]),(5,[]),(423734112997,[]),(3,[]),(1548157523201,[]),(1125334889635,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1945643210963,[]),(13,[]),(3,[]),(5,[]),(1375168165675,[]),(3,[]),(543415531559,[]),(17,[]),(3,[]),(7,[]),(2333513021503,[]),(3,[]),(2048086098011,[]),(5,[]),(3,[]),(1220739599633,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_129 : safe 25538736665 25388805120 2 129 48 :=
  scan_sound 25538736665 25388805120 2 129 [(3,[]),(72335818899109,[]),(7,[]),(3,[]),(4093620163261,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(74358581489149,[]),(3,[]),(5,[]),(48147705612901,[]),(3,[]),(7,[]),(95,[]),(3,[]),(125259943742365,[]),(13,[]),(3,[]),(28949584350277,[]),(5,[]),(3,[]),(117534820984069,[]),(64954457419381,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(135164322146125,[]),(3,[]),(95,[]),(162537883434205,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(213382016247181,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_225 : safe 25538736665 25388805120 2 225 48 :=
  scan_sound 25538736665 25388805120 2 225 [(3,[]),(25000961911141,[]),(485,[]),(3,[]),(166411884639997,[]),(5,[]),(3,[]),(95,[]),(91908022971757,[]),(3,[]),(5,[]),(13,[]),(3,[]),(40639655692501,[]),(11,[]),(3,[]),(23631957326029,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(273806586684781,[]),(3,[]),(5,[]),(95,[]),(3,[]),(161254956454429,[]),(356768013444373,[]),(3,[]),(7,[]),(17,[]),(3,[]),(262615482441877,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(285326942942725,[]),(3,[]),(95,[]),(494751324916957,[]),(3,[]),(242766803835685,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_321 : safe 25538736665 25388805120 2 321 9 :=
  scan_sound 25538736665 25388805120 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(262298216035957,[]),(3,[]),(5,[]),(465641630800813,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 25538736665 25388805120 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=191) (join (join z_2_1_2_1_1_1_129 z_2_1_2_1_1_1_225) (join z_2_1_2_1_1_1_321 z_2_1_2_1_1_1_417)) (by decide)
  · exact block (n:=105) (join z_2_1_2_1_1_2_129 (join z_2_1_2_1_1_2_225 z_2_1_2_1_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 263285945 259069440 [97] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => wide 323591195629 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [97] := branch (takeCase (fun _ _ _ _ => wide 80585254579 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9345404665411 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [97] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 97] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [97] := branch (takeCase (fun _ _ _ _ => wide 55629164219 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5024483546267 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [97] := branch (takeCase (fun _ _ _ _ => wide 2506586794469 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 97] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [97] := branch (takeCase (fun _ _ _ _ => wide 1060098035965 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 97] := branch (takeCase row_2_1_4_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 31, 97] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_129 : safe 21097217245 20990527488 1 129 48 :=
  scan_sound 21097217245 20990527488 1 129 [(3,[]),(2695229730115,[]),(7,[]),(3,[]),(23,[]),(542535230459,[]),(3,[]),(11,[]),(5,[]),(3,[]),(102654538981,[]),(19,[]),(3,[]),(5,[]),(369899498909,[]),(3,[]),(7,[]),(1106533953827,[]),(3,[]),(2271085466767,[]),(13,[]),(3,[]),(3492518875789,[]),(5,[]),(3,[]),(227575673875,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3196350386167,[]),(97,[]),(3,[]),(2038391944885,[]),(796235797871,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1795504561139,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3782877762263,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_225 : safe 21097217245 20990527488 1 225 48 :=
  scan_sound 21097217245 20990527488 1 225 [(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(235786602823,[]),(863371496921,[]),(3,[]),(5,[]),(13,[]),(3,[]),(2880861008779,[]),(11,[]),(3,[]),(1853593202761,[]),(7,[]),(3,[]),(2817414610735,[]),(5,[]),(3,[]),(758209618477,[]),(3671768956967,[]),(3,[]),(5,[]),(3519489100901,[]),(3,[]),(62051815345,[]),(2521287747947,[]),(3,[]),(7,[]),(17,[]),(3,[]),(5184924432469,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(3090509005715,[]),(3,[]),(13,[]),(614069303441,[]),(3,[]),(2451500728573,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_321 : safe 21097217245 20990527488 1 321 48 :=
  scan_sound 21097217245 20990527488 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(3742064858939,[]),(3,[]),(5,[]),(169,[]),(3,[]),(11,[]),(7,[]),(3,[]),(3446359522603,[]),(602571709661,[]),(3,[]),(6852110158057,[]),(5,[]),(3,[]),(332380447183,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(281750678021,[]),(3,[]),(13,[]),(95,[]),(3,[]),(3898466380087,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(3085696741805,[]),(3,[]),(6013063082041,[]),(13,[]),(3,[]),(11,[]),(289488991025,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_417 : safe 21097217245 20990527488 1 417 48 :=
  scan_sound 21097217245 20990527488 1 417 [(3,[]),(1292329521187,[]),(5888350875605,[]),(3,[]),(5,[]),(7,[]),(3,[]),(8815275776647,[]),(31,[]),(3,[]),(19,[]),(261482065151,[]),(3,[]),(1121675370187,[]),(5,[]),(3,[]),(1193920965001,[]),(11,[]),(3,[]),(5,[]),(3385707187073,[]),(3,[]),(2815402858861,[]),(5191355818343,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1337639422423,[]),(13,[]),(3,[]),(5,[]),(8100218139983,[]),(3,[]),(7693934084251,[]),(17,[]),(3,[]),(7,[]),(870273456851,[]),(3,[]),(943308758719,[]),(5,[]),(3,[]),(656549351485,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_513 : safe 21097217245 20990527488 1 513 40 :=
  scan_sound 21097217245 20990527488 1 513 [(3,[]),(5,[]),(11,[]),(3,[]),(4784014658881,[]),(4139536190075,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(4883020864541,[]),(3,[]),(5,[]),(1006957703075,[]),(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(9693249880723,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(642255103241,[]),(3,[]),(7,[]),(11,[]),(3,[]),(12165519246907,[]),(19,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_129 : safe 21097217245 20990527488 2 129 48 :=
  scan_sound 21097217245 20990527488 2 129 [(3,[]),(38975307930689,[]),(7,[]),(3,[]),(340676770753145,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(31,[]),(59885543795897,[]),(3,[]),(5,[]),(117088053166337,[]),(3,[]),(7,[]),(19,[]),(3,[]),(484672058450393,[]),(13,[]),(3,[]),(107653303637345,[]),(5,[]),(3,[]),(103490200633121,[]),(375196132605905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5239,[]),(744006450453449,[]),(3,[]),(19,[]),(249478951900697,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(403,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(195393122446601,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_225 : safe 21097217245 20990527488 2 225 48 :=
  scan_sound 21097217245 20990527488 2 225 [(3,[]),(464286737926145,[]),(97,[]),(3,[]),(136415266243001,[]),(5,[]),(3,[]),(19,[]),(488132028158825,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1105827421938353,[]),(11,[]),(3,[]),(767231819288393,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(1454732933130089,[]),(3,[]),(5,[]),(19,[]),(3,[]),(855581142978137,[]),(709948304698865,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1757700063449969,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1556684815324193,[]),(3,[]),(19,[]),(380040424669721,[]),(3,[]),(1212539856478913,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_321 : safe 21097217245 20990527488 2 321 17 :=
  scan_sound 21097217245 20990527488 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(762089654797265,[]),(3,[]),(5,[]),(253694450756777,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 21097217245 20990527488 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=232) (join (join z_2_2_1_1_1_1_129 z_2_2_1_1_1_1_225) (join z_2_2_1_1_1_1_321 (join z_2_2_1_1_1_1_417 z_2_2_1_1_1_1_513))) (by decide)
  · exact block (n:=113) (join z_2_2_1_1_1_2_129 (join z_2_2_1_1_1_2_225 z_2_2_1_1_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 217497085 214189056 [97] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 1554355260905 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [97] := branch (takeCase (fun _ _ _ _ => wide 101164751831 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 56998670779223 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [97] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 97] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [97] := branch (takeCase (fun _ _ _ _ => wide 22568241823 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 10374481429759 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [97] := branch (takeCase (fun _ _ _ _ => wide 3740291694193 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 97] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [97] := branch (takeCase (fun _ _ _ _ => wide 1389131963321 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 97] := branch (takeCase row_2_2_3_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 31, 97] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [97] := branch (takeCase (fun _ _ _ _ => wide 74073683123 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6047233727891 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [97] := branch (takeCase (fun _ _ _ _ => wide 2228450375405 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 97] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (capEnd (by decide))))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [97] := branch (takeCase (fun _ _ _ _ => wide 1751478664645 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 97] := branch (takeCase row_2_3_2_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 97] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (capEnd (by decide))))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [97] := branch (takeCase (fun _ _ _ _ => wide 5811295284449 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 97] := branch (takeCase row_2_4_1_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 97] := branch (takeCase row_2_4_1 (capEnd (by decide)))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [97] := branch (takeCase (fun _ _ _ _ => wide 22578758772155 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 97] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 97] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 31, 97] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_129 : safe 14434938115 14330265600 1 129 48 :=
  scan_sound 14434938115 14330265600 1 129 [(3,[]),(312008647837,[]),(7,[]),(3,[]),(115,[]),(196564271333,[]),(3,[]),(11,[]),(5,[]),(3,[]),(29874696763,[]),(95,[]),(3,[]),(5,[]),(125360102531,[]),(3,[]),(7,[]),(407526763709,[]),(3,[]),(358224407761,[]),(13,[]),(3,[]),(177614478739,[]),(5,[]),(3,[]),(452374011853,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(96052122217,[]),(485,[]),(3,[]),(50965144171,[]),(54053500913,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(367902360557,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(467630906249,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_225 : safe 14434938115 14330265600 1 225 48 :=
  scan_sound 14434938115 14330265600 1 225 [(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(231600139033,[]),(6863327687,[]),(3,[]),(5,[]),(13,[]),(3,[]),(304522390357,[]),(11,[]),(3,[]),(672185607511,[]),(7,[]),(3,[]),(418652137009,[]),(5,[]),(3,[]),(734446055923,[]),(402232279097,[]),(3,[]),(5,[]),(251065445051,[]),(3,[]),(541583288047,[]),(587238302069,[]),(3,[]),(7,[]),(17,[]),(3,[]),(513122518219,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(525011656781,[]),(3,[]),(65,[]),(275700775439,[]),(3,[]),(849609549091,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_321 : safe 14434938115 14330265600 1 321 46 :=
  scan_sound 14434938115 14330265600 1 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(115933336997,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(539818395061,[]),(84611159363,[]),(3,[]),(840469037239,[]),(5,[]),(3,[]),(586248546193,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(372441850139,[]),(3,[]),(13,[]),(95,[]),(3,[]),(736112607529,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1055408697971,[]),(3,[]),(440107985767,[]),(13,[]),(3,[]),(11,[]),(224470975343,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_129 : safe 14434938115 14330265600 2 129 48 :=
  scan_sound 14434938115 14330265600 2 129 [(3,[]),(27210699144287,[]),(7,[]),(3,[]),(51758016053543,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(155,[]),(38365238099687,[]),(3,[]),(5,[]),(2028083804063,[]),(3,[]),(7,[]),(95,[]),(3,[]),(57017552330183,[]),(13,[]),(3,[]),(62981516844863,[]),(5,[]),(3,[]),(39493729066367,[]),(70717815902927,[]),(3,[]),(5,[]),(11,[]),(3,[]),(26195,[]),(34761474148823,[]),(3,[]),(95,[]),(77492356643207,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(105810634811543,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_225 : safe 14434938115 14330265600 2 225 48 :=
  scan_sound 14434938115 14330265600 2 225 [(3,[]),(110925979941023,[]),(485,[]),(3,[]),(90365096022503,[]),(5,[]),(3,[]),(95,[]),(68793520963127,[]),(3,[]),(5,[]),(13,[]),(3,[]),(77263645225967,[]),(11,[]),(3,[]),(125092351479383,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(32775605443127,[]),(3,[]),(5,[]),(95,[]),(3,[]),(154192474358087,[]),(7146882162863,[]),(3,[]),(7,[]),(17,[]),(3,[]),(208946394637103,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(71146941700223,[]),(3,[]),(95,[]),(178017236319623,[]),(3,[]),(108865205413343,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_321 : safe 14434938115 14330265600 2 321 35 :=
  scan_sound 14434938115 14330265600 2 321 [(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(299772466142927,[]),(3,[]),(5,[]),(36058857420023,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(162491237293127,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(187811808696047,[]),(3,[]),(348465894523223,[]),(5,[]),(3,[]),(324946108351727,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 14434938115 14330265600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=142) (join z_3_1_1_1_1_1_129 (join z_3_1_1_1_1_1_225 z_3_1_1_1_1_1_321)) (by decide)
  · exact block (n:=131) (join z_3_1_1_1_1_2_129 (join z_3_1_1_1_1_2_225 z_3_1_1_1_1_2_321)) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 148813795 146227200 [97] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 69895378871 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23474949861143 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [97] := branch (takeCase (fun _ _ _ _ => wide 19784723657 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5406587177321 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [97] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 97] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [97] := branch (takeCase (fun _ _ _ _ => wide 58333138369 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2008729033057 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [97] := branch (takeCase (fun _ _ _ _ => wide 1035399754399 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 97] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (capEnd (by decide))))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [97] := branch (takeCase (fun _ _ _ _ => wide 472942768103 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 97] := branch (takeCase row_3_1_3_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 31, 97] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (capEnd (by decide)))))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [97] := branch (takeCase (fun _ _ _ _ => wide 22426395437 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2304795735629 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [97] := branch (takeCase (fun _ _ _ _ => wide 96765825587 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 97] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (capEnd (by decide))))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [97] := branch (takeCase (fun _ _ _ _ => wide 674057511259 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 97] := branch (takeCase row_3_2_2_1 (capEnd (by decide)))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [97] := branch (takeCase (fun _ _ _ _ => wide 8683238200157 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 97] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 97] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [97] := branch (takeCase (fun _ _ _ _ => wide 355145439167 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 97] := branch (takeCase row_3_3_1_1 (capEnd (by decide)))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [97] := branch (takeCase (fun _ _ _ _ => wide 3879794525849 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 97] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 97] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [97] := branch (takeCase (fun _ _ _ _ => wide 13100459472677 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 97] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 97] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 97] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [97] := branch (takeCase (fun _ _ _ _ => wide 27067535603 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1168043188691 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [97] := branch (takeCase (fun _ _ _ _ => wide 1045464813485 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 97] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (capEnd (by decide))))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [97] := branch (takeCase (fun _ _ _ _ => wide 332195914629 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [97] := branch (takeCase (fun _ _ _ _ => wide 12575372890651 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 97] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [97] := branch (takeCase (fun _ _ _ _ => wide 18789110283971 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 97] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 97] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [97] := branch (takeCase (fun _ _ _ _ => wide 3066050953121 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [97] := branch (takeCase (fun _ _ _ _ => wide 62399683790783 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 97] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [97] := branch (takeCase (fun _ _ _ _ => wide 46366811632135 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 97] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 97] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [97] := branch (takeCase (fun _ _ _ _ => wide 13078298048507 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 97] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 97] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 97] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [97] := branch (takeCase (fun _ _ _ _ => wide 379651454207 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [97] := branch (takeCase (fun _ _ _ _ => wide 14113461837089 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 97] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [97] := branch (takeCase (fun _ _ _ _ => wide 1440688603993 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 97] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 97] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [97] := branch (takeCase (fun _ _ _ _ => wide 16380547972325 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 97] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 97] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 97] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [97] := branch (takeCase (fun _ _ _ _ => wide 3516221667899 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 97] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 97] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 97] := branch (takeCase row_6_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 31, 97] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (capEnd (by decide))))))))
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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 69, 93, 95, 97, 115, 155, 195, 247, 285, 291, 299, 345, 403, 437, 465, 485, 589, 713, 741, 897, 1209, 1235, 1261, 1311, 1455, 1495, 1767, 1843, 2015, 2139, 2185, 2231, 2945, 3007, 3565, 3705, 3783, 4485, 5529, 5681, 6045, 6305, 6555, 6693, 7657, 8835, 9021, 9215, 9269, 10695, 11155, 13547, 15035, 17043, 18915, 22971, 23959, 27645, 27807, 28405, 29003, 33465, 38285, 39091, 40641, 42389, 45105, 46345, 57133, 67735, 69161, 71877, 85215, 87009, 114855, 117273, 119795, 127167, 139035, 145015, 171399, 176111, 195455, 203205, 207483, 211945, 285665, 345805, 359385, 435045, 528333, 551057, 586365, 635835, 742729, 856995, 880555, 899093, 1037415, 1314059, 1653171, 2228187, 2641665, 2697279, 2755285, 3713645, 3942177, 4495465, 6570295, 8265855, 11140935, 13486395, 17082767, 19710885, 51248301, 85413835]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 256241505 31 31 249532575 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*31^g*97^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*31^g*97^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 97 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 256241505 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 97))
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
    exact (by decide : (10:ℕ)^21 ≤ 256241505*129^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 129 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 129) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=97) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*31^g*97^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (97^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 13),
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 31),
        sigSum (by norm_num : Nat.Prime 97)]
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*97^(h-1)*m
  have en : 3*N*m = 256241505*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 97) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (51248301*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 256241505*M = 51248301*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (51248301*M) := (show Odd 51248301 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 97 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (97, 1, false)] 129 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*97^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := caseJ
