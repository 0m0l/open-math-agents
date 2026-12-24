import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-
Erdős 470, Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum argument.
We grow the interval using the first one or two remaining prime factors.
Excess 6 forces a short arithmetic progression once the smallest free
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
    (rel : B*M = A*3) (cop : A.Coprime 3)
    (mx : bounded (W*p) M) (smallM : M < W*W) (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 2*B+3*L ≤ 3*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*3+E = sig (A*3) → hits b E)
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
  have he : 2*A*3+E = sig (A*3) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 3 = 4 by decide] at val
  have defA := sig_def np (by decide : 1 < 3) (show A*3 ∣ B*M by rw [rel]) defi
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
  have lm := Nat.mul_le_mul_left L (show 1 ≤ M from mp)
  rw [mul_one] at lm
  have rep : ∃ w ⊆ (B*M).divisors, wt w = E := by
    by_cases big : L ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · obtain ⟨w,hw',e⟩ := small E (by omega) (by omega) he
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

private def admissible (m j : ℕ) : Prop :=
  (∃ x : ℕ, (x^2+m)*(x^0) = x^1*j) ∨
  (∃ x : ℕ, (x^3+m)*(x^0+x^1) = x^2*j) ∨
  (∃ x : ℕ, (x^4+m)*(x^0+x^1+x^2) = x^3*j) ∨
  (∃ x : ℕ, (x^5+m)*(x^0+x^1+x^2+x^3) = x^4*j) ∨
  (∃ x : ℕ, (x^6+m)*(x^0+x^1+x^2+x^3+x^4) = x^5*j) ∨
  (∃ x : ℕ, x^2 = m) ∨
  (∃ x : ℕ, x^3 = m) ∨
  (∃ x : ℕ, (m^2+m*x^3+x^6)*(x^6+m*x^4+m^2*x^2+m^3) = m^2*x^6*(1+m+j))
private def rules (m j a b : ℕ) : Prop :=
  0 < (a/1%100) ∧ 0 < (a/100%100) ∧ 0 < (a/10000%100) ∧ 0 < (a/1000000%100) ∧ 0 < (b/1%100) ∧ 0 < (b/100%100) ∧ 0 < (b/10000%100) ∧ 0 < (b/1000000%100) ∧
  (∀ x : Fin (a/1%100), ((x.val^2+m)*(x.val^0))%(a/1%100) ≠ (x.val^1*j)%(a/1%100)) ∧
  (∀ x : Fin (a/100%100), ((x.val^3+m)*(x.val^0+x.val^1))%(a/100%100) ≠ (x.val^2*j)%(a/100%100)) ∧
  (∀ x : Fin (a/10000%100), ((x.val^4+m)*(x.val^0+x.val^1+x.val^2))%(a/10000%100) ≠ (x.val^3*j)%(a/10000%100)) ∧
  (∀ x : Fin (a/1000000%100), ((x.val^5+m)*(x.val^0+x.val^1+x.val^2+x.val^3))%(a/1000000%100) ≠ (x.val^4*j)%(a/1000000%100)) ∧
  (∀ x : Fin (b/1%100), ((x.val^6+m)*(x.val^0+x.val^1+x.val^2+x.val^3+x.val^4))%(b/1%100) ≠ (x.val^5*j)%(b/1%100)) ∧
  (∀ x : Fin (b/100%100), (x.val^2)%(b/100%100) ≠ (m)%(b/100%100)) ∧
  (∀ x : Fin (b/10000%100), (x.val^3)%(b/10000%100) ≠ (m)%(b/10000%100)) ∧
  (∀ x : Fin (b/1000000%100), ((m^2+m*x.val^3+x.val^6)*(x.val^6+m*x.val^4+m^2*x.val^2+m^3))%(b/1000000%100) ≠ (m^2*x.val^6*(1+m+j))%(b/1000000%100))
set_option maxHeartbeats 1300000 in
private lemma noRoot {m j a b : ℕ} (ad : admissible m j) (ru : rules m j a b) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := ru
  rcases ad with ⟨x,eq⟩|⟨x,eq⟩|⟨x,eq⟩|⟨x,eq⟩|⟨x,eq⟩|⟨x,eq⟩|⟨x,eq⟩|⟨x,eq⟩
  · apply h8 ⟨x%(a/1%100),Nat.mod_lt _ h0⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (a/1%100)) eq
  · apply h9 ⟨x%(a/100%100),Nat.mod_lt _ h1⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (a/100%100)) eq
  · apply h10 ⟨x%(a/10000%100),Nat.mod_lt _ h2⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (a/10000%100)) eq
  · apply h11 ⟨x%(a/1000000%100),Nat.mod_lt _ h3⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (a/1000000%100)) eq
  · apply h12 ⟨x%(b/1%100),Nat.mod_lt _ h4⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (b/1%100)) eq
  · apply h13 ⟨x%(b/100%100),Nat.mod_lt _ h5⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (b/100%100)) eq
  · apply h14 ⟨x%(b/10000%100),Nat.mod_lt _ h6⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (b/10000%100)) eq
  · apply h15 ⟨x%(b/1000000%100),Nat.mod_lt _ h7⟩
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (b/1000000%100)) eq
set_option maxHeartbeats 2500000 in
private lemma profile {p q b c : ℕ} (P : p.Prime) (Q : q.Prime) (pq : p < q)
    (bp : 0 < b) (cp : 0 < c) (lim : b+c ≤ 6) :
    ∃ j, sig (p^b*q^c) = 1 + p^b*q^c + j ∧ admissible (p^b*q^c) j := by
  have cop := (Nat.coprime_primes P Q).mpr pq.ne
  rw [sig_mul ((cop.pow_left b).pow_right c),sigSum P,sigSum Q]
  rcases show (b=1 ∧ c=1) ∨ (b=1 ∧ c=2) ∨ (b=1 ∧ c=3) ∨ (b=1 ∧ c=4) ∨ (b=1 ∧ c=5) ∨ (b=2 ∧ c=1) ∨ (b=2 ∧ c=2) ∨ (b=2 ∧ c=3) ∨ (b=2 ∧ c=4) ∨ (b=3 ∧ c=1) ∨ (b=3 ∧ c=2) ∨ (b=3 ∧ c=3) ∨ (b=4 ∧ c=1) ∨ (b=4 ∧ c=2) ∨ (b=5 ∧ c=1) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨p^0*q^1+p^1*q^0,by simp only [geomSum]; ring,Or.inl ⟨p,by ring⟩⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^1*q^0+p^1*q^1,by simp only [geomSum]; ring,Or.inr (Or.inl ⟨q,by ring⟩)⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^0*q^3+p^1*q^0+p^1*q^1+p^1*q^2,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inl ⟨q,by ring⟩))⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^0*q^3+p^0*q^4+p^1*q^0+p^1*q^1+p^1*q^2+p^1*q^3,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inl ⟨q,by ring⟩)))⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^0*q^3+p^0*q^4+p^0*q^5+p^1*q^0+p^1*q^1+p^1*q^2+p^1*q^3+p^1*q^4,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q,by ring⟩))))⟩
  · exact ⟨p^0*q^1+p^1*q^0+p^1*q^1+p^2*q^0,by simp only [geomSum]; ring,Or.inr (Or.inl ⟨p,by ring⟩)⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^1*q^0+p^1*q^1+p^1*q^2+p^2*q^0+p^2*q^1,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p^1*q^1,by ring⟩)))))⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^0*q^3+p^1*q^0+p^1*q^1+p^1*q^2+p^1*q^3+p^2*q^0+p^2*q^1+p^2*q^2,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨p*q,by ring⟩)))))))⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^0*q^3+p^0*q^4+p^1*q^0+p^1*q^1+p^1*q^2+p^1*q^3+p^1*q^4+p^2*q^0+p^2*q^1+p^2*q^2+p^2*q^3,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p^1*q^2,by ring⟩)))))⟩
  · exact ⟨p^0*q^1+p^1*q^0+p^1*q^1+p^2*q^0+p^2*q^1+p^3*q^0,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inl ⟨p,by ring⟩))⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^1*q^0+p^1*q^1+p^1*q^2+p^2*q^0+p^2*q^1+p^2*q^2+p^3*q^0+p^3*q^1,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨p*q,by ring⟩)))))))⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^0*q^3+p^1*q^0+p^1*q^1+p^1*q^2+p^1*q^3+p^2*q^0+p^2*q^1+p^2*q^2+p^2*q^3+p^3*q^0+p^3*q^1+p^3*q^2,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p*q,by ring⟩))))))⟩
  · exact ⟨p^0*q^1+p^1*q^0+p^1*q^1+p^2*q^0+p^2*q^1+p^3*q^0+p^3*q^1+p^4*q^0,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inl ⟨p,by ring⟩)))⟩
  · exact ⟨p^0*q^1+p^0*q^2+p^1*q^0+p^1*q^1+p^1*q^2+p^2*q^0+p^2*q^1+p^2*q^2+p^3*q^0+p^3*q^1+p^3*q^2+p^4*q^0+p^4*q^1,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p^2*q^1,by ring⟩)))))⟩
  · exact ⟨p^0*q^1+p^1*q^0+p^1*q^1+p^2*q^0+p^2*q^1+p^3*q^0+p^3*q^1+p^4*q^0+p^4*q^1+p^5*q^0,by simp only [geomSum]; ring,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,by ring⟩))))⟩
private def period (M : ℕ) := if 3 ∣ M then M/3 else 1

private lemma progression {A M x m v : ℕ}
    (eq : A*m+3=M*v) (inv : A*x%M=3) : period M ∣ m+x := by
  have splitA : A*x = 3+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ 3*(m+x) := by
    have witness : x*(A*m+3) = M*((A*x/M)*m)+3*(m+x) := by
      calc
        _ = (A*x)*m+3*x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold period
  split
  next h =>
    have e := Nat.mul_div_cancel' h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (by rw [e]; exact d)
  next _ => exact one_dvd _
private instance (m j a b : ℕ) : Decidable (rules m j a b) := by unfold rules; infer_instance

private def rough (p m : ℕ) : Prop := ∀ x : ℕ, 1 < x → x < p → ¬ x ∣ m

private def progress (A M p : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | n, [] => decide (10^21 ≤ 1*A*n)
  | n, (x,y)::xs =>
    decide ((1 < x ∧ x < p ∧ x ∣ n) ∨ (A*n+3 < M*(1+n)) ∨ (rules n ((A*n+3)/M-(1+n)) x y )) &&
    progress A M p (n+period M) xs

private lemma progress_sound {A M p m j : ℕ} (pos : 0 < M) (top : 1*A*m < 10^21)
    (eq : A*m+3=M*(1+m+j)) (rg : rough p m) (ad : admissible m j)
    (n : ℕ) (xs : List (ℕ × ℕ)) (h : progress A M p n xs = true)
    (k : ℕ) (hk : m=n+period M*k) : False := by
  induction xs generalizing n k with
  | nil =>
    have big : 10^21 ≤ 1*A*n := of_decide_eq_true h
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
        exact noRoot ad t
    | succ k =>
      apply ih (n+period M) nxt k
      rw [hk,mul_add,mul_one]
      omega

private abbrev geom := geomSum
private def checkP (N D a p x : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  let A := N*p^a
  let M := D*geom p a
  decide (1 < x ∧ x < p ∧ x ∣ p) ||
  decide (¬ x ∣ 3 ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < period M ∧ A*x%M = 3 ∧ 0 < M) && progress A M p (period M-x) xs)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ ∃ m j : ℕ, 1*(N*p^a)*m < 10^21 ∧
    N*p^a*m+3=D*geom p a*(1+m+j) ∧ rough p m ∧ admissible m j

private lemma checkP_sound {N D a p x : ℕ} {xs : List (ℕ × ℕ)}
    (h : checkP N D a p x xs = true) : ¬ suspect N D a p := by
  rintro ⟨P,m,j,top,eq,rg,ad⟩
  let A := N*p^a
  let M := D*geom p a
  change A*m+3=M*(1+m+j) at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · obtain ⟨lo,hi,d⟩ := of_decide_eq_true comp
      rcases (Nat.dvd_prime P).mp d with e|e <;> omega
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+3 := eq ▸ dvd_mul_of_dvd_left dm _
      have := (Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d
      exact lo this
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv,mp⟩ := of_decide_eq_true a1
  change A*x%M=3 at inv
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
    55 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+3 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 55 n)
    (cap : 10^21 ≤ 1*(N*(55+2*n)^a)*(55+2*n)^2 ∨
      D*(55+2*n)^3 ≤ N*(54+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 55+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (54+2*n) (by omega)
      rw [show 54+2*n+1 = 55+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (54+2*n)^3*z) eq
      have pos : 0 < (54+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-27) (by omega)
  rw [show 55+2*(k-27)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 3) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+3 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 55 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (sum : a+b+c ≤ 7)
    (top : 1*N*(p^a*(q^b*r^c)) < 10^21)
    (eq : 2*D*(sig (p^a)*sig (q^b*r^c)) = 2*(1*N*(p^a*(q^b*r^c)))+6)
    (safe : ∀ a, 1≤a → a≤5 → barrier N D a) : False := by
  have s := safe a ha (by omega)
  obtain ⟨j,hj,ad⟩ := profile Q R (by omega) hb hc (by omega)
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

private def noGap (N D k : ℕ) : Prop :=
  ∀ m v : ℕ, 0 < m → 1*N*m < 10^21 → N*m+k = D*v → False

private lemma quick {N D k : ℕ} (x : ℕ)
    (cert : (¬ x ∣ k ∧ x ∣ N ∧ x ∣ D) ∨
      (0 < x*N%D ∧ 10^21*(x*N%D) ≤ N*(D-x*k%D))) : noGap N D k := by
  intro m v pos top eq
  rcases cert with ⟨nd,dn,dd⟩|⟨gp,cap⟩
  · exact nd ((Nat.dvd_add_right (dvd_mul_of_dvd_left dn m)).mp (eq ▸ dvd_mul_of_dvd_left dd _))
  have dv : D ∣ (x*N%D)*m + x*k%D := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h : D ∣ (x*N)*m+x*k := by rw [mul_assoc,←mul_add,eq];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [Nat.dvd_iff_mod_eq_zero] at h
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using h
  have low := Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos gp pos) _) dv
  have s := Nat.mul_le_mul_left N (show D-x*k%D ≤ (x*N%D)*m by omega)
  rw [one_mul] at top
  have bad := Nat.mul_lt_mul_of_pos_right top gp
  exact bad.not_ge (cap.trans (s.trans_eq (by ring)))
private def certified (N D : ℕ) : List ℕ → Prop
  | [] => 1*N*55^3 < 10^21 → (noGap N D 3 ∨ ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a)
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 1*N*xs.prod*55^3) : certified N D xs := by
  induction xs generalizing N D with
  | nil =>
    intro h
    simp only [List.prod_nil, mul_one] at size
    exact False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    rw [List.prod_cons,← mul_assoc, mul_assoc 1 N x] at size
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : e ≠ 0) x)))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 1*(N*x^k)*xs.prod*55^3) :
    above N D x k xs := by
  intro e h hx
  apply vacant
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h)))))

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
private lemma z_2_1_1_1_1_55 : safe 246218973 243334368 1 55 48 :=
  scan_sound 246218973 243334368 1 55 [(5,[]),(3,[]),(3596235949,[(0,0),(17,0),(0,0),(7,0),(0,0),(11,0),(0,0),(0,0),(0,0),(13,0),(7,0),(0,0),(0,0),(0,0)]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(1631232553,[(0,0),(0,0),(13,0),(5,0),(0,0),(59,0),(0,0),(0,0),(5,0),(43,0)]),(4906555367,[(13,0),(0,0),(5,0),(0,0),(47,0),(11,0),(7,0),(5,0),(0,0),(29,0)]),(3,[]),(7,[]),(6073996529,[(0,0),(31,0),(0,0),(0,0),(7,0),(13,0),(0,0),(67,0)]),(3,[]),(21,[]),(5,[]),(3,[]),(4188523639,[(2020202,2070302),(5040504,4070304),(31,0),(3030303,3070303),(11,0),(7,0)]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(3865969885,[(2020202,2070302),(7,0),(43,0),(3030303,3090303)]),(33,[]),(3,[]),(5727962575,[(2020202,2190302),(79,0),(2020202,2070302),(7,0)]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(9664322081,[(23,0),(5,0),(7,0),(13,0)]),(3,[]),(33,[]),(7,[]),(3,[]),(9349653031,[(11,0),(5,0),(59,0)]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(4918882339,[(23,0),(3030303,3130303)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_151 : safe 246218973 243334368 1 151 48 :=
  scan_sound 246218973 243334368 1 151 [(9430351481,[(4040403,3070403),(11,0)]),(3,[]),(5,[]),(12476637035,[(17,0),(2020202,2070802)]),(3,[]),(7,[]),(1640084117,[(17,0)]),(3,[]),(21,[]),(13,[]),(3,[]),(8872506043,[(13,0),(5,0)]),(5,[]),(3,[]),(10973102629,[(59,0),(23,0)]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(6507551329,[(3030303,3070303)]),(698433119,[(5,0)]),(3,[]),(33,[]),(5965515689,[(2020202,2070402)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(9368866645,[(83,0)]),(6717686579,[(17,0)]),(3,[]),(39,[]),(5,[]),(3,[]),(11048765329,[(3030303,3070303)]),(33,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_247 : safe 246218973 243334368 1 247 5 :=
  scan_sound 246218973 243334368 1 247 [(13,[]),(3,[]),(21,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_55 : safe 246218973 243334368 2 55 48 :=
  scan_sound 246218973 243334368 2 55 [(5,[]),(3,[]),(37051901399,[]),(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(126398050799,[]),(52520769455,[]),(3,[]),(7,[]),(147,[]),(3,[]),(342013134599,[]),(5,[]),(3,[]),(286975647887,[]),(7,[]),(3,[]),(5,[]),(157774651487,[]),(3,[]),(543729129623,[]),(601488358319,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(947978421503,[]),(3,[]),(211537135847,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_151 : safe 246218973 243334368 2 151 48 :=
  scan_sound 246218973 243334368 2 151 [(21,[]),(3,[]),(5,[]),(477992817479,[]),(3,[]),(7,[]),(21,[]),(3,[]),(54030751823,[]),(13,[]),(3,[]),(475917195239,[]),(5,[]),(3,[]),(21,[]),(1120897375511,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(3029173569239,[]),(1762353255407,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3000219022943,[]),(3,[]),(1224597360455,[]),(29373972023,[]),(3,[]),(21,[]),(5,[]),(3,[]),(2015232863807,[]),(39413816063,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_247 : safe 246218973 243334368 2 247 5 :=
  scan_sound 246218973 243334368 2 247 [(13,[]),(3,[]),(3421069602647,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_3_55 : safe 246218973 243334368 3 55 48 :=
  scan_sound 246218973 243334368 3 55 [(5,[]),(3,[]),(13917576269749,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(26442155668729,[]),(39,[]),(3,[]),(7,[]),(27962163388049,[]),(3,[]),(14469,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(51574733790277,[]),(429,[]),(3,[]),(37643470132783,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(39646231218977,[]),(3,[]),(33,[]),(7,[]),(3,[]),(55844626590967,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(51,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_3_151 : safe 246218973 243334368 3 151 48 :=
  scan_sound 246218973 243334368 3 151 [(39,[]),(3,[]),(5,[]),(51,[]),(3,[]),(7,[]),(250751242033133,[]),(3,[]),(21,[]),(13,[]),(3,[]),(90792015650563,[]),(5,[]),(3,[]),(345165566067229,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(51,[]),(142609817291423,[]),(3,[]),(33,[]),(535769305850489,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(824061565858477,[]),(39,[]),(3,[]),(39,[]),(5,[]),(3,[]),(507,[]),(33,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_3_247 : safe 246218973 243334368 3 247 5 :=
  scan_sound 246218973 243334368 3 247 [(13,[]),(3,[]),(357,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_4_55 : safe 246218973 243334368 4 55 36 :=
  scan_sound 246218973 243334368 4 55 [(5,[]),(3,[]),(33,[]),(183,[]),(3,[]),(5,[]),(1342354811254127,[]),(3,[]),(33,[]),(1179469735399967,[]),(3,[]),(7,[]),(1682343171796223,[]),(3,[]),(1580129229431279,[]),(5,[]),(3,[]),(4789915640705183,[]),(7,[]),(3,[]),(5,[]),(33,[]),(3,[]),(4436399435935151,[]),(33,[]),(3,[]),(8088052404496847,[]),(1342822260167087,[]),(3,[]),(33,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_5_55 : safe 246218973 243334368 5 55 5 :=
  scan_sound 246218973 243334368 5 55 [(5,[]),(3,[]),(21,[]),(16653,[]),(3,[])] (by decide)

private lemma row_2_1_1_1 : certified 246218973 243334368 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=101) (join z_2_1_1_1_1_55 (join z_2_1_1_1_1_151 z_2_1_1_1_1_247)) (by decide)
  · exact block (n:=101) (join z_2_1_1_1_2_55 (join z_2_1_1_1_2_151 z_2_1_1_1_2_247)) (by decide)
  · exact block (n:=101) (join z_2_1_1_1_3_55 (join z_2_1_1_1_3_151 z_2_1_1_1_3_247)) (by decide)
  · exact block (n:=36) z_2_1_1_1_4_55 (by decide)
  · exact block (n:=5) z_2_1_1_1_5_55 (by decide)

private lemma row_2_1_1 : certified 4645641 4506192 [53] := branch (takeCase row_2_1_1_1 (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 216806846999 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_55 : safe 4185722541 4150202832 1 55 48 :=
  scan_sound 4185722541 4150202832 1 55 [(5,[]),(3,[]),(1801963997,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(15058632857,[]),(96854194903,[]),(3,[]),(7,[]),(76294581217,[]),(3,[]),(21,[]),(5,[]),(3,[]),(88395451367,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(99822735437,[]),(33,[]),(3,[]),(140578646399,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(130245032209,[]),(3,[]),(33,[]),(7,[]),(3,[]),(48579094487,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(69790730867,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_151 : safe 4185722541 4150202832 1 151 48 :=
  scan_sound 4185722541 4150202832 1 151 [(24084470761,[]),(3,[]),(5,[]),(171566839387,[]),(3,[]),(7,[]),(173721643717,[]),(3,[]),(21,[]),(13,[]),(3,[]),(196033919915,[]),(5,[]),(3,[]),(140634307157,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(382797137,[]),(67097462383,[]),(3,[]),(33,[]),(27229022617,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(116527768517,[]),(286387260067,[]),(3,[]),(39,[]),(5,[]),(3,[]),(322042143617,[]),(33,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_247 : safe 4185722541 4150202832 1 247 48 :=
  scan_sound 4185722541 4150202832 1 247 [(13,[]),(3,[]),(21,[]),(11,[]),(3,[]),(288408689423,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(347685433547,[]),(51,[]),(3,[]),(5,[]),(176670044755,[]),(3,[]),(381960698375,[]),(228270204541,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(70917,[]),(3,[]),(39,[]),(35158940935,[]),(3,[]),(159,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(446102297773,[]),(3,[]),(5,[]),(507,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_343 : safe 4185722541 4150202832 1 343 5 :=
  scan_sound 4185722541 4150202832 1 343 [(7,[]),(3,[]),(60968716541,[]),(21,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_2_55 : safe 4185722541 4150202832 2 55 48 :=
  scan_sound 4185722541 4150202832 2 55 [(5,[]),(3,[]),(968012595511,[]),(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(1861490383231,[]),(1178904184303,[]),(3,[]),(7,[]),(147,[]),(3,[]),(1217838806551,[]),(5,[]),(3,[]),(1528796339743,[]),(7,[]),(3,[]),(5,[]),(6150573521695,[]),(3,[]),(8402552465239,[]),(4030834179823,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(20054969029471,[]),(3,[]),(12196336714135,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_2_151 : safe 4185722541 4150202832 2 151 48 :=
  scan_sound 4185722541 4150202832 2 151 [(21,[]),(3,[]),(5,[]),(8990652403303,[]),(3,[]),(7,[]),(21,[]),(3,[]),(19979154452671,[]),(13,[]),(3,[]),(26830819048519,[]),(5,[]),(3,[]),(21,[]),(30174577585447,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(22067098877911,[]),(54214903792975,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(47883977927263,[]),(3,[]),(45016245981847,[]),(53921072420071,[]),(3,[]),(21,[]),(5,[]),(3,[]),(35499849801343,[]),(42361853911759,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_2_247 : safe 4185722541 4150202832 2 247 48 :=
  scan_sound 4185722541 4150202832 2 247 [(13,[]),(3,[]),(52646789302375,[]),(11,[]),(3,[]),(85456000122847,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(67086497656543,[]),(3,[]),(5,[]),(21,[]),(3,[]),(65880979960735,[]),(103558544796103,[]),(3,[]),(7,[]),(17,[]),(3,[]),(73381768322119,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(921,[]),(3,[]),(31457645314495,[]),(30479109111055,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(21,[]),(3,[]),(5,[]),(25081845978607,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_2_343 : safe 4185722541 4150202832 2 343 5 :=
  scan_sound 4185722541 4150202832 2 343 [(7,[]),(3,[]),(273,[]),(148727075445559,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_3_55 : safe 4185722541 4150202832 3 55 48 :=
  scan_sound 4185722541 4150202832 3 55 [(5,[]),(3,[]),(172491872791397,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(373856965791593,[]),(39,[]),(3,[]),(7,[]),(147643884725377,[]),(3,[]),(14469,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(1653107059336181,[]),(429,[]),(3,[]),(1442718457088639,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(818318213487121,[]),(3,[]),(33,[]),(7,[]),(3,[]),(2308889534055431,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(51,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_3_151 : safe 4185722541 4150202832 3 151 19 :=
  scan_sound 4185722541 4150202832 3 151 [(39,[]),(3,[]),(5,[]),(51,[]),(3,[]),(7,[]),(5526590150420509,[]),(3,[]),(21,[]),(13,[]),(3,[]),(4512469013979539,[]),(5,[]),(3,[]),(3194108865688397,[]),(273,[]),(3,[]),(5,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_4_55 : safe 4185722541 4150202832 4 55 12 :=
  scan_sound 4185722541 4150202832 4 55 [(5,[]),(3,[]),(33,[]),(183,[]),(3,[]),(5,[]),(1922575063374271,[]),(3,[]),(33,[]),(7159577354568895,[]),(3,[]),(7,[])] (by decide)

private lemma row_2_1_2_1 : certified 4185722541 4150202832 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=149) (join (join z_2_1_2_1_1_55 z_2_1_2_1_1_151) (join z_2_1_2_1_1_247 z_2_1_2_1_1_343)) (by decide)
  · exact block (n:=149) (join (join z_2_1_2_1_2_55 z_2_1_2_1_2_151) (join z_2_1_2_1_2_247 z_2_1_2_1_2_343)) (by decide)
  · exact block (n:=67) (join z_2_1_2_1_3_55 z_2_1_2_1_3_151) (by decide)
  · exact block (n:=12) z_2_1_2_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2 : certified 78975897 76855608 [53] := branch (takeCase row_2_1_2_1 (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 2413395323527 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_55 : safe 71157283197 70566966720 1 55 48 :=
  scan_sound 71157283197 70566966720 1 55 [(5,[]),(3,[]),(98743890061,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(1326418758409,[]),(84962283143,[]),(3,[]),(7,[]),(544191881681,[]),(3,[]),(21,[]),(5,[]),(3,[]),(1191359351191,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(1821919255357,[]),(33,[]),(3,[]),(1557817816303,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2715193682177,[]),(3,[]),(33,[]),(7,[]),(3,[]),(388663439047,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3354326554051,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_151 : safe 71157283197 70566966720 1 151 48 :=
  scan_sound 71157283197 70566966720 1 151 [(360728820569,[]),(3,[]),(5,[]),(230679807947,[]),(3,[]),(7,[]),(1148650543733,[]),(3,[]),(21,[]),(13,[]),(3,[]),(1170905160283,[]),(5,[]),(3,[]),(4211372830981,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(268434639169,[]),(4161339503423,[]),(3,[]),(33,[]),(2050540702601,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(2027652666037,[]),(2212297510931,[]),(3,[]),(39,[]),(5,[]),(3,[]),(172005744241,[]),(33,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_247 : safe 71157283197 70566966720 1 247 48 :=
  scan_sound 71157283197 70566966720 1 247 [(13,[]),(3,[]),(21,[]),(11,[]),(3,[]),(2208871900927,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(5210559446971,[]),(51,[]),(3,[]),(5,[]),(910804266947,[]),(3,[]),(2749489501399,[]),(34882434413,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(231,[]),(3,[]),(39,[]),(6641236468343,[]),(3,[]),(159,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(4799099151389,[]),(3,[]),(5,[]),(507,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_1_343 : safe 71157283197 70566966720 1 343 9 :=
  scan_sound 71157283197 70566966720 1 343 [(7,[]),(3,[]),(6953095073197,[]),(21,[]),(3,[]),(6447893322463,[]),(5,[]),(3,[]),(1970087851561,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_2_55 : safe 71157283197 70566966720 2 55 48 :=
  scan_sound 71157283197 70566966720 2 55 [(5,[]),(3,[]),(17816443912919,[]),(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(111084461565359,[]),(70359007475471,[]),(3,[]),(7,[]),(147,[]),(3,[]),(134216320906151,[]),(5,[]),(3,[]),(11386825306799,[]),(7,[]),(3,[]),(5,[]),(202323890210111,[]),(3,[]),(38753090858519,[]),(234452408327471,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(72062473463231,[]),(3,[]),(261254726684039,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_2_151 : safe 71157283197 70566966720 2 151 48 :=
  scan_sound 71157283197 70566966720 2 151 [(21,[]),(3,[]),(5,[]),(375936122280071,[]),(3,[]),(7,[]),(21,[]),(3,[]),(483796613620271,[]),(13,[]),(3,[]),(132943240360871,[]),(5,[]),(3,[]),(21,[]),(303175758985079,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(764659660586711,[]),(701064749957999,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1079433042820991,[]),(3,[]),(277993042436231,[]),(89258487144599,[]),(3,[]),(21,[]),(5,[]),(3,[]),(1324059739269599,[]),(926424456515999,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_2_247 : safe 71157283197 70566966720 2 247 48 :=
  scan_sound 71157283197 70566966720 2 247 [(13,[]),(3,[]),(201913791595799,[]),(11,[]),(3,[]),(834877866127871,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(568138169251679,[]),(3,[]),(5,[]),(21,[]),(3,[]),(1150913734138799,[]),(1315124182981271,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1656762793142231,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(2040210077929511,[]),(3,[]),(1027277286318479,[]),(2170013235912431,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(21,[]),(3,[]),(5,[]),(1884030269597471,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_2_343 : safe 71157283197 70566966720 2 343 1 :=
  scan_sound 71157283197 70566966720 2 343 [(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_3_1_3_55 : safe 71157283197 70566966720 3 55 27 :=
  scan_sound 71157283197 70566966720 3 55 [(5,[]),(3,[]),(4830951321256981,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(8244091741666009,[]),(39,[]),(3,[]),(7,[]),(8448436093149041,[]),(3,[]),(14469,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(9447001111952293,[])] (by decide)

private lemma row_2_1_3_1 : certified 71157283197 70566966720 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=153) (join (join z_2_1_3_1_1_55 z_2_1_3_1_1_151) (join z_2_1_3_1_1_247 z_2_1_3_1_1_343)) (by decide)
  · exact block (n:=145) (join (join z_2_1_3_1_2_55 z_2_1_3_1_2_151) (join z_2_1_3_1_2_247 z_2_1_3_1_2_343)) (by decide)
  · exact block (n:=27) z_2_1_3_1_3_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_3 : certified 1342590249 1306795680 [53] := branch (takeCase row_2_1_3_1 (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 40820295312311 (by decide))) (capEnd (by decide)))))

private lemma row_2_1_4 : certified 22824034233 22215776904 [53] := branch (takeCase (fun _ => Or.inl (quick 153426065647 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 418161399069703 (by decide))) (capEnd (by decide)))))

private lemma row_2_1_5 : certified 388008581961 377668457712 [53] := branch (takeCase (fun _ => Or.inl (quick 273 (by decide))) (takeCase (fun _ => Or.inl (quick 1911 (by decide))) (capEnd (by decide))))

private lemma row_2_1_6 : certified 6596145893337 6420364031448 [53] := branch (takeCase (fun _ => Or.inl (quick 106069988773471 (by decide))) (capEnd (by decide)))

private lemma row_2_1_7 : certified 112134480186729 109146188784960 [53] := branch (takeCase (fun _ => Or.inl (quick 224437625430719 (by decide))) (capEnd (by decide)))

private lemma row_2_1 : certified 273273 250344 [17, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (capEnd (by decide)))))))))

private lemma row_2_2_1 : certified 51102051 49943628 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 231 (by decide))) (capEnd (by decide))))))

private lemma row_2_2_2 : certified 868734867 851816322 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_2_2_3 : certified 14768492739 14483652120 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_2_2_4 : certified 251064376563 246224860686 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_2_2_5 : certified 4268094401571 4185825406308 [53] := branch (takeCase (fun _ => Or.inl (quick 1911 (by decide))) (capEnd (by decide)))

private lemma row_2_2_6 : certified 72557604826707 71159034681882 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_2_2 : certified 3006003 2774646 [17, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_55 : safe 29792495733 29686792896 1 55 48 :=
  scan_sound 29792495733 29686792896 1 55 [(5,[]),(3,[]),(585118159189,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(350752823857,[]),(269298407519,[]),(3,[]),(7,[]),(249095885369,[]),(3,[]),(21,[]),(5,[]),(3,[]),(147724500079,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(865320918661,[]),(33,[]),(3,[]),(1020088920967,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(960310803689,[]),(3,[]),(33,[]),(7,[]),(3,[]),(1051144989727,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1176089729659,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_151 : safe 29792495733 29686792896 1 151 48 :=
  scan_sound 29792495733 29686792896 1 151 [(648824790785,[]),(3,[]),(5,[]),(627432520259,[]),(3,[]),(7,[]),(305526221693,[]),(3,[]),(21,[]),(13,[]),(3,[]),(1040731966291,[]),(5,[]),(3,[]),(1197899085709,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(48318449449,[]),(1633779532631,[]),(3,[]),(33,[]),(1109332255409,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(1491777435325,[]),(1097962757579,[]),(3,[]),(39,[]),(5,[]),(3,[]),(261203166169,[]),(363,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_247 : safe 29792495733 29686792896 1 247 48 :=
  scan_sound 29792495733 29686792896 1 247 [(13,[]),(3,[]),(21,[]),(11,[]),(3,[]),(2437652224663,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(479278709299,[]),(51,[]),(3,[]),(5,[]),(1521657806459,[]),(3,[]),(1655791232431,[]),(1082033568821,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(231,[]),(3,[]),(39,[]),(59140237775,[]),(3,[]),(159,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1166084643173,[]),(3,[]),(5,[]),(507,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_343 : safe 29792495733 29686792896 1 343 48 :=
  scan_sound 29792495733 29686792896 1 343 [(7,[]),(3,[]),(2607892619893,[]),(21,[]),(3,[]),(530567160439,[]),(5,[]),(3,[]),(378971596369,[]),(19,[]),(3,[]),(5,[]),(3391483370585,[]),(3,[]),(7,[]),(561,[]),(3,[]),(13,[]),(3161594334869,[]),(3,[]),(1214668309993,[]),(5,[]),(3,[]),(39,[]),(17,[]),(3,[]),(5,[]),(3227874632243,[]),(3,[]),(3816705334183,[]),(13,[]),(3,[]),(11,[]),(1744640295599,[]),(3,[]),(7,[]),(5,[]),(3,[]),(21,[]),(2018857499915,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2838282844825,[]),(21,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_439 : safe 29792495733 29686792896 1 439 48 :=
  scan_sound 29792495733 29686792896 1 439 [(33,[]),(3,[]),(3428045421781,[]),(5,[]),(3,[]),(132425116759,[]),(11,[]),(3,[]),(5,[]),(654725200991,[]),(3,[]),(231,[]),(1684273871801,[]),(3,[]),(39,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3303531008329,[]),(13,[]),(3,[]),(5,[]),(2507520445649,[]),(3,[]),(901297867525,[]),(17,[]),(3,[]),(7,[]),(4684219343309,[]),(3,[]),(21,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(821479317535,[]),(2766843517733,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_535 : safe 29792495733 29686792896 1 535 48 :=
  scan_sound 29792495733 29686792896 1 535 [(5,[]),(3,[]),(7,[]),(5347548386243,[]),(3,[]),(5,[]),(3958901517821,[]),(3,[]),(19,[]),(7,[]),(3,[]),(1205213068243,[]),(13,[]),(3,[]),(2774363835661,[]),(5,[]),(3,[]),(4425516810319,[]),(429,[]),(3,[]),(5,[]),(51,[]),(3,[]),(7,[]),(11,[]),(3,[]),(147,[]),(19,[]),(3,[]),(33,[]),(5,[]),(3,[]),(24922684609,[]),(21,[]),(3,[]),(5,[]),(35027793353,[]),(3,[]),(13,[]),(4349004082379,[]),(3,[]),(3998665362175,[]),(1545385716869,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_631 : safe 29792495733 29686792896 1 631 48 :=
  scan_sound 29792495733 29686792896 1 631 [(4574065446881,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2370259914007,[]),(21,[]),(3,[]),(2379663634033,[]),(11,[]),(3,[]),(1921725350323,[]),(5,[]),(3,[]),(33,[]),(3768719931515,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(555191830967,[]),(3,[]),(6178574648587,[]),(7,[]),(3,[]),(736948469701,[]),(5,[]),(3,[]),(13,[]),(3486925330061,[]),(3,[]),(5,[]),(17,[]),(3,[]),(39,[]),(19,[]),(3,[]),(7,[]),(6530237737259,[]),(3,[]),(23,[]),(5,[]),(3,[]),(6739309635769,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_727 : safe 29792495733 29686792896 1 727 48 :=
  scan_sound 29792495733 29686792896 1 727 [(273,[]),(3,[]),(17,[]),(5853207107459,[]),(3,[]),(11,[]),(3002271015869,[]),(3,[]),(6717560781265,[]),(5,[]),(3,[]),(7,[]),(6687429320153,[]),(3,[]),(5,[]),(2594014174043,[]),(3,[]),(6945651308815,[]),(7,[]),(3,[]),(13,[]),(231,[]),(3,[]),(3700398172267,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(2228239865837,[]),(3,[]),(7,[]),(13,[]),(3,[]),(21,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7699222879039,[]),(21,[]),(3,[]),(5,[]),(19,[]),(3,[]),(8129801386651,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_823 : safe 29792495733 29686792896 1 823 11 :=
  scan_sound 29792495733 29686792896 1 823 [(6797357184161,[]),(3,[]),(623274505813,[]),(5625433813859,[]),(3,[]),(7,[]),(5,[]),(3,[]),(21,[]),(29,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_2_55 : safe 29792495733 29686792896 2 55 48 :=
  scan_sound 29792495733 29686792896 2 55 [(5,[]),(3,[]),(14372957914799,[]),(145119,[]),(3,[]),(5,[]),(147,[]),(3,[]),(8799338983175,[]),(16574070588263,[]),(3,[]),(7,[]),(147,[]),(3,[]),(62759965338047,[]),(5,[]),(3,[]),(14254656010631,[]),(7,[]),(3,[]),(5,[]),(22217397890519,[]),(3,[]),(88221728116847,[]),(39366116938247,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(66887386647767,[]),(3,[]),(158815364752607,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_2_151 : safe 29792495733 29686792896 2 151 48 :=
  scan_sound 29792495733 29686792896 2 151 [(21,[]),(3,[]),(5,[]),(21804817349471,[]),(3,[]),(7,[]),(21,[]),(3,[]),(180329658370439,[]),(13,[]),(3,[]),(247906924069439,[]),(5,[]),(3,[]),(21,[]),(167089972890959,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(42724807081775,[]),(26027863528967,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(25741754795927,[]),(3,[]),(174143936902943,[]),(221378993161583,[]),(3,[]),(21,[]),(5,[]),(3,[]),(456897645664439,[]),(251233741591031,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_2_247 : safe 29792495733 29686792896 2 247 48 :=
  scan_sound 29792495733 29686792896 2 247 [(13,[]),(3,[]),(572232213726767,[]),(11,[]),(3,[]),(197975882707223,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(136260221176439,[]),(3,[]),(5,[]),(21,[]),(3,[]),(11711328024647,[]),(386543385300911,[]),(3,[]),(7,[]),(17,[]),(3,[]),(660842986178543,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(364788780181055,[]),(3,[]),(831478580539367,[]),(173422876981511,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(21,[]),(3,[]),(5,[]),(835515155763959,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_2_343 : safe 29792495733 29686792896 2 343 43 :=
  scan_sound 29792495733 29686792896 2 343 [(7,[]),(3,[]),(273,[]),(632434327922207,[]),(3,[]),(795799970149079,[]),(5,[]),(3,[]),(21,[]),(19,[]),(3,[]),(5,[]),(39,[]),(3,[]),(7,[]),(1911,[]),(3,[]),(13,[]),(327177321919919,[]),(3,[]),(1413219900605783,[]),(5,[]),(3,[]),(21,[]),(17,[]),(3,[]),(5,[]),(1263101804202815,[]),(3,[]),(21,[]),(13,[]),(3,[]),(11,[]),(173162368690439,[]),(3,[]),(7,[]),(5,[]),(3,[]),(39,[]),(1201301577812207,[]),(3,[]),(5,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_3_55 : safe 29792495733 29686792896 3 55 37 :=
  scan_sound 29792495733 29686792896 3 55 [(5,[]),(3,[]),(553024440051229,[]),(11163,[]),(3,[]),(5,[]),(51,[]),(3,[]),(2769790072482433,[]),(39,[]),(3,[]),(7,[]),(2931234552973529,[]),(3,[]),(14469,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(5087665835541037,[]),(429,[]),(3,[]),(10382606577335143,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(7879531708065257,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_4_55 : safe 29792495733 29686792896 4 55 1 :=
  scan_sound 29792495733 29686792896 4 55 [(5,[])] (by decide)

private lemma row_2_3_1_1 : certified 29792495733 29686792896 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=395) (join (join (join z_2_3_1_1_1_55 z_2_3_1_1_1_151) (join z_2_3_1_1_1_247 z_2_3_1_1_1_343)) (join (join z_2_3_1_1_1_439 z_2_3_1_1_1_535) (join z_2_3_1_1_1_631 (join z_2_3_1_1_1_727 z_2_3_1_1_1_823)))) (by decide)
  · exact block (n:=187) (join (join z_2_3_1_1_2_55 z_2_3_1_1_2_151) (join z_2_3_1_1_2_247 z_2_3_1_1_2_343)) (by decide)
  · exact block (n:=37) z_2_3_1_1_3_55 (by decide)
  · exact block (n:=1) z_2_3_1_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_3_1 : certified 562122561 549755424 [53] := branch (takeCase row_2_3_1_1 (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 11556179030159 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide))))))

private lemma row_2_3_2 : certified 9556083537 9376384176 [53] := branch (takeCase (fun _ => Or.inl (quick 8218671751 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 79919581739167 (by decide))) (capEnd (by decide)))))

private lemma row_2_3_3 : certified 162453420129 159429072960 [53] := branch (takeCase (fun _ => Or.inl (quick 2287239645239 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_2_3_4 : certified 2761708142193 2710324782288 [53] := branch (takeCase (fun _ => Or.inl (quick 24542908208839 (by decide))) (capEnd (by decide)))

private lemma row_2_3_5 : certified 46949038417281 46075551840864 [53] := branch (takeCase (fun _ => Or.inl (quick 273 (by decide))) (capEnd (by decide)))

private lemma row_2_3 : certified 33066033 30541968 [17, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (capEnd (by decide)))))))

private lemma row_2_4_1 : certified 6183348171 6047685180 [53] := branch (takeCase (fun _ => Or.inl (quick 83611430581 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 121362926332909 (by decide))) (capEnd (by decide)))))

private lemma row_2_4_2 : certified 105116918907 103146630570 [53] := branch (takeCase (fun _ => Or.inl (quick 591899528093 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_2_4_3 : certified 1786987621419 1753828702200 [53] := branch (takeCase (fun _ => Or.inl (quick 10675186074229 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30378789564123 29815423919910 [53] := branch (takeCase (fun _ => Or.inl (quick 226856913365957 (by decide))) (capEnd (by decide)))

private lemma row_2_4 : certified 363726363 335982510 [17, 53] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (capEnd (by decide))))))

private lemma row_2_5_1 : certified 68016829881 66524912496 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_2_5_2 : certified 1156286107977 1134619340904 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_2_5_3 : certified 19656863835609 19292224623840 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_2_5 : certified 4000989993 3695828472 [17, 53] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (capEnd (by decide)))))

private lemma row_2_6_1 : certified 748185128691 731774412972 [53] := branch (takeCase (fun _ => Or.inl (quick 11073908940517 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_2_6_2 : certified 12719147187747 12480819154578 [53] := branch (takeCase (fun _ => Or.inl (quick 87603424890821 (by decide))) (capEnd (by decide)))

private lemma row_2_6 : certified 44010889923 40654134054 [17, 53] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (capEnd (by decide))))

private lemma row_2_7_1 : certified 8230036415601 8049518918208 [53] := branch (takeCase (fun _ => Or.inl (quick 86430971270471 (by decide))) (capEnd (by decide)))

private lemma row_2_7 : certified 484119789153 447195495456 [17, 53] := branch (takeCase row_2_7_1 (capEnd (by decide)))

private lemma row_2_8_1 : certified 90530400571611 88544708475804 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_2_8 : certified 5325317680683 4919150470878 [17, 53] := branch (takeCase row_2_8_1 (capEnd (by decide)))

private lemma row_2 : certified 24843 20862 [11, 17, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_55 : safe 1723532811 1707609600 1 55 48 :=
  scan_sound 1723532811 1707609600 1 55 [(5,[]),(3,[]),(11991323947,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(39210442063,[(0,0)]),(1753962401,[]),(3,[]),(7,[]),(2038646087,[]),(3,[]),(21,[]),(5,[]),(3,[]),(34043114257,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(37700108539,[]),(33,[]),(3,[]),(29925705721,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(44653070999,[]),(3,[]),(33,[]),(7,[]),(3,[]),(66363877729,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(12655964677,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_151 : safe 1723532811 1707609600 1 151 48 :=
  scan_sound 1723532811 1707609600 1 151 [(38581213823,[]),(3,[]),(5,[]),(60143187389,[]),(3,[]),(7,[]),(45742093571,[]),(3,[]),(21,[]),(13,[]),(3,[]),(85877117101,[]),(5,[]),(3,[]),(50124684787,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(37892079703,[]),(89978181161,[]),(3,[]),(33,[]),(77694648527,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(3748578499,[]),(111163507637,[]),(3,[]),(39,[]),(5,[]),(3,[]),(53831248807,[]),(33,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_247 : safe 1723532811 1707609600 1 247 39 :=
  scan_sound 1723532811 1707609600 1 247 [(13,[]),(3,[]),(21,[]),(11,[]),(3,[]),(146683763689,[(7,0)]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(129716848717,[]),(51,[]),(3,[]),(5,[]),(26649692549,[]),(3,[]),(45797450833,[]),(12974905931,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(231,[]),(3,[]),(39,[]),(1351075121,[]),(3,[]),(159,[]),(11,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_2_55 : safe 1723532811 1707609600 2 55 48 :=
  scan_sound 1723532811 1707609600 2 55 [(5,[]),(3,[]),(522857198033,[]),(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(114721594553,[]),(1760483754137,[]),(3,[]),(7,[]),(147,[]),(3,[]),(3734409081857,[]),(5,[]),(3,[]),(3718219547513,[]),(7,[]),(3,[]),(5,[]),(2886723795497,[]),(3,[]),(2040188816273,[]),(2623078005497,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1956389263337,[]),(3,[]),(5183854074593,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_2_151 : safe 1723532811 1707609600 2 151 48 :=
  scan_sound 1723532811 1707609600 2 151 [(21,[]),(3,[]),(5,[]),(3270549724577,[]),(3,[]),(7,[]),(21,[]),(3,[]),(2836713876857,[]),(13,[]),(3,[]),(1016517531137,[]),(5,[]),(3,[]),(21,[]),(14625386695793,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(6498891065297,[]),(5211560134073,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(27176315296937,[]),(3,[]),(21312671871137,[]),(10561615825553,[]),(3,[]),(21,[]),(5,[]),(3,[]),(28483553472713,[]),(3586232954633,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_2_247 : safe 1723532811 1707609600 2 247 39 :=
  scan_sound 1723532811 1707609600 2 247 [(13,[]),(3,[]),(9631120270673,[]),(11,[]),(3,[]),(37168354796777,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(37013862796553,[]),(3,[]),(5,[]),(21,[]),(3,[]),(31779284044793,[]),(2420151027857,[]),(3,[]),(7,[]),(17,[]),(3,[]),(34278039797777,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(62554730177,[]),(3,[]),(45178194095513,[]),(21610762175417,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_3_55 : safe 1723532811 1707609600 3 55 48 :=
  scan_sound 1723532811 1707609600 3 55 [(5,[]),(3,[]),(57030239673187,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(58461774758143,[]),(39,[]),(3,[]),(7,[]),(35463725514407,[]),(3,[]),(14469,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(33260425449811,[]),(429,[]),(3,[]),(291552528432409,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1129238598427031,[]),(3,[]),(33,[]),(7,[]),(3,[]),(139092691629841,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(51,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_3_151 : safe 1723532811 1707609600 3 151 38 :=
  scan_sound 1723532811 1707609600 3 151 [(39,[]),(3,[]),(5,[]),(51,[]),(3,[]),(7,[]),(2238852002276459,[]),(3,[]),(21,[]),(13,[]),(3,[]),(989074502207269,[]),(5,[]),(3,[]),(1261642463320507,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(51,[]),(2929096727864489,[]),(3,[]),(33,[]),(783378177299327,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_4_55 : safe 1723532811 1707609600 4 55 19 :=
  scan_sound 1723532811 1707609600 4 55 [(5,[]),(3,[]),(33,[]),(183,[]),(3,[]),(5,[]),(4924167104946713,[]),(3,[]),(33,[]),(11775330920846153,[]),(3,[]),(7,[]),(13560812067413033,[]),(3,[]),(655406264865113,[]),(5,[]),(3,[]),(17982653953574153,[]),(7,[])] (by decide)

private lemma row_3_1_1_1 : certified 1723532811 1707609600 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=135) (join z_3_1_1_1_1_55 (join z_3_1_1_1_1_151 z_3_1_1_1_1_247)) (by decide)
  · exact block (n:=135) (join z_3_1_1_1_2_55 (join z_3_1_1_1_2_151 z_3_1_1_1_2_247)) (by decide)
  · exact block (n:=86) (join z_3_1_1_1_3_55 z_3_1_1_1_3_151) (by decide)
  · exact block (n:=19) z_3_1_1_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1 : certified 32519487 31622400 [53] := branch (takeCase row_3_1_1_1 (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 405703267697 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_55 : safe 29300057787 29124230400 1 55 48 :=
  scan_sound 29300057787 29124230400 1 55 [(5,[]),(3,[]),(333521831291,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(60566118239,[]),(416908727953,[]),(3,[]),(7,[]),(244170442711,[]),(3,[]),(21,[]),(5,[]),(3,[]),(240733054721,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(608519509067,[]),(33,[]),(3,[]),(1011783511913,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1225736439847,[]),(3,[]),(33,[]),(7,[]),(3,[]),(512682131537,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1351765004981,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_151 : safe 29300057787 29124230400 1 151 48 :=
  scan_sound 29300057787 29124230400 1 151 [(402914130319,[]),(3,[]),(5,[]),(976060564717,[]),(3,[]),(7,[]),(52110942163,[]),(3,[]),(21,[]),(13,[]),(3,[]),(1419789407453,[]),(5,[]),(3,[]),(764006671811,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(821524406759,[]),(1506862036633,[]),(3,[]),(33,[]),(1431670584031,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(1113090886547,[]),(1461169429861,[]),(3,[]),(39,[]),(5,[]),(3,[]),(1715240482871,[]),(33,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_247 : safe 29300057787 29124230400 1 247 48 :=
  scan_sound 29300057787 29124230400 1 247 [(13,[]),(3,[]),(21,[]),(11,[]),(3,[]),(2242639408217,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(563607999101,[]),(51,[]),(3,[]),(5,[]),(1518278380597,[]),(3,[]),(1347140765249,[]),(2292442278043,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(70917,[]),(3,[]),(39,[]),(480780878113,[]),(3,[]),(159,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2947235739499,[]),(3,[]),(5,[]),(507,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_343 : safe 29300057787 29124230400 1 343 48 :=
  scan_sound 29300057787 29124230400 1 343 [(7,[]),(3,[]),(2757288257627,[]),(21,[]),(3,[]),(2677585217273,[]),(5,[]),(3,[]),(2040777014591,[]),(19,[]),(3,[]),(5,[]),(2440058977207,[]),(3,[]),(7,[]),(561,[]),(3,[]),(13,[]),(131326718011,[]),(3,[]),(662758747943,[]),(5,[]),(3,[]),(39,[]),(17,[]),(3,[]),(5,[]),(1160590804477,[]),(3,[]),(1969818416969,[]),(13,[]),(3,[]),(11,[]),(3788925896641,[]),(3,[]),(7,[]),(5,[]),(3,[]),(21,[]),(3088251073189,[]),(3,[]),(5,[]),(7,[]),(3,[]),(900327271799,[]),(21,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_439 : safe 29300057787 29124230400 1 439 30 :=
  scan_sound 29300057787 29124230400 1 439 [(33,[]),(3,[]),(2624444889083,[]),(5,[]),(3,[]),(69123024281,[]),(11,[]),(3,[]),(5,[]),(4041299244817,[]),(3,[]),(231,[]),(3579343807063,[]),(3,[]),(39,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3428976839111,[]),(13,[]),(3,[]),(5,[]),(4493124202687,[]),(3,[]),(3801432762059,[]),(17,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_2_55 : safe 29300057787 29124230400 2 55 48 :=
  scan_sound 29300057787 29124230400 2 55 [(5,[]),(3,[]),(18934757235649,[]),(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(34693007322409,[]),(49792452554761,[]),(3,[]),(7,[]),(147,[]),(3,[]),(20869128084721,[]),(5,[]),(3,[]),(54102871725289,[]),(7,[]),(3,[]),(5,[]),(17129110598041,[]),(3,[]),(94756951671169,[]),(67768959099241,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(59174417123161,[]),(3,[]),(66376816075729,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_2_151 : safe 29300057787 29124230400 2 151 48 :=
  scan_sound 29300057787 29124230400 2 151 [(21,[]),(3,[]),(5,[]),(59857252436881,[]),(3,[]),(7,[]),(21,[]),(3,[]),(202663991756521,[]),(13,[]),(3,[]),(142961152888561,[]),(5,[]),(3,[]),(21,[]),(275694975896929,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(67934276226241,[]),(21406673865769,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(273388530932761,[]),(3,[]),(144607648290961,[]),(173156119809409,[]),(3,[]),(21,[]),(5,[]),(3,[]),(525143534808889,[]),(496222726134649,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_2_247 : safe 29300057787 29124230400 2 247 48 :=
  scan_sound 29300057787 29124230400 2 247 [(13,[]),(3,[]),(64102671797569,[]),(11,[]),(3,[]),(565111872641881,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(353332864178809,[]),(3,[]),(5,[]),(21,[]),(3,[]),(621552284756329,[]),(707002601224321,[]),(3,[]),(7,[]),(17,[]),(3,[]),(640084634196481,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(921,[]),(3,[]),(222500546778889,[]),(534923546370601,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(21,[]),(3,[]),(5,[]),(102316862287801,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_2_343 : safe 29300057787 29124230400 2 343 44 :=
  scan_sound 29300057787 29124230400 2 343 [(7,[]),(3,[]),(273,[]),(1025832174340369,[]),(3,[]),(363640102751641,[]),(5,[]),(3,[]),(21,[]),(19,[]),(3,[]),(5,[]),(39,[]),(3,[]),(7,[]),(1911,[]),(3,[]),(13,[]),(1292068984723009,[]),(3,[]),(1378603158424921,[]),(5,[]),(3,[]),(21,[]),(17,[]),(3,[]),(5,[]),(1195798070952241,[]),(3,[]),(21,[]),(13,[]),(3,[]),(11,[]),(23057258854249,[]),(3,[]),(7,[]),(5,[]),(3,[]),(39,[]),(538629953207809,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_3_55 : safe 29300057787 29124230400 3 55 37 :=
  scan_sound 29300057787 29124230400 3 55 [(5,[]),(3,[]),(1482056462889011,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(1431647436222479,[]),(39,[]),(3,[]),(7,[]),(4022279165135671,[]),(3,[]),(14469,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(6941812491925283,[]),(429,[]),(3,[]),(12698509604106377,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8857380379995943,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_4_55 : safe 29300057787 29124230400 4 55 1 :=
  scan_sound 29300057787 29124230400 4 55 [(5,[])] (by decide)

private lemma row_3_1_2_1 : certified 29300057787 29124230400 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=222) (join (join z_3_1_2_1_1_55 z_3_1_2_1_1_151) (join z_3_1_2_1_1_247 (join z_3_1_2_1_1_343 z_3_1_2_1_1_439))) (by decide)
  · exact block (n:=188) (join (join z_3_1_2_1_2_55 z_3_1_2_1_2_151) (join z_3_1_2_1_2_247 z_3_1_2_1_2_343)) (by decide)
  · exact block (n:=37) z_3_1_2_1_3_55 (by decide)
  · exact block (n:=1) z_3_1_2_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_2 : certified 552831279 539337600 [53] := branch (takeCase row_3_1_2_1 (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 3881388467041 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide))))))

private lemma row_3_1_3 : certified 9398131743 9170496000 [53] := branch (takeCase (fun _ => Or.inl (quick 1029971657 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 387674220795473 (by decide))) (capEnd (by decide)))))

private lemma row_3_1_4 : certified 159768239631 155900188800 [53] := branch (takeCase (fun _ => Or.inl (quick 1876016683321 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_3_1_5 : certified 2716060073727 2650304966400 [53] := branch (takeCase (fun _ => Or.inl (quick 273 (by decide))) (capEnd (by decide)))

private lemma row_3_1_6 : certified 46173021253359 45055186185600 [53] := branch (takeCase (fun _ => Or.inl (quick 116816664939289 (by decide))) (capEnd (by decide)))

private lemma row_3_1 : certified 1912911 1756800 [17, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (capEnd (by decide))))))))

private lemma row_3_2_1 : certified 357714357 350481600 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 231 (by decide))) (capEnd (by decide))))))

private lemma row_3_2_2 : certified 6081144069 5977658400 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_3_2_3 : certified 103379449173 101639664000 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_3_2_4 : certified 1757450635941 1727893759200 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 29876660810997 29374213377600 [53] := branch (takeCase (fun _ => Or.inl (quick 1911 (by decide))) (capEnd (by decide)))

private lemma row_3_2 : certified 21042021 19471200 [17, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (capEnd (by decide)))))))

private lemma row_3_3_1 : certified 3934857927 3857932800 [53] := branch (takeCase (fun _ => Or.inl (quick 9704419313 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 175111284828857 (by decide))) (capEnd (by decide)))))

private lemma row_3_3_2 : certified 66892584759 65799187200 [53] := branch (takeCase (fun _ => Or.inl (quick 298539422689 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_3_3_3 : certified 1137173940903 1118800512000 [53] := branch (takeCase (fun _ => Or.inl (quick 7713229329617 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_3_3_4 : certified 19331956995351 19019823033600 [53] := branch (takeCase (fun _ => Or.inl (quick 72466573828801 (by decide))) (capEnd (by decide)))

private lemma row_3_3 : certified 231462231 214329600 [17, 53] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (capEnd (by decide))))))

private lemma row_3_4_1 : certified 43283437197 42439896000 [53] := branch (takeCase (fun _ => Or.inl (quick 527589226483 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_3_4_2 : certified 735818432349 723836004000 [53] := branch (takeCase (fun _ => Or.inl (quick 10461263218499 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_3_4_3 : certified 12508913349933 12307569840000 [53] := branch (takeCase (fun _ => Or.inl (quick 124240289008147 (by decide))) (capEnd (by decide)))

private lemma row_3_4 : certified 2546084541 2357772000 [17, 53] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (capEnd (by decide)))))

private lemma row_3_5_1 : certified 476117809167 466841491200 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_3_5_2 : certified 8094002755839 7962240988800 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_3_5 : certified 28006929951 25935638400 [17, 53] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (capEnd (by decide))))

private lemma row_3_6_1 : certified 5237295900837 5135259038400 [53] := branch (takeCase (fun _ => Or.inl (quick 35353651253323 (by decide))) (capEnd (by decide)))

private lemma row_3_6_2 : certified 89034030314229 87584695821600 [53] := branch (takeCase (fun _ => Or.inl (quick 714068188515419 (by decide))) (capEnd (by decide)))

private lemma row_3_6 : certified 308076229461 285292168800 [17, 53] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (capEnd (by decide))))

private lemma row_3_7_1 : certified 57610254909207 56487852057600 [53] := branch (takeCase (fun _ => Or.inl (quick 353695301900993 (by decide))) (capEnd (by decide)))

private lemma row_3_7 : certified 3388838524071 3138214003200 [17, 53] := branch (takeCase row_3_7_1 (capEnd (by decide)))

private lemma row_3 : certified 173901 146400 [11, 17, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_1_55 : safe 12064729677 11957536224 1 55 48 :=
  scan_sound 12064729677 11957536224 1 55 [(5,[]),(3,[]),(76957643581,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(154895359609,[]),(151525261079,[]),(3,[]),(7,[]),(308734317761,[]),(3,[]),(21,[]),(5,[]),(3,[]),(135660098791,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(133624771309,[]),(33,[]),(3,[]),(21980572927,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(193051639025,[]),(3,[]),(33,[]),(7,[]),(3,[]),(186582844183,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(174124099411,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_1_151 : safe 12064729677 11957536224 1 151 48 :=
  scan_sound 12064729677 11957536224 1 151 [(305330442953,[]),(3,[]),(5,[]),(118183015451,[]),(3,[]),(7,[]),(386533014821,[]),(3,[]),(21,[]),(13,[]),(3,[]),(318341324011,[]),(5,[]),(3,[]),(574477367221,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(446230133041,[]),(242933277647,[]),(3,[]),(33,[]),(668163015161,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(155064422245,[]),(700902322211,[]),(3,[]),(39,[]),(5,[]),(3,[]),(734448824161,[]),(33,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_1_247 : safe 12064729677 11957536224 1 247 45 :=
  scan_sound 12064729677 11957536224 1 247 [(13,[]),(3,[]),(21,[]),(11,[]),(3,[]),(113420663503,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(539632442251,[]),(51,[]),(3,[]),(5,[]),(805963213715,[]),(3,[]),(150031707943,[]),(120380366621,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(231,[]),(3,[]),(39,[]),(826116205127,[]),(3,[]),(159,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1298050842317,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_2_55 : safe 12064729677 11957536224 2 55 48 :=
  scan_sound 12064729677 11957536224 2 55 [(5,[]),(3,[]),(5872995106439,[]),(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(14766595096031,[]),(3085263613151,[]),(3,[]),(7,[]),(147,[]),(3,[]),(2476905910103,[]),(5,[]),(3,[]),(11012399817983,[]),(7,[]),(3,[]),(5,[]),(34713028495055,[]),(3,[]),(18664098043943,[]),(21695505893951,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(40221713180879,[]),(3,[]),(50290672034039,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_2_151 : safe 12064729677 11957536224 2 151 48 :=
  scan_sound 12064729677 11957536224 2 151 [(21,[]),(3,[]),(5,[]),(30321408814871,[]),(3,[]),(7,[]),(21,[]),(3,[]),(103053282296927,[]),(13,[]),(3,[]),(6833878666967,[]),(5,[]),(3,[]),(21,[]),(17505556264583,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(37325324913191,[]),(131867581970303,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(18759095725871,[]),(3,[]),(56704408522391,[]),(46586628102119,[]),(3,[]),(21,[]),(5,[]),(3,[]),(24568655438831,[]),(10139634081263,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_2_247 : safe 12064729677 11957536224 2 247 45 :=
  scan_sound 12064729677 11957536224 2 247 [(13,[]),(3,[]),(13874339799143,[]),(11,[]),(3,[]),(168800699680943,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(912108527855,[]),(3,[]),(5,[]),(21,[]),(3,[]),(161571018700415,[]),(247796476710791,[]),(3,[]),(7,[]),(17,[]),(3,[]),(252985679651975,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(369267309079991,[]),(3,[]),(21307354535615,[]),(119089054239743,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_3_55 : safe 12064729677 11957536224 3 55 48 :=
  scan_sound 12064729677 11957536224 3 55 [(5,[]),(3,[]),(808974511399621,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(749283682703689,[]),(39,[]),(3,[]),(7,[]),(230425827964001,[]),(3,[]),(14469,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(833566276658773,[]),(429,[]),(3,[]),(1907557993525087,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2732908560608753,[]),(3,[]),(33,[]),(7,[]),(3,[]),(1095117777896743,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(51,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_3_151 : safe 12064729677 11957536224 3 151 1 :=
  scan_sound 12064729677 11957536224 3 151 [(39,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_4_55 : safe 12064729677 11957536224 4 55 6 :=
  scan_sound 12064729677 11957536224 4 55 [(5,[]),(3,[]),(33,[]),(183,[]),(3,[]),(5,[])] (by decide)

private lemma row_4_1_1_1 : certified 12064729677 11957536224 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=141) (join z_4_1_1_1_1_55 (join z_4_1_1_1_1_151 z_4_1_1_1_1_247)) (by decide)
  · exact block (n:=141) (join z_4_1_1_1_2_55 (join z_4_1_1_1_2_151 z_4_1_1_1_2_247)) (by decide)
  · exact block (n:=49) (join z_4_1_1_1_3_55 z_4_1_1_1_3_151) (by decide)
  · exact block (n:=6) z_4_1_1_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_4_1_1 : certified 227636409 221435856 [53] := branch (takeCase row_4_1_1_1 (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 9062922994631 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide))))))

private lemma row_4_1_2 : certified 3869818953 3776711544 [53] := branch (takeCase (fun _ => Or.inl (quick 51383717407 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 97748143131223 (by decide))) (capEnd (by decide)))))

private lemma row_4_1_3 : certified 65786922201 64216398240 [53] := branch (takeCase (fun _ => Or.inl (quick 225760991471 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_4_1_4 : certified 1118377677417 1091691072072 [53] := branch (takeCase (fun _ => Or.inl (quick 86601377935 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_4_1_5 : certified 19012420516089 18558760527216 [53] := branch (takeCase (fun _ => Or.inl (quick 273 (by decide))) (capEnd (by decide)))

private lemma row_4_1 : certified 13390377 12301992 [17, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (capEnd (by decide)))))))

private lemma row_4_2_1 : certified 2504000499 2454247404 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_4_2_2 : certified 42568008483 41858552946 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_4_2_3 : certified 723656144211 711731747160 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_4_2_4 : certified 12302154451587 12099576048798 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_4_2 : certified 147294147 136347078 [17, 53] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (capEnd (by decide))))))

private lemma row_4_3_1 : certified 27544005489 27015174432 [53] := branch (takeCase (fun _ => Or.inl (quick 331884425927 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 146696035271231 (by decide))) (capEnd (by decide)))))

private lemma row_4_3_2 : certified 468248093313 460758808368 [53] := branch (takeCase (fun _ => Or.inl (quick 1335320520919 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_4_3_3 : certified 7960217586321 7834400585280 [53] := branch (takeCase (fun _ => Or.inl (quick 85834246680551 (by decide))) (capEnd (by decide)))

private lemma row_4_3 : certified 1620235617 1500843024 [17, 53] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (capEnd (by decide)))))

private lemma row_4_4_1 : certified 302984060379 297185371740 [53] := branch (takeCase (fun _ => Or.inl (quick 1367482837429 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_4_4_2 : certified 5150729026443 5068661618010 [53] := branch (takeCase (fun _ => Or.inl (quick 8069482218977 (by decide))) (capEnd (by decide)))

private lemma row_4_4_3 : certified 87562393449531 86183757804600 [53] := branch (takeCase (fun _ => Or.inl (quick 950890975741621 (by decide))) (capEnd (by decide)))

private lemma row_4_4 : certified 17822591787 16510298430 [17, 53] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (capEnd (by decide)))))

private lemma row_4_5_1 : certified 3332824664169 3269057542128 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_4_5_2 : certified 56658019290873 55755592524072 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_4_5 : certified 196048509657 181614307896 [17, 53] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (capEnd (by decide))))

private lemma row_4_6_1 : certified 36661071305859 35959651416396 [53] := branch (takeCase (fun _ => Or.inl (quick 205600727267989 (by decide))) (capEnd (by decide)))

private lemma row_4_6 : certified 2156533606227 1997758412022 [17, 53] := branch (takeCase row_4_6_1 (capEnd (by decide)))

private lemma row_4 : certified 1217307 1025166 [11, 17, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_1_55 : safe 84453107739 83707022592 1 55 48 :=
  scan_sound 84453107739 83707022592 1 55 [(5,[]),(3,[]),(891352078363,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(1551833861503,[]),(1130151808625,[]),(3,[]),(7,[]),(284243601143,[]),(3,[]),(21,[]),(5,[]),(3,[]),(515654054113,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(550948657387,[]),(33,[]),(3,[]),(770593503817,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(243602804039,[]),(3,[]),(33,[]),(7,[]),(3,[]),(1005865121329,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2729332068373,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_1_151 : safe 84453107739 83707022592 1 151 48 :=
  scan_sound 84453107739 83707022592 1 151 [(4185864819119,[]),(3,[]),(5,[]),(7247490893,[]),(3,[]),(7,[]),(3097806887795,[]),(3,[]),(21,[]),(13,[]),(3,[]),(3782909046589,[]),(5,[]),(3,[]),(1462890106723,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2733082488583,[]),(3374994857849,[]),(3,[]),(33,[]),(2457197908223,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(2261291739955,[]),(3353737084613,[]),(3,[]),(39,[]),(5,[]),(3,[]),(5333524278103,[]),(33,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_1_247 : safe 84453107739 83707022592 1 247 46 :=
  scan_sound 84453107739 83707022592 1 247 [(13,[]),(3,[]),(21,[]),(11,[]),(3,[]),(5354728458553,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(880093763293,[]),(51,[]),(3,[]),(5,[]),(5139548729237,[]),(3,[]),(949154222113,[]),(5285549298491,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(231,[]),(3,[]),(39,[]),(3993580921601,[]),(3,[]),(159,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(5899851343883,[]),(3,[]),(5,[]),(507,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_2_55 : safe 84453107739 83707022592 2 55 48 :=
  scan_sound 84453107739 83707022592 2 55 [(5,[]),(3,[]),(30800848055969,[]),(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(138985732076297,[]),(30373228391657,[]),(3,[]),(7,[]),(147,[]),(3,[]),(58215562165457,[]),(5,[]),(3,[]),(76205519218121,[]),(7,[]),(3,[]),(5,[]),(21587508760697,[]),(3,[]),(36940116620897,[]),(218593865336393,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(152606191718201,[]),(3,[]),(445457754655409,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_2_151 : safe 84453107739 83707022592 2 151 48 :=
  scan_sound 84453107739 83707022592 2 151 [(21,[]),(3,[]),(5,[]),(571722564904049,[]),(3,[]),(7,[]),(21,[]),(3,[]),(523832664347849,[]),(13,[]),(3,[]),(165744997596881,[]),(5,[]),(3,[]),(21,[]),(915513086456897,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(207489677743265,[]),(804816110375177,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1309164478761977,[]),(3,[]),(425552372606321,[]),(1372416989679713,[]),(3,[]),(21,[]),(5,[]),(3,[]),(1062841158902297,[]),(1192816904963417,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_2_247 : safe 84453107739 83707022592 2 247 42 :=
  scan_sound 84453107739 83707022592 2 247 [(13,[]),(3,[]),(950476706238497,[]),(11,[]),(3,[]),(991513255583801,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(1375922480259929,[]),(3,[]),(5,[]),(21,[]),(3,[]),(2016674455508297,[]),(2061816012610913,[]),(3,[]),(7,[]),(17,[]),(3,[]),(431048054139617,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1432483210619537,[]),(3,[]),(2326889296750313,[]),(2331094838672393,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_3_55 : safe 84453107739 83707022592 3 55 25 :=
  scan_sound 84453107739 83707022592 3 55 [(5,[]),(3,[]),(2108632336780243,[]),(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(2669307364812847,[]),(39,[]),(3,[]),(7,[]),(8686319850262103,[]),(3,[]),(14469,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[])] (by decide)

private lemma row_5_1_1_1 : certified 84453107739 83707022592 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=142) (join z_5_1_1_1_1_55 (join z_5_1_1_1_1_151 z_5_1_1_1_1_247)) (by decide)
  · exact block (n:=138) (join z_5_1_1_1_2_55 (join z_5_1_1_1_2_151 z_5_1_1_1_2_247)) (by decide)
  · exact block (n:=25) z_5_1_1_1_3_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_5_1_1 : certified 1593454863 1550130048 [53] := branch (takeCase row_5_1_1_1 (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21349659180353 (by decide))) (capEnd (by decide)))))

private lemma row_5_1_2 : certified 27088732671 26438329152 [53] := branch (takeCase (fun _ => Or.inl (quick 35383004329 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 698450559264049 (by decide))) (capEnd (by decide)))))

private lemma row_5_1_3 : certified 460508455407 449537713920 [53] := branch (takeCase (fun _ => Or.inl (quick 528578464793 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_5_1_4 : certified 7828643741919 7642227254976 [53] := branch (takeCase (fun _ => Or.inl (quick 114516494650633 (by decide))) (capEnd (by decide)))

private lemma row_5_1 : certified 93732639 86118336 [17, 53] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (capEnd (by decide))))))

private lemma row_5_2_1 : certified 17528003493 17180608032 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_5_2_2 : certified 297976059381 293024814768 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_5_2_3 : certified 5065593009477 4982376329280 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_5_2_4 : certified 86115081161109 84701352075984 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_5_2 : certified 1031059029 954478224 [17, 53] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (capEnd (by decide))))))

private lemma row_5_3_1 : certified 192808038423 189115865856 [53] := branch (takeCase (fun _ => Or.inl (quick 1886009140673 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_5_3_2 : certified 3277736653191 3225476156544 [53] := branch (takeCase (fun _ => Or.inl (quick 14261258265265 (by decide))) (capEnd (by decide)))

private lemma row_5_3_3 : certified 55721523104247 54843601098240 [53] := branch (takeCase (fun _ => Or.inl (quick 652354179881633 (by decide))) (capEnd (by decide)))

private lemma row_5_3 : certified 11341649319 10506436992 [17, 53] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (capEnd (by decide)))))

private lemma row_5_4_1 : certified 2120888422653 2080403701920 [53] := branch (takeCase (fun _ => Or.inl (quick 5149909406947 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 36055103185101 35482440916080 [53] := branch (takeCase (fun _ => Or.inl (quick 218500571172371 (by decide))) (capEnd (by decide)))

private lemma row_5_4 : certified 124758142509 115577983440 [17, 53] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (capEnd (by decide))))

private lemma row_5_5_1 : certified 23329772649183 22884569898624 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_5_5 : certified 1372339567599 1271364994368 [17, 53] := branch (takeCase row_5_5_1 (capEnd (by decide)))

private lemma row_5 : certified 8521149 7176528 [11, 17, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (capEnd (by decide)))))))

private lemma row_6_1_1 : certified 11154184041 10850989392 [53] := branch (takeCase (fun _ => Or.inl (quick 102510047 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 500694248404919 (by decide))) (capEnd (by decide)))))

private lemma row_6_1_2 : certified 189621128697 185069652408 [53] := branch (takeCase (fun _ => Or.inl (quick 1544037991135 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_6_1_3 : certified 3223559187849 3146786923680 [53] := branch (takeCase (fun _ => Or.inl (quick 23694280865759 (by decide))) (capEnd (by decide)))

private lemma row_6_1_4 : certified 54800506193433 53495980535304 [53] := branch (takeCase (fun _ => Or.inl (quick 556668908210239 (by decide))) (capEnd (by decide)))

private lemma row_6_1 : certified 656128473 602832744 [17, 53] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (capEnd (by decide))))))

private lemma row_6_2_1 : certified 122696024451 120265132428 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_6_2_2 : certified 2085832415667 2051188647522 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 35459151066339 34876888404120 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_6_2 : certified 7217413203 6681396246 [17, 53] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (capEnd (by decide)))))

private lemma row_6_3_1 : certified 1349656268961 1323820705824 [53] := branch (takeCase (fun _ => Or.inl (quick 23145968318711 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 22944156572337 22578497593776 [53] := branch (takeCase (fun _ => Or.inl (quick 211148173518151 (by decide))) (capEnd (by decide)))

private lemma row_6_3 : certified 79391545233 73545594768 [17, 53] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (capEnd (by decide))))

private lemma row_6_4_1 : certified 14846218958571 14562932013180 [53] := branch (takeCase (fun _ => Or.inl (quick 85373191851901 (by decide))) (capEnd (by decide)))

private lemma row_6_4 : certified 873306997563 809051778510 [17, 53] := branch (takeCase row_6_4_1 (capEnd (by decide)))

private lemma row_6 : certified 59648043 50236062 [11, 17, 53] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (capEnd (by decide))))))

private lemma row_7_1_1 : certified 78079288287 75957004800 [53] := branch (takeCase (fun _ => Or.inl (quick 1339122702473 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_7_1_2 : certified 1327347900879 1295488915200 [53] := branch (takeCase (fun _ => Or.inl (quick 4707681157369 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 22564914314943 22027531392000 [53] := branch (takeCase (fun _ => Or.inl (quick 8203259274857 (by decide))) (capEnd (by decide)))

private lemma row_7_1 : certified 4592899311 4219833600 [17, 53] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (capEnd (by decide)))))

private lemma row_7_2_1 : certified 858872171157 841856803200 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 147 (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 14600826909669 14358335476800 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_7_2 : certified 50521892421 46769822400 [17, 53] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (capEnd (by decide))))

private lemma row_7_3_1 : certified 9447593882727 9266754585600 [53] := branch (takeCase (fun _ => Or.inl (quick 75863866452113 (by decide))) (capEnd (by decide)))

private lemma row_7_3 : certified 555740816631 514819699200 [17, 53] := branch (takeCase row_7_3_1 (capEnd (by decide)))

private lemma row_7_4_1 : certified 103923532709997 101940630192000 [53] := branch (takeCase (fun _ => Or.inl (quick 110992337619283 (by decide))) (capEnd (by decide)))

private lemma row_7_4 : certified 6113148982941 5663368344000 [17, 53] := branch (takeCase row_7_4_1 (capEnd (by decide)))

private lemma row_7 : certified 417536301 351652800 [11, 17, 53] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (capEnd (by decide))))))

private lemma row_8_1_1 : certified 546555018009 531699112656 [53] := branch (takeCase (fun _ => Or.inl (quick 6289936197935 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 9291435306153 9068423754744 [53] := branch (takeCase (fun _ => Or.inl (quick 150997227220543 (by decide))) (capEnd (by decide)))

private lemma row_8_1 : certified 32150295177 29538839592 [17, 53] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (capEnd (by decide))))

private lemma row_8_2_1 : certified 6012105198099 5892998498604 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_8_2_2 : certified 102205788367683 100508363281746 [53] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_8_2 : certified 353653246947 327388805478 [17, 53] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (capEnd (by decide))))

private lemma row_8_3_1 : certified 66133157179089 64867291744032 [53] := branch (takeCase (fun _ => Or.inl (quick 654806483623079 (by decide))) (capEnd (by decide)))

private lemma row_8_3 : certified 3890185716417 3603738430224 [17, 53] := branch (takeCase row_8_3_1 (capEnd (by decide)))

private lemma row_8 : certified 2922754107 2461569966 [11, 17, 53] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (capEnd (by decide)))))

private lemma row_9_1_1 : certified 3825885126063 3721893867648 [53] := branch (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide)))

private lemma row_9_1_2 : certified 65040047143071 63478967631552 [53] := branch (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide)))

private lemma row_9_1 : certified 225052066239 206771881536 [17, 53] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (capEnd (by decide))))

private lemma row_9_2_1 : certified 42084736386693 41250990366432 [53] := branch (takeCase (fun _ => Or.inl (quick 231 (by decide))) (capEnd (by decide)))

private lemma row_9_2 : certified 2475572728629 2291721687024 [17, 53] := branch (takeCase row_9_2_1 (capEnd (by decide)))

private lemma row_9 : certified 20459278749 17230990128 [11, 17, 53] := branch (takeCase row_9_1 (takeCase row_9_2 (capEnd (by decide))))

private lemma row_10_1_1 : certified 26781195882441 26053257152592 [53] := branch (takeCase (fun _ => Or.inl (quick 93221046821663 (by decide))) (capEnd (by decide)))

private lemma row_10_1 : certified 1575364463673 1447403175144 [17, 53] := branch (takeCase row_10_1_1 (capEnd (by decide)))

private lemma row_10 : certified 143214951243 120616931262 [11, 17, 53] := branch (takeCase row_10_1 (capEnd (by decide)))

private lemma row : above 507 366 7 2 [11, 17, 53] := (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (capEnd (by decide)))))))))))
private def start : Finset ℕ := {1,3,7,11,13,17,21,33}
private lemma initial : band start 27 := by
  intro i lo hi
  change i+27 ≤ 106 at hi
  have u : i ≤ 79 := by omega
  interval_cases i
  · exact ⟨{3,7,17},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{13,17},by decide,by decide⟩
  · exact ⟨{1,13,17},by decide,by decide⟩
  · exact ⟨{11,21},by decide,by decide⟩
  · exact ⟨{33},by decide,by decide⟩
  · exact ⟨{1,33},by decide,by decide⟩
  · exact ⟨{1,13,21},by decide,by decide⟩
  · exact ⟨{3,33},by decide,by decide⟩
  · exact ⟨{1,3,33},by decide,by decide⟩
  · exact ⟨{17,21},by decide,by decide⟩
  · exact ⟨{1,17,21},by decide,by decide⟩
  · exact ⟨{7,33},by decide,by decide⟩
  · exact ⟨{1,7,33},by decide,by decide⟩
  · exact ⟨{1,3,17,21},by decide,by decide⟩
  · exact ⟨{3,7,33},by decide,by decide⟩
  · exact ⟨{11,33},by decide,by decide⟩
  · exact ⟨{1,11,33},by decide,by decide⟩
  · exact ⟨{13,33},by decide,by decide⟩
  · exact ⟨{1,13,33},by decide,by decide⟩
  · exact ⟨{1,3,11,33},by decide,by decide⟩
  · exact ⟨{3,13,33},by decide,by decide⟩
  · exact ⟨{17,33},by decide,by decide⟩
  · exact ⟨{1,17,33},by decide,by decide⟩
  · exact ⟨{1,7,11,33},by decide,by decide⟩
  · exact ⟨{3,17,33},by decide,by decide⟩
  · exact ⟨{21,33},by decide,by decide⟩
  · exact ⟨{1,21,33},by decide,by decide⟩
  · exact ⟨{3,7,13,33},by decide,by decide⟩
  · exact ⟨{3,21,33},by decide,by decide⟩
  · exact ⟨{1,3,21,33},by decide,by decide⟩
  · exact ⟨{1,7,13,17,21},by decide,by decide⟩
  · exact ⟨{3,7,17,33},by decide,by decide⟩
  · exact ⟨{7,21,33},by decide,by decide⟩
  · exact ⟨{1,7,21,33},by decide,by decide⟩
  · exact ⟨{13,17,33},by decide,by decide⟩
  · exact ⟨{1,13,17,33},by decide,by decide⟩
  · exact ⟨{11,21,33},by decide,by decide⟩
  · exact ⟨{1,11,21,33},by decide,by decide⟩
  · exact ⟨{13,21,33},by decide,by decide⟩
  · exact ⟨{1,13,21,33},by decide,by decide⟩
  · exact ⟨{1,3,11,21,33},by decide,by decide⟩
  · exact ⟨{3,13,21,33},by decide,by decide⟩
  · exact ⟨{17,21,33},by decide,by decide⟩
  · exact ⟨{1,17,21,33},by decide,by decide⟩
  · exact ⟨{1,7,11,21,33},by decide,by decide⟩
  · exact ⟨{3,17,21,33},by decide,by decide⟩
  · exact ⟨{1,3,17,21,33},by decide,by decide⟩
  · exact ⟨{1,3,7,11,21,33},by decide,by decide⟩
  · exact ⟨{3,7,13,21,33},by decide,by decide⟩
  · exact ⟨{7,17,21,33},by decide,by decide⟩
  · exact ⟨{1,7,17,21,33},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 11, 13, 17, 21, 33, 39, 49, 51, 53, 77, 91, 119, 143, 147, 159, 169, 187, 221, 231, 273, 357, 371, 429, 507, 539, 561, 583, 637, 663, 689, 833, 901, 1001, 1113, 1183, 1309, 1547, 1617, 1749, 1859, 1911, 2067, 2431, 2499, 2597, 2703, 2873, 3003, 3549, 3927, 4081, 4641, 4823, 5577, 6307, 7007, 7293, 7579, 7791, 8281, 8619, 8957, 9163, 9911, 10829, 11713, 12243, 13013, 14469, 17017, 18921, 20111, 21021, 22737, 24843, 26871, 27489, 28567, 29733, 31603, 32487, 33761, 35139, 39039, 44149, 51051, 53053, 60333, 62699, 69377, 81991, 85701, 91091, 94809, 98527, 101283, 119119, 128843, 132447, 140777, 152269, 159159, 188097, 208131, 221221, 245973, 273273, 295581, 357357, 371371, 386529, 422331, 438893, 456807, 485639, 573937, 663663, 689689, 901901, 1065883, 1114113, 1316679, 1456917, 1548547, 1674959, 1721811, 2069067, 2705703, 3197649, 4645641, 4827823, 5024877, 6313307, 7461181, 11724713, 14483469, 18939921, 22383543, 35174139, 82072991]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 246218973 33 27 240449763 0 0 coinsK := by decide

set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 55 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (e f g h a b c : ℕ) (he : 2 ≤ e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 507*7^e*11^f*17^g*53^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 507*7^e*11^f*17^g*53^h
  let D := 366*geomSum 7 e*geomSum 11 f*geomSum 17 g*geomSum 53 h
  let m := p^a*(q^b*r^c)
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 246218973 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 507 (Nat.pow_le_pow_right (by decide : 0 < 7) he))
      (Nat.le_self_pow hf.ne' 11)) (Nat.le_self_pow hg.ne' 17)) (Nat.le_self_pow hh.ne' 53))
  have ml : 55^3 ≤ m := by
    change 55*(55*55) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 55 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 55 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 55^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 55) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 246218973*55^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 55 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 55) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd l d; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      ((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left 2)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sigV : sig (1*N*m) = 2*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (1*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (1*N) = 2*D := by
      have base : sig 507 = 732 := by decide
      rw [show 1*N = 507*7^e*11^f*17^g*53^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (507*7^e*11^f*17^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (507*7^e*11^f) (17^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (507*7^e) (11^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (507) (7^e) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 7),
        sigSum (by norm_num : Nat.Prime 11),
        sigSum (by norm_num : Nat.Prime 17),
        sigSum (by norm_num : Nat.Prime 53)]
      ring
    rw [sig_mul copV,sv]; unfold m; rw [sig_mul copP]
  have lim : 1*N*55^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  have cert : certified N D [] := row e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
  have safe : ∀ E : ℕ, 0 < E → E < 27 → 2*(1*N*m)+E = sig (1*N*m) → hits start E := by
    intro E pos lo ee
    rw [sigV] at ee
    have pm : 0 < m := by unfold m;positivity
    let V := sig (p^a)*sig (q^b*r^c)
    have eq : 2*(N*m)+E = 2*(D*V) := by unfold V;simpa only [one_mul,mul_assoc] using ee
    have n3 : 3 ∣ N*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
    have d3 : 3 ∣ D*V := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
    rcases show E=6 ∨ E=12 ∨ E=18 ∨ E=24 by omega with rfl|rfl|rfl|rfl
    · rcases cert lim with blocked|barr
      · exact False.elim (blocked m V pm top (by omega))
      exact False.elim (disallow P Q R hp hq hr ha hb hc sum top ee.symm barr)
    · exact ⟨{1,11},by decide,by decide⟩
    · exact ⟨{1,17},by decide,by decide⟩
    · exact ⟨{7,17},by decide,by decide⟩
  let M := 7^(e-2)*11^(f-1)*17^(g-1)*53^(h-1)*m
  have en : 1*N*m = 246218973*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_add,pow_succ,pow_succ,pow_succ]
    ring
  rw [em,en] at hw hd
  rw [en] at top safe
  have small : M < 3000000*3000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have chain : p*q*r ≤ M := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) (Nat.mul_le_mul
      (Nat.le_self_pow hb.ne' _) (Nat.le_self_pow hc.ne' _))).trans dm
  have pl : 0 < p := by omega
  have ql : 0 < q := by omega
  have pq : 55*55 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
    (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 7) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 11) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 17) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (82072991*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 246218973*M = 82072991*M*3 := by ring
  rw [rel,←mul_assoc] at safe
  refine concludeBand rel co bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) safe hw hd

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
  closes [(3, 1, true), (7, 2, false), (11, 1, false), (13, 2, true), (17, 1, false), (53, 1, false)] 55 3 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,hr,_,R,_,hc,_⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq3 : 2 = e3 := g3 rfl
  subst e0 e3
  intro n top hw hd
  have en : n = 507*7^e1*11^e2*17^e4*53^e5*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e1 e2 e4 e5 a b c he1 he2 he4 he5 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := caseJ
