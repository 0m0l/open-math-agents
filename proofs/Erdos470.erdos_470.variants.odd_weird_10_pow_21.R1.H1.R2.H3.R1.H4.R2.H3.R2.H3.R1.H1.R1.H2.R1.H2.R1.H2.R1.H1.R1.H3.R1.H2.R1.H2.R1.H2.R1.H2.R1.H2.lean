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
    61 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+3 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 61 n)
    (cap : 10^21 ≤ 1*(N*(61+2*n)^a)*(61+2*n)^2 ∨
      D*(61+2*n)^3 ≤ N*(60+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 61+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (60+2*n) (by omega)
      rw [show 60+2*n+1 = 61+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (60+2*n)^3*z) eq
      have pos : 0 < (60+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-30) (by omega)
  rw [show 61+2*(k-30)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 3) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+3 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 61 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 1*N*61^3 < 10^21 → (noGap N D 3 ∨ ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a)
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 1*N*xs.prod*61^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 1*(N*x^k)*xs.prod*61^3) :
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
private lemma z_2_1_1_1_1_61 : safe 274092819 270371520 1 61 48 :=
  scan_sound 274092819 270371520 1 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(5677641127,[(7,0),(11,0),(0,0),(13,0),(0,0),(0,0),(0,0),(7,0)]),(112189769,[(11,0),(67,0),(47,0),(29,0),(3070707,9130407),(7,0),(4030304,4190403)]),(3,[]),(7,[]),(959275103,[(17,0),(23,0),(2020202,2090502),(7,0),(43,0),(11,0)]),(3,[]),(21,[]),(5,[]),(3,[]),(2360306233,[(7,0),(2020202,2070302),(4040404,4070304),(11,0),(3030303,3130303)]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(371338291,[(67,0),(5040504,4070304),(13,0)]),(33,[]),(3,[]),(5424078049,[(11,0),(4040404,4070304),(7,0)]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8544643631,[(79,0),(2020202,2071302),(11,0)]),(3,[]),(33,[]),(7,[]),(3,[]),(4351516681,[(109,0),(97,0)]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(8359665613,[(2020202,2090302),(7,0)]),(6962140247,[(4030305,5070503),(7,0)]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_157 : safe 274092819 270371520 1 157 32 :=
  scan_sound 274092819 270371520 1 157 [(11376770501,[(29,0),(2020202,2070402)]),(3,[]),(7,[]),(6608827259,[(7,0)]),(3,[]),(21,[]),(13,[]),(3,[]),(4568118709,[(137,0)]),(5,[]),(3,[]),(6475258603,[(3030303,3130303)]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(185378287,[(83,0)]),(10673311889,[(167,0)]),(3,[]),(33,[]),(13912980263,[(4030309,8190503)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(11254320587,[(41,0)]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_61 : safe 274092819 270371520 2 61 48 :=
  scan_sound 274092819 270371520 2 61 [(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(162748420577,[]),(274968138113,[]),(3,[]),(7,[]),(147,[]),(3,[]),(126158068073,[]),(5,[]),(3,[]),(695875726817,[]),(7,[]),(3,[]),(5,[]),(435077371793,[]),(3,[]),(593879687417,[]),(352130016353,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1201718244113,[]),(3,[]),(919091311817,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_157 : safe 274092819 270371520 2 157 32 :=
  scan_sound 274092819 270371520 2 157 [(1660914195593,[]),(3,[]),(7,[]),(21,[]),(3,[]),(717116292833,[]),(13,[]),(3,[]),(312561295913,[]),(5,[]),(3,[]),(21,[]),(1711404341657,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(546303157433,[]),(1479776106977,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_3_61 : safe 274092819 270371520 3 61 48 :=
  scan_sound 274092819 270371520 3 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(1072952026327,[]),(39,[]),(3,[]),(7,[]),(23592986069183,[]),(3,[]),(273,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(92230956035659,[]),(429,[]),(3,[]),(22029514456321,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(163973439912239,[]),(3,[]),(33,[]),(7,[]),(3,[]),(37899800985529,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(51,[]),(39,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_3_157 : safe 274092819 270371520 3 157 32 :=
  scan_sound 274092819 270371520 3 157 [(51,[]),(3,[]),(7,[]),(170005073492771,[]),(3,[]),(21,[]),(13,[]),(3,[]),(3599308686061,[]),(5,[]),(3,[]),(384068645770483,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(51,[]),(415111838817041,[]),(3,[]),(33,[]),(709947659461463,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(226510974072467,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_4_61 : safe 274092819 270371520 4 61 32 :=
  scan_sound 274092819 270371520 4 61 [(183,[]),(3,[]),(5,[]),(12182844042497,[]),(3,[]),(33,[]),(2172254184010097,[]),(3,[]),(7,[]),(1396763583025937,[]),(3,[]),(201367766183297,[]),(5,[]),(3,[]),(4603286378466737,[]),(7,[]),(3,[]),(5,[]),(33,[]),(3,[]),(276669793968737,[]),(33,[]),(3,[]),(757403330610977,[]),(1162740304292417,[]),(3,[]),(33,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_5_61 : safe 274092819 270371520 5 61 1 :=
  scan_sound 274092819 270371520 5 61 [(16653,[])] (by decide)

private lemma row_2_1_1_1 : certified 274092819 270371520 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=80) (join z_2_1_1_1_1_61 z_2_1_1_1_1_157) (by decide)
  · exact block (n:=80) (join z_2_1_1_1_2_61 z_2_1_1_1_2_157) (by decide)
  · exact block (n:=80) (join z_2_1_1_1_3_61 z_2_1_1_1_3_157) (by decide)
  · exact block (n:=32) z_2_1_1_1_4_61 (by decide)
  · exact block (n:=1) z_2_1_1_1_5_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_61 : safe 16171476321 15956425872 1 61 48 :=
  scan_sound 16171476321 15956425872 1 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(7432006277,[]),(34041013963,[]),(3,[]),(7,[]),(414948454957,[]),(3,[]),(21,[]),(5,[]),(3,[]),(41427469307,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(85459274921,[]),(33,[]),(3,[]),(54939469523,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(268838920861,[]),(3,[]),(33,[]),(7,[]),(3,[]),(642108658571,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(95424737207,[]),(488175358357,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_157 : safe 16171476321 15956425872 1 157 34 :=
  scan_sound 16171476321 15956425872 1 157 [(726989965951,[]),(3,[]),(7,[]),(585499960321,[]),(3,[]),(21,[]),(13,[]),(3,[]),(659938367087,[]),(5,[]),(3,[]),(852293285777,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(4099346909,[]),(470678978659,[]),(3,[]),(33,[]),(361444017157,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(638237089777,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_2_61 : safe 16171476321 15956425872 2 61 48 :=
  scan_sound 16171476321 15956425872 2 61 [(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(23026126163011,[]),(8291978937331,[]),(3,[]),(7,[]),(147,[]),(3,[]),(31238657975803,[]),(5,[]),(3,[]),(42216745954291,[]),(7,[]),(3,[]),(5,[]),(48529051947283,[]),(3,[]),(5712229551595,[]),(50958829211779,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(46372286153203,[]),(3,[]),(85757487805675,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_2_157 : safe 16171476321 15956425872 2 157 34 :=
  scan_sound 16171476321 15956425872 2 157 [(35728019038171,[]),(3,[]),(7,[]),(21,[]),(3,[]),(45374177786419,[]),(13,[]),(3,[]),(85641767860315,[]),(5,[]),(3,[]),(21,[]),(113664297103099,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(137368435361083,[]),(33596133218179,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(102293649063283,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_3_61 : safe 16171476321 15956425872 3 61 42 :=
  scan_sound 16171476321 15956425872 3 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(971162029919765,[]),(39,[]),(3,[]),(7,[]),(2302290516719437,[]),(3,[]),(273,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(6304182374494001,[]),(429,[]),(3,[]),(2967246242699699,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(9108963989462941,[]),(3,[]),(33,[]),(7,[]),(3,[]),(3455814034973531,[]),(21,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_4_61 : safe 16171476321 15956425872 4 61 1 :=
  scan_sound 16171476321 15956425872 4 61 [(183,[])] (by decide)

private lemma row_2_1_1_2 : certified 16171476321 15956425872 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=82) (join z_2_1_1_2_1_61 z_2_1_1_2_1_157) (by decide)
  · exact block (n:=82) (join z_2_1_1_2_2_61 z_2_1_1_2_2_157) (by decide)
  · exact block (n:=42) z_2_1_1_2_3_61 (by decide)
  · exact block (n:=1) z_2_1_1_2_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1 : certified 4645641 4506192 [59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase (fun _ => Or.inl (quick 175196728697 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_61 : safe 4659577923 4611336480 1 61 48 :=
  scan_sound 4659577923 4611336480 1 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(16153363511,[]),(21648690937,[]),(3,[]),(7,[]),(104175970159,[]),(3,[]),(21,[]),(5,[]),(3,[]),(11642884649,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(114150433283,[]),(33,[]),(3,[]),(146775604817,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(93656512063,[]),(3,[]),(33,[]),(7,[]),(3,[]),(114465849593,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(105680403389,[]),(155483803111,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_157 : safe 4659577923 4611336480 1 157 48 :=
  scan_sound 4659577923 4611336480 1 157 [(8812764853,[]),(3,[]),(7,[]),(14203030987,[]),(3,[]),(21,[]),(13,[]),(3,[]),(120340174757,[]),(5,[]),(3,[]),(183544348859,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(152408550911,[]),(240204693697,[]),(3,[]),(33,[]),(86465510839,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(269585666971,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(37555185803,[]),(120043305709,[]),(3,[]),(39,[]),(5,[]),(3,[]),(349317627599,[]),(33,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_253 : safe 4659577923 4611336480 1 253 18 :=
  scan_sound 4659577923 4611336480 1 253 [(11,[]),(3,[]),(394183335233,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(234247505669,[]),(51,[]),(3,[]),(5,[]),(273861958333,[]),(3,[]),(182955361001,[]),(327139464787,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_2_61 : safe 4659577923 4611336480 2 61 48 :=
  scan_sound 4659577923 4611336480 2 61 [(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(4096566470161,[]),(7660800323569,[]),(3,[]),(7,[]),(147,[]),(3,[]),(8287957070809,[]),(5,[]),(3,[]),(2416868365681,[]),(7,[]),(3,[]),(5,[]),(6342446951809,[]),(3,[]),(8058056392681,[]),(11407895173489,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(7808177933569,[]),(3,[]),(24832360810201,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_2_157 : safe 4659577923 4611336480 2 157 48 :=
  scan_sound 4659577923 4611336480 2 157 [(13957592604889,[]),(3,[]),(7,[]),(21,[]),(3,[]),(38706695809969,[]),(13,[]),(3,[]),(32964465706009,[]),(5,[]),(3,[]),(21,[]),(36203486820841,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(15656404932649,[]),(56893234738321,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(16856020664449,[]),(3,[]),(10773256400089,[]),(62983151267881,[]),(3,[]),(21,[]),(5,[]),(3,[]),(20681607794881,[]),(3713746214401,[]),(3,[]),(5,[]),(13,[]),(3,[]),(96400730603881,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_2_253 : safe 4659577923 4611336480 2 253 18 :=
  scan_sound 4659577923 4611336480 2 253 [(11,[]),(3,[]),(44807186959969,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(28577108865601,[]),(3,[]),(5,[]),(21,[]),(3,[]),(42252336118321,[]),(58267803976969,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_3_61 : safe 4659577923 4611336480 3 61 48 :=
  scan_sound 4659577923 4611336480 3 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(160868813536871,[]),(39,[]),(3,[]),(7,[]),(42862319080399,[]),(3,[]),(273,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(1369013893481627,[]),(429,[]),(3,[]),(1656308492515313,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(3107218417640767,[]),(3,[]),(33,[]),(7,[]),(3,[]),(9095405287337,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(51,[]),(39,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_3_157 : safe 4659577923 4611336480 3 157 14 :=
  scan_sound 4659577923 4611336480 3 157 [(51,[]),(3,[]),(7,[]),(5963578141150963,[]),(3,[]),(21,[]),(13,[]),(3,[]),(241021369855133,[]),(5,[]),(3,[]),(2268241075311299,[]),(273,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_4_61 : safe 4659577923 4611336480 4 61 9 :=
  scan_sound 4659577923 4611336480 4 61 [(183,[]),(3,[]),(5,[]),(22298794320673681,[]),(3,[]),(33,[]),(15358007406106081,[]),(3,[]),(7,[])] (by decide)

private lemma row_2_1_2_1 : certified 4659577923 4611336480 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=114) (join z_2_1_2_1_1_61 (join z_2_1_2_1_1_157 z_2_1_2_1_1_253)) (by decide)
  · exact block (n:=114) (join z_2_1_2_1_2_61 (join z_2_1_2_1_2_157 z_2_1_2_1_2_253)) (by decide)
  · exact block (n:=62) (join z_2_1_2_1_3_61 z_2_1_2_1_3_157) (by decide)
  · exact block (n:=9) z_2_1_2_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2 : certified 78975897 76855608 [59] := branch (takeCase row_2_1_2_1 (takeCase (fun _ => Or.inl (quick 50559235643 (by decide))) (takeCase (fun _ => Or.inl (quick 469741711081 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide))))))

private lemma row_2_1_3 : certified 1342590249 1306795680 [59] := branch (takeCase (fun _ => Or.inl (quick 6243453233 (by decide))) (takeCase (fun _ => Or.inl (quick 289372797187 (by decide))) (takeCase (fun _ => Or.inl (quick 42648527042393 (by decide))) (capEnd (by decide)))))

private lemma row_2_1_4 : certified 22824034233 22215776904 [59] := branch (takeCase (fun _ => Or.inl (quick 39923381089 (by decide))) (takeCase (fun _ => Or.inl (quick 11331726991427 (by decide))) (capEnd (by decide))))

private lemma row_2_1_5 : certified 388008581961 377668457712 [59] := branch (takeCase (fun _ => Or.inl (quick 273 (by decide))) (takeCase (fun _ => Or.inl (quick 273 (by decide))) (capEnd (by decide))))

private lemma row_2_1_6 : certified 6596145893337 6420364031448 [59] := branch (takeCase (fun _ => Or.inl (quick 128146768516801 (by decide))) (capEnd (by decide)))

private lemma row_2_1 : certified 273273 250344 [17, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (capEnd (by decide))))))))

private lemma row_2_2_1 : certified 51102051 49943628 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 231 (by decide))) (capEnd (by decide))))))

private lemma row_2_2_2 : certified 868734867 851816322 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_2_2_3 : certified 14768492739 14483652120 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_2_2_4 : certified 251064376563 246224860686 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_2_2_5 : certified 4268094401571 4185825406308 [59] := branch (takeCase (fun _ => Or.inl (quick 1911 (by decide))) (capEnd (by decide)))

private lemma row_2_2_6 : certified 72557604826707 71159034681882 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_2_2 : certified 3006003 2774646 [17, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_61 : safe 33165231099 32985325440 1 61 48 :=
  scan_sound 33165231099 32985325440 1 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(411690913567,[]),(306727361489,[]),(3,[]),(7,[]),(137294094743,[]),(3,[]),(21,[]),(5,[]),(3,[]),(931058359873,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(262080216331,[]),(33,[]),(3,[]),(342741845929,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(786319934951,[]),(3,[]),(33,[]),(7,[]),(3,[]),(537914405521,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(832858059253,[]),(1186194527567,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_157 : safe 33165231099 32985325440 1 157 48 :=
  scan_sound 33165231099 32985325440 1 157 [(189680320301,[]),(3,[]),(7,[]),(63573304979,[]),(3,[]),(21,[]),(13,[]),(3,[]),(866799687709,[]),(5,[]),(3,[]),(921774605443,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1889688416167,[]),(1771321084889,[]),(3,[]),(33,[]),(1391597279903,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(939141713507,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(2257846005331,[]),(1843551273893,[]),(3,[]),(39,[]),(5,[]),(3,[]),(1576416082423,[]),(363,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_253 : safe 33165231099 32985325440 1 253 48 :=
  scan_sound 33165231099 32985325440 1 253 [(11,[]),(3,[]),(1324309900441,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(289652026813,[]),(51,[]),(3,[]),(5,[]),(2004144706421,[]),(3,[]),(620282975617,[]),(2025215834459,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(231,[]),(3,[]),(39,[]),(538811598689,[]),(3,[]),(2684001706381,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1629085095467,[]),(3,[]),(5,[]),(507,[]),(3,[]),(11,[]),(7,[]),(3,[]),(299829316891,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_349 : safe 33165231099 32985325440 1 349 48 :=
  scan_sound 33165231099 32985325440 1 349 [(21,[]),(3,[]),(177,[]),(5,[]),(3,[]),(1534612707583,[]),(19,[]),(3,[]),(5,[]),(721736293751,[]),(3,[]),(7,[]),(561,[]),(3,[]),(13,[]),(1544144328443,[]),(3,[]),(2314842385639,[]),(5,[]),(3,[]),(39,[]),(17,[]),(3,[]),(5,[]),(4123427676221,[]),(3,[]),(2559542251657,[]),(13,[]),(3,[]),(11,[]),(3248166341633,[]),(3,[]),(7,[]),(5,[]),(3,[]),(21,[]),(4589647126757,[]),(3,[]),(5,[]),(7,[]),(3,[]),(359865560887,[]),(21,[]),(3,[]),(19,[]),(33,[]),(3,[]),(423385139899,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_445 : safe 33165231099 32985325440 1 445 48 :=
  scan_sound 33165231099 32985325440 1 445 [(5,[]),(3,[]),(2366432872153,[]),(11,[]),(3,[]),(5,[]),(3353543210321,[]),(3,[]),(231,[]),(4271384964119,[]),(3,[]),(39,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2251964862343,[]),(13,[]),(3,[]),(5,[]),(3007341881471,[]),(3,[]),(1387275003787,[]),(17,[]),(3,[]),(7,[]),(4459441044803,[]),(3,[]),(21,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1058958944017,[]),(1323417084779,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_1_541 : safe 33165231099 32985325440 1 541 6 :=
  scan_sound 33165231099 32985325440 1 541 [(3177534726317,[]),(3,[]),(5,[]),(5333259980051,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_2_61 : safe 33165231099 32985325440 2 61 48 :=
  scan_sound 33165231099 32985325440 2 61 [(145119,[]),(3,[]),(5,[]),(147,[]),(3,[]),(11430025895657,[]),(29186424593993,[]),(3,[]),(7,[]),(147,[]),(3,[]),(38055030402353,[]),(5,[]),(3,[]),(63564041452457,[]),(7,[]),(3,[]),(5,[]),(19958001494873,[]),(3,[]),(27024827077697,[]),(80083280911913,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(69477096201113,[]),(3,[]),(53396277096977,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_2_157 : safe 33165231099 32985325440 2 157 48 :=
  scan_sound 33165231099 32985325440 2 157 [(238716498591953,[]),(3,[]),(7,[]),(21,[]),(3,[]),(177676968974633,[]),(13,[]),(3,[]),(135742166810033,[]),(5,[]),(3,[]),(21,[]),(38978541042977,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(257911489983233,[]),(304493813814377,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(105975203795033,[]),(3,[]),(410106277530833,[]),(304874896814657,[]),(3,[]),(21,[]),(5,[]),(3,[]),(70502032932857,[]),(19174606417337,[]),(3,[]),(5,[]),(13,[]),(3,[]),(264140119962497,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_2_253 : safe 33165231099 32985325440 2 253 48 :=
  scan_sound 33165231099 32985325440 2 253 [(11,[]),(3,[]),(385437397247513,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(45476103501497,[]),(3,[]),(5,[]),(21,[]),(3,[]),(280766489199017,[]),(303797302453313,[]),(3,[]),(7,[]),(17,[]),(3,[]),(227620696748993,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(806994559369073,[]),(3,[]),(779470573197257,[]),(230881435451753,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(21,[]),(3,[]),(5,[]),(761161240106873,[]),(3,[]),(11,[]),(7,[]),(3,[]),(273,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_2_349 : safe 33165231099 32985325440 2 349 34 :=
  scan_sound 33165231099 32985325440 2 349 [(998354567002577,[]),(3,[]),(691583333507033,[]),(5,[]),(3,[]),(21,[]),(19,[]),(3,[]),(5,[]),(39,[]),(3,[]),(7,[]),(1911,[]),(3,[]),(13,[]),(111396910790657,[]),(3,[]),(1096830985057433,[]),(5,[]),(3,[]),(21,[]),(17,[]),(3,[]),(5,[]),(227719138479473,[]),(3,[]),(21,[]),(13,[]),(3,[]),(11,[]),(130552219520297,[]),(3,[]),(7,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_3_1_1_3_61 : safe 33165231099 32985325440 3 61 32 :=
  scan_sound 33165231099 32985325440 3 61 [(11163,[]),(3,[]),(5,[]),(51,[]),(3,[]),(2839908691490767,[]),(39,[]),(3,[]),(7,[]),(2158538859621623,[]),(3,[]),(273,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(8879691452894179,[]),(429,[]),(3,[]),(2056017742067401,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[])] (by decide)

private lemma row_2_3_1_1 : certified 33165231099 32985325440 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=246) (join (join z_2_3_1_1_1_61 (join z_2_3_1_1_1_157 z_2_3_1_1_1_253)) (join z_2_3_1_1_1_349 (join z_2_3_1_1_1_445 z_2_3_1_1_1_541))) (by decide)
  · exact block (n:=178) (join (join z_2_3_1_1_2_61 z_2_3_1_1_2_157) (join z_2_3_1_1_2_253 z_2_3_1_1_2_349)) (by decide)
  · exact block (n:=32) z_2_3_1_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_3_1 : certified 562122561 549755424 [59] := branch (takeCase row_2_3_1_1 (takeCase (fun _ => Or.inl (quick 613342538203 (by decide))) (takeCase (fun _ => Or.inl (quick 22295011284737 (by decide))) (capEnd (by decide)))))

private lemma row_2_3_2 : certified 9556083537 9376384176 [59] := branch (takeCase (fun _ => Or.inl (quick 100511029321 (by decide))) (takeCase (fun _ => Or.inl (quick 7907637628715 (by decide))) (takeCase (fun _ => Or.inl (quick 573709273058161 (by decide))) (capEnd (by decide)))))

private lemma row_2_3_3 : certified 162453420129 159429072960 [59] := branch (takeCase (fun _ => Or.inl (quick 2849082180473 (by decide))) (takeCase (fun _ => Or.inl (quick 67462467701467 (by decide))) (capEnd (by decide))))

private lemma row_2_3_4 : certified 2761708142193 2710324782288 [59] := branch (takeCase (fun _ => Or.inl (quick 13226979268969 (by decide))) (capEnd (by decide)))

private lemma row_2_3_5 : certified 46949038417281 46075551840864 [59] := branch (takeCase (fun _ => Or.inl (quick 273 (by decide))) (capEnd (by decide)))

private lemma row_2_3 : certified 33066033 30541968 [17, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (capEnd (by decide)))))))

private lemma row_2_4_1 : certified 6183348171 6047685180 [59] := branch (takeCase (fun _ => Or.inl (quick 105859514827 (by decide))) (takeCase (fun _ => Or.inl (quick 4387766860793 (by decide))) (takeCase (fun _ => Or.inl (quick 129821680123267 (by decide))) (capEnd (by decide)))))

private lemma row_2_4_2 : certified 105116918907 103146630570 [59] := branch (takeCase (fun _ => Or.inl (quick 42196922531 (by decide))) (takeCase (fun _ => Or.inl (quick 54868312422739 (by decide))) (capEnd (by decide))))

private lemma row_2_4_3 : certified 1786987621419 1753828702200 [59] := branch (takeCase (fun _ => Or.inl (quick 12027098568043 (by decide))) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30378789564123 29815423919910 [59] := branch (takeCase (fun _ => Or.inl (quick 165380410008179 (by decide))) (capEnd (by decide)))

private lemma row_2_4 : certified 363726363 335982510 [17, 59] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (capEnd (by decide))))))

private lemma row_2_5_1 : certified 68016829881 66524912496 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_2_5_2 : certified 1156286107977 1134619340904 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_2_5_3 : certified 19656863835609 19292224623840 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_2_5 : certified 4000989993 3695828472 [17, 59] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (capEnd (by decide)))))

private lemma row_2_6_1 : certified 748185128691 731774412972 [59] := branch (takeCase (fun _ => Or.inl (quick 2084274508867 (by decide))) (takeCase (fun _ => Or.inl (quick 40898932888937 (by decide))) (capEnd (by decide))))

private lemma row_2_6_2 : certified 12719147187747 12480819154578 [59] := branch (takeCase (fun _ => Or.inl (quick 17771281401611 (by decide))) (capEnd (by decide)))

private lemma row_2_6 : certified 44010889923 40654134054 [17, 59] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (capEnd (by decide))))

private lemma row_2_7_1 : certified 8230036415601 8049518918208 [59] := branch (takeCase (fun _ => Or.inl (quick 134943041067497 (by decide))) (capEnd (by decide)))

private lemma row_2_7 : certified 484119789153 447195495456 [17, 59] := branch (takeCase row_2_7_1 (capEnd (by decide)))

private lemma row_2 : certified 24843 20862 [11, 17, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_61 : safe 1918649733 1897344000 1 61 48 :=
  scan_sound 1918649733 1897344000 1 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(34605498721,[]),(2606805167,[]),(3,[]),(7,[]),(2088593129,[]),(3,[]),(21,[]),(5,[]),(3,[]),(36176659519,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(16153367413,[]),(33,[]),(3,[]),(16739662807,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(5123771033,[]),(3,[]),(33,[]),(7,[]),(3,[]),(36686088943,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(32432651659,[]),(34331829041,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_157 : safe 1918649733 1897344000 1 157 48 :=
  scan_sound 1918649733 1897344000 1 157 [(96876890963,[(2020202,2070502)]),(3,[]),(7,[]),(31245605357,[]),(3,[]),(21,[]),(13,[]),(3,[]),(76584295267,[]),(5,[]),(3,[]),(100982828029,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(59353719001,[]),(7834782887,[]),(3,[]),(33,[]),(118674224609,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(63715057181,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(20720025133,[]),(88517557979,[]),(3,[]),(39,[]),(5,[]),(3,[]),(5136031369,[]),(33,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_253 : safe 1918649733 1897344000 1 253 9 :=
  scan_sound 1918649733 1897344000 1 253 [(11,[]),(3,[]),(143658937063,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(51115174339,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_2_61 : safe 1918649733 1897344000 2 61 48 :=
  scan_sound 1918649733 1897344000 2 61 [(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(1851448912151,[]),(3168383597879,[]),(3,[]),(7,[]),(147,[]),(3,[]),(1074861936719,[]),(5,[]),(3,[]),(2730393142871,[]),(7,[]),(3,[]),(5,[]),(4142188895399,[]),(3,[]),(5919087148991,[]),(2310389290199,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2158246735079,[]),(3,[]),(541433381231,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_2_157 : safe 1918649733 1897344000 2 157 48 :=
  scan_sound 1918649733 1897344000 2 157 [(7538325674159,[]),(3,[]),(7,[]),(21,[]),(3,[]),(292565829719,[]),(13,[]),(3,[]),(4559515379279,[]),(5,[]),(3,[]),(21,[]),(11301777553631,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(10730153327999,[]),(9587989997591,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(25162278909479,[]),(3,[]),(2667514549679,[]),(19085830594751,[]),(3,[]),(21,[]),(5,[]),(3,[]),(130938225671,[]),(28979397498311,[]),(3,[]),(5,[]),(13,[]),(3,[]),(9939956232191,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_2_253 : safe 1918649733 1897344000 2 253 9 :=
  scan_sound 1918649733 1897344000 2 253 [(11,[]),(3,[]),(18533322998759,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_3_61 : safe 1918649733 1897344000 3 61 48 :=
  scan_sound 1918649733 1897344000 3 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(129955775202481,[]),(39,[]),(3,[]),(7,[]),(292006647282569,[]),(3,[]),(273,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(435501857134237,[]),(429,[]),(3,[]),(875186379320503,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(213228854829977,[]),(3,[]),(33,[]),(7,[]),(3,[]),(1635427989981247,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(51,[]),(39,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_3_157 : safe 1918649733 1897344000 3 157 32 :=
  scan_sound 1918649733 1897344000 3 157 [(51,[]),(3,[]),(7,[]),(1950449368750853,[]),(3,[]),(21,[]),(13,[]),(3,[]),(402813103894123,[]),(5,[]),(3,[]),(2369842140569269,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(51,[]),(2925586294413863,[]),(3,[]),(33,[]),(3030038145948209,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2658922945149461,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_4_61 : safe 1918649733 1897344000 4 61 15 :=
  scan_sound 1918649733 1897344000 4 61 [(183,[]),(3,[]),(5,[]),(6747793045023671,[]),(3,[]),(33,[]),(7028459980802951,[]),(3,[]),(7,[]),(21781045507974311,[]),(3,[]),(17118054463652471,[]),(5,[]),(3,[]),(38940795500138951,[])] (by decide)

private lemma row_3_1_1_1 : certified 1918649733 1897344000 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=105) (join z_3_1_1_1_1_61 (join z_3_1_1_1_1_157 z_3_1_1_1_1_253)) (by decide)
  · exact block (n:=105) (join z_3_1_1_1_2_61 (join z_3_1_1_1_2_157 z_3_1_1_1_2_253)) (by decide)
  · exact block (n:=80) (join z_3_1_1_1_3_61 z_3_1_1_1_3_157) (by decide)
  · exact block (n:=15) z_3_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1 : certified 32519487 31622400 [59] := branch (takeCase row_3_1_1_1 (takeCase (fun _ => Or.inl (quick 16301678149 (by decide))) (takeCase (fun _ => Or.inl (quick 1206342486911 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_61 : safe 32617045461 32360256000 1 61 48 :=
  scan_sound 32617045461 32360256000 1 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(79417490513,[]),(11930101951,[]),(3,[]),(7,[]),(359750152537,[]),(3,[]),(21,[]),(5,[]),(3,[]),(377504528207,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(1079757674789,[]),(33,[]),(3,[]),(439940800871,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(583906224649,[]),(3,[]),(33,[]),(7,[]),(3,[]),(773397338879,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1367871473627,[]),(1292891357473,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_157 : safe 32617045461 32360256000 1 157 48 :=
  scan_sound 32617045461 32360256000 1 157 [(1336096411939,[]),(3,[]),(7,[]),(1731885013021,[]),(3,[]),(21,[]),(13,[]),(3,[]),(737785011251,[]),(5,[]),(3,[]),(426332072237,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1805100129353,[]),(1371355981111,[]),(3,[]),(33,[]),(986241824977,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2009236418893,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(2250427129949,[]),(337014764587,[]),(3,[]),(39,[]),(5,[]),(3,[]),(790490091257,[]),(33,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_253 : safe 32617045461 32360256000 1 253 48 :=
  scan_sound 32617045461 32360256000 1 253 [(11,[]),(3,[]),(887230821239,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(886387819667,[]),(51,[]),(3,[]),(5,[]),(2822575147099,[]),(3,[]),(740974535183,[]),(2682384602581,[]),(3,[]),(7,[]),(17,[]),(3,[]),(147,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(70917,[]),(3,[]),(39,[]),(3250594183471,[]),(3,[]),(2931639713219,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2920659350533,[]),(3,[]),(5,[]),(507,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1866099941909,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_1_349 : safe 32617045461 32360256000 1 349 16 :=
  scan_sound 32617045461 32360256000 1 349 [(21,[]),(3,[]),(177,[]),(5,[]),(3,[]),(3208825488497,[]),(19,[]),(3,[]),(5,[]),(2952182293369,[]),(3,[]),(7,[]),(561,[]),(3,[]),(13,[]),(236077251637,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_2_61 : safe 32617045461 32360256000 2 61 48 :=
  scan_sound 32617045461 32360256000 2 61 [(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(14058231451303,[]),(17662804889287,[]),(3,[]),(7,[]),(147,[]),(3,[]),(72800391667807,[]),(5,[]),(3,[]),(17843832639463,[]),(7,[]),(3,[]),(5,[]),(82652785857847,[]),(3,[]),(65530593519823,[]),(6623476230247,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(67126053824887,[]),(3,[]),(117800352796543,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_2_157 : safe 32617045461 32360256000 2 157 48 :=
  scan_sound 32617045461 32360256000 2 157 [(56944834728127,[]),(3,[]),(7,[]),(21,[]),(3,[]),(202572324856807,[]),(13,[]),(3,[]),(34861186107487,[]),(5,[]),(3,[]),(21,[]),(97689309173743,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(140185418837647,[]),(132018105395623,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(10875341308087,[]),(3,[]),(24867579850687,[]),(152658129585103,[]),(3,[]),(21,[]),(5,[]),(3,[]),(77424159347863,[]),(464952759517783,[]),(3,[]),(5,[]),(13,[]),(3,[]),(274992826801423,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_2_253 : safe 32617045461 32360256000 2 253 48 :=
  scan_sound 32617045461 32360256000 2 253 [(11,[]),(3,[]),(580378851511927,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(663751266966103,[]),(3,[]),(5,[]),(21,[]),(3,[]),(456929643575143,[]),(388239814816207,[]),(3,[]),(7,[]),(17,[]),(3,[]),(426948741416527,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(921,[]),(3,[]),(955605247621063,[]),(464352695686567,[]),(3,[]),(21,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(21,[]),(3,[]),(5,[]),(981147623999767,[]),(3,[]),(11,[]),(7,[]),(3,[]),(273,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_2_349 : safe 32617045461 32360256000 2 349 16 :=
  scan_sound 32617045461 32360256000 2 349 [(617789400809023,[]),(3,[]),(534563117736247,[]),(5,[]),(3,[]),(21,[]),(19,[]),(3,[]),(5,[]),(39,[]),(3,[]),(7,[]),(1911,[]),(3,[]),(13,[]),(44245061951503,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_2_1_3_61 : safe 32617045461 32360256000 3 61 33 :=
  scan_sound 32617045461 32360256000 3 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(2699744340613793,[]),(39,[]),(3,[]),(7,[]),(490905711524857,[]),(3,[]),(273,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(9875801901619661,[]),(429,[]),(3,[]),(2278023416383559,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[])] (by decide)

private lemma row_3_1_2_1 : certified 32617045461 32360256000 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=160) (join (join z_3_1_2_1_1_61 z_3_1_2_1_1_157) (join z_3_1_2_1_1_253 z_3_1_2_1_1_349)) (by decide)
  · exact block (n:=160) (join (join z_3_1_2_1_2_61 z_3_1_2_1_2_157) (join z_3_1_2_1_2_253 z_3_1_2_1_2_349)) (by decide)
  · exact block (n:=33) z_3_1_2_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_2 : certified 552831279 539337600 [59] := branch (takeCase row_3_1_2_1 (takeCase (fun _ => Or.inl (quick 263453502197 (by decide))) (takeCase (fun _ => Or.inl (quick 12139792893583 (by decide))) (capEnd (by decide)))))

private lemma row_3_1_3 : certified 9398131743 9170496000 [59] := branch (takeCase (fun _ => Or.inl (quick 74910925319 (by decide))) (takeCase (fun _ => Or.inl (quick 1046447167141 (by decide))) (takeCase (fun _ => Or.inl (quick 238053399664799 (by decide))) (capEnd (by decide)))))

private lemma row_3_1_4 : certified 159768239631 155900188800 [59] := branch (takeCase (fun _ => Or.inl (quick 1357580691607 (by decide))) (takeCase (fun _ => Or.inl (quick 141338163465173 (by decide))) (capEnd (by decide))))

private lemma row_3_1_5 : certified 2716060073727 2650304966400 [59] := branch (takeCase (fun _ => Or.inl (quick 273 (by decide))) (capEnd (by decide)))

private lemma row_3_1_6 : certified 46173021253359 45055186185600 [59] := branch (takeCase (fun _ => Or.inl (quick 172137959764663 (by decide))) (capEnd (by decide)))

private lemma row_3_1 : certified 1912911 1756800 [17, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (capEnd (by decide))))))))

private lemma row_3_2_1 : certified 357714357 350481600 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 231 (by decide))) (capEnd (by decide))))))

private lemma row_3_2_2 : certified 6081144069 5977658400 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_3_2_3 : certified 103379449173 101639664000 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_3_2_4 : certified 1757450635941 1727893759200 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_3_2_5 : certified 29876660810997 29374213377600 [59] := branch (takeCase (fun _ => Or.inl (quick 1911 (by decide))) (capEnd (by decide)))

private lemma row_3_2 : certified 21042021 19471200 [17, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (capEnd (by decide)))))))

private lemma row_3_3_1 : certified 3934857927 3857932800 [59] := branch (takeCase (fun _ => Or.inl (quick 28334136671 (by decide))) (takeCase (fun _ => Or.inl (quick 4063929697069 (by decide))) (takeCase (fun _ => Or.inl (quick 47802821143991 (by decide))) (capEnd (by decide)))))

private lemma row_3_3_2 : certified 66892584759 65799187200 [59] := branch (takeCase (fun _ => Or.inl (quick 426543626863 (by decide))) (takeCase (fun _ => Or.inl (quick 41459973995357 (by decide))) (capEnd (by decide))))

private lemma row_3_3_3 : certified 1137173940903 1118800512000 [59] := branch (takeCase (fun _ => Or.inl (quick 5601442688639 (by decide))) (takeCase (fun _ => Or.inl (quick 230359255252621 (by decide))) (capEnd (by decide))))

private lemma row_3_3_4 : certified 19331956995351 19019823033600 [59] := branch (takeCase (fun _ => Or.inl (quick 293979707911567 (by decide))) (capEnd (by decide)))

private lemma row_3_3 : certified 231462231 214329600 [17, 59] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (capEnd (by decide))))))

private lemma row_3_4_1 : certified 43283437197 42439896000 [59] := branch (takeCase (fun _ => Or.inl (quick 397688136061 (by decide))) (takeCase (fun _ => Or.inl (quick 18195233080679 (by decide))) (capEnd (by decide))))

private lemma row_3_4_2 : certified 735818432349 723836004000 [59] := branch (takeCase (fun _ => Or.inl (quick 11851087311533 (by decide))) (takeCase (fun _ => Or.inl (quick 551277254129687 (by decide))) (capEnd (by decide))))

private lemma row_3_4_3 : certified 12508913349933 12307569840000 [59] := branch (takeCase (fun _ => Or.inl (quick 208397419037149 (by decide))) (capEnd (by decide)))

private lemma row_3_4 : certified 2546084541 2357772000 [17, 59] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (capEnd (by decide)))))

private lemma row_3_5_1 : certified 476117809167 466841491200 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_3_5_2 : certified 8094002755839 7962240988800 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_3_5 : certified 28006929951 25935638400 [17, 59] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (capEnd (by decide))))

private lemma row_3_6_1 : certified 5237295900837 5135259038400 [59] := branch (takeCase (fun _ => Or.inl (quick 60306923407141 (by decide))) (capEnd (by decide)))

private lemma row_3_6 : certified 308076229461 285292168800 [17, 59] := branch (takeCase row_3_6_1 (capEnd (by decide)))

private lemma row_3_7_1 : certified 57610254909207 56487852057600 [59] := branch (takeCase (fun _ => Or.inl (quick 398149670738831 (by decide))) (capEnd (by decide)))

private lemma row_3_7 : certified 3388838524071 3138214003200 [17, 59] := branch (takeCase row_3_7_1 (capEnd (by decide)))

private lemma row_3 : certified 173901 146400 [11, 17, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_1_61 : safe 13430548131 13286151360 1 61 48 :=
  scan_sound 13430548131 13286151360 1 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(74288855383,[]),(204993723161,[]),(3,[]),(7,[]),(327779944847,[]),(3,[]),(21,[]),(5,[]),(3,[]),(338721169417,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(451604104099,[]),(33,[]),(3,[]),(281595036721,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(409777649759,[]),(3,[]),(33,[]),(7,[]),(3,[]),(123065932249,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(132771718237,[]),(225218711303,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_1_157 : safe 13430548131 13286151360 1 157 48 :=
  scan_sound 13430548131 13286151360 1 157 [(305411636309,[]),(3,[]),(7,[]),(448169297771,[]),(3,[]),(21,[]),(13,[]),(3,[]),(360415115461,[]),(5,[]),(3,[]),(172867894747,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(726564175903,[]),(226965532001,[]),(3,[]),(33,[]),(88284560087,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(850208298683,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(218021235499,[]),(1007716461197,[]),(3,[]),(39,[]),(5,[]),(3,[]),(450783715567,[]),(33,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_1_253 : safe 13430548131 13286151360 1 253 13 :=
  scan_sound 13430548131 13286151360 1 253 [(11,[]),(3,[]),(367204045729,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(983323026277,[]),(51,[]),(3,[]),(5,[]),(319171070429,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_2_61 : safe 13430548131 13286151360 2 61 48 :=
  scan_sound 13430548131 13286151360 2 61 [(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(20902470334193,[]),(6421596591377,[]),(3,[]),(7,[]),(147,[]),(3,[]),(602432802617,[]),(5,[]),(3,[]),(31780896170033,[]),(7,[]),(3,[]),(5,[]),(24189375192737,[]),(3,[]),(36719106211913,[]),(20293333201457,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(61025473638497,[]),(3,[]),(21162173261273,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_2_157 : safe 13430548131 13286151360 2 157 48 :=
  scan_sound 13430548131 13286151360 2 157 [(62617545652697,[]),(3,[]),(7,[]),(21,[]),(3,[]),(30023820839537,[]),(13,[]),(3,[]),(9980264590457,[]),(5,[]),(3,[]),(21,[]),(138870793908713,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(10105668996617,[]),(146540595310193,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(157462221348257,[]),(3,[]),(19857572133017,[]),(73478151946313,[]),(3,[]),(21,[]),(5,[]),(3,[]),(190853151404993,[]),(148325687923073,[]),(3,[]),(5,[]),(13,[]),(3,[]),(77985238922633,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_2_253 : safe 13430548131 13286151360 2 253 13 :=
  scan_sound 13430548131 13286151360 2 253 [(11,[]),(3,[]),(261630701548577,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(90455880644993,[]),(3,[]),(5,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_3_61 : safe 13430548131 13286151360 3 61 45 :=
  scan_sound 13430548131 13286151360 3 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(1081830410845063,[]),(39,[]),(3,[]),(7,[]),(169509232221167,[]),(3,[]),(273,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(1704872780440891,[]),(429,[]),(3,[]),(19803179966929,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2191522926057311,[]),(3,[]),(33,[]),(7,[]),(3,[]),(6000113312806921,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(51,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_4_1_1_1_4_61 : safe 13430548131 13286151360 4 61 2 :=
  scan_sound 13430548131 13286151360 4 61 [(183,[]),(3,[])] (by decide)

private lemma row_4_1_1_1 : certified 13430548131 13286151360 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=109) (join z_4_1_1_1_1_61 (join z_4_1_1_1_1_157 z_4_1_1_1_1_253)) (by decide)
  · exact block (n:=109) (join z_4_1_1_1_2_61 (join z_4_1_1_1_2_157 z_4_1_1_1_2_253)) (by decide)
  · exact block (n:=45) z_4_1_1_1_3_61 (by decide)
  · exact block (n:=2) z_4_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_4_1_1 : certified 227636409 221435856 [59] := branch (takeCase row_4_1_1_1 (takeCase (fun _ => Or.inl (quick 240675423187 (by decide))) (takeCase (fun _ => Or.inl (quick 5844531264713 (by decide))) (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide))))))

private lemma row_4_1_2 : certified 3869818953 3776711544 [59] := branch (takeCase (fun _ => Or.inl (quick 35916325009 (by decide))) (takeCase (fun _ => Or.inl (quick 2229807405779 (by decide))) (takeCase (fun _ => Or.inl (quick 194615551056889 (by decide))) (capEnd (by decide)))))

private lemma row_4_1_3 : certified 65786922201 64216398240 [59] := branch (takeCase (fun _ => Or.inl (quick 927685657217 (by decide))) (takeCase (fun _ => Or.inl (quick 34141478484883 (by decide))) (capEnd (by decide))))

private lemma row_4_1_4 : certified 1118377677417 1091691072072 [59] := branch (takeCase (fun _ => Or.inl (quick 19728233755441 (by decide))) (takeCase (fun _ => Or.inl (quick 778198188298547 (by decide))) (capEnd (by decide))))

private lemma row_4_1_5 : certified 19012420516089 18558760527216 [59] := branch (takeCase (fun _ => Or.inl (quick 273 (by decide))) (capEnd (by decide)))

private lemma row_4_1 : certified 13390377 12301992 [17, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (capEnd (by decide)))))))

private lemma row_4_2_1 : certified 2504000499 2454247404 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_4_2_2 : certified 42568008483 41858552946 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_4_2_3 : certified 723656144211 711731747160 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_4_2_4 : certified 12302154451587 12099576048798 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_4_2 : certified 147294147 136347078 [17, 59] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (capEnd (by decide))))))

private lemma row_4_3_1 : certified 27544005489 27015174432 [59] := branch (takeCase (fun _ => Or.inl (quick 274323483113 (by decide))) (takeCase (fun _ => Or.inl (quick 23140628087851 (by decide))) (capEnd (by decide))))

private lemma row_4_3_2 : certified 468248093313 460758808368 [59] := branch (takeCase (fun _ => Or.inl (quick 3448652956249 (by decide))) (takeCase (fun _ => Or.inl (quick 331588731729899 (by decide))) (capEnd (by decide))))

private lemma row_4_3_3 : certified 7960217586321 7834400585280 [59] := branch (takeCase (fun _ => Or.inl (quick 108708515480777 (by decide))) (capEnd (by decide)))

private lemma row_4_3 : certified 1620235617 1500843024 [17, 59] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (capEnd (by decide)))))

private lemma row_4_4_1 : certified 302984060379 297185371740 [59] := branch (takeCase (fun _ => Or.inl (quick 5399086070923 (by decide))) (takeCase (fun _ => Or.inl (quick 70368294789617 (by decide))) (capEnd (by decide))))

private lemma row_4_4_2 : certified 5150729026443 5068661618010 [59] := branch (takeCase (fun _ => Or.inl (quick 39379016995619 (by decide))) (capEnd (by decide)))

private lemma row_4_4 : certified 17822591787 16510298430 [17, 59] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (capEnd (by decide))))

private lemma row_4_5_1 : certified 3332824664169 3269057542128 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_4_5_2 : certified 56658019290873 55755592524072 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_4_5 : certified 196048509657 181614307896 [17, 59] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (capEnd (by decide))))

private lemma row_4_6_1 : certified 36661071305859 35959651416396 [59] := branch (takeCase (fun _ => Or.inl (quick 324873870694483 (by decide))) (capEnd (by decide)))

private lemma row_4_6 : certified 2156533606227 1997758412022 [17, 59] := branch (takeCase row_4_6_1 (capEnd (by decide)))

private lemma row_4 : certified 1217307 1025166 [11, 17, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_1_61 : safe 94013836917 93007802880 1 61 48 :=
  scan_sound 94013836917 93007802880 1 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(1435637299249,[]),(1746251937503,[]),(3,[]),(7,[]),(2470709771321,[]),(3,[]),(21,[]),(5,[]),(3,[]),(775342539631,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[]),(39,[]),(3,[]),(2475513260677,[]),(33,[]),(3,[]),(1315222701703,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1611109154537,[]),(3,[]),(33,[]),(7,[]),(3,[]),(2042052316447,[]),(21,[]),(3,[]),(11,[]),(5,[]),(3,[]),(694083040891,[]),(461506908929,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_1_157 : safe 94013836917 93007802880 1 157 48 :=
  scan_sound 94013836917 93007802880 1 157 [(4307149225667,[]),(3,[]),(7,[]),(2894805416573,[]),(3,[]),(21,[]),(13,[]),(3,[]),(792411547603,[]),(5,[]),(3,[]),(4142189390221,[]),(273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(4281247639849,[]),(381315393623,[]),(3,[]),(33,[]),(5318082827441,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(4068216642989,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(21,[]),(3,[]),(545727267517,[]),(3133536672971,[]),(3,[]),(39,[]),(5,[]),(3,[]),(6783705925081,[]),(33,[]),(3,[]),(5,[]),(13,[]),(3,[]),(21,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_1_253 : safe 94013836917 93007802880 1 253 14 :=
  scan_sound 94013836917 93007802880 1 253 [(11,[]),(3,[]),(6409914011287,[]),(7,[]),(3,[]),(33,[]),(5,[]),(3,[]),(4706378844211,[]),(51,[]),(3,[]),(5,[]),(3579714387707,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_2_61 : safe 94013836917 93007802880 2 61 48 :=
  scan_sound 94013836917 93007802880 2 61 [(2379,[]),(3,[]),(5,[]),(147,[]),(3,[]),(89924269776839,[]),(165264811524071,[]),(3,[]),(7,[]),(147,[]),(3,[]),(43501526562431,[]),(5,[]),(3,[]),(164432921796359,[]),(7,[]),(3,[]),(5,[]),(263678108993111,[]),(3,[]),(279515711454959,[]),(255472015859591,[]),(3,[]),(273,[]),(21,[]),(3,[]),(39,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(84123230533271,[]),(3,[]),(511926019170719,[]),(7,[]),(3,[]),(21,[]),(39,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21,[]),(21,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_2_157 : safe 94013836917 93007802880 2 157 48 :=
  scan_sound 94013836917 93007802880 2 157 [(664790535513311,[]),(3,[]),(7,[]),(21,[]),(3,[]),(516265002260231,[]),(13,[]),(3,[]),(120416890484351,[]),(5,[]),(3,[]),(21,[]),(528131795999759,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3549,[]),(21,[]),(3,[]),(282724570541231,[]),(858912342968519,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(39,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(456814901842391,[]),(3,[]),(1138342385176031,[]),(1487476779805679,[]),(3,[]),(21,[]),(5,[]),(3,[]),(1708289597686199,[]),(1148130639026039,[]),(3,[]),(5,[]),(13,[]),(3,[]),(571300025816879,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_2_253 : safe 94013836917 93007802880 2 253 14 :=
  scan_sound 94013836917 93007802880 2 253 [(11,[]),(3,[]),(47500297780631,[]),(7,[]),(3,[]),(1911,[]),(5,[]),(3,[]),(39,[]),(1092683067337079,[]),(3,[]),(5,[]),(21,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_5_1_1_1_3_61 : safe 94013836917 93007802880 3 61 21 :=
  scan_sound 94013836917 93007802880 3 61 [(183,[]),(3,[]),(5,[]),(51,[]),(3,[]),(7452924202101889,[]),(39,[]),(3,[]),(7,[]),(5493866347262681,[]),(3,[]),(273,[]),(5,[]),(3,[]),(51,[]),(7,[]),(3,[]),(5,[]),(147,[]),(3,[]),(51,[])] (by decide)

private lemma row_5_1_1_1 : certified 94013836917 93007802880 [] := by
  intro _
  refine Or.inr ?_
  intro a lo hi
  interval_cases a
  · exact block (n:=110) (join z_5_1_1_1_1_61 (join z_5_1_1_1_1_157 z_5_1_1_1_1_253)) (by decide)
  · exact block (n:=110) (join z_5_1_1_1_2_61 (join z_5_1_1_1_2_157 z_5_1_1_1_2_253)) (by decide)
  · exact block (n:=21) z_5_1_1_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_5_1_1 : certified 1593454863 1550130048 [59] := branch (takeCase row_5_1_1_1 (takeCase (fun _ => Or.inl (quick 379158309205 (by decide))) (takeCase (fun _ => Or.inl (quick 28170327637679 (by decide))) (capEnd (by decide)))))

private lemma row_5_1_2 : certified 27088732671 26438329152 [59] := branch (takeCase (fun _ => Or.inl (quick 196688209447 (by decide))) (takeCase (fun _ => Or.inl (quick 14546057792069 (by decide))) (capEnd (by decide))))

private lemma row_5_1_3 : certified 460508455407 449537713920 [59] := branch (takeCase (fun _ => Or.inl (quick 6341672853431 (by decide))) (takeCase (fun _ => Or.inl (quick 247962771299509 (by decide))) (capEnd (by decide))))

private lemma row_5_1_4 : certified 7828643741919 7642227254976 [59] := branch (takeCase (fun _ => Or.inl (quick 92249348840263 (by decide))) (capEnd (by decide)))

private lemma row_5_1 : certified 93732639 86118336 [17, 59] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (capEnd (by decide))))))

private lemma row_5_2_1 : certified 17528003493 17180608032 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))))

private lemma row_5_2_2 : certified 297976059381 293024814768 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_5_2_3 : certified 5065593009477 4982376329280 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_5_2 : certified 1031059029 954478224 [17, 59] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (capEnd (by decide)))))

private lemma row_5_3_1 : certified 192808038423 189115865856 [59] := branch (takeCase (fun _ => Or.inl (quick 2469907186319 (by decide))) (takeCase (fun _ => Or.inl (quick 110993042822845 (by decide))) (capEnd (by decide))))

private lemma row_5_3_2 : certified 3277736653191 3225476156544 [59] := branch (takeCase (fun _ => Or.inl (quick 33147861327007 (by decide))) (capEnd (by decide)))

private lemma row_5_3_3 : certified 55721523104247 54843601098240 [59] := branch (takeCase (fun _ => Or.inl (quick 1041493831726511 (by decide))) (capEnd (by decide)))

private lemma row_5_3 : certified 11341649319 10506436992 [17, 59] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (capEnd (by decide)))))

private lemma row_5_4_1 : certified 2120888422653 2080403701920 [59] := branch (takeCase (fun _ => Or.inl (quick 4908278443789 (by decide))) (capEnd (by decide)))

private lemma row_5_4_2 : certified 36055103185101 35482440916080 [59] := branch (takeCase (fun _ => Or.inl (quick 207105325569917 (by decide))) (capEnd (by decide)))

private lemma row_5_4 : certified 124758142509 115577983440 [17, 59] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (capEnd (by decide))))

private lemma row_5_5_1 : certified 23329772649183 22884569898624 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_5_5 : certified 1372339567599 1271364994368 [17, 59] := branch (takeCase row_5_5_1 (capEnd (by decide)))

private lemma row_5 : certified 8521149 7176528 [11, 17, 59] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (capEnd (by decide)))))))

private lemma row_6_1_1 : certified 11154184041 10850989392 [59] := branch (takeCase (fun _ => Or.inl (quick 82118208497 (by decide))) (takeCase (fun _ => Or.inl (quick 5513142699955 (by decide))) (takeCase (fun _ => Or.inl (quick 235134885165977 (by decide))) (capEnd (by decide)))))

private lemma row_6_1_2 : certified 189621128697 185069652408 [59] := branch (takeCase (fun _ => Or.inl (quick 2196304811041 (by decide))) (takeCase (fun _ => Or.inl (quick 43519183499843 (by decide))) (capEnd (by decide))))

private lemma row_6_1_3 : certified 3223559187849 3146786923680 [59] := branch (takeCase (fun _ => Or.inl (quick 17231204740433 (by decide))) (capEnd (by decide)))

private lemma row_6_1_4 : certified 54800506193433 53495980535304 [59] := branch (takeCase (fun _ => Or.inl (quick 958854547220449 (by decide))) (capEnd (by decide)))

private lemma row_6_1 : certified 656128473 602832744 [17, 59] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (capEnd (by decide))))))

private lemma row_6_2_1 : certified 122696024451 120265132428 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_6_2_2 : certified 2085832415667 2051188647522 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_6_2_3 : certified 35459151066339 34876888404120 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_6_2 : certified 7217413203 6681396246 [17, 59] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (capEnd (by decide)))))

private lemma row_6_3_1 : certified 1349656268961 1323820705824 [59] := branch (takeCase (fun _ => Or.inl (quick 2393276985017 (by decide))) (capEnd (by decide)))

private lemma row_6_3_2 : certified 22944156572337 22578497593776 [59] := branch (takeCase (fun _ => Or.inl (quick 341219292264361 (by decide))) (capEnd (by decide)))

private lemma row_6_3 : certified 79391545233 73545594768 [17, 59] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (capEnd (by decide))))

private lemma row_6_4_1 : certified 14846218958571 14562932013180 [59] := branch (takeCase (fun _ => Or.inl (quick 76197513629227 (by decide))) (capEnd (by decide)))

private lemma row_6_4 : certified 873306997563 809051778510 [17, 59] := branch (takeCase row_6_4_1 (capEnd (by decide)))

private lemma row_6 : certified 59648043 50236062 [11, 17, 59] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (capEnd (by decide))))))

private lemma row_7_1_1 : certified 78079288287 75957004800 [59] := branch (takeCase (fun _ => Or.inl (quick 1128271134791 (by decide))) (takeCase (fun _ => Or.inl (quick 71692496277349 (by decide))) (capEnd (by decide))))

private lemma row_7_1_2 : certified 1327347900879 1295488915200 [59] := branch (takeCase (fun _ => Or.inl (quick 13187569131223 (by decide))) (capEnd (by decide)))

private lemma row_7_1_3 : certified 22564914314943 22027531392000 [59] := branch (takeCase (fun _ => Or.inl (quick 152228049519719 (by decide))) (capEnd (by decide)))

private lemma row_7_1 : certified 4592899311 4219833600 [17, 59] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (capEnd (by decide)))))

private lemma row_7_2_1 : certified 858872171157 841856803200 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 14600826909669 14358335476800 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_7_2 : certified 50521892421 46769822400 [17, 59] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (capEnd (by decide))))

private lemma row_7_3_1 : certified 9447593882727 9266754585600 [59] := branch (takeCase (fun _ => Or.inl (quick 124691806318271 (by decide))) (capEnd (by decide)))

private lemma row_7_3 : certified 555740816631 514819699200 [17, 59] := branch (takeCase row_7_3_1 (capEnd (by decide)))

private lemma row_7 : certified 417536301 351652800 [11, 17, 59] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (capEnd (by decide)))))

private lemma row_8_1_1 : certified 546555018009 531699112656 [59] := branch (takeCase (fun _ => Or.inl (quick 5217712899713 (by decide))) (takeCase (fun _ => Or.inl (quick 477635345621251 (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 9291435306153 9068423754744 [59] := branch (takeCase (fun _ => Or.inl (quick 44649935252209 (by decide))) (capEnd (by decide)))

private lemma row_8_1 : certified 32150295177 29538839592 [17, 59] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (capEnd (by decide))))

private lemma row_8_2_1 : certified 6012105198099 5892998498604 [59] := branch (takeCase (fun _ => Or.inl (quick 21 (by decide))) (capEnd (by decide)))

private lemma row_8_2 : certified 353653246947 327388805478 [17, 59] := branch (takeCase row_8_2_1 (capEnd (by decide)))

private lemma row_8_3_1 : certified 66133157179089 64867291744032 [59] := branch (takeCase (fun _ => Or.inl (quick 632193818674313 (by decide))) (capEnd (by decide)))

private lemma row_8_3 : certified 3890185716417 3603738430224 [17, 59] := branch (takeCase row_8_3_1 (capEnd (by decide)))

private lemma row_8 : certified 2922754107 2461569966 [11, 17, 59] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (capEnd (by decide)))))

private lemma row_9_1_1 : certified 3825885126063 3721893867648 [59] := branch (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide)))

private lemma row_9_1_2 : certified 65040047143071 63478967631552 [59] := branch (takeCase (fun _ => Or.inl (quick 33 (by decide))) (capEnd (by decide)))

private lemma row_9_1 : certified 225052066239 206771881536 [17, 59] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (capEnd (by decide))))

private lemma row_9_2_1 : certified 42084736386693 41250990366432 [59] := branch (takeCase (fun _ => Or.inl (quick 231 (by decide))) (capEnd (by decide)))

private lemma row_9_2 : certified 2475572728629 2291721687024 [17, 59] := branch (takeCase row_9_2_1 (capEnd (by decide)))

private lemma row_9 : certified 20459278749 17230990128 [11, 17, 59] := branch (takeCase row_9_1 (takeCase row_9_2 (capEnd (by decide))))

private lemma row_10_1_1 : certified 26781195882441 26053257152592 [59] := branch (takeCase (fun _ => Or.inl (quick 133197970892177 (by decide))) (capEnd (by decide)))

private lemma row_10_1 : certified 1575364463673 1447403175144 [17, 59] := branch (takeCase row_10_1_1 (capEnd (by decide)))

private lemma row_10 : certified 143214951243 120616931262 [11, 17, 59] := branch (takeCase row_10_1 (capEnd (by decide)))

private lemma row : above 507 366 7 2 [11, 17, 59] := (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (capEnd (by decide)))))))))))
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

private def coinsK : List ℕ := [1, 3, 7, 11, 13, 17, 21, 33, 39, 49, 51, 59, 77, 91, 119, 143, 147, 169, 177, 187, 221, 231, 273, 357, 413, 429, 507, 539, 561, 637, 649, 663, 767, 833, 1001, 1003, 1183, 1239, 1309, 1547, 1617, 1859, 1911, 1947, 2301, 2431, 2499, 2873, 2891, 3003, 3009, 3549, 3927, 4543, 4641, 5369, 5577, 7007, 7021, 7293, 8281, 8437, 8619, 8673, 9163, 9971, 10829, 11033, 13013, 13039, 13629, 16107, 17017, 20111, 21021, 21063, 24843, 25311, 27489, 29913, 31603, 31801, 32487, 33099, 37583, 39039, 39117, 49147, 51051, 59059, 60333, 69797, 77231, 91091, 91273, 94809, 95403, 109681, 112749, 119119, 140777, 143429, 147441, 169507, 177177, 209391, 221221, 231693, 273273, 273819, 329043, 357357, 413413, 422331, 430287, 488579, 508521, 540617, 638911, 663663, 767767, 1004003, 1186549, 1240239, 1465737, 1548547, 1621851, 1864577, 1916733, 2303301, 3012009, 3559647, 4645641, 5374369, 5593731, 7028021, 8305843, 13052039, 16123107, 21084063, 24917529, 39156117, 91364273]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 274092819 33 27 266650221 0 0 coinsK := by decide

set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 61 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (e f g h a b c : ℕ) (he : 2 ≤ e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 507*7^e*11^f*17^g*59^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 507*7^e*11^f*17^g*59^h
  let D := 366*geomSum 7 e*geomSum 11 f*geomSum 17 g*geomSum 59 h
  let m := p^a*(q^b*r^c)
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 274092819 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 507 (Nat.pow_le_pow_right (by decide : 0 < 7) he))
      (Nat.le_self_pow hf.ne' 11)) (Nat.le_self_pow hg.ne' 17)) (Nat.le_self_pow hh.ne' 59))
  have ml : 61^3 ≤ m := by
    change 61*(61*61) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 61 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 61 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 61^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 61) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 274092819*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd l d; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      ((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left 2)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sigV : sig (1*N*m) = 2*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (1*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (1*N) = 2*D := by
      have base : sig 507 = 732 := by decide
      rw [show 1*N = 507*7^e*11^f*17^g*59^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (507*7^e*11^f*17^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (507*7^e*11^f) (17^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (507*7^e) (11^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (507) (7^e) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 7),
        sigSum (by norm_num : Nat.Prime 11),
        sigSum (by norm_num : Nat.Prime 17),
        sigSum (by norm_num : Nat.Prime 59)]
      ring
    rw [sig_mul copV,sv]; unfold m; rw [sig_mul copP]
  have lim : 1*N*61^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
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
  let M := 7^(e-2)*11^(f-1)*17^(g-1)*59^(h-1)*m
  have en : 1*N*m = 274092819*M := by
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
  have pq : 61*61 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (91364273*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 274092819*M = 91364273*M*3 := by ring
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
  closes [(3, 1, true), (7, 2, false), (11, 1, false), (13, 2, true), (17, 1, false), (59, 1, false)] 61 3 (10 ^ 21) := by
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
  have en : n = 507*7^e1*11^e2*17^e4*59^e5*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e1 e2 e4 e5 a b c he1 he2 he4 he5 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := caseJ
