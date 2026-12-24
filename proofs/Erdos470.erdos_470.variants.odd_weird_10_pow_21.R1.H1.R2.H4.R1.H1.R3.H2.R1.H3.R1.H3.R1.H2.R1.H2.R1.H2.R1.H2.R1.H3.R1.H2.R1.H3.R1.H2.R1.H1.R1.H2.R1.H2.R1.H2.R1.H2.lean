import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
/-
Erdős 470, Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum argument.
We grow the interval using the first one or two remaining prime factors.
Excess 18 forces a short arithmetic progression once the smallest free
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
    (rel : B*M = A*7) (cop : A.Coprime 7)
    (mx : bounded (W*p) M) (smallM : M < W*W) (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 2*B+7*L ≤ 7*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*7+E = sig (A*7) → hits b E)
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
  have he : 2*A*7+E = sig (A*7) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 7 = 8 by decide] at val
  have defA := sig_def np (by decide : 1 < 7) (show A*7 ∣ B*M by rw [rel]) defi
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
private def period (M : ℕ) := if 9 ∣ M then M/9 else 1

private lemma progression {A M x m v : ℕ}
    (eq : A*m+9=M*v) (inv : A*x%M=9) : period M ∣ m+x := by
  have splitA : A*x = 9+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ 9*(m+x) := by
    have witness : x*(A*m+9) = M*((A*x/M)*m)+9*(m+x) := by
      calc
        _ = (A*x)*m+9*x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold period
  split
  next h =>
    have e := Nat.mul_div_cancel' h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<9) (by rw [e]; exact d)
  next _ => exact one_dvd _
private instance (m j a b : ℕ) : Decidable (rules m j a b) := by unfold rules; infer_instance

private def rough (p m : ℕ) : Prop := ∀ x : ℕ, 1 < x → x < p → ¬ x ∣ m

private def progress (A M p : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | n, [] => decide (10^21 ≤ 1*A*n)
  | n, (x,y)::xs =>
    decide ((1 < x ∧ x < p ∧ x ∣ n) ∨ (A*n+9 < M*(1+n)) ∨ (rules n ((A*n+9)/M-(1+n)) x y )) &&
    progress A M p (n+period M) xs

private lemma progress_sound {A M p m j : ℕ} (pos : 0 < M) (top : 1*A*m < 10^21)
    (eq : A*m+9=M*(1+m+j)) (rg : rough p m) (ad : admissible m j)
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
  decide (¬ x ∣ 9 ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < period M ∧ A*x%M = 9 ∧ 0 < M) && progress A M p (period M-x) xs)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ ∃ m j : ℕ, 1*(N*p^a)*m < 10^21 ∧
    N*p^a*m+9=D*geom p a*(1+m+j) ∧ rough p m ∧ admissible m j

private lemma checkP_sound {N D a p x : ℕ} {xs : List (ℕ × ℕ)}
    (h : checkP N D a p x xs = true) : ¬ suspect N D a p := by
  rintro ⟨P,m,j,top,eq,rg,ad⟩
  let A := N*p^a
  let M := D*geom p a
  change A*m+9=M*(1+m+j) at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · obtain ⟨lo,hi,d⟩ := of_decide_eq_true comp
      rcases (Nat.dvd_prime P).mp d with e|e <;> omega
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+9 := eq ▸ dvd_mul_of_dvd_left dm _
      have := (Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d
      exact lo this
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv,mp⟩ := of_decide_eq_true a1
  change A*x%M=9 at inv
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
    1*(N*p^a)*m < 10^21 → N*p^a*m+9 = D*geom p a*(1+m+j) →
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

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 9) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+9 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 55 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (sum : a+b+c ≤ 7)
    (top : 1*N*(p^a*(q^b*r^c)) < 10^21)
    (eq : 2*D*(sig (p^a)*sig (q^b*r^c)) = 2*(1*N*(p^a*(q^b*r^c)))+18)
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
  | [] => 1*N*55^3 < 10^21 → noGap N D 1 ∧ noGap N D 3 ∧ noGap N D 7 ∧ (noGap N D 9 ∨ ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a)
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
private lemma z_1_1_1_1_1_1_55 : safe 1819551321 1779148800 1 55 40 :=
  scan_sound 1819551321 1779148800 1 55 [(5,[]),(3,[]),(186272131,[]),(1580150789,[]),(3,[]),(5,[]),(13405854587,[(4050403,3090503)]),(3,[]),(8073254599,[(2020202,2070302)]),(1889077673,[]),(3,[]),(7,[]),(11699828351,[(71,0)]),(3,[]),(63,[]),(5,[]),(3,[]),(5121092761,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(14882206429,[(29,0)]),(18984485543,[(47,0)]),(3,[]),(15732616147,[]),(18381988181,[(47,0)]),(3,[]),(171,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8821954127,[]),(3,[]),(16091705659,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_55 : safe 1819551321 1779148800 2 55 40 :=
  scan_sound 1819551321 1779148800 2 55 [(5,[]),(3,[]),(382389477209,[]),(464675404649,[]),(3,[]),(5,[]),(63,[]),(3,[]),(591698781569,[]),(147540872801,[]),(3,[]),(7,[]),(2709,[]),(3,[]),(171,[]),(5,[]),(3,[]),(1441558992449,[]),(7,[]),(3,[]),(5,[]),(1733583034481,[]),(3,[]),(526015976729,[]),(1650482054081,[]),(3,[]),(63,[]),(63,[]),(3,[]),(820120060241,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(39100222001,[]),(3,[]),(2641595936489,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_55 : safe 1819551321 1779148800 3 55 40 :=
  scan_sound 1819551321 1779148800 3 55 [(5,[]),(3,[]),(108425398651,[]),(5308304676509,[]),(3,[]),(5,[]),(4654785574883,[]),(3,[]),(21705535080439,[]),(3030159445337,[]),(3,[]),(7,[]),(34866724223711,[]),(3,[]),(3339,[]),(5,[]),(3,[]),(55281347840041,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(164145616651429,[]),(71125181522327,[]),(3,[]),(139393271828203,[]),(94954376140301,[]),(3,[]),(171,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(308065801725263,[]),(3,[]),(96172630486819,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_55 : safe 1819551321 1779148800 4 55 18 :=
  scan_sound 1819551321 1779148800 4 55 [(5,[]),(3,[]),(561825285527489,[]),(1828362954892769,[]),(3,[]),(5,[]),(2129648196833249,[]),(3,[]),(1621151667878609,[]),(4908210223412369,[]),(3,[]),(7,[]),(2583192847927409,[]),(3,[]),(1939933452521249,[]),(5,[]),(3,[]),(12364600876018769,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 1819551321 1779148800 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=40) z_1_1_1_1_1_1_55 (by decide)
  · exact block (n:=40) z_1_1_1_1_1_2_55 (by decide)
  · exact block (n:=40) z_1_1_1_1_1_3_55 (by decide)
  · exact block (n:=18) z_1_1_1_1_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 34331157 32947200 [53] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 396006501881 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 10703150919477 (by decide))⟩) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_55 : safe 78240706803 76543833600 1 55 42 :=
  scan_sound 78240706803 76543833600 1 55 [(5,[]),(3,[]),(436948983817,[]),(53985454223,[]),(3,[]),(5,[]),(232449933809,[]),(3,[]),(79922203093,[]),(342199071611,[]),(3,[]),(7,[]),(194987951357,[]),(3,[]),(63,[]),(5,[]),(3,[]),(309730481227,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(76897767703,[]),(37256547701,[]),(3,[]),(619599931129,[]),(112451799167,[]),(3,[]),(171,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(469522631789,[]),(3,[]),(851993451313,[]),(7,[]),(3,[]),(207,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_55 : safe 78240706803 76543833600 2 55 42 :=
  scan_sound 78240706803 76543833600 2 55 [(5,[]),(3,[]),(28439764263563,[]),(26439599174843,[]),(3,[]),(5,[]),(63,[]),(3,[]),(21985377140483,[]),(26761941977507,[]),(3,[]),(7,[]),(2709,[]),(3,[]),(171,[]),(5,[]),(3,[]),(32065408120643,[]),(7,[]),(3,[]),(5,[]),(76503627955667,[]),(3,[]),(3830563449803,[]),(89410495369667,[]),(3,[]),(63,[]),(63,[]),(3,[]),(42211441641587,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(81613151980307,[]),(3,[]),(62128089771323,[]),(7,[]),(3,[]),(63,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_55 : safe 78240706803 76543833600 3 55 26 :=
  scan_sound 78240706803 76543833600 3 55 [(5,[]),(3,[]),(892121254761457,[]),(730327548440663,[]),(3,[]),(5,[]),(379634087043881,[]),(3,[]),(1462861790012773,[]),(1452038930475659,[]),(3,[]),(7,[]),(3713322330382877,[]),(3,[]),(3339,[]),(5,[]),(3,[]),(4250692680168187,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(3480554331745903,[]),(7961956866859589,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 78240706803 76543833600 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=42) z_1_1_1_2_1_1_55 (by decide)
  · exact block (n:=42) z_1_1_1_2_1_2_55 (by decide)
  · exact block (n:=26) z_1_1_1_2_1_3_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 1476239751 1417478400 [53] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 14365332265067 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_3 : certified 63478309293 60952320000 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 74301256121 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_1_4 : certified 2729567299599 2620950508800 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 12880444664747 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_1 : certified 798399 748800 [43, 53] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_55 : safe 52766988309 51654620160 1 55 44 :=
  scan_sound 52766988309 51654620160 1 55 [(5,[]),(3,[]),(196312657439,[]),(107642774281,[]),(3,[]),(5,[]),(603,[]),(3,[]),(214545163571,[]),(255997626877,[]),(3,[]),(7,[]),(153878316619,[]),(3,[]),(63,[]),(5,[]),(3,[]),(145616891309,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(190028655041,[]),(467959544467,[]),(3,[]),(545943636143,[]),(484850907289,[]),(3,[]),(171,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(489795075163,[]),(3,[]),(282941929271,[]),(7,[]),(3,[]),(207,[]),(63,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_55 : safe 52766988309 51654620160 2 55 44 :=
  scan_sound 52766988309 51654620160 2 55 [(5,[]),(3,[]),(10386003263341,[]),(17909922775741,[]),(3,[]),(5,[]),(4221,[]),(3,[]),(13261283447221,[]),(9399301393429,[]),(3,[]),(7,[]),(2709,[]),(3,[]),(171,[]),(5,[]),(3,[]),(8612287208821,[]),(7,[]),(3,[]),(5,[]),(2176774930789,[]),(3,[]),(21373369686061,[]),(46149058694389,[]),(3,[]),(63,[]),(63,[]),(3,[]),(13488014204869,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(72133093827109,[]),(3,[]),(86894387727421,[]),(7,[]),(3,[]),(63,[]),(89100239551501,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_55 : safe 52766988309 51654620160 3 55 30 :=
  scan_sound 52766988309 51654620160 3 55 [(5,[]),(3,[]),(51794855808119,[]),(651683863509121,[]),(3,[]),(5,[]),(603,[]),(3,[]),(655778244842531,[]),(1127894251763053,[]),(3,[]),(7,[]),(2765338083503659,[]),(3,[]),(3339,[]),(5,[]),(3,[]),(737083993711229,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(5048390823997481,[]),(5711732511760963,[]),(3,[]),(4890535773220007,[]),(3437594819963569,[]),(3,[]),(171,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 52766988309 51654620160 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=44) z_1_1_2_1_1_1_55 (by decide)
  · exact block (n:=44) z_1_1_2_1_1_2_55 (by decide)
  · exact block (n:=30) z_1_1_2_1_1_3_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 995603553 956567040 [53] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 8511372226189 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_2_2 : certified 42810952779 41154122880 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 136518760687 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_2_3 : certified 1840870969497 1769649024000 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 9554841558349 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 79157451688371 76094929772160 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 28822720842343 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_2 : certified 23153571 21740160 [43, 53] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_1 : certified 28872503037 27741542400 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 67518707369 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 310230621275441 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 1241517630591 1193516812800 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 4223504514683 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 53385258115413 51321853440000 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 267937065188081 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_3 : certified 671453559 630489600 [43, 53] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 837302588073 804505827840 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 3521077375741 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 36004011287139 34612034820480 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 63167558686327 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_4 : certified 19472153211 18284223360 [43, 53] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 24281775054117 23330670105600 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 30732859482209 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_5 : certified 564692443119 530242502400 [43, 53] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 27531 24960 [29, 43, 53] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

private lemma row_1_2_1_1 : certified 789616611 759158400 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_2 : certified 33953514273 32661064800 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 1460001113739 1404443040000 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 62780047890777 60391067973600 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_1 : certified 18363177 17253600 [43, 53] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 22898881719 22040898880 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 7 (by decide), quick 7 (by decide), quick 6779783193657 (by decide), Or.inl (quick 7 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 984651913917 948259581360 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 42340032298431 40775662928000 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_2 : certified 532532133 500929520 [43, 53] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 664067569851 639211372800 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 28554905503593 27500616561600 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_3 : certified 15443431857 14527531200 [43, 53] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 19257959525679 18537155116480 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_4 : certified 447859523853 421298979920 [43, 53] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2 : certified 633213 575120 [29, 43, 53] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (capEnd (by decide))))))

private lemma row_1_3_1_1 : certified 18161182053 17462016000 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (takeCase (fun _ => ⟨quick 3339 (by decide), quick 3339 (by decide), quick 3339 (by decide), Or.inl (quick 3339 (by decide))⟩) (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 780930828279 751263552000 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (takeCase (fun _ => ⟨quick 3339 (by decide), quick 3339 (by decide), quick 3339 (by decide), Or.inl (quick 3339 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 33580025615997 32304729600000 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_1 : certified 422353071 396864000 [43, 53] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 526674279537 506980531200 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (takeCase (fun _ => ⟨quick 1113 (by decide), quick 1113 (by decide), quick 1113 (by decide), Or.inl (quick 1113 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 22646994020091 21811685126400 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_2 : certified 12248239059 11522284800 [43, 53] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 15273554106573 14703017472000 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_3 : certified 355198932711 334159488000 [43, 53] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3 : certified 14563899 13228800 [29, 43, 53] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_1 : certified 417707187219 401627740800 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 647187857287 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 17961409050417 17279120757600 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 52581584025109 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_4_1 : certified 9714120633 9127903200 [43, 53] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 12113508429351 11660592074560 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 51289405474163 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_4_2 : certified 281709498357 265013456240 [43, 53] := branch (takeCase row_1_4_2_1 (capEnd (by decide)))

private lemma row_1_4 : certified 334969677 304263440 [29, 43, 53] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (capEnd (by decide))))

private lemma row_1_5_1_1 : certified 9607265306037 9237439411200 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_5_1 : certified 223424774559 209941804800 [43, 53] := branch (takeCase row_1_5_1_1 (capEnd (by decide)))

private lemma row_1_5 : certified 7704302571 6998060160 [29, 43, 53] := branch (takeCase row_1_5_1 (capEnd (by decide)))

private lemma row_1 : certified 1197 1040 [23, 29, 43, 53] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_55 : safe 34571475099 33892784640 1 55 48 :=
  scan_sound 34571475099 33892784640 1 55 [(5,[]),(3,[]),(141030756049,[]),(198636171911,[]),(3,[]),(5,[]),(183770618873,[]),(3,[]),(255948131581,[]),(177951878867,[]),(3,[]),(7,[]),(240707229029,[]),(3,[]),(63,[]),(5,[]),(3,[]),(103647440419,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(246143500111,[]),(299862887837,[]),(3,[]),(339615419713,[]),(130580023799,[]),(3,[]),(171,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1143,[]),(3,[]),(229445703481,[]),(7,[]),(3,[]),(207,[]),(63,[]),(3,[]),(11,[]),(5,[]),(3,[]),(384915277759,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_151 : safe 34571475099 33892784640 1 151 1 :=
  scan_sound 34571475099 33892784640 1 151 [(171,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_55 : safe 34571475099 33892784640 2 55 48 :=
  scan_sound 34571475099 33892784640 2 55 [(5,[]),(3,[]),(12061902689891,[]),(4393390577171,[]),(3,[]),(5,[]),(63,[]),(3,[]),(440763480731,[]),(11045552962619,[]),(3,[]),(7,[]),(2709,[]),(3,[]),(171,[]),(5,[]),(3,[]),(7593994599131,[]),(7,[]),(3,[]),(5,[]),(28296691112939,[]),(3,[]),(19698209091491,[]),(39104179664219,[]),(3,[]),(63,[]),(63,[]),(3,[]),(6141966649739,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1143,[]),(3,[]),(11726067743891,[]),(7,[]),(3,[]),(63,[]),(46779207816131,[]),(3,[]),(11,[]),(5,[]),(3,[]),(63,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_151 : safe 34571475099 33892784640 2 151 1 :=
  scan_sound 34571475099 33892784640 2 151 [(63,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_55 : safe 34571475099 33892784640 3 55 35 :=
  scan_sound 34571475099 33892784640 3 55 [(5,[]),(3,[]),(68150663937529,[]),(461623099726991,[]),(3,[]),(5,[]),(543295867081457,[]),(3,[]),(1135009583332621,[]),(497732518337123,[]),(3,[]),(7,[]),(1752469150395269,[]),(3,[]),(3339,[]),(5,[]),(3,[]),(1019191176582739,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(2274155167749991,[]),(1341808282013933,[]),(3,[]),(2870677029646537,[]),(1551853292285279,[]),(3,[]),(171,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_55 : safe 34571475099 33892784640 4 55 1 :=
  scan_sound 34571475099 33892784640 4 55 [(5,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 34571475099 33892784640 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=49) (join z_2_1_1_1_1_1_55 z_2_1_1_1_1_1_151) (by decide)
  · exact block (n:=49) (join z_2_1_1_1_1_2_55 z_2_1_1_1_1_2_151) (by decide)
  · exact block (n:=35) z_2_1_1_1_1_3_55 (by decide)
  · exact block (n:=1) z_2_1_1_1_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 652291983 627644160 [53] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 5208824741699 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 215172446111383 (by decide))⟩) (capEnd (by decide))))))

private lemma row_2_1_1_2 : certified 28048555269 27002963520 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 26993188097 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 55408591121993 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 1206087876567 1161141696000 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 692030205059 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 51861778692381 49929107192640 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 174860771164553 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_1 : certified 15169581 14264640 [43, 53] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

private lemma row_2_1_2_1 : certified 18916467507 18222602112 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 92376594919 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 226660464772831 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 813408102801 783986040864 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 1742156378293 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 34976548420443 33711813907200 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 163152259587871 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_2 : certified 439917849 414150048 [43, 53] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 548577557703 528476382720 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 62248879571 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 23588834981229 22736495283840 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 131571955793657 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_3 : certified 12757617621 12010826880 [43, 53] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 15908749173387 15325836020352 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 53092163645359 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_4 : certified 369970911009 348314455008 [43, 53] := branch (takeCase row_2_1_4_1 (capEnd (by decide)))

private lemma row_2_1 : certified 523089 475488 [29, 43, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_1_1 : certified 15002715609 14461967520 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 645116771187 622193284440 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 27740021161041 26754639912000 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_1 : certified 348900363 328681080 [43, 53] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 435078752661 419879123664 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 18708386364423 18064345024908 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_2 : certified 10118110527 9542707356 [43, 53] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 12617283827169 12176976651840 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_3 : certified 293425205283 276749469360 [43, 53] := branch (takeCase row_2_2_3_1 (capEnd (by decide)))

private lemma row_2_2 : certified 12031047 10956036 [29, 43, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_1 : certified 345062459007 332651404800 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (takeCase (fun _ => ⟨quick 3339 (by decide), quick 3339 (by decide), quick 3339 (by decide), Or.inl (quick 3339 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 14837685737301 14311570665600 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_3_1 : certified 8024708349 7560259200 [43, 53] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (capEnd (by decide))))

private lemma row_2_3_2_1 : certified 10006811311203 9657979119360 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_3_2 : certified 232716542121 219499525440 [43, 53] := branch (takeCase row_2_3_2_1 (capEnd (by decide)))

private lemma row_2_3 : certified 276714081 252008640 [29, 43, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (capEnd (by decide))))

private lemma row_2_4_1_1 : certified 7936436557161 7651008462240 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 42579123250813 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_4_1 : certified 184568292027 173886555960 [43, 53] := branch (takeCase row_2_4_1_1 (capEnd (by decide)))

private lemma row_2_4 : certified 6364423863 5796218532 [29, 43, 53] := branch (takeCase row_2_4_1 (capEnd (by decide)))

private lemma row_2 : certified 22743 19812 [23, 29, 43, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (capEnd (by decide))))))

private lemma row_3_1_1_1 : certified 12393547677 11926886400 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 29128753289 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 90919850018321 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 532922550111 513127180800 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 550701034523 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 22915669654773 22064739840000 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 102085042398161 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_1 : certified 288222039 271065600 [43, 53] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 359412882633 346277268480 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 582049443421 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 15454753953219 14897792482560 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 88627206794647 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_2 : certified 8358439131 7869937920 [43, 53] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (capEnd (by decide))))

private lemma row_3_1_3_1 : certified 10422973596357 10042438348800 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 10276699448129 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_3 : certified 242394734799 228237235200 [43, 53] := branch (takeCase row_3_1_3_1 (capEnd (by decide)))

private lemma row_3_1 : certified 9938691 9035520 [29, 43, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (capEnd (by decide)))))

private lemma row_3_2_1_1 : certified 285051596571 274815340800 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 12257218652553 11823305457600 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_1 : certified 6629106897 6245803200 [43, 53] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (capEnd (by decide))))

private lemma row_3_2_2_1 : certified 8266496300559 7978805394560 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_2 : certified 192244100013 181336486240 [43, 53] := branch (takeCase row_3_2_2_1 (capEnd (by decide)))

private lemma row_3_2 : certified 228589893 208193440 [29, 43, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (capEnd (by decide))))

private lemma row_3_3_1_1 : certified 6556186721133 6321249792000 [53] := branch (takeCase (fun _ => ⟨quick 477 (by decide), quick 477 (by decide), quick 477 (by decide), Or.inl (quick 477 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_3_1 : certified 152469458631 143664768000 [43, 53] := branch (takeCase row_3_3_1_1 (capEnd (by decide)))

private lemma row_3_3 : certified 5257567539 4788825600 [29, 43, 53] := branch (takeCase row_3_3_1 (capEnd (by decide)))

private lemma row_3 : certified 432117 376480 [23, 29, 43, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (capEnd (by decide)))))

private lemma row_4_1_1_1 : certified 235477405863 226612488960 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 1352128124531 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_4_1_1_2 : certified 10125528452109 9749487309120 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 52146807694937 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_1_1 : certified 5476218741 5150283840 [43, 53] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (capEnd (by decide))))

private lemma row_4_1_2_1 : certified 6828844770027 6579315929472 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 15364066516687 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_1_2 : certified 158810343489 149529907488 [43, 53] := branch (takeCase row_4_1_2_1 (capEnd (by decide)))

private lemma row_4_1 : certified 188835129 171676128 [29, 43, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (capEnd (by decide))))

private lemma row_4_2_1_1 : certified 5415980334849 5221529433120 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_1 : certified 125953031043 118671123480 [43, 53] := branch (takeCase row_4_2_1_1 (capEnd (by decide)))

private lemma row_4_2 : certified 4343207967 3955704116 [29, 43, 53] := branch (takeCase row_4_2_1 (capEnd (by decide)))

private lemma row_4 : certified 8210223 7153172 [23, 29, 43, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (capEnd (by decide))))

private lemma row_5_1_1_1 : certified 4474070711397 4305638937600 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_1 : certified 104048156079 97855430400 [43, 53] := branch (takeCase row_5_1_1_1 (capEnd (by decide)))

private lemma row_5_1 : certified 3587867451 3261847680 [29, 43, 53] := branch (takeCase row_5_1_1 (capEnd (by decide)))

private lemma row_5_2_1_1 : certified 102903626362131 99209097187200 [53] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_2_1 : certified 2393107589817 2254752208800 [43, 53] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 82520951373 75158406960 [29, 43, 53] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 155994237 135910320 [23, 29, 43, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 85007343516543 81807141461760 [53] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 319941293266811 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_1_1 : certified 1976914965501 1859253215040 [43, 53] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 68169481569 61975107168 [29, 43, 53] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6 : certified 2963890503 2582296132 [23, 29, 43, 53] := branch (takeCase row_6_1 (capEnd (by decide)))

private lemma row : certified 63 52 [19, 23, 29, 43, 53] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (capEnd (by decide))))))))
private def start : Finset ℕ := {1,3,7,9,19,21,23}
private lemma initial : band start 19 := by
  intro i lo hi
  change i+19 ≤ 83 at hi
  have u : i ≤ 64 := by omega
  interval_cases i
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{1,19},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{1,21},by decide,by decide⟩
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{1,23},by decide,by decide⟩
  · exact ⟨{1,3,21},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{1,3,23},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{7,23},by decide,by decide⟩
  · exact ⟨{1,7,23},by decide,by decide⟩
  · exact ⟨{9,23},by decide,by decide⟩
  · exact ⟨{1,9,23},by decide,by decide⟩
  · exact ⟨{1,3,7,23},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{1,7,9,21},by decide,by decide⟩
  · exact ⟨{7,9,23},by decide,by decide⟩
  · exact ⟨{19,21},by decide,by decide⟩
  · exact ⟨{1,19,21},by decide,by decide⟩
  · exact ⟨{19,23},by decide,by decide⟩
  · exact ⟨{1,19,23},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{1,21,23},by decide,by decide⟩
  · exact ⟨{1,3,19,23},by decide,by decide⟩
  · exact ⟨{3,21,23},by decide,by decide⟩
  · exact ⟨{1,3,21,23},by decide,by decide⟩
  · exact ⟨{7,19,23},by decide,by decide⟩
  · exact ⟨{1,7,19,23},by decide,by decide⟩
  · exact ⟨{7,21,23},by decide,by decide⟩
  · exact ⟨{1,7,21,23},by decide,by decide⟩
  · exact ⟨{9,21,23},by decide,by decide⟩
  · exact ⟨{1,9,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,21,23},by decide,by decide⟩
  · exact ⟨{3,9,21,23},by decide,by decide⟩
  · exact ⟨{1,3,9,21,23},by decide,by decide⟩
  · exact ⟨{7,9,19,23},by decide,by decide⟩
  · exact ⟨{1,7,9,19,23},by decide,by decide⟩
  · exact ⟨{7,9,21,23},by decide,by decide⟩
  · exact ⟨{1,7,9,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,9,19,23},by decide,by decide⟩
  · exact ⟨{19,21,23},by decide,by decide⟩
  · exact ⟨{1,19,21,23},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 9, 19, 21, 23, 29, 43, 53, 57, 63, 69, 87, 129, 133, 159, 161, 171, 203, 207, 261, 301, 371, 387, 399, 437, 477, 483, 551, 609, 667, 817, 903, 989, 1007, 1113, 1197, 1219, 1247, 1311, 1449, 1537, 1653, 1827, 2001, 2279, 2451, 2709, 2967, 3021, 3059, 3339, 3657, 3741, 3857, 3933, 4611, 4669, 4959, 5719, 6003, 6837, 6923, 7049, 7353, 8533, 8729, 8901, 9063, 9177, 10759, 10971, 11223, 11571, 12673, 13833, 14007, 15953, 17157, 18791, 20511, 20769, 21147, 23161, 23693, 25599, 26187, 27531, 28681, 29203, 32277, 34713, 35351, 38019, 42021, 43301, 47859, 51471, 52417, 56373, 62307, 63441, 66091, 69483, 71079, 76797, 78561, 86043, 87609, 88711, 96831, 106053, 114057, 129903, 131537, 143577, 157251, 162127, 165851, 169119, 198273, 200767, 204421, 208449, 213237, 247457, 258129, 262827, 266133, 303107, 318159, 366919, 389709, 394611, 462637, 471753, 486381, 497553, 544939, 594819, 602301, 613263, 671669, 742371, 798399, 909321, 995923, 1100757, 1183833, 1255729, 1387911, 1459143, 1492659, 1520093, 1634817, 1806903, 1839789, 2015007, 2227113, 2727963, 2987769, 3302271, 3767187, 3814573, 4163733, 4560279, 4701683, 4904451, 6045021, 6971461, 8790103, 8963307, 10640651, 11301561, 11443719, 13680837, 14105049, 20914383, 26370309, 28881767, 31921953, 34331157, 42315147, 62743149, 79110927, 86645301, 95765859, 202172369, 259935903, 606517107]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 1819551321 23 19 1738746279 0 0 coinsK := by decide

set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 55 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 63*19^d*23^e*29^f*43^g*53^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 63*19^d*23^e*29^f*43^g*53^h
  let D := 52*geomSum 19 d*geomSum 23 e*geomSum 29 f*geomSum 43 g*geomSum 53 h
  let m := p^a*(q^b*r^c)
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 1819551321 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 (Nat.le_self_pow hd0.ne' 19))
      (Nat.le_self_pow he.ne' 23)) (Nat.le_self_pow hf.ne' 29)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 53))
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
    exact (by decide : (10:ℕ)^21 ≤ 1819551321*55^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 55 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 55) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=9) (by decide) (by decide)).mul_left (sm (i:=7) (by decide) (by decide))).mul_left ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=29) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sigV : sig (1*N*m) = 2*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (1*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (1*N) = 2*D := by
      have base : sig 63 = 104 := by decide
      rw [show 1*N = 63*19^d*23^e*29^f*43^g*53^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (63*19^d*23^e*29^f*43^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (63*19^d*23^e*29^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (63*19^d*23^e) (29^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (63*19^d) (23^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (63) (19^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 29),
        sigSum (by norm_num : Nat.Prime 43),
        sigSum (by norm_num : Nat.Prime 53)]
      ring
    rw [sig_mul copV,sv]; unfold m; rw [sig_mul copP]
  have lim : 1*N*55^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
  obtain ⟨n1,n3,n7,n9⟩ := cert lim
  have safe : ∀ E : ℕ, 0 < E → E < 19 → 2*(1*N*m)+E = sig (1*N*m) → hits start E := by
    intro E pos lo ee
    rw [sigV] at ee
    have pm : 0 < m := by unfold m;positivity
    let V := sig (p^a)*sig (q^b*r^c)
    have eq : 2*(N*m)+E = 2*(D*V) := by unfold V;simpa only [one_mul,mul_assoc] using ee
    rcases show E=2 ∨ E=4 ∨ E=6 ∨ E=8 ∨ E=10 ∨ E=12 ∨ E=14 ∨ E=16 ∨ E=18 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (n1 m V pm top (by omega))
    · exact ⟨{1,3},by decide,by decide⟩
    · exact False.elim (n3 m V pm top (by omega))
    · exact ⟨{1,7},by decide,by decide⟩
    · exact ⟨{1,9},by decide,by decide⟩
    · exact ⟨{3,9},by decide,by decide⟩
    · exact False.elim (n7 m V pm top (by omega))
    · exact ⟨{7,9},by decide,by decide⟩
    · rcases n9 with blocked|barr
      · exact False.elim (blocked m V pm top (by omega))
      exact False.elim (disallow P Q R hp hq hr ha hb hc sum top ee.symm barr)
  let M := 19^(d-1)*23^(e-1)*29^(f-1)*43^(g-1)*53^(h-1)*m
  have en : 1*N*m = 1819551321*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel hd0,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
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
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 29) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 7 < x) : x.Coprime 7 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 7) h; omega)
  have co : (259935903*M).Coprime 7 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 1819551321*M = 259935903*M*7 := by ring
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
  closes [(3, 2, true), (7, 1, true), (19, 1, false), (23, 1, false), (29, 1, false), (43, 1, false), (53, 1, false)] 55 3 (10 ^ 21) := by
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
  have eq0 : 2 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  subst e0 e1
  intro n top hw hd
  have en : n = 63*19^e2*23^e3*29^e4*43^e5*53^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := caseJ
