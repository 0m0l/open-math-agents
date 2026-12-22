import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
    61 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+9 = D*geom p a*(1+m+j) →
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

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 9) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+9 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 61 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 1*N*61^3 < 10^21 → noGap N D 1 ∧ noGap N D 3 ∧ noGap N D 7 ∧ (noGap N D 9 ∨ ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a)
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
private lemma z_1_1_1_1_1_1_61 : safe 2213960427 2156544000 1 61 27 :=
  scan_sound 2213960427 2156544000 1 61 [(4143187447,[]),(3,[]),(5,[]),(11468478601,[(3030303,3190303)]),(3,[]),(2682172877,[]),(15515128579,[(23,0)]),(3,[]),(7,[]),(8670907573,[]),(3,[]),(63,[]),(5,[]),(3,[]),(10038962003,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(348149567,[]),(11303239789,[]),(3,[]),(7181196881,[]),(7097794663,[]),(3,[]),(171,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_61 : safe 2213960427 2156544000 2 61 27 :=
  scan_sound 2213960427 2156544000 2 61 [(742300085827,[]),(3,[]),(5,[]),(63,[]),(3,[]),(101003859787,[]),(268976345323,[]),(3,[]),(7,[]),(63,[]),(3,[]),(171,[]),(5,[]),(3,[]),(1089775980427,[]),(7,[]),(3,[]),(5,[]),(1815787121563,[]),(3,[]),(1672565830867,[]),(10280625163,[]),(3,[]),(63,[]),(63,[]),(3,[]),(136247446843,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_61 : safe 2213960427 2156544000 3 61 27 :=
  scan_sound 2213960427 2156544000 3 61 [(54293925089407,[]),(3,[]),(5,[]),(53090190167809,[]),(3,[]),(47119421707997,[]),(94286764175251,[]),(3,[]),(7,[]),(68800921584853,[]),(3,[]),(63,[]),(5,[]),(3,[]),(89178557133443,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(10948083966167,[]),(11397530233021,[]),(3,[]),(244421843182169,[]),(237236139769423,[]),(3,[]),(171,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_61 : safe 2213960427 2156544000 4 61 14 :=
  scan_sound 2213960427 2156544000 4 61 [(1803636141966187,[]),(3,[]),(5,[]),(8506109170027,[]),(3,[]),(1193538937816507,[]),(2819569130203387,[]),(3,[]),(7,[]),(4082749242743707,[]),(3,[]),(8694771663331627,[]),(5,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 2213960427 2156544000 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=27) z_1_1_1_1_1_1_61 (by decide)
  · exact block (n:=27) z_1_1_1_1_1_2_61 (by decide)
  · exact block (n:=27) z_1_1_1_1_1_3_61 (by decide)
  · exact block (n:=14) z_1_1_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_61 : safe 130623665193 127272038400 1 61 28 :=
  scan_sound 130623665193 127272038400 1 61 [(574849577333,[]),(3,[]),(5,[]),(376891580939,[]),(3,[]),(10689284503,[]),(535756805081,[]),(3,[]),(7,[]),(605333047247,[]),(3,[]),(63,[]),(5,[]),(3,[]),(211590659017,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(159568632013,[]),(1247412625271,[]),(3,[]),(406750879459,[]),(1131523426757,[]),(3,[]),(171,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_61 : safe 130623665193 127272038400 2 61 28 :=
  scan_sound 130623665193 127272038400 2 61 [(50698700652953,[]),(3,[]),(5,[]),(63,[]),(3,[]),(58660410655793,[]),(41542191118097,[]),(3,[]),(7,[]),(63,[]),(3,[]),(171,[]),(5,[]),(3,[]),(109647794624753,[]),(7,[]),(3,[]),(5,[]),(24171451649057,[]),(3,[]),(63577393392713,[]),(11685853638257,[]),(3,[]),(63,[]),(63,[]),(3,[]),(3261071378177,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_61 : safe 130623665193 127272038400 3 61 17 :=
  scan_sound 130623665193 127272038400 3 61 [(2883838373138573,[]),(3,[]),(5,[]),(2287342659147251,[]),(3,[]),(1303554505354183,[]),(2885548004094089,[]),(3,[]),(7,[]),(5449542389829167,[]),(3,[]),(63,[]),(5,[]),(3,[]),(3504436166425177,[]),(7,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 130623665193 127272038400 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=28) z_1_1_1_1_2_1_61 (by decide)
  · exact block (n:=28) z_1_1_1_1_2_2_61 (by decide)
  · exact block (n:=17) z_1_1_1_1_2_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 37524753 35942400 [59] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 189288981907 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 38246319284873 (by decide))⟩) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_61 : safe 104056140069 101402496000 1 61 28 :=
  scan_sound 104056140069 101402496000 1 61 [(549,[]),(3,[]),(5,[]),(638760746183,[]),(3,[]),(574210141891,[]),(516188731757,[]),(3,[]),(7,[]),(409953338459,[]),(3,[]),(63,[]),(5,[]),(3,[]),(98041925149,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(196162418161,[]),(65026033187,[]),(3,[]),(327947479423,[]),(285751833929,[]),(3,[]),(171,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_61 : safe 104056140069 101402496000 2 61 28 :=
  scan_sound 104056140069 101402496000 2 61 [(549,[]),(3,[]),(5,[]),(63,[]),(3,[]),(1328858944421,[]),(2250118984709,[]),(3,[]),(7,[]),(63,[]),(3,[]),(171,[]),(5,[]),(3,[]),(77337531805541,[]),(7,[]),(3,[]),(5,[]),(42440675820629,[]),(3,[]),(38670205564061,[]),(39737611379429,[]),(3,[]),(63,[]),(63,[]),(3,[]),(141961235058869,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_61 : safe 104056140069 101402496000 3 61 20 :=
  scan_sound 104056140069 101402496000 3 61 [(549,[]),(3,[]),(5,[]),(1913006728144847,[]),(3,[]),(445111087196851,[]),(3075444899527133,[]),(3,[]),(7,[]),(4648529938736699,[]),(3,[]),(63,[]),(5,[]),(3,[]),(1580135866546669,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 104056140069 101402496000 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=28) z_1_1_1_2_1_1_61 (by decide)
  · exact block (n:=28) z_1_1_1_2_1_2_61 (by decide)
  · exact block (n:=20) z_1_1_1_2_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 1763663391 1690041600 [59] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 409328228079 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 28696399676381 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_3 : certified 82892179377 79432704000 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 259316659963 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 8799136315457 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_1_4 : certified 3895932430719 3733337836800 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 8046440323829 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_1 : certified 798399 748800 [47, 59] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_61 : safe 64204852383 62611660800 1 61 30 :=
  scan_sound 64204852383 62611660800 1 61 [(27567057443,[]),(3,[]),(5,[]),(603,[]),(3,[]),(296079392113,[]),(2450830751,[]),(3,[]),(7,[]),(113926556537,[]),(3,[]),(63,[]),(5,[]),(3,[]),(347351452207,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(71339904523,[]),(43613188241,[]),(3,[]),(606072891589,[]),(547849937747,[]),(3,[]),(171,[]),(5,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_61 : safe 64204852383 62611660800 2 61 30 :=
  scan_sound 64204852383 62611660800 2 61 [(20895183428063,[]),(3,[]),(5,[]),(4221,[]),(3,[]),(20179136596103,[]),(26798014994087,[]),(3,[]),(7,[]),(63,[]),(3,[]),(171,[]),(5,[]),(3,[]),(24104936721863,[]),(7,[]),(3,[]),(5,[]),(16063805447447,[]),(3,[]),(18737986287023,[]),(20568860568647,[]),(3,[]),(63,[]),(63,[]),(3,[]),(33964948640567,[]),(5,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_61 : safe 64204852383 62611660800 3 61 25 :=
  scan_sound 64204852383 62611660800 3 61 [(70196172843083,[]),(3,[]),(5,[]),(603,[]),(3,[]),(1275225081427393,[]),(1626747965374319,[]),(3,[]),(7,[]),(1671898589112857,[]),(3,[]),(63,[]),(5,[]),(3,[]),(4053783999265567,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(612849993185923,[]),(4559046105180449,[]),(3,[]),(2551578213207661,[]),(7325501126788187,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 64204852383 62611660800 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=30) z_1_1_2_1_1_1_61 (by decide)
  · exact block (n:=30) z_1_1_2_1_1_2_61 (by decide)
  · exact block (n:=25) z_1_1_2_1_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 1088217837 1043527680 [59] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 304055728277 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 11040951971183 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_2_2 : certified 51146238339 49067541120 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 222873413209 (by decide))⟩) (takeCase (fun _ => ⟨quick 3 (by decide), quick 19317699337897 (by decide), quick 3 (by decide), Or.inl (quick 19317699337897 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_2_3 : certified 2403873201933 2306196172800 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 7330750355447 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_2 : certified 23153571 21740160 [47, 59] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (capEnd (by decide)))))

private lemma row_1_1_3_1 : certified 31558317273 30263500800 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 102513693187 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 6030728421593 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_3_2 : certified 1483240911831 1423015027200 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 3430971392621 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_3_3 : certified 69712322856057 66882336768000 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 303119032951843 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_3 : certified 671453559 630489600 [47, 59] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 915191200917 877642721280 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 4881192403103 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 205239569026797 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 43013986443099 41267492123520 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 84112729352849 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_4 : certified 19472153211 18284223360 [47, 59] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 26540544826593 25451640115200 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 135635545923307 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_5 : certified 564692443119 530242502400 [47, 59] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 27531 24960 [29, 47, 59] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

private lemma row_1_2_1_1 : certified 863069319 828172800 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_2 : certified 40564257993 38941375200 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_1_3 : certified 1906520125671 1830261888000 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_1 : certified 18363177 17253600 [47, 59] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (capEnd (by decide)))))

private lemma row_1_2_2_1 : certified 25029010251 24044616960 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_2_2 : certified 1176363481797 1130597926640 [59] := branch (takeCase (fun _ => ⟨quick 21 (by decide), quick 21 (by decide), quick 21 (by decide), Or.inl (quick 21 (by decide))⟩) (takeCase (fun _ => ⟨quick 7 (by decide), quick 7 (by decide), quick 166999537472451 (by decide), Or.inl (quick 7 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 55289083644459 53138603481600 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_2 : certified 532532133 500929520 [47, 59] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 725841297279 697321497600 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 34114540972113 32788637918400 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_3 : certified 15443431857 14527531200 [47, 59] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 21049397621091 20222351036160 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_4 : certified 447859523853 421298979920 [47, 59] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2 : certified 633213 575120 [29, 47, 59] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (capEnd (by decide))))))

private lemma row_1_3_1_1 : certified 19850594337 19049472000 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 24780890923 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 6408289298897 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 200952400202083 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 932977933839 895722048000 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 3132262701509 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 216804329943551 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 43849962890433 42099333120000 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 111766859471947 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_1 : certified 422353071 396864000 [47, 59] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 575667235773 553069670400 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 347102387687 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 43553609869893 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 27056360081331 26005796793600 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 70393018802121 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_2 : certified 12248239059 11522284800 [47, 59] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 16694349837417 16039655424000 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 106610478792403 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_3 : certified 355198932711 334159488000 [47, 59] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3 : certified 14563899 13228800 [29, 47, 59] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_1 : certified 456563669751 438139353600 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 2911824076301 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 10906297610839 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 21458492478297 20601677522400 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 127534092945283 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_4_1 : certified 9714120633 9127903200 [47, 59] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 13240346422779 12720645899520 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 51314029947569 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_4_2 : certified 281709498357 265013456240 [47, 59] := branch (takeCase row_1_4_2_1 (capEnd (by decide)))

private lemma row_1_4 : certified 334969677 304263440 [29, 47, 59] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (capEnd (by decide))))

private lemma row_1_5_1_1 : certified 10500964404273 10077206630400 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_5_1 : certified 223424774559 209941804800 [47, 59] := branch (takeCase row_1_5_1_1 (capEnd (by decide)))

private lemma row_1_5 : certified 7704302571 6998060160 [29, 47, 59] := branch (takeCase row_1_5_1 (capEnd (by decide)))

private lemma row_1 : certified 1197 1040 [23, 29, 47, 59] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_61 : safe 42065248113 41082163200 1 61 34 :=
  scan_sound 42065248113 41082163200 1 61 [(263094470413,[]),(3,[]),(5,[]),(293764952179,[]),(3,[]),(184378125983,[]),(186204962641,[]),(3,[]),(7,[]),(4845119767,[]),(3,[]),(63,[]),(5,[]),(3,[]),(107390796737,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(188727273893,[]),(456107445631,[]),(3,[]),(228313308299,[]),(458304966877,[]),(3,[]),(171,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1143,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_61 : safe 42065248113 41082163200 2 61 34 :=
  scan_sound 42065248113 41082163200 2 61 [(4750313090833,[]),(3,[]),(5,[]),(63,[]),(3,[]),(7894679728873,[]),(9649042863817,[]),(3,[]),(7,[]),(63,[]),(3,[]),(171,[]),(5,[]),(3,[]),(33573950456233,[]),(7,[]),(3,[]),(5,[]),(18451688146777,[]),(3,[]),(46195439280193,[]),(1615052884777,[]),(3,[]),(63,[]),(63,[]),(3,[]),(27521848042297,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1143,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_61 : safe 42065248113 41082163200 3 61 29 :=
  scan_sound 42065248113 41082163200 3 61 [(600477376017253,[]),(3,[]),(5,[]),(1221670947184411,[]),(3,[]),(372400905866063,[]),(1274123450483329,[]),(3,[]),(7,[]),(1856063945888887,[]),(3,[]),(63,[]),(5,[]),(3,[]),(2489537041068497,[]),(7,[]),(3,[]),(5,[]),(63,[]),(3,[]),(1873947335531693,[]),(2456754167410159,[]),(3,[]),(2562682481514851,[]),(5734667440760917,[]),(3,[]),(171,[]),(5,[]),(3,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 42065248113 41082163200 [] := by
  intro _
  refine ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inr ?_⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=34) z_2_1_1_1_1_1_61 (by decide)
  · exact block (n:=34) z_2_1_1_1_1_2_61 (by decide)
  · exact block (n:=29) z_2_1_1_1_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 712970307 684702720 [59] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 128922953147 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 5514430157953 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_1_2 : certified 33509604429 32195292480 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 60577099319 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 1353168383221 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_1_3 : certified 1574951408163 1513193011200 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 7522129107577 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_1_4 : certified 74022716183661 71120085791040 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 105873916459991 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_1 : certified 15169581 14264640 [47, 59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

private lemma row_2_1_2_1 : certified 20676138903 19879202304 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 46342583597 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 6558114430903 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 276859413201077 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 971778528441 934736658336 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 5365257166051 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 234561969858521 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 45673590836727 43933037091840 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 287244265196813 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_2 : certified 439917849 414150048 [47, 59] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 599608028187 576519690240 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 3583390753873 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 220064340695267 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 28181577324789 27108436268160 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 10366369215359 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_3 : certified 12757617621 12010826880 [47, 59] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 17388632817423 16719093840384 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 61676498112197 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_4 : certified 369970911009 348314455008 [47, 59] := branch (takeCase row_2_1_4_1 (capEnd (by decide)))

private lemma row_2_1 : certified 523089 475488 [29, 47, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_1_1 : certified 16398317061 15776691840 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 770720901867 741833197560 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 36223882387749 34866488966400 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_1 : certified 348900363 328681080 [47, 59] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 475551194769 458049953088 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 22350906154143 21537890502492 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_2 : certified 10118110527 9542707356 [47, 59] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 13790984648301 13283974529280 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_3 : certified 293425205283 276749469360 [47, 59] := branch (takeCase row_2_2_3_1 (capEnd (by decide)))

private lemma row_2_2 : certified 12031047 10956036 [29, 47, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_1 : certified 377161292403 362892441600 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 490240705417 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 74457982993163 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 17726580742941 17063505014400 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 1799155808711 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_3_1 : certified 8024708349 7560259200 [47, 59] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (capEnd (by decide))))

private lemma row_2_3_2_1 : certified 10937677479687 10535977221120 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 27652346113373 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_3_2 : certified 232716542121 219499525440 [47, 59] := branch (takeCase row_2_3_2_1 (capEnd (by decide)))

private lemma row_2_3 : certified 276714081 252008640 [29, 47, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (capEnd (by decide))))

private lemma row_2_4_1_1 : certified 8674709725269 8346554686080 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 45289293974879 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_4_1 : certified 184568292027 173886555960 [47, 59] := branch (takeCase row_2_4_1_1 (capEnd (by decide)))

private lemma row_2_4 : certified 6364423863 5796218532 [29, 47, 59] := branch (takeCase row_2_4_1 (capEnd (by decide)))

private lemma row_2 : certified 22743 19812 [23, 29, 47, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (capEnd (by decide))))))

private lemma row_3_1_1_1 : certified 13546435833 13011148800 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 67362461347 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 650253493433 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 142231723250587 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 636682484151 611795059200 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 2804328445901 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 75945835180439 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 29924076755097 28754638848000 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 141853005350083 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_1 : certified 288222039 271065600 [47, 59] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 392846639157 377757020160 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 1994972804543 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 36815679790157 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 18463792040379 17762449885440 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 110468280128369 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_2 : certified 8358439131 7869937920 [47, 59] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (capEnd (by decide))))

private lemma row_3_1_3_1 : certified 11392552535553 10955387289600 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 24919189053067 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_3 : certified 242394734799 228237235200 [47, 59] := branch (takeCase row_3_1_3_1 (capEnd (by decide)))

private lemma row_3_1 : certified 9938691 9035520 [29, 47, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (capEnd (by decide)))))

private lemma row_3_2_1_1 : certified 311568024159 299798553600 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 14643697135473 14096777822400 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_1 : certified 6629106897 6245803200 [47, 59] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (capEnd (by decide))))

private lemma row_3_2_2_1 : certified 9035472700611 8704151339520 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_2 : certified 192244100013 181336486240 [47, 59] := branch (takeCase row_3_2_2_1 (capEnd (by decide)))

private lemma row_3_2 : certified 228589893 208193440 [29, 47, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (capEnd (by decide))))

private lemma row_3_3_1_1 : certified 7166064555657 6895908864000 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 24924798851443 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_3_1 : certified 152469458631 143664768000 [47, 59] := branch (takeCase row_3_3_1_1 (capEnd (by decide)))

private lemma row_3_3 : certified 5257567539 4788825600 [29, 47, 59] := branch (takeCase row_3_3_1 (capEnd (by decide)))

private lemma row_3 : certified 432117 376480 [23, 29, 47, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (capEnd (by decide)))))

private lemma row_4_1_1_1 : certified 257382280827 247213624320 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 911777681713 (by decide))⟩) (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 19158447841667 (by decide))⟩) (capEnd (by decide))))

private lemma row_4_1_1_2 : certified 12096967198869 11624190626880 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 62467138987679 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_1_1 : certified 5476218741 5150283840 [47, 59] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (capEnd (by decide))))

private lemma row_4_1_2_1 : certified 7464086143983 7177435559424 [59] := branch (takeCase (fun _ => ⟨quick 9 (by decide), quick 9 (by decide), quick 9 (by decide), Or.inl (quick 37689368869157 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_1_2 : certified 158810343489 149529907488 [47, 59] := branch (takeCase row_4_1_2_1 (capEnd (by decide)))

private lemma row_4_1 : certified 188835129 171676128 [29, 47, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (capEnd (by decide))))

private lemma row_4_2_1_1 : certified 5919792459021 5696213927040 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_1 : certified 125953031043 118671123480 [47, 59] := branch (takeCase row_4_2_1_1 (capEnd (by decide)))

private lemma row_4_2 : certified 4343207967 3955704116 [29, 47, 59] := branch (takeCase row_4_2_1 (capEnd (by decide)))

private lemma row_4 : certified 8210223 7153172 [23, 29, 47, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (capEnd (by decide))))

private lemma row_5_1_1_1 : certified 4890263335713 4697060659200 [59] := branch (takeCase (fun _ => ⟨quick 63 (by decide), quick 63 (by decide), quick 63 (by decide), Or.inl (quick 63 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_1 : certified 104048156079 97855430400 [47, 59] := branch (takeCase row_5_1_1_1 (capEnd (by decide)))

private lemma row_5_1 : certified 3587867451 3261847680 [29, 47, 59] := branch (takeCase row_5_1_1 (capEnd (by decide)))

private lemma row_5 : certified 155994237 135910320 [23, 29, 47, 59] := branch (takeCase row_5_1 (capEnd (by decide)))

private lemma row : certified 63 52 [19, 23, 29, 47, 59] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (capEnd (by decide)))))))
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

private def coinsK : List ℕ := [1, 3, 7, 9, 19, 21, 23, 29, 47, 57, 59, 63, 69, 87, 133, 141, 161, 171, 177, 203, 207, 261, 329, 399, 413, 423, 437, 483, 531, 551, 609, 667, 893, 987, 1081, 1121, 1197, 1239, 1311, 1357, 1363, 1449, 1653, 1711, 1827, 2001, 2679, 2773, 2961, 3059, 3243, 3363, 3717, 3857, 3933, 4071, 4089, 4669, 4959, 5133, 6003, 6251, 7567, 7847, 8037, 8319, 9177, 9499, 9541, 9729, 10089, 11571, 11977, 12213, 12267, 12673, 14007, 15399, 18753, 19411, 20539, 22701, 23541, 24957, 25783, 25897, 27531, 28497, 28623, 31349, 32509, 34713, 35931, 38019, 39353, 42021, 52687, 56259, 58233, 61617, 63779, 68103, 70623, 77349, 77691, 80417, 85491, 85869, 88711, 94047, 97527, 107793, 114057, 118059, 143773, 158061, 174699, 180481, 181279, 184851, 191337, 219443, 227563, 232047, 233073, 241251, 266133, 275471, 282141, 292581, 354177, 368809, 431319, 446453, 474183, 541443, 543837, 562919, 574011, 595631, 658329, 682689, 723753, 747707, 798399, 826413, 1106427, 1211801, 1293957, 1339359, 1527923, 1624329, 1631511, 1688757, 1786893, 1849591, 1974987, 2048067, 2243121, 2479239, 3319281, 3635403, 4018077, 4169417, 4583769, 5066271, 5233949, 5360679, 5548773, 6729363, 8482607, 10695461, 10906209, 12508251, 12947137, 13751307, 15701847, 16646319, 25447821, 32086383, 35142229, 37524753, 38841411, 47105541, 76343463, 96259149, 105426687, 116524233, 245995603, 316280061, 737986809]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 2213960427 23 19 2099127573 0 0 coinsK := by decide

set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 61 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 63*19^d*23^e*29^f*47^g*59^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 63*19^d*23^e*29^f*47^g*59^h
  let D := 52*geomSum 19 d*geomSum 23 e*geomSum 29 f*geomSum 47 g*geomSum 59 h
  let m := p^a*(q^b*r^c)
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 2213960427 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 (Nat.le_self_pow hd0.ne' 19))
      (Nat.le_self_pow he.ne' 23)) (Nat.le_self_pow hf.ne' 29)) (Nat.le_self_pow hg.ne' 47)) (Nat.le_self_pow hh.ne' 59))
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
    exact (by decide : (10:ℕ)^21 ≤ 2213960427*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=9) (by decide) (by decide)).mul_left (sm (i:=7) (by decide) (by decide))).mul_left ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=29) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=47) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sigV : sig (1*N*m) = 2*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (1*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (1*N) = 2*D := by
      have base : sig 63 = 104 := by decide
      rw [show 1*N = 63*19^d*23^e*29^f*47^g*59^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (63*19^d*23^e*29^f*47^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (63*19^d*23^e*29^f) (47^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (63*19^d*23^e) (29^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (63*19^d) (23^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
        sig_mul (show Nat.Coprime (63) (19^d) by apply Nat.Coprime.pow_right; exact (by decide)),
        base,
        sigSum (by norm_num : Nat.Prime 19),
        sigSum (by norm_num : Nat.Prime 23),
        sigSum (by norm_num : Nat.Prime 29),
        sigSum (by norm_num : Nat.Prime 47),
        sigSum (by norm_num : Nat.Prime 59)]
      ring
    rw [sig_mul copV,sv]; unfold m; rw [sig_mul copP]
  have lim : 1*N*61^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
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
  let M := 19^(d-1)*23^(e-1)*29^(f-1)*47^(g-1)*59^(h-1)*m
  have en : 1*N*m = 2213960427*M := by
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
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 29) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 7 < x) : x.Coprime 7 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 7) h; omega)
  have co : (316280061*M).Coprime 7 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 2213960427*M = 316280061*M*7 := by ring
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
  closes [(3, 2, true), (7, 1, true), (19, 1, false), (23, 1, false), (29, 1, false), (47, 1, false), (59, 1, false)] 61 3 (10 ^ 21) := by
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
  have en : n = 63*19^e2*23^e3*29^e4*47^e5*59^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := caseJ
