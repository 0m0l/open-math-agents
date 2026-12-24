import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
    decide ((1 < x ∧ x < p ∧ x ∣ n) ∨ (A*n+5 < M*(1+n)) ∨ (rules n ((A*n+5)/M-(1+n)) x y )) &&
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
    55 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 55 n)
    (cap : 10^21 ≤ 3*(N*(55+2*n)^a)*(55+2*n)^2 ∨
      D*(55+2*n)^3 ≤ N*(54+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 55+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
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

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 55 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (sum : a+b+c ≤ 7)
    (top : 3*N*(p^a*(q^b*r^c)) < 10^21)
    (eq : 6*D*(sig (p^a)*sig (q^b*r^c)) = 2*(3*N*(p^a*(q^b*r^c)))+30)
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
  | [] => 3*N*55^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*55^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*55^3) :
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
private lemma z_1_1_1_1_1_1_55 : safe 132284555 127733760 1 55 16 :=
  scan_sound 132284555 127733760 1 55 [(5,[]),(3,[]),(1023993629,[(4030304,4130403),(2020202,2190402),(5050703,3130403),(2020202,2190402),(3040404,4190404),(17,0),(8030309,9190403),(2020202,2130402),(4040403,3130403),(2020202,2130402),(13,0),(2020202,2130402),(4030304,4130403),(2020202,2130402),(5050503,3190403),(37,0),(3040404,4190404),(2020202,2190402),(9030308,8130403),(2020202,2190402),(41,0),(23,0),(17,0),(13,0),(29,0),(2020202,2130402),(7050703,3130403),(2020202,2310402)]),(722388571,[(2020202,2070302),(3030303,3070303),(2020202,2070302),(5,0),(2020202,2070302),(3030303,3070303),(37,0),(17,0),(5,0),(43,0),(13,0),(3030303,3070303),(2020202,2070302),(5,0),(19,0),(5041104,4070304),(2020202,2070302),(3030303,3070303),(5,0),(3030303,3070303),(2020202,2070302),(4070405,5070305),(2020202,2070302),(5,0),(17,0),(3030303,3070303)]),(3,[]),(5,[]),(1412660773,[(13,0),(3030303,3130303),(5,0),(23,0),(2020202,2130302),(3030303,3130303),(41,0),(5,0),(29,0),(7070508,8130307),(2020202,2190302),(3030303,3190303),(5,0),(13,0),(37,0),(4040404,4190304),(2020202,2190302),(5,0),(19,0),(3030303,3130303),(61,0),(5050807,5130307)]),(3,[]),(1606532441,[(2020202,2070402),(4040403,3070403),(2020202,2070402),(5,0),(2020202,2070402),(4030304,4070403),(17,0),(5070503,3070403),(5,0),(53,0),(2020202,2070402),(5030305,5070403),(23,0),(5,0),(29,0),(3080805,5070405),(13,0),(59,0),(5,0),(7110903,3070403)]),(1022186551,[(2020202,2090302),(5,0),(71,0),(13,0),(2020202,2090302),(3030303,3090303),(5,0),(17,0),(2020202,2090302),(47,0),(2020202,2090302),(5,0),(2020202,2090302),(5040504,4090304),(19,0),(3030303,3090303),(5,0),(3030303,3090303)]),(3,[]),(7,[]),(1676676769,[(3030303,3070303),(13,0),(17,0),(2020202,2070302),(3030303,3070303),(23,0),(3030303,3070303),(2020202,2070302),(8070807,7070307),(71,0),(3030303,3070303),(2020202,2070302),(3030303,3070303),(2020202,2070302),(13,0),(2020202,2070302)]),(3,[]),(1097249717,[(53,0),(23,0),(3040404,4070404),(5,0),(31,0),(2020202,2070402),(19,0),(2020202,2070402),(5,0),(2020202,2070402),(4030304,4070403),(13,0),(5050703,3070403),(5,0)]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_55 : safe 132284555 127733760 2 55 16 :=
  scan_sound 132284555 127733760 2 55 [(5,[]),(3,[]),(34303694983,[]),(65,[]),(3,[]),(5,[]),(94100239735,[]),(3,[]),(36900263263,[]),(2492387455,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_55 : safe 132284555 127733760 3 55 16 :=
  scan_sound 132284555 127733760 3 55 [(5,[]),(3,[]),(1931051610149,[]),(2729713472707,[]),(3,[]),(5,[]),(7128777469117,[]),(3,[]),(4102059750953,[]),(65,[]),(3,[]),(7,[]),(966431972929,[]),(3,[]),(3445,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_55 : safe 132284555 127733760 4 55 16 :=
  scan_sound 132284555 127733760 4 55 [(5,[]),(3,[]),(277617223797535,[]),(115689169463551,[]),(3,[]),(5,[]),(323633790357247,[]),(3,[]),(160244569079311,[]),(61665112716367,[]),(3,[]),(7,[]),(248115756209263,[]),(3,[]),(16690024120255,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_5_55 : safe 132284555 127733760 5 55 3 :=
  scan_sound 132284555 127733760 5 55 [(5,[]),(3,[]),(11426723326236269,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 132284555 127733760 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=16) z_1_1_1_1_1_1_55 (by decide)
  · exact block (n:=16) z_1_1_1_1_1_2_55 (by decide)
  · exact block (n:=16) z_1_1_1_1_1_3_55 (by decide)
  · exact block (n:=16) z_1_1_1_1_1_4_55 (by decide)
  · exact block (n:=3) z_1_1_1_1_1_5_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_55 : safe 7011081415 6772254720 1 55 17 :=
  scan_sound 7011081415 6772254720 1 55 [(5,[]),(3,[]),(18874644553,[]),(48186949199,[]),(3,[]),(5,[]),(33036092465,[]),(3,[]),(13853193493,[]),(26795513915,[]),(3,[]),(7,[]),(1751890493,[]),(3,[]),(57085719937,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_55 : safe 7011081415 6772254720 2 55 17 :=
  scan_sound 7011081415 6772254720 2 55 [(5,[]),(3,[]),(3217324555595,[]),(65,[]),(3,[]),(5,[]),(110951582843,[]),(3,[]),(3548627667395,[]),(4741891626083,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_55 : safe 7011081415 6772254720 3 55 17 :=
  scan_sound 7011081415 6772254720 3 55 [(5,[]),(3,[]),(136807083707953,[]),(200119935356951,[]),(3,[]),(5,[]),(134330440227689,[]),(3,[]),(269521620567205,[]),(65,[]),(3,[]),(7,[]),(25193525722973,[]),(3,[]),(3445,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_4_55 : safe 7011081415 6772254720 4 55 3 :=
  scan_sound 7011081415 6772254720 4 55 [(5,[]),(3,[]),(5398857407785091,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 7011081415 6772254720 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=17) z_1_1_1_1_2_1_55 (by decide)
  · exact block (n:=17) z_1_1_1_1_2_2_55 (by decide)
  · exact block (n:=17) z_1_1_1_1_2_3_55 (by decide)
  · exact block (n:=3) z_1_1_1_1_2_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 2495935 2365440 [53] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 21020501479 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1920298776875 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 149422316806111 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_55 : safe 6217374085 6006147840 1 55 17 :=
  scan_sound 6217374085 6006147840 1 55 [(5,[]),(3,[]),(33529477747,[]),(305,[]),(3,[]),(5,[]),(73559089643,[]),(3,[]),(84506419447,[]),(35853333113,[]),(3,[]),(7,[]),(9531456047,[]),(3,[]),(65689097563,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_55 : safe 6217374085 6006147840 2 55 17 :=
  scan_sound 6217374085 6006147840 2 55 [(5,[]),(3,[]),(3295541001257,[]),(3965,[]),(3,[]),(5,[]),(4862599460153,[]),(3,[]),(2367240268241,[]),(3738585915569,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_55 : safe 6217374085 6006147840 3 55 17 :=
  scan_sound 6217374085 6006147840 3 55 [(5,[]),(3,[]),(147728036297707,[]),(305,[]),(3,[]),(5,[]),(94528806945491,[]),(3,[]),(169405086302503,[]),(65,[]),(3,[]),(7,[]),(68431245671567,[]),(3,[]),(3445,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_4_55 : safe 6217374085 6006147840 4 55 4 :=
  scan_sound 6217374085 6006147840 4 55 [(5,[]),(3,[]),(7003419391306769,[]),(305,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 6217374085 6006147840 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=17) z_1_1_1_2_1_1_55 (by decide)
  · exact block (n:=17) z_1_1_1_2_1_2_55 (by decide)
  · exact block (n:=17) z_1_1_1_2_1_3_55 (by decide)
  · exact block (n:=4) z_1_1_1_2_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 117308945 111224960 [53] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 29911809309 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1440088591817 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 123301639257029 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 5513520415 5227622400 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 259135459505 245698302080 [53] := branch (takeCase (fun _ _ _ _ => wide 1794068607713 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 72614055948925 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 12179366596735 11547820247040 [53] := branch (takeCase (fun _ _ _ _ => wide 35419699039471 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 53105 49280 [47, 53] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_55 : safe 5688235865 5495454720 1 55 17 :=
  scan_sound 5688235865 5495454720 1 55 [(5,[]),(3,[]),(45807860183,[]),(25026826897,[]),(3,[]),(5,[]),(55495877359,[]),(3,[]),(72803152523,[]),(60570438181,[]),(3,[]),(7,[]),(54523247203,[]),(3,[]),(59734920095,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_55 : safe 5688235865 5495454720 2 55 17 :=
  scan_sound 5688235865 5495454720 2 55 [(5,[]),(3,[]),(3139537967893,[]),(65,[]),(3,[]),(5,[]),(3898204784101,[]),(3,[]),(2765084319133,[]),(134512314109,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_55 : safe 5688235865 5495454720 3 55 17 :=
  scan_sound 5688235865 5495454720 3 55 [(5,[]),(3,[]),(175070423906543,[]),(208401475037641,[]),(3,[]),(5,[]),(59576384621239,[]),(3,[]),(299155198485755,[]),(65,[]),(3,[]),(7,[]),(335973228001603,[]),(3,[]),(3445,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_4_55 : safe 5688235865 5495454720 4 55 4 :=
  scan_sound 5688235865 5495454720 4 55 [(5,[]),(3,[]),(11230883365221085,[]),(7321317417132157,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 5688235865 5495454720 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=17) z_1_1_2_1_1_1_55 (by decide)
  · exact block (n:=17) z_1_1_2_1_1_2_55 (by decide)
  · exact block (n:=17) z_1_1_2_1_1_3_55 (by decide)
  · exact block (n:=4) z_1_1_2_1_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 107325205 101767680 [53] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => wide 43186346489 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 868754896693 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 147457841874689 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 5044284635 4785201120 [53] := branch (takeCase (fun _ _ _ _ => wide 10743887555 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2565359432983 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 115651747466459 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 237081377845 224906572800 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 11142824758715 10570611041760 [53] := branch (takeCase (fun _ _ _ _ => wide 89149951661411 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 2283515 2120160 [47, 53] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_1 : certified 4614983815 4376064000 [53] := branch (takeCase (fun _ _ _ _ => wide 28761233959 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 229650257003 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 35043758200351 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 216904239305 205766176000 [53] := branch (takeCase (fun _ _ _ _ => wide 1612991343497 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8636118812549 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 10194499247335 9671101440000 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 98191145 91168000 [47, 53] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 198444304045 188170805760 [53] := branch (takeCase (fun _ _ _ _ => wide 1463056659445 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 34937904821441 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 9326882290115 8847948095840 [53] := branch (takeCase (fun _ _ _ _ => wide 16775528033819 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 4222219235 3920225120 [47, 53] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 8533105073935 8091344701440 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 181555427105 168569681280 [47, 53] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [43, 47, 53] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_55 : safe 2513406545 2433328128 1 55 20 :=
  scan_sound 2513406545 2433328128 1 55 [(5,[]),(3,[]),(23538082319,[]),(100553060761,[]),(3,[]),(5,[]),(158591946727,[]),(3,[]),(118263829091,[]),(67090493389,[]),(3,[]),(7,[]),(36552873211,[]),(3,[]),(56134215191,[]),(5,[]),(3,[]),(37749917309,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_55 : safe 2513406545 2433328128 2 55 20 :=
  scan_sound 2513406545 2433328128 2 55 [(5,[]),(3,[]),(1518218302525,[]),(13,[]),(3,[]),(5,[]),(7716017209741,[]),(3,[]),(9312093188869,[]),(7637136045925,[]),(3,[]),(7,[]),(43,[]),(3,[]),(19,[]),(5,[]),(3,[]),(8189803641541,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_55 : safe 2513406545 2433328128 3 55 20 :=
  scan_sound 2513406545 2433328128 3 55 [(5,[]),(3,[]),(53473908573671,[]),(47460973260433,[]),(3,[]),(5,[]),(58854180076015,[]),(3,[]),(330422102741075,[]),(65,[]),(3,[]),(7,[]),(229912332106459,[]),(3,[]),(3445,[]),(5,[]),(3,[]),(7541722681421,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_4_55 : safe 2513406545 2433328128 4 55 9 :=
  scan_sound 2513406545 2433328128 4 55 [(5,[]),(3,[]),(17441643572013637,[]),(1737902357852389,[]),(3,[]),(5,[]),(28594762536639205,[]),(3,[]),(5168680949954965,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 2513406545 2433328128 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=20) z_1_2_1_1_1_1_55 (by decide)
  · exact block (n:=20) z_1_2_1_1_1_2_55 (by decide)
  · exact block (n:=20) z_1_2_1_1_1_3_55 (by decide)
  · exact block (n:=9) z_1_2_1_1_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 47422765 45061632 [53] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 101543268929 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 939618714973 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 254013279884681 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 2228869955 2118835488 [53] := branch (takeCase (fun _ _ _ _ => wide 38635034843 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5442658078639 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 57502944482483 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 104756887885 99586206720 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 4923573730595 4680552654624 [53] := branch (takeCase (fun _ _ _ _ => wide 3620841872891 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 1008995 938784 [47, 53] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 2039178895 1938674304 [53] := branch (takeCase (fun _ _ _ _ => wide 27187992799 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4603474460099 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 58181647726231 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 95841408065 91158081336 [53] := branch (takeCase (fun _ _ _ _ => wide 4643620929233 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 92934701275645 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 4504546179055 4284470211840 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 43386785 40389048 [47, 53] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 87684692485 83364019200 [53] := branch (takeCase (fun _ _ _ _ => wide 334831634461 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 44053663254857 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 4121180546795 3919845652800 [53] := branch (takeCase (fun _ _ _ _ => wide 14289908092403 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 1865631755 1736750400 [47, 53] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 3770441776855 3584653849728 [53] := branch (takeCase (fun _ _ _ _ => wide 83051414968279 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 80222165465 74680288536 [47, 53] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [43, 47, 53] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_55 : safe 47754724355 46239621120 1 55 20 :=
  scan_sound 47754724355 46239621120 1 55 [(5,[]),(3,[]),(346692783509,[]),(378988137763,[]),(3,[]),(5,[]),(204259607389,[]),(3,[]),(267777437297,[]),(204193420447,[]),(3,[]),(7,[]),(631180674169,[]),(3,[]),(332015422061,[]),(5,[]),(3,[]),(628841609519,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_55 : safe 47754724355 46239621120 2 55 20 :=
  scan_sound 47754724355 46239621120 2 55 [(5,[]),(3,[]),(30905698892911,[]),(65,[]),(3,[]),(5,[]),(7823065768927,[]),(3,[]),(22147339931527,[]),(33690578124199,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(36418013672647,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_55 : safe 47754724355 46239621120 3 55 20 :=
  scan_sound 47754724355 46239621120 3 55 [(5,[]),(3,[]),(1442180381517149,[]),(946206670631755,[]),(3,[]),(5,[]),(152302121521717,[]),(3,[]),(3169358956099265,[]),(65,[]),(3,[]),(7,[]),(4324881883939609,[]),(3,[]),(3445,[]),(5,[]),(3,[]),(6124723460397599,[]),(7,[]),(3,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 47754724355 46239621120 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=20) z_1_3_1_1_1_1_55 (by decide)
  · exact block (n:=20) z_1_3_1_1_1_2_55 (by decide)
  · exact block (n:=20) z_1_3_1_1_1_3_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 901032535 856289280 [53] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 485907141851 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 19716652913359 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 42348529145 40263435520 [53] := branch (takeCase (fun _ _ _ _ => wide 101624837465 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7195701908501 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 1990380869815 1892399308800 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 19170905 17839360 [47, 53] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 38744399005 36839900160 [53] := branch (takeCase (fun _ _ _ _ => wide 77383915909 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 18801208671761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 1820986753235 1732242805440 [53] := branch (takeCase (fun _ _ _ _ => wide 8061707133323 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 824348915 767497920 [47, 53] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 1666009157215 1584135168000 [53] := branch (takeCase (fun _ _ _ _ => wide 7114308738319 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 35447003345 33002816000 [47, 53] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [43, 47, 53] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_1 : certified 17119618165 16269614592 [53] := branch (takeCase (fun _ _ _ _ => wide 188075117101 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6096365764889 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 804622053755 765010836128 [53] := branch (takeCase (fun _ _ _ _ => wide 30165141025955 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 364247195 338950304 [47, 53] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 736143581095 699963191424 [53] := branch (takeCase (fun _ _ _ _ => wide 14557251720967 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 34598748311465 32912852563416 [53] := branch (takeCase (fun _ _ _ _ => wide 949884262095977 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 15662629385 14582566488 [47, 53] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 31654173987085 30098786995200 [53] := branch (takeCase (fun _ _ _ _ => wide 295458273715861 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 673493063555 627058062400 [47, 53] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [43, 47, 53] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 325272745135 309122795520 [53] := branch (takeCase (fun _ _ _ _ => wide 3314431567039 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 56404540307363 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 15287819021345 14535211447680 [53] := branch (takeCase (fun _ _ _ _ => wide 13414265684849 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 6920696705 6440058240 [47, 53] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 13986728040805 13299305725440 [53] := branch (takeCase (fun _ _ _ _ => wide 92250047111101 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 297589958315 277068869280 [47, 53] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [43, 47, 53] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 6180182157565 5873333233152 [53] := branch (takeCase (fun _ _ _ _ => wide 272094394750501 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 131493237395 122361109024 [47, 53] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [43, 47, 53] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 43, 47, 53] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_55 : safe 1719699215 1669662720 1 55 24 :=
  scan_sound 1719699215 1669662720 1 55 [(5,[]),(3,[]),(6336319313,[]),(305,[]),(3,[]),(5,[]),(8909101177,[]),(3,[]),(20447564669,[]),(17051218003,[]),(3,[]),(7,[]),(3464089573,[]),(3,[]),(27533406281,[(5,0)]),(5,[]),(3,[]),(18270672803,[]),(7,[]),(3,[]),(5,[]),(19703796619,[]),(3,[]),(20523679439,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_55 : safe 1719699215 1669662720 2 55 24 :=
  scan_sound 1719699215 1669662720 2 55 [(5,[]),(3,[]),(167158565347,[]),(3965,[]),(3,[]),(5,[]),(698061956755,[]),(3,[]),(371733861403,[]),(1395650765755,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(827258646619,[]),(7,[]),(3,[]),(5,[]),(3116468517739,[]),(3,[]),(634919701795,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_55 : safe 1719699215 1669662720 3 55 24 :=
  scan_sound 1719699215 1669662720 3 55 [(5,[]),(3,[]),(25016503194233,[]),(305,[]),(3,[]),(5,[]),(6805457666929,[]),(3,[]),(24468926917517,[]),(65,[]),(3,[]),(7,[]),(39677196604933,[]),(3,[]),(3445,[]),(5,[]),(3,[]),(102894763562963,[]),(7,[]),(3,[]),(5,[]),(223164222648139,[]),(3,[]),(75830418242279,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_55 : safe 1719699215 1669662720 4 55 11 :=
  scan_sound 1719699215 1669662720 4 55 [(5,[]),(3,[]),(218597998489819,[]),(305,[]),(3,[]),(5,[]),(4363587156509755,[]),(3,[]),(7486932839302027,[]),(9029486217358027,[]),(3,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 1719699215 1669662720 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=24) z_2_1_1_1_1_1_55 (by decide)
  · exact block (n:=24) z_2_1_1_1_1_2_55 (by decide)
  · exact block (n:=24) z_2_1_1_1_1_3_55 (by decide)
  · exact block (n:=11) z_2_1_1_1_1_4_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 32447155 30919680 [53] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => wide 11315887199 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 722241707203 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 44946756424727 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_55 : safe 80825863105 78508932480 1 55 25 :=
  scan_sound 80825863105 78508932480 1 55 [(5,[]),(3,[]),(760541847679,[]),(305,[]),(3,[]),(5,[]),(589112753111,[]),(3,[]),(58773780499,[]),(148793143325,[]),(3,[]),(7,[]),(520297977899,[]),(3,[]),(420308828935,[]),(5,[]),(3,[]),(202493416909,[]),(7,[]),(3,[]),(5,[]),(1152828728165,[]),(3,[]),(163510322785,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_55 : safe 80825863105 78508932480 2 55 25 :=
  scan_sound 80825863105 78508932480 2 55 [(5,[]),(3,[]),(35964658976141,[]),(241865,[]),(3,[]),(5,[]),(45278918035805,[]),(3,[]),(70442580451541,[]),(28316876266805,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(98638251606293,[]),(7,[]),(3,[]),(5,[]),(96171244074629,[]),(3,[]),(158002322430797,[]),(92870543247509,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_3_55 : safe 80825863105 78508932480 3 55 15 :=
  scan_sound 80825863105 78508932480 3 55 [(5,[]),(3,[]),(2949812256360919,[]),(18605,[]),(3,[]),(5,[]),(3562016513951327,[]),(3,[]),(5531059180723459,[]),(65,[]),(3,[]),(7,[]),(5980652912851979,[]),(3,[]),(3445,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 80825863105 78508932480 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=25) z_2_1_1_2_1_1_55 (by decide)
  · exact block (n:=25) z_2_1_1_2_1_2_55 (by decide)
  · exact block (n:=15) z_2_1_1_2_1_3_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 1525016285 1453869120 [53] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 88033963153 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 37333514274989 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 71675765395 68332492800 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 3368760973565 3211627805760 [53] := branch (takeCase (fun _ _ _ _ => wide 25565349559589 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 690365 644160 [47, 53] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

private lemma row_2_1_2_1 : certified 1395227665 1330248960 [53] := branch (takeCase (fun _ _ _ _ => wide 1038633601 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 149002460573 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 32105207538121 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 65575700255 62549414640 [53] := branch (takeCase (fun _ _ _ _ => wide 319426195151 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 21153865981363 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 3082057911985 2939850201600 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 29685695 27713520 [47, 53] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 59994789595 57201408000 [53] := branch (takeCase (fun _ _ _ _ => wide 217485898243 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7672545849431 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 2819755110965 2689657872000 [53] := branch (takeCase (fun _ _ _ _ => wide 4177896041069 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 1276484885 1191696000 [47, 53] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 2579775952585 2459661246720 [53] := branch (takeCase (fun _ _ _ _ => wide 22846884653449 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 54888850055 51242942640 [47, 53] := branch (takeCase row_2_1_4_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [43, 47, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_1_1 : certified 616495945 589019904 [53] := branch (takeCase (fun _ _ _ _ => wide 11806554889 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1611947926277 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 15866503184017 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 28975309415 27696206736 [53] := branch (takeCase (fun _ _ _ _ => wide 1215038960519 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3685095391819 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 1361839542505 1301733987840 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 13116935 12271248 [47, 53] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 26509325635 25341242688 [53] := branch (takeCase (fun _ _ _ _ => wide 367350405403 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 61134311733071 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 1245938304845 1191566348892 [53] := branch (takeCase (fun _ _ _ _ => wide 7741006198157 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 564028205 527942556 [47, 53] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 1139901002305 1089686822400 [53] := branch (takeCase (fun _ _ _ _ => wide 11240323864657 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 24253212815 22701808800 [47, 53] := branch (takeCase row_2_2_3_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [43, 47, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_1 : certified 11713422955 11192924160 [53] := branch (takeCase (fun _ _ _ _ => wide 65074772467 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4932407836295 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 123882455051083 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 550530878885 526300621440 [53] := branch (takeCase (fun _ _ _ _ => wide 4958361551741 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 246302942821417 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 25874951307595 24736362393600 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 249221765 233185920 [47, 53] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_1 : certified 503677187065 481550123520 [53] := branch (takeCase (fun _ _ _ _ => wide 4776031461721 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 233601945962261 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 23672827792055 22642888099680 [53] := branch (takeCase (fun _ _ _ _ => wide 74013926489975 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 10716535895 10032294240 [47, 53] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 21658119043795 20706909696000 [53] := branch (takeCase (fun _ _ _ _ => wide 2521330650763 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 460811043485 431393952000 [47, 53] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [43, 47, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 222555036145 212667105024 [53] := branch (takeCase (fun _ _ _ _ => wide 4585871443105 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 297607805804861 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 10460086698815 9999784500816 [53] := branch (takeCase (fun _ _ _ _ => wide 52483248861071 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 4735213535 4430564688 [47, 53] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 9569866554235 9149518859328 [53] := branch (takeCase (fun _ _ _ _ => wide 387407167421539 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 203614182005 190614976236 [47, 53] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [43, 47, 53] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 4228545686755 4040676541440 [53] := branch (takeCase (fun _ _ _ _ => wide 30081569392891 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 89969057165 84180761280 [47, 53] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [43, 47, 53] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 43, 47, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_55 : safe 22356089795 21714739200 1 55 25 :=
  scan_sound 22356089795 21714739200 1 55 [(5,[]),(3,[]),(2736084821,[]),(82385747299,[]),(3,[]),(5,[]),(258837771037,[]),(3,[]),(165225944369,[]),(259099695583,[]),(3,[]),(7,[]),(17436131641,[]),(3,[]),(90478274093,[]),(5,[]),(3,[]),(335586429551,[]),(7,[]),(3,[]),(5,[]),(326265988087,[]),(3,[]),(348604139339,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_55 : safe 22356089795 21714739200 2 55 25 :=
  scan_sound 22356089795 21714739200 2 55 [(5,[]),(3,[]),(1923972267439,[]),(65,[]),(3,[]),(5,[]),(12224983292191,[]),(3,[]),(19317373555399,[]),(6471864432871,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(27333355825159,[]),(7,[]),(3,[]),(5,[]),(20408860697431,[]),(3,[]),(18036660942319,[]),(24582983067271,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_55 : safe 22356089795 21714739200 3 55 25 :=
  scan_sound 22356089795 21714739200 3 55 [(5,[]),(3,[]),(30076754810141,[]),(86631282889099,[]),(3,[]),(5,[]),(918772907480053,[]),(3,[]),(988400181950849,[]),(65,[]),(3,[]),(7,[]),(581393972131801,[]),(3,[]),(3445,[]),(5,[]),(3,[]),(1458155410849631,[]),(7,[]),(3,[]),(5,[]),(2886021156789943,[]),(3,[]),(3221334909826499,[]),(65,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 22356089795 21714739200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=25) z_3_1_1_1_1_1_55 (by decide)
  · exact block (n:=25) z_3_1_1_1_1_2_55 (by decide)
  · exact block (n:=25) z_3_1_1_1_1_3_55 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 421813015 402124800 [53] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 223461814043 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6949809888271 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 19825211705 18908243200 [53] := branch (takeCase (fun _ _ _ _ => wide 161112927257 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8293483963349 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 931784950135 888695808000 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 8974745 8377600 [47, 53] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 18137959645 17300505600 [53] := branch (takeCase (fun _ _ _ _ => wide 116861327173 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1479472254161 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 852484103315 813484190400 [53] := branch (takeCase (fun _ _ _ _ => wide 4529264927819 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 385914035 360427200 [47, 53] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (capEnd (by decide))))

private lemma row_3_1_3_1 : certified 779932264735 743930880000 [53] := branch (takeCase (fun _ _ _ _ => wide 6092428088911 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 36656816442545 34980249920000 [53] := branch (takeCase (fun _ _ _ _ => wide 48478802002913 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 16594303505 15498560000 [47, 53] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 33537087383605 31989036979200 [53] := branch (takeCase (fun _ _ _ _ => wide 2606082321517 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 713555050715 666438270400 [47, 53] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [43, 47, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_1 : certified 8014447285 7660477440 [53] := branch (takeCase (fun _ _ _ _ => wide 15387835885 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 557105870297 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 116108082318229 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 376679022395 360202032960 [53] := branch (takeCase (fun _ _ _ _ => wide 592624922147 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 144006361850167 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 17703914052565 16929655142400 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 170520155 159593280 [47, 53] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 344621233255 329574631680 [53] := branch (takeCase (fun _ _ _ _ => wide 1996054750279 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 117571437134603 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 16197197962985 15496873827120 [53] := branch (takeCase (fun _ _ _ _ => wide 83331939067817 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 7332366665 6866138160 [47, 53] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 14818713029965 14171883264000 [53] := branch (takeCase (fun _ _ _ _ => wide 84174976733269 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 315291766595 295247568000 [47, 53] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [43, 47, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 152274498415 145569177600 [53] := branch (takeCase (fun _ _ _ _ => wide 86560248319 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 79952620091363 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 7156901425505 6844784038400 [53] := branch (takeCase (fun _ _ _ _ => wide 50388599342897 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 3239882945 3032691200 [47, 53] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 6547803431845 6262783027200 [53] := branch (takeCase (fun _ _ _ _ => wide 15941191686013 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 139314966635 130474646400 [47, 53] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [43, 47, 53] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 2893215469885 2765834480640 [53] := branch (takeCase (fun _ _ _ _ => wide 17697062431717 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 61557775955 57621551680 [47, 53] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [43, 47, 53] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 43, 47, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 5483569195 5227791360 [53] := branch (takeCase (fun _ _ _ _ => wide 14542908979 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2210722674119 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 133429321214347 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 257727752165 245815106240 [53] := branch (takeCase (fun _ _ _ _ => wide 1135318542653 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2662310189353 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 12113204351755 11553418905600 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 116671685 108912320 [47, 53] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 235793475385 224913841920 [53] := branch (takeCase (fun _ _ _ _ => wide 1694590230553 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 92898474363605 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 11082293343095 10575636275280 [53] := branch (takeCase (fun _ _ _ _ => wide 48716502764471 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 5016882455 4685705040 [47, 53] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 10139119441555 9671414016000 [53] := branch (takeCase (fun _ _ _ _ => wide 58503682079947 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 215725945565 201487792000 [47, 53] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [43, 47, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 104187814705 99589425408 [53] := branch (takeCase (fun _ _ _ _ => wide 2104648777057 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 233092119129341 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 4896827291135 4682777773872 [53] := branch (takeCase (fun _ _ _ _ => wide 16233093834383 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 2216762015 2074779696 [47, 53] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 4480076032315 4284608688576 [53] := branch (takeCase (fun _ _ _ _ => wide 163987456837795 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 95320766645 89262681012 [47, 53] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [43, 47, 53] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 1979568479395 1892460472320 [53] := branch (takeCase (fun _ _ _ _ => wide 12915337939771 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 42118478285 39426259840 [47, 53] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [43, 47, 53] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4_4_1_1 : certified 37611801108505 35957010363648 [53] := branch (takeCase (fun _ _ _ _ => wide 401800866773305 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 800251087415 749104382576 [47, 53] := branch (takeCase row_4_4_1_1 (capEnd (by decide)))

private lemma row_4_4 : certified 18610490405 17025099604 [43, 47, 53] := branch (takeCase row_4_4_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 43, 47, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (capEnd (by decide))))))

private lemma row_5_1_1_1 : certified 71286399535 67961456640 [53] := branch (takeCase (fun _ _ _ _ => wide 397558095679 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 24269228199971 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 3350460778145 3195604325760 [53] := branch (takeCase (fun _ _ _ _ => wide 31547310175985 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 1516731905 1415863680 [47, 53] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 3065315180005 2923887214080 [53] := branch (takeCase (fun _ _ _ _ => wide 25211034735421 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 65219471915 60914316960 [47, 53] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [43, 47, 53] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 1354441591165 1294665748992 [53] := branch (takeCase (fun _ _ _ _ => wide 2271163708837 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 28817906195 26972203104 [47, 53] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [43, 47, 53] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 25734390232135 24602047303680 [53] := branch (takeCase (fun _ _ _ _ => wide 185518030954087 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 547540217705 512542652160 [47, 53] := branch (takeCase row_5_3_1_1 (capEnd (by decide)))

private lemma row_5_3 : certified 12733493435 11648696640 [43, 47, 53] := branch (takeCase row_5_3_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 43, 47, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (capEnd (by decide)))))

private lemma row_6_1_1_1 : certified 926723193955 883499105280 [53] := branch (takeCase (fun _ _ _ _ => wide 6320395687291 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 19717514765 18406231360 [47, 53] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [43, 47, 53] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 17607740685145 16830657955584 [53] := branch (takeCase (fun _ _ _ _ => wide 818917823422969 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 374632780535 350638707408 [47, 53] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [43, 47, 53] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 43, 47, 53] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 12047401521415 11485488537600 [53] := branch (takeCase (fun _ _ _ _ => wide 49429191756199 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 256327691945 239281011200 [47, 53] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [43, 47, 53] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 43, 47, 53] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 43, 47, 53] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
private def start : Finset ℕ := {1,3,5,13,15,19,39,43,47,53}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 238 at hi
  have u : i ≤ 207 := by omega
  interval_cases i
  · exact ⟨{3,13,15},by decide,by decide⟩
  · exact ⟨{13,19},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{15,19},by decide,by decide⟩
  · exact ⟨{1,15,19},by decide,by decide⟩
  · exact ⟨{1,3,13,19},by decide,by decide⟩
  · exact ⟨{3,15,19},by decide,by decide⟩
  · exact ⟨{1,3,15,19},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{1,43},by decide,by decide⟩
  · exact ⟨{1,5,39},by decide,by decide⟩
  · exact ⟨{3,43},by decide,by decide⟩
  · exact ⟨{47},by decide,by decide⟩
  · exact ⟨{1,47},by decide,by decide⟩
  · exact ⟨{1,5,43},by decide,by decide⟩
  · exact ⟨{3,47},by decide,by decide⟩
  · exact ⟨{1,3,47},by decide,by decide⟩
  · exact ⟨{5,47},by decide,by decide⟩
  · exact ⟨{53},by decide,by decide⟩
  · exact ⟨{1,53},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{3,53},by decide,by decide⟩
  · exact ⟨{1,3,53},by decide,by decide⟩
  · exact ⟨{5,53},by decide,by decide⟩
  · exact ⟨{1,5,53},by decide,by decide⟩
  · exact ⟨{13,47},by decide,by decide⟩
  · exact ⟨{1,13,47},by decide,by decide⟩
  · exact ⟨{15,47},by decide,by decide⟩
  · exact ⟨{1,15,47},by decide,by decide⟩
  · exact ⟨{1,3,13,47},by decide,by decide⟩
  · exact ⟨{3,15,47},by decide,by decide⟩
  · exact ⟨{13,53},by decide,by decide⟩
  · exact ⟨{1,13,53},by decide,by decide⟩
  · exact ⟨{15,53},by decide,by decide⟩
  · exact ⟨{1,15,53},by decide,by decide⟩
  · exact ⟨{1,3,13,53},by decide,by decide⟩
  · exact ⟨{3,15,53},by decide,by decide⟩
  · exact ⟨{19,53},by decide,by decide⟩
  · exact ⟨{1,19,53},by decide,by decide⟩
  · exact ⟨{1,5,15,53},by decide,by decide⟩
  · exact ⟨{3,19,53},by decide,by decide⟩
  · exact ⟨{1,3,19,53},by decide,by decide⟩
  · exact ⟨{5,19,53},by decide,by decide⟩
  · exact ⟨{1,5,19,53},by decide,by decide⟩
  · exact ⟨{13,19,47},by decide,by decide⟩
  · exact ⟨{1,13,19,47},by decide,by decide⟩
  · exact ⟨{13,15,53},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{1,39,43},by decide,by decide⟩
  · exact ⟨{3,13,15,53},by decide,by decide⟩
  · exact ⟨{3,39,43},by decide,by decide⟩
  · exact ⟨{39,47},by decide,by decide⟩
  · exact ⟨{1,39,47},by decide,by decide⟩
  · exact ⟨{1,5,39,43},by decide,by decide⟩
  · exact ⟨{3,39,47},by decide,by decide⟩
  · exact ⟨{43,47},by decide,by decide⟩
  · exact ⟨{1,43,47},by decide,by decide⟩
  · exact ⟨{39,53},by decide,by decide⟩
  · exact ⟨{1,39,53},by decide,by decide⟩
  · exact ⟨{1,3,43,47},by decide,by decide⟩
  · exact ⟨{3,39,53},by decide,by decide⟩
  · exact ⟨{43,53},by decide,by decide⟩
  · exact ⟨{1,43,53},by decide,by decide⟩
  · exact ⟨{1,5,39,53},by decide,by decide⟩
  · exact ⟨{3,43,53},by decide,by decide⟩
  · exact ⟨{47,53},by decide,by decide⟩
  · exact ⟨{1,47,53},by decide,by decide⟩
  · exact ⟨{1,5,43,53},by decide,by decide⟩
  · exact ⟨{3,47,53},by decide,by decide⟩
  · exact ⟨{1,3,47,53},by decide,by decide⟩
  · exact ⟨{5,47,53},by decide,by decide⟩
  · exact ⟨{1,5,47,53},by decide,by decide⟩
  · exact ⟨{15,39,53},by decide,by decide⟩
  · exact ⟨{1,15,39,53},by decide,by decide⟩
  · exact ⟨{13,43,53},by decide,by decide⟩
  · exact ⟨{1,13,43,53},by decide,by decide⟩
  · exact ⟨{15,43,53},by decide,by decide⟩
  · exact ⟨{1,15,43,53},by decide,by decide⟩
  · exact ⟨{13,47,53},by decide,by decide⟩
  · exact ⟨{1,13,47,53},by decide,by decide⟩
  · exact ⟨{15,47,53},by decide,by decide⟩
  · exact ⟨{1,15,47,53},by decide,by decide⟩
  · exact ⟨{1,3,13,47,53},by decide,by decide⟩
  · exact ⟨{3,15,47,53},by decide,by decide⟩
  · exact ⟨{19,47,53},by decide,by decide⟩
  · exact ⟨{1,19,47,53},by decide,by decide⟩
  · exact ⟨{1,5,15,47,53},by decide,by decide⟩
  · exact ⟨{3,19,47,53},by decide,by decide⟩
  · exact ⟨{1,3,19,47,53},by decide,by decide⟩
  · exact ⟨{5,19,47,53},by decide,by decide⟩
  · exact ⟨{1,5,19,47,53},by decide,by decide⟩
  · exact ⟨{15,19,39,53},by decide,by decide⟩
  · exact ⟨{1,15,19,39,53},by decide,by decide⟩
  · exact ⟨{13,15,47,53},by decide,by decide⟩
  · exact ⟨{39,43,47},by decide,by decide⟩
  · exact ⟨{1,39,43,47},by decide,by decide⟩
  · exact ⟨{1,15,19,43,53},by decide,by decide⟩
  · exact ⟨{3,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,39,43,47},by decide,by decide⟩
  · exact ⟨{5,39,43,47},by decide,by decide⟩
  · exact ⟨{39,43,53},by decide,by decide⟩
  · exact ⟨{1,39,43,53},by decide,by decide⟩
  · exact ⟨{3,5,39,43,47},by decide,by decide⟩
  · exact ⟨{3,39,43,53},by decide,by decide⟩
  · exact ⟨{39,47,53},by decide,by decide⟩
  · exact ⟨{1,39,47,53},by decide,by decide⟩
  · exact ⟨{1,5,39,43,53},by decide,by decide⟩
  · exact ⟨{3,39,47,53},by decide,by decide⟩
  · exact ⟨{43,47,53},by decide,by decide⟩
  · exact ⟨{1,43,47,53},by decide,by decide⟩
  · exact ⟨{1,5,39,47,53},by decide,by decide⟩
  · exact ⟨{3,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,43,47,53},by decide,by decide⟩
  · exact ⟨{5,43,47,53},by decide,by decide⟩
  · exact ⟨{1,5,43,47,53},by decide,by decide⟩
  · exact ⟨{15,39,43,53},by decide,by decide⟩
  · exact ⟨{1,15,39,43,53},by decide,by decide⟩
  · exact ⟨{13,39,47,53},by decide,by decide⟩
  · exact ⟨{1,13,39,47,53},by decide,by decide⟩
  · exact ⟨{15,39,47,53},by decide,by decide⟩
  · exact ⟨{1,15,39,47,53},by decide,by decide⟩
  · exact ⟨{13,43,47,53},by decide,by decide⟩
  · exact ⟨{1,13,43,47,53},by decide,by decide⟩
  · exact ⟨{15,43,47,53},by decide,by decide⟩
  · exact ⟨{1,15,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,13,43,47,53},by decide,by decide⟩
  · exact ⟨{3,15,43,47,53},by decide,by decide⟩
  · exact ⟨{19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,5,15,43,47,53},by decide,by decide⟩
  · exact ⟨{3,19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,19,43,47,53},by decide,by decide⟩
  · exact ⟨{5,19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,5,19,43,47,53},by decide,by decide⟩
  · exact ⟨{15,19,39,43,53},by decide,by decide⟩
  · exact ⟨{1,15,19,39,43,53},by decide,by decide⟩
  · exact ⟨{13,15,43,47,53},by decide,by decide⟩
  · exact ⟨{1,13,15,43,47,53},by decide,by decide⟩
  · exact ⟨{15,19,39,47,53},by decide,by decide⟩
  · exact ⟨{1,15,19,39,47,53},by decide,by decide⟩
  · exact ⟨{13,19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,13,19,43,47,53},by decide,by decide⟩
  · exact ⟨{15,19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,15,19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,13,19,43,47,53},by decide,by decide⟩
  · exact ⟨{3,15,19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,15,19,43,47,53},by decide,by decide⟩
  · exact ⟨{39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19,43,47,53},by decide,by decide⟩
  · exact ⟨{3,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,39,43,47,53},by decide,by decide⟩
  · exact ⟨{5,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,5,39,43,47,53},by decide,by decide⟩
  · exact ⟨{3,13,15,19,39,47,53},by decide,by decide⟩
  · exact ⟨{3,5,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,5,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,5,13,15,19,39,47,53},by decide,by decide⟩
  · exact ⟨{3,13,15,19,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,13,15,19,43,47,53},by decide,by decide⟩
  · exact ⟨{13,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,13,39,43,47,53},by decide,by decide⟩
  · exact ⟨{15,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,15,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,13,39,43,47,53},by decide,by decide⟩
  · exact ⟨{3,15,39,43,47,53},by decide,by decide⟩
  · exact ⟨{19,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,19,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,5,15,39,43,47,53},by decide,by decide⟩
  · exact ⟨{3,19,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,3,19,39,43,47,53},by decide,by decide⟩
  · exact ⟨{5,19,39,43,47,53},by decide,by decide⟩
  · exact ⟨{1,5,19,39,43,47,53},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 39, 43, 47, 53, 57, 65, 95, 129, 141, 159, 195, 215, 235, 247, 265, 285, 559, 611, 645, 689, 705, 741, 795, 817, 893, 1007, 1235, 1677, 1833, 2021, 2067, 2279, 2451, 2491, 2679, 2795, 3021, 3055, 3445, 3705, 4085, 4465, 5035, 6063, 6837, 7473, 8385, 9165, 10105, 10335, 10621, 11395, 11609, 12255, 12455, 13091, 13395, 15105, 26273, 29627, 30315, 31863, 32383, 34185, 34827, 37365, 38399, 39273, 43301, 47329, 53105, 58045, 65455, 78819, 88881, 97149, 107113, 115197, 129903, 131365, 141987, 148135, 159315, 161915, 174135, 191995, 196365, 216505, 236645, 321339, 394095, 444405, 485745, 499187, 535565, 562913, 575985, 615277, 649515, 709935, 1392469, 1497561, 1606695, 1688739, 1845831, 2035147, 2495935, 2814565, 3076385, 4177407, 6105441, 6962345, 7487805, 8443695, 9229155, 10175735, 20887035, 26456911, 30527205, 79370733, 132284555]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 396853665 43 31 369548895 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 55 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*43^f*47^g*53^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*43^f*47^g*53^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 43 f*geomSum 47 g*geomSum 53 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 396853665 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 43)) (Nat.le_self_pow hg.ne' 47)) (Nat.le_self_pow hh.ne' 53))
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
    exact (by decide : (10:ℕ)^21 ≤ 396853665*55^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 55 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 55) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=47) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*43^f*47^g*53^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*43^f*47^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e*43^f) (47^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e) (43^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)), base, sigSum (by norm_num : Nat.Prime 13), sigSum (by norm_num : Nat.Prime 19), sigSum (by norm_num : Nat.Prime 43), sigSum (by norm_num : Nat.Prime 47), sigSum (by norm_num : Nat.Prime 53)]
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
    have lim : 3*N*55^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*43^(f-1)*47^(g-1)*53^(h-1)*m
  have en : 3*N*m = 396853665*M := by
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
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 13) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (79370733*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 396853665*M = 79370733*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (79370733*M) := (show Odd 79370733 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 43 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 53 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (43, 1, false), (47, 1, false), (53, 1, false)] 55 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*43^e4*47^e5*53^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := caseJ
