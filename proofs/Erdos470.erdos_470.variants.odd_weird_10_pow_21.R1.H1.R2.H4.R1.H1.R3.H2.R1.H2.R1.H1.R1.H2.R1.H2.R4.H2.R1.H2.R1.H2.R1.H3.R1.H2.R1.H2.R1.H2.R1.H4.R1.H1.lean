import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
    61 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 61 n)
    (cap : 10^21 ≤ 3*(N*(61+2*n)^a)*(61+2*n)^2 ∨
      D*(61+2*n)^3 ≤ N*(60+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 61+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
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

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 61 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*61^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*61^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*61^3) :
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
private lemma z_1_1_1_1_1_1_61 : safe 147260165 141926400 1 61 11 :=
  scan_sound 147260165 141926400 1 61 [(1066525717,[(13,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303),(2020202,2070302),(4040404,4070304),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303),(2020202,2070302),(41,0),(13,0),(3030303,3070303),(2020202,2070302),(3030303,3070303),(17,0),(4040404,4070304),(53,0),(3030303,3070303)]),(3,[]),(5,[]),(1661583211,[(3030303,3090303),(53,0),(7040704,4090304),(2020202,2090302),(13,0),(19,0),(37,0),(2020202,2090302),(4050413,5090307),(2020202,2090302),(23,0),(2020202,2090302),(3030303,3090303),(2020202,2090302),(29,0),(2020202,2090302),(3030303,3090303),(13,0)]),(3,[]),(1131399287,[(8040703,3070503),(2020202,2070502),(17,0),(2020202,2070502),(19,0),(61,0),(59,0),(2020202,2070502),(3040504,4070504),(13,0),(4030305,5070503),(2020202,2070502),(7040503,3070503),(2020202,2070502),(37,0),(2020202,2070502)]),(1751319289,[(3030303,3130303),(13,0),(4040404,4130304),(2020202,2190302),(31,0),(17,0),(3030303,3130303),(2020202,2130302),(5050705,5130305),(2020202,2130302),(3030303,3130303),(2020202,2370302),(3030303,3190303),(2020202,2130302),(13,0)]),(3,[]),(7,[]),(1571597743,[(5041104,4070304),(2020202,2070302),(3030303,3070303),(19,0),(3030303,3070303),(2020202,2070302),(13,0),(2020202,2070302),(3030303,3070303),(53,0),(23,0),(2020202,2070302),(17,0)]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_61 : safe 147260165 141926400 2 61 11 :=
  scan_sound 147260165 141926400 2 61 [(65,[]),(3,[]),(5,[]),(126624843193,[]),(3,[]),(129329675857,[]),(30312639793,[]),(3,[]),(7,[]),(215,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_61 : safe 147260165 141926400 3 61 11 :=
  scan_sound 147260165 141926400 3 61 [(575842903597,[]),(3,[]),(5,[]),(5992521076819,[]),(3,[]),(1362013778087,[]),(65,[]),(3,[]),(7,[]),(9372834807823,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_61 : safe 147260165 141926400 4 61 11 :=
  scan_sound 147260165 141926400 4 61 [(5725161917617,[]),(3,[]),(5,[]),(225766491051697,[]),(3,[]),(193550017535137,[]),(566545232939617,[]),(3,[]),(7,[]),(1006732045448257,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 147260165 141926400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=11) z_1_1_1_1_1_1_61 (by decide)
  · exact block (n:=11) z_1_1_1_1_1_2_61 (by decide)
  · exact block (n:=11) z_1_1_1_1_1_3_61 (by decide)
  · exact block (n:=11) z_1_1_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_61 : safe 8688349735 8376023040 1 61 11 :=
  scan_sound 8688349735 8376023040 1 61 [(30848419823,[]),(3,[]),(5,[]),(23935367825,[]),(3,[]),(96956543221,[]),(111602997851,[]),(3,[]),(7,[]),(84254262557,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_61 : safe 8688349735 8376023040 2 61 11 :=
  scan_sound 8688349735 8376023040 2 61 [(65,[]),(3,[]),(5,[]),(3943938909851,[]),(3,[]),(8293439639267,[]),(7330916136323,[]),(3,[]),(7,[]),(215,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_61 : safe 8688349735 8376023040 3 61 11 :=
  scan_sound 8688349735 8376023040 3 61 [(139220304377015,[]),(3,[]),(5,[]),(479645741074121,[]),(3,[]),(58430020769413,[]),(65,[]),(3,[]),(7,[]),(540462560605757,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 8688349735 8376023040 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=11) z_1_1_1_1_2_1_61 (by decide)
  · exact block (n:=11) z_1_1_1_1_2_2_61 (by decide)
  · exact block (n:=11) z_1_1_1_1_2_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 2495935 2365440 [59] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 48876304297 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1051237557611 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_61 : safe 6921227755 6673497600 1 61 11 :=
  scan_sound 6921227755 6673497600 1 61 [(305,[]),(3,[]),(5,[]),(68078291333,[]),(3,[]),(35518657081,[]),(23502275927,[]),(3,[]),(7,[]),(24488061569,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_61 : safe 6921227755 6673497600 2 61 11 :=
  scan_sound 6921227755 6673497600 2 61 [(3965,[]),(3,[]),(5,[]),(1564088678039,[]),(3,[]),(6591227693951,[]),(6829632005279,[]),(3,[]),(7,[]),(215,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_61 : safe 6921227755 6673497600 3 61 11 :=
  scan_sound 6921227755 6673497600 3 61 [(305,[]),(3,[]),(5,[]),(31732139758877,[]),(3,[]),(357485907419401,[]),(65,[]),(3,[]),(7,[]),(133769958565409,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 6921227755 6673497600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=11) z_1_1_1_2_1_1_61 (by decide)
  · exact block (n:=11) z_1_1_1_2_1_2_61 (by decide)
  · exact block (n:=11) z_1_1_1_2_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 117308945 111224960 [59] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 31654604797 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3324364748711 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 191303655639301 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 5513520415 5227622400 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 259135459505 245698302080 [59] := branch (takeCase (fun _ _ _ _ => wide 1696574263919 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 128966227173981 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 12179366596735 11547820247040 [59] := branch (takeCase (fun _ _ _ _ => wide 36515114152897 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 53105 49280 [47, 59] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_61 : safe 6332187095 6106060800 1 61 12 :=
  scan_sound 6332187095 6106060800 1 61 [(35956456639,[]),(3,[]),(5,[]),(72653708737,[]),(3,[]),(79706253029,[]),(32354399083,[]),(3,[]),(7,[]),(64709378701,[]),(3,[]),(39403047953,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_61 : safe 6332187095 6106060800 2 61 12 :=
  scan_sound 6332187095 6106060800 2 61 [(65,[]),(3,[]),(5,[]),(1030511553451,[]),(3,[]),(5859913761139,[]),(109649690131,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_61 : safe 6332187095 6106060800 3 61 12 :=
  scan_sound 6332187095 6106060800 3 61 [(61586911203079,[]),(3,[]),(5,[]),(160320182695033,[]),(3,[]),(200354723370869,[]),(65,[]),(3,[]),(7,[]),(94052687276461,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_4_61 : safe 6332187095 6106060800 4 61 1 :=
  scan_sound 6332187095 6106060800 4 61 [(1769258022864019,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 6332187095 6106060800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=12) z_1_1_2_1_1_1_61 (by decide)
  · exact block (n:=12) z_1_1_2_1_1_2_61 (by decide)
  · exact block (n:=12) z_1_1_2_1_1_3_61 (by decide)
  · exact block (n:=1) z_1_1_2_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 107325205 101767680 [59] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => wide 53634085721 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 299529922939 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 141383879868353 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 5044284635 4785201120 [59] := branch (takeCase (fun _ _ _ _ => wide 48289760237 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1479413174551 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 135164556028277 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 237081377845 224906572800 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 11142824758715 10570611041760 [59] := branch (takeCase (fun _ _ _ _ => wide 105238325903693 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 2283515 2120160 [47, 59] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_1 : certified 4614983815 4376064000 [59] := branch (takeCase (fun _ _ _ _ => wide 13820729353 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1354010441867 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 112311282992113 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 216904239305 205766176000 [59] := branch (takeCase (fun _ _ _ _ => wide 327358288199 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 114094871644261 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 10194499247335 9671101440000 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 98191145 91168000 [47, 59] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 198444304045 188170805760 [59] := branch (takeCase (fun _ _ _ _ => wide 1857734038171 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 52278546437921 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 9326882290115 8847948095840 [59] := branch (takeCase (fun _ _ _ _ => wide 63658274048213 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 4222219235 3920225120 [47, 59] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 8533105073935 8091344701440 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 181555427105 168569681280 [47, 59] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [43, 47, 59] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_61 : safe 2797943135 2703697920 1 61 14 :=
  scan_sound 2797943135 2703697920 1 61 [(30946787383,[]),(3,[]),(5,[]),(56974921,[]),(3,[]),(29360327309,[]),(21948541507,[]),(3,[]),(7,[]),(1307764597,[]),(3,[]),(18861123353,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_61 : safe 2797943135 2703697920 2 61 14 :=
  scan_sound 2797943135 2703697920 2 61 [(65,[]),(3,[]),(5,[]),(332426562691,[]),(3,[]),(1265652759691,[]),(695373252139,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_61 : safe 2797943135 2703697920 3 61 14 :=
  scan_sound 2797943135 2703697920 3 61 [(74358983444671,[]),(3,[]),(5,[]),(109674124113601,[]),(3,[]),(80555549271965,[]),(65,[]),(3,[]),(7,[]),(256417154832277,[]),(3,[]),(65,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_4_61 : safe 2797943135 2703697920 4 61 5 :=
  scan_sound 2797943135 2703697920 4 61 [(7237746379098283,[]),(3,[]),(5,[]),(1313787337322155,[]),(3,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 2797943135 2703697920 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=14) z_1_2_1_1_1_1_61 (by decide)
  · exact block (n:=14) z_1_2_1_1_1_2_61 (by decide)
  · exact block (n:=14) z_1_2_1_1_1_3_61 (by decide)
  · exact block (n:=5) z_1_2_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 47422765 45061632 [59] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 45697622177 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 420031015123 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 151058301337673 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 2228869955 2118835488 [59] := branch (takeCase (fun _ _ _ _ => wide 17683539413 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6036862026319 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 40411872005789 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 104756887885 99586206720 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 4923573730595 4680552654624 [59] := branch (takeCase (fun _ _ _ _ => wide 13248377182133 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 1008995 938784 [47, 59] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 2039178895 1938674304 [59] := branch (takeCase (fun _ _ _ _ => wide 7467926737 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3218555931875 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 14842726527481 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 95841408065 91158081336 [59] := branch (takeCase (fun _ _ _ _ => wide 759912977279 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 269939683977997 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 4504546179055 4284470211840 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 43386785 40389048 [47, 59] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 87684692485 83364019200 [59] := branch (takeCase (fun _ _ _ _ => wide 928130527987 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 24603312661673 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 4121180546795 3919845652800 [59] := branch (takeCase (fun _ _ _ _ => wide 40979860125821 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 1865631755 1736750400 [47, 59] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 3770441776855 3584653849728 [59] := branch (takeCase (fun _ _ _ _ => wide 5707246232665 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 80222165465 74680288536 [47, 59] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [43, 47, 59] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (capEnd (by decide))))))

private lemma row_1_3_1_1 : certified 901032535 856289280 [59] := branch (takeCase (fun _ _ _ _ => wide 2174734297 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 50633396987 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11207655898177 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 42348529145 40263435520 [59] := branch (takeCase (fun _ _ _ _ => wide 182189932151 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23781717579509 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 1990380869815 1892399308800 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 19170905 17839360 [47, 59] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 38744399005 36839900160 [59] := branch (takeCase (fun _ _ _ _ => wide 284559477259 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 14025214875761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 1820986753235 1732242805440 [59] := branch (takeCase (fun _ _ _ _ => wide 13865499236837 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 824348915 767497920 [47, 59] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 1666009157215 1584135168000 [59] := branch (takeCase (fun _ _ _ _ => wide 16185608007073 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 35447003345 33002816000 [47, 59] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [43, 47, 59] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_1 : certified 17119618165 16269614592 [59] := branch (takeCase (fun _ _ _ _ => wide 49822164451 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 39798803541113 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 804622053755 765010836128 [59] := branch (takeCase (fun _ _ _ _ => wide 8815037210765 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 364247195 338950304 [47, 59] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 736143581095 699963191424 [59] := branch (takeCase (fun _ _ _ _ => wide 1402890861865 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 15662629385 14582566488 [47, 59] := branch (takeCase row_1_4_2_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [43, 47, 59] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (capEnd (by decide))))

private lemma row_1_5_1_1 : certified 325272745135 309122795520 [59] := branch (takeCase (fun _ _ _ _ => wide 3348318084337 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 104117962864835 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 15287819021345 14535211447680 [59] := branch (takeCase (fun _ _ _ _ => wide 117590519753951 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 6920696705 6440058240 [47, 59] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 13986728040805 13299305725440 [59] := branch (takeCase (fun _ _ _ _ => wide 68261991286099 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 297589958315 277068869280 [47, 59] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [43, 47, 59] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 6180182157565 5873333233152 [59] := branch (takeCase (fun _ _ _ _ => wide 43734968199019 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 131493237395 122361109024 [47, 59] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [43, 47, 59] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 43, 47, 59] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_61 : safe 1914382145 1855180800 1 61 18 :=
  scan_sound 1914382145 1855180800 1 61 [(305,[]),(3,[]),(5,[]),(21858461527,[]),(3,[]),(120718739,[]),(24717617053,[]),(3,[]),(7,[]),(6683818411,[]),(3,[]),(4448411783,[]),(5,[]),(3,[]),(13978892621,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_61 : safe 1914382145 1855180800 2 61 18 :=
  scan_sound 1914382145 1855180800 2 61 [(3965,[]),(3,[]),(5,[]),(1463881147741,[]),(3,[]),(1504349520469,[]),(1144990233781,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(2450984309269,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_61 : safe 1914382145 1855180800 3 61 18 :=
  scan_sound 1914382145 1855180800 3 61 [(305,[]),(3,[]),(5,[]),(91364959607263,[]),(3,[]),(97318460134019,[]),(65,[]),(3,[]),(7,[]),(41608891391371,[]),(3,[]),(65,[]),(5,[]),(3,[]),(248913830172701,[]),(7,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_61 : safe 1914382145 1855180800 4 61 7 :=
  scan_sound 1914382145 1855180800 4 61 [(305,[]),(3,[]),(5,[]),(6248314490049589,[]),(3,[]),(8054693060056549,[]),(3856093012540069,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 1914382145 1855180800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=18) z_2_1_1_1_1_1_61 (by decide)
  · exact block (n:=18) z_2_1_1_1_1_2_61 (by decide)
  · exact block (n:=18) z_2_1_1_1_1_3_61 (by decide)
  · exact block (n:=7) z_2_1_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 32447155 30919680 [59] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => wide 12887743487 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 336114537229 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 75729063835991 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_2 : certified 1525016285 1453869120 [59] := branch (takeCase (fun _ _ _ _ => wide 7465920587 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 281590674289 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 34243198292867 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 71675765395 68332492800 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 3368760973565 3211627805760 [59] := branch (takeCase (fun _ _ _ _ => wide 17739784022123 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 690365 644160 [47, 59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_61 : safe 82318432235 79814937600 1 61 19 :=
  scan_sound 82318432235 79814937600 1 61 [(305,[]),(3,[]),(5,[]),(303993951109,[]),(3,[]),(326437753913,[]),(69521269591,[]),(3,[]),(7,[]),(1248735259777,[]),(3,[]),(1253176497941,[]),(5,[]),(3,[]),(1070762451047,[]),(7,[]),(3,[]),(5,[]),(634557757999,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_61 : safe 82318432235 79814937600 2 61 19 :=
  scan_sound 82318432235 79814937600 2 61 [(3965,[]),(3,[]),(5,[]),(36435648546967,[]),(3,[]),(21824652669823,[]),(33325766169247,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(61510606295743,[]),(7,[]),(3,[]),(5,[]),(101320661418127,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_3_61 : safe 82318432235 79814937600 3 61 12 :=
  scan_sound 82318432235 79814937600 3 61 [(305,[]),(3,[]),(5,[]),(3618016245792541,[]),(3,[]),(1340528120509193,[]),(65,[]),(3,[]),(7,[]),(7807627381540897,[]),(3,[]),(65,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 82318432235 79814937600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=19) z_2_1_2_1_1_1_61 (by decide)
  · exact block (n:=19) z_2_1_2_1_1_2_61 (by decide)
  · exact block (n:=12) z_2_1_2_1_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 1395227665 1330248960 [59] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => wide 546644727677 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9742493885863 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 65575700255 62549414640 [59] := branch (takeCase (fun _ _ _ _ => wide 536291706209 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 38359726045075 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 3082057911985 2939850201600 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 29685695 27713520 [47, 59] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 59994789595 57201408000 [59] := branch (takeCase (fun _ _ _ _ => wide 396640083181 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 10252949159159 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 2819755110965 2689657872000 [59] := branch (takeCase (fun _ _ _ _ => wide 2440107516323 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 1276484885 1191696000 [47, 59] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 2579775952585 2459661246720 [59] := branch (takeCase (fun _ _ _ _ => wide 27227091781447 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 54888850055 51242942640 [47, 59] := branch (takeCase row_2_1_4_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [43, 47, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_61 : safe 36373260755 35341194240 1 61 22 :=
  scan_sound 36373260755 35341194240 1 61 [(305,[]),(3,[]),(5,[]),(364070677549,[]),(3,[]),(431165994113,[]),(292124927887,[]),(3,[]),(7,[]),(206413546249,[]),(3,[]),(508830966845,[]),(5,[]),(3,[]),(382561232159,[]),(7,[]),(3,[]),(5,[]),(459875242279,[]),(3,[]),(165371203259,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_61 : safe 36373260755 35341194240 2 61 22 :=
  scan_sound 36373260755 35341194240 2 61 [(3965,[]),(3,[]),(5,[]),(19467987802831,[]),(3,[]),(25026144992503,[]),(23747474729239,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(31995941650999,[]),(7,[]),(3,[]),(5,[]),(41914005085831,[]),(3,[]),(57179980543135,[]),(71473053866167,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_61 : safe 36373260755 35341194240 3 61 19 :=
  scan_sound 36373260755 35341194240 3 61 [(305,[]),(3,[]),(5,[]),(131806860816517,[]),(3,[]),(684623009288657,[]),(65,[]),(3,[]),(7,[]),(1958850771782569,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1077531626626319,[]),(7,[]),(3,[]),(5,[]),(5789504514025447,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 36373260755 35341194240 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=22) z_2_2_1_1_1_1_61 (by decide)
  · exact block (n:=22) z_2_2_1_1_1_2_61 (by decide)
  · exact block (n:=19) z_2_2_1_1_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 616495945 589019904 [59] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 1928794721765 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 16367631015007 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 28975309415 27696206736 [59] := branch (takeCase (fun _ _ _ _ => wide 128210994665 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 72400526902843 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 1361839542505 1301733987840 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 13116935 12271248 [47, 59] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 26509325635 25341242688 [59] := branch (takeCase (fun _ _ _ _ => wide 152174525653 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11110633778351 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 1245938304845 1191566348892 [59] := branch (takeCase (fun _ _ _ _ => wide 8286723856427 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 564028205 527942556 [47, 59] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 1139901002305 1089686822400 [59] := branch (takeCase (fun _ _ _ _ => wide 10075076959999 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 24253212815 22701808800 [47, 59] := branch (takeCase row_2_2_3_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [43, 47, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_1 : certified 11713422955 11192924160 [59] := branch (takeCase (fun _ _ _ _ => wide 111955382269 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4848623420711 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 550530878885 526300621440 [59] := branch (takeCase (fun _ _ _ _ => wide 6273872695187 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 249221765 233185920 [47, 59] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (capEnd (by decide))))

private lemma row_2_3_2_1 : certified 503677187065 481550123520 [59] := branch (takeCase (fun _ _ _ _ => wide 2684078019703 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 23672827792055 22642888099680 [59] := branch (takeCase (fun _ _ _ _ => wide 198199615250489 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 10716535895 10032294240 [47, 59] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 21658119043795 20706909696000 [59] := branch (takeCase (fun _ _ _ _ => wide 175360650619621 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 460811043485 431393952000 [47, 59] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [43, 47, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 222555036145 212667105024 [59] := branch (takeCase (fun _ _ _ _ => wide 940318641583 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8126123812637 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 10460086698815 9999784500816 [59] := branch (takeCase (fun _ _ _ _ => wide 1384243634177 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 4735213535 4430564688 [47, 59] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 9569866554235 9149518859328 [59] := branch (takeCase (fun _ _ _ _ => wide 63289207586701 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 203614182005 190614976236 [47, 59] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [43, 47, 59] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 4228545686755 4040676541440 [59] := branch (takeCase (fun _ _ _ _ => wide 6147880813429 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 89969057165 84180761280 [47, 59] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [43, 47, 59] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 43, 47, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_61 : safe 24886967885 24127488000 1 61 19 :=
  scan_sound 24886967885 24127488000 1 61 [(99361845133,[]),(3,[]),(5,[]),(45089687539,[]),(3,[]),(263842665503,[]),(279353430481,[]),(3,[]),(7,[]),(613956247,[]),(3,[]),(351275952611,[]),(5,[]),(3,[]),(89464254017,[]),(7,[]),(3,[]),(5,[]),(297094012729,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_61 : safe 24886967885 24127488000 2 61 19 :=
  scan_sound 24886967885 24127488000 2 61 [(65,[]),(3,[]),(5,[]),(19516785833617,[]),(3,[]),(6187421356393,[]),(23799082554697,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(27502112448553,[]),(7,[]),(3,[]),(5,[]),(28908191428057,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_61 : safe 24886967885 24127488000 3 61 19 :=
  scan_sound 24886967885 24127488000 3 61 [(274108300441573,[]),(3,[]),(5,[]),(1337254967876251,[]),(3,[]),(397982726629583,[]),(65,[]),(3,[]),(7,[]),(579447545714167,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1688904713348177,[]),(7,[]),(3,[]),(5,[]),(4183960067113081,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 24886967885 24127488000 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=19) z_3_1_1_1_1_1_61 (by decide)
  · exact block (n:=19) z_3_1_1_1_1_2_61 (by decide)
  · exact block (n:=19) z_3_1_1_1_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 421813015 402124800 [59] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 17577731387 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 14644036476673 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 19825211705 18908243200 [59] := branch (takeCase (fun _ _ _ _ => wide 170110474679 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 797670400181 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 931784950135 888695808000 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 8974745 8377600 [47, 59] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 18137959645 17300505600 [59] := branch (takeCase (fun _ _ _ _ => wide 170073942091 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1804246439729 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 852484103315 813484190400 [59] := branch (takeCase (fun _ _ _ _ => wide 3886661862053 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 385914035 360427200 [47, 59] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (capEnd (by decide))))

private lemma row_3_1_3_1 : certified 779932264735 743930880000 [59] := branch (takeCase (fun _ _ _ _ => wide 8589803427937 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 16594303505 15498560000 [47, 59] := branch (takeCase row_3_1_3_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [43, 47, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (capEnd (by decide)))))

private lemma row_3_2_1_1 : certified 8014447285 7660477440 [59] := branch (takeCase (fun _ _ _ _ => wide 7746524707 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 36148524857 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 376679022395 360202032960 [59] := branch (takeCase (fun _ _ _ _ => wide 598293268301 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 234487011734743 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 17703914052565 16929655142400 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 170520155 159593280 [47, 59] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 344621233255 329574631680 [59] := branch (takeCase (fun _ _ _ _ => wide 2523716332009 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 132644614204715 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 16197197962985 15496873827120 [59] := branch (takeCase (fun _ _ _ _ => wide 130961441018087 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 7332366665 6866138160 [47, 59] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 14818713029965 14171883264000 [59] := branch (takeCase (fun _ _ _ _ => wide 113662713150523 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 315291766595 295247568000 [47, 59] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [43, 47, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 152274498415 145569177600 [59] := branch (takeCase (fun _ _ _ _ => wide 986701325233 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 91003381209347 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 7156901425505 6844784038400 [59] := branch (takeCase (fun _ _ _ _ => wide 60856521015839 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 3239882945 3032691200 [47, 59] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 6547803431845 6262783027200 [59] := branch (takeCase (fun _ _ _ _ => wide 36738693808531 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 139314966635 130474646400 [47, 59] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [43, 47, 59] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 2893215469885 2765834480640 [59] := branch (takeCase (fun _ _ _ _ => wide 933727841707 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 61557775955 57621551680 [47, 59] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [43, 47, 59] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 43, 47, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 5483569195 5227791360 [59] := branch (takeCase (fun _ _ _ _ => wide 30182770621 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1345418494055 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8879780989381 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 257727752165 245815106240 [59] := branch (takeCase (fun _ _ _ _ => wide 1649815708883 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 168567965803273 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 12113204351755 11553418905600 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 116671685 108912320 [47, 59] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 235793475385 224913841920 [59] := branch (takeCase (fun _ _ _ _ => wide 383203834807 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 67281655987637 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 11082293343095 10575636275280 [59] := branch (takeCase (fun _ _ _ _ => wide 120337058700281 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 5016882455 4685705040 [47, 59] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 10139119441555 9671414016000 [59] := branch (takeCase (fun _ _ _ _ => wide 79699683242149 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 215725945565 201487792000 [47, 59] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [43, 47, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 104187814705 99589425408 [59] := branch (takeCase (fun _ _ _ _ => wide 67623826159 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11664924633821 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 4896827291135 4682777773872 [59] := branch (takeCase (fun _ _ _ _ => wide 14106056043713 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 2216762015 2074779696 [47, 59] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 4480076032315 4284608688576 [59] := branch (takeCase (fun _ _ _ _ => wide 32279916096589 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 95320766645 89262681012 [47, 59] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [43, 47, 59] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 1979568479395 1892460472320 [59] := branch (takeCase (fun _ _ _ _ => wide 2133196260661 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 42118478285 39426259840 [47, 59] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [43, 47, 59] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 43, 47, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 71286399535 67961456640 [59] := branch (takeCase (fun _ _ _ _ => wide 276956977777 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 46214568278339 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 3350460778145 3195604325760 [59] := branch (takeCase (fun _ _ _ _ => wide 28794076536671 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 1516731905 1415863680 [47, 59] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 3065315180005 2923887214080 [59] := branch (takeCase (fun _ _ _ _ => wide 18068095972819 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 65219471915 60914316960 [47, 59] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [43, 47, 59] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 1354441591165 1294665748992 [59] := branch (takeCase (fun _ _ _ _ => wide 6648330234859 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 28817906195 26972203104 [47, 59] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [43, 47, 59] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 43, 47, 59] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 926723193955 883499105280 [59] := branch (takeCase (fun _ _ _ _ => wide 3934604670709 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 19717514765 18406231360 [47, 59] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [43, 47, 59] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 17607740685145 16830657955584 [59] := branch (takeCase (fun _ _ _ _ => wide 102348881017303 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 374632780535 350638707408 [47, 59] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [43, 47, 59] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 43, 47, 59] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 12047401521415 11485488537600 [59] := branch (takeCase (fun _ _ _ _ => wide 85283046711433 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 256327691945 239281011200 [47, 59] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [43, 47, 59] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 43, 47, 59] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 43, 47, 59] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
private def start : Finset ℕ := {1,3,5,13,15,19,39,43,47,57}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 242 at hi
  have u : i ≤ 211 := by omega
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
  · exact ⟨{1,5,47},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{13,43},by decide,by decide⟩
  · exact ⟨{57},by decide,by decide⟩
  · exact ⟨{1,57},by decide,by decide⟩
  · exact ⟨{1,15,43},by decide,by decide⟩
  · exact ⟨{3,57},by decide,by decide⟩
  · exact ⟨{1,3,57},by decide,by decide⟩
  · exact ⟨{5,57},by decide,by decide⟩
  · exact ⟨{1,5,57},by decide,by decide⟩
  · exact ⟨{1,3,13,47},by decide,by decide⟩
  · exact ⟨{3,5,57},by decide,by decide⟩
  · exact ⟨{19,47},by decide,by decide⟩
  · exact ⟨{1,19,47},by decide,by decide⟩
  · exact ⟨{1,5,15,47},by decide,by decide⟩
  · exact ⟨{3,19,47},by decide,by decide⟩
  · exact ⟨{13,57},by decide,by decide⟩
  · exact ⟨{1,13,57},by decide,by decide⟩
  · exact ⟨{15,57},by decide,by decide⟩
  · exact ⟨{1,15,57},by decide,by decide⟩
  · exact ⟨{1,3,13,57},by decide,by decide⟩
  · exact ⟨{3,15,57},by decide,by decide⟩
  · exact ⟨{19,57},by decide,by decide⟩
  · exact ⟨{1,19,57},by decide,by decide⟩
  · exact ⟨{1,5,15,57},by decide,by decide⟩
  · exact ⟨{3,19,57},by decide,by decide⟩
  · exact ⟨{1,3,19,57},by decide,by decide⟩
  · exact ⟨{5,19,57},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{1,39,43},by decide,by decide⟩
  · exact ⟨{3,5,19,57},by decide,by decide⟩
  · exact ⟨{3,39,43},by decide,by decide⟩
  · exact ⟨{39,47},by decide,by decide⟩
  · exact ⟨{1,39,47},by decide,by decide⟩
  · exact ⟨{1,5,39,43},by decide,by decide⟩
  · exact ⟨{3,39,47},by decide,by decide⟩
  · exact ⟨{43,47},by decide,by decide⟩
  · exact ⟨{1,43,47},by decide,by decide⟩
  · exact ⟨{1,5,39,47},by decide,by decide⟩
  · exact ⟨{3,43,47},by decide,by decide⟩
  · exact ⟨{1,3,43,47},by decide,by decide⟩
  · exact ⟨{5,43,47},by decide,by decide⟩
  · exact ⟨{39,57},by decide,by decide⟩
  · exact ⟨{1,39,57},by decide,by decide⟩
  · exact ⟨{1,15,39,43},by decide,by decide⟩
  · exact ⟨{3,39,57},by decide,by decide⟩
  · exact ⟨{43,57},by decide,by decide⟩
  · exact ⟨{1,43,57},by decide,by decide⟩
  · exact ⟨{1,5,39,57},by decide,by decide⟩
  · exact ⟨{3,43,57},by decide,by decide⟩
  · exact ⟨{47,57},by decide,by decide⟩
  · exact ⟨{1,47,57},by decide,by decide⟩
  · exact ⟨{1,5,43,57},by decide,by decide⟩
  · exact ⟨{3,47,57},by decide,by decide⟩
  · exact ⟨{1,3,47,57},by decide,by decide⟩
  · exact ⟨{5,47,57},by decide,by decide⟩
  · exact ⟨{1,5,47,57},by decide,by decide⟩
  · exact ⟨{15,39,57},by decide,by decide⟩
  · exact ⟨{1,15,39,57},by decide,by decide⟩
  · exact ⟨{13,43,57},by decide,by decide⟩
  · exact ⟨{1,13,43,57},by decide,by decide⟩
  · exact ⟨{15,43,57},by decide,by decide⟩
  · exact ⟨{1,15,43,57},by decide,by decide⟩
  · exact ⟨{13,47,57},by decide,by decide⟩
  · exact ⟨{1,13,47,57},by decide,by decide⟩
  · exact ⟨{15,47,57},by decide,by decide⟩
  · exact ⟨{1,15,47,57},by decide,by decide⟩
  · exact ⟨{1,3,13,47,57},by decide,by decide⟩
  · exact ⟨{3,15,47,57},by decide,by decide⟩
  · exact ⟨{19,47,57},by decide,by decide⟩
  · exact ⟨{1,19,47,57},by decide,by decide⟩
  · exact ⟨{1,5,15,47,57},by decide,by decide⟩
  · exact ⟨{3,19,47,57},by decide,by decide⟩
  · exact ⟨{1,3,19,47,57},by decide,by decide⟩
  · exact ⟨{5,19,47,57},by decide,by decide⟩
  · exact ⟨{39,43,47},by decide,by decide⟩
  · exact ⟨{1,39,43,47},by decide,by decide⟩
  · exact ⟨{1,15,19,39,57},by decide,by decide⟩
  · exact ⟨{3,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,39,43,47},by decide,by decide⟩
  · exact ⟨{5,39,43,47},by decide,by decide⟩
  · exact ⟨{1,5,39,43,47},by decide,by decide⟩
  · exact ⟨{13,19,47,57},by decide,by decide⟩
  · exact ⟨{1,13,19,47,57},by decide,by decide⟩
  · exact ⟨{15,19,47,57},by decide,by decide⟩
  · exact ⟨{39,43,57},by decide,by decide⟩
  · exact ⟨{1,39,43,57},by decide,by decide⟩
  · exact ⟨{3,15,19,47,57},by decide,by decide⟩
  · exact ⟨{3,39,43,57},by decide,by decide⟩
  · exact ⟨{39,47,57},by decide,by decide⟩
  · exact ⟨{1,39,47,57},by decide,by decide⟩
  · exact ⟨{1,5,39,43,57},by decide,by decide⟩
  · exact ⟨{3,39,47,57},by decide,by decide⟩
  · exact ⟨{43,47,57},by decide,by decide⟩
  · exact ⟨{1,43,47,57},by decide,by decide⟩
  · exact ⟨{1,5,39,47,57},by decide,by decide⟩
  · exact ⟨{3,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,43,47,57},by decide,by decide⟩
  · exact ⟨{5,43,47,57},by decide,by decide⟩
  · exact ⟨{1,5,43,47,57},by decide,by decide⟩
  · exact ⟨{15,39,43,57},by decide,by decide⟩
  · exact ⟨{1,15,39,43,57},by decide,by decide⟩
  · exact ⟨{13,39,47,57},by decide,by decide⟩
  · exact ⟨{1,13,39,47,57},by decide,by decide⟩
  · exact ⟨{15,39,47,57},by decide,by decide⟩
  · exact ⟨{1,15,39,47,57},by decide,by decide⟩
  · exact ⟨{13,43,47,57},by decide,by decide⟩
  · exact ⟨{1,13,43,47,57},by decide,by decide⟩
  · exact ⟨{15,43,47,57},by decide,by decide⟩
  · exact ⟨{1,15,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,13,43,47,57},by decide,by decide⟩
  · exact ⟨{3,15,43,47,57},by decide,by decide⟩
  · exact ⟨{19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,5,15,43,47,57},by decide,by decide⟩
  · exact ⟨{3,19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,19,43,47,57},by decide,by decide⟩
  · exact ⟨{5,19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,5,19,43,47,57},by decide,by decide⟩
  · exact ⟨{15,19,39,43,57},by decide,by decide⟩
  · exact ⟨{1,15,19,39,43,57},by decide,by decide⟩
  · exact ⟨{13,15,43,47,57},by decide,by decide⟩
  · exact ⟨{1,13,15,43,47,57},by decide,by decide⟩
  · exact ⟨{15,19,39,47,57},by decide,by decide⟩
  · exact ⟨{1,15,19,39,47,57},by decide,by decide⟩
  · exact ⟨{13,19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,13,19,43,47,57},by decide,by decide⟩
  · exact ⟨{15,19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,15,19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,13,19,43,47,57},by decide,by decide⟩
  · exact ⟨{3,15,19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,15,19,43,47,57},by decide,by decide⟩
  · exact ⟨{39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19,43,47,57},by decide,by decide⟩
  · exact ⟨{3,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,39,43,47,57},by decide,by decide⟩
  · exact ⟨{5,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,5,39,43,47,57},by decide,by decide⟩
  · exact ⟨{3,13,15,19,39,47,57},by decide,by decide⟩
  · exact ⟨{3,5,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,5,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,5,13,15,19,39,47,57},by decide,by decide⟩
  · exact ⟨{3,13,15,19,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,13,15,19,43,47,57},by decide,by decide⟩
  · exact ⟨{13,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,13,39,43,47,57},by decide,by decide⟩
  · exact ⟨{15,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,15,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,13,39,43,47,57},by decide,by decide⟩
  · exact ⟨{3,15,39,43,47,57},by decide,by decide⟩
  · exact ⟨{19,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,19,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,5,15,39,43,47,57},by decide,by decide⟩
  · exact ⟨{3,19,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,3,19,39,43,47,57},by decide,by decide⟩
  · exact ⟨{5,19,39,43,47,57},by decide,by decide⟩
  · exact ⟨{1,5,19,39,43,47,57},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 39, 43, 47, 57, 59, 65, 95, 129, 141, 177, 195, 215, 235, 247, 285, 295, 559, 611, 645, 705, 741, 767, 817, 885, 893, 1121, 1235, 1677, 1833, 2021, 2301, 2451, 2537, 2679, 2773, 2795, 3055, 3363, 3705, 3835, 4085, 4465, 5605, 6063, 7611, 8319, 8385, 9165, 10105, 10621, 11505, 11609, 12255, 12685, 13395, 13865, 14573, 16815, 26273, 30315, 31863, 32981, 34827, 36049, 38055, 38399, 41595, 43719, 48203, 52687, 53105, 58045, 72865, 78819, 98943, 108147, 115197, 119239, 131365, 144609, 158061, 159315, 164905, 174135, 180245, 191995, 218595, 241015, 263435, 357717, 394095, 494715, 499187, 540735, 575985, 596195, 626639, 684931, 723045, 790305, 1497561, 1550107, 1788585, 1879917, 2054793, 2265541, 2495935, 3133195, 3424655, 4650321, 6796623, 7487805, 7750535, 9399585, 10273965, 11327705, 23251605, 29452033, 33983115, 88356099, 147260165]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 441780495 43 31 409777905 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 61 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*43^f*47^g*59^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*43^f*47^g*59^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 43 f*geomSum 47 g*geomSum 59 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 441780495 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 43)) (Nat.le_self_pow hg.ne' 47)) (Nat.le_self_pow hh.ne' 59))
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
    exact (by decide : (10:ℕ)^21 ≤ 441780495*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=47) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*43^f*47^g*59^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*43^f*47^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e*43^f) (47^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e) (43^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)), base, sigSum (by norm_num : Nat.Prime 13), sigSum (by norm_num : Nat.Prime 19), sigSum (by norm_num : Nat.Prime 43), sigSum (by norm_num : Nat.Prime 47), sigSum (by norm_num : Nat.Prime 59)]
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
    have lim : 3*N*61^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*43^(f-1)*47^(g-1)*59^(h-1)*m
  have en : 3*N*m = 441780495*M := by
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
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 13) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (88356099*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 441780495*M = 88356099*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (88356099*M) := (show Odd 88356099 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 43 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 59 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (43, 1, false), (47, 1, false), (59, 1, false)] 61 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*43^e4*47^e5*59^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := caseJ
