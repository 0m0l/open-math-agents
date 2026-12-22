import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private lemma z_1_1_1_1_1_1_61 : safe 139691305 134120448 1 61 7 :=
  scan_sound 139691305 134120448 1 61 [(6403673153,[(4040403,3070403),(2020202,2070402),(5,0),(13,0),(3040404,4070404)]),(3,[]),(5,[]),(2511229247,[(2020202,2070502),(9030304,4070703),(5,0),(3090409,7070707)]),(3,[]),(8520401947,[(3030303,3090303),(5,0),(3030303,3090303),(2020202,2090302)]),(3153643925,[(3040404,4070404),(19,0),(59,0)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_61 : safe 139691305 134120448 2 61 7 :=
  scan_sound 139691305 134120448 2 61 [(13,[]),(3,[]),(5,[]),(144757448021,[]),(3,[]),(637938296717,[]),(37745744621,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_61 : safe 139691305 134120448 3 61 7 :=
  scan_sound 139691305 134120448 3 61 [(16518259444217,[]),(3,[]),(5,[]),(47647408775,[]),(3,[]),(8811723744139,[]),(2665,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_61 : safe 139691305 134120448 4 61 7 :=
  scan_sound 139691305 134120448 4 61 [(163439595440237,[]),(3,[]),(5,[]),(978006599595629,[]),(3,[]),(443586167262365,[]),(1178894386046813,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 139691305 134120448 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=7) z_1_1_1_1_1_1_61 (by decide)
  · exact block (n:=7) z_1_1_1_1_1_2_61 (by decide)
  · exact block (n:=7) z_1_1_1_1_1_3_61 (by decide)
  · exact block (n:=7) z_1_1_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_61 : safe 7403639165 7110867456 1 61 7 :=
  scan_sound 7403639165 7110867456 1 61 [(146728157533,[]),(3,[]),(5,[]),(129979822627,[]),(3,[]),(109036199183,[]),(397302244321,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_61 : safe 7403639165 7110867456 2 61 7 :=
  scan_sound 7403639165 7110867456 2 61 [(13,[]),(3,[]),(5,[]),(3145367942305,[]),(3,[]),(11717841615097,[]),(25003258696921,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_61 : safe 7403639165 7110867456 3 61 7 :=
  scan_sound 7403639165 7110867456 3 61 [(1231094638347061,[]),(3,[]),(5,[]),(311284095457099,[]),(3,[]),(2253960689691839,[]),(2665,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 7403639165 7110867456 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=7) z_1_1_1_1_2_1_61 (by decide)
  · exact block (n:=7) z_1_1_1_1_2_2_61 (by decide)
  · exact block (n:=7) z_1_1_1_1_2_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 2635685 2483712 [53] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 10519669157 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11675138673073 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 751628987819789 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_61 : safe 6006726115 5770227456 1 61 8 :=
  scan_sound 6006726115 5770227456 1 61 [(78583297859,[]),(3,[]),(5,[]),(351961817405,[]),(3,[]),(236883594193,[]),(56496366911,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_61 : safe 6006726115 5770227456 2 61 8 :=
  scan_sound 6006726115 5770227456 2 61 [(13,[]),(3,[]),(5,[]),(17228693135231,[]),(3,[]),(3287408519207,[]),(17942545277255,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_61 : safe 6006726115 5770227456 3 61 8 :=
  scan_sound 6006726115 5770227456 3 61 [(180474226553963,[]),(3,[]),(5,[]),(2113521581333,[]),(3,[]),(573020541766177,[]),(2665,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_4_61 : safe 6006726115 5770227456 4 61 1 :=
  scan_sound 6006726115 5770227456 4 61 [(14882965848494279,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 6006726115 5770227456 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=8) z_1_1_1_2_1_1_61 (by decide)
  · exact block (n:=8) z_1_1_1_2_1_2_61 (by decide)
  · exact block (n:=8) z_1_1_1_2_1_3_61 (by decide)
  · exact block (n:=1) z_1_1_1_2_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 113334455 106856064 [53] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 3016505851 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2056104684911 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 260278641432979 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 4873381565 4594867200 [53] := branch (takeCase (fun _ _ _ _ => wide 32481120869 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1544210804593 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 91969030257101 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 209555407295 197579346048 [53] := branch (takeCase (fun _ _ _ _ => wide 6573309285551 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 435678373285843 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 9010882513685 8495911936512 [53] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 61295 56448 [43, 53] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_61 : safe 5727343505 5502131712 1 61 8 :=
  scan_sound 5727343505 5502131712 1 61 [(332311318105,[]),(3,[]),(5,[]),(155062117159,[]),(3,[]),(26054273699,[]),(71920148365,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_61 : safe 5727343505 5502131712 2 61 8 :=
  scan_sound 5727343505 5502131712 2 61 [(13,[]),(3,[]),(5,[]),(10425651220813,[]),(3,[]),(21200777901253,[]),(21718200561445,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_61 : safe 5727343505 5502131712 3 61 8 :=
  scan_sound 5727343505 5502131712 3 61 [(98986907766097,[]),(3,[]),(5,[]),(155590827598639,[]),(3,[]),(1219361133931667,[]),(2665,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_4_61 : safe 5727343505 5502131712 4 61 1 :=
  scan_sound 5727343505 5502131712 4 61 [(13137920616908965,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 5727343505 5502131712 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=8) z_1_1_2_1_1_1_61 (by decide)
  · exact block (n:=8) z_1_1_2_1_1_2_61 (by decide)
  · exact block (n:=8) z_1_1_2_1_1_3_61 (by decide)
  · exact block (n:=1) z_1_1_2_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 108063085 101891328 [53] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => wide 200310969857 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2296851478813 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 38424338994761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 4646712655 4383642816 [53] := branch (takeCase (fun _ _ _ _ => wide 15006086815 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11357639988035 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 75967530335959 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 199808644165 188498956800 [53] := branch (takeCase (fun _ _ _ _ => wide 562598790109 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 65781102024713 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 8591771699095 8105457458112 [53] := branch (takeCase (fun _ _ _ _ => wide 363634724648215 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 2513095 2315712 [43, 53] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_1 : certified 4430586485 4177603584 [53] := branch (takeCase (fun _ _ _ _ => wide 108086758445 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9379655900953 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 13977018086357 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 190515218855 179731899648 [53] := branch (takeCase (fun _ _ _ _ => wide 298571491079 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 221404813279435 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 8192154410765 7728566630400 [53] := branch (takeCase (fun _ _ _ _ => wide 30841672181909 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 103036895 94945536 [43, 53] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 181654045885 171281806080 [53] := branch (takeCase (fun _ _ _ _ => wide 1795978141285 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 35810454418289 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 7811123973055 7369010429760 [53] := branch (takeCase (fun _ _ _ _ => wide 8918473692463 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 4224512695 3892768320 [43, 53] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 7447815881285 7022554108416 [53] := branch (takeCase (fun _ _ _ _ => wide 11809580540381 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 173205020495 159603502464 [43, 53] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1495 1344 [41, 43, 53] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_61 : safe 3212900015 3090358656 1 61 9 :=
  scan_sound 3212900015 3090358656 1 61 [(91688309095,[]),(3,[]),(5,[]),(41596137241,[]),(3,[]),(96184934045,[]),(65440166707,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_61 : safe 3212900015 3090358656 2 61 9 :=
  scan_sound 3212900015 3090358656 2 61 [(13,[]),(3,[]),(5,[]),(9396648770035,[]),(3,[]),(6995880984187,[]),(7246856147995,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_61 : safe 3212900015 3090358656 3 61 9 :=
  scan_sound 3212900015 3090358656 3 61 [(115996358570095,[]),(3,[]),(5,[]),(7554018904849,[]),(3,[]),(1033170828924077,[]),(2665,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_4_61 : safe 3212900015 3090358656 4 61 4 :=
  scan_sound 3212900015 3090358656 4 61 [(6108775734134299,[]),(3,[]),(5,[]),(56848524457109659,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 3212900015 3090358656 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=9) z_1_2_1_1_1_1_61 (by decide)
  · exact block (n:=9) z_1_2_1_1_1_2_61 (by decide)
  · exact block (n:=9) z_1_2_1_1_1_3_61 (by decide)
  · exact block (n:=4) z_1_2_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 60620755 57228864 [53] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 39286183679 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1654079890339 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 339170503434935 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 2606692465 2462141808 [53] := branch (takeCase (fun _ _ _ _ => wide 95458098145 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5868202370045 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8149567347049 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 112087775995 105873398400 [53] := branch (takeCase (fun _ _ _ _ => wide 118101871843 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 41901326112311 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 4819774367785 4552557431856 [53] := branch (takeCase (fun _ _ _ _ => wide 117551285536969 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 1409785 1300656 [43, 53] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 2485450955 2347746016 [53] := branch (takeCase (fun _ _ _ _ => wide 23951819027 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5334619463655 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 25504062438251 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 106874391065 101006436552 [53] := branch (takeCase (fun _ _ _ _ => wide 1729284805097 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 98077479616213 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 4595598815795 4343330129600 [53] := branch (takeCase (fun _ _ _ _ => wide 20599941512363 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 57801185 53357864 [43, 53] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 101903489155 96258949248 [53] := branch (takeCase (fun _ _ _ _ => wide 610361126491 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 42009477425231 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 4381850033665 4141322521056 [53] := branch (takeCase (fun _ _ _ _ => wide 185666265667537 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 2369848585 2187703392 [43, 53] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 4178043055355 3946618281760 [53] := branch (takeCase (fun _ _ _ _ => wide 36950962985891 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 97163791985 89695870040 [43, 53] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2 : certified 34385 30968 [41, 43, 53] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (capEnd (by decide))))))

private lemma row_1_3_1_1 : certified 1394277365 1316367360 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 59953926695 56633713920 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 2578018847885 2435279616000 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 32425055 29917440 [43, 53] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 57165371965 54002403840 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 2458110994495 2323330692480 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 1329427255 1227327360 [43, 53] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 2343780250565 2214129899520 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 54506517455 50321134080 [43, 53] := branch (takeCase row_1_3_3_1 (capEnd (by decide)))

private lemma row_1_3 : certified 790855 712320 [41, 43, 53] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (capEnd (by decide)))))

private lemma row_1_4_1_1 : certified 32068379395 30276552768 [53] := branch (takeCase (fun _ _ _ _ => wide 583624467931 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 26534414518607 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 1378940313985 1302579872496 [53] := branch (takeCase (fun _ _ _ _ => wide 24719047691857 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 745776265 688103472 [43, 53] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 1314803555195 1242059533792 [53] := branch (takeCase (fun _ _ _ _ => wide 13843762299107 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 30576826865 28228625768 [43, 53] := branch (takeCase row_1_4_2_1 (capEnd (by decide)))

private lemma row_1_4 : certified 18189665 16383416 [41, 43, 53] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (capEnd (by decide))))

private lemma row_1_5_1_1 : certified 737572726085 696360817152 [53] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 17152854095 15826382208 [43, 53] := branch (takeCase row_1_5_1_1 (capEnd (by decide)))

private lemma row_1_5 : certified 418362295 376818624 [41, 43, 53] := branch (takeCase row_1_5_1 (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 16964172699955 16016298897984 [53] := branch (takeCase (fun _ _ _ _ => wide 645900744031531 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 394515644185 364006793136 [43, 53] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 9622332785 8666828408 [41, 43, 53] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [23, 41, 43, 53] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_61 : safe 1815986965 1753145856 1 61 13 :=
  scan_sound 1815986965 1753145856 1 61 [(61,[]),(3,[]),(5,[]),(43388798843,[]),(3,[]),(56154751687,[]),(127575951785,[(3040404,4070404)]),(3,[]),(7,[]),(22062793343,[]),(3,[]),(65018272747,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_61 : safe 1815986965 1753145856 2 61 13 :=
  scan_sound 1815986965 1753145856 2 61 [(793,[]),(3,[]),(5,[]),(4497649879145,[]),(3,[]),(7946591159681,[]),(2435666424929,[]),(3,[]),(7,[]),(43,[]),(3,[]),(6349874998025,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_61 : safe 1815986965 1753145856 3 61 13 :=
  scan_sound 1815986965 1753145856 3 61 [(61,[]),(3,[]),(5,[]),(5898615546851,[]),(3,[]),(138451478090743,[]),(2665,[]),(3,[]),(7,[]),(7255578986207,[]),(3,[]),(3445,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_61 : safe 1815986965 1753145856 4 61 8 :=
  scan_sound 1815986965 1753145856 4 61 [(305,[]),(3,[]),(5,[]),(30179754253358561,[]),(3,[]),(5097932639858897,[]),(31514612103278225,[]),(3,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 1815986965 1753145856 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=13) z_2_1_1_1_1_1_61 (by decide)
  · exact block (n:=13) z_2_1_1_1_1_2_61 (by decide)
  · exact block (n:=13) z_2_1_1_1_1_3_61 (by decide)
  · exact block (n:=8) z_2_1_1_1_1_4_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 34263905 32465664 [53] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ _ _ _ => wide 48359308429 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 577723153913 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 157402064002357 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_2 : certified 1473347915 1396761408 [53] := branch (takeCase (fun _ _ _ _ => wide 24742683923 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 921380628775 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 12559458656363 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 63353960345 60061478400 [53] := branch (takeCase (fun _ _ _ _ => wide 298882630073 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 133241605621 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 2724220294835 2582644309056 [53] := branch (takeCase (fun _ _ _ _ => wide 125195576144939 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 796835 737856 [43, 53] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

private lemma row_2_1_2_1 : certified 1404820105 1331865216 [53] := branch (takeCase (fun _ _ _ _ => wide 8884839625 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2541466988741 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 74740288849 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 60407264515 57300473952 [53] := branch (takeCase (fun _ _ _ _ => wide 1786934785051 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 127135897245359 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 2597512374145 2463950649600 [53] := branch (takeCase (fun _ _ _ _ => wide 2112622520593 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 32670235 30269664 [43, 53] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 57597624305 54607246848 [53] := branch (takeCase (fun _ _ _ _ => wide 2833154820257 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 116054702937661 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 2476697845115 2349352688256 [53] := branch (takeCase (fun _ _ _ _ => wide 117129162575459 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 1339479635 1241073792 [43, 53] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 2361502596505 2238897893760 [53] := branch (takeCase (fun _ _ _ _ => wide 16339528802233 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 54918665035 50884043040 [43, 53] := branch (takeCase row_2_1_4_1 (capEnd (by decide)))

private lemma row_2_1 : certified 19435 17568 [41, 43, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_1_1 : certified 788069815 748063008 [53] := branch (takeCase (fun _ _ _ _ => wide 8888221303 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1491141963611 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11444945352559 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 33887002045 32183710776 [53] := branch (takeCase (fun _ _ _ _ => wide 70898657077 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 76403645373257 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 1457141087935 1383916564800 [53] := branch (takeCase (fun _ _ _ _ => wide 2899079502511 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 18327205 17001432 [43, 53] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 32310862415 30688394352 [53] := branch (takeCase (fun _ _ _ _ => wide 437904020831 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3032516749459 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 1389367083845 1320298420644 [53] := branch (takeCase (fun _ _ _ _ => wide 29562523652477 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 751415405 697463508 [43, 53] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 1324745359015 1258241979456 [53] := branch (takeCase (fun _ _ _ _ => wide 57624611575303 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 30808031605 28596408624 [43, 53] := branch (takeCase row_2_2_3_1 (capEnd (by decide)))

private lemma row_2_2 : certified 447005 404796 [41, 43, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_1 : certified 18125605745 17206801920 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 779401047035 740283546240 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 421525715 391063680 [43, 53] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (capEnd (by decide))))

private lemma row_2_3_2_1 : certified 743149835545 705888564480 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 17282554315 16042921920 [43, 53] := branch (takeCase row_2_3_2_1 (capEnd (by decide)))

private lemma row_2_3 : certified 10281115 9311040 [41, 43, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (capEnd (by decide))))

private lemma row_2_4_1_1 : certified 416888932135 395757796896 [53] := branch (takeCase (fun _ _ _ _ => wide 4033414130311 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 979830531831275 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 17926224081805 17026579761912 [53] := branch (takeCase (fun _ _ _ _ => wide 890804872701589 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 9695091445 8994495384 [43, 53] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 17092446217535 16235492477424 [53] := branch (takeCase (fun _ _ _ _ => wide 197487748207631 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 397498749245 368988465396 [43, 53] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 236465645 214154652 [41, 43, 53] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 9588445439105 9102430681344 [53] := branch (takeCase (fun _ _ _ _ => common 169 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 222987103235 206873424576 [43, 53] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 5438709835 4925557728 [41, 43, 53] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [23, 41, 43, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_61 : safe 23607830545 22800476160 1 61 13 :=
  scan_sound 23607830545 22800476160 1 61 [(23508176345,[]),(3,[]),(5,[]),(25486633895,[]),(3,[]),(157128475939,[]),(30263218445,[]),(3,[]),(7,[]),(48860372411,[]),(3,[]),(7167966679,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_61 : safe 23607830545 22800476160 2 61 13 :=
  scan_sound 23607830545 22800476160 2 61 [(65,[]),(3,[]),(5,[]),(12213744712397,[]),(3,[]),(15419124336197,[]),(17336147559077,[]),(3,[]),(7,[]),(215,[]),(3,[]),(20528920863725,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_61 : safe 23607830545 22800476160 3 61 13 :=
  scan_sound 23607830545 22800476160 3 61 [(917431509528785,[]),(3,[]),(5,[]),(633193411671983,[]),(3,[]),(257037559496467,[]),(2665,[]),(3,[]),(7,[]),(294141450468251,[]),(3,[]),(3445,[]),(5,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 23607830545 22800476160 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=13) z_3_1_1_1_1_1_61 (by decide)
  · exact block (n:=13) z_3_1_1_1_1_2_61 (by decide)
  · exact block (n:=13) z_3_1_1_1_1_3_61 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 445430765 422231040 [53] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 117337543297 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1102598992541 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 19153522895 18165530880 [53] := branch (takeCase (fun _ _ _ _ => wide 73365331103 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3062927421955 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 823601484485 781127424000 [53] := branch (takeCase (fun _ _ _ _ => wide 8045538215261 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 10358855 9596160 [43, 53] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 18262661365 17321525760 [53] := branch (takeCase (fun _ _ _ _ => wide 144494661037 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8757809804441 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 785294438695 745219278720 [53] := branch (takeCase (fun _ _ _ _ => wide 2250998593927 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 424713055 393671040 [43, 53] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (capEnd (by decide))))

private lemma row_3_1_3_1 : certified 748769115965 710192609280 [53] := branch (takeCase (fun _ _ _ _ => wide 2782478601701 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 17413235255 16140741120 [43, 53] := branch (takeCase row_3_1_3_1 (capEnd (by decide)))

private lemma row_3_1 : certified 252655 228480 [41, 43, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (capEnd (by decide)))))

private lemma row_3_2_1_1 : certified 10244907595 9728906880 [53] := branch (takeCase (fun _ _ _ _ => wide 76176756499 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1426373383079 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 440531026585 418564107360 [53] := branch (takeCase (fun _ _ _ _ => wide 4415636738041 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 107314699744757 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 18942834143155 17998477728000 [53] := branch (takeCase (fun _ _ _ _ => wide 14899153332907 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 238253665 221111520 [43, 53] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 420041211395 399116822720 [53] := branch (takeCase (fun _ _ _ _ => wide 2322659892059 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 53008885298319 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 18061772089985 17171094213840 [53] := branch (takeCase (fun _ _ _ _ => wide 89183974149329 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 9768400265 9070836880 [43, 53] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 17221689667195 16364021372160 [53] := branch (takeCase (fun _ _ _ _ => wide 22825526269795 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 400504410865 371909576640 [43, 53] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 5811065 5264560 [41, 43, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 235632874685 223782451200 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 10132213611455 9627731366400 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 5479834295 5085964800 [43, 53] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 9660947862085 9180408652800 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 224673206095 208645651200 [43, 53] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 133654495 121094400 [41, 43, 53] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 5419556117755 5147013970560 [53] := branch (takeCase (fun _ _ _ _ => wide 1531971436003 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 126036188785 116977590240 [43, 53] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 3074053385 2785180720 [41, 43, 53] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [23, 41, 43, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 5790599945 5489180928 [53] := branch (takeCase (fun _ _ _ _ => wide 65008046921 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4032253187653 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 13514113007825 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 248995797635 236159534016 [53] := branch (takeCase (fun _ _ _ _ => wide 1130774431835 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 32696012025871 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 10706819298305 10154984716800 [53] := branch (takeCase (fun _ _ _ _ => wide 42591727002257 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 134665115 124754112 [43, 53] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 237414597745 225187112832 [53] := branch (takeCase (fun _ _ _ _ => wide 2142767771425 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 334842680600381 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 10208827703035 9688163740704 [53] := branch (takeCase (fun _ _ _ _ => wide 426662532324643 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 5521269715 5117888928 [43, 53] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 9733998507545 9232802320896 [53] := branch (takeCase (fun _ _ _ _ => wide 217709398668089 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 226372058315 209836416384 [43, 53] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 3284515 2970336 [41, 43, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 133183798735 126479877216 [53] := branch (takeCase (fun _ _ _ _ => wide 300853162207 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 251936886999587 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 5726903345605 5441509262952 [53] := branch (takeCase (fun _ _ _ _ => wide 257850665853133 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 3097297645 2874542664 [43, 53] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 5460535748135 5188686391504 [53] := branch (takeCase (fun _ _ _ _ => wide 137180714124647 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 126989203445 117924690716 [43, 53] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 75543845 68441492 [41, 43, 53] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 3063227370905 2909265891840 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 71237845835 66119679360 [43, 53] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 1737508435 1574278080 [41, 43, 53] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [23, 41, 43, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 75277799285 71359529472 [53] := branch (takeCase (fun _ _ _ _ => wide 3097005321005 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 191743594286617 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 3236945369255 3070081574784 [53] := branch (takeCase (fun _ _ _ _ => wide 30412571566343 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 1750646495 1621807488 [43, 53] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 3086389770685 2927439744768 [53] := branch (takeCase (fun _ _ _ _ => wide 158005115573605 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 71776506295 66532721472 [43, 53] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 42698695 38614464 [41, 43, 53] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 1731389383555 1644242491584 [53] := branch (takeCase (fun _ _ _ _ => wide 49126071976027 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 40264869385 37369147536 [43, 53] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 982069985 889741608 [41, 43, 53] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [23, 41, 43, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 978611390705 927674060544 [53] := branch (takeCase (fun _ _ _ _ => wide 13336398757793 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 22758404435 21083501376 [43, 53] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 555083035 501988128 [41, 43, 53] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 22508061986215 21375156478368 [53] := branch (takeCase (fun _ _ _ _ => wide 1116359986570951 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 523443302005 485799010872 [43, 53] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 12766909805 11566643116 [41, 43, 53] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [23, 41, 43, 53] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 12721948079165 12059762964480 [53] := branch (takeCase (fun _ _ _ _ => wide 58272152449253 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 295859257655 274085521920 [43, 53] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 7216079455 6525845760 [41, 43, 53] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [23, 41, 43, 53] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 23, 41, 43, 53] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
private def start : Finset ℕ := {1,3,5,13,15,23,39,41,43,53}
private lemma initial : band start 42 := by
  intro i lo hi
  change i+42 ≤ 236 at hi
  have u : i ≤ 194 := by omega
  interval_cases i
  · exact ⟨{1,41},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{1,43},by decide,by decide⟩
  · exact ⟨{1,3,41},by decide,by decide⟩
  · exact ⟨{3,43},by decide,by decide⟩
  · exact ⟨{1,3,43},by decide,by decide⟩
  · exact ⟨{5,43},by decide,by decide⟩
  · exact ⟨{1,5,43},by decide,by decide⟩
  · exact ⟨{1,3,5,41},by decide,by decide⟩
  · exact ⟨{3,5,43},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{53},by decide,by decide⟩
  · exact ⟨{1,53},by decide,by decide⟩
  · exact ⟨{1,13,41},by decide,by decide⟩
  · exact ⟨{3,53},by decide,by decide⟩
  · exact ⟨{1,3,53},by decide,by decide⟩
  · exact ⟨{5,53},by decide,by decide⟩
  · exact ⟨{1,5,53},by decide,by decide⟩
  · exact ⟨{1,3,13,43},by decide,by decide⟩
  · exact ⟨{3,5,53},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{1,23,39},by decide,by decide⟩
  · exact ⟨{23,41},by decide,by decide⟩
  · exact ⟨{1,23,41},by decide,by decide⟩
  · exact ⟨{13,53},by decide,by decide⟩
  · exact ⟨{1,13,53},by decide,by decide⟩
  · exact ⟨{15,53},by decide,by decide⟩
  · exact ⟨{1,15,53},by decide,by decide⟩
  · exact ⟨{1,3,13,53},by decide,by decide⟩
  · exact ⟨{3,15,53},by decide,by decide⟩
  · exact ⟨{1,3,15,53},by decide,by decide⟩
  · exact ⟨{5,15,53},by decide,by decide⟩
  · exact ⟨{1,5,15,53},by decide,by decide⟩
  · exact ⟨{13,23,39},by decide,by decide⟩
  · exact ⟨{23,53},by decide,by decide⟩
  · exact ⟨{1,23,53},by decide,by decide⟩
  · exact ⟨{1,13,23,41},by decide,by decide⟩
  · exact ⟨{3,23,53},by decide,by decide⟩
  · exact ⟨{39,41},by decide,by decide⟩
  · exact ⟨{1,39,41},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{1,39,43},by decide,by decide⟩
  · exact ⟨{41,43},by decide,by decide⟩
  · exact ⟨{1,41,43},by decide,by decide⟩
  · exact ⟨{1,3,39,43},by decide,by decide⟩
  · exact ⟨{3,41,43},by decide,by decide⟩
  · exact ⟨{1,3,41,43},by decide,by decide⟩
  · exact ⟨{5,41,43},by decide,by decide⟩
  · exact ⟨{1,5,41,43},by decide,by decide⟩
  · exact ⟨{15,23,53},by decide,by decide⟩
  · exact ⟨{39,53},by decide,by decide⟩
  · exact ⟨{1,39,53},by decide,by decide⟩
  · exact ⟨{41,53},by decide,by decide⟩
  · exact ⟨{1,41,53},by decide,by decide⟩
  · exact ⟨{43,53},by decide,by decide⟩
  · exact ⟨{1,43,53},by decide,by decide⟩
  · exact ⟨{1,3,41,53},by decide,by decide⟩
  · exact ⟨{3,43,53},by decide,by decide⟩
  · exact ⟨{1,3,43,53},by decide,by decide⟩
  · exact ⟨{5,43,53},by decide,by decide⟩
  · exact ⟨{1,5,43,53},by decide,by decide⟩
  · exact ⟨{23,39,41},by decide,by decide⟩
  · exact ⟨{1,23,39,41},by decide,by decide⟩
  · exact ⟨{13,39,53},by decide,by decide⟩
  · exact ⟨{1,13,39,53},by decide,by decide⟩
  · exact ⟨{13,41,53},by decide,by decide⟩
  · exact ⟨{1,13,41,53},by decide,by decide⟩
  · exact ⟨{13,43,53},by decide,by decide⟩
  · exact ⟨{1,13,43,53},by decide,by decide⟩
  · exact ⟨{15,43,53},by decide,by decide⟩
  · exact ⟨{1,15,43,53},by decide,by decide⟩
  · exact ⟨{1,3,13,43,53},by decide,by decide⟩
  · exact ⟨{3,15,43,53},by decide,by decide⟩
  · exact ⟨{23,39,53},by decide,by decide⟩
  · exact ⟨{1,23,39,53},by decide,by decide⟩
  · exact ⟨{23,41,53},by decide,by decide⟩
  · exact ⟨{1,23,41,53},by decide,by decide⟩
  · exact ⟨{23,43,53},by decide,by decide⟩
  · exact ⟨{1,23,43,53},by decide,by decide⟩
  · exact ⟨{1,3,23,41,53},by decide,by decide⟩
  · exact ⟨{3,23,43,53},by decide,by decide⟩
  · exact ⟨{39,41,43},by decide,by decide⟩
  · exact ⟨{1,39,41,43},by decide,by decide⟩
  · exact ⟨{1,5,23,43,53},by decide,by decide⟩
  · exact ⟨{3,39,41,43},by decide,by decide⟩
  · exact ⟨{1,3,39,41,43},by decide,by decide⟩
  · exact ⟨{5,39,41,43},by decide,by decide⟩
  · exact ⟨{1,5,39,41,43},by decide,by decide⟩
  · exact ⟨{13,23,41,53},by decide,by decide⟩
  · exact ⟨{1,13,23,41,53},by decide,by decide⟩
  · exact ⟨{13,23,43,53},by decide,by decide⟩
  · exact ⟨{39,41,53},by decide,by decide⟩
  · exact ⟨{1,39,41,53},by decide,by decide⟩
  · exact ⟨{39,43,53},by decide,by decide⟩
  · exact ⟨{1,39,43,53},by decide,by decide⟩
  · exact ⟨{41,43,53},by decide,by decide⟩
  · exact ⟨{1,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,39,43,53},by decide,by decide⟩
  · exact ⟨{3,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,41,43,53},by decide,by decide⟩
  · exact ⟨{5,41,43,53},by decide,by decide⟩
  · exact ⟨{1,5,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,5,39,43,53},by decide,by decide⟩
  · exact ⟨{3,5,41,43,53},by decide,by decide⟩
  · exact ⟨{13,39,41,53},by decide,by decide⟩
  · exact ⟨{1,13,39,41,53},by decide,by decide⟩
  · exact ⟨{13,39,43,53},by decide,by decide⟩
  · exact ⟨{1,13,39,43,53},by decide,by decide⟩
  · exact ⟨{13,41,43,53},by decide,by decide⟩
  · exact ⟨{1,13,41,43,53},by decide,by decide⟩
  · exact ⟨{15,41,43,53},by decide,by decide⟩
  · exact ⟨{1,15,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,13,41,43,53},by decide,by decide⟩
  · exact ⟨{3,15,41,43,53},by decide,by decide⟩
  · exact ⟨{23,39,41,53},by decide,by decide⟩
  · exact ⟨{1,23,39,41,53},by decide,by decide⟩
  · exact ⟨{23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,23,39,43,53},by decide,by decide⟩
  · exact ⟨{23,41,43,53},by decide,by decide⟩
  · exact ⟨{1,23,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,23,39,43,53},by decide,by decide⟩
  · exact ⟨{3,23,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,23,41,43,53},by decide,by decide⟩
  · exact ⟨{5,23,41,43,53},by decide,by decide⟩
  · exact ⟨{1,5,23,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,5,23,39,43,53},by decide,by decide⟩
  · exact ⟨{3,5,23,41,43,53},by decide,by decide⟩
  · exact ⟨{13,23,39,41,53},by decide,by decide⟩
  · exact ⟨{1,13,23,39,41,53},by decide,by decide⟩
  · exact ⟨{13,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,13,23,39,43,53},by decide,by decide⟩
  · exact ⟨{13,23,41,43,53},by decide,by decide⟩
  · exact ⟨{1,13,23,41,43,53},by decide,by decide⟩
  · exact ⟨{15,23,41,43,53},by decide,by decide⟩
  · exact ⟨{39,41,43,53},by decide,by decide⟩
  · exact ⟨{1,39,41,43,53},by decide,by decide⟩
  · exact ⟨{3,15,23,41,43,53},by decide,by decide⟩
  · exact ⟨{3,39,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,39,41,43,53},by decide,by decide⟩
  · exact ⟨{5,39,41,43,53},by decide,by decide⟩
  · exact ⟨{1,5,39,41,43,53},by decide,by decide⟩
  · exact ⟨{3,5,15,23,41,43,53},by decide,by decide⟩
  · exact ⟨{3,5,39,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,5,39,41,43,53},by decide,by decide⟩
  · exact ⟨{13,15,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,13,15,23,39,43,53},by decide,by decide⟩
  · exact ⟨{13,15,23,41,43,53},by decide,by decide⟩
  · exact ⟨{13,39,41,43,53},by decide,by decide⟩
  · exact ⟨{1,13,39,41,43,53},by decide,by decide⟩
  · exact ⟨{15,39,41,43,53},by decide,by decide⟩
  · exact ⟨{1,15,39,41,43,53},by decide,by decide⟩
  · exact ⟨{1,3,13,39,41,43,53},by decide,by decide⟩
  · exact ⟨{3,15,39,41,43,53},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 23, 39, 41, 43, 53, 65, 69, 115, 123, 129, 159, 195, 205, 215, 265, 299, 345, 533, 559, 615, 645, 689, 795, 897, 943, 989, 1219, 1495, 1599, 1677, 1763, 2067, 2173, 2279, 2665, 2795, 2829, 2967, 3445, 3657, 4485, 4715, 4945, 5289, 6095, 6519, 6837, 7995, 8385, 8815, 10335, 10865, 11395, 12259, 12857, 14145, 14835, 15847, 18285, 22919, 26445, 28249, 29627, 32595, 34185, 36777, 38571, 40549, 47541, 49979, 52417, 61295, 64285, 68757, 79235, 84747, 88881, 93439, 114595, 121647, 141245, 148135, 149937, 157251, 183885, 192855, 202745, 237705, 249895, 262085, 280317, 343785, 423735, 444405, 467195, 527137, 608235, 649727, 681421, 749685, 786255, 1214707, 1401585, 1581411, 1949181, 2044263, 2149097, 2635685, 3248635, 3407105, 3644121, 6073535, 6447291, 7907055, 9745905, 10221315, 10745485, 18220605, 27938261, 32236455, 83814783, 139691305]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 419073915 41 42 385648773 0 0 coinsK := by decide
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
    let n := 15*13^d*23^e*41^f*43^g*53^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*23^e*41^f*43^g*53^h
  let D := 4*geomSum 13 d*geomSum 23 e*geomSum 41 f*geomSum 43 g*geomSum 53 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 419073915 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 23)) (Nat.le_self_pow hf.ne' 41)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 53))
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
    exact (by decide : (10:ℕ)^21 ≤ 419073915*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*23^e*41^f*43^g*53^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*23^e*41^f*43^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*23^e*41^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*23^e) (41^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d) (23^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)), base, sigSum (by norm_num : Nat.Prime 13), sigSum (by norm_num : Nat.Prime 23), sigSum (by norm_num : Nat.Prime 41), sigSum (by norm_num : Nat.Prime 43), sigSum (by norm_num : Nat.Prime 53)]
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
  let M := 13^(d-1)*23^(e-1)*41^(f-1)*43^(g-1)*53^(h-1)*m
  have en : 3*N*m = 419073915*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (83814783*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 419073915*M = 83814783*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (83814783*M) := (show Odd 83814783 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 41 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 53 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (23, 1, false), (41, 1, false), (43, 1, false), (53, 1, false)] 61 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*23^e3*41^e4*43^e5*53^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := caseJ
