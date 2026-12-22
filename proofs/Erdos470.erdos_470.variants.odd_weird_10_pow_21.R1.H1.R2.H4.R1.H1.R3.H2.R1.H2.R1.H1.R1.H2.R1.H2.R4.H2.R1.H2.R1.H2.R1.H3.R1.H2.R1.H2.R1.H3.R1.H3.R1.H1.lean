import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
    49 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 49 n)
    (cap : 10^21 ≤ 3*(N*(49+2*n)^a)*(49+2*n)^2 ∨
      D*(49+2*n)^3 ≤ N*(48+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 49+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (48+2*n) (by omega)
      rw [show 48+2*n+1 = 49+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (48+2*n)^3*z) eq
      have pos : 0 < (48+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-24) (by omega)
  rw [show 49+2*(k-24)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*49^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*49^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*49^3) :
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
private lemma z_1_1_1_1_1_1_49 : safe 57406505 56770560 1 49 48 :=
  scan_sound 57406505 56770560 1 49 [(7,[]),(3,[]),(427524137,[(0,0),(17,0),(0,0),(5,0),(19,0),(0,0),(0,0),(0,0),(5,0),(43,0),(13,0),(0,0),(29,0),(5,0),(0,0),(0,0),(41,0),(47,0),(5,0),(23,0),(31,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(17,0),(13,0),(0,0),(5,0),(0,0),(0,0),(29,0),(19,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(13,0),(0,0),(31,0),(17,0),(5,0),(0,0),(0,0),(0,0),(37,0),(5,0),(0,0),(0,0),(19,0),(13,0),(5,0),(47,0),(23,0),(0,0),(0,0),(5,0),(17,0),(29,0),(0,0),(0,0),(5,0),(0,0),(13,0),(0,0),(0,0),(5,0),(0,0),(19,0),(0,0),(31,0),(5,0),(0,0),(0,0),(17,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(37,0),(43,0),(0,0),(0,0),(5,0),(19,0),(0,0),(13,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(23,0),(0,0),(5,0),(13,0),(0,0),(0,0),(0,0),(5,0),(0,0),(17,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(13,0),(5,0),(0,0),(0,0),(37,0),(0,0),(5,0),(23,0),(0,0),(0,0),(17,0),(5,0),(41,0),(13,0),(0,0),(0,0),(5,0),(31,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(17,0),(0,0),(19,0),(23,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(13,0),(0,0),(5,0),(0,0),(0,0),(17,0),(0,0),(5,0),(0,0),(19,0),(0,0),(0,0),(5,0)]),(5,[]),(3,[]),(441779879,[(0,0),(0,0),(19,0),(0,0),(0,0),(0,0),(0,0),(0,0),(13,0),(17,0),(0,0),(0,0),(0,0),(43,0),(0,0),(0,0),(37,0),(0,0),(29,0),(0,0),(0,0),(13,0),(31,0),(0,0),(0,0),(23,0),(17,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(13,0),(0,0),(0,0),(0,0),(0,0),(0,0),(19,0),(0,0),(0,0),(17,0),(53,0),(0,0),(0,0),(13,0),(23,0),(0,0),(0,0),(0,0),(0,0),(31,0),(0,0),(0,0),(43,0),(0,0),(0,0),(19,0),(13,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(23,0),(0,0),(13,0),(0,0),(0,0),(29,0),(17,0),(19,0),(0,0),(0,0),(41,0),(0,0),(0,0),(31,0),(0,0),(13,0),(0,0),(0,0),(0,0),(37,0),(0,0),(0,0),(0,0),(17,0),(0,0),(0,0),(19,0),(0,0),(13,0),(0,0),(0,0),(0,0),(0,0),(0,0),(29,0),(0,0),(47,0),(0,0),(0,0),(0,0),(17,0),(13,0),(0,0),(0,0),(31,0),(19,0),(23,0),(0,0),(0,0),(0,0),(0,0),(41,0),(0,0),(0,0),(13,0),(0,0),(37,0),(17,0),(0,0),(0,0),(0,0),(0,0),(0,0),(29,0),(19,0),(0,0),(0,0),(13,0),(0,0),(23,0),(0,0),(43,0),(0,0),(0,0)]),(425061697,[(0,0),(13,0),(5,0),(53,0),(0,0),(19,0),(29,0),(5,0),(47,0),(37,0),(0,0),(17,0),(5,0),(0,0),(13,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(19,0),(0,0),(0,0),(5,0),(17,0),(0,0),(0,0),(0,0),(5,0),(0,0),(23,0),(29,0),(43,0),(5,0),(0,0),(0,0),(13,0),(0,0),(5,0),(19,0),(0,0),(17,0),(37,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(13,0),(0,0),(47,0),(53,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(29,0),(0,0),(13,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(13,0),(23,0),(19,0),(5,0),(37,0),(0,0),(0,0),(0,0),(5,0),(41,0),(0,0),(0,0),(0,0),(5,0),(29,0),(0,0),(0,0),(17,0),(5,0),(0,0),(0,0),(19,0),(0,0),(5,0),(23,0),(0,0),(13,0),(0,0),(5,0),(0,0),(53,0),(0,0),(0,0),(5,0),(17,0),(0,0),(59,0),(0,0),(5,0),(13,0),(19,0),(37,0),(0,0),(5,0),(0,0),(0,0),(0,0),(23,0),(5,0),(0,0),(41,0),(17,0),(13,0),(5,0),(0,0),(0,0)]),(3,[]),(5,[]),(754395199,[(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(59,0),(0,0),(5,0),(13,0),(0,0),(0,0),(37,0),(5,0),(0,0),(29,0),(19,0),(0,0),(5,0),(0,0),(0,0),(0,0),(13,0),(5,0),(0,0),(47,0),(0,0),(43,0),(5,0),(0,0),(31,0),(0,0),(0,0),(5,0),(0,0),(13,0),(0,0),(0,0),(5,0),(23,0),(0,0),(0,0),(0,0),(5,0),(29,0),(0,0),(0,0),(0,0),(5,0),(37,0),(0,0),(0,0),(0,0),(5,0),(19,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(13,0),(23,0),(5,0),(0,0),(59,0),(0,0),(0,0),(5,0),(0,0),(43,0),(0,0),(47,0),(5,0),(13,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(23,0),(37,0),(13,0),(5,0),(0,0),(0,0),(0,0),(19,0),(5,0),(41,0),(0,0),(53,0),(0,0),(5,0),(0,0),(13,0),(0,0),(29,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(19,0),(0,0)]),(3,[]),(716371739,[(5,0),(0,0),(0,0),(17,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(13,0),(0,0),(59,0),(0,0),(5,0),(19,0),(23,0),(0,0),(0,0),(5,0),(0,0),(0,0),(29,0),(13,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(31,0),(0,0),(37,0),(0,0),(5,0),(41,0),(13,0),(0,0),(43,0),(5,0),(0,0),(47,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(29,0),(0,0),(17,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(31,0),(13,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(17,0),(59,0),(19,0),(0,0),(5,0),(13,0),(41,0),(0,0),(0,0),(5,0),(29,0),(43,0),(0,0),(0,0),(5,0),(23,0),(0,0),(17,0),(13,0),(5,0),(0,0),(19,0),(31,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0)]),(565472917,[(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(19,0),(17,0),(0,0),(5,0),(0,0),(47,0),(0,0),(0,0),(5,0),(29,0),(0,0),(13,0),(23,0),(5,0),(71,0),(0,0),(0,0),(0,0),(5,0),(19,0),(0,0),(0,0),(43,0),(5,0),(13,0),(0,0),(0,0),(67,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(17,0),(0,0),(13,0),(5,0),(0,0),(0,0),(0,0),(31,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(13,0),(0,0),(17,0),(5,0),(0,0),(0,0),(53,0),(19,0),(5,0),(0,0),(41,0),(0,0),(0,0),(5,0),(0,0),(43,0),(0,0),(29,0),(5,0),(17,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(13,0),(0,0),(5,0),(61,0),(0,0),(23,0),(0,0),(5,0),(0,0)]),(3,[]),(7,[]),(812845939,[(0,0),(0,0),(0,0),(0,0),(0,0),(19,0),(0,0),(13,0),(31,0),(23,0),(0,0),(29,0),(43,0),(0,0),(0,0),(0,0),(17,0),(0,0),(0,0),(0,0),(13,0),(0,0),(0,0),(0,0),(19,0),(0,0),(41,0),(0,0),(0,0),(0,0),(0,0),(0,0),(23,0),(13,0),(0,0),(0,0),(0,0),(0,0),(0,0),(31,0),(29,0),(0,0),(0,0),(19,0),(0,0),(37,0),(13,0),(0,0),(0,0),(0,0),(17,0),(0,0),(0,0),(0,0),(0,0),(23,0),(0,0),(0,0),(0,0),(13,0),(0,0),(73,0),(19,0),(47,0),(0,0),(0,0),(59,0),(17,0),(0,0),(29,0),(31,0),(0,0),(13,0),(0,0),(0,0),(0,0),(0,0),(0,0),(23,0),(0,0),(0,0)]),(3,[]),(30046703,[(5,0),(17,0),(0,0),(0,0),(0,0),(5,0),(0,0),(0,0),(29,0),(13,0),(5,0),(0,0),(0,0),(67,0),(0,0),(5,0),(0,0),(0,0),(17,0),(0,0),(5,0),(0,0),(13,0),(37,0),(19,0),(5,0),(0,0),(41,0),(0,0),(73,0),(5,0),(0,0),(0,0),(0,0),(0,0),(5,0),(0,0),(29,0),(0,0),(0,0),(5,0),(23,0),(0,0),(19,0),(43,0),(5,0),(0,0),(61,0),(13,0),(0,0),(5,0),(59,0),(17,0),(0,0),(0,0),(5,0),(31,0),(0,0),(0,0),(79,0),(5,0),(13,0),(19,0),(0,0),(23,0),(5,0),(29,0),(0,0),(41,0),(17,0),(5,0),(0,0),(0,0)]),(5,[]),(3,[]),(553116869,[(0,0),(17,0),(0,0),(19,0),(0,0),(59,0),(0,0),(29,0),(0,0),(0,0),(13,0),(0,0),(41,0),(0,0),(83,0),(0,0),(23,0),(0,0),(17,0),(0,0),(0,0),(71,0),(19,0),(13,0),(0,0),(0,0),(0,0),(37,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(17,0),(13,0),(73,0),(53,0),(23,0),(0,0),(19,0),(43,0),(0,0),(0,0),(0,0),(61,0),(0,0),(0,0),(13,0),(0,0),(0,0),(17,0),(41,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(19,0),(0,0),(13,0),(0,0)]),(7,[]),(3,[]),(5,[]),(859827613,[(13,0),(2020202,2090302),(5,0),(2020202,2090302),(59,0),(2020202,2090302),(3030303,3090303),(5,0),(3030303,3090303),(2020202,2090302),(53,0),(2020202,2090302),(5,0),(13,0),(19,0),(2020202,2090302),(5051307,5090307),(5,0),(3030303,3090303),(2020202,2090302),(3030303,3090303),(29,0),(5,0),(23,0),(17,0),(2020202,2090302),(13,0),(5,0),(5070505,5090305),(31,0),(47,0),(2020202,2090302),(5,0),(19,0),(4040404,4090304),(2020202,2090302),(3030303,3090303),(5,0),(3030303,3090303),(13,0),(5050705,5090305),(17,0),(5,0),(2020202,2090302),(83,0),(2020202,2090302),(23,0),(5,0),(3030303,3090303),(71,0),(29,0),(2020202,2090302),(5,0),(2020202,2090302)]),(3,[]),(469862969,[(5,0),(7070903,3070403),(2020202,2070402),(23,0),(2020202,2070402),(5,0),(2020202,2070402),(13,0),(2020202,2070402),(19,0),(5,0),(4030304,4070403),(59,0),(5080703,3070403),(2020202,2070402),(5,0),(67,0),(71,0),(2020202,2070402),(4040403,3070403),(5,0),(3080808,8070408),(43,0),(4030304,4070403),(2020202,2070402),(5,0),(23,0),(73,0),(19,0),(5030305,5070403),(5,0),(4040403,3070403),(2020202,2070402),(13,0),(53,0),(5,0),(2020202,2070402),(5080703,3070403),(2020202,2070402),(3040404,4070404),(5,0),(7030307,7070403),(2020202,2070402),(4040403,3070403),(2020202,2070402),(5,0),(13,0),(19,0),(2020202,2070402),(23,0)]),(65,[]),(3,[]),(85701815,[(2020202,2071102),(41,0),(19,0),(4050403,3071103),(5,0),(3040504,4071104),(23,0),(43,0),(13,0),(5,0),(2020202,2071102),(3070407,7070507),(2020202,2070502),(5030304,4071103),(5,0),(4070403,3071103),(2020202,2070502),(3040904,4070504),(2020202,2071102),(5,0),(2020202,2071102),(13,0),(2020202,2070502),(3050409,5071107),(5,0),(5030304,4071103),(2020202,2070502),(4050403,3070503),(29,0),(5,0),(79,0),(4030307,7070503),(2020202,2070502),(5040703,3071103),(5,0),(3080405,5071105),(2020202,2070502),(5030304,4070503),(17,0),(5,0),(19,0),(53,0),(41,0),(37,0)]),(1217248849,[(3030303,3070303),(2020202,2070302),(19,0),(71,0),(37,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(5050508,8070305),(13,0),(61,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(4040404,4070304),(17,0),(3030303,3070303),(2020202,2070302),(3030303,3070303),(2020202,2070302),(7051319,16070313),(19,0),(13,0),(2020202,2070302),(31,0),(2020202,2070302),(29,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303),(2020202,2070302),(17,0),(2020202,2070302),(3030303,3070303),(13,0),(59,0),(2020202,2070302),(53,0),(47,0),(19,0),(37,0),(3030303,3070303)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1044904195,[(2020202,2130302),(3030303,3130303),(97,0),(53,0),(5,0),(3030303,3130303),(13,0),(3030303,3130303),(2020202,2190302),(5,0),(2020202,2130302),(17,0),(29,0),(31,0),(5,0),(19,0),(2020202,2190302),(23,0),(2020202,2130302),(5,0),(43,0),(4110411,7190316),(2020202,2190302),(3030303,3130303),(5,0),(3030303,3130303),(59,0),(5040704,4130304),(17,0),(5,0),(107,0),(3030303,3130303)]),(3,[]),(503710463,[(17,0),(5,0),(3040904,4070704),(2020202,2070502),(4030305,5070503),(2020202,2070702),(5,0),(13,0),(79,0),(37,0),(31,0),(5,0),(4070403,3070703),(2020202,2070502),(3040704,4070504),(2020202,2070702),(5,0),(17,0),(19,0),(101,0),(13,0),(5,0),(7030304,4070703),(2020202,2070502),(4090403,3070503),(2020202,2070702),(5,0),(2020202,2070702),(4030305,5070503)]),(7,[]),(3,[]),(115,[]),(377025559,[(67,0),(137,0),(97,0),(17,0),(19,0),(3030303,3090303),(23,0),(4050407,8090307),(29,0),(13,0),(2020202,2090302),(3030303,3090303),(2020202,2090302),(61,0),(37,0),(3030303,3090303),(2020202,2090302),(3030303,3090303),(2020202,2090302),(4080407,7090307),(17,0),(3030303,3090303),(13,0),(19,0),(2020202,2090302),(31,0)]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_145 : safe 57406505 56770560 1 145 48 :=
  scan_sound 57406505 56770560 1 145 [(5,[]),(3,[]),(366962249,[(73,0),(4040403,3070403),(2020202,2070402),(3090505,5070405),(19,0),(71,0),(13,0),(31,0),(29,0),(3040404,4070404),(37,0),(41,0),(2020202,2070402),(61,0),(17,0),(3050705,5070405),(2020202,2070402),(23,0),(2020202,2070402),(13,0),(2020202,2070402),(3040404,4070404),(59,0)]),(95,[]),(3,[]),(5,[]),(553939297,[(2020202,2070302),(5,0),(2020202,2070302),(3030303,3070303),(17,0),(29,0),(5,0),(37,0),(13,0),(3030303,3070303),(2020202,2070302),(5,0),(89,0),(101,0),(73,0),(19,0),(5,0),(31,0),(2020202,2070302),(3030303,3070303)]),(3,[]),(7,[]),(1570325599,[(13,0),(4050405,5070305),(5,0),(3030303,3070303),(31,0),(3030303,3070303),(19,0),(5,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(29,0),(5,0),(13,0),(2020202,2070302),(3030303,3070303),(107,0),(5,0),(2020202,2070302)]),(3,[]),(568905275,[(5040503,3090703),(2020202,2090502),(3050405,5090505),(19,0),(5,0),(29,0),(83,0),(2020202,2090502),(53,0),(5,0),(4030305,5090703),(13,0),(23,0),(41,0),(5,0),(2020202,2090702),(37,0),(2020202,2090502)]),(13,[]),(3,[]),(1790382353,[(5,0),(3040404,4070404),(13,0),(5030307,5070403),(2020202,2070402),(5,0),(41,0),(89,0),(139,0),(4030304,4070403),(5,0),(31,0),(2020202,2070402),(3040404,4070404),(2020202,2070402),(5,0),(17,0)]),(5,[]),(3,[]),(126585359,[(5040503,3071703),(2020202,2073102),(3050405,5071705),(19,0),(31,0),(2020202,2071902),(4050403,3071303),(13,0),(41,0),(23,0),(4030305,5071303),(2020202,2071302),(5041103,3072303),(2020202,2071702),(3050411,7071705)]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(207800771,[(19,0),(5040703,3070503),(2020202,2070802),(5,0),(97,0),(157,0),(2020202,2070502),(4080403,3070803),(5,0),(3041604,4070804),(17,0),(13,0),(2020202,2070802),(5,0)]),(1405418173,[(5,0),(2020202,2070302),(47,0),(2020202,2070302),(31,0),(5,0),(3030303,3070303),(2020202,2070302),(29,0),(2020202,2070302),(5,0),(13,0),(3030303,3070303),(17,0)]),(3,[]),(2138010713,[(71,0),(4030304,4130403),(5,0),(31,0),(2020202,2370402),(109,0),(59,0),(5,0),(19,0),(4040403,3190403),(2020202,2190402),(3050807,5130407),(5,0),(23,0)]),(1119187099,[(17,0),(13,0),(3030303,3070303),(2020202,2070302),(4070407,7070307),(107,0),(137,0),(113,0),(61,0),(2020202,2070302),(23,0),(2020202,2070302),(3030303,3070303)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(703397743,[(47,0),(5,0),(2020202,2090302),(13,0),(2020202,2090302),(29,0),(5,0),(3030303,3090303),(193,0),(37,0),(17,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(622777891,[(41,0),(5,0),(101,0),(29,0),(3030303,3090303),(137,0),(5,0),(17,0),(4070405,5090305),(167,0)]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(2218358099,[(17,0),(3040704,4090804),(2020202,2090802),(19,0),(109,0),(13041103,3090803),(13,0),(89,0),(2020202,2090802)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_241 : safe 57406505 56770560 1 241 15 :=
  scan_sound 57406505 56770560 1 241 [(1001406541,[(29,0),(3030303,3070303),(31,0),(5,0),(41,0),(4040404,4070304),(2020202,2070302),(17,0),(5,0)]),(3,[]),(5,[]),(13,[]),(3,[]),(1256264423,[(67,0),(5,0),(8030304,4190703),(2020202,2130502),(4080403,3190503),(79,0),(5,0),(2020202,2190702)]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(2330901851,[(2020202,2070502),(5,0),(2020202,2070502),(43,0),(47,0),(5040903,3070503),(5,0),(13,0)]),(5,[]),(3,[]),(2169760049,[(3050707,7070409),(2020202,2070402),(4030304,4070403),(2020202,2070402),(61,0),(23,0),(13,0)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_49 : safe 57406505 56770560 2 49 48 :=
  scan_sound 57406505 56770560 2 49 [(7,[]),(3,[]),(18737424037,[]),(5,[]),(3,[]),(31850576005,[]),(65,[]),(3,[]),(5,[]),(16625714773,[]),(3,[]),(23822381197,[]),(57754293229,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(59845319245,[]),(7,[]),(3,[]),(5,[]),(74719389373,[]),(3,[]),(4874666821,[]),(38763407821,[]),(3,[]),(65,[]),(123700571893,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(179096814973,[]),(3,[]),(154336735957,[]),(7,[]),(3,[]),(195909534061,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_145 : safe 57406505 56770560 2 145 48 :=
  scan_sound 57406505 56770560 2 145 [(5,[]),(3,[]),(115606068709,[]),(203628665005,[]),(3,[]),(5,[]),(175577730709,[]),(3,[]),(7,[]),(95,[]),(3,[]),(163106653261,[]),(13,[]),(3,[]),(186393873013,[]),(5,[]),(3,[]),(337756931893,[]),(214442259877,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(253477125373,[]),(3,[]),(95,[]),(355767838093,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(506978811709,[]),(3,[]),(477346453909,[]),(329283805765,[]),(3,[]),(115149531565,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_241 : safe 57406505 56770560 2 241 15 :=
  scan_sound 57406505 56770560 2 241 [(594490995997,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(298298527357,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_49 : safe 57406505 56770560 3 49 48 :=
  scan_sound 57406505 56770560 3 49 [(7,[]),(3,[]),(759352572593,[]),(5,[]),(3,[]),(15016910399,[]),(1363243956985,[]),(3,[]),(5,[]),(2862079697287,[]),(3,[]),(357697726091,[]),(65,[]),(3,[]),(7,[]),(1117688800339,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7925960346389,[]),(7,[]),(3,[]),(5,[]),(5014425203677,[]),(3,[]),(11273959201121,[]),(65,[]),(3,[]),(12241129018607,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(18165526641667,[]),(3,[]),(9520582651847,[]),(7,[]),(3,[]),(115,[]),(25676925159439,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_145 : safe 57406505 56770560 3 145 48 :=
  scan_sound 57406505 56770560 3 145 [(5,[]),(3,[]),(5211876344849,[]),(1235,[]),(3,[]),(5,[]),(5083133524057,[]),(3,[]),(7,[]),(39115211648743,[]),(3,[]),(21148089425387,[]),(13,[]),(3,[]),(57851623031273,[]),(5,[]),(3,[]),(3931282406519,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(8777503505987,[]),(44016224063293,[]),(3,[]),(75455487261377,[]),(68560217324299,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(86713343226775,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(90146810623843,[]),(3,[]),(95,[]),(1495,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_241 : safe 57406505 56770560 3 241 15 :=
  scan_sound 57406505 56770560 3 241 [(108745583032045,[]),(3,[]),(5,[]),(13,[]),(3,[]),(171604933505279,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(58819119588683,[]),(5,[]),(3,[]),(83654708344649,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_49 : safe 57406505 56770560 4 49 43 :=
  scan_sound 57406505 56770560 4 49 [(7,[]),(3,[]),(55995719424013,[]),(5,[]),(3,[]),(82953223790029,[]),(129345035826541,[]),(3,[]),(5,[]),(28773722183533,[]),(3,[]),(280192171732381,[]),(259360892634205,[]),(3,[]),(7,[]),(352656941315773,[]),(3,[]),(127386533488045,[]),(5,[]),(3,[]),(200866825283869,[]),(7,[]),(3,[]),(5,[]),(558419418338557,[]),(3,[]),(185771805450061,[]),(728016372709405,[]),(3,[]),(883822415498893,[]),(1389271447241389,[]),(3,[]),(58243800313789,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(186307014623869,[]),(3,[]),(2152372701161581,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_5_49 : safe 57406505 56770560 5 49 9 :=
  scan_sound 57406505 56770560 5 49 [(7,[]),(3,[]),(3469580940649337,[]),(5,[]),(3,[]),(33488866394519,[]),(65,[]),(3,[]),(5,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 57406505 56770560 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=111) (join z_1_1_1_1_1_1_49 (join z_1_1_1_1_1_1_145 z_1_1_1_1_1_1_241)) (by decide)
  · exact block (n:=111) (join z_1_1_1_1_1_2_49 (join z_1_1_1_1_1_2_145 z_1_1_1_1_1_2_241)) (by decide)
  · exact block (n:=111) (join z_1_1_1_1_1_3_49 (join z_1_1_1_1_1_3_145 z_1_1_1_1_1_3_241)) (by decide)
  · exact block (n:=43) z_1_1_1_1_1_4_49 (by decide)
  · exact block (n:=9) z_1_1_1_1_1_5_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_49 : safe 2698105735 2669399040 1 49 48 :=
  scan_sound 2698105735 2669399040 1 49 [(7,[]),(3,[]),(16443539239,[]),(5,[]),(3,[]),(23295294217,[]),(305,[]),(3,[]),(5,[]),(34155590897,[]),(3,[]),(16741298389,[]),(22499041403,[]),(3,[]),(7,[]),(6179517437,[]),(3,[]),(31456481857,[]),(5,[]),(3,[]),(4825338187,[]),(7,[]),(3,[]),(5,[]),(51650967539,[(5,0)]),(3,[]),(20141562391,[]),(65,[]),(3,[]),(43979741689,[]),(21131864447,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(28797578093,[]),(3,[]),(42328942129,[]),(7,[]),(3,[]),(115,[]),(13191071897,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_145 : safe 2698105735 2669399040 1 145 48 :=
  scan_sound 2698105735 2669399040 1 145 [(5,[]),(3,[]),(29325423367,[]),(95,[]),(3,[]),(5,[]),(73588374383,[]),(3,[]),(7,[]),(52609774289,[]),(3,[]),(49469891509,[]),(13,[]),(3,[]),(49031781055,[]),(5,[]),(3,[]),(79975803937,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(64586610349,[]),(44310375635,[]),(3,[]),(23497226743,[]),(70918565717,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(17515316417,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(78608185421,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(105869938717,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_241 : safe 2698105735 2669399040 1 241 20 :=
  scan_sound 2698105735 2669399040 1 241 [(30221593667,[]),(3,[]),(5,[]),(13,[]),(3,[]),(91338973897,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(113260478101,[]),(5,[]),(3,[]),(25531767967,[]),(49838771645,[]),(3,[]),(5,[]),(72515919239,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_49 : safe 2698105735 2669399040 2 49 48 :=
  scan_sound 2698105735 2669399040 2 49 [(7,[]),(3,[]),(635405616491,[]),(5,[]),(3,[]),(1450050441611,[]),(3965,[]),(3,[]),(5,[]),(838892324027,[]),(3,[]),(1775747087363,[]),(2595066460835,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(1714876160579,[]),(7,[]),(3,[]),(5,[]),(1367391382739,[]),(3,[]),(3142319958731,[]),(4577294064323,[]),(3,[]),(65,[]),(2548269948443,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8522974709267,[]),(3,[]),(4946328302651,[]),(7,[]),(3,[]),(9293593708835,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_145 : safe 2698105735 2669399040 2 145 48 :=
  scan_sound 2698105735 2669399040 2 145 [(5,[]),(3,[]),(8602150692395,[]),(11915846313443,[]),(3,[]),(5,[]),(7161507396731,[]),(3,[]),(7,[]),(95,[]),(3,[]),(5824010623043,[]),(13,[]),(3,[]),(8729076325019,[]),(5,[]),(3,[]),(13338971496923,[]),(17045863300715,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(11724036535955,[]),(3,[]),(95,[]),(3412481491715,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(12596423009363,[]),(3,[]),(598332052859,[]),(4727910117323,[]),(3,[]),(18376685027555,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_241 : safe 2698105735 2669399040 2 241 20 :=
  scan_sound 2698105735 2669399040 2 241 [(19980973748339,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(12030369085715,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(17388901418099,[]),(3,[]),(5,[]),(95,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_49 : safe 2698105735 2669399040 3 49 48 :=
  scan_sound 2698105735 2669399040 3 49 [(7,[]),(3,[]),(18113959312159,[]),(5,[]),(3,[]),(80969298095857,[]),(305,[]),(3,[]),(5,[]),(63681990796841,[]),(3,[]),(19599021894757,[]),(65,[]),(3,[]),(7,[]),(256214821671197,[]),(3,[]),(65,[]),(5,[]),(3,[]),(147060193047547,[]),(7,[]),(3,[]),(5,[]),(150885178674611,[]),(3,[]),(233326914906991,[]),(65,[]),(3,[]),(458841932777281,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(914069383370861,[]),(3,[]),(333087497579497,[]),(7,[]),(3,[]),(115,[]),(622650145570337,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_145 : safe 2698105735 2669399040 3 145 11 :=
  scan_sound 2698105735 2669399040 3 145 [(5,[]),(3,[]),(1410155453202367,[]),(1235,[]),(3,[]),(5,[]),(448726424368631,[]),(3,[]),(7,[]),(813907300218569,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_4_49 : safe 2698105735 2669399040 4 49 11 :=
  scan_sound 2698105735 2669399040 4 49 [(7,[]),(3,[]),(3801134036573315,[]),(5,[]),(3,[]),(4121287883766467,[]),(305,[]),(3,[]),(5,[]),(1854920678566691,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 2698105735 2669399040 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=116) (join z_1_1_1_1_2_1_49 (join z_1_1_1_1_2_1_145 z_1_1_1_1_2_1_241)) (by decide)
  · exact block (n:=116) (join z_1_1_1_1_2_2_49 (join z_1_1_1_1_2_2_145 z_1_1_1_1_2_2_241)) (by decide)
  · exact block (n:=59) (join z_1_1_1_1_2_3_49 z_1_1_1_1_2_3_145) (by decide)
  · exact block (n:=11) z_1_1_1_1_2_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 1221415 1182720 [47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 275626499891 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 21369809541181 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_49 : safe 2468479715 2442424320 1 49 48 :=
  scan_sound 2468479715 2442424320 1 49 [(7,[]),(3,[]),(3392807675,[]),(5,[]),(3,[]),(14125619573,[]),(25738470979,[]),(3,[]),(5,[]),(11622406717,[]),(3,[]),(4142595281,[]),(34275011647,[]),(3,[]),(7,[]),(2882155993,[]),(3,[]),(35960227661,[]),(5,[]),(3,[]),(41143133903,[]),(7,[]),(3,[]),(5,[]),(43390123351,[]),(3,[]),(10340960555,[]),(65,[]),(3,[]),(23128230821,[]),(7959683443,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(43640989321,[]),(3,[]),(634342013,[]),(7,[]),(3,[]),(115,[]),(6417480133,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_145 : safe 2468479715 2442424320 1 145 48 :=
  scan_sound 2468479715 2442424320 1 145 [(5,[]),(3,[]),(50835588443,[]),(95,[]),(3,[]),(5,[]),(55171146403,[]),(3,[]),(7,[]),(32947601053,[]),(3,[]),(72173244977,[]),(13,[]),(3,[]),(60352207283,[]),(5,[]),(3,[]),(17754965933,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(56843565257,[]),(19605492919,[]),(3,[]),(94196037515,[]),(44935981393,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(68457600973,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(73430699497,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(9128158073,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_241 : safe 2468479715 2442424320 1 241 22 :=
  scan_sound 2468479715 2442424320 1 241 [(23532637543,[]),(3,[]),(5,[]),(13,[]),(3,[]),(89379331637,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(72396271505,[]),(5,[]),(3,[]),(85686628883,[]),(32535823513,[]),(3,[]),(5,[]),(96402779611,[]),(3,[]),(235,[]),(122363068501,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_49 : safe 2468479715 2442424320 2 49 48 :=
  scan_sound 2468479715 2442424320 2 49 [(7,[]),(3,[]),(1395342687343,[]),(5,[]),(3,[]),(898529964559,[]),(65,[]),(3,[]),(5,[]),(1385297818495,[]),(3,[]),(2435244834343,[]),(969784088647,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(3113186630503,[]),(7,[]),(3,[]),(5,[]),(2076341807287,[]),(3,[]),(1723796193871,[]),(108394285543,[]),(3,[]),(65,[]),(1176102575455,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1701028685047,[]),(3,[]),(7555463624959,[]),(7,[]),(3,[]),(3320628756679,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_145 : safe 2468479715 2442424320 2 145 48 :=
  scan_sound 2468479715 2442424320 2 145 [(5,[]),(3,[]),(9931061428783,[]),(10334267504263,[]),(3,[]),(5,[]),(10731782044735,[]),(3,[]),(7,[]),(95,[]),(3,[]),(129231300967,[]),(13,[]),(3,[]),(2810215444447,[]),(5,[]),(3,[]),(2719756408351,[]),(7550205757807,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(16278429404023,[]),(3,[]),(95,[]),(4852638072103,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(22813781598775,[]),(3,[]),(22477404024127,[]),(19164925050703,[]),(3,[]),(2599655270791,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_241 : safe 2468479715 2442424320 2 241 22 :=
  scan_sound 2468479715 2442424320 2 241 [(2643398697943,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(3768437284855,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(11776021069783,[]),(3,[]),(5,[]),(95,[]),(3,[]),(37260677217511,[]),(33264784436047,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_49 : safe 2468479715 2442424320 3 49 48 :=
  scan_sound 2468479715 2442424320 3 49 [(7,[]),(3,[]),(46230175000211,[]),(5,[]),(3,[]),(53998246362173,[]),(23204257790827,[]),(3,[]),(5,[]),(38395624135189,[]),(3,[]),(147724849505057,[]),(65,[]),(3,[]),(7,[]),(23849896292473,[]),(3,[]),(65,[]),(5,[]),(3,[]),(91260219539903,[]),(7,[]),(3,[]),(5,[]),(168563836768279,[]),(3,[]),(485307172567715,[]),(65,[]),(3,[]),(480763473795149,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(785239000608649,[]),(3,[]),(1013675409695957,[]),(7,[]),(3,[]),(115,[]),(907303025803693,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_145 : safe 2468479715 2442424320 3 145 12 :=
  scan_sound 2468479715 2442424320 3 145 [(5,[]),(3,[]),(661262112305843,[]),(1235,[]),(3,[]),(5,[]),(51070366114699,[]),(3,[]),(7,[]),(1581635541037621,[]),(3,[]),(1982048201750849,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_4_49 : safe 2468479715 2442424320 4 49 12 :=
  scan_sound 2468479715 2442424320 4 49 [(7,[]),(3,[]),(1102406677259431,[]),(5,[]),(3,[]),(5460134170420711,[]),(1100427210452167,[]),(3,[]),(5,[]),(9600248693666503,[]),(3,[]),(6491968103968087,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 2468479715 2442424320 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=118) (join z_1_1_1_2_1_1_49 (join z_1_1_1_2_1_1_145 z_1_1_1_2_1_1_241)) (by decide)
  · exact block (n:=118) (join z_1_1_1_2_1_2_49 (join z_1_1_1_2_1_2_145 z_1_1_1_2_1_2_241)) (by decide)
  · exact block (n:=60) (join z_1_1_1_2_1_3_49 z_1_1_1_2_1_3_145) (by decide)
  · exact block (n:=12) z_1_1_1_2_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 52520845 50883840 [47] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 15020809913 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 43840025903129 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_3_1_1_49 : safe 106144627745 105025536000 1 49 48 :=
  scan_sound 106144627745 105025536000 1 49 [(7,[]),(3,[]),(332080926833,[]),(5,[]),(3,[]),(808840895711,[]),(143904001609,[]),(3,[]),(5,[]),(1190050689847,[]),(3,[]),(807041432819,[]),(754430142013,[]),(3,[]),(7,[]),(497716075531,[]),(3,[]),(286455308903,[]),(5,[]),(3,[]),(422911925741,[]),(7,[]),(3,[]),(5,[]),(818095920517,[]),(3,[]),(831865723649,[]),(65,[]),(3,[]),(1659188554607,[]),(538020812761,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1735965468187,[]),(3,[]),(539383129079,[]),(7,[]),(3,[]),(115,[]),(1313484899791,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_3_1_1_145 : safe 106144627745 105025536000 1 145 48 :=
  scan_sound 106144627745 105025536000 1 145 [(5,[]),(3,[]),(2138842253201,[]),(95,[]),(3,[]),(5,[]),(1254674551657,[]),(3,[]),(7,[]),(1386582593623,[]),(3,[]),(2582987369747,[]),(13,[]),(3,[]),(2334590812313,[]),(5,[]),(3,[]),(3737724490631,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3807742622939,[]),(2304021392293,[]),(3,[]),(956841834017,[]),(387581723251,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2492331152359,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1675878370363,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(94207046891,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_3_1_1_241 : safe 106144627745 105025536000 1 241 22 :=
  scan_sound 106144627745 105025536000 1 241 [(3388002225589,[]),(3,[]),(5,[]),(13,[]),(3,[]),(4825643469599,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(2809405551923,[]),(5,[]),(3,[]),(280477153721,[]),(4147067398219,[]),(3,[]),(5,[]),(5478003441937,[]),(3,[]),(235,[]),(3969735557503,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_3_1_2_49 : safe 106144627745 105025536000 2 49 48 :=
  scan_sound 106144627745 105025536000 2 49 [(7,[]),(3,[]),(30950355488461,[]),(5,[]),(3,[]),(53552523251629,[]),(65,[]),(3,[]),(5,[]),(17130654137341,[]),(3,[]),(102899707084789,[]),(107603673079381,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(123682114975669,[]),(7,[]),(3,[]),(5,[]),(3320311396261,[]),(3,[]),(175981745418349,[]),(122501893899061,[]),(3,[]),(65,[]),(207985945020829,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(273169044884581,[]),(3,[]),(241644946525309,[]),(7,[]),(3,[]),(184401896536021,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_3_1_2_145 : safe 106144627745 105025536000 2 145 46 :=
  scan_sound 106144627745 105025536000 2 145 [(5,[]),(3,[]),(392428243009549,[]),(216422197020949,[]),(3,[]),(5,[]),(349252684285501,[]),(3,[]),(7,[]),(95,[]),(3,[]),(41534136725941,[]),(13,[]),(3,[]),(259001245597981,[]),(5,[]),(3,[]),(83072962765789,[]),(556739751400909,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(600406794108901,[]),(3,[]),(95,[]),(245770040597749,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(381402709791781,[]),(3,[]),(34687463205181,[]),(675074325415789,[]),(3,[]),(757392654737941,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_3_1_3_49 : safe 106144627745 105025536000 3 49 16 :=
  scan_sound 106144627745 105025536000 3 49 [(7,[]),(3,[]),(3044485575284537,[]),(5,[]),(3,[]),(577281403115831,[]),(546700387144129,[]),(3,[]),(5,[]),(224969258757823,[]),(3,[]),(4226476906559459,[]),(65,[]),(3,[]),(7,[]),(8635470047091691,[])] (by decide)

private lemma row_1_1_1_3_1 : certified 106144627745 105025536000 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=118) (join z_1_1_1_3_1_1_49 (join z_1_1_1_3_1_1_145 z_1_1_1_3_1_1_241)) (by decide)
  · exact block (n:=94) (join z_1_1_1_3_1_2_49 z_1_1_1_3_1_2_145) (by decide)
  · exact block (n:=16) z_1_1_1_3_1_3_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [47] := branch (takeCase row_1_1_1_3_1 (takeCase (fun _ _ _ _ => wide 431791364267 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [47] := branch (takeCase (fun _ _ _ _ => wide 858083974831 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 20191368573569 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [47] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_49 : safe 1320349615 1308088320 1 49 48 :=
  scan_sound 1320349615 1308088320 1 49 [(7,[]),(3,[]),(13408418239,[(0,0)]),(5,[]),(3,[]),(8985253873,[]),(10826484839,[]),(3,[]),(5,[]),(4866689561,[]),(3,[]),(2116353949,[]),(6151075379,[]),(3,[]),(7,[]),(395,[]),(3,[]),(2869453801,[]),(5,[]),(3,[]),(5868330883,[]),(7,[]),(3,[]),(5,[]),(14500506731,[]),(3,[]),(26214488623,[(5,0)]),(65,[]),(3,[]),(11790775393,[]),(9159867863,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4479129077,[]),(3,[]),(32972520793,[(5,0)]),(7,[]),(3,[]),(115,[]),(8142810113,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_145 : safe 1320349615 1308088320 1 145 48 :=
  scan_sound 1320349615 1308088320 1 145 [(5,[]),(3,[]),(25365244063,[]),(95,[]),(3,[]),(5,[]),(14157937991,[]),(3,[]),(7,[]),(23006872313,[]),(3,[]),(3794793853,[]),(13,[]),(3,[]),(26419382551,[]),(5,[]),(3,[]),(2523154633,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(48387425077,[]),(38728027211,[]),(3,[]),(43312137487,[]),(40026653213,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(53997828713,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(41931978197,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(60737281573,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_241 : safe 1320349615 1308088320 1 241 41 :=
  scan_sound 1320349615 1308088320 1 241 [(33971600699,[]),(3,[]),(5,[]),(13,[]),(3,[]),(28703266225,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(5656466269,[]),(5,[]),(3,[]),(25224566263,[]),(56870808773,[]),(3,[]),(5,[]),(51264173855,[]),(3,[]),(235,[]),(53009797457,[]),(3,[]),(7,[]),(17,[]),(3,[]),(54590011375,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(67013623625,[]),(3,[]),(65,[]),(14037379043,[]),(3,[]),(26143902055,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_49 : safe 1320349615 1308088320 2 49 48 :=
  scan_sound 1320349615 1308088320 2 49 [(7,[]),(3,[]),(395784343715,[]),(5,[]),(3,[]),(757557600707,[]),(65,[]),(3,[]),(5,[]),(653199182963,[]),(3,[]),(830297415419,[]),(250896757403,[]),(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(970676288315,[]),(7,[]),(3,[]),(5,[]),(23390308427,[]),(3,[]),(2221375384835,[]),(1943243515835,[]),(3,[]),(65,[]),(1636677735635,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(3121300858763,[]),(3,[]),(1246682127347,[]),(7,[]),(3,[]),(3794448646427,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_145 : safe 1320349615 1308088320 2 145 48 :=
  scan_sound 1320349615 1308088320 2 145 [(5,[]),(3,[]),(4341281682275,[]),(569261349851,[]),(3,[]),(5,[]),(401551648307,[]),(3,[]),(7,[]),(95,[]),(3,[]),(1100129700155,[]),(13,[]),(3,[]),(3227891643731,[]),(5,[]),(3,[]),(6724418221715,[]),(6338163610019,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(8025375372299,[]),(3,[]),(95,[]),(848054030843,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(8709431858123,[]),(3,[]),(6750040120115,[]),(2950309248515,[]),(3,[]),(9903241562843,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_241 : safe 1320349615 1308088320 2 241 41 :=
  scan_sound 1320349615 1308088320 2 241 [(15005856041195,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(11689073976971,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(7117111014635,[]),(3,[]),(5,[]),(95,[]),(3,[]),(14437579142843,[]),(13634371535363,[]),(3,[]),(7,[]),(17,[]),(3,[]),(16122078417539,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(16344335922683,[]),(3,[]),(10824350738291,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_49 : safe 1320349615 1308088320 3 49 48 :=
  scan_sound 1320349615 1308088320 3 49 [(7,[]),(3,[]),(19334186258551,[]),(5,[]),(3,[]),(12312373183513,[]),(16639126935407,[]),(3,[]),(5,[]),(22054688366609,[]),(3,[]),(70653905994157,[]),(65,[]),(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(155151689203123,[]),(7,[]),(3,[]),(5,[]),(225543173042219,[]),(3,[]),(232126737507655,[]),(65,[]),(3,[]),(121046470885609,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(529639699106549,[]),(3,[]),(27486668712913,[]),(7,[]),(3,[]),(115,[]),(104330272635593,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_145 : safe 1320349615 1308088320 3 145 23 :=
  scan_sound 1320349615 1308088320 3 145 [(5,[]),(3,[]),(392189814525463,[]),(1235,[]),(3,[]),(5,[]),(237828018086159,[]),(3,[]),(7,[]),(582856365488561,[]),(3,[]),(2076002124109,[]),(13,[]),(3,[]),(513584216387071,[]),(5,[]),(3,[]),(224269025772193,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_4_49 : safe 1320349615 1308088320 4 49 16 :=
  scan_sound 1320349615 1308088320 4 49 [(7,[]),(3,[]),(1064105248607099,[]),(5,[]),(3,[]),(912039800468411,[]),(817500307170587,[]),(3,[]),(5,[]),(4966751008029467,[]),(3,[]),(3018725456901227,[]),(1081449715755947,[]),(3,[]),(7,[]),(395,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1320349615 1308088320 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=137) (join z_1_1_2_1_1_1_49 (join z_1_1_2_1_1_1_145 z_1_1_2_1_1_1_241)) (by decide)
  · exact block (n:=137) (join z_1_1_2_1_1_2_49 (join z_1_1_2_1_1_2_145 z_1_1_2_1_1_2_241)) (by decide)
  · exact block (n:=71) (join z_1_1_2_1_1_3_49 z_1_1_2_1_1_3_145) (by decide)
  · exact block (n:=16) z_1_1_2_1_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_49 : safe 62056431905 61507402880 1 49 48 :=
  scan_sound 62056431905 61507402880 1 49 [(7,[]),(3,[]),(604567817585,[]),(5,[]),(3,[]),(625652214239,[]),(305,[]),(3,[]),(5,[]),(143346175543,[]),(3,[]),(557332400627,[]),(222561551677,[]),(3,[]),(7,[]),(395,[]),(3,[]),(402056075111,[]),(5,[]),(3,[]),(750630094829,[]),(7,[]),(3,[]),(5,[]),(953014061445,[]),(3,[]),(1175916162305,[]),(65,[]),(3,[]),(448456197743,[]),(92626174169,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1432854642459,[]),(3,[]),(130783968503,[]),(7,[]),(3,[]),(115,[]),(1617842473679,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_145 : safe 62056431905 61507402880 1 145 48 :=
  scan_sound 62056431905 61507402880 1 145 [(5,[]),(3,[]),(1037843286929,[]),(95,[]),(3,[]),(5,[]),(1824124246633,[]),(3,[]),(7,[]),(451965058903,[]),(3,[]),(769080815123,[]),(13,[]),(3,[]),(513727945625,[]),(5,[]),(3,[]),(1406130343559,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1340200244699,[]),(520915741861,[]),(3,[]),(2073438578465,[]),(1837231364979,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2501849162983,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(2404731749691,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1031509245419,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_241 : safe 62056431905 61507402880 1 241 48 :=
  scan_sound 62056431905 61507402880 1 241 [(1260301221301,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1009835636255,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(2053212282419,[]),(5,[]),(3,[]),(141340572089,[]),(2773359026507,[]),(3,[]),(5,[]),(1988520336401,[]),(3,[]),(235,[]),(3308999810175,[]),(3,[]),(7,[]),(17,[]),(3,[]),(249671134529,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1046657040903,[]),(3,[]),(65,[]),(819629759885,[]),(3,[]),(2553769314377,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2376331440911,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_337 : safe 62056431905 61507402880 1 337 1 :=
  scan_sound 62056431905 61507402880 1 337 [(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_2_49 : safe 62056431905 61507402880 2 49 48 :=
  scan_sound 62056431905 61507402880 2 49 [(7,[]),(3,[]),(13532126713421,[]),(5,[]),(3,[]),(28519389759533,[]),(3965,[]),(3,[]),(5,[]),(55204023756925,[]),(3,[]),(35306515114229,[]),(8567912511061,[]),(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(57216262136373,[]),(7,[]),(3,[]),(5,[]),(43615783502629,[]),(3,[]),(106381205509741,[]),(106464817410613,[]),(3,[]),(65,[]),(65473617996445,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(33955619745637,[]),(3,[]),(193426098368381,[]),(7,[]),(3,[]),(17794388709973,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_2_145 : safe 62056431905 61507402880 2 145 48 :=
  scan_sound 62056431905 61507402880 2 145 [(5,[]),(3,[]),(136822381152013,[]),(233013808679317,[]),(3,[]),(5,[]),(110029870980541,[]),(3,[]),(7,[]),(95,[]),(3,[]),(142662886652085,[]),(13,[]),(3,[]),(247535281560221,[]),(5,[]),(3,[]),(271731823752285,[]),(93394653682381,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(277908060005605,[]),(3,[]),(95,[]),(178223810430709,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(287479890698149,[]),(3,[]),(269237950349117,[]),(291695678749549,[]),(3,[]),(84961180362517,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_2_241 : safe 62056431905 61507402880 2 241 15 :=
  scan_sound 62056431905 61507402880 2 241 [(29016561447301,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(507858476631013,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_3_49 : safe 62056431905 61507402880 3 49 20 :=
  scan_sound 62056431905 61507402880 3 49 [(7,[]),(3,[]),(413033360700473,[]),(5,[]),(3,[]),(1891990933302839,[]),(305,[]),(3,[]),(5,[]),(1796995984704447,[]),(3,[]),(2053073810890979,[]),(65,[]),(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[])] (by decide)

private lemma row_1_1_2_1_2 : certified 62056431905 61507402880 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=145) (join (join z_1_1_2_1_2_1_49 z_1_1_2_1_2_1_145) (join z_1_1_2_1_2_1_241 z_1_1_2_1_2_1_337)) (by decide)
  · exact block (n:=111) (join z_1_1_2_1_2_2_49 (join z_1_1_2_1_2_2_145 z_1_1_2_1_2_2_241)) (by decide)
  · exact block (n:=20) z_1_1_2_1_2_3_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 28092545 27251840 [47] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23002935314629 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [47] := branch (takeCase (fun _ _ _ _ => wide 1536045857 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 390418112527 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [47] := branch (takeCase (fun _ _ _ _ => wide 210383099363 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1067286399629 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [47] := branch (takeCase (fun _ _ _ _ => wide 15987647255849 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_49 : safe 30368041145 30088396800 1 49 48 :=
  scan_sound 30368041145 30088396800 1 49 [(7,[]),(3,[]),(265,[]),(5,[]),(3,[]),(269444859191,[]),(30163077169,[]),(3,[]),(5,[]),(167215773007,[]),(3,[]),(248314624619,[]),(164023558213,[]),(3,[]),(7,[]),(24509247811,[]),(3,[]),(133241355263,[]),(5,[]),(3,[]),(190791336821,[]),(7,[]),(3,[]),(5,[]),(52344940237,[]),(3,[]),(469483675049,[]),(65,[]),(3,[]),(310543581767,[]),(355084875841,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(26617902547,[]),(3,[]),(306568930319,[]),(7,[]),(3,[]),(115,[]),(386246568871,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_145 : safe 30368041145 30088396800 1 145 48 :=
  scan_sound 30368041145 30088396800 1 145 [(5,[]),(3,[]),(636167940281,[]),(95,[]),(3,[]),(5,[]),(771250203217,[]),(3,[]),(7,[]),(36244778863,[]),(3,[]),(608029097867,[]),(13,[]),(3,[]),(697137962753,[]),(5,[]),(3,[]),(34349754911,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(406863084179,[]),(798940692973,[]),(3,[]),(16365553097,[]),(967720164331,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1013073668479,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(447784345843,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1081715809571,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_241 : safe 30368041145 30088396800 1 241 42 :=
  scan_sound 30368041145 30088396800 1 241 [(208390413949,[]),(3,[]),(5,[]),(13,[]),(3,[]),(88365354359,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(1185637440683,[]),(5,[]),(3,[]),(582568564001,[]),(631739910019,[]),(3,[]),(5,[]),(1227775106617,[]),(3,[]),(235,[]),(273916195543,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1053889885673,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(725919463327,[]),(3,[]),(65,[]),(420540754453,[]),(3,[]),(1893723013937,[]),(11,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_49 : safe 30368041145 30088396800 2 49 48 :=
  scan_sound 30368041145 30088396800 2 49 [(7,[]),(3,[]),(265,[]),(5,[]),(3,[]),(2593086937909,[]),(65,[]),(3,[]),(5,[]),(26609709956101,[]),(3,[]),(21999386790589,[]),(23704237217821,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(19106923403389,[]),(7,[]),(3,[]),(5,[]),(32155481976301,[]),(3,[]),(50676845099509,[]),(63553013346301,[]),(3,[]),(65,[]),(16323480124069,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(81946124116141,[]),(3,[]),(33529174696069,[]),(7,[]),(3,[]),(88363747601821,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_145 : safe 30368041145 30088396800 2 145 48 :=
  scan_sound 30368041145 30088396800 2 145 [(5,[]),(3,[]),(30652875983509,[]),(97838359974109,[]),(3,[]),(5,[]),(114006666575941,[]),(3,[]),(7,[]),(95,[]),(3,[]),(9811305161341,[]),(13,[]),(3,[]),(153704395759141,[]),(5,[]),(3,[]),(124150699445989,[]),(124800582035029,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(218618791714861,[]),(3,[]),(95,[]),(125025447735229,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(62824097889901,[]),(3,[]),(294539252046661,[]),(24801445751029,[]),(3,[]),(173464644112861,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_241 : safe 30368041145 30088396800 2 241 42 :=
  scan_sound 30368041145 30088396800 2 241 [(258748367631949,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(246682946640301,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(221210026076749,[]),(3,[]),(5,[]),(95,[]),(3,[]),(360612557070589,[]),(262847503625461,[]),(3,[]),(7,[]),(17,[]),(3,[]),(257199952113781,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(529082788010941,[]),(3,[]),(526356745339141,[]),(11,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_3_49 : safe 30368041145 30088396800 3 49 27 :=
  scan_sound 30368041145 30088396800 3 49 [(7,[]),(3,[]),(265,[]),(5,[]),(3,[]),(719423757912911,[]),(132702507303529,[]),(3,[]),(5,[]),(45949824995863,[]),(3,[]),(752913716626139,[]),(65,[]),(3,[]),(7,[]),(2895463866407971,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3612947082261701,[]),(7,[]),(3,[]),(5,[]),(2954739036637453,[]),(3,[]),(2453727665689169,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 30368041145 30088396800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=138) (join z_1_1_3_1_1_1_49 (join z_1_1_3_1_1_1_145 z_1_1_3_1_1_1_241)) (by decide)
  · exact block (n:=138) (join z_1_1_3_1_1_2_49 (join z_1_1_3_1_1_2_145 z_1_1_3_1_1_2_241)) (by decide)
  · exact block (n:=27) z_1_1_3_1_1_3_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 646128535 626841600 [47] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => wide 114712911587 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [47] := branch (takeCase (fun _ _ _ _ => wide 129689606023 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3150033120809 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [47] := branch (takeCase (fun _ _ _ _ => wide 10847287720981 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 135762616361723 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 51371741432245 49865263526400 [47] := branch (takeCase (fun _ _ _ _ => wide 230415021247 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (capEnd (by decide))))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [47] := branch (takeCase (fun _ _ _ _ => wide 46488080603 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1031496214165 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [47] := branch (takeCase (fun _ _ _ _ => wide 5037577898513 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 79750637569663 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 27477908207945 26672201248000 [47] := branch (takeCase (fun _ _ _ _ => wide 194623311111347 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (capEnd (by decide)))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [47] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 14697485785645 14266353104640 [47] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (capEnd (by decide))))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [47] := branch (takeCase (fun _ _ _ _ => wide 18081120987179 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 47] := branch (takeCase row_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 43, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_49 : safe 1090723595 1081479168 1 49 48 :=
  scan_sound 1090723595 1081479168 1 49 [(7,[]),(3,[]),(47684673107,[]),(5,[]),(3,[]),(1482553757,[]),(47317028827,[]),(3,[]),(5,[]),(67291903141,[]),(3,[]),(27918622169,[]),(18027822007,[]),(3,[]),(7,[]),(15015867169,[(19,0)]),(3,[]),(68131631669,[]),(5,[]),(3,[]),(14835471047,[]),(7,[]),(3,[]),(5,[]),(23646269839,[]),(3,[]),(47187619331,[]),(13,[]),(3,[]),(47634412877,[]),(21598633099,[(0,0)]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(40492566245,[]),(7,[]),(3,[]),(23,[]),(13669278829,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_145 : safe 1090723595 1081479168 1 145 48 :=
  scan_sound 1090723595 1081479168 1 145 [(5,[]),(3,[]),(23755383731,[]),(19,[]),(3,[]),(5,[]),(60858212155,[]),(3,[]),(7,[]),(119034899461,[]),(3,[]),(88803561017,[]),(13,[]),(3,[]),(162952533707,[]),(5,[]),(3,[]),(10203850133,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(58755917201,[]),(34679509999,[]),(3,[]),(91782340451,[]),(38220672601,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(208407086773,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(35271160753,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(38919134657,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_241 : safe 1090723595 1081479168 1 241 48 :=
  scan_sound 1090723595 1081479168 1 241 [(205045221919,[]),(3,[]),(5,[]),(13,[]),(3,[]),(261040981085,[]),(11,[]),(3,[]),(43,[]),(7,[]),(3,[]),(205805405849,[]),(5,[]),(3,[]),(25026314795,[]),(193568331745,[]),(3,[]),(5,[]),(208014438451,[]),(3,[]),(47,[]),(69416748925,[]),(3,[]),(7,[]),(17,[]),(3,[]),(52320266435,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(36963621397,[]),(3,[]),(13,[]),(189935661991,[]),(3,[]),(128231635163,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(333778061101,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_337 : safe 1090723595 1081479168 1 337 8 :=
  scan_sound 1090723595 1081479168 1 337 [(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(287856969149,[]),(36636673531,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_49 : safe 1090723595 1081479168 2 49 48 :=
  scan_sound 1090723595 1081479168 2 49 [(7,[]),(3,[]),(2657563489639,[]),(5,[]),(3,[]),(3248751888391,[]),(13,[]),(3,[]),(5,[]),(3959718497527,[]),(3,[]),(2044586864863,[]),(1402703215615,[]),(3,[]),(7,[]),(43,[]),(3,[]),(19,[]),(5,[]),(3,[]),(3051432572959,[]),(7,[]),(3,[]),(5,[]),(3144237508591,[]),(3,[]),(3695945767495,[]),(10918925195935,[]),(3,[]),(13,[]),(1400227505623,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(1529809591927,[]),(7,[]),(3,[]),(2281316886655,[]),(13,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_145 : safe 1090723595 1081479168 2 145 48 :=
  scan_sound 1090723595 1081479168 2 145 [(5,[]),(3,[]),(2677408291111,[]),(24196097674303,[]),(3,[]),(5,[]),(22653339597751,[]),(3,[]),(7,[]),(19,[]),(3,[]),(26273209554463,[]),(13,[]),(3,[]),(10825754475607,[]),(5,[]),(3,[]),(12783696614551,[]),(31238580595303,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(10608078237871,[]),(3,[]),(19,[]),(1166325508063,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(14026875080047,[]),(3,[]),(45893125129399,[]),(56728116854599,[]),(3,[]),(28385085581119,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_241 : safe 1090723595 1081479168 2 241 48 :=
  scan_sound 1090723595 1081479168 2 241 [(19130700528655,[]),(3,[]),(5,[]),(13,[]),(3,[]),(43,[]),(11,[]),(3,[]),(6940004079919,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(43611158198287,[]),(3,[]),(5,[]),(19,[]),(3,[]),(27239971513759,[]),(36831329123143,[]),(3,[]),(7,[]),(17,[]),(3,[]),(2144604115399,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(43,[]),(3,[]),(19,[]),(49124545235935,[]),(3,[]),(96004453147639,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(47256521627239,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_337 : safe 1090723595 1081479168 2 337 8 :=
  scan_sound 1090723595 1081479168 2 337 [(43,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_49 : safe 1090723595 1081479168 3 49 48 :=
  scan_sound 1090723595 1081479168 3 49 [(7,[]),(3,[]),(20256519887531,[]),(5,[]),(3,[]),(44633744877221,[]),(223299104322115,[]),(3,[]),(5,[]),(41586076340029,[]),(3,[]),(326130333105833,[]),(65,[]),(3,[]),(7,[]),(68409628611265,[]),(3,[]),(65,[]),(5,[]),(3,[]),(60961140194615,[]),(7,[]),(3,[]),(5,[]),(103922213657167,[]),(3,[]),(584198818920251,[]),(65,[]),(3,[]),(166248212417333,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(602585460789245,[]),(7,[]),(3,[]),(115,[]),(499157151215509,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_145 : safe 1090723595 1081479168 3 145 27 :=
  scan_sound 1090723595 1081479168 3 145 [(5,[]),(3,[]),(594031623460811,[]),(247,[]),(3,[]),(5,[]),(348215879183203,[]),(3,[]),(7,[]),(640160073005149,[]),(3,[]),(394092457956809,[]),(13,[]),(3,[]),(834601761197459,[]),(5,[]),(3,[]),(170986258302605,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(259982151724817,[]),(1028811462344047,[]),(3,[]),(4430548335707,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_4_49 : safe 1090723595 1081479168 4 49 17 :=
  scan_sound 1090723595 1081479168 4 49 [(7,[]),(3,[]),(5431221772544863,[]),(5,[]),(3,[]),(12660993199871647,[]),(364316178957439,[]),(3,[]),(5,[]),(4332029030214271,[]),(3,[]),(639321292276111,[]),(7072435776505807,[]),(3,[]),(7,[]),(39676575056074735,[]),(3,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1090723595 1081479168 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=152) (join (join z_1_2_1_1_1_1_49 z_1_2_1_1_1_1_145) (join z_1_2_1_1_1_1_241 z_1_2_1_1_1_1_337)) (by decide)
  · exact block (n:=152) (join (join z_1_2_1_1_1_2_49 z_1_2_1_1_1_2_145) (join z_1_2_1_1_1_2_241 z_1_2_1_1_1_2_337)) (by decide)
  · exact block (n:=75) (join z_1_2_1_1_1_3_49 z_1_2_1_1_1_3_145) (by decide)
  · exact block (n:=17) z_1_2_1_1_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 23206885 22530816 [47] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 18830617601 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 92593626881633 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_49 : safe 46901114585 46528183296 1 49 48 :=
  scan_sound 46901114585 46528183296 1 49 [(7,[]),(3,[]),(1002549509753,[]),(5,[]),(3,[]),(181380014423,[]),(2082325886737,[]),(3,[]),(5,[]),(237501154927,[]),(3,[]),(2635722421259,[]),(801813606565,[]),(3,[]),(7,[]),(667884791779,[]),(3,[]),(3754767595295,[]),(5,[]),(3,[]),(606434059733,[]),(7,[]),(3,[]),(5,[]),(2004068953645,[]),(3,[]),(658764760457,[]),(13,[]),(3,[]),(4112742956135,[]),(454182804769,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(4011368250671,[]),(7,[]),(3,[]),(23,[]),(442519402951,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_145 : safe 46901114585 46528183296 1 145 48 :=
  scan_sound 46901114585 46528183296 1 145 [(5,[]),(3,[]),(373474133657,[]),(19,[]),(3,[]),(5,[]),(831579751729,[]),(3,[]),(7,[]),(523513048207,[]),(3,[]),(3995851158827,[]),(13,[]),(3,[]),(6334287350753,[]),(5,[]),(3,[]),(512069607743,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3218970433331,[]),(6253098222925,[]),(3,[]),(4163917818281,[]),(590603666827,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(8375513728159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(994409238931,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(479298435011,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_241 : safe 46901114585 46528183296 1 241 48 :=
  scan_sound 46901114585 46528183296 1 241 [(3395205685213,[]),(3,[]),(5,[]),(13,[]),(3,[]),(9447630791063,[]),(11,[]),(3,[]),(43,[]),(7,[]),(3,[]),(5267414707787,[]),(5,[]),(3,[]),(1047489281537,[]),(5592653067811,[]),(3,[]),(5,[]),(11145935268889,[]),(3,[]),(47,[]),(12132511296247,[]),(3,[]),(7,[]),(17,[]),(3,[]),(7059579710921,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1745034010303,[]),(3,[]),(13,[]),(7258099093621,[]),(3,[]),(4594694601233,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(13048414142983,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_337 : safe 46901114585 46528183296 1 337 20 :=
  scan_sound 46901114585 46528183296 1 337 [(13,[]),(3,[]),(11,[]),(7,[]),(3,[]),(11113933542839,[]),(2912477452657,[]),(3,[]),(9804397521197,[]),(5,[]),(3,[]),(176003374955,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(14674714418233,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_49 : safe 46901114585 46528183296 2 49 48 :=
  scan_sound 46901114585 46528183296 2 49 [(7,[]),(3,[]),(44844870128053,[]),(5,[]),(3,[]),(26106962293141,[]),(13,[]),(3,[]),(5,[]),(204837968924773,[]),(3,[]),(234050293074973,[]),(222757968867709,[]),(3,[]),(7,[]),(43,[]),(3,[]),(19,[]),(5,[]),(3,[]),(91919319052765,[]),(7,[]),(3,[]),(5,[]),(96411706790221,[]),(3,[]),(263123859637333,[]),(382024804368733,[]),(3,[]),(13,[]),(63645757418245,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(63752921628901,[]),(7,[]),(3,[]),(343478557951741,[]),(13,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_145 : safe 46901114585 46528183296 2 145 48 :=
  scan_sound 46901114585 46528183296 2 145 [(5,[]),(3,[]),(707902272463093,[]),(633737760314941,[]),(3,[]),(5,[]),(296176446625957,[]),(3,[]),(7,[]),(19,[]),(3,[]),(1078046271900637,[]),(13,[]),(3,[]),(1240967199346309,[]),(5,[]),(3,[]),(1259093711009605,[]),(618251507678389,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(691317047736205,[]),(3,[]),(19,[]),(129955248563485,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1967430537654733,[]),(3,[]),(798580114964389,[]),(258975621569365,[]),(3,[]),(2486529184512829,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_241 : safe 46901114585 46528183296 2 241 25 :=
  scan_sound 46901114585 46528183296 2 241 [(1387897282573741,[]),(3,[]),(5,[]),(13,[]),(3,[]),(43,[]),(11,[]),(3,[]),(1783351197099277,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(1673555776875949,[]),(3,[]),(5,[]),(19,[]),(3,[]),(1769842142176861,[]),(2867803338250069,[]),(3,[]),(7,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_3_49 : safe 46901114585 46528183296 3 49 23 :=
  scan_sound 46901114585 46528183296 3 49 [(7,[]),(3,[]),(1089696041447297,[]),(5,[]),(3,[]),(1117113369697391,[]),(9695547296150089,[]),(3,[]),(5,[]),(1427132889150007,[]),(3,[]),(1354096147185275,[]),(65,[]),(3,[]),(7,[]),(1681161286686403,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3140239140615461,[]),(7,[]),(3,[])] (by decide)

private lemma row_1_2_1_2_1 : certified 46901114585 46528183296 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=164) (join (join z_1_2_1_2_1_1_49 z_1_2_1_2_1_1_145) (join z_1_2_1_2_1_1_241 z_1_2_1_2_1_1_337)) (by decide)
  · exact block (n:=121) (join z_1_2_1_2_1_2_49 (join z_1_2_1_2_1_2_145 z_1_2_1_2_1_2_241)) (by decide)
  · exact block (n:=23) z_1_2_1_2_1_3_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_2 : certified 997896055 969337152 [47] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ _ _ _ => wide 998127223427 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [47] := branch (takeCase (fun _ _ _ _ => wide 319228131751 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 17590392180233 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [47] := branch (takeCase (fun _ _ _ _ => wide 44564394211957 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 533758355 519147552 [47] := branch (takeCase (fun _ _ _ _ => wide 5109860009 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 444300202471 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 451730846393671 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [47] := branch (takeCase (fun _ _ _ _ => wide 1061800821755 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 42499282369333 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [47] := branch (takeCase (fun _ _ _ _ => wide 2622085928177 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 211822923852511 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 42437525530985 41298199560408 [47] := branch (takeCase (fun _ _ _ _ => wide 1056760941268307 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (capEnd (by decide))))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [47] := branch (takeCase (fun _ _ _ _ => wide 49537226047 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 995639943665 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [47] := branch (takeCase (fun _ _ _ _ => wide 4739190001981 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 210576020776019 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 22699141563085 22091465088000 [47] := branch (takeCase (fun _ _ _ _ => wide 31654599174199 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (capEnd (by decide)))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [47] := branch (takeCase (fun _ _ _ _ => wide 7310705764121 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 431124790644343 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 12141401301185 11816260271928 [47] := branch (takeCase (fun _ _ _ _ => wide 127271570164043 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (capEnd (by decide))))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [47] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 47] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 43, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_49 : safe 20723748305 20550942720 1 49 48 :=
  scan_sound 20723748305 20550942720 1 49 [(7,[]),(3,[]),(112516722881,[]),(5,[]),(3,[]),(120719652239,[]),(103285602841,[]),(3,[]),(5,[]),(87901536103,[]),(3,[]),(41268551651,[]),(27525821005,[]),(3,[]),(7,[]),(228551405179,[]),(3,[]),(228431355287,[]),(5,[]),(3,[]),(57860325629,[]),(7,[]),(3,[]),(5,[]),(83935940629,[]),(3,[]),(261704210513,[]),(65,[]),(3,[]),(45361078559,[]),(271607255209,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(412989123979,[]),(3,[]),(527637736487,[]),(7,[]),(3,[]),(115,[]),(53606291839,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_145 : safe 20723748305 20550942720 1 145 48 :=
  scan_sound 20723748305 20550942720 1 145 [(5,[]),(3,[]),(537714147809,[]),(95,[]),(3,[]),(5,[]),(141549631801,[]),(3,[]),(7,[]),(530463430279,[]),(3,[]),(301665171971,[]),(13,[]),(3,[]),(535675860329,[]),(5,[]),(3,[]),(119697852599,[]),(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(113468727371,[]),(308985638965,[]),(3,[]),(308178161009,[]),(648395234659,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(164736337687,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(891650645419,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(173227748699,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_241 : safe 20723748305 20550942720 1 241 48 :=
  scan_sound 20723748305 20550942720 1 241 [(212892059461,[]),(3,[]),(5,[]),(13,[]),(3,[]),(358894442447,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(683649051683,[]),(5,[]),(3,[]),(74149619849,[]),(409515511483,[]),(3,[]),(5,[]),(149790094177,[]),(3,[]),(235,[]),(615175826479,[]),(3,[]),(7,[]),(17,[]),(3,[]),(818262493841,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(605695578679,[]),(3,[]),(65,[]),(991315482781,[]),(3,[]),(421636353305,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(383562286015,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_337 : safe 20723748305 20550942720 1 337 11 :=
  scan_sound 20723748305 20550942720 1 337 [(65,[]),(3,[]),(11,[]),(7,[]),(3,[]),(21805071599,[]),(90599378809,[]),(3,[]),(1325959387925,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_49 : safe 20723748305 20550942720 2 49 48 :=
  scan_sound 20723748305 20550942720 2 49 [(7,[]),(3,[]),(2344775325661,[]),(5,[]),(3,[]),(819555630781,[]),(65,[]),(3,[]),(5,[]),(3165114258445,[]),(3,[]),(13801378688389,[]),(391858448869,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(24866413351237,[]),(7,[]),(3,[]),(5,[]),(28672523648053,[]),(3,[]),(3496170003325,[]),(13501770183877,[]),(3,[]),(65,[]),(47055213806509,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(27515753630965,[]),(3,[]),(49727802379405,[]),(7,[]),(3,[]),(19259790326629,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_145 : safe 20723748305 20550942720 2 145 48 :=
  scan_sound 20723748305 20550942720 2 145 [(5,[]),(3,[]),(14218792447261,[]),(76031096516773,[]),(3,[]),(5,[]),(67864512614989,[]),(3,[]),(7,[]),(95,[]),(3,[]),(4241478167365,[]),(13,[]),(3,[]),(62474754888493,[]),(5,[]),(3,[]),(13072905228781,[]),(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(20483586218101,[]),(3,[]),(95,[]),(123960658303621,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(115247289532597,[]),(3,[]),(48530862859597,[]),(5086672724605,[]),(3,[]),(66658188564901,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_241 : safe 20723748305 20550942720 2 241 48 :=
  scan_sound 20723748305 20550942720 2 241 [(180673788521365,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(228391811870197,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(167041469398933,[]),(3,[]),(5,[]),(95,[]),(3,[]),(315417135631813,[]),(286274235172477,[]),(3,[]),(7,[]),(17,[]),(3,[]),(33071504012797,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(40277039998597,[]),(3,[]),(267506688942349,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(92767555449565,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_337 : safe 20723748305 20550942720 2 337 10 :=
  scan_sound 20723748305 20550942720 2 337 [(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_49 : safe 20723748305 20550942720 3 49 31 :=
  scan_sound 20723748305 20550942720 3 49 [(7,[]),(3,[]),(418903629069833,[]),(5,[]),(3,[]),(569843115771239,[]),(252493374778129,[]),(3,[]),(5,[]),(432799851740527,[]),(3,[]),(1205169503892947,[]),(65,[]),(3,[]),(7,[]),(1756177162011739,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1658943721921229,[]),(7,[]),(3,[]),(5,[]),(3095434686078037,[]),(3,[]),(3264673951424825,[]),(65,[]),(3,[]),(3558113119092887,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_4_49 : safe 20723748305 20550942720 4 49 1 :=
  scan_sound 20723748305 20550942720 4 49 [(7,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 20723748305 20550942720 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=155) (join (join z_1_3_1_1_1_1_49 z_1_3_1_1_1_1_145) (join z_1_3_1_1_1_1_241 z_1_3_1_1_1_1_337)) (by decide)
  · exact block (n:=154) (join (join z_1_3_1_1_1_2_49 z_1_3_1_1_1_2_145) (join z_1_3_1_1_1_2_241 z_1_3_1_1_1_2_337)) (by decide)
  · exact block (n:=31) z_1_3_1_1_1_3_49 (by decide)
  · exact block (n:=1) z_1_3_1_1_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 440930815 428144640 [47] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 173258644763 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 279134725054523 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [47] := branch (takeCase (fun _ _ _ _ => wide 45695817823 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2128202146001 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [47] := branch (takeCase (fun _ _ _ _ => wide 5979875031709 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 316408243925747 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 35057086308205 34058915842560 [47] := branch (takeCase (fun _ _ _ _ => wide 160195050775639 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (capEnd (by decide))))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [47] := branch (takeCase (fun _ _ _ _ => wide 63879898067 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 904882421405 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [47] := branch (takeCase (fun _ _ _ _ => wide 2215904600825 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 130703638058263 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 18751464769505 18250557248000 [47] := branch (takeCase (fun _ _ _ _ => wide 20605800159083 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [47] := branch (takeCase (fun _ _ _ _ => wide 1849607213989 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 93107048509547 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [47] := branch (takeCase (fun _ _ _ _ => wide 57197227885423 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (capEnd (by decide))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [47] := branch (takeCase (fun _ _ _ _ => wide 20623169831843 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 47] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 43, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [47] := branch (takeCase (fun _ _ _ _ => wide 229666617559 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6647043221465 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [47] := branch (takeCase (fun _ _ _ _ => wide 7981098278917 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 402983734432331 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 15490340461765 15049393497600 [47] := branch (takeCase (fun _ _ _ _ => wide 140630836318351 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (capEnd (by decide)))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [47] := branch (takeCase (fun _ _ _ _ => wide 3646598053697 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 324786641760271 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [47] := branch (takeCase (fun _ _ _ _ => wide 20889402282179 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [47] := branch (takeCase (fun _ _ _ _ => wide 14982996132967 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 47] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [47] := branch (takeCase (fun _ _ _ _ => wide 1234729272493 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 46836669990371 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [47] := branch (takeCase (fun _ _ _ _ => wide 15515178506887 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [47] := branch (takeCase (fun _ _ _ _ => wide 12475044212699 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 47] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [47] := branch (takeCase (fun _ _ _ _ => wide 118318396579903 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 47] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 47] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1_7_1_1 : certified 57462544741615 55796665774080 [47] := branch (takeCase (fun _ _ _ _ => wide 330333706452133 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [43, 47] := branch (takeCase row_1_7_1_1 (capEnd (by decide)))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 43, 47] := branch (takeCase row_1_7_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 43, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_49 : safe 746284565 742072320 1 49 48 :=
  scan_sound 746284565 742072320 1 49 [(7,[]),(3,[]),(2141756813,[(0,0)]),(5,[]),(3,[]),(6180176003,[(7,0)]),(305,[]),(3,[]),(5,[]),(125905531,[]),(3,[]),(3329581511,[]),(2762620585,[]),(3,[]),(7,[]),(4239841663,[]),(3,[]),(1925523179,[]),(5,[]),(3,[]),(3046396313,[]),(7,[]),(3,[]),(5,[]),(9359044561,[]),(3,[]),(233405405,[]),(65,[]),(3,[]),(12295983827,[(5,0)]),(9213731413,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(10509191503,[]),(3,[]),(2756247611,[]),(7,[]),(3,[]),(115,[]),(9819740083,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_145 : safe 746284565 742072320 1 145 48 :=
  scan_sound 746284565 742072320 1 145 [(5,[]),(3,[]),(206025773,[]),(95,[]),(3,[]),(5,[]),(13792939429,[]),(3,[]),(7,[]),(16470216475,[]),(3,[]),(17902906727,[]),(13,[]),(3,[]),(4197502997,[]),(5,[]),(3,[]),(12036362123,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(17779305743,[]),(16483109233,[]),(3,[]),(9539839613,[]),(1683153223,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(31121203819,[(19,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(14972449519,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(19335385823,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_241 : safe 746284565 742072320 1 241 48 :=
  scan_sound 746284565 742072320 1 241 [(30830080321,[]),(3,[]),(5,[]),(13,[]),(3,[]),(31381581251,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(25954382087,[]),(5,[]),(3,[]),(24792850613,[]),(32728313023,[]),(3,[]),(5,[]),(3994245037,[]),(3,[]),(235,[]),(12505013923,[]),(3,[]),(7,[]),(17,[]),(3,[]),(26478983453,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(42293209867,[]),(3,[]),(65,[]),(15233506489,[]),(3,[]),(1459255301,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(39054454003,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_337 : safe 746284565 742072320 1 337 48 :=
  scan_sound 746284565 742072320 1 337 [(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(44066195555,[]),(30940307173,[]),(3,[]),(27999813329,[]),(5,[]),(3,[]),(22000413863,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(5231048269,[]),(3,[]),(13,[]),(95,[]),(3,[]),(51795810383,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(6324190261,[]),(3,[]),(1719845537,[]),(13,[]),(3,[]),(11,[]),(31379984473,[]),(3,[]),(7,[]),(5,[]),(3,[]),(21655348763,[]),(27725245597,[]),(3,[]),(5,[]),(7,[]),(3,[]),(11383092767,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_433 : safe 746284565 742072320 1 433 48 :=
  scan_sound 746284565 742072320 1 433 [(30029366401,[]),(3,[]),(19,[]),(22332096343,[]),(3,[]),(3950852867,[]),(5,[]),(3,[]),(2150799473,[]),(11,[]),(3,[]),(5,[]),(53148888361,[]),(3,[]),(8581265909,[]),(12165767167,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(64526778863,[]),(13,[]),(3,[]),(5,[]),(31163026471,[]),(3,[]),(51817758035,[]),(17,[]),(3,[]),(7,[]),(30532584523,[]),(3,[]),(48226981655,[]),(5,[]),(3,[]),(55335221573,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(38618195177,[]),(7261479475,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_529 : safe 746284565 742072320 1 529 1 :=
  scan_sound 746284565 742072320 1 529 [(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_49 : safe 746284565 742072320 2 49 48 :=
  scan_sound 746284565 742072320 2 49 [(7,[]),(3,[]),(371519013625,[]),(5,[]),(3,[]),(288081634393,[]),(3965,[]),(3,[]),(5,[]),(138306438505,[]),(3,[]),(724631392897,[]),(78260398945,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(730266743617,[]),(7,[]),(3,[]),(5,[]),(525300082033,[]),(3,[]),(366102587929,[]),(458784891073,[]),(3,[]),(65,[]),(767301527689,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(195317886769,[]),(3,[]),(331205084137,[]),(7,[]),(3,[]),(1950658277089,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_145 : safe 746284565 742072320 2 145 48 :=
  scan_sound 746284565 742072320 2 145 [(5,[]),(3,[]),(554092341049,[]),(3151586505505,[]),(3,[]),(5,[]),(1342886149801,[]),(3,[]),(7,[]),(95,[]),(3,[]),(822955205953,[]),(13,[]),(3,[]),(3368414917129,[]),(5,[]),(3,[]),(3409004040649,[]),(3123892424185,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(4971585455281,[]),(3,[]),(95,[]),(1469986601857,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(6832596533233,[]),(3,[]),(2639190103465,[]),(2703331902745,[]),(3,[]),(3985129252897,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_241 : safe 746284565 742072320 2 241 48 :=
  scan_sound 746284565 742072320 2 241 [(8650767947089,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(9293016210481,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(4403616799057,[]),(3,[]),(5,[]),(95,[]),(3,[]),(9987570443713,[]),(4371438565657,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1062724764313,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(4005503743873,[]),(3,[]),(7068810890857,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(12600249508345,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_337 : safe 746284565 742072320 2 337 48 :=
  scan_sound 746284565 742072320 2 337 [(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(3452326408897,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(7167279243481,[]),(3,[]),(7887595188529,[]),(5,[]),(3,[]),(14739335717593,[]),(17,[]),(3,[]),(5,[]),(14447470901065,[]),(3,[]),(1239491201041,[]),(13,[]),(3,[]),(11,[]),(9695049465025,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(15508040555929,[]),(3,[]),(5,[]),(7,[]),(3,[]),(16692428447377,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_433 : safe 746284565 742072320 2 433 48 :=
  scan_sound 746284565 742072320 2 433 [(1576534643665,[]),(3,[]),(19,[]),(17719293620065,[]),(3,[]),(1254911505241,[]),(5,[]),(3,[]),(8409323676337,[]),(11,[]),(3,[]),(5,[]),(12704942284897,[]),(3,[]),(25135120396489,[]),(95,[]),(3,[]),(95,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(215,[]),(13,[]),(3,[]),(5,[]),(30184254831553,[]),(3,[]),(17384815439929,[]),(17,[]),(3,[]),(7,[]),(29358582428233,[]),(3,[]),(65,[]),(5,[]),(3,[]),(215,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(25987336242145,[]),(65,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_529 : safe 746284565 742072320 2 529 1 :=
  scan_sound 746284565 742072320 2 529 [(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_49 : safe 746284565 742072320 3 49 48 :=
  scan_sound 746284565 742072320 3 49 [(7,[]),(3,[]),(18186443102261,[]),(5,[]),(3,[]),(23943735818363,[]),(305,[]),(3,[]),(5,[]),(905868488419,[]),(3,[]),(37644740330231,[]),(65,[]),(3,[]),(7,[]),(18123382898143,[]),(3,[]),(65,[]),(5,[]),(3,[]),(49626012118313,[]),(7,[]),(3,[]),(5,[]),(93239810162449,[]),(3,[]),(131093378913701,[]),(65,[]),(3,[]),(142812340252139,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(81384037816399,[]),(3,[]),(253424140985891,[]),(7,[]),(3,[]),(115,[]),(200433427187083,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_145 : safe 746284565 742072320 3 145 35 :=
  scan_sound 746284565 742072320 3 145 [(5,[]),(3,[]),(414885173956373,[]),(1235,[]),(3,[]),(5,[]),(23473327307389,[]),(3,[]),(7,[]),(6814655969731,[]),(3,[]),(85518955847639,[]),(13,[]),(3,[]),(176317491623501,[]),(5,[]),(3,[]),(720643150612883,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(400948958565263,[]),(680527822360561,[]),(3,[]),(257005581730949,[]),(271108261071223,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(921717099377971,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_49 : safe 746284565 742072320 4 49 20 :=
  scan_sound 746284565 742072320 4 49 [(7,[]),(3,[]),(1193373839800321,[]),(5,[]),(3,[]),(1736581257815233,[]),(305,[]),(3,[]),(5,[]),(1046128433511649,[]),(3,[]),(1369024494464977,[]),(2924465745023377,[]),(3,[]),(7,[]),(2470962500162929,[]),(3,[]),(1996680270484513,[]),(5,[]),(3,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 746284565 742072320 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=241) (join (join z_2_1_1_1_1_1_49 (join z_2_1_1_1_1_1_145 z_2_1_1_1_1_1_241)) (join z_2_1_1_1_1_1_337 (join z_2_1_1_1_1_1_433 z_2_1_1_1_1_1_529))) (by decide)
  · exact block (n:=241) (join (join z_2_1_1_1_1_2_49 (join z_2_1_1_1_1_2_145 z_2_1_1_1_1_2_241)) (join z_2_1_1_1_1_2_337 (join z_2_1_1_1_1_2_433 z_2_1_1_1_1_2_529))) (by decide)
  · exact block (n:=83) (join z_2_1_1_1_1_3_49 z_2_1_1_1_1_3_145) (by decide)
  · exact block (n:=20) z_2_1_1_1_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_49 : safe 35075374555 34892858880 1 49 48 :=
  scan_sound 35075374555 34892858880 1 49 [(7,[]),(3,[]),(279738942211,[]),(5,[]),(3,[]),(150515606509,[]),(305,[]),(3,[]),(5,[]),(460015678325,[]),(3,[]),(102666287593,[]),(404616345767,[]),(3,[]),(7,[]),(82376030129,[]),(3,[]),(465170319877,[]),(5,[]),(3,[]),(323251127479,[]),(7,[]),(3,[]),(5,[]),(188531294207,[]),(3,[]),(601160910259,[]),(65,[]),(3,[]),(328744665757,[]),(301712914619,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(811741257953,[]),(3,[]),(297922525621,[]),(7,[]),(3,[]),(115,[]),(284792349629,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_145 : safe 35075374555 34892858880 1 145 48 :=
  scan_sound 35075374555 34892858880 1 145 [(5,[]),(3,[]),(420706101859,[]),(95,[]),(3,[]),(5,[]),(744908173931,[]),(3,[]),(7,[]),(670821718229,[]),(3,[]),(476905021513,[]),(13,[]),(3,[]),(1103200337659,[]),(5,[]),(3,[]),(227389430629,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(146898094369,[]),(2839409759,[]),(3,[]),(476332759315,[]),(411438600809,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(651835876997,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(385183582529,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1363377200209,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_241 : safe 35075374555 34892858880 1 241 48 :=
  scan_sound 35075374555 34892858880 1 241 [(1471075024271,[]),(3,[]),(5,[]),(13,[]),(3,[]),(233226842797,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(782356987561,[]),(5,[]),(3,[]),(625283325019,[]),(1663437269105,[]),(3,[]),(5,[]),(1020043651811,[]),(3,[]),(235,[]),(1576134526925,[]),(3,[]),(7,[]),(17,[]),(3,[]),(603932912755,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(755243472869,[]),(3,[]),(65,[]),(1038771043223,[]),(3,[]),(879575817739,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(1273273668221,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_337 : safe 35075374555 34892858880 1 337 48 :=
  scan_sound 35075374555 34892858880 1 337 [(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(633994738189,[]),(1552332841259,[]),(3,[]),(2250748085503,[]),(5,[]),(3,[]),(921648252169,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1271531829827,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1920410517985,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1230030878939,[]),(3,[]),(10033253935,[]),(13,[]),(3,[]),(11,[]),(333103559159,[]),(3,[]),(7,[]),(5,[]),(3,[]),(2197709261269,[]),(690307174643,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2430105902353,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_433 : safe 35075374555 34892858880 1 433 48 :=
  scan_sound 35075374555 34892858880 1 433 [(1555117940303,[]),(3,[]),(19,[]),(1148563657049,[]),(3,[]),(2866736273773,[]),(5,[]),(3,[]),(3105115153759,[]),(11,[]),(3,[]),(5,[]),(1576279585319,[]),(3,[]),(2631368535835,[]),(1559168588081,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(760686570049,[]),(13,[]),(3,[]),(5,[]),(3114542701961,[]),(3,[]),(3164327868445,[]),(17,[]),(3,[]),(7,[]),(2642242886309,[]),(3,[]),(3186065237401,[]),(5,[]),(3,[]),(980736490699,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2878768375399,[]),(718519714109,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_529 : safe 35075374555 34892858880 1 529 24 :=
  scan_sound 35075374555 34892858880 1 529 [(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(1762192916459,[]),(3,[]),(5,[]),(2334804645461,[]),(3,[]),(19,[]),(7,[]),(3,[]),(2817645675643,[]),(13,[]),(3,[]),(235,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_49 : safe 35075374555 34892858880 2 49 48 :=
  scan_sound 35075374555 34892858880 2 49 [(7,[]),(3,[]),(981093101399,[]),(5,[]),(3,[]),(10353310707191,[]),(241865,[]),(3,[]),(5,[]),(17575993219559,[]),(3,[]),(15720040046159,[]),(20169600053615,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(28589822302607,[]),(7,[]),(3,[]),(5,[]),(941820546143,[]),(3,[]),(48356537522231,[]),(57169536492047,[]),(3,[]),(65,[]),(66710935615175,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(28219493517983,[]),(3,[]),(35280925592423,[]),(7,[]),(3,[]),(107700894060527,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_145 : safe 35075374555 34892858880 2 145 48 :=
  scan_sound 35075374555 34892858880 2 145 [(5,[]),(3,[]),(8332755920663,[]),(107366056592303,[]),(3,[]),(5,[]),(134300290996391,[]),(3,[]),(7,[]),(95,[]),(3,[]),(122667301218191,[]),(13,[]),(3,[]),(32284409288519,[]),(5,[]),(3,[]),(206034011355527,[]),(151675558238807,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(219144994571039,[]),(3,[]),(95,[]),(181345585496399,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(9760900027871,[]),(3,[]),(9307306040231,[]),(174491274705719,[]),(3,[]),(195738346416815,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_241 : safe 35075374555 34892858880 2 241 36 :=
  scan_sound 35075374555 34892858880 2 241 [(171937669155455,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(84757206374303,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(509694625696895,[]),(3,[]),(5,[]),(95,[]),(3,[]),(210593326966031,[]),(275834185989431,[]),(3,[]),(7,[]),(17,[]),(3,[]),(514335829350839,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_3_49 : safe 35075374555 34892858880 3 49 25 :=
  scan_sound 35075374555 34892858880 3 49 [(7,[]),(3,[]),(939695709589723,[]),(5,[]),(3,[]),(442575532133749,[]),(18605,[]),(3,[]),(5,[]),(1028600708877197,[]),(3,[]),(1703212403355577,[]),(65,[]),(3,[]),(7,[]),(334646291218769,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3980902417123879,[]),(7,[]),(3,[]),(5,[]),(5132413703740607,[])] (by decide)

private lemma row_2_1_1_1_2 : certified 35075374555 34892858880 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=264) (join (join z_2_1_1_1_2_1_49 (join z_2_1_1_1_2_1_145 z_2_1_1_1_2_1_241)) (join z_2_1_1_1_2_1_337 (join z_2_1_1_1_2_1_433 z_2_1_1_1_2_1_529))) (by decide)
  · exact block (n:=132) (join z_2_1_1_1_2_2_49 (join z_2_1_1_1_2_2_145 z_2_1_1_1_2_2_241)) (by decide)
  · exact block (n:=25) z_2_1_1_1_2_3_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 15878395 15459840 [47] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5626363303487 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_49 : safe 32090236295 31925975040 1 49 48 :=
  scan_sound 32090236295 31925975040 1 49 [(7,[]),(3,[]),(31277090087,[]),(5,[]),(3,[]),(174847630601,[]),(305,[]),(3,[]),(5,[]),(137959663345,[]),(3,[]),(327678671573,[]),(455676726907,[]),(3,[]),(7,[]),(38441618941,[]),(3,[]),(299689817153,[]),(5,[]),(3,[]),(85777846091,[]),(7,[]),(3,[]),(5,[]),(321867408883,[]),(3,[]),(401041704983,[]),(65,[]),(3,[]),(531081968633,[]),(519345633151,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(530705933677,[]),(3,[]),(368860235825,[]),(7,[]),(3,[]),(115,[]),(294711843481,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_145 : safe 32090236295 31925975040 1 145 48 :=
  scan_sound 32090236295 31925975040 1 145 [(5,[]),(3,[]),(386780571911,[]),(95,[]),(3,[]),(5,[]),(575465251183,[]),(3,[]),(7,[]),(508293407953,[]),(3,[]),(1064286367157,[]),(13,[]),(3,[]),(357704306879,[]),(5,[]),(3,[]),(10544987681,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(898460922029,[]),(1136618107603,[]),(3,[]),(842120161271,[]),(297621125461,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(880963659457,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(957367333453,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(519247637021,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_241 : safe 32090236295 31925975040 1 241 48 :=
  scan_sound 32090236295 31925975040 1 241 [(268114973251,[]),(3,[]),(5,[]),(13,[]),(3,[]),(349115344073,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(52334659733,[]),(5,[]),(3,[]),(934175724191,[]),(1439227996093,[]),(3,[]),(5,[]),(1620585866119,[]),(3,[]),(235,[]),(36091332457,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1415717896151,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(14634242209,[]),(3,[]),(65,[]),(757688332459,[]),(3,[]),(443330211983,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(685504002649,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_337 : safe 32090236295 31925975040 1 337 48 :=
  scan_sound 32090236295 31925975040 1 337 [(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(229565498537,[]),(230079505711,[]),(3,[]),(1296097161971,[]),(5,[]),(3,[]),(1461935999861,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(2165481779047,[]),(3,[]),(13,[]),(95,[]),(3,[]),(355230470765,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1369191904543,[]),(3,[]),(178397156963,[]),(13,[]),(3,[]),(11,[]),(906660440971,[]),(3,[]),(7,[]),(5,[]),(3,[]),(20963158481,[]),(2313982749271,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2311049688029,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_433 : safe 32090236295 31925975040 1 433 48 :=
  scan_sound 32090236295 31925975040 1 433 [(1155345943555,[]),(3,[]),(19,[]),(652127878021,[]),(3,[]),(935836290185,[]),(5,[]),(3,[]),(2080174432211,[]),(11,[]),(3,[]),(5,[]),(728828987899,[]),(3,[]),(835222482527,[]),(511196422525,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2431381135181,[]),(13,[]),(3,[]),(5,[]),(3106057972213,[]),(3,[]),(3064992619385,[]),(17,[]),(3,[]),(7,[]),(1619659275361,[]),(3,[]),(1952823845573,[]),(5,[]),(3,[]),(1110893642831,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(828894077243,[]),(1967416711705,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_529 : safe 32090236295 31925975040 1 529 29 :=
  scan_sound 32090236295 31925975040 1 529 [(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(427886127343,[]),(3,[]),(5,[]),(1900612406353,[]),(3,[]),(19,[]),(7,[]),(3,[]),(1758136666175,[]),(13,[]),(3,[]),(235,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(1753921373779,[]),(3,[]),(7,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_49 : safe 32090236295 31925975040 2 49 48 :=
  scan_sound 32090236295 31925975040 2 49 [(7,[]),(3,[]),(6861783358315,[]),(5,[]),(3,[]),(9116909492107,[]),(3965,[]),(3,[]),(5,[]),(1745503240891,[]),(3,[]),(5594268861955,[]),(32239056421027,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(25460601630787,[]),(7,[]),(3,[]),(5,[]),(52723964425939,[]),(3,[]),(2372498739403,[]),(5845300025539,[]),(3,[]),(65,[]),(22297179225115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(21773068268563,[]),(3,[]),(55303429948987,[]),(7,[]),(3,[]),(32580674614051,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_145 : safe 32090236295 31925975040 2 145 48 :=
  scan_sound 32090236295 31925975040 2 145 [(5,[]),(3,[]),(108325457885227,[]),(25991575363555,[]),(3,[]),(5,[]),(83519819906683,[]),(3,[]),(7,[]),(95,[]),(3,[]),(145347634662979,[]),(13,[]),(3,[]),(93373881516187,[]),(5,[]),(3,[]),(129584202807259,[]),(155313062700139,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(205862789739667,[]),(3,[]),(95,[]),(48124143446275,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(240941122704979,[]),(3,[]),(137171054861179,[]),(185959538655691,[]),(3,[]),(83613085222627,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_241 : safe 32090236295 31925975040 2 241 40 :=
  scan_sound 32090236295 31925975040 2 241 [(3490634829427,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(371528719461139,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(29395444523635,[]),(3,[]),(5,[]),(95,[]),(3,[]),(360180108197827,[]),(215905659465163,[]),(3,[]),(7,[]),(17,[]),(3,[]),(207109830472267,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(197475082343683,[]),(3,[]),(587210277936571,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_3_49 : safe 32090236295 31925975040 3 49 26 :=
  scan_sound 32090236295 31925975040 3 49 [(7,[]),(3,[]),(450735932160287,[]),(5,[]),(3,[]),(754420727296241,[]),(305,[]),(3,[]),(5,[]),(126694026033193,[]),(3,[]),(516076833265253,[]),(65,[]),(3,[]),(7,[]),(3115290263005981,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3815135826151931,[]),(7,[]),(3,[]),(5,[]),(4750336999449523,[]),(3,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 32090236295 31925975040 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=269) (join (join z_2_1_1_2_1_1_49 (join z_2_1_1_2_1_1_145 z_2_1_1_2_1_1_241)) (join z_2_1_1_2_1_1_337 (join z_2_1_1_2_1_1_433 z_2_1_1_2_1_1_529))) (by decide)
  · exact block (n:=136) (join z_2_1_1_2_1_2_49 (join z_2_1_1_2_1_2_145 z_2_1_1_2_1_2_241)) (by decide)
  · exact block (n:=26) z_2_1_1_2_1_3_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 682770985 665124480 [47] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 187809841373 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [47] := branch (takeCase (fun _ _ _ _ => wide 8733644473 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4575446526359 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [47] := branch (takeCase (fun _ _ _ _ => wide 2855070006955 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 219504395952197 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 54285072704395 52882717155840 [47] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_49 : safe 17164544995 17098583040 1 49 48 :=
  scan_sound 17164544995 17098583040 1 49 [(7,[]),(3,[]),(11200006651,[]),(5,[]),(3,[]),(175946259061,[]),(305,[]),(3,[]),(5,[]),(186582889277,[]),(3,[]),(90722757073,[]),(32491136831,[]),(3,[]),(7,[]),(395,[]),(3,[]),(271417622605,[]),(5,[]),(3,[]),(220382742991,[]),(7,[]),(3,[]),(5,[]),(204110606423,[]),(3,[]),(266520582187,[]),(65,[]),(3,[]),(273052601509,[]),(369441765491,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(333559204745,[]),(3,[]),(442933748605,[]),(7,[]),(3,[]),(115,[]),(83539045061,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_145 : safe 17164544995 17098583040 1 145 48 :=
  scan_sound 17164544995 17098583040 1 145 [(5,[]),(3,[]),(76555330651,[]),(95,[]),(3,[]),(5,[]),(21075511715,[]),(3,[]),(7,[]),(377544722333,[]),(3,[]),(45451140913,[]),(13,[]),(3,[]),(458747703475,[]),(5,[]),(3,[]),(88942850221,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(643472170441,[]),(16364703671,[]),(3,[]),(648558485131,[]),(564263237201,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(312856772813,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(742516806377,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(144738171001,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_241 : safe 17164544995 17098583040 1 241 48 :=
  scan_sound 17164544995 17098583040 1 241 [(601637152871,[]),(3,[]),(5,[]),(13,[]),(3,[]),(221363048245,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(692623703185,[]),(5,[]),(3,[]),(223941626131,[]),(333587446169,[]),(3,[]),(5,[]),(859516531931,[]),(3,[]),(235,[]),(204114567509,[]),(3,[]),(7,[]),(17,[]),(3,[]),(40121349355,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(966338191661,[]),(3,[]),(65,[]),(614932585391,[]),(3,[]),(816584977987,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(941109954437,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_337 : safe 17164544995 17098583040 1 337 48 :=
  scan_sound 17164544995 17098583040 1 337 [(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(118966537621,[]),(823432305251,[]),(3,[]),(1132513087831,[]),(5,[]),(3,[]),(1229150757361,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(1028514899771,[]),(3,[]),(13,[]),(95,[]),(3,[]),(824906912905,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(568599654803,[]),(3,[]),(40930696711,[]),(13,[]),(3,[]),(11,[]),(551549133071,[]),(3,[]),(7,[]),(5,[]),(3,[]),(682438170781,[]),(1204354184555,[]),(3,[]),(5,[]),(7,[]),(3,[]),(892994975545,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_433 : safe 17164544995 17098583040 1 433 48 :=
  scan_sound 17164544995 17098583040 1 433 [(437135990567,[]),(3,[]),(19,[]),(1179962557121,[]),(3,[]),(1277504087029,[]),(5,[]),(3,[]),(1359779719351,[]),(11,[]),(3,[]),(5,[]),(467906890943,[]),(3,[]),(947399340499,[]),(156845942873,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(339512761321,[]),(13,[]),(3,[]),(5,[]),(854462762609,[]),(3,[]),(189300340261,[]),(17,[]),(3,[]),(7,[]),(1318102571501,[]),(3,[]),(1568443719937,[]),(5,[]),(3,[]),(91946583811,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(946083842815,[]),(321254466629,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_529 : safe 17164544995 17098583040 1 529 48 :=
  scan_sound 17164544995 17098583040 1 529 [(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(130907394851,[]),(3,[]),(5,[]),(450774800669,[]),(3,[]),(19,[]),(7,[]),(3,[]),(1027275389491,[]),(13,[]),(3,[]),(235,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[]),(5,[]),(761806071095,[]),(3,[]),(7,[]),(11,[]),(3,[]),(432804354181,[]),(19,[]),(3,[]),(1235109264583,[]),(5,[]),(3,[]),(1993800866401,[]),(215,[]),(3,[]),(5,[]),(95,[]),(3,[]),(13,[]),(45642236459,[]),(3,[]),(692598373471,[]),(1457691946661,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_625 : safe 17164544995 17098583040 1 625 48 :=
  scan_sound 17164544995 17098583040 1 625 [(5,[]),(3,[]),(17,[]),(1976409668993,[]),(3,[]),(5,[]),(7,[]),(3,[]),(64337522551,[]),(115,[]),(3,[]),(376811446801,[]),(11,[]),(3,[]),(1695129860755,[]),(5,[]),(3,[]),(1621721889421,[]),(814956140123,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(53564966039,[]),(3,[]),(1274496464491,[]),(7,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13,[]),(2139780432557,[]),(3,[]),(5,[]),(17,[]),(3,[]),(65,[]),(19,[]),(3,[]),(7,[]),(1925245376651,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1129103774041,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_721 : safe 17164544995 17098583040 1 721 30 :=
  scan_sound 17164544995 17098583040 1 721 [(7,[]),(3,[]),(5,[]),(65,[]),(3,[]),(17,[]),(62737951715,[]),(3,[]),(11,[]),(1014418356701,[]),(3,[]),(1616773810033,[]),(5,[]),(3,[]),(7,[]),(235,[]),(3,[]),(5,[]),(1447699222715,[]),(3,[]),(68293590895,[]),(7,[]),(3,[]),(13,[]),(1495895137271,[]),(3,[]),(215,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_49 : safe 17164544995 17098583040 2 49 48 :=
  scan_sound 17164544995 17098583040 2 49 [(7,[]),(3,[]),(7010243229551,[]),(5,[]),(3,[]),(8110724488463,[]),(3965,[]),(3,[]),(5,[]),(1674771037823,[]),(3,[]),(17431284346151,[]),(7801427657543,[]),(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(8388850894439,[]),(7,[]),(3,[]),(5,[]),(10032591356855,[]),(3,[]),(18046722711887,[]),(33273816996071,[]),(3,[]),(65,[]),(37115597187167,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(22977925164023,[]),(3,[]),(46779204707327,[]),(7,[]),(3,[]),(44646458921927,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_145 : safe 17164544995 17098583040 2 145 48 :=
  scan_sound 17164544995 17098583040 2 145 [(5,[]),(3,[]),(55659499990319,[]),(65305945698695,[]),(3,[]),(5,[]),(1278955778879,[]),(3,[]),(7,[]),(95,[]),(3,[]),(49167216978023,[]),(13,[]),(3,[]),(22663117200095,[]),(5,[]),(3,[]),(71844501608735,[]),(13652028277871,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(78337464473207,[]),(3,[]),(95,[]),(8303810908199,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(147081215852855,[]),(3,[]),(85780030939199,[]),(85100591492687,[]),(3,[]),(17925828454535,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_241 : safe 17164544995 17098583040 2 241 48 :=
  scan_sound 17164544995 17098583040 2 241 [(89350780258007,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(139103937272567,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(174320994808535,[]),(3,[]),(5,[]),(95,[]),(3,[]),(35397077148647,[]),(165914314392143,[]),(3,[]),(7,[]),(17,[]),(3,[]),(220909418025167,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(138720605573159,[]),(3,[]),(215293521184127,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(211835411502191,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_337 : safe 17164544995 17098583040 2 337 19 :=
  scan_sound 17164544995 17098583040 2 337 [(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(162947347670759,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_3_49 : safe 17164544995 17098583040 3 49 33 :=
  scan_sound 17164544995 17098583040 3 49 [(7,[]),(3,[]),(5849647771027,[]),(5,[]),(3,[]),(246904336262461,[]),(305,[]),(3,[]),(5,[]),(736390327999253,[]),(3,[]),(983348772241441,[]),(65,[]),(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1873116846064831,[]),(7,[]),(3,[]),(5,[]),(937313500711703,[]),(3,[]),(2300486845313443,[]),(65,[]),(3,[]),(146183591465293,[]),(65,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_4_49 : safe 17164544995 17098583040 4 49 2 :=
  scan_sound 17164544995 17098583040 4 49 [(7,[]),(3,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 17164544995 17098583040 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=366) (join (join (join z_2_1_2_1_1_1_49 z_2_1_2_1_1_1_145) (join z_2_1_2_1_1_1_241 z_2_1_2_1_1_1_337)) (join (join z_2_1_2_1_1_1_433 z_2_1_2_1_1_1_529) (join z_2_1_2_1_1_1_625 z_2_1_2_1_1_1_721))) (by decide)
  · exact block (n:=163) (join (join z_2_1_2_1_1_2_49 z_2_1_2_1_1_2_145) (join z_2_1_2_1_1_2_241 z_2_1_2_1_1_2_337)) (by decide)
  · exact block (n:=33) z_2_1_2_1_1_3_49 (by decide)
  · exact block (n:=2) z_2_1_2_1_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 365203085 356220480 [47] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => wide 61121254969 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 258431572876249 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [47] := branch (takeCase (fun _ _ _ _ => wide 62703714917 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 951845944411 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [47] := branch (takeCase (fun _ _ _ _ => wide 3872168939951 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 271924542517633 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 29036201679095 28337347279920 [47] := branch (takeCase (fun _ _ _ _ => wide 208660630483085 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (capEnd (by decide))))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [47] := branch (takeCase (fun _ _ _ _ => wide 19163937313 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 643143683759 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [47] := branch (takeCase (fun _ _ _ _ => wide 2845040282851 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 140973918317453 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 15530991595795 15158373120000 [47] := branch (takeCase (fun _ _ _ _ => wide 120969770410537 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (capEnd (by decide)))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [47] := branch (takeCase (fun _ _ _ _ => wide 1056078336647 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 35372823237097 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [47] := branch (takeCase (fun _ _ _ _ => wide 73282902059285 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (capEnd (by decide))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [47] := branch (takeCase (fun _ _ _ _ => common 845 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 47] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 43, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_49 : safe 14179406735 14136477696 1 49 48 :=
  scan_sound 14179406735 14136477696 1 49 [(7,[]),(3,[]),(754202709983,[]),(5,[]),(3,[]),(55019908049,[]),(61,[]),(3,[]),(5,[]),(599562004729,[]),(3,[]),(21828130301,[]),(590174914003,[]),(3,[]),(7,[]),(165634975333,[]),(3,[]),(711529982153,[]),(5,[]),(3,[]),(146071282979,[]),(7,[]),(3,[]),(5,[]),(396642030859,[]),(3,[]),(1301903962703,[]),(13,[]),(3,[]),(837306358337,[]),(113303359735,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(1585188107321,[]),(7,[]),(3,[]),(23,[]),(71763582433,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_145 : safe 14179406735 14136477696 1 145 48 :=
  scan_sound 14179406735 14136477696 1 145 [(5,[]),(3,[]),(222163862207,[]),(19,[]),(3,[]),(5,[]),(1213002625639,[]),(3,[]),(7,[]),(1648298649049,[]),(3,[]),(2010395987933,[]),(13,[]),(3,[]),(199678243895,[]),(5,[]),(3,[]),(39932080553,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(814559467157,[]),(358878370027,[]),(3,[]),(2560182923567,[]),(510165665917,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(346084495177,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(983697962293,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(514687923077,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_241 : safe 14179406735 14136477696 1 241 48 :=
  scan_sound 14179406735 14136477696 1 241 [(84797225947,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1995193799057,[]),(11,[]),(3,[]),(43,[]),(7,[]),(3,[]),(2428551786941,[]),(5,[]),(3,[]),(77652411671,[]),(3528675110437,[]),(3,[]),(5,[]),(1207042437439,[]),(3,[]),(47,[]),(1483662350641,[]),(3,[]),(7,[]),(17,[]),(3,[]),(3077006096399,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(3117836122153,[]),(3,[]),(13,[]),(2429018620291,[]),(3,[]),(2664776485511,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2858627742625,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_337 : safe 14179406735 14136477696 1 337 48 :=
  scan_sound 14179406735 14136477696 1 337 [(169,[]),(3,[]),(11,[]),(7,[]),(3,[]),(3438285963377,[]),(578081932327,[]),(3,[]),(4926287399435,[]),(5,[]),(3,[]),(168756902813,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(1157888609311,[]),(3,[]),(13,[]),(95,[]),(3,[]),(4559018894933,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(88936287127,[]),(3,[]),(2394445443323,[]),(13,[]),(3,[]),(11,[]),(81557144419,[]),(3,[]),(7,[]),(5,[]),(3,[]),(189126202073,[]),(5006986983055,[]),(3,[]),(5,[]),(7,[]),(3,[]),(5269843749701,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_433 : safe 14179406735 14136477696 1 433 48 :=
  scan_sound 14179406735 14136477696 1 433 [(2665350632347,[]),(3,[]),(19,[]),(474445665325,[]),(3,[]),(3273332717393,[]),(5,[]),(3,[]),(308912926187,[]),(11,[]),(3,[]),(5,[]),(4755598671187,[]),(3,[]),(3913309159127,[]),(1457664153061,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(916941851189,[]),(13,[]),(3,[]),(5,[]),(4517798563357,[]),(3,[]),(4338765174209,[]),(17,[]),(3,[]),(7,[]),(764379210217,[]),(3,[]),(308631377261,[]),(5,[]),(3,[]),(62867917895,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(2398578527891,[]),(4966353582433,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_529 : safe 14179406735 14136477696 1 529 48 :=
  scan_sound 14179406735 14136477696 1 529 [(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(589071234535,[]),(3,[]),(5,[]),(2068671441241,[]),(3,[]),(19,[]),(7,[]),(3,[]),(2027928004535,[]),(13,[]),(3,[]),(47,[]),(5,[]),(3,[]),(95,[]),(13,[]),(3,[]),(5,[]),(1278300944491,[]),(3,[]),(7,[]),(11,[]),(3,[]),(3199747922081,[]),(19,[]),(3,[]),(2469512280251,[]),(5,[]),(3,[]),(1094612509517,[]),(43,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(4877560581199,[]),(3,[]),(3814686831731,[]),(333831689281,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_625 : safe 14179406735 14136477696 1 625 48 :=
  scan_sound 14179406735 14136477696 1 625 [(5,[]),(3,[]),(17,[]),(1862825523181,[]),(3,[]),(5,[]),(7,[]),(3,[]),(2137312611755,[]),(23,[]),(3,[]),(8801008994621,[]),(11,[]),(3,[]),(737816565911,[]),(5,[]),(3,[]),(1124946810377,[]),(1018845056191,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(362961544267,[]),(3,[]),(1903384449935,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(6769994582953,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(1492557450031,[]),(3,[]),(23,[]),(5,[]),(3,[]),(557076138725,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_721 : safe 14179406735 14136477696 1 721 48 :=
  scan_sound 14179406735 14136477696 1 721 [(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(6029692409767,[]),(3,[]),(11,[]),(1435639290649,[]),(3,[]),(9429651469085,[]),(5,[]),(3,[]),(7,[]),(47,[]),(3,[]),(5,[]),(5135810938783,[]),(3,[]),(9354960515651,[]),(7,[]),(3,[]),(13,[]),(1137124866091,[]),(3,[]),(43,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(7812849179785,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2042286467123,[]),(3226213188097,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_817 : safe 14179406735 14136477696 1 817 48 :=
  scan_sound 14179406735 14136477696 1 817 [(19,[]),(3,[]),(3694762690271,[]),(9232539270061,[]),(3,[]),(23,[]),(1597125796999,[]),(3,[]),(7,[]),(5,[]),(3,[]),(2132529464573,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(8725796891263,[]),(3,[]),(13,[]),(215,[]),(3,[]),(9510157806005,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(1421798103031,[]),(3,[]),(11085784588379,[]),(13,[]),(3,[]),(7826502794477,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(937802257633,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_913 : safe 14179406735 14136477696 1 913 39 :=
  scan_sound 14179406735 14136477696 1 913 [(11,[]),(3,[]),(7,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(621512464715,[]),(7,[]),(3,[]),(5,[]),(4431214430899,[]),(3,[]),(5982684019511,[]),(23,[]),(3,[]),(1580861716649,[]),(13,[]),(3,[]),(10249845710339,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(11143895463805,[]),(3,[]),(4769971229729,[]),(7,[]),(3,[]),(1093119141947,[]),(11,[]),(3,[]),(11443063532237,[]),(5,[]),(3,[]),(23,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_49 : safe 14179406735 14136477696 2 49 48 :=
  scan_sound 14179406735 14136477696 2 49 [(7,[]),(3,[]),(31524439024195,[]),(5,[]),(3,[]),(12054076786531,[]),(793,[]),(3,[]),(5,[]),(49939620885523,[]),(3,[]),(18629795777947,[]),(37671534177595,[]),(3,[]),(7,[]),(43,[]),(3,[]),(19,[]),(5,[]),(3,[]),(101771732552155,[]),(7,[]),(3,[]),(5,[]),(14026017598699,[]),(3,[]),(92852597807779,[]),(124083191656027,[]),(3,[]),(13,[]),(98365374830707,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(16970046657427,[]),(7,[]),(3,[]),(173193018932155,[]),(13,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_145 : safe 14179406735 14136477696 2 145 48 :=
  scan_sound 14179406735 14136477696 2 145 [(5,[]),(3,[]),(49612747939075,[]),(40596328070779,[]),(3,[]),(5,[]),(137505321049555,[]),(3,[]),(7,[]),(19,[]),(3,[]),(40533362794459,[]),(13,[]),(3,[]),(71131742574835,[]),(5,[]),(3,[]),(247588230896179,[]),(190522246146883,[]),(3,[]),(5,[]),(11,[]),(3,[]),(169,[]),(54881936515243,[]),(3,[]),(19,[]),(539794658545819,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(185410655412331,[]),(3,[]),(64117609118419,[]),(522347686030243,[]),(3,[]),(103915135399291,[]),(5,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_241 : safe 14179406735 14136477696 2 241 48 :=
  scan_sound 14179406735 14136477696 2 241 [(107174385766795,[]),(3,[]),(5,[]),(13,[]),(3,[]),(43,[]),(11,[]),(3,[]),(879567940086571,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(129065551797643,[]),(3,[]),(5,[]),(19,[]),(3,[]),(351957155536219,[]),(397324085702563,[]),(3,[]),(7,[]),(17,[]),(3,[]),(660999921305635,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(43,[]),(3,[]),(19,[]),(322651862377627,[]),(3,[]),(1102383780204307,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(828380988663619,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_337 : safe 14179406735 14136477696 2 337 28 :=
  scan_sound 14179406735 14136477696 2 337 [(43,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(1329239291974747,[]),(19,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(13,[]),(3,[]),(13,[]),(1534300338127075,[]),(3,[]),(990418956575275,[]),(5,[]),(3,[]),(495241309277923,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_49 : safe 14179406735 14136477696 3 49 35 :=
  scan_sound 14179406735 14136477696 3 49 [(7,[]),(3,[]),(17788225052567,[]),(5,[]),(3,[]),(532536375755513,[]),(61,[]),(3,[]),(5,[]),(338113251659761,[]),(3,[]),(4322147189470733,[]),(65,[]),(3,[]),(7,[]),(1249745219878021,[]),(3,[]),(65,[]),(5,[]),(3,[]),(529188436770131,[]),(7,[]),(3,[]),(5,[]),(964762164605131,[]),(3,[]),(8306054350420583,[]),(65,[]),(3,[]),(2243676386919881,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_4_49 : safe 14179406735 14136477696 4 49 3 :=
  scan_sound 14179406735 14136477696 4 49 [(7,[]),(3,[]),(30954593818401307,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 14179406735 14136477696 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=471) (join (join (join z_2_2_1_1_1_1_49 z_2_2_1_1_1_1_145) (join z_2_2_1_1_1_1_241 (join z_2_2_1_1_1_1_337 z_2_2_1_1_1_1_433))) (join (join z_2_2_1_1_1_1_529 z_2_2_1_1_1_1_625) (join z_2_2_1_1_1_1_721 (join z_2_2_1_1_1_1_817 z_2_2_1_1_1_1_913)))) (by decide)
  · exact block (n:=172) (join (join z_2_2_1_1_1_2_49 z_2_2_1_1_1_2_145) (join z_2_2_1_1_1_2_241 z_2_2_1_1_1_2_337)) (by decide)
  · exact block (n:=35) z_2_2_1_1_1_3_49 (by decide)
  · exact block (n:=3) z_2_2_1_1_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 301689505 294509952 [47] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 68785566533 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1077374670610853 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [47] := branch (takeCase (fun _ _ _ _ => wide 575461990657 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 25609055688527 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [47] := branch (takeCase (fun _ _ _ _ => wide 4467949842307 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23683304743661 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 23986427474035 23428273375008 [47] := branch (takeCase (fun _ _ _ _ => wide 388207138061833 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [47] := branch (takeCase (fun _ _ _ _ => wide 43796083469 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 13753555229779 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [47] := branch (takeCase (fun _ _ _ _ => wide 4411258657895 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 110737541301913 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 12829949579135 12554100266400 [47] := branch (takeCase (fun _ _ _ _ => wide 33434444540789 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [47] := branch (takeCase (fun _ _ _ _ => wide 245681589115 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 61976387337845 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [47] := branch (takeCase (fun _ _ _ _ => wide 11664766033393 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [47] := branch (takeCase (fun _ _ _ _ => wide 160572564993341 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 47] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 43, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [47] := branch (takeCase (fun _ _ _ _ => wide 37247030665 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1375736056775 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [47] := branch (takeCase (fun _ _ _ _ => wide 2061367595803 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 16975980887765 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 10598654000155 10353454848000 [47] := branch (takeCase (fun _ _ _ _ => wide 67390571638993 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [47] := branch (takeCase (fun _ _ _ _ => wide 476880728927 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 28599037874641 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [47] := branch (takeCase (fun _ _ _ _ => wide 33438017579933 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [47] := branch (takeCase (fun _ _ _ _ => wide 13021169361913 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 47] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [47] := branch (takeCase (fun _ _ _ _ => wide 82029973363 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 24420001324157 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [47] := branch (takeCase (fun _ _ _ _ => wide 14367053562841 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [47] := branch (takeCase (fun _ _ _ _ => wide 75075054594053 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 47] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4_3_1 : certified 57613343080345 56356782831360 [47] := branch (takeCase (fun _ _ _ _ => wide 448709253875011 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [43, 47] := branch (takeCase row_2_4_3_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (capEnd (by decide)))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [47] := branch (takeCase (fun _ _ _ _ => wide 9446113586977 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 47] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5_2_1 : certified 47593631240285 46551960987840 [47] := branch (takeCase (fun _ _ _ _ => wide 97703164445063 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [43, 47] := branch (takeCase row_2_5_2_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (capEnd (by decide))))

private lemma row_2_6_1_1 : certified 39316477981105 38386427916672 [47] := branch (takeCase (fun _ _ _ _ => wide 995821398291067 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [43, 47] := branch (takeCase row_2_6_1_1 (capEnd (by decide)))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 43, 47] := branch (takeCase row_2_6_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 43, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_49 : safe 9701699345 9650995200 1 49 48 :=
  scan_sound 9701699345 9650995200 1 49 [(7,[]),(3,[]),(79526998913,[]),(5,[]),(3,[]),(8822542031,[]),(70173077209,[]),(3,[]),(5,[]),(35771394727,[]),(3,[]),(72577572899,[]),(58320483853,[]),(3,[]),(7,[]),(149277118651,[]),(3,[]),(76316740823,[]),(5,[]),(3,[]),(108648016061,[]),(7,[]),(3,[]),(5,[]),(9584867797,[]),(3,[]),(39324018449,[]),(65,[]),(3,[]),(190380344927,[]),(33462866281,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(9448504267,[]),(3,[]),(119255017319,[]),(7,[]),(3,[]),(115,[]),(96505464511,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_145 : safe 9701699345 9650995200 1 145 48 :=
  scan_sound 9701699345 9650995200 1 145 [(5,[]),(3,[]),(214131317921,[]),(95,[]),(3,[]),(5,[]),(108234704377,[]),(3,[]),(7,[]),(2719766983,[]),(3,[]),(188416053827,[]),(13,[]),(3,[]),(136292992553,[]),(5,[]),(3,[]),(69548380151,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(252054453899,[]),(112528372213,[]),(3,[]),(116808168497,[]),(188458007971,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(350268708439,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(55791207403,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(73894131611,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_241 : safe 9701699345 9650995200 1 241 48 :=
  scan_sound 9701699345 9650995200 1 241 [(172834321669,[]),(3,[]),(5,[]),(13,[]),(3,[]),(288789127439,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(202778614883,[]),(5,[]),(3,[]),(327198708041,[]),(96507650299,[]),(3,[]),(5,[]),(39173123617,[]),(3,[]),(235,[]),(131592355183,[]),(3,[]),(7,[]),(17,[]),(3,[]),(395695262033,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(183121672567,[]),(3,[]),(65,[]),(39860009053,[]),(3,[]),(300268806617,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(318218543359,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_337 : safe 9701699345 9650995200 1 337 48 :=
  scan_sound 9701699345 9650995200 1 337 [(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(206357061167,[]),(74827992121,[]),(3,[]),(405635302613,[]),(5,[]),(3,[]),(585348595331,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(219140603713,[]),(3,[]),(13,[]),(95,[]),(3,[]),(489523054283,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(539034467017,[]),(3,[]),(74741912549,[]),(13,[]),(3,[]),(11,[]),(517707117181,[]),(3,[]),(7,[]),(5,[]),(3,[]),(101023009991,[]),(549330414289,[]),(3,[]),(5,[]),(7,[]),(3,[]),(692962400219,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_433 : safe 9701699345 9650995200 1 433 48 :=
  scan_sound 9701699345 9650995200 1 433 [(474203440453,[]),(3,[]),(19,[]),(129220788211,[]),(3,[]),(335905510223,[]),(5,[]),(3,[]),(649474047221,[]),(11,[]),(3,[]),(5,[]),(289241284237,[]),(3,[]),(449504739209,[]),(466573201723,[]),(3,[]),(65,[]),(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(146153852651,[]),(13,[]),(3,[]),(5,[]),(229204900867,[]),(3,[]),(332928580319,[]),(17,[]),(3,[]),(7,[]),(779543865271,[]),(3,[]),(671132419763,[]),(5,[]),(3,[]),(284750534681,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(686023402829,[]),(798746909503,[]),(3,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_529 : safe 9701699345 9650995200 1 529 23 :=
  scan_sound 9701699345 9650995200 1 529 [(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(142876390009,[]),(3,[]),(5,[]),(394556950087,[]),(3,[]),(19,[]),(7,[]),(3,[]),(958618198697,[]),(13,[]),(3,[]),(235,[]),(5,[]),(3,[]),(95,[]),(65,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_49 : safe 9701699345 9650995200 2 49 48 :=
  scan_sound 9701699345 9650995200 2 49 [(7,[]),(3,[]),(1511389603741,[]),(5,[]),(3,[]),(941792228989,[]),(65,[]),(3,[]),(5,[]),(2452117153741,[]),(3,[]),(6432064817989,[]),(7545206607781,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(6008412241669,[]),(7,[]),(3,[]),(5,[]),(6339091348981,[]),(3,[]),(11300156744509,[]),(7199820661381,[]),(3,[]),(65,[]),(17123049557869,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(15389232176821,[]),(3,[]),(1341647224909,[]),(7,[]),(3,[]),(2448930357541,[]),(65,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_145 : safe 9701699345 9650995200 2 145 48 :=
  scan_sound 9701699345 9650995200 2 145 [(5,[]),(3,[]),(23915670514909,[]),(16248523171429,[]),(3,[]),(5,[]),(3317644236301,[]),(3,[]),(7,[]),(95,[]),(3,[]),(46771191716101,[]),(13,[]),(3,[]),(4533397241581,[]),(5,[]),(3,[]),(18616586767789,[]),(50361459973789,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(17336320690741,[]),(3,[]),(95,[]),(69376209418309,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(53347368231541,[]),(3,[]),(28933521139981,[]),(91716768557629,[]),(3,[]),(6187620765541,[]),(5,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_241 : safe 9701699345 9650995200 2 241 48 :=
  scan_sound 9701699345 9650995200 2 241 [(33619282163029,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(120249527320501,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(63776461457749,[]),(3,[]),(5,[]),(95,[]),(3,[]),(74655213263749,[]),(30340568010301,[]),(3,[]),(7,[]),(17,[]),(3,[]),(105843070442941,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(1595711276101,[]),(3,[]),(110542344139981,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(160624795402909,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_337 : safe 9701699345 9650995200 2 337 47 :=
  scan_sound 9701699345 9650995200 2 337 [(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(150474216201349,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[]),(65,[]),(3,[]),(13,[]),(98278817350909,[]),(3,[]),(171687201147061,[]),(5,[]),(3,[]),(279182632398589,[]),(17,[]),(3,[]),(5,[]),(214502242683181,[]),(3,[]),(158880366347029,[]),(13,[]),(3,[]),(11,[]),(21710502268549,[]),(3,[]),(7,[]),(5,[]),(3,[]),(65,[]),(280077142205629,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_49 : safe 9701699345 9650995200 3 49 40 :=
  scan_sound 9701699345 9650995200 3 49 [(7,[]),(3,[]),(9322279487177,[]),(5,[]),(3,[]),(165738370166951,[]),(170579448531409,[]),(3,[]),(5,[]),(458084873092783,[]),(3,[]),(624859538229779,[]),(65,[]),(3,[]),(7,[]),(732080423046811,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1250931414924941,[]),(7,[]),(3,[]),(5,[]),(1484553276093973,[]),(3,[]),(283909582695929,[]),(65,[]),(3,[]),(1798834296991703,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1880473387189963,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_4_49 : safe 9701699345 9650995200 4 49 5 :=
  scan_sound 9701699345 9650995200 4 49 [(7,[]),(3,[]),(5235388502369989,[]),(5,[]),(3,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 9701699345 9650995200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=263) (join (join z_3_1_1_1_1_1_49 (join z_3_1_1_1_1_1_145 z_3_1_1_1_1_1_241)) (join z_3_1_1_1_1_1_337 (join z_3_1_1_1_1_1_433 z_3_1_1_1_1_1_529))) (by decide)
  · exact block (n:=191) (join (join z_3_1_1_1_1_2_49 z_3_1_1_1_1_2_145) (join z_3_1_1_1_1_2_241 z_3_1_1_1_1_2_337)) (by decide)
  · exact block (n:=40) z_3_1_1_1_1_3_49 (by decide)
  · exact block (n:=5) z_3_1_1_1_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 206419135 201062400 [47] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 329817947 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 109276605002363 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [47] := branch (takeCase (fun _ _ _ _ => wide 48143551903 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1990913761169 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [47] := branch (takeCase (fun _ _ _ _ => wide 66110806621 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 31409535233843 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 16411766166445 15994518489600 [47] := branch (takeCase (fun _ _ _ _ => wide 72765049480087 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (capEnd (by decide))))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [47] := branch (takeCase (fun _ _ _ _ => wide 26666973203 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1789227405149 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [47] := branch (takeCase (fun _ _ _ _ => wide 1079538598841 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9381502565143 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [47] := branch (takeCase (fun _ _ _ _ => wide 26156896538027 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [47] := branch (takeCase (fun _ _ _ _ => wide 901646240101 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 31395433498283 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [47] := branch (takeCase (fun _ _ _ _ => wide 27051671749807 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [47] := branch (takeCase (fun _ _ _ _ => wide 6797783458787 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 47] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1_5_1 : certified 57764537157535 56372066150400 [47] := branch (takeCase (fun _ _ _ _ => common 845 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [43, 47] := branch (takeCase row_3_1_5_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 43, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (capEnd (by decide)))))))

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [47] := branch (takeCase (fun _ _ _ _ => wide 14276040727 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 745440016025 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [47] := branch (takeCase (fun _ _ _ _ => wide 730684835269 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 41638718799179 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [47] := branch (takeCase (fun _ _ _ _ => wide 53481929681359 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [47] := branch (takeCase (fun _ _ _ _ => wide 464645791745 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8558235946063 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [47] := branch (takeCase (fun _ _ _ _ => wide 28254820843139 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [47] := branch (takeCase (fun _ _ _ _ => wide 3197235130279 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 47] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2_4_1 : certified 47718530695355 46690769590080 [47] := branch (takeCase (fun _ _ _ _ => wide 121657030628081 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [43, 47] := branch (takeCase row_3_2_4_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (capEnd (by decide))))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [47] := branch (takeCase (fun _ _ _ _ => wide 237439488109 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7548632520227 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [47] := branch (takeCase (fun _ _ _ _ => wide 12554262023623 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [47] := branch (takeCase (fun _ _ _ _ => wide 11807755936283 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 47] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3_3_1 : certified 39419655791815 38575832064000 [47] := branch (takeCase (fun _ _ _ _ => wide 324218725469341 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [43, 47] := branch (takeCase row_3_3_3_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (capEnd (by decide)))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [47] := branch (takeCase (fun _ _ _ _ => wide 9321826467199 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 47] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4_2_1 : certified 32564063480195 31864718079040 [47] := branch (takeCase (fun _ _ _ _ => wide 263279826136793 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [43, 47] := branch (takeCase row_3_4_2_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (capEnd (by decide))))

private lemma row_3_5_1_1 : certified 26900748092335 26275437619200 [47] := branch (takeCase (fun _ _ _ _ => wide 60526598763109 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [43, 47] := branch (takeCase row_3_5_1_1 (capEnd (by decide)))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 43, 47] := branch (takeCase row_3_5_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (capEnd (by decide)))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [47] := branch (takeCase (fun _ _ _ _ => wide 4872715849 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1025851954439 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [47] := branch (takeCase (fun _ _ _ _ => wide 936062600539 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4112391068309 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [47] := branch (takeCase (fun _ _ _ _ => wide 27838583676817 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [47] := branch (takeCase (fun _ _ _ _ => wide 427572436127 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 19594384534289 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [47] := branch (takeCase (fun _ _ _ _ => wide 6142708693853 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [47] := branch (takeCase (fun _ _ _ _ => wide 3597899743417 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 47] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1_4_1 : certified 32649521002085 31863497251520 [47] := branch (takeCase (fun _ _ _ _ => wide 5054598173615 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [43, 47] := branch (takeCase row_4_1_4_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (capEnd (by decide))))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [47] := branch (takeCase (fun _ _ _ _ => wide 1212663819187 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 41071477093565 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [47] := branch (takeCase (fun _ _ _ _ => wide 96217690229401 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [47] := branch (takeCase (fun _ _ _ _ => wide 43950011243717 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1261656536600587 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 50424685555205 49362262599636 [47] := branch (takeCase (fun _ _ _ _ => wide 372473437719311 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (capEnd (by decide))))

private lemma row_4_2_3_1 : certified 26971343436505 26391197733120 [47] := branch (takeCase (fun _ _ _ _ => wide 97975695797635 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [43, 47] := branch (takeCase row_4_2_3_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (capEnd (by decide)))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [47] := branch (takeCase (fun _ _ _ _ => wide 930207013345 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 250533240034031 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 41655175023865 40709405387520 [47] := branch (takeCase (fun _ _ _ _ => wide 4808397433891 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (capEnd (by decide))))

private lemma row_4_3_2_1 : certified 22280675012765 21802721691520 [47] := branch (takeCase (fun _ _ _ _ => wide 23325935681735 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [43, 47] := branch (takeCase row_4_3_2_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (capEnd (by decide))))

private lemma row_4_4_1_1 : certified 18405775010545 17978505181824 [47] := branch (takeCase (fun _ _ _ _ => wide 794567698627771 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [43, 47] := branch (takeCase row_4_4_1_1 (capEnd (by decide)))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 43, 47] := branch (takeCase row_4_4_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (capEnd (by decide))))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [47] := branch (takeCase (fun _ _ _ _ => wide 249498889261 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2503831911011 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [47] := branch (takeCase (fun _ _ _ _ => wide 583402840327 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [47] := branch (takeCase (fun _ _ _ _ => wide 5111502840923 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 137575423992085 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 34501100643035 33685617278880 [47] := branch (takeCase (fun _ _ _ _ => wide 306397895164049 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (capEnd (by decide))))

private lemma row_5_1_3_1 : certified 18454077088135 18009786009600 [47] := branch (takeCase (fun _ _ _ _ => wide 156913582713949 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [43, 47] := branch (takeCase row_5_1_3_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (capEnd (by decide)))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [47] := branch (takeCase (fun _ _ _ _ => wide 25835623508671 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1193942280850289 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 28500909226855 27850025714112 [47] := branch (takeCase (fun _ _ _ _ => wide 202979255829949 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (capEnd (by decide))))

private lemma row_5_2_2_1 : certified 15244672377155 14915628316512 [47] := branch (takeCase (fun _ _ _ _ => wide 605844772388249 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [43, 47] := branch (takeCase row_5_2_2_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (capEnd (by decide))))

private lemma row_5_3_1_1 : certified 12593425007215 12301023651840 [47] := branch (takeCase (fun _ _ _ _ => wide 24452357240869 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [43, 47] := branch (takeCase row_5_3_1_1 (capEnd (by decide)))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 43, 47] := branch (takeCase row_5_3_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (capEnd (by decide)))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [47] := branch (takeCase (fun _ _ _ _ => wide 4100687615137 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 91207962777647 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 19500622102585 19005270526080 [47] := branch (takeCase (fun _ _ _ _ => wide 135608063958115 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (capEnd (by decide))))

private lemma row_6_1_2_1 : certified 10430565310685 10178645942080 [47] := branch (takeCase (fun _ _ _ _ => wide 21743351535623 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [43, 47] := branch (takeCase row_6_1_2_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (capEnd (by decide))))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [47] := branch (takeCase (fun _ _ _ _ => wide 113266511177467 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 47] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 47] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [47] := branch (takeCase (fun _ _ _ _ => wide 53378519666149 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 47] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 47] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 47] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 43, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
private def start : Finset ℕ := {1,3,5,13,15,19,23,39,43,47}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 208 at hi
  have u : i ≤ 177 := by omega
  interval_cases i
  · exact ⟨{3,5,23},by decide,by decide⟩
  · exact ⟨{13,19},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{15,19},by decide,by decide⟩
  · exact ⟨{1,15,19},by decide,by decide⟩
  · exact ⟨{13,23},by decide,by decide⟩
  · exact ⟨{1,13,23},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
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
  · exact ⟨{1,13,43},by decide,by decide⟩
  · exact ⟨{15,43},by decide,by decide⟩
  · exact ⟨{1,15,43},by decide,by decide⟩
  · exact ⟨{13,47},by decide,by decide⟩
  · exact ⟨{1,13,47},by decide,by decide⟩
  · exact ⟨{15,47},by decide,by decide⟩
  · exact ⟨{1,15,47},by decide,by decide⟩
  · exact ⟨{1,3,13,47},by decide,by decide⟩
  · exact ⟨{3,15,47},by decide,by decide⟩
  · exact ⟨{19,47},by decide,by decide⟩
  · exact ⟨{1,19,47},by decide,by decide⟩
  · exact ⟨{1,5,15,47},by decide,by decide⟩
  · exact ⟨{3,19,47},by decide,by decide⟩
  · exact ⟨{23,47},by decide,by decide⟩
  · exact ⟨{1,23,47},by decide,by decide⟩
  · exact ⟨{1,5,19,47},by decide,by decide⟩
  · exact ⟨{3,23,47},by decide,by decide⟩
  · exact ⟨{1,3,23,47},by decide,by decide⟩
  · exact ⟨{5,23,47},by decide,by decide⟩
  · exact ⟨{1,5,23,47},by decide,by decide⟩
  · exact ⟨{15,19,43},by decide,by decide⟩
  · exact ⟨{1,15,19,43},by decide,by decide⟩
  · exact ⟨{13,19,47},by decide,by decide⟩
  · exact ⟨{1,13,19,47},by decide,by decide⟩
  · exact ⟨{15,19,47},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{1,39,43},by decide,by decide⟩
  · exact ⟨{1,13,23,47},by decide,by decide⟩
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
  · exact ⟨{1,5,43,47},by decide,by decide⟩
  · exact ⟨{15,39,43},by decide,by decide⟩
  · exact ⟨{1,15,39,43},by decide,by decide⟩
  · exact ⟨{13,39,47},by decide,by decide⟩
  · exact ⟨{1,13,39,47},by decide,by decide⟩
  · exact ⟨{15,39,47},by decide,by decide⟩
  · exact ⟨{1,15,39,47},by decide,by decide⟩
  · exact ⟨{13,43,47},by decide,by decide⟩
  · exact ⟨{1,13,43,47},by decide,by decide⟩
  · exact ⟨{15,43,47},by decide,by decide⟩
  · exact ⟨{1,15,43,47},by decide,by decide⟩
  · exact ⟨{1,3,13,43,47},by decide,by decide⟩
  · exact ⟨{3,15,43,47},by decide,by decide⟩
  · exact ⟨{19,43,47},by decide,by decide⟩
  · exact ⟨{1,19,43,47},by decide,by decide⟩
  · exact ⟨{1,5,15,43,47},by decide,by decide⟩
  · exact ⟨{3,19,43,47},by decide,by decide⟩
  · exact ⟨{23,43,47},by decide,by decide⟩
  · exact ⟨{1,23,43,47},by decide,by decide⟩
  · exact ⟨{1,5,19,43,47},by decide,by decide⟩
  · exact ⟨{3,23,43,47},by decide,by decide⟩
  · exact ⟨{1,3,23,43,47},by decide,by decide⟩
  · exact ⟨{5,23,43,47},by decide,by decide⟩
  · exact ⟨{1,5,23,43,47},by decide,by decide⟩
  · exact ⟨{15,19,39,47},by decide,by decide⟩
  · exact ⟨{1,15,19,39,47},by decide,by decide⟩
  · exact ⟨{13,19,43,47},by decide,by decide⟩
  · exact ⟨{1,13,19,43,47},by decide,by decide⟩
  · exact ⟨{15,19,43,47},by decide,by decide⟩
  · exact ⟨{1,15,19,43,47},by decide,by decide⟩
  · exact ⟨{13,23,43,47},by decide,by decide⟩
  · exact ⟨{1,13,23,43,47},by decide,by decide⟩
  · exact ⟨{15,23,43,47},by decide,by decide⟩
  · exact ⟨{39,43,47},by decide,by decide⟩
  · exact ⟨{1,39,43,47},by decide,by decide⟩
  · exact ⟨{3,15,23,43,47},by decide,by decide⟩
  · exact ⟨{3,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,39,43,47},by decide,by decide⟩
  · exact ⟨{5,39,43,47},by decide,by decide⟩
  · exact ⟨{1,5,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,19,23,43,47},by decide,by decide⟩
  · exact ⟨{3,5,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,5,39,43,47},by decide,by decide⟩
  · exact ⟨{15,19,23,39,43},by decide,by decide⟩
  · exact ⟨{1,15,19,23,39,43},by decide,by decide⟩
  · exact ⟨{13,15,23,43,47},by decide,by decide⟩
  · exact ⟨{13,39,43,47},by decide,by decide⟩
  · exact ⟨{1,13,39,43,47},by decide,by decide⟩
  · exact ⟨{15,39,43,47},by decide,by decide⟩
  · exact ⟨{1,15,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,13,39,43,47},by decide,by decide⟩
  · exact ⟨{3,15,39,43,47},by decide,by decide⟩
  · exact ⟨{19,39,43,47},by decide,by decide⟩
  · exact ⟨{1,19,39,43,47},by decide,by decide⟩
  · exact ⟨{1,5,15,39,43,47},by decide,by decide⟩
  · exact ⟨{3,19,39,43,47},by decide,by decide⟩
  · exact ⟨{23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,5,19,39,43,47},by decide,by decide⟩
  · exact ⟨{3,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,23,39,43,47},by decide,by decide⟩
  · exact ⟨{5,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,5,23,39,43,47},by decide,by decide⟩
  · exact ⟨{3,13,15,19,23,39,47},by decide,by decide⟩
  · exact ⟨{3,5,23,39,43,47},by decide,by decide⟩
  · exact ⟨{13,19,39,43,47},by decide,by decide⟩
  · exact ⟨{1,13,19,39,43,47},by decide,by decide⟩
  · exact ⟨{15,19,39,43,47},by decide,by decide⟩
  · exact ⟨{1,15,19,39,43,47},by decide,by decide⟩
  · exact ⟨{13,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,13,23,39,43,47},by decide,by decide⟩
  · exact ⟨{15,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,15,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,13,23,39,43,47},by decide,by decide⟩
  · exact ⟨{3,15,23,39,43,47},by decide,by decide⟩
  · exact ⟨{19,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,19,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39,43,47},by decide,by decide⟩
  · exact ⟨{3,19,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,3,19,23,39,43,47},by decide,by decide⟩
  · exact ⟨{5,19,23,39,43,47},by decide,by decide⟩
  · exact ⟨{1,5,19,23,39,43,47},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 47, 57, 65, 69, 95, 115, 129, 141, 195, 215, 235, 247, 285, 299, 345, 437, 559, 611, 645, 705, 741, 817, 893, 897, 989, 1081, 1235, 1311, 1495, 1677, 1833, 2021, 2185, 2451, 2679, 2795, 2967, 3055, 3243, 3705, 4085, 4465, 4485, 4945, 5405, 5681, 6063, 6555, 8385, 9165, 10105, 10621, 11609, 12255, 12857, 13395, 14053, 14835, 16215, 17043, 18791, 20539, 26273, 28405, 30315, 31863, 34827, 38399, 38571, 42159, 46483, 53105, 56373, 58045, 61617, 64285, 70265, 78819, 85215, 93955, 102695, 115197, 131365, 139449, 159315, 174135, 191995, 192855, 210795, 232415, 244283, 267007, 281865, 308085, 394095, 499187, 575985, 604279, 697245, 732849, 801021, 883177, 1221415, 1335035, 1497561, 1812837, 2495935, 2649531, 3021395, 3664245, 4005105, 4415885, 7487805, 9064185, 11481301, 13247655, 34443903, 57406505]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 172219515 39 31 168403845 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*43^g*47^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*43^g*47^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 47 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 172219515 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 47))
  have ml : 49^3 ≤ m := by
    change 49*(49*49) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 49 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 49 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 49^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 49) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 172219515*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*43^g*47^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)), base, sigSum (by norm_num : Nat.Prime 13), sigSum (by norm_num : Nat.Prime 19), sigSum (by norm_num : Nat.Prime 23), sigSum (by norm_num : Nat.Prime 43), sigSum (by norm_num : Nat.Prime 47)]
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
    have lim : 3*N*49^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*47^(h-1)*m
  have en : 3*N*m = 172219515*M := by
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
  have pq : 49*49 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (34443903*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 172219515*M = 34443903*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (34443903*M) := (show Odd 34443903 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 47 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (47, 1, false)] 49 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*47^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := caseJ
