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
    73 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 73 n)
    (cap : 10^21 ≤ 3*(N*(73+2*n)^a)*(73+2*n)^2 ∨
      D*(73+2*n)^3 ≤ N*(72+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 73+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (72+2*n) (by omega)
      rw [show 72+2*n+1 = 73+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (72+2*n)^3*z) eq
      have pos : 0 < (72+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-36) (by omega)
  rw [show 73+2*(k-36)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*73^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*73^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*73^3) :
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
private lemma z_1_1_1_1_1_1_73 : safe 74506315 73328640 1 73 48 :=
  scan_sound 74506315 73328640 1 73 [(321484151,[(59,0),(2020202,2070502),(5,0),(2020202,2070502),(3041304,4070704),(2020202,2070702),(4030305,5070503),(5,0),(5040903,3070503),(13,0),(3130416,8070713),(2020202,2070502),(5,0),(2020202,2070502),(17,0),(2020202,2070702),(3040704,4070504),(5,0),(4030305,5070503),(23,0),(7041703,3070703),(19,0),(5,0),(2020202,2070502),(5030304,4070703),(2020202,2070702),(4050403,3070503),(5,0),(71,0),(2020202,2070702),(4030307,7070703),(17,0),(5,0),(2020202,2070502),(3050409,5070707),(13,0),(41,0),(5,0),(29,0),(2020202,2070702),(19,0),(2020202,2070502),(5,0),(2020202,2070502),(5040703,3070703),(47,0),(3050405,5070507),(5,0),(13,0),(2020202,2070702),(4190403,3070703),(2020202,2070502),(5,0),(2020202,2070502),(4030307,5070703),(2020202,2070702)]),(3,[]),(7,[]),(478625633,[(2020202,2070402),(3050705,5070408),(2020202,2070402),(13,0),(23,0),(5050503,3070403),(19,0),(3040404,4070404),(53,0),(5030305,5070403),(67,0),(4040403,3070403),(2020202,2070402),(3110905,5070405),(2020202,2070402),(71,0),(13,0),(37,0),(2020202,2070402),(3040404,4070404),(2020202,2070402),(29,0),(2020202,2070402),(4040403,3070403),(2020202,2070402),(19,0),(2020202,2070402),(23,0),(2020202,2070402),(13,0),(2020202,2070402),(3040404,4070404),(41,0),(17,0),(2020202,2070402),(4040403,3070403),(2020202,2070402),(3090509,13070413),(2020202,2070402),(4030304,4070403),(2020202,2070402),(61,0),(13,0),(3040404,4070404),(19,0),(5030307,5070403),(2020202,2070402),(4040403,3070403)]),(3,[]),(158004085,[(29,0),(2020202,2090302),(4040404,4090304),(19,0),(5,0),(47,0),(3030303,3090303),(17,0),(7051305,5090307),(5,0),(3030303,3090303),(2020202,2090302),(23,0),(2020202,2090302),(5,0),(2020202,2090302),(3030303,3090303),(2020202,2090302),(3030303,3090303),(5,0),(37,0),(2020202,2090302),(13,0),(2020202,2090302),(5,0),(2020202,2090302),(4040404,4090304),(2020202,2090302),(3030303,3090303),(5,0),(43,0),(2020202,2090302),(59,0),(2020202,2090302),(5,0),(13,0),(3030303,3090303),(2020202,2090302),(4040404,4090304),(5,0),(53,0),(17,0),(3030303,3090303)]),(5,[]),(3,[]),(378708103,[(2020202,2070302),(3030303,3070303),(17,0),(29,0),(2020202,2070302),(3030303,3070303),(13,0),(3030303,3070303),(2020202,2070302),(5040704,4070304),(59,0),(3030303,3070303),(2020202,2070302),(3030303,3070303),(19,0),(4050411,5070311),(2020202,2070302),(3030303,3070303),(79,0),(13,0),(2020202,2070302),(23,0),(2020202,2070302),(3030303,3070303),(43,0),(3030303,3070303),(2020202,2070302),(47,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303),(13,0),(19,0),(37,0),(3030303,3070303),(17,0),(3030303,3070303)]),(7,[]),(3,[]),(5,[]),(196583759,[(5,0),(2020202,2090702),(5040903,3130503),(59,0),(3070405,5090705),(5,0),(7030304,4090703),(2020202,2090502),(61,0),(13,0),(5,0),(2020202,2190702),(83,0),(2020202,2090502),(5040503,3130703),(5,0),(53,0),(2020202,2130502),(5030304,4090503),(2020202,2090702),(5,0),(2020202,2090702),(13,0),(37,0),(4030305,5090703),(5,0),(29,0),(2020202,2090502),(19,0),(2020202,2130702),(5,0),(2020202,2090702)]),(3,[]),(847739587,[(2020202,2070302),(5,0),(13,0),(23,0),(41,0),(3030303,3070303),(5,0),(5040504,4070304),(89,0),(3030303,3070303),(2020202,2070302),(5,0),(79,0),(4070405,5070305),(2020202,2070302),(13,0),(5,0),(3030303,3070303),(19,0),(11040504,4070304),(2020202,2070302),(5,0),(2020202,2070302),(67,0),(2020202,2070302),(4050405,7070305),(5,0),(3030303,3070303),(13,0),(3030303,3070303)]),(65,[]),(3,[]),(9075853,[(19,0),(5,0),(41,0),(5070705,5070305),(2020202,2070302),(3030303,3070303),(5,0),(13,0),(71,0),(4040404,4070304),(2020202,2070302),(5,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(17,0),(5,0),(59,0),(2020202,2070302),(19,0),(13,0),(5,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303)]),(656354123,[(17,0),(4030316,5070503),(23,0),(29,0),(13,0),(3050405,5070505),(2020202,2070502),(8030304,4070503),(19,0),(4090403,3070503),(2020202,2070502),(3040504,4070504),(2020202,2070502),(37,0),(2020202,2070502),(5040903,3070503),(47,0),(13,0),(2020202,2070502),(5030304,4070503),(2020202,2070502),(4050403,3070503),(2020202,2070502),(3040504,4070504),(2020202,2070502)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(855718289,[(5,0),(29,0),(19,0),(2020202,2090402),(13,0),(5,0),(4040403,3090403),(2020202,2090402),(3110705,5310405),(2020202,2090402),(5,0),(2020202,2310402),(5070703,3090403),(73,0),(3040404,4130404),(5,0),(71,0),(13,0),(4040403,3090403)]),(3,[]),(58463269,[(103,0),(19,0),(13,0),(5,0),(2020202,2070302),(17,0),(89,0),(4040404,4070304),(5,0),(3030303,3070303),(2020202,2070302),(43,0),(29,0),(5,0),(2020202,2070302),(13,0),(2020202,2070302)]),(7,[]),(3,[]),(115,[]),(1092883373,[(61,0),(23,0),(4030304,4190403),(2020202,2090402),(5070703,3090403),(2020202,2190402),(89,0),(17,0),(19,0),(2020202,2090402),(4040403,3090403),(13,0),(101,0),(2020202,2090402),(4030304,4130403),(2020202,2090402)]),(3,[]),(11,[]),(5,[]),(3,[]),(503774323,[(2020202,2070302),(17,0),(29,0),(5040504,4070304),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303),(2020202,2070302),(101,0),(2020202,2070302),(3030303,3070303),(13,0)]),(95,[]),(3,[]),(5,[]),(1914411515,[(2020202,2070702),(139,0),(2020202,2070502),(5030304,4070703),(5,0),(29,0),(2020202,2070502),(3040904,4070504),(2020202,2070702),(5,0),(19,0),(71,0),(2020202,2070502)]),(3,[]),(7,[]),(135160133,[(79,0),(2020202,2070402),(29,0),(5,0),(5080903,3070403),(13,0),(3040404,4070404),(61,0),(5,0),(17,0),(4040403,3070403)]),(3,[]),(838336633,[(5160505,5090305),(5,0),(3030303,3090303),(13,0),(19,0),(2020202,2090302),(5,0),(2020202,2090302),(103,0),(83,0),(17,0)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_169 : safe 74506315 73328640 1 169 10 :=
  scan_sound 74506315 73328640 1 169 [(13,[]),(3,[]),(590038411,[(3030303,3070303),(59,0),(5,0),(73,0),(13,0),(2020202,2070302),(3030303,3070303),(5,0),(4080405,5070305),(167,0)]),(5,[]),(3,[]),(1102651093,[(2020202,2070302),(113,0),(137,0),(3030303,3070303),(43,0),(4040404,4070304),(2020202,2070302),(23,0),(2020202,2070302)]),(65,[]),(3,[]),(5,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_73 : safe 74506315 73328640 2 73 48 :=
  scan_sound 74506315 73328640 2 73 [(53508394943,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(36418104287,[]),(7,[]),(3,[]),(5,[]),(6474450863,[]),(3,[]),(95487219719,[]),(59943698015,[]),(3,[]),(65,[]),(165429782423,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(13297698287,[]),(3,[]),(139569141815,[]),(7,[]),(3,[]),(158278390847,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(71045742311,[]),(33887281151,[]),(3,[]),(5,[]),(66404971895,[]),(3,[]),(7,[]),(95,[]),(3,[]),(12086594015,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_169 : safe 74506315 73328640 2 169 10 :=
  scan_sound 74506315 73328640 2 169 [(13,[]),(3,[]),(335990152727,[]),(5,[]),(3,[]),(251742643799,[]),(372429031463,[]),(3,[]),(5,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_73 : safe 74506315 73328640 3 73 48 :=
  scan_sound 74506315 73328640 3 73 [(65,[]),(3,[]),(7,[]),(6263735748353,[]),(3,[]),(65,[]),(5,[]),(3,[]),(9911214860023,[]),(7,[]),(3,[]),(5,[]),(13347131861519,[]),(3,[]),(511130374651,[]),(65,[]),(3,[]),(8127381302389,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(17086782605969,[]),(3,[]),(11640004117309,[]),(7,[]),(3,[]),(115,[]),(29728076441813,[]),(3,[]),(11,[]),(5,[]),(3,[]),(38961368323723,[]),(1235,[]),(3,[]),(5,[]),(11498094587939,[]),(3,[]),(7,[]),(36795489059741,[]),(3,[]),(10116843351049,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_169 : safe 74506315 73328640 3 169 10 :=
  scan_sound 74506315 73328640 3 169 [(13,[]),(3,[]),(44008748891731,[]),(5,[]),(3,[]),(83946582121933,[]),(65,[]),(3,[]),(5,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_73 : safe 74506315 73328640 4 73 28 :=
  scan_sound 74506315 73328640 4 73 [(316399431645071,[]),(3,[]),(7,[]),(368705989449647,[]),(3,[]),(41522140235519,[]),(5,[]),(3,[]),(901326795706319,[]),(7,[]),(3,[]),(5,[]),(901310080993391,[]),(3,[]),(404787617073887,[]),(642024116317391,[]),(3,[]),(1370573386301087,[]),(287052026691071,[]),(3,[]),(2047899408306863,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1800911510099183,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 74506315 73328640 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=58) (join z_1_1_1_1_1_1_73 z_1_1_1_1_1_1_169) (by decide)
  · exact block (n:=58) (join z_1_1_1_1_1_2_73 z_1_1_1_1_1_2_169) (by decide)
  · exact block (n:=58) (join z_1_1_1_1_1_3_73 z_1_1_1_1_1_3_169) (by decide)
  · exact block (n:=28) z_1_1_1_1_1_4_73 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 1221415 1182720 [61] := branch (takeCase row_1_1_1_1_1 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 43276108727 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2447656903427 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_73 : safe 3203771545 3154798080 1 73 48 :=
  scan_sound 3203771545 3154798080 1 73 [(18507439589,[]),(3,[]),(7,[]),(17996336291,[]),(3,[]),(49148343007,[]),(5,[]),(3,[]),(30649404181,[]),(7,[]),(3,[]),(5,[]),(14825933165,[]),(3,[]),(3168862153,[]),(65,[]),(3,[]),(60414390823,[]),(50727134561,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(9366278963,[]),(3,[]),(27267335407,[]),(7,[]),(3,[]),(115,[]),(40913651591,[]),(3,[]),(11,[]),(5,[]),(3,[]),(42571782361,[]),(95,[]),(3,[]),(5,[]),(7134470513,[]),(3,[]),(7,[]),(38683055183,[]),(3,[]),(71080250347,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_169 : safe 3203771545 3154798080 1 169 14 :=
  scan_sound 3203771545 3154798080 1 169 [(13,[]),(3,[]),(32683165729,[]),(5,[]),(3,[]),(87253083391,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(58660253683,[]),(25915934861,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_73 : safe 3203771545 3154798080 2 73 48 :=
  scan_sound 3203771545 3154798080 2 73 [(289302176957,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(722722241309,[]),(7,[]),(3,[]),(5,[]),(273846213773,[]),(3,[]),(5652854798741,[]),(2053092885149,[]),(3,[]),(65,[]),(1438306579013,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(7977196811597,[]),(3,[]),(10841375535653,[]),(7,[]),(3,[]),(8602151408189,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(12887131952693,[]),(11508401053565,[]),(3,[]),(5,[]),(4005983931365,[]),(3,[]),(7,[]),(95,[]),(3,[]),(17690066097437,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_169 : safe 3203771545 3154798080 2 169 14 :=
  scan_sound 3203771545 3154798080 2 169 [(13,[]),(3,[]),(2647374518213,[]),(5,[]),(3,[]),(12298253429381,[]),(16567460053493,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(22911919085261,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_73 : safe 3203771545 3154798080 3 73 44 :=
  scan_sound 3203771545 3154798080 3 73 [(65,[]),(3,[]),(7,[]),(187660766073731,[]),(3,[]),(65,[]),(5,[]),(3,[]),(262297430243941,[]),(7,[]),(3,[]),(5,[]),(334804422916013,[]),(3,[]),(422187755349361,[]),(65,[]),(3,[]),(127397290272223,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(731777284408883,[]),(3,[]),(908772022894135,[]),(7,[]),(3,[]),(115,[]),(1682891807546111,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1592919929436961,[]),(1235,[]),(3,[]),(5,[]),(2195258326967273,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 3203771545 3154798080 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=62) (join z_1_1_1_2_1_1_73 z_1_1_1_2_1_1_169) (by decide)
  · exact block (n:=62) (join z_1_1_1_2_1_2_73 z_1_1_1_2_1_2_169) (by decide)
  · exact block (n:=44) z_1_1_1_2_1_3_73 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 52520845 50883840 [61] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 927811659941 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5260955388809 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [61] := branch (takeCase (fun _ _ _ _ => wide 7720472423 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 45032160215663 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [61] := branch (takeCase (fun _ _ _ _ => wide 1144221229493 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [61] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 61] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_73 : safe 1713645245 1689614080 1 73 48 :=
  scan_sound 1713645245 1689614080 1 73 [(21996469153,[]),(3,[]),(7,[]),(395,[]),(3,[]),(15120221267,[]),(5,[]),(3,[]),(18497674001,[]),(7,[]),(3,[]),(5,[]),(28545078153,[]),(3,[]),(2207545397,[]),(65,[]),(3,[]),(9644386043,[]),(24218220781,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(11456918679,[]),(3,[]),(17597270819,[]),(7,[]),(3,[]),(115,[]),(22710848731,[]),(3,[]),(11,[]),(5,[]),(3,[]),(41121808901,[]),(95,[]),(3,[]),(5,[]),(34286901181,[]),(3,[]),(7,[]),(33024806659,[]),(3,[]),(27571672559,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_169 : safe 1713645245 1689614080 1 169 22 :=
  scan_sound 1713645245 1689614080 1 169 [(13,[]),(3,[]),(32358164141,[]),(5,[]),(3,[]),(5289345011,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(59137911383,[]),(64646213673,[(127,0)]),(3,[]),(64119227861,[]),(2176633551,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(45166029779,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_73 : safe 1713645245 1689614080 2 73 48 :=
  scan_sound 1713645245 1689614080 2 73 [(1301730038425,[]),(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(447268333945,[]),(7,[]),(3,[]),(5,[]),(1507963050793,[]),(3,[]),(1842273330833,[]),(597476072185,[]),(3,[]),(65,[]),(1618894175617,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4426911031273,[]),(3,[]),(1022363746529,[]),(7,[]),(3,[]),(436874225177,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2318428770993,[]),(5122769329753,[]),(3,[]),(5,[]),(7867700799649,[]),(3,[]),(7,[]),(95,[]),(3,[]),(6748886409849,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_169 : safe 1713645245 1689614080 2 169 22 :=
  scan_sound 1713645245 1689614080 2 169 [(13,[]),(3,[]),(3025006439937,[]),(5,[]),(3,[]),(10173218579137,[]),(3188066249329,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(6564877855849,[]),(3,[]),(95,[]),(902354856121,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_73 : safe 1713645245 1689614080 3 73 48 :=
  scan_sound 1713645245 1689614080 3 73 [(65,[]),(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(45135695879201,[]),(7,[]),(3,[]),(5,[]),(14423261514953,[]),(3,[]),(12048724183997,[]),(65,[]),(3,[]),(7745608661843,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(205897139063703,[]),(3,[]),(177036054175691,[]),(7,[]),(3,[]),(115,[]),(504810286462451,[]),(3,[]),(11,[]),(5,[]),(3,[]),(645567071440301,[]),(1235,[]),(3,[]),(5,[]),(61447130535893,[]),(3,[]),(7,[]),(1271376617592427,[]),(3,[]),(1044881808394463,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_169 : safe 1713645245 1689614080 3 169 7 :=
  scan_sound 1713645245 1689614080 3 169 [(13,[]),(3,[]),(633956398931237,[]),(5,[]),(3,[]),(1835262310261691,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_4_73 : safe 1713645245 1689614080 4 73 2 :=
  scan_sound 1713645245 1689614080 4 73 [(3148617622538569,[]),(3,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1713645245 1689614080 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=70) (join z_1_1_2_1_1_1_73 z_1_1_2_1_1_1_169) (by decide)
  · exact block (n:=70) (join z_1_1_2_1_1_2_73 z_1_1_2_1_1_2_169) (by decide)
  · exact block (n:=55) (join z_1_1_2_1_1_3_73 z_1_1_2_1_1_3_169) (by decide)
  · exact block (n:=2) z_1_1_2_1_1_4_73 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 28092545 27251840 [61] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 977010128737 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 61175716697589 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [61] := branch (takeCase (fun _ _ _ _ => wide 660714043 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2184559876771 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [61] := branch (takeCase (fun _ _ _ _ => wide 267228010801 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [61] := branch (takeCase (fun _ _ _ _ => wide 24401641771923 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 61] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_73 : safe 39413840635 38864179200 1 73 48 :=
  scan_sound 39413840635 38864179200 1 73 [(93528196871,[]),(3,[]),(7,[]),(85637666897,[]),(3,[]),(281169418021,[]),(5,[]),(3,[]),(305707122967,[]),(7,[]),(3,[]),(5,[]),(444765437279,[]),(3,[]),(83760929683,[]),(65,[]),(3,[]),(705394808509,[]),(822949854107,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(880741072769,[]),(3,[]),(132576517333,[]),(7,[]),(3,[]),(115,[]),(670498634717,[]),(3,[]),(11,[]),(5,[]),(3,[]),(339103633987,[]),(95,[]),(3,[]),(5,[]),(806611783499,[]),(3,[]),(7,[]),(1177960732661,[]),(3,[]),(1144533184489,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_169 : safe 39413840635 38864179200 1 169 23 :=
  scan_sound 39413840635 38864179200 1 169 [(13,[]),(3,[]),(1052809814491,[]),(5,[]),(3,[]),(101193944197,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(179320016833,[]),(354021945791,[]),(3,[]),(312112385779,[]),(1060479907337,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(807578747813,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_73 : safe 39413840635 38864179200 2 73 48 :=
  scan_sound 39413840635 38864179200 2 73 [(7181784366287,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(52425099185903,[]),(7,[]),(3,[]),(5,[]),(12739535345087,[]),(3,[]),(58738764501143,[]),(5020037478767,[]),(3,[]),(65,[]),(60731724687143,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(36142175551487,[]),(3,[]),(118737843637703,[]),(7,[]),(3,[]),(45779043459407,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(144521830136183,[]),(71892820805903,[]),(3,[]),(5,[]),(70608677082887,[]),(3,[]),(7,[]),(95,[]),(3,[]),(79407954091247,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_169 : safe 39413840635 38864179200 2 169 23 :=
  scan_sound 39413840635 38864179200 2 169 [(13,[]),(3,[]),(215437374731687,[]),(5,[]),(3,[]),(28376366442983,[]),(66096779548343,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(102110034649727,[]),(3,[]),(95,[]),(114327026795183,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_3_73 : safe 39413840635 38864179200 3 73 12 :=
  scan_sound 39413840635 38864179200 3 73 [(65,[]),(3,[]),(7,[]),(3561007993144817,[]),(3,[]),(65,[]),(5,[]),(3,[]),(5433062005461127,[]),(7,[]),(3,[]),(5,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 39413840635 38864179200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=71) (join z_1_1_3_1_1_1_73 z_1_1_3_1_1_1_169) (by decide)
  · exact block (n:=71) (join z_1_1_3_1_1_2_73 z_1_1_3_1_1_2_169) (by decide)
  · exact block (n:=12) z_1_1_3_1_1_3_73 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 646128535 626841600 [61] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 16961419022663 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [61] := branch (takeCase (fun _ _ _ _ => wide 271638552701 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [61] := branch (takeCase (fun _ _ _ _ => wide 3247651344887 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 61] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [61] := branch (takeCase (fun _ _ _ _ => wide 60966422873 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [61] := branch (takeCase (fun _ _ _ _ => wide 4210870620235 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 61] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [61] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 61] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [61] := branch (takeCase (fun _ _ _ _ => wide 33335958082761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 61] := branch (takeCase row_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 43, 61] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_73 : safe 1415619985 1396910592 1 73 48 :=
  scan_sound 1415619985 1396910592 1 73 [(66860606861,[]),(3,[]),(7,[]),(707533115,[]),(3,[]),(66580686679,[]),(5,[]),(3,[]),(23198343229,[(3030303,3070303)]),(7,[]),(3,[]),(5,[]),(58180798805,[]),(3,[]),(102514059409,[]),(13,[]),(3,[]),(96138955999,[]),(28066540265,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(25933627879,[]),(7,[]),(3,[]),(23,[]),(6271157567,[]),(3,[]),(11,[]),(5,[]),(3,[]),(26569552417,[]),(19,[]),(3,[]),(5,[]),(87391557497,[]),(3,[]),(7,[]),(111341601863,[]),(3,[]),(29577811651,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_169 : safe 1415619985 1396910592 1 169 29 :=
  scan_sound 1415619985 1396910592 1 169 [(13,[]),(3,[]),(184166216617,[]),(5,[]),(3,[]),(31902732919,[]),(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(123279286027,[]),(142658686325,[]),(3,[]),(39709228465,[]),(46498263587,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(250781952215,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(230872446059,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_73 : safe 1415619985 1396910592 2 73 48 :=
  scan_sound 1415619985 1396910592 2 73 [(7394974155557,[]),(3,[]),(7,[]),(43,[]),(3,[]),(19,[]),(5,[]),(3,[]),(2510885684357,[]),(7,[]),(3,[]),(5,[]),(11222385819509,[]),(3,[]),(7665448485053,[]),(12005833342469,[]),(3,[]),(13,[]),(12133566579437,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(20877144061901,[]),(7,[]),(3,[]),(21870057236645,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21413842669661,[]),(9334198175717,[]),(3,[]),(5,[]),(29548917023117,[]),(3,[]),(7,[]),(19,[]),(3,[]),(4304895120005,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_169 : safe 1415619985 1396910592 2 169 29 :=
  scan_sound 1415619985 1396910592 2 169 [(13,[]),(3,[]),(40541121745517,[]),(5,[]),(3,[]),(9159471252269,[]),(28619808313373,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(3803202174389,[]),(3,[]),(19,[]),(14746801050053,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(39922516240373,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_73 : safe 1415619985 1396910592 3 73 48 :=
  scan_sound 1415619985 1396910592 3 73 [(65,[]),(3,[]),(7,[]),(71964847884059,[]),(3,[]),(65,[]),(5,[]),(3,[]),(192230945548813,[]),(7,[]),(3,[]),(5,[]),(103096735604117,[]),(3,[]),(170309934576505,[]),(65,[]),(3,[]),(233327545107031,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(305307149887855,[]),(7,[]),(3,[]),(115,[]),(388992718196855,[]),(3,[]),(11,[]),(5,[]),(3,[]),(369131331030697,[]),(247,[]),(3,[]),(5,[]),(36980699251121,[]),(3,[]),(7,[]),(131429564326799,[]),(3,[]),(485707558772467,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_169 : safe 1415619985 1396910592 3 169 10 :=
  scan_sound 1415619985 1396910592 3 169 [(13,[]),(3,[]),(109846282315969,[]),(5,[]),(3,[]),(870528896218783,[]),(13,[]),(3,[]),(5,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_4_73 : safe 1415619985 1396910592 4 73 3 :=
  scan_sound 1415619985 1396910592 4 73 [(38587257245709845,[]),(3,[]),(7,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1415619985 1396910592 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=77) (join z_1_2_1_1_1_1_73 z_1_2_1_1_1_1_169) (by decide)
  · exact block (n:=77) (join z_1_2_1_1_1_2_73 z_1_2_1_1_1_2_169) (by decide)
  · exact block (n:=58) (join z_1_2_1_1_1_3_73 z_1_2_1_1_1_3_169) (by decide)
  · exact block (n:=3) z_1_2_1_1_1_4_73 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 23206885 22530816 [61] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2868034269773 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 59792443808849 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 997896055 969337152 [61] := branch (takeCase (fun _ _ _ _ => wide 28301902367 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 38025444665447 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [61] := branch (takeCase (fun _ _ _ _ => wide 362398961117 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [61] := branch (takeCase (fun _ _ _ _ => wide 74296576160279 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 61] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 533758355 519147552 [61] := branch (takeCase (fun _ _ _ _ => wide 12975379027 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 49103621710651 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [61] := branch (takeCase (fun _ _ _ _ => wide 211032305353 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [61] := branch (takeCase (fun _ _ _ _ => wide 4016715924139 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 61] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [61] := branch (takeCase (fun _ _ _ _ => wide 124380531941 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [61] := branch (takeCase (fun _ _ _ _ => wide 6299418334511 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 61] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [61] := branch (takeCase (fun _ _ _ _ => wide 9207811968163 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 12141401301185 11816260271928 [61] := branch (takeCase (fun _ _ _ _ => wide 577685643131209 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 61] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (capEnd (by decide))))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [61] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 61] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 43, 61] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_73 : safe 26896779715 26544967680 1 73 48 :=
  scan_sound 26896779715 26544967680 1 73 [(198423802847,[]),(3,[]),(7,[]),(362515371833,[]),(3,[]),(149827302445,[]),(5,[]),(3,[]),(240657114223,[]),(7,[]),(3,[]),(5,[]),(31655685623,[]),(3,[]),(24094280011,[]),(65,[]),(3,[]),(182310705541,[]),(214521199763,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(360609303017,[]),(3,[]),(568118126941,[]),(7,[]),(3,[]),(115,[]),(72354223013,[]),(3,[]),(11,[]),(5,[]),(3,[]),(156575307643,[]),(95,[]),(3,[]),(5,[]),(673747709891,[]),(3,[]),(7,[]),(63394507133,[]),(3,[]),(477694252177,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_169 : safe 26896779715 26544967680 1 169 30 :=
  scan_sound 26896779715 26544967680 1 169 [(13,[]),(3,[]),(527044267219,[]),(5,[]),(3,[]),(221090732173,[]),(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(935338406953,[]),(696671365463,[]),(3,[]),(658810452907,[]),(1050977359793,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(814373876909,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(731031205193,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_73 : safe 26896779715 26544967680 2 73 48 :=
  scan_sound 26896779715 26544967680 2 73 [(1454764229351,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(5912210334215,[]),(7,[]),(3,[]),(5,[]),(20677323677015,[]),(3,[]),(23404594892783,[]),(18373357912199,[]),(3,[]),(65,[]),(58541755781375,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(12483112759703,[]),(3,[]),(44820590717087,[]),(7,[]),(3,[]),(62241301547879,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(13841988928463,[]),(110456085231911,[]),(3,[]),(5,[]),(51244363744223,[]),(3,[]),(7,[]),(95,[]),(3,[]),(72900873220103,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_169 : safe 26896779715 26544967680 2 169 30 :=
  scan_sound 26896779715 26544967680 2 169 [(13,[]),(3,[]),(14077004235647,[]),(5,[]),(3,[]),(147934590132671,[]),(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(69289248761879,[]),(3,[]),(95,[]),(62211692297159,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(215296583739095,[]),(3,[]),(165844974367967,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_73 : safe 26896779715 26544967680 3 73 16 :=
  scan_sound 26896779715 26544967680 3 73 [(65,[]),(3,[]),(7,[]),(266604119854553,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1404309357033823,[]),(7,[]),(3,[]),(5,[]),(1429656558135479,[]),(3,[]),(1802558080010179,[]),(65,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 26896779715 26544967680 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=78) (join z_1_3_1_1_1_1_73 z_1_3_1_1_1_1_169) (by decide)
  · exact block (n:=78) (join z_1_3_1_1_1_2_73 z_1_3_1_1_1_2_169) (by decide)
  · exact block (n:=16) z_1_3_1_1_1_3_73 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 440930815 428144640 [61] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11144249976863 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [61] := branch (takeCase (fun _ _ _ _ => wide 187157742917 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [61] := branch (takeCase (fun _ _ _ _ => wide 5905916145743 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 61] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [61] := branch (takeCase (fun _ _ _ _ => wide 59245827969 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [61] := branch (takeCase (fun _ _ _ _ => wide 3947750833795 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 61] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [61] := branch (takeCase (fun _ _ _ _ => wide 2700304423463 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [61] := branch (takeCase (fun _ _ _ _ => wide 79535344387061 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 61] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (capEnd (by decide))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [61] := branch (takeCase (fun _ _ _ _ => wide 37211294287473 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 61] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 43, 61] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [61] := branch (takeCase (fun _ _ _ _ => wide 391928530925 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [61] := branch (takeCase (fun _ _ _ _ => wide 2121713752775 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 61] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [61] := branch (takeCase (fun _ _ _ _ => wide 8248492714459 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [61] := branch (takeCase (fun _ _ _ _ => wide 497829479989489 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 61] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [61] := branch (takeCase (fun _ _ _ _ => wide 12646875491357 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 61] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 61] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [61] := branch (takeCase (fun _ _ _ _ => wide 1392228836351 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [61] := branch (takeCase (fun _ _ _ _ => wide 56866727364989 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 61] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [61] := branch (takeCase (fun _ _ _ _ => wide 13955601347161 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 61] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 61] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [61] := branch (takeCase (fun _ _ _ _ => wide 2100514730981 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 61] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 61] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 43, 61] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

private lemma row_2_1_1_1 : certified 15878395 15459840 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_2 : certified 682770985 665124480 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 61] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

private lemma row_2_1_2_1 : certified 365203085 356220480 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 61] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 61] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 61] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (capEnd (by decide))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [61] := branch (takeCase (fun _ _ _ _ => common 51545 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 61] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 43, 61] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

private lemma row_2_2_1_1 : certified 301689505 294509952 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 793 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 793 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 61] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 793 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 12829949579135 12554100266400 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 61] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 61] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 61] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 43, 61] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 10598654000155 10353454848000 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 61] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 61] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 61] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 61] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 793 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 61] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 61] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 61] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 61] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 61] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 43, 61] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_73 : safe 12591567235 12465868800 1 73 48 :=
  scan_sound 12591567235 12465868800 1 73 [(164647348511,[]),(3,[]),(7,[]),(87698678777,[]),(3,[]),(107863285741,[]),(5,[]),(3,[]),(24619836847,[]),(7,[]),(3,[]),(5,[]),(67466462519,[]),(3,[]),(185355519883,[]),(65,[]),(3,[]),(25511130949,[]),(112509976787,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(276621867689,[]),(3,[]),(97802180893,[]),(7,[]),(3,[]),(115,[]),(285887498597,[]),(3,[]),(11,[]),(5,[]),(3,[]),(282261838267,[]),(95,[]),(3,[]),(5,[]),(64645707779,[]),(3,[]),(7,[]),(131830247741,[]),(3,[]),(207857029969,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_169 : safe 12591567235 12465868800 1 169 48 :=
  scan_sound 12591567235 12465868800 1 169 [(13,[]),(3,[]),(217422995731,[]),(5,[]),(3,[]),(235373235277,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(118769915113,[]),(402587699351,[]),(3,[]),(490191700459,[]),(273357909617,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(342272180333,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(79903043081,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(67376883097,[]),(346301482823,[]),(3,[]),(5,[]),(13,[]),(3,[]),(357734337493,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(626828115121,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_265 : safe 12591567235 12465868800 1 265 18 :=
  scan_sound 12591567235 12465868800 1 265 [(5,[]),(3,[]),(623746344307,[]),(397830179513,[]),(3,[]),(5,[]),(259261862459,[]),(3,[]),(596470669423,[]),(415918346741,[]),(3,[]),(7,[]),(17,[]),(3,[]),(352557454411,[]),(5,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_73 : safe 12591567235 12465868800 2 73 48 :=
  scan_sound 12591567235 12465868800 2 73 [(10856987545127,[]),(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(12075669595463,[]),(7,[]),(3,[]),(5,[]),(2602952068247,[]),(3,[]),(4454915072303,[]),(7764944405447,[]),(3,[]),(65,[]),(102954974783,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(14772289155287,[]),(3,[]),(16355205172703,[]),(7,[]),(3,[]),(42768443696807,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(18721513065743,[]),(27226782377063,[]),(3,[]),(5,[]),(19629057607967,[]),(3,[]),(7,[]),(95,[]),(3,[]),(36443726635847,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_169 : safe 12591567235 12465868800 2 169 48 :=
  scan_sound 12591567235 12465868800 2 169 [(13,[]),(3,[]),(12264227352767,[]),(5,[]),(3,[]),(52109997567743,[]),(26077096029263,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(29006648948567,[]),(3,[]),(95,[]),(49360726617863,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(106305240221207,[]),(3,[]),(19495258241567,[]),(63305990770223,[]),(3,[]),(15262781142887,[]),(5,[]),(3,[]),(95,[]),(113102867966903,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(305,[]),(7,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_265 : safe 12591567235 12465868800 2 265 18 :=
  scan_sound 12591567235 12465868800 2 265 [(5,[]),(3,[]),(65,[]),(148949583968183,[]),(3,[]),(5,[]),(95,[]),(3,[]),(126058336597703,[]),(6634351434287,[]),(3,[]),(7,[]),(17,[]),(3,[]),(58836308933807,[]),(5,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_73 : safe 12591567235 12465868800 3 73 25 :=
  scan_sound 12591567235 12465868800 3 73 [(65,[]),(3,[]),(7,[]),(554844684767897,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1461104438415007,[]),(7,[]),(3,[]),(5,[]),(354755442913271,[]),(3,[]),(329880061112323,[]),(65,[]),(3,[]),(616445202387181,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 12591567235 12465868800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=114) (join z_3_1_1_1_1_1_73 (join z_3_1_1_1_1_1_169 z_3_1_1_1_1_1_265)) (by decide)
  · exact block (n:=114) (join z_3_1_1_1_1_2_73 (join z_3_1_1_1_1_2_169 z_3_1_1_1_1_2_265)) (by decide)
  · exact block (n:=25) z_3_1_1_1_1_3_73 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 206419135 201062400 [61] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8945550912863 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [61] := branch (takeCase (fun _ _ _ _ => wide 84911675141 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [61] := branch (takeCase (fun _ _ _ _ => wide 4524279585167 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 61] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [61] := branch (takeCase (fun _ _ _ _ => wide 27017432641 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [61] := branch (takeCase (fun _ _ _ _ => wide 94632295747 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [61] := branch (takeCase (fun _ _ _ _ => wide 18186627635529 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 61] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [61] := branch (takeCase (fun _ _ _ _ => wide 1204117460327 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [61] := branch (takeCase (fun _ _ _ _ => wide 43480661118389 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 61] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [61] := branch (takeCase (fun _ _ _ _ => wide 14655747869489 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 61] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 43, 61] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [61] := branch (takeCase (fun _ _ _ _ => wide 38501942189 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [61] := branch (takeCase (fun _ _ _ _ => wide 768295463303 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [61] := branch (takeCase (fun _ _ _ _ => wide 62116724406293 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 61] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [61] := branch (takeCase (fun _ _ _ _ => wide 458124655963 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [61] := branch (takeCase (fun _ _ _ _ => wide 27770572328305 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 61] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [61] := branch (takeCase (fun _ _ _ _ => wide 22617280534493 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 61] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 61] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [61] := branch (takeCase (fun _ _ _ _ => wide 24012273983 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [61] := branch (takeCase (fun _ _ _ _ => wide 2198683782461 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 61] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [61] := branch (takeCase (fun _ _ _ _ => wide 16311964877081 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 61] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 61] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [61] := branch (takeCase (fun _ _ _ _ => wide 16368588684197 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 61] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 61] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 61] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [61] := branch (takeCase (fun _ _ _ _ => wide 8622232691 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 99471393440795 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [61] := branch (takeCase (fun _ _ _ _ => wide 1005136197593 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [61] := branch (takeCase (fun _ _ _ _ => wide 59500865518859 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 61] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [61] := branch (takeCase (fun _ _ _ _ => wide 150927694341 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [61] := branch (takeCase (fun _ _ _ _ => wide 2761899440143 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 61] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [61] := branch (takeCase (fun _ _ _ _ => wide 174025656899 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 61] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 61] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [61] := branch (takeCase (fun _ _ _ _ => wide 552315966497 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [61] := branch (takeCase (fun _ _ _ _ => wide 122178750553571 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 61] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [61] := branch (takeCase (fun _ _ _ _ => wide 31718889620647 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 61] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 61] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [61] := branch (takeCase (fun _ _ _ _ => wide 7517165002619 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 61] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 61] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 61] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 3965 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 61] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 61] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 61] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [61] := branch (takeCase (fun _ _ _ _ => common 61 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 61] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 61] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 12593425007215 12301023651840 [61] := branch (takeCase (fun _ _ _ _ => common 305 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [43, 61] := branch (takeCase row_5_3_1_1 (capEnd (by decide)))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 43, 61] := branch (takeCase row_5_3_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 61] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (capEnd (by decide)))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [61] := branch (takeCase (fun _ _ _ _ => wide 1435998760379 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 61] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 10430565310685 10178645942080 [61] := branch (takeCase (fun _ _ _ _ => wide 44519085359613 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [43, 61] := branch (takeCase row_6_1_2_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 61] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (capEnd (by decide))))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [61] := branch (takeCase (fun _ _ _ _ => wide 403190645647289 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 61] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 61] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 61] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [61] := branch (takeCase (fun _ _ _ _ => wide 50240788025063 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 61] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 61] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 61] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 43, 61] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
private def start : Finset ℕ := {1,3,5,13,15,19,23,39,43,57}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 218 at hi
  have u : i ≤ 187 := by omega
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
  · exact ⟨{1,3,43},by decide,by decide⟩
  · exact ⟨{5,43},by decide,by decide⟩
  · exact ⟨{1,5,43},by decide,by decide⟩
  · exact ⟨{3,5,19,23},by decide,by decide⟩
  · exact ⟨{3,5,43},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{1,13,39},by decide,by decide⟩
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
  · exact ⟨{1,5,15,43},by decide,by decide⟩
  · exact ⟨{3,5,57},by decide,by decide⟩
  · exact ⟨{23,43},by decide,by decide⟩
  · exact ⟨{1,23,43},by decide,by decide⟩
  · exact ⟨{1,5,19,43},by decide,by decide⟩
  · exact ⟨{3,23,43},by decide,by decide⟩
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
  · exact ⟨{23,57},by decide,by decide⟩
  · exact ⟨{1,23,57},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{1,39,43},by decide,by decide⟩
  · exact ⟨{1,3,23,57},by decide,by decide⟩
  · exact ⟨{3,39,43},by decide,by decide⟩
  · exact ⟨{1,3,39,43},by decide,by decide⟩
  · exact ⟨{5,39,43},by decide,by decide⟩
  · exact ⟨{1,5,39,43},by decide,by decide⟩
  · exact ⟨{13,19,57},by decide,by decide⟩
  · exact ⟨{1,13,19,57},by decide,by decide⟩
  · exact ⟨{15,19,57},by decide,by decide⟩
  · exact ⟨{1,15,19,57},by decide,by decide⟩
  · exact ⟨{13,23,57},by decide,by decide⟩
  · exact ⟨{1,13,23,57},by decide,by decide⟩
  · exact ⟨{13,39,43},by decide,by decide⟩
  · exact ⟨{39,57},by decide,by decide⟩
  · exact ⟨{1,39,57},by decide,by decide⟩
  · exact ⟨{1,15,39,43},by decide,by decide⟩
  · exact ⟨{3,39,57},by decide,by decide⟩
  · exact ⟨{43,57},by decide,by decide⟩
  · exact ⟨{1,43,57},by decide,by decide⟩
  · exact ⟨{1,5,39,57},by decide,by decide⟩
  · exact ⟨{3,43,57},by decide,by decide⟩
  · exact ⟨{1,3,43,57},by decide,by decide⟩
  · exact ⟨{5,43,57},by decide,by decide⟩
  · exact ⟨{1,5,43,57},by decide,by decide⟩
  · exact ⟨{1,5,19,39,43},by decide,by decide⟩
  · exact ⟨{3,5,43,57},by decide,by decide⟩
  · exact ⟨{13,39,57},by decide,by decide⟩
  · exact ⟨{1,13,39,57},by decide,by decide⟩
  · exact ⟨{15,39,57},by decide,by decide⟩
  · exact ⟨{1,15,39,57},by decide,by decide⟩
  · exact ⟨{13,43,57},by decide,by decide⟩
  · exact ⟨{1,13,43,57},by decide,by decide⟩
  · exact ⟨{15,43,57},by decide,by decide⟩
  · exact ⟨{1,15,43,57},by decide,by decide⟩
  · exact ⟨{1,3,13,43,57},by decide,by decide⟩
  · exact ⟨{3,15,43,57},by decide,by decide⟩
  · exact ⟨{19,43,57},by decide,by decide⟩
  · exact ⟨{1,19,43,57},by decide,by decide⟩
  · exact ⟨{1,5,15,43,57},by decide,by decide⟩
  · exact ⟨{3,19,43,57},by decide,by decide⟩
  · exact ⟨{23,43,57},by decide,by decide⟩
  · exact ⟨{1,23,43,57},by decide,by decide⟩
  · exact ⟨{1,5,19,43,57},by decide,by decide⟩
  · exact ⟨{3,23,43,57},by decide,by decide⟩
  · exact ⟨{1,3,23,43,57},by decide,by decide⟩
  · exact ⟨{5,23,43,57},by decide,by decide⟩
  · exact ⟨{1,5,23,43,57},by decide,by decide⟩
  · exact ⟨{15,19,39,57},by decide,by decide⟩
  · exact ⟨{1,15,19,39,57},by decide,by decide⟩
  · exact ⟨{13,19,43,57},by decide,by decide⟩
  · exact ⟨{1,13,19,43,57},by decide,by decide⟩
  · exact ⟨{15,19,43,57},by decide,by decide⟩
  · exact ⟨{1,15,19,43,57},by decide,by decide⟩
  · exact ⟨{13,23,43,57},by decide,by decide⟩
  · exact ⟨{1,13,23,43,57},by decide,by decide⟩
  · exact ⟨{15,23,43,57},by decide,by decide⟩
  · exact ⟨{39,43,57},by decide,by decide⟩
  · exact ⟨{1,39,43,57},by decide,by decide⟩
  · exact ⟨{3,15,23,43,57},by decide,by decide⟩
  · exact ⟨{3,39,43,57},by decide,by decide⟩
  · exact ⟨{1,3,39,43,57},by decide,by decide⟩
  · exact ⟨{5,39,43,57},by decide,by decide⟩
  · exact ⟨{1,5,39,43,57},by decide,by decide⟩
  · exact ⟨{1,3,19,23,43,57},by decide,by decide⟩
  · exact ⟨{3,5,39,43,57},by decide,by decide⟩
  · exact ⟨{1,3,5,39,43,57},by decide,by decide⟩
  · exact ⟨{1,5,13,15,19,39,57},by decide,by decide⟩
  · exact ⟨{3,5,19,23,43,57},by decide,by decide⟩
  · exact ⟨{13,15,23,43,57},by decide,by decide⟩
  · exact ⟨{13,39,43,57},by decide,by decide⟩
  · exact ⟨{1,13,39,43,57},by decide,by decide⟩
  · exact ⟨{15,39,43,57},by decide,by decide⟩
  · exact ⟨{1,15,39,43,57},by decide,by decide⟩
  · exact ⟨{1,3,13,39,43,57},by decide,by decide⟩
  · exact ⟨{3,15,39,43,57},by decide,by decide⟩
  · exact ⟨{19,39,43,57},by decide,by decide⟩
  · exact ⟨{1,19,39,43,57},by decide,by decide⟩
  · exact ⟨{1,5,15,39,43,57},by decide,by decide⟩
  · exact ⟨{3,19,39,43,57},by decide,by decide⟩
  · exact ⟨{23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,5,19,39,43,57},by decide,by decide⟩
  · exact ⟨{3,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,3,23,39,43,57},by decide,by decide⟩
  · exact ⟨{5,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,5,23,39,43,57},by decide,by decide⟩
  · exact ⟨{3,13,15,19,23,39,57},by decide,by decide⟩
  · exact ⟨{3,5,23,39,43,57},by decide,by decide⟩
  · exact ⟨{13,19,39,43,57},by decide,by decide⟩
  · exact ⟨{1,13,19,39,43,57},by decide,by decide⟩
  · exact ⟨{15,19,39,43,57},by decide,by decide⟩
  · exact ⟨{1,15,19,39,43,57},by decide,by decide⟩
  · exact ⟨{13,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,13,23,39,43,57},by decide,by decide⟩
  · exact ⟨{15,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,15,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,3,13,23,39,43,57},by decide,by decide⟩
  · exact ⟨{3,15,23,39,43,57},by decide,by decide⟩
  · exact ⟨{19,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,19,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39,43,57},by decide,by decide⟩
  · exact ⟨{3,19,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,3,19,23,39,43,57},by decide,by decide⟩
  · exact ⟨{5,19,23,39,43,57},by decide,by decide⟩
  · exact ⟨{1,5,19,23,39,43,57},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 57, 61, 65, 69, 95, 115, 129, 183, 195, 215, 247, 285, 299, 305, 345, 437, 559, 645, 741, 793, 817, 897, 915, 989, 1159, 1235, 1311, 1403, 1495, 1677, 2185, 2379, 2451, 2623, 2795, 2967, 3477, 3705, 3965, 4085, 4209, 4485, 4945, 5681, 5795, 6555, 7015, 7869, 8385, 10621, 11895, 12255, 12857, 13115, 14835, 15067, 17043, 17385, 18239, 18791, 21045, 26657, 28405, 31863, 34099, 38571, 39345, 45201, 49837, 53105, 54717, 56373, 60329, 64285, 75335, 79971, 85215, 91195, 93955, 102297, 133285, 149511, 159315, 170495, 180987, 192855, 226005, 244283, 249185, 273585, 281865, 301645, 346541, 399855, 511485, 647881, 732849, 747555, 784277, 904935, 1039623, 1146251, 1221415, 1732705, 1943643, 2352831, 3239405, 3438753, 3664245, 3921385, 5198115, 5731255, 9718215, 11764155, 14901263, 17193765, 44703789, 74506315]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 223518945 39 31 216452895 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*43^g*61^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*43^g*61^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 61 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 223518945 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 61))
  have ml : 73^3 ≤ m := by
    change 73*(73*73) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 73 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 73 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 73^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 73) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 223518945*73^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 73 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 73) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=61) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*43^g*61^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (61^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)), base, sigSum (by norm_num : Nat.Prime 13), sigSum (by norm_num : Nat.Prime 19), sigSum (by norm_num : Nat.Prime 23), sigSum (by norm_num : Nat.Prime 43), sigSum (by norm_num : Nat.Prime 61)]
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
    have lim : 3*N*73^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*61^(h-1)*m
  have en : 3*N*m = 223518945*M := by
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
  have pq : 73*73 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 61) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (44703789*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 223518945*M = 44703789*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (44703789*M) := (show Odd 44703789 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 61 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (61, 1, false)] 73 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*61^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := caseJ
