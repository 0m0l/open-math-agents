import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
    75 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 75 n)
    (cap : 10^21 ≤ 3*(N*(75+2*n)^a)*(75+2*n)^2 ∨
      D*(75+2*n)^3 ≤ N*(74+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 75+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (74+2*n) (by omega)
      rw [show 74+2*n+1 = 75+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (74+2*n)^3*z) eq
      have pos : 0 < (74+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-37) (by omega)
  rw [show 75+2*(k-37)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*75^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*75^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*75^3) :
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
private lemma z_1_1_1_1_1_1_75 : safe 72063485 70963200 1 75 48 :=
  scan_sound 72063485 70963200 1 75 [(3,[]),(7,[]),(990069127,[(3030303,3070303),(19,0),(3030303,3070303),(2020202,2070302),(29,0),(2020202,2070302),(3030303,3070303),(13,0),(3030303,3070303),(2020202,2070302),(4050411,5070307),(17,0),(3030303,3070303),(71,0),(43,0),(2020202,2070302),(59,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(13,0),(2020202,2070302),(4050405,5070309),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303),(31,0),(17,0),(2020202,2070302),(23,0),(37,0),(3030303,3070303),(13,0),(4070407,7070307),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303),(19,0),(5040504,4070304),(2020202,2070302),(47,0),(2020202,2070302),(3030303,3070303),(17,0),(13,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(3030303,3070303),(2020202,2070302)]),(3,[]),(1050424211,[(2020202,2070702),(4050403,3070703),(17,0),(3040504,4070704),(2020202,2070702),(13,0),(37,0),(5040503,3070703),(19,0),(3050407,5070707),(2020202,2070702),(5030304,4070703),(2020202,2070702),(4050403,3070703),(2020202,2070702),(3041104,4070704),(2020202,2070702),(29,0),(13,0),(17,0),(23,0),(59,0),(31,0),(43,0),(67,0),(4080403,3070703),(53,0),(19,0),(2020202,2070702),(4030309,5070703),(2020202,2070702),(13,0),(2020202,2070702),(47,0),(2020202,2070702),(61,0),(17,0),(4050403,3070703),(2020202,2070702),(3040704,4070704),(2020202,2070702),(4030309,5070703),(2020202,2070702),(23,0),(13,0),(3070409,8070707),(19,0)]),(5,[]),(3,[]),(154841297,[(2020202,2070402),(3050509,5070407),(2020202,2070402),(19,0),(31,0),(8080503,3070403),(2020202,2070402),(3040404,4070404),(53,0),(5030305,5070403),(23,0),(17,0),(13,0),(3050805,5070407),(29,0),(4030304,4070403),(2020202,2070402),(5130903,3070403),(37,0),(3040404,4070404),(2020202,2070402),(5030307,5070403),(19,0),(4040403,3070403),(59,0),(13,0),(2020202,2070402),(4030304,4070403),(17,0),(5050803,3070403),(83,0),(3040404,4070404),(2020202,2070402),(23,0),(2020202,2070402),(31,0),(2020202,2070402),(61,0),(13,0),(4030304,4070403)]),(7,[]),(3,[]),(5,[]),(425631049,[(19,0),(43,0),(47,0),(71,0),(41,0),(2020202,2070302),(23,0),(2020202,2070302),(13,0),(29,0),(3030303,3070303),(17,0),(3030303,3070303),(2020202,2070302),(5080505,5070305),(2020202,2070302),(37,0),(2020202,2070302),(3030303,3070303),(19,0),(4040404,4070304),(13,0),(3030303,3070303),(2020202,2070302),(3030303,3070303),(2020202,2070302),(5050705,5070305),(2020202,2070302),(17,0),(23,0),(3030303,3070303),(2020202,2070302),(59,0),(2020202,2070302)]),(3,[]),(541145333,[(2020202,2090402),(5030305,5090403),(67,0),(4040403,3090403),(2020202,2090402),(3070705,5090405),(2020202,2090402),(59,0),(19,0),(29,0),(2020202,2090402),(13,0),(2020202,2090402),(73,0),(31,0),(4040403,3090403),(61,0),(97,0),(43,0),(4030304,4090403),(37,0),(23,0),(2020202,2090402),(3040404,4090404),(13,0),(5030305,5090403),(41,0),(19,0),(2020202,2090402),(3090507,7090407),(2020202,2090402),(4030304,4090403)]),(65,[]),(3,[]),(166993979,[(3050409,7070807),(2020202,2070802),(8030304,4070803),(17,0),(4110403,3070803),(2020202,2070802),(19,0),(2020202,2070802),(4030307,7070803),(2020202,2070802),(13,0),(2020202,2070802),(3110407,8070807),(73,0),(79,0),(2020202,2070802),(23,0),(67,0),(3040504,4070804),(2020202,2070802),(17,0),(2020202,2070802),(7040903,3070803),(13,0),(3070405,5070805),(19,0),(29,0),(2020202,2070802)]),(1001425837,[(2020202,2090302),(107,0),(13,0),(43,0),(2020202,2090302),(5050805,5090305),(2020202,2090302),(3030303,3090303),(67,0),(23,0),(2020202,2090302),(97,0),(29,0),(3030303,3090303),(17,0),(13,0),(103,0),(41,0),(19,0),(3030303,3090303),(2020202,2090302),(53,0),(2020202,2090302),(4040404,4090304),(2020202,2090302),(3030303,3090303),(2020202,2090302)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(456733399,[(29,0),(2020202,2070302),(23,0),(19,0),(3030303,3070303),(17,0),(37,0),(13,0),(3030303,3070303),(61,0),(3030303,3070303),(2020202,2070302),(4070405,5070305),(2020202,2070302),(59,0),(73,0),(47,0),(2020202,2070302),(7041104,4070304),(2020202,2070302)]),(3,[]),(661635683,[(5030304,4070503),(31,0),(37,0),(79,0),(3040704,4070504),(19,0),(13,0),(29,0),(5040703,3070503),(2020202,2070502),(3050407,5070507),(71,0),(7030304,4070503),(47,0),(4050403,3070503),(2020202,2070502),(3040904,4070504),(43,0),(61,0)]),(7,[]),(3,[]),(115,[]),(401374747,[(4050405,5070305),(2020202,2070302),(3030303,3070303),(13,0),(29,0),(17,0),(43,0),(2020202,2070302),(3030303,3070303),(19,0),(3030303,3070303),(47,0),(4050419,5070316),(37,0),(3030303,3070303),(2020202,2070302)]),(3,[]),(11,[]),(5,[]),(3,[]),(1872760517,[(11030308,8070403),(23,0),(13,0),(139,0),(17,0),(47,0),(37,0),(2020202,2070402),(7051103,3070403),(79,0),(29,0),(2020202,2070402),(5030305,5070403),(73,0),(4040403,3070403)]),(95,[]),(3,[]),(5,[]),(578100349,[(17,0),(149,0),(29,0),(3030303,3130303),(47,0),(5070505,5130305),(2020202,2310302),(13,0),(23,0),(19,0),(2020202,2130302),(41,0),(2020202,2310302)]),(3,[]),(7,[]),(1432410691,[(3030303,3070303),(2020202,2070302),(5040504,4070304),(31,0),(3030303,3070303),(53,0),(61,0),(2020202,2070302),(13,0),(17,0),(3030303,3070303),(107,0)]),(3,[]),(2021217839,[(2020202,2070702),(3170411,7070707),(61,0),(5030304,4070703),(13,0),(4050403,3070703),(2020202,2070702),(163,0),(2020202,2070702),(71,0),(19,0),(43,0)]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_171 : safe 72063485 70963200 1 171 13 :=
  scan_sound 72063485 70963200 1 171 [(3,[]),(1836428141,[(4030304,4070403),(2020202,2070402),(5050703,3070403),(2020202,2070402),(23,0),(13,0),(7030307,7070403),(2020202,2070402),(4040403,3070403),(2020202,2070402),(17,0)]),(5,[]),(3,[]),(776312627,[(13,0),(37,0),(2020202,2090502),(8040503,3090503),(23,0),(41,0),(19,0),(5030304,4090503),(2020202,2090502),(17,0)]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1920612503,[(23,0),(137,0),(2020202,2070502),(5040903,3070503),(157,0),(13,0),(79,0),(17,0),(2020202,2070502)]),(1670244841,[(19,0),(2020202,2130302),(13,0),(157,0),(79,0),(2020202,2310302),(3030303,3130303),(29,0),(43,0)]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_75 : safe 72063485 70963200 2 75 48 :=
  scan_sound 72063485 70963200 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(41506759993,[]),(7,[]),(3,[]),(5,[]),(99314972137,[]),(3,[]),(60886865233,[]),(17478682297,[]),(3,[]),(65,[]),(102579396673,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(124681245097,[]),(3,[]),(199488131233,[]),(7,[]),(3,[]),(43269661657,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(100695538033,[]),(242825369113,[]),(3,[]),(5,[]),(26486334817,[]),(3,[]),(7,[]),(95,[]),(3,[]),(124533057337,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_171 : safe 72063485 70963200 2 171 13 :=
  scan_sound 72063485 70963200 2 171 [(3,[]),(109379837377,[]),(5,[]),(3,[]),(411676528513,[]),(403808500273,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(378460326697,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_75 : safe 72063485 70963200 3 75 48 :=
  scan_sound 72063485 70963200 3 75 [(3,[]),(7,[]),(5286851478247,[]),(3,[]),(65,[]),(5,[]),(3,[]),(8783639359457,[]),(7,[]),(3,[]),(5,[]),(1909308445321,[]),(3,[]),(3974537684093,[]),(65,[]),(3,[]),(6955207606931,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(18742083144151,[]),(3,[]),(4750476794123,[]),(7,[]),(3,[]),(115,[]),(35681247206707,[]),(3,[]),(11,[]),(5,[]),(3,[]),(23378579051117,[]),(1235,[]),(3,[]),(5,[]),(44709981880981,[]),(3,[]),(7,[]),(28434240180139,[]),(3,[]),(64861964104991,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_171 : safe 72063485 70963200 3 171 13 :=
  scan_sound 72063485 70963200 3 171 [(3,[]),(58863321522149,[]),(5,[]),(3,[]),(26995067805947,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(63944086383383,[]),(34020757003369,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_75 : safe 72063485 70963200 4 75 28 :=
  scan_sound 72063485 70963200 4 75 [(3,[]),(7,[]),(85442490287593,[]),(3,[]),(630718141517593,[]),(5,[]),(3,[]),(352343463496393,[]),(7,[]),(3,[]),(5,[]),(1008609917088553,[]),(3,[]),(284512589579833,[]),(383097873018313,[]),(3,[]),(1162400795062393,[]),(1675597367113753,[]),(3,[]),(1178149948889833,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1952367269190313,[]),(3,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 72063485 70963200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=61) (join z_1_1_1_1_1_1_75 z_1_1_1_1_1_1_171) (by decide)
  · exact block (n:=61) (join z_1_1_1_1_1_2_75 z_1_1_1_1_1_2_171) (by decide)
  · exact block (n:=61) (join z_1_1_1_1_1_3_75 z_1_1_1_1_1_3_171) (by decide)
  · exact block (n:=28) z_1_1_1_1_1_4_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_75 : safe 4251745615 4188011520 1 75 48 :=
  scan_sound 4251745615 4188011520 1 75 [(3,[]),(7,[]),(17761590053,[]),(3,[]),(26755005577,[]),(5,[]),(3,[]),(38164708963,[]),(7,[]),(3,[]),(5,[]),(74151265355,[]),(3,[]),(47512924303,[]),(65,[]),(3,[]),(28362756097,[]),(39845410103,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(28249074197,[]),(3,[]),(78026279929,[]),(7,[]),(3,[]),(115,[]),(35885636513,[]),(3,[]),(11,[]),(5,[]),(3,[]),(56356676863,[]),(95,[]),(3,[]),(5,[]),(23555388071,[]),(3,[]),(7,[]),(20612298137,[]),(3,[]),(53743056541,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_171 : safe 4251745615 4188011520 1 171 15 :=
  scan_sound 4251745615 4188011520 1 171 [(3,[]),(104488306807,[]),(5,[]),(3,[]),(92254252393,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(147607527253,[]),(122616371243,[]),(3,[]),(11195881327,[]),(137531844413,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_75 : safe 4251745615 4188011520 2 75 48 :=
  scan_sound 4251745615 4188011520 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(964367899931,[]),(7,[]),(3,[]),(5,[]),(5733210993707,[]),(3,[]),(2624811132899,[]),(7663359215003,[]),(3,[]),(65,[]),(1445513852339,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2553827832683,[]),(3,[]),(13663756220627,[]),(7,[]),(3,[]),(5638683204347,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(12718452915779,[]),(12354055520699,[]),(3,[]),(5,[]),(12763432576787,[]),(3,[]),(7,[]),(95,[]),(3,[]),(10352349001499,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_171 : safe 4251745615 4188011520 2 171 15 :=
  scan_sound 4251745615 4188011520 2 171 [(3,[]),(16352513397299,[]),(5,[]),(3,[]),(1171932624755,[]),(12425926573187,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(22330348918763,[]),(3,[]),(95,[]),(24445857604571,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_75 : safe 4251745615 4188011520 3 75 38 :=
  scan_sound 4251745615 4188011520 3 75 [(3,[]),(7,[]),(304264197450053,[]),(3,[]),(65,[]),(5,[]),(3,[]),(98406745156243,[]),(7,[]),(3,[]),(5,[]),(416687188758539,[]),(3,[]),(112110884985511,[]),(65,[]),(3,[]),(182039466736009,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(179271025065749,[]),(3,[]),(248194164690289,[]),(7,[]),(3,[]),(115,[]),(983716899692393,[]),(3,[]),(11,[]),(5,[]),(3,[]),(345956939097463,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 4251745615 4188011520 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=63) (join z_1_1_1_1_2_1_75 z_1_1_1_1_2_1_171) (by decide)
  · exact block (n:=63) (join z_1_1_1_1_2_2_75 z_1_1_1_1_2_2_171) (by decide)
  · exact block (n:=38) z_1_1_1_1_2_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 1221415 1182720 [59] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 13931974033 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 500172332195 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_75 : safe 3098729855 3053030400 1 75 48 :=
  scan_sound 3098729855 3053030400 1 75 [(3,[]),(7,[]),(43030624789,[]),(3,[]),(33688440377,[]),(5,[]),(3,[]),(7253774579,[]),(7,[]),(3,[]),(5,[]),(20365834843,[]),(3,[]),(55107423071,[]),(65,[]),(3,[]),(62015248433,[]),(25921556359,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(10920171013,[]),(3,[]),(72635495081,[]),(7,[]),(3,[]),(115,[]),(9169138129,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1996915919,[]),(95,[]),(3,[]),(5,[]),(54415063543,[]),(3,[]),(7,[]),(47632095817,[]),(3,[]),(465402893,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_171 : safe 3098729855 3053030400 1 171 16 :=
  scan_sound 3098729855 3053030400 1 171 [(3,[]),(99579217607,[]),(5,[]),(3,[]),(32772446489,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(23424534341,[]),(11602423867,[]),(3,[]),(111512437823,[]),(6404573869,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_75 : safe 3098729855 3053030400 2 75 48 :=
  scan_sound 3098729855 3053030400 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(3358819726891,[]),(7,[]),(3,[]),(5,[]),(197857479739,[]),(3,[]),(5617003117171,[]),(529834290859,[]),(3,[]),(65,[]),(6620580182851,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1725202015099,[]),(3,[]),(2868892844131,[]),(7,[]),(3,[]),(10824393732619,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(4580231078611,[]),(10892902980811,[]),(3,[]),(5,[]),(7676151169699,[]),(3,[]),(7,[]),(95,[]),(3,[]),(12646890541099,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_171 : safe 3098729855 3053030400 2 171 16 :=
  scan_sound 3098729855 3053030400 2 171 [(3,[]),(13080364912579,[]),(5,[]),(3,[]),(13637725351171,[]),(18288249660691,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(9867504989179,[]),(3,[]),(95,[]),(13586753873131,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_75 : safe 3098729855 3053030400 3 75 43 :=
  scan_sound 3098729855 3053030400 3 75 [(3,[]),(7,[]),(6595859672629,[]),(3,[]),(65,[]),(5,[]),(3,[]),(43183569944099,[]),(7,[]),(3,[]),(5,[]),(128553340664347,[]),(3,[]),(367215570813431,[]),(65,[]),(3,[]),(270359645039417,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1027238130244357,[]),(3,[]),(596498797632161,[]),(7,[]),(3,[]),(115,[]),(773158832941849,[]),(3,[]),(11,[]),(5,[]),(3,[]),(64922036274119,[]),(1235,[]),(3,[]),(5,[]),(258342300104767,[]),(3,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 3098729855 3053030400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=64) (join z_1_1_1_2_1_1_75 z_1_1_1_2_1_1_171) (by decide)
  · exact block (n:=64) (join z_1_1_1_2_1_2_75 z_1_1_1_2_1_2_171) (by decide)
  · exact block (n:=43) z_1_1_1_2_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 52520845 50883840 [59] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 32827877825 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1444046944051 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 98025338366057 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [59] := branch (takeCase (fun _ _ _ _ => wide 22534450417 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 476230688963 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 70506136396057 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [59] := branch (takeCase (fun _ _ _ _ => wide 212812472659 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 60477876759497 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 59] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_75 : safe 1657460155 1635110400 1 75 48 :=
  scan_sound 1657460155 1635110400 1 75 [(3,[]),(7,[]),(395,[]),(3,[]),(4520671717,[]),(5,[]),(3,[]),(19141342039,[]),(7,[]),(3,[]),(5,[]),(25674170783,[]),(3,[]),(26988618451,[]),(65,[]),(3,[]),(28189215613,[]),(25709849819,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(5838428993,[]),(3,[]),(10023779221,[]),(7,[]),(3,[]),(115,[]),(23713503389,[]),(3,[]),(11,[]),(5,[]),(3,[]),(5573358979,[]),(95,[]),(3,[]),(5,[]),(44557011083,[]),(3,[]),(7,[]),(12509841077,[]),(3,[]),(601899433,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_171 : safe 1657460155 1635110400 1 171 26 :=
  scan_sound 1657460155 1635110400 1 171 [(3,[]),(10244243227,[]),(5,[]),(3,[]),(17574004549,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(61958478721,[(137,0)]),(3753758207,[]),(3,[]),(29235062323,[]),(41640873929,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(62756267621,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_75 : safe 1657460155 1635110400 2 75 48 :=
  scan_sound 1657460155 1635110400 2 75 [(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(2362876111151,[]),(7,[]),(3,[]),(5,[]),(1978883120639,[]),(3,[]),(376161286871,[]),(799826477999,[]),(3,[]),(65,[]),(559407624551,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(3477652845119,[]),(3,[]),(4635447245831,[]),(7,[]),(3,[]),(4825199959439,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7273996114871,[]),(4753605782351,[]),(3,[]),(5,[]),(5159842384199,[]),(3,[]),(7,[]),(95,[]),(3,[]),(1591733644079,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_171 : safe 1657460155 1635110400 2 171 26 :=
  scan_sound 1657460155 1635110400 2 171 [(3,[]),(7176522845159,[]),(5,[]),(3,[]),(4606649948711,[]),(6217651784951,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(4359232247999,[]),(3,[]),(95,[]),(366718835951,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_75 : safe 1657460155 1635110400 3 75 48 :=
  scan_sound 1657460155 1635110400 3 75 [(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(182873431042759,[]),(7,[]),(3,[]),(5,[]),(770616479327,[]),(3,[]),(36105155285131,[]),(65,[]),(3,[]),(366480796512997,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(369274994383937,[]),(3,[]),(667297722647341,[]),(7,[]),(3,[]),(115,[]),(14140114039109,[]),(3,[]),(11,[]),(5,[]),(3,[]),(94606068017179,[]),(1235,[]),(3,[]),(5,[]),(318980241015347,[]),(3,[]),(7,[]),(580240874730893,[]),(3,[]),(437960726057017,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_171 : safe 1657460155 1635110400 3 171 6 :=
  scan_sound 1657460155 1635110400 3 171 [(3,[]),(692009576798563,[]),(5,[]),(3,[]),(1796242191155389,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_4_75 : safe 1657460155 1635110400 4 75 1 :=
  scan_sound 1657460155 1635110400 4 75 [(3,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1657460155 1635110400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=74) (join z_1_1_2_1_1_1_75 z_1_1_2_1_1_1_171) (by decide)
  · exact block (n:=74) (join z_1_1_2_1_1_2_75 z_1_1_2_1_1_2_171) (by decide)
  · exact block (n:=54) (join z_1_1_2_1_1_3_75 z_1_1_2_1_1_3_171) (by decide)
  · exact block (n:=1) z_1_1_2_1_1_4_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_75 : safe 97790149145 96498765440 1 75 48 :=
  scan_sound 97790149145 96498765440 1 75 [(3,[]),(7,[]),(395,[]),(3,[]),(1134930814559,[]),(5,[]),(3,[]),(387047438741,[]),(7,[]),(3,[]),(5,[]),(876418300397,[]),(3,[]),(1555226269001,[]),(65,[]),(3,[]),(1010234390951,[]),(1865321665761,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2084502959795,[]),(3,[]),(1963691386991,[]),(7,[]),(3,[]),(115,[]),(2477706882311,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1680613819481,[]),(95,[]),(3,[]),(5,[]),(1561786788337,[]),(3,[]),(7,[]),(1559710492111,[]),(3,[]),(379621866347,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_1_171 : safe 97790149145 96498765440 1 171 28 :=
  scan_sound 97790149145 96498765440 1 171 [(3,[]),(894577357217,[]),(5,[]),(3,[]),(3355876970111,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1864583803763,[]),(86284195341,[]),(3,[]),(3407224748393,[]),(283663017931,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(996713612255,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1214833169875,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_2_75 : safe 97790149145 96498765440 2 75 48 :=
  scan_sound 97790149145 96498765440 2 75 [(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(47765816461469,[]),(7,[]),(3,[]),(5,[]),(116348742720781,[]),(3,[]),(170896940814357,[]),(33820256513821,[]),(3,[]),(65,[]),(221606254281925,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(212776435551565,[]),(3,[]),(36175950284965,[]),(7,[]),(3,[]),(270700099129917,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(131906957647669,[]),(329703917625469,[]),(3,[]),(5,[]),(274024277107429,[]),(3,[]),(7,[]),(95,[]),(3,[]),(57924414790813,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_2_171 : safe 97790149145 96498765440 2 171 28 :=
  scan_sound 97790149145 96498765440 2 171 [(3,[]),(156290778458949,[]),(5,[]),(3,[]),(494104610611845,[]),(223284821652085,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(10402313991757,[]),(3,[]),(95,[]),(682909513761757,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(249117400122637,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_2_3_75 : safe 97790149145 96498765440 3 75 3 :=
  scan_sound 97790149145 96498765440 3 75 [(3,[]),(7,[]),(395,[])] (by decide)

private lemma row_1_1_2_1_2 : certified 97790149145 96498765440 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=76) (join z_1_1_2_1_2_1_75 z_1_1_2_1_2_1_171) (by decide)
  · exact block (n:=76) (join z_1_1_2_1_2_2_75 z_1_1_2_1_2_2_171) (by decide)
  · exact block (n:=3) z_1_1_2_1_2_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 28092545 27251840 [59] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ _ _ _ => wide 226571284631 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3264943357013 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_75 : safe 71270786665 70346908800 1 75 48 :=
  scan_sound 71270786665 70346908800 1 75 [(3,[]),(7,[]),(395,[]),(3,[]),(202354115119,[]),(5,[]),(3,[]),(418248695173,[]),(7,[]),(3,[]),(5,[]),(969156274781,[]),(3,[]),(58472178937,[]),(65,[]),(3,[]),(541967676151,[]),(1090151817233,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1609643044931,[]),(3,[]),(146252272447,[]),(7,[]),(3,[]),(115,[]),(670649448023,[]),(3,[]),(11,[]),(5,[]),(3,[]),(283819538953,[]),(95,[]),(3,[]),(5,[]),(933217142561,[]),(3,[]),(7,[]),(2305458506399,[]),(3,[]),(2195308381051,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_1_171 : safe 71270786665 70346908800 1 171 30 :=
  scan_sound 71270786665 70346908800 1 171 [(3,[]),(791931730129,[]),(5,[]),(3,[]),(646543486543,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(697852735747,[]),(253085197949,[]),(3,[]),(7695649561,[]),(261998384603,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2803591351727,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(2566164051299,[]),(3,[]),(95,[]),(115,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_75 : safe 71270786665 70346908800 2 75 48 :=
  scan_sound 71270786665 70346908800 2 75 [(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(68707703718797,[]),(7,[]),(3,[]),(5,[]),(1501925949053,[]),(3,[]),(68568477094277,[]),(34543262740493,[]),(3,[]),(65,[]),(143593076252597,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(221068252569533,[]),(3,[]),(99805981239317,[]),(7,[]),(3,[]),(212667767122733,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(309793261168037,[]),(113738082160877,[]),(3,[]),(5,[]),(221972844796373,[]),(3,[]),(7,[]),(95,[]),(3,[]),(357741161941133,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_2_171 : safe 71270786665 70346908800 2 171 30 :=
  scan_sound 71270786665 70346908800 2 171 [(3,[]),(167630038335413,[]),(5,[]),(3,[]),(180477702602357,[]),(9795962729957,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(248897641153853,[]),(3,[]),(95,[]),(136192932011597,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(104949284692733,[]),(3,[]),(64430965648853,[]),(119198978218757,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_2_1_3_75 : safe 71270786665 70346908800 3 75 6 :=
  scan_sound 71270786665 70346908800 3 75 [(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[])] (by decide)

private lemma row_1_1_2_2_1 : certified 71270786665 70346908800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=78) (join z_1_1_2_2_1_1_75 z_1_1_2_2_1_1_171) (by decide)
  · exact block (n:=78) (join z_1_1_2_2_1_2_75 z_1_1_2_2_1_2_171) (by decide)
  · exact block (n:=6) z_1_1_2_2_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [59] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ _ _ _ => wide 636887074471 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3178798181957 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [59] := branch (takeCase (fun _ _ _ _ => wide 544943540279 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3672848988981 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [59] := branch (takeCase (fun _ _ _ _ => wide 1800966040613 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 59] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_75 : safe 38121583565 37610496000 1 75 48 :=
  scan_sound 38121583565 37610496000 1 75 [(3,[]),(7,[]),(166396490263,[]),(3,[]),(408147326819,[]),(5,[]),(3,[]),(321807270593,[]),(7,[]),(3,[]),(5,[]),(151648653241,[]),(3,[]),(277763597477,[]),(65,[]),(3,[]),(591613833611,[]),(364204889053,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(380224962151,[]),(3,[]),(890453494067,[]),(7,[]),(3,[]),(115,[]),(536155771243,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1004001357173,[]),(95,[]),(3,[]),(5,[]),(715105388461,[]),(3,[]),(7,[]),(990681711379,[]),(3,[]),(244470944831,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_1_171 : safe 38121583565 37610496000 1 171 26 :=
  scan_sound 38121583565 37610496000 1 171 [(3,[]),(466611918749,[]),(5,[]),(3,[]),(931545186563,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(603168401447,[]),(646337753689,[]),(3,[]),(1189391286341,[]),(1178873985823,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(482682068707,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_75 : safe 38121583565 37610496000 2 75 48 :=
  scan_sound 38121583565 37610496000 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(32583686842537,[]),(7,[]),(3,[]),(5,[]),(42826890366553,[]),(3,[]),(73471465402177,[]),(64012157030953,[]),(3,[]),(65,[]),(15755238144817,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(18851597618713,[]),(3,[]),(99907050362257,[]),(7,[]),(3,[]),(13503328124233,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(80270565761377,[]),(75597951261577,[]),(3,[]),(5,[]),(104102310702673,[]),(3,[]),(7,[]),(95,[]),(3,[]),(59325692865193,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_2_171 : safe 38121583565 37610496000 2 171 26 :=
  scan_sound 38121583565 37610496000 2 171 [(3,[]),(8839815848113,[]),(5,[]),(3,[]),(169556597917297,[]),(49017308276257,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(90136337432473,[]),(3,[]),(95,[]),(162518571436777,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_3_1_1_3_75 : safe 38121583565 37610496000 3 75 12 :=
  scan_sound 38121583565 37610496000 3 75 [(3,[]),(7,[]),(1542575868525943,[]),(3,[]),(65,[]),(5,[]),(3,[]),(4859732710785233,[]),(7,[]),(3,[]),(5,[]),(1765916737638649,[])] (by decide)

private lemma row_1_1_3_1_1 : certified 38121583565 37610496000 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=74) (join z_1_1_3_1_1_1_75 z_1_1_3_1_1_1_171) (by decide)
  · exact block (n:=74) (join z_1_1_3_1_1_2_75 z_1_1_3_1_1_2_171) (by decide)
  · exact block (n:=12) z_1_1_3_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_3_1 : certified 646128535 626841600 [59] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ _ _ _ => wide 238479494843 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 25301877330817 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [59] := branch (takeCase (fun _ _ _ _ => wide 272253307339 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9081458403761 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [59] := branch (takeCase (fun _ _ _ _ => wide 7744782466273 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 59] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [59] := branch (takeCase (fun _ _ _ _ => wide 122071137359 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 8107876808445 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [59] := branch (takeCase (fun _ _ _ _ => wide 959965646573 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 59] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 59] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [59] := branch (takeCase (fun _ _ _ _ => wide 17816278711391 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 59] := branch (takeCase row_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 43, 59] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_75 : safe 1369206215 1351848960 1 75 48 :=
  scan_sound 1369206215 1351848960 1 75 [(3,[]),(7,[]),(20540305213,[(4040404,4090304)]),(3,[]),(13856358017,[]),(5,[]),(3,[]),(12065544203,[]),(7,[]),(3,[]),(5,[]),(25124102323,[(2020202,2070302)]),(3,[]),(3468553175,[]),(65,[]),(3,[]),(7261377593,[]),(11761634623,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(8060984945,[]),(7,[]),(3,[]),(115,[]),(12685441753,[]),(3,[]),(11,[]),(5,[]),(3,[]),(39270252743,[(23,0)]),(95,[]),(3,[]),(5,[]),(25310954287,[]),(3,[]),(7,[]),(7646192401,[]),(3,[]),(8382631157,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_171 : safe 1369206215 1351848960 1 171 33 :=
  scan_sound 1369206215 1351848960 1 171 [(3,[]),(24557893247,[]),(5,[]),(3,[]),(29244829793,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(38007086573,[]),(29404075411,[]),(3,[]),(19581526967,[]),(26414342293,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(18351472897,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(7567591309,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_75 : safe 1369206215 1351848960 2 75 48 :=
  scan_sound 1369206215 1351848960 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(2063695032067,[]),(7,[]),(3,[]),(5,[]),(979914685843,[]),(3,[]),(1527811051915,[]),(2659719994243,[]),(3,[]),(65,[]),(1939673820379,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(2407349542651,[]),(7,[]),(3,[]),(1903962293731,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2337699324139,[]),(3076673287843,[]),(3,[]),(5,[]),(2244493971259,[]),(3,[]),(7,[]),(95,[]),(3,[]),(3443674144003,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_171 : safe 1369206215 1351848960 2 171 33 :=
  scan_sound 1369206215 1351848960 2 171 [(3,[]),(1036756926811,[]),(5,[]),(3,[]),(7378197026971,[]),(7071386866987,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(7592582992723,[]),(3,[]),(95,[]),(1658665275331,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(12547420713235,[]),(3,[]),(7385979223099,[]),(13329763502731,[]),(3,[]),(6621206838691,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_75 : safe 1369206215 1351848960 3 75 48 :=
  scan_sound 1369206215 1351848960 3 75 [(3,[]),(7,[]),(113077222773853,[]),(3,[]),(65,[]),(5,[]),(3,[]),(68819267217083,[]),(7,[]),(3,[]),(5,[]),(3338089557619,[]),(3,[]),(69584235006767,[]),(65,[]),(3,[]),(190236045566849,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(563075387527721,[]),(7,[]),(3,[]),(115,[]),(167065566982753,[]),(3,[]),(11,[]),(5,[]),(3,[]),(781488460546943,[]),(1235,[]),(3,[]),(5,[]),(206001854338999,[]),(3,[]),(7,[]),(1101020337018121,[]),(3,[]),(597362881679429,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_171 : safe 1369206215 1351848960 3 171 10 :=
  scan_sound 1369206215 1351848960 3 171 [(3,[]),(149367441297191,[]),(5,[]),(3,[]),(1394280617347193,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_4_75 : safe 1369206215 1351848960 4 75 3 :=
  scan_sound 1369206215 1351848960 4 75 [(3,[]),(7,[]),(4670752392207763,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1369206215 1351848960 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=81) (join z_1_2_1_1_1_1_75 z_1_2_1_1_1_1_171) (by decide)
  · exact block (n:=81) (join z_1_2_1_1_1_2_75 z_1_2_1_1_1_2_171) (by decide)
  · exact block (n:=58) (join z_1_2_1_1_1_3_75 z_1_2_1_1_1_3_171) (by decide)
  · exact block (n:=3) z_1_2_1_1_1_4_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 23206885 22530816 [59] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 69100735049 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 285281351755 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 187936020483377 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_75 : safe 58875867245 58160229120 1 75 48 :=
  scan_sound 58875867245 58160229120 1 75 [(3,[]),(7,[]),(513117098551,[]),(3,[]),(656002139651,[]),(5,[]),(3,[]),(497286578081,[]),(7,[]),(3,[]),(5,[]),(282631990681,[]),(3,[]),(665546177285,[]),(65,[]),(3,[]),(210124445483,[]),(392168252221,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(1113557692883,[]),(7,[]),(3,[]),(115,[]),(937666507531,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1297080620501,[]),(95,[]),(3,[]),(5,[]),(1067397804301,[]),(3,[]),(7,[]),(1160698137523,[]),(3,[]),(1162708455263,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_1_171 : safe 58875867245 58160229120 1 171 38 :=
  scan_sound 58875867245 58160229120 1 171 [(3,[]),(1306747870973,[]),(5,[]),(3,[]),(1522230416291,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1769342400071,[]),(1156507245625,[]),(3,[]),(662546991269,[]),(383733426751,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1614642470275,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1498754007847,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(722494942871,[]),(653077938313,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_75 : safe 58875867245 58160229120 2 75 48 :=
  scan_sound 58875867245 58160229120 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(55850516702089,[]),(7,[]),(3,[]),(5,[]),(20572447960633,[]),(3,[]),(110074880760097,[]),(103675010993929,[]),(3,[]),(65,[]),(138171279207697,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(142839279055729,[]),(7,[]),(3,[]),(72329310888745,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(57166158328129,[]),(65891711836777,[]),(3,[]),(5,[]),(152793868789297,[]),(3,[]),(7,[]),(95,[]),(3,[]),(95431390558345,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_2_171 : safe 58875867245 58160229120 2 171 38 :=
  scan_sound 58875867245 58160229120 2 171 [(3,[]),(110200949223313,[]),(5,[]),(3,[]),(18372905096785,[]),(148279883476993,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(129935522231929,[]),(3,[]),(95,[]),(142758168842185,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(316528406252473,[]),(3,[]),(309626982042673,[]),(206302613792545,[]),(3,[]),(615621852465001,[]),(5,[]),(3,[]),(95,[]),(220222966428697,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_2_1_3_75 : safe 58875867245 58160229120 3 75 8 :=
  scan_sound 58875867245 58160229120 3 75 [(3,[]),(7,[]),(2048073643618711,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3569850872017841,[])] (by decide)

private lemma row_1_2_1_2_1 : certified 58875867245 58160229120 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=86) (join z_1_2_1_2_1_1_75 z_1_2_1_2_1_1_171) (by decide)
  · exact block (n:=86) (join z_1_2_1_2_1_2_75 z_1_2_1_2_1_2_171) (by decide)
  · exact block (n:=8) z_1_2_1_2_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_2 : certified 997896055 969337152 [59] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ _ _ _ => wide 1652268459803 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 12720883095649 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [59] := branch (takeCase (fun _ _ _ _ => wide 222085128043 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 6639257493137 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [59] := branch (takeCase (fun _ _ _ _ => wide 17273396153281 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 59] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_75 : safe 31491742945 31148853120 1 75 48 :=
  scan_sound 31491742945 31148853120 1 75 [(3,[]),(7,[]),(395,[]),(3,[]),(522092880679,[]),(5,[]),(3,[]),(551153241901,[]),(7,[]),(3,[]),(5,[]),(507880935365,[]),(3,[]),(484559432257,[]),(65,[]),(3,[]),(388219954735,[]),(181972608281,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(758220514999,[]),(7,[]),(3,[]),(115,[]),(105946779791,[]),(3,[]),(11,[]),(5,[]),(3,[]),(386910885841,[]),(95,[]),(3,[]),(5,[]),(131654799785,[]),(3,[]),(7,[]),(809790212375,[]),(3,[]),(763982796499,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_171 : safe 31491742945 31148853120 1 171 48 :=
  scan_sound 31491742945 31148853120 1 171 [(3,[]),(661648728793,[]),(5,[]),(3,[]),(684366671431,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1043728191643,[]),(157968508133,[]),(3,[]),(831877008481,[]),(698232304691,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(845828879015,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(278018394107,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1169421982891,[]),(1430104791029,[]),(3,[]),(5,[]),(13,[]),(3,[]),(879412977631,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(90009707251,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_1_267 : safe 31491742945 31148853120 1 267 4 :=
  scan_sound 31491742945 31148853120 1 267 [(3,[]),(71883392761,[]),(1675001591819,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_75 : safe 31491742945 31148853120 2 75 48 :=
  scan_sound 31491742945 31148853120 2 75 [(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(24633035989109,[]),(7,[]),(3,[]),(5,[]),(44489202036581,[]),(3,[]),(43324278663341,[]),(45761303567093,[]),(3,[]),(65,[]),(2010741922781,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(24769649283773,[]),(7,[]),(3,[]),(21178553461013,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(77380236247757,[]),(136605108853973,[]),(3,[]),(5,[]),(132525638008061,[]),(3,[]),(7,[]),(95,[]),(3,[]),(86355350758517,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_171 : safe 31491742945 31148853120 2 171 48 :=
  scan_sound 31491742945 31148853120 2 171 [(3,[]),(14936980857437,[]),(5,[]),(3,[]),(22841501124509,[]),(153078297986573,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(93256837248677,[]),(3,[]),(95,[]),(219678150029237,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(95771091479141,[]),(3,[]),(138735386980733,[]),(274092857158829,[]),(3,[]),(145298115657557,[]),(5,[]),(3,[]),(95,[]),(146617717805381,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(205473100556453,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_2_267 : safe 31491742945 31148853120 2 267 4 :=
  scan_sound 31491742945 31148853120 2 267 [(3,[]),(65,[]),(259710766675397,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_2_1_1_3_75 : safe 31491742945 31148853120 3 75 14 :=
  scan_sound 31491742945 31148853120 3 75 [(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(3226622133800701,[]),(7,[]),(3,[]),(5,[]),(4441103055671813,[]),(3,[]),(1305788443659433,[])] (by decide)

private lemma row_1_2_2_1_1 : certified 31491742945 31148853120 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=100) (join z_1_2_2_1_1_1_75 (join z_1_2_2_1_1_1_171 z_1_2_2_1_1_1_267)) (by decide)
  · exact block (n:=100) (join z_1_2_2_1_1_2_75 (join z_1_2_2_1_1_2_171 z_1_2_2_1_1_2_267)) (by decide)
  · exact block (n:=14) z_1_2_2_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_2_1 : certified 533758355 519147552 [59] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ _ _ _ => wide 1387909230559 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 773049762797 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [59] := branch (takeCase (fun _ _ _ _ => wide 164430173615 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 27947837143189 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [59] := branch (takeCase (fun _ _ _ _ => wide 4628203764941 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 59] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [59] := branch (takeCase (fun _ _ _ _ => wide 29261126563 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5208859909049 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [59] := branch (takeCase (fun _ _ _ _ => wide 3420016669801 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 59] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [59] := branch (takeCase (fun _ _ _ _ => wide 3142438262357 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 12141401301185 11816260271928 [59] := branch (takeCase (fun _ _ _ _ => wide 65336219470559 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 59] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (capEnd (by decide))))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [59] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 59] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 43, 59] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_75 : safe 26014918085 25688678400 1 75 48 :=
  scan_sound 26014918085 25688678400 1 75 [(3,[]),(7,[]),(112402161007,[]),(3,[]),(35675894171,[]),(5,[]),(3,[]),(260832059177,[]),(7,[]),(3,[]),(5,[]),(264849916129,[]),(3,[]),(435860225453,[]),(65,[]),(3,[]),(273132747779,[]),(270006545317,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(498414701119,[]),(3,[]),(521474023403,[]),(7,[]),(3,[]),(115,[]),(113412493027,[]),(3,[]),(11,[]),(5,[]),(3,[]),(122696825597,[]),(95,[]),(3,[]),(5,[]),(506258181109,[]),(3,[]),(7,[]),(319748185291,[]),(3,[]),(746489712599,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_171 : safe 26014918085 25688678400 1 171 34 :=
  scan_sound 26014918085 25688678400 1 171 [(3,[]),(90351187301,[]),(5,[]),(3,[]),(70273410107,[]),(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(90390342143,[]),(722539820161,[]),(3,[]),(76527309389,[]),(227411755447,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(182921487643,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(998986468831,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_75 : safe 26014918085 25688678400 2 75 48 :=
  scan_sound 26014918085 25688678400 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(1392197516113,[]),(7,[]),(3,[]),(5,[]),(27145758773377,[]),(3,[]),(25932534415273,[]),(44899453903057,[]),(3,[]),(65,[]),(40408364352793,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(62690448922177,[]),(3,[]),(159642343033,[]),(7,[]),(3,[]),(56503209455857,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(40521799962313,[]),(47375372638513,[]),(3,[]),(5,[]),(38940159827257,[]),(3,[]),(7,[]),(95,[]),(3,[]),(90845759032657,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_171 : safe 26014918085 25688678400 2 171 34 :=
  scan_sound 26014918085 25688678400 2 171 [(3,[]),(78078899275417,[]),(5,[]),(3,[]),(69336087355993,[]),(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(17621651645377,[]),(3,[]),(95,[]),(25964806211473,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(194465287017217,[]),(3,[]),(247785596707897,[]),(42579574516393,[]),(3,[]),(69243373813297,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_75 : safe 26014918085 25688678400 3 75 16 :=
  scan_sound 26014918085 25688678400 3 75 [(3,[]),(7,[]),(2277373497214927,[]),(3,[]),(65,[]),(5,[]),(3,[]),(2612930387473337,[]),(7,[]),(3,[]),(5,[]),(1614635747427361,[]),(3,[]),(27176000164853,[]),(65,[]),(3,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 26014918085 25688678400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=82) (join z_1_3_1_1_1_1_75 z_1_3_1_1_1_1_171) (by decide)
  · exact block (n:=82) (join z_1_3_1_1_1_2_75 z_1_3_1_1_1_2_171) (by decide)
  · exact block (n:=16) z_1_3_1_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 440930815 428144640 [59] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 11186322611 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1901771521513 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [59] := branch (takeCase (fun _ _ _ _ => wide 110581077571 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2003030120345 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [59] := branch (takeCase (fun _ _ _ _ => wide 6213515687497 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 59] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [59] := branch (takeCase (fun _ _ _ _ => wide 60919748711 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1488532376773 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [59] := branch (takeCase (fun _ _ _ _ => wide 3526221807797 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 59] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [59] := branch (takeCase (fun _ _ _ _ => wide 1021121015857 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [59] := branch (takeCase (fun _ _ _ _ => wide 36032974145299 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 59] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (capEnd (by decide))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [59] := branch (takeCase (fun _ _ _ _ => wide 505945795319 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 59] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 43, 59] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [59] := branch (takeCase (fun _ _ _ _ => wide 72100778971 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 13698031484129 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [59] := branch (takeCase (fun _ _ _ _ => wide 1588583324689 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 59] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [59] := branch (takeCase (fun _ _ _ _ => wide 1532478588125 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 82315099605511 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [59] := branch (takeCase (fun _ _ _ _ => wide 78967093786583 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 59] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [59] := branch (takeCase (fun _ _ _ _ => wide 9129512206123 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 59] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 59] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [59] := branch (takeCase (fun _ _ _ _ => wide 1197364167193 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 103302411786683 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [59] := branch (takeCase (fun _ _ _ _ => wide 59696060884171 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 59] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [59] := branch (takeCase (fun _ _ _ _ => wide 39925539903311 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 59] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 59] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [59] := branch (takeCase (fun _ _ _ _ => wide 11230588522147 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 59] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 59] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 43, 59] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_75 : safe 936825305 927590400 1 75 48 :=
  scan_sound 936825305 927590400 1 75 [(3,[]),(7,[]),(107351779,[]),(3,[]),(13155498527,[(0,0)]),(5,[]),(3,[]),(11142995669,[]),(7,[]),(3,[]),(5,[]),(6222915373,[]),(3,[]),(8011651721,[]),(65,[]),(3,[]),(7146284903,[]),(3396706849,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8130240883,[]),(3,[]),(5599125551,[]),(7,[]),(3,[]),(115,[]),(16450667719,[]),(3,[]),(11,[]),(5,[]),(3,[]),(4975014809,[]),(95,[]),(3,[]),(5,[]),(12279304753,[]),(3,[]),(7,[]),(17452031887,[]),(3,[]),(4858700843,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_171 : safe 936825305 927590400 1 171 48 :=
  scan_sound 936825305 927590400 1 171 [(3,[]),(23696679137,[]),(5,[]),(3,[]),(4607599679,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(32757747251,[]),(12276600397,[]),(3,[]),(30884253353,[]),(12534789259,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(9859463071,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(30240041107,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1215348419,[]),(30038313181,[]),(3,[]),(5,[]),(13,[]),(3,[]),(32288803991,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(88677707,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_267 : safe 936825305 927590400 1 267 19 :=
  scan_sound 936825305 927590400 1 267 [(3,[]),(49804165889,[(19,0)]),(27611192611,[]),(3,[]),(5,[]),(16468723993,[]),(3,[]),(4994935061,[]),(4246406647,[]),(3,[]),(7,[]),(17,[]),(3,[]),(9630296777,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_75 : safe 936825305 927590400 2 75 48 :=
  scan_sound 936825305 927590400 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(808444152541,[]),(7,[]),(3,[]),(5,[]),(777182177869,[]),(3,[]),(175013688661,[]),(1948699726429,[]),(3,[]),(65,[]),(1636794208261,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(605431424269,[]),(3,[]),(1568857266661,[]),(7,[]),(3,[]),(1244770665469,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3758607278581,[]),(2914753662781,[]),(3,[]),(5,[]),(1568972710309,[]),(3,[]),(7,[]),(95,[]),(3,[]),(38022530269,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_171 : safe 936825305 927590400 2 171 48 :=
  scan_sound 936825305 927590400 2 171 [(3,[]),(1661038523269,[]),(5,[]),(3,[]),(2026706086981,[]),(686143376821,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(6738956919949,[]),(3,[]),(95,[]),(6677572792861,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(7327766997709,[]),(3,[]),(5129432495269,[]),(6923280946261,[]),(3,[]),(2625984196669,[]),(5,[]),(3,[]),(95,[]),(1829743974061,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(5192874579469,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_267 : safe 936825305 927590400 2 267 19 :=
  scan_sound 936825305 927590400 2 267 [(3,[]),(65,[]),(13474560025261,[]),(3,[]),(5,[]),(95,[]),(3,[]),(7507694818141,[]),(11518917156949,[]),(3,[]),(7,[]),(17,[]),(3,[]),(9514283912149,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_75 : safe 936825305 927590400 3 75 48 :=
  scan_sound 936825305 927590400 3 75 [(3,[]),(7,[]),(56831988538819,[]),(3,[]),(65,[]),(5,[]),(3,[]),(54328967153189,[]),(7,[]),(3,[]),(5,[]),(111971608420717,[]),(3,[]),(11504143985201,[]),(65,[]),(3,[]),(183755759846687,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(131049760576627,[]),(3,[]),(142045241171831,[]),(7,[]),(3,[]),(115,[]),(83115251647039,[]),(3,[]),(11,[]),(5,[]),(3,[]),(47765591639009,[]),(1235,[]),(3,[]),(5,[]),(427728662266537,[]),(3,[]),(7,[]),(578153324439703,[]),(3,[]),(580834657407707,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_171 : safe 936825305 927590400 3 171 17 :=
  scan_sound 936825305 927590400 3 171 [(3,[]),(2903492546873,[]),(5,[]),(3,[]),(418107505498919,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(63911088548531,[]),(305798051486413,[]),(3,[]),(398033792035217,[]),(156196313700859,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_75 : safe 936825305 927590400 4 75 5 :=
  scan_sound 936825305 927590400 4 75 [(3,[]),(7,[]),(3233640676811341,[]),(3,[]),(4097948703544381,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 936825305 927590400 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=115) (join z_2_1_1_1_1_1_75 (join z_2_1_1_1_1_1_171 z_2_1_1_1_1_1_267)) (by decide)
  · exact block (n:=115) (join z_2_1_1_1_1_2_75 (join z_2_1_1_1_1_2_171 z_2_1_1_1_1_2_267)) (by decide)
  · exact block (n:=65) (join z_2_1_1_1_1_3_75 z_2_1_1_1_1_3_171) (by decide)
  · exact block (n:=5) z_2_1_1_1_1_4_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_75 : safe 55272692995 54743293440 1 75 48 :=
  scan_sound 55272692995 54743293440 1 75 [(3,[]),(7,[]),(872104495481,[]),(3,[]),(653841531757,[]),(5,[]),(3,[]),(850386781231,[]),(7,[]),(3,[]),(5,[]),(635323152311,[]),(3,[]),(809188941835,[]),(65,[]),(3,[]),(674178113221,[]),(664218586451,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(113509681193,[]),(3,[]),(629896080541,[]),(7,[]),(3,[]),(115,[]),(1111617022181,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1402946888251,[]),(95,[]),(3,[]),(5,[]),(224319624323,[]),(3,[]),(7,[]),(1341289026749,[]),(3,[]),(820603034833,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_171 : safe 55272692995 54743293440 1 171 48 :=
  scan_sound 55272692995 54743293440 1 171 [(3,[]),(1655251526035,[]),(5,[]),(3,[]),(466857306061,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1245777724009,[]),(1654022732567,[]),(3,[]),(459213770347,[]),(16102025201,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(2064816688109,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(306595154825,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1633258887961,[]),(495309426119,[]),(3,[]),(5,[]),(13,[]),(3,[]),(197890081621,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(1341342500401,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_267 : safe 55272692995 54743293440 1 267 23 :=
  scan_sound 55272692995 54743293440 1 267 [(3,[]),(1995694897651,[]),(738394763321,[]),(3,[]),(5,[]),(529830742715,[]),(3,[]),(1719939453679,[]),(1489971865973,[]),(3,[]),(7,[]),(17,[]),(3,[]),(682727948491,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1704590831693,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_75 : safe 55272692995 54743293440 2 75 48 :=
  scan_sound 55272692995 54743293440 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(11429621012423,[]),(7,[]),(3,[]),(5,[]),(85234746624791,[]),(3,[]),(89676984413615,[]),(63204909626951,[]),(3,[]),(65,[]),(99499568638655,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(139358180275031,[]),(3,[]),(181392991979615,[]),(7,[]),(3,[]),(168457765723943,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(117317533347215,[]),(230177256653543,[]),(3,[]),(5,[]),(16508519254943,[]),(3,[]),(7,[]),(95,[]),(3,[]),(288226845853127,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_171 : safe 55272692995 54743293440 2 171 48 :=
  scan_sound 55272692995 54743293440 2 171 [(3,[]),(168337537523519,[]),(5,[]),(3,[]),(34344635841407,[]),(80854636842191,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(323784857583575,[]),(3,[]),(95,[]),(94748947924871,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(32166668400791,[]),(3,[]),(153505121408159,[]),(233425244485295,[]),(3,[]),(462740143385063,[]),(5,[]),(3,[]),(95,[]),(27236820997175,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(119148526401623,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_267 : safe 55272692995 54743293440 2 267 6 :=
  scan_sound 55272692995 54743293440 2 267 [(3,[]),(65,[]),(604570971861047,[]),(3,[]),(5,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_3_75 : safe 55272692995 54743293440 3 75 8 :=
  scan_sound 55272692995 54743293440 3 75 [(3,[]),(7,[]),(1154099567773721,[]),(3,[]),(65,[]),(5,[]),(3,[]),(5342937557802271,[])] (by decide)

private lemma row_2_1_1_1_2 : certified 55272692995 54743293440 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=119) (join z_2_1_1_1_2_1_75 (join z_2_1_1_1_2_1_171 z_2_1_1_1_2_1_267)) (by decide)
  · exact block (n:=102) (join z_2_1_1_1_2_2_75 (join z_2_1_1_1_2_2_171 z_2_1_1_1_2_2_267)) (by decide)
  · exact block (n:=8) z_2_1_1_1_2_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 15878395 15459840 [59] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ _ _ _ => wide 68954619541 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 20528531347823 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_75 : safe 40283488115 39907468800 1 75 48 :=
  scan_sound 40283488115 39907468800 1 75 [(3,[]),(7,[]),(441872832553,[]),(3,[]),(170555060189,[]),(5,[]),(3,[]),(126772272383,[]),(7,[]),(3,[]),(5,[]),(582534802951,[]),(3,[]),(783103992347,[]),(65,[]),(3,[]),(811696403381,[]),(107172540643,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(180344780761,[]),(3,[]),(854544515597,[]),(7,[]),(3,[]),(115,[]),(568099275733,[]),(3,[]),(11,[]),(5,[]),(3,[]),(689601682763,[]),(95,[]),(3,[]),(5,[]),(663613500691,[]),(3,[]),(7,[]),(249610768429,[]),(3,[]),(1120544926721,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_171 : safe 40283488115 39907468800 1 171 48 :=
  scan_sound 40283488115 39907468800 1 171 [(3,[]),(430890472739,[]),(5,[]),(3,[]),(1162605409853,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1417012321817,[]),(354312635239,[]),(3,[]),(92277882491,[]),(1362613914913,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(621482666077,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(550530211129,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(848696997833,[]),(992739240727,[]),(3,[]),(5,[]),(13,[]),(3,[]),(537196237637,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(1791666648929,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_267 : safe 40283488115 39907468800 1 267 27 :=
  scan_sound 40283488115 39907468800 1 267 [(3,[]),(1489293672323,[]),(1389357515497,[]),(3,[]),(5,[]),(2088258768331,[]),(3,[]),(612092849087,[]),(1096809867109,[]),(3,[]),(7,[]),(17,[]),(3,[]),(38017287899,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1228307994301,[]),(3,[]),(65,[]),(1334200052959,[]),(3,[]),(378972694451,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_75 : safe 40283488115 39907468800 2 75 48 :=
  scan_sound 40283488115 39907468800 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(3376071713047,[]),(7,[]),(3,[]),(5,[]),(48688180442983,[]),(3,[]),(40079672686207,[]),(7265075219863,[]),(3,[]),(65,[]),(83945355321487,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(115870587497383,[]),(3,[]),(3817777902127,[]),(7,[]),(3,[]),(33627288380023,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(141928014812767,[]),(165401491295287,[]),(3,[]),(5,[]),(42370402415983,[]),(3,[]),(7,[]),(95,[]),(3,[]),(154499896398103,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_171 : safe 40283488115 39907468800 2 171 48 :=
  scan_sound 40283488115 39907468800 2 171 [(3,[]),(219357191665423,[]),(5,[]),(3,[]),(59639668263247,[]),(141550022756767,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(141705193322023,[]),(3,[]),(95,[]),(134176038167767,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(251403201283303,[]),(3,[]),(187690493404783,[]),(408923585652607,[]),(3,[]),(115287625452343,[]),(5,[]),(3,[]),(95,[]),(419367896860807,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(387457367177383,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_267 : safe 40283488115 39907468800 2 267 18 :=
  scan_sound 40283488115 39907468800 2 267 [(3,[]),(65,[]),(567880367406727,[]),(3,[]),(5,[]),(95,[]),(3,[]),(231179356494487,[]),(630825803886463,[]),(3,[]),(7,[]),(17,[]),(3,[]),(474965884127743,[]),(5,[]),(3,[]),(13,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_3_75 : safe 40283488115 39907468800 3 75 11 :=
  scan_sound 40283488115 39907468800 3 75 [(3,[]),(7,[]),(1225182408389833,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1495950120221423,[]),(7,[]),(3,[]),(5,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 40283488115 39907468800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=123) (join z_2_1_1_2_1_1_75 (join z_2_1_1_2_1_1_171 z_2_1_1_2_1_1_267)) (by decide)
  · exact block (n:=114) (join z_2_1_1_2_1_2_75 (join z_2_1_1_2_1_2_171 z_2_1_1_2_1_2_267)) (by decide)
  · exact block (n:=11) z_2_1_1_2_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 682770985 665124480 [59] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 318334656005 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23533560715327 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [59] := branch (takeCase (fun _ _ _ _ => wide 183796917109 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7741883995151 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [59] := branch (takeCase (fun _ _ _ _ => wide 13930670761183 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_75 : safe 21546982015 21373228800 1 75 48 :=
  scan_sound 21546982015 21373228800 1 75 [(3,[]),(7,[]),(395,[]),(3,[]),(42156259129,[]),(5,[]),(3,[]),(84270089203,[]),(7,[]),(3,[]),(5,[]),(181057258331,[]),(3,[]),(324642002527,[]),(65,[]),(3,[]),(297329187121,[]),(146065046663,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(514254702341,[]),(3,[]),(251471217577,[]),(7,[]),(3,[]),(115,[]),(151751161553,[]),(3,[]),(11,[]),(5,[]),(3,[]),(71852498383,[]),(95,[]),(3,[]),(5,[]),(14499495671,[]),(3,[]),(7,[]),(324520097609,[]),(3,[]),(384322399501,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_171 : safe 21546982015 21373228800 1 171 48 :=
  scan_sound 21546982015 21373228800 1 171 [(3,[]),(156173817799,[]),(5,[]),(3,[]),(480349352473,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(36850137157,[]),(555583023419,[]),(3,[]),(522386453311,[]),(319084911533,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(412038174137,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(604479769829,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(936031884853,[]),(458230322987,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1065088897,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(865437632749,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_267 : safe 21546982015 21373228800 1 267 48 :=
  scan_sound 21546982015 21373228800 1 267 [(3,[]),(107971199143,[]),(955478603477,[]),(3,[]),(5,[]),(310066757711,[]),(3,[]),(850069446067,[]),(104986209569,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1169422576159,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1046502069401,[]),(3,[]),(65,[]),(480761627219,[]),(3,[]),(996094139671,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(105052199057,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(911676493921,[]),(331371276983,[]),(3,[]),(295,[]),(5,[]),(3,[]),(40180958413,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_363 : safe 21546982015 21373228800 1 363 5 :=
  scan_sound 21546982015 21373228800 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_75 : safe 21546982015 21373228800 2 75 48 :=
  scan_sound 21546982015 21373228800 2 75 [(3,[]),(7,[]),(16985,[]),(3,[]),(95,[]),(5,[]),(3,[]),(21773302691627,[]),(7,[]),(3,[]),(5,[]),(16670913813563,[]),(3,[]),(9748094590067,[]),(12535124717483,[]),(3,[]),(65,[]),(9932518654787,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(60471336946043,[]),(3,[]),(45784550429027,[]),(7,[]),(3,[]),(48442345877003,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(58913219762387,[]),(13109599240907,[]),(3,[]),(5,[]),(57094820466083,[]),(3,[]),(7,[]),(95,[]),(3,[]),(55022751516203,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_171 : safe 21546982015 21373228800 2 171 48 :=
  scan_sound 21546982015 21373228800 2 171 [(3,[]),(88718432795843,[]),(5,[]),(3,[]),(61434095346947,[]),(20899794596627,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(7063175964923,[]),(3,[]),(95,[]),(32567723656427,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(129471590438843,[]),(3,[]),(84082735333283,[]),(50237939199347,[]),(3,[]),(130418124645323,[]),(5,[]),(3,[]),(95,[]),(121039773137627,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(40672484411003,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_267 : safe 21546982015 21373228800 2 267 43 :=
  scan_sound 21546982015 21373228800 2 267 [(3,[]),(65,[]),(67301482255067,[]),(3,[]),(5,[]),(95,[]),(3,[]),(222253069658027,[]),(168272586765683,[]),(3,[]),(7,[]),(17,[]),(3,[]),(260859011172083,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(223014298436843,[]),(3,[]),(189033722236643,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(234038037998867,[]),(3,[]),(5,[]),(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_3_75 : safe 21546982015 21373228800 3 75 18 :=
  scan_sound 21546982015 21373228800 3 75 [(3,[]),(7,[]),(395,[]),(3,[]),(65,[]),(5,[]),(3,[]),(2814551818212643,[]),(7,[]),(3,[]),(5,[]),(1040652592746779,[]),(3,[]),(3325381501071607,[]),(65,[]),(3,[]),(2141268437235769,[]),(65,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 21546982015 21373228800 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=149) (join (join z_2_1_2_1_1_1_75 z_2_1_2_1_1_1_171) (join z_2_1_2_1_1_1_267 z_2_1_2_1_1_1_363)) (by decide)
  · exact block (n:=139) (join z_2_1_2_1_1_2_75 (join z_2_1_2_1_1_2_171 z_2_1_2_1_1_2_267)) (by decide)
  · exact block (n:=18) z_2_1_2_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 365203085 356220480 [59] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => wide 16006270465 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9621222542387 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [59] := branch (takeCase (fun _ _ _ _ => wide 82991321009 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7567565853571 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [59] := branch (takeCase (fun _ _ _ _ => wide 6274654118483 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 59] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [59] := branch (takeCase (fun _ _ _ _ => wide 43596999229 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5189388251111 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [59] := branch (takeCase (fun _ _ _ _ => wide 2309406920503 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 59] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [59] := branch (takeCase (fun _ _ _ _ => wide 588304393163 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 38435849361457 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [59] := branch (takeCase (fun _ _ _ _ => wide 80805167476961 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 59] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (capEnd (by decide))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [59] := branch (takeCase (fun _ _ _ _ => common 845 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 59] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 43, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_75 : safe 17799680795 17670597120 1 75 48 :=
  scan_sound 17799680795 17670597120 1 75 [(3,[]),(7,[]),(28438736881,[]),(3,[]),(149186924357,[]),(5,[]),(3,[]),(76468250231,[]),(7,[]),(3,[]),(5,[]),(186823965631,[]),(3,[]),(322259407475,[]),(65,[]),(3,[]),(227098742237,[]),(94212030331,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(242794160885,[]),(7,[]),(3,[]),(115,[]),(390932233981,[]),(3,[]),(11,[]),(5,[]),(3,[]),(493251730211,[]),(95,[]),(3,[]),(5,[]),(303792586027,[]),(3,[]),(7,[]),(546806454805,[]),(3,[]),(182582890121,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_171 : safe 17799680795 17670597120 1 171 48 :=
  scan_sound 17799680795 17670597120 1 171 [(3,[]),(221601663419,[]),(5,[]),(3,[]),(46905184421,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(50841468257,[]),(425334125599,[]),(3,[]),(545074339283,[]),(70961313961,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(555069563845,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(568941020545,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(726279371921,[]),(560410241359,[]),(3,[]),(5,[]),(13,[]),(3,[]),(261041969645,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(906719401193,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_267 : safe 17799680795 17670597120 1 267 48 :=
  scan_sound 17799680795 17670597120 1 267 [(3,[]),(941674736411,[]),(106358812849,[]),(3,[]),(5,[]),(978194572195,[]),(3,[]),(199064065847,[]),(552467857165,[]),(3,[]),(7,[]),(17,[]),(3,[]),(602051184947,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(48392176933,[]),(3,[]),(65,[]),(110536707415,[]),(3,[]),(732261805259,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(885128279485,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(737823365453,[]),(213117586411,[]),(3,[]),(295,[]),(5,[]),(3,[]),(634721014601,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_363 : safe 17799680795 17670597120 1 363 25 :=
  scan_sound 17799680795 17670597120 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(451928655619,[]),(3,[]),(13,[]),(95,[]),(3,[]),(365515662881,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(476133178267,[]),(3,[]),(1040562025967,[]),(13,[]),(3,[]),(11,[]),(74792904631,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_75 : safe 17799680795 17670597120 2 75 48 :=
  scan_sound 17799680795 17670597120 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(12452197271887,[]),(7,[]),(3,[]),(5,[]),(922764518431,[]),(3,[]),(20275004677111,[]),(30824436280783,[]),(3,[]),(65,[]),(28080318578311,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(45630059933479,[]),(7,[]),(3,[]),(25846303233967,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(64959832454359,[]),(51587939377519,[]),(3,[]),(5,[]),(69417555499111,[]),(3,[]),(7,[]),(95,[]),(3,[]),(82707995113807,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_171 : safe 17799680795 17670597120 2 171 48 :=
  scan_sound 17799680795 17670597120 2 171 [(3,[]),(54861089898247,[]),(5,[]),(3,[]),(79498343601991,[]),(64946910792727,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(75119381127391,[]),(3,[]),(95,[]),(115305637999375,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(153684415924639,[]),(3,[]),(119282488935271,[]),(103761464905975,[]),(3,[]),(4397158021231,[]),(5,[]),(3,[]),(95,[]),(120311874622015,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(184337318981983,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_267 : safe 17799680795 17670597120 2 267 48 :=
  scan_sound 17799680795 17670597120 2 267 [(3,[]),(65,[]),(5675405801023,[]),(3,[]),(5,[]),(95,[]),(3,[]),(109492104942799,[]),(46907734270711,[]),(3,[]),(7,[]),(17,[]),(3,[]),(98279752362871,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(3878840334607,[]),(3,[]),(8644491762343,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(87208181308951,[]),(3,[]),(5,[]),(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(29255603988943,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_363 : safe 17799680795 17670597120 2 363 4 :=
  scan_sound 17799680795 17670597120 2 363 [(3,[]),(5,[]),(65,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_75 : safe 17799680795 17670597120 3 75 20 :=
  scan_sound 17799680795 17670597120 3 75 [(3,[]),(7,[]),(780194586952081,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1215920793440231,[]),(7,[]),(3,[]),(5,[]),(1486644864270463,[]),(3,[]),(3562393776682283,[]),(65,[]),(3,[]),(3861372346056773,[]),(65,[]),(3,[]),(95,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 17799680795 17670597120 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=169) (join (join z_2_2_1_1_1_1_75 z_2_2_1_1_1_1_171) (join z_2_2_1_1_1_1_267 z_2_2_1_1_1_1_363)) (by decide)
  · exact block (n:=148) (join (join z_2_2_1_1_1_2_75 z_2_2_1_1_1_2_171) (join z_2_2_1_1_1_2_267 z_2_2_1_1_1_2_363)) (by decide)
  · exact block (n:=20) z_2_2_1_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 301689505 294509952 [59] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 268770129581 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11510465238967 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [59] := branch (takeCase (fun _ _ _ _ => wide 79588771357 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 26605788171335 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [59] := branch (takeCase (fun _ _ _ _ => wide 1542370196311 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 59] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [59] := branch (takeCase (fun _ _ _ _ => wide 19706167865 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2955119489275 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [59] := branch (takeCase (fun _ _ _ _ => wide 1554509702843 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 12829949579135 12554100266400 [59] := branch (takeCase (fun _ _ _ _ => wide 66466889208257 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 59] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [59] := branch (takeCase (fun _ _ _ _ => wide 519533632111 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 84551002193501 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [59] := branch (takeCase (fun _ _ _ _ => wide 28141001655757 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 59] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [59] := branch (takeCase (fun _ _ _ _ => wide 14004486804329 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 59] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 43, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [59] := branch (takeCase (fun _ _ _ _ => wide 3946608901 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2498194766783 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [59] := branch (takeCase (fun _ _ _ _ => wide 2846797885327 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 10598654000155 10353454848000 [59] := branch (takeCase (fun _ _ _ _ => wide 28835723060269 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 59] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [59] := branch (takeCase (fun _ _ _ _ => wide 149086147907 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 33050909688985 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [59] := branch (takeCase (fun _ _ _ _ => wide 43562735506889 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 59] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [59] := branch (takeCase (fun _ _ _ _ => wide 27143969956789 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 59] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [59] := branch (takeCase (fun _ _ _ _ => wide 368126196103 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 82088532911909 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [59] := branch (takeCase (fun _ _ _ _ => wide 12375400518805 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 59] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [59] := branch (takeCase (fun _ _ _ _ => wide 13959570459665 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 59] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 59] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [59] := branch (takeCase (fun _ _ _ _ => wide 8346702662461 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 59] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 59] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 43, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_75 : safe 12178728965 12063744000 1 75 48 :=
  scan_sound 12178728965 12063744000 1 75 [(3,[]),(7,[]),(9646775983,[]),(3,[]),(127435631579,[]),(5,[]),(3,[]),(116729921513,[]),(7,[]),(3,[]),(5,[]),(10841496481,[]),(3,[]),(100567714157,[]),(65,[]),(3,[]),(4145910851,[]),(42850902373,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(64058705791,[]),(3,[]),(315238741547,[]),(7,[]),(3,[]),(115,[]),(316189200163,[]),(3,[]),(11,[]),(5,[]),(3,[]),(213517935293,[]),(95,[]),(3,[]),(5,[]),(77175102901,[]),(3,[]),(7,[]),(357617654539,[]),(3,[]),(176200904471,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_171 : safe 12178728965 12063744000 1 171 48 :=
  scan_sound 12178728965 12063744000 1 171 [(3,[]),(351924681509,[]),(5,[]),(3,[]),(139317532283,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(164671518527,[]),(449819658049,[]),(3,[]),(196692448781,[]),(274445469943,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(192332234587,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(474563359,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(410226472463,[]),(9028904977,[]),(3,[]),(5,[]),(13,[]),(3,[]),(495929094707,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(636560762039,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_267 : safe 12178728965 12063744000 1 267 25 :=
  scan_sound 12178728965 12063744000 1 267 [(3,[]),(344564403653,[]),(477313488367,[]),(3,[]),(5,[]),(472305262141,[]),(3,[]),(434482496297,[]),(625130952979,[]),(3,[]),(7,[]),(17,[]),(3,[]),(570099288749,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(138319366651,[]),(3,[]),(65,[]),(42025473289,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_75 : safe 12178728965 12063744000 2 75 48 :=
  scan_sound 12178728965 12063744000 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(1575860595217,[]),(7,[]),(3,[]),(5,[]),(6216123761473,[]),(3,[]),(13467932311657,[]),(21945073782673,[]),(3,[]),(65,[]),(24232182708697,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(12658107570433,[]),(3,[]),(41660945601337,[]),(7,[]),(3,[]),(24373171730353,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1502227531657,[]),(35471124508657,[]),(3,[]),(5,[]),(9135404403193,[]),(3,[]),(7,[]),(95,[]),(3,[]),(32898422660113,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_171 : safe 12178728965 12063744000 2 171 48 :=
  scan_sound 12178728965 12063744000 2 171 [(3,[]),(38818908748633,[]),(5,[]),(3,[]),(44081928029977,[]),(49548659403337,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(14422767691393,[]),(3,[]),(95,[]),(7739173643857,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(62516303504833,[]),(3,[]),(4846379536633,[]),(89432381385577,[]),(3,[]),(124439227241713,[]),(5,[]),(3,[]),(95,[]),(137448409848097,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(34510704072193,[]),(7,[]),(3,[]),(65,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_267 : safe 12178728965 12063744000 2 267 25 :=
  scan_sound 12178728965 12063744000 2 267 [(3,[]),(65,[]),(25483825241377,[]),(3,[]),(5,[]),(95,[]),(3,[]),(73081483502737,[]),(112255236030313,[]),(3,[]),(7,[]),(17,[]),(3,[]),(117429384028393,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(114612308419153,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_75 : safe 12178728965 12063744000 3 75 24 :=
  scan_sound 12178728965 12063744000 3 75 [(3,[]),(7,[]),(922168845422863,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1282239738437753,[]),(7,[]),(3,[]),(5,[]),(1197694905962209,[]),(3,[]),(1673018579051957,[]),(65,[]),(3,[]),(1716159337095899,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 12178728965 12063744000 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=121) (join z_3_1_1_1_1_1_75 (join z_3_1_1_1_1_1_171 z_3_1_1_1_1_1_267)) (by decide)
  · exact block (n:=121) (join z_3_1_1_1_1_2_75 (join z_3_1_1_1_1_2_171 z_3_1_1_1_1_2_267)) (by decide)
  · exact block (n:=24) z_3_1_1_1_1_3_75 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 206419135 201062400 [59] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 122593341683 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1799042723497 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [59] := branch (takeCase (fun _ _ _ _ => wide 54186004099 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5817758910041 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [59] := branch (takeCase (fun _ _ _ _ => wide 2609769328393 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 59] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [59] := branch (takeCase (fun _ _ _ _ => wide 31985025959 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 2012753319301 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [59] := branch (takeCase (fun _ _ _ _ => wide 2084246103413 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 80147618011087 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [59] := branch (takeCase (fun _ _ _ _ => wide 18396378228191 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 59] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [59] := branch (takeCase (fun _ _ _ _ => wide 1099720238833 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 65193336622787 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [59] := branch (takeCase (fun _ _ _ _ => wide 45607309384531 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 59] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [59] := branch (takeCase (fun _ _ _ _ => wide 5415183433271 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 59] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 43, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_75 : safe 231395850335 229814323200 1 75 48 :=
  scan_sound 231395850335 229814323200 1 75 [(3,[]),(7,[]),(3384959357557,[]),(3,[]),(2437691239961,[]),(5,[]),(3,[]),(1455316801427,[]),(7,[]),(3,[]),(5,[]),(1210195866619,[]),(3,[]),(3393059025023,[]),(65,[]),(3,[]),(3932186034449,[]),(1846103340967,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(5287482541193,[]),(7,[]),(3,[]),(115,[]),(2862923200177,[]),(3,[]),(11,[]),(5,[]),(3,[]),(5376111729647,[]),(95,[]),(3,[]),(5,[]),(5964046631959,[]),(3,[]),(7,[]),(3139572869161,[]),(3,[]),(3061070798189,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_171 : safe 231395850335 229814323200 1 171 48 :=
  scan_sound 231395850335 229814323200 1 171 [(3,[]),(5114895449831,[]),(5,[]),(3,[]),(6408609041657,[]),(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3190447655333,[]),(2537720872411,[]),(3,[]),(1190834029919,[]),(41111721997,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(1628086697113,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(7013149215301,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(4303585053077,[]),(1506284430283,[]),(3,[]),(5,[]),(13,[]),(3,[]),(9343096105313,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(11099943830861,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_267 : safe 231395850335 229814323200 1 267 48 :=
  scan_sound 231395850335 229814323200 1 267 [(3,[]),(1665597945287,[]),(3277100787253,[]),(3,[]),(5,[]),(3380344119919,[]),(3,[]),(6882325036883,[]),(6400044122881,[]),(3,[]),(7,[]),(17,[]),(3,[]),(12115057607231,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(7743619308409,[]),(3,[]),(65,[]),(1533367652851,[]),(3,[]),(13348369360439,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(14210162032753,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(15894673411649,[]),(4237802009047,[]),(3,[]),(295,[]),(5,[]),(3,[]),(15570784163117,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_1_363 : safe 231395850335 229814323200 1 363 38 :=
  scan_sound 231395850335 229814323200 1 363 [(3,[]),(5,[]),(115,[]),(3,[]),(7,[]),(9222639366991,[]),(3,[]),(13,[]),(95,[]),(3,[]),(6660174685541,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(12733681292359,[]),(3,[]),(15924699448043,[]),(13,[]),(3,[]),(11,[]),(17119537203667,[]),(3,[]),(7,[]),(5,[]),(3,[]),(59016381737,[]),(14182545692863,[]),(3,[]),(5,[]),(7,[]),(3,[]),(12562684972373,[]),(15253938608011,[]),(3,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_2_75 : safe 231395850335 229814323200 2 75 48 :=
  scan_sound 231395850335 229814323200 2 75 [(3,[]),(7,[]),(215,[]),(3,[]),(95,[]),(5,[]),(3,[]),(126379628376523,[]),(7,[]),(3,[]),(5,[]),(116586620916187,[]),(3,[]),(299207700897043,[]),(344250245197387,[]),(3,[]),(65,[]),(291197166031843,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(374082295425283,[]),(7,[]),(3,[]),(474387834286507,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(972048562998643,[]),(750368932837483,[]),(3,[]),(5,[]),(4418512039747,[]),(3,[]),(7,[]),(95,[]),(3,[]),(207843413022667,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_2_1_1_1_2_171 : safe 231395850335 229814323200 2 171 12 :=
  scan_sound 231395850335 229814323200 2 171 [(3,[]),(499756427926627,[]),(5,[]),(3,[]),(599699688126883,[]),(650395771484083,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(1104340273310107,[])] (by decide)

private lemma row_3_2_1_1_1 : certified 231395850335 229814323200 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=182) (join (join z_3_2_1_1_1_1_75 z_3_2_1_1_1_1_171) (join z_3_2_1_1_1_1_267 z_3_2_1_1_1_1_363)) (by decide)
  · exact block (n:=60) (join z_3_2_1_1_1_2_75 z_3_2_1_1_1_2_171) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [59] := branch (takeCase row_3_2_1_1_1 (takeCase (fun _ _ _ _ => wide 1842939416993 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [59] := branch (takeCase (fun _ _ _ _ => wide 1460191853521 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 47799664182371 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [59] := branch (takeCase (fun _ _ _ _ => wide 62204684226547 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 59] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [59] := branch (takeCase (fun _ _ _ _ => wide 1012758241181 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5338199025031 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [59] := branch (takeCase (fun _ _ _ _ => wide 34092067323287 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 59] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [59] := branch (takeCase (fun _ _ _ _ => wide 7501591020907 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 59] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [59] := branch (takeCase (fun _ _ _ _ => wide 79599736537 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 38048691079163 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [59] := branch (takeCase (fun _ _ _ _ => wide 8090173230859 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 59] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [59] := branch (takeCase (fun _ _ _ _ => wide 7905335563919 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 59] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 59] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [59] := branch (takeCase (fun _ _ _ _ => wide 9844794968803 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 59] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 59] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [59] := branch (takeCase (fun _ _ _ _ => wide 11218284229 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1300598810879 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 75129474418189 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [59] := branch (takeCase (fun _ _ _ _ => wide 841741882063 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23219657149181 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [59] := branch (takeCase (fun _ _ _ _ => wide 6439960801261 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 59] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [59] := branch (takeCase (fun _ _ _ _ => wide 223009827203 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5677101583961 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [59] := branch (takeCase (fun _ _ _ _ => wide 17120270596361 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 59] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [59] := branch (takeCase (fun _ _ _ _ => wide 14531364001141 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 59] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [59] := branch (takeCase (fun _ _ _ _ => wide 34268418247 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 77500565286245 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [59] := branch (takeCase (fun _ _ _ _ => wide 23489794588885 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 59] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [59] := branch (takeCase (fun _ _ _ _ => wide 1173830667281 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 59] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 59] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [59] := branch (takeCase (fun _ _ _ _ => wide 4359140184829 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 59] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 59] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [59] := branch (takeCase (fun _ _ _ _ => wide 122728672153 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9687278851643 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [59] := branch (takeCase (fun _ _ _ _ => wide 6411633884491 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 59] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [59] := branch (takeCase (fun _ _ _ _ => wide 504704993231 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 59] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 59] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [59] := branch (takeCase (fun _ _ _ _ => wide 6493201594147 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 59] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 59] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 12593425007215 12301023651840 [59] := branch (takeCase (fun _ _ _ _ => wide 96537612407473 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [43, 59] := branch (takeCase row_5_3_1_1 (capEnd (by decide)))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 43, 59] := branch (takeCase row_5_3_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 59] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (capEnd (by decide)))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [59] := branch (takeCase (fun _ _ _ _ => wide 2278328423101 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 59] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 10430565310685 10178645942080 [59] := branch (takeCase (fun _ _ _ _ => wide 5313623128907 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [43, 59] := branch (takeCase row_6_1_2_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 59] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (capEnd (by decide))))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [59] := branch (takeCase (fun _ _ _ _ => wide 42304669301743 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 59] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 59] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 59] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [59] := branch (takeCase (fun _ _ _ _ => wide 36448189524337 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 59] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 59] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 59] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 43, 59] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 57, 59, 65, 69, 95, 115, 129, 177, 195, 215, 247, 285, 295, 299, 345, 437, 559, 645, 741, 767, 817, 885, 897, 989, 1121, 1235, 1311, 1357, 1495, 1677, 2185, 2301, 2451, 2537, 2795, 2967, 3363, 3705, 3835, 4071, 4085, 4485, 4945, 5605, 5681, 6555, 6785, 7611, 8385, 10621, 11505, 12255, 12685, 12857, 14573, 14835, 16815, 17043, 17641, 18791, 20355, 25783, 28405, 31863, 32981, 38055, 38571, 43719, 48203, 52923, 53105, 56373, 58351, 64285, 72865, 77349, 85215, 88205, 93955, 98943, 128915, 144609, 159315, 164905, 175053, 192855, 218595, 241015, 244283, 264615, 281865, 291755, 335179, 386745, 494715, 626639, 723045, 732849, 758563, 875265, 1005537, 1108669, 1221415, 1675895, 1879917, 2275689, 3133195, 3326007, 3664245, 3792815, 5027685, 5543345, 9399585, 11378445, 14412697, 16630035, 43238091, 72063485]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 216190455 39 31 209588745 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*43^g*59^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*43^g*59^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 59 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 216190455 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 59))
  have ml : 75^3 ≤ m := by
    change 75*(75*75) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 75 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 75 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 75^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 75) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 216190455*75^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 75 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 75) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*43^g*59^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)), base, sigSum (by norm_num : Nat.Prime 13), sigSum (by norm_num : Nat.Prime 19), sigSum (by norm_num : Nat.Prime 23), sigSum (by norm_num : Nat.Prime 43), sigSum (by norm_num : Nat.Prime 59)]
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
    have lim : 3*N*75^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*59^(h-1)*m
  have en : 3*N*m = 216190455*M := by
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
  have pq : 75*75 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (43238091*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 216190455*M = 43238091*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (43238091*M) := (show Odd 43238091 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 59 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (59, 1, false)] 75 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*59^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := caseJ
