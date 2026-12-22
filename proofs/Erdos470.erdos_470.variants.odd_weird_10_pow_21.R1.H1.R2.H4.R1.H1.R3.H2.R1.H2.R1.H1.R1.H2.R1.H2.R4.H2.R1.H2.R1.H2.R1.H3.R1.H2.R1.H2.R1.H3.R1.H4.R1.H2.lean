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
    85 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 85 n)
    (cap : 10^21 ≤ 3*(N*(85+2*n)^a)*(85+2*n)^2 ∨
      D*(85+2*n)^3 ≤ N*(84+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 85+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (84+2*n) (by omega)
      rw [show 84+2*n+1 = 85+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (84+2*n)^3*z) eq
      have pos : 0 < (84+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-42) (by omega)
  rw [show 85+2*(k-42)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : ¬ f ∣ 5) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+5 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo ((Nat.dvd_add_right dn).mp dz)

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 85 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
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
  | [] => 3*N*85^3 < 10^21 → ∀ a, 1 ≤ a → a ≤ 5 → barrier N D a
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*xs.prod*85^3) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*xs.prod*85^3) :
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
private lemma z_1_1_1_1_1_1_85 : safe 64734995 63866880 1 85 48 :=
  scan_sound 64734995 63866880 1 85 [(5,[]),(3,[]),(531471071,[(41,0),(2020202,2071302),(5030304,4071703),(17,0),(13,0),(2020202,2071302),(3040904,4072904),(71,0),(23,0),(19,0),(5040903,3072303),(2020202,2071702),(3050409,5071707),(2020202,2071302),(43,0),(2020202,2072902),(4080403,3071303),(13,0),(3040504,4071304),(2020202,2071702),(17,0),(2020202,2071302),(29,0),(2020202,2071902),(3050405,13071705),(2020202,2073102),(7030304,4071303),(73,0),(19,0),(2020202,2071302),(13,0),(23,0),(4030311,5072303),(2020202,2071302),(5040503,3071303),(47,0),(37,0),(17,0),(5030304,4071703),(2020202,2071302),(4050403,3071303),(41,0),(3040904,4071304),(13,0),(4030305,8071303),(2020202,2071702),(53,0),(19,0),(31,0),(61,0)]),(7,[]),(3,[]),(5,[]),(1174503655,[(19,0),(2020202,2070302),(17,0),(2020202,2070302),(5,0),(2020202,2070302),(23,0),(2020202,2070302),(47,0),(5,0),(3030303,3070303),(2020202,2070302),(13,0),(2020202,2070302),(5,0),(2020202,2070302),(3030303,3070303),(59,0),(5040704,4070304),(5,0),(3030303,3070303),(2020202,2070302),(89,0),(2020202,2070302),(5,0),(13,0),(67,0),(2020202,2070302),(3030303,3070303),(5,0),(7040504,4070304),(2020202,2070302),(3030303,3070303),(2020202,2070302),(5,0),(31,0),(17,0),(53,0),(13,0),(5,0),(3030303,3070303),(2020202,2070302),(5041104,4070304)]),(3,[]),(1241557883,[(2020202,2130802),(3070413,9190807),(2020202,2130502),(5,0),(2020202,2370502),(4050403,3130803),(2020202,2190802),(3040704,4130504),(5,0),(4030305,5130503),(13,0),(8040703,3130803),(31,0),(5,0),(2020202,2190502),(67,0),(19,0),(4050403,3310503),(5,0),(3040904,4190504),(23,0),(4030307,8130803),(43,0),(5,0),(73,0),(37,0),(2020202,2130802),(53,0),(5,0),(4070403,3190503),(2020202,2190802),(3041304,4130804),(2020202,2190502),(5,0),(59,0),(19,0),(13,0),(3050405,5130507),(5,0),(5030304,4130503)]),(65,[]),(3,[]),(388344917,[(2020202,2070402),(47,0),(2020202,2070402),(5,0),(43,0),(4040403,3070403),(2020202,2070402),(3050905,5070405),(5,0),(19,0),(13,0),(5050703,3070403),(67,0),(5,0),(29,0),(17,0),(2020202,2070402),(37,0),(5,0),(3070509,9070407),(2020202,2070402),(4030304,4070403),(83,0),(5,0),(2020202,2070402),(3040404,4070404),(2020202,2070402),(5030305,5070403),(5,0),(4040403,3070403),(2020202,2070402),(3050907,5070407),(17,0),(5,0),(2020202,2070402)]),(36689731,[(17,0),(3030303,3090303),(2020202,2090302),(43,0),(2020202,2090302),(4050407,5090307),(19,0),(3030303,3090303),(2020202,2090302),(3030303,3090303),(89,0),(8040704,4090304),(13,0),(3030303,3090303),(31,0),(3030303,3090303),(2020202,2090302),(17,0),(2020202,2090302),(3030303,3090303),(2020202,2090302),(29,0),(2020202,2090302),(5040504,4090304),(2020202,2090302),(13,0),(2020202,2090302),(3030303,3090303),(2020202,2090302),(47,0),(2020202,2090302),(53,0),(59,0)]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(676394233,[(5,0),(17,0),(47,0),(2020202,2070302),(4040404,4070304),(5,0),(13,0),(2020202,2070302),(29,0),(43,0),(5,0),(2020202,2070302),(3030303,3070303),(2020202,2070302),(23,0),(5,0),(19,0),(2020202,2070302),(17,0),(13,0),(5,0),(2020202,2070302),(5080505,5070305),(2020202,2070302),(3030303,3070303)]),(3,[]),(1008715181,[(4040403,3070403),(53,0),(5,0),(31,0),(23,0),(2020202,2070402),(9050903,3070403),(5,0),(89,0),(37,0),(13,0),(2020202,2070402),(5,0),(2020202,2070402),(3050708,5070407),(47,0),(4030304,4070403),(5,0),(41,0),(2020202,2070402),(29,0),(61,0),(5,0)]),(7,[]),(3,[]),(115,[]),(1721473141,[(13,0),(3030303,3070303),(2020202,2070302),(17,0),(2020202,2070302),(5051307,5070307),(2020202,2070302),(79,0),(59,0),(3030303,3070303),(2020202,2070302),(4040404,4070304),(2020202,2070302),(13,0),(2020202,2070302),(3030303,3070303),(137,0),(5050505,13070305),(2020202,2070302),(3030303,3070303),(17,0)]),(3,[]),(11,[]),(5,[]),(3,[]),(1683092651,[(2020202,2070702),(4030305,7070703),(29,0),(23,0),(13,0),(3050411,5070707),(19,0),(47,0),(2020202,2070702),(37,0),(17,0),(61,0),(2020202,2070702),(53,0),(2020202,2070702),(5040703,3070703),(2020202,2070702),(13,0)]),(95,[]),(3,[]),(5,[]),(1798612339,[(23,0),(2020202,2090302),(5,0),(2020202,2090302),(61,0),(2020202,2090302),(43,0),(5,0),(3030303,3090303),(41,0),(3030303,3090303),(53,0),(5,0),(2020202,2090302),(89,0),(13,0),(3030303,3090303)]),(3,[]),(7,[]),(13563853,[(2020202,2070302),(5,0),(2020202,2070302),(13,0),(2020202,2070302),(3030303,3070303),(5,0),(4040404,4070304),(2020202,2070302),(3030303,3070303),(23,0),(5,0),(2020202,2070302),(5050507,5070307),(17,0)]),(3,[]),(302054945,[(3040404,4070404),(2020202,2070402),(5030308,5070403),(2020202,2070402),(5,0),(61,0),(47,0),(2020202,2070402),(17,0),(5,0),(13,0),(2020202,2070402),(3040404,4070404),(2020202,2070402)]),(13,[]),(3,[]),(1005263747,[(25030304,4070503),(2020202,2070802),(5,0),(2020202,2070802),(3040504,4070504),(13,0),(4030307,7070803),(5,0),(47,0),(2020202,2070502),(17,0),(2020202,2070802),(5,0)]),(5,[]),(3,[]),(1645060061,[(2020202,2090402),(5050903,3090403),(2020202,2090402),(61,0),(101,0),(8030323,17090403),(13,0),(4040403,3090403),(2020202,2090402),(17,0),(2020202,2090402),(4030304,4090403),(2020202,2090402)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_181 : safe 64734995 63866880 1 181 21 :=
  scan_sound 64734995 63866880 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1922097977,[(5,0),(5030305,5070403),(13,0),(4040403,3070403),(53,0),(5,0),(2020202,2070402),(47,0),(2020202,2070402),(7050903,3070403),(5,0)]),(2399613511,[(2020202,2090302),(4070413,19090307),(23,0),(5,0),(19,0),(13,0),(2020202,2090302),(7041104,4090304),(5,0),(3030303,3090303),(2020202,2090302)]),(3,[]),(1800532955,[(163,0),(37,0),(2020202,2070702),(5040703,3070503),(5,0),(3070407,8070507),(61,0),(5030304,4070703),(2020202,2070502),(5,0),(19,0)]),(355156801,[(13,0),(17,0),(43,0),(131,0),(3030303,3090303),(2020202,2090302),(3030303,3090303),(67,0),(23,0),(97,0)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_85 : safe 64734995 63866880 2 85 48 :=
  scan_sound 64734995 63866880 2 85 [(5,[]),(3,[]),(82030994935,[]),(7,[]),(3,[]),(5,[]),(87645632071,[]),(3,[]),(111371849311,[]),(130479488119,[]),(3,[]),(65,[]),(60889262191,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(176235269767,[]),(3,[]),(191508298255,[]),(7,[]),(3,[]),(14245856599,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(197085970495,[]),(14621288215,[]),(3,[]),(5,[]),(153043822927,[]),(3,[]),(7,[]),(95,[]),(3,[]),(258843335671,[]),(13,[]),(3,[]),(186251674351,[]),(5,[]),(3,[]),(348701732143,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_181 : safe 64734995 63866880 2 181 21 :=
  scan_sound 64734995 63866880 2 181 [(179579782015,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(258872376583,[]),(3,[]),(95,[]),(441258251191,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_85 : safe 64734995 63866880 3 85 48 :=
  scan_sound 64734995 63866880 3 85 [(5,[]),(3,[]),(594481678031,[]),(7,[]),(3,[]),(5,[]),(2001983281063,[]),(3,[]),(7768391298419,[]),(65,[]),(3,[]),(4298694624893,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(351943831033,[]),(3,[]),(7350833611397,[]),(7,[]),(3,[]),(115,[]),(2342541359581,[]),(3,[]),(11,[]),(5,[]),(3,[]),(24419958789251,[]),(1235,[]),(3,[]),(5,[]),(19943267655643,[]),(3,[]),(7,[]),(22551619623397,[]),(3,[]),(43346381415473,[]),(13,[]),(3,[]),(53254794013067,[]),(5,[]),(3,[]),(70979564597141,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_3_181 : safe 64734995 63866880 3 181 21 :=
  scan_sound 64734995 63866880 3 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(71745754491065,[]),(5555107108807,[]),(3,[]),(43043262062483,[]),(8410735539601,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_4_85 : safe 64734995 63866880 4 85 24 :=
  scan_sound 64734995 63866880 4 85 [(5,[]),(3,[]),(737177087435623,[]),(7,[]),(3,[]),(5,[]),(911998568563975,[]),(3,[]),(1304594987246839,[]),(1388213361506407,[]),(3,[]),(1148720574719671,[]),(1602051720322327,[]),(3,[]),(232261649754439,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1218453936522631,[]),(3,[]),(2822607038597719,[])] (by decide)

private lemma row_1_1_1_1_1 : certified 64734995 63866880 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=69) (join z_1_1_1_1_1_1_85 z_1_1_1_1_1_1_181) (by decide)
  · exact block (n:=69) (join z_1_1_1_1_1_2_85 z_1_1_1_1_1_2_181) (by decide)
  · exact block (n:=69) (join z_1_1_1_1_1_3_85 z_1_1_1_1_1_3_181) (by decide)
  · exact block (n:=24) z_1_1_1_1_1_4_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_85 : safe 3430954735 3386127360 1 85 48 :=
  scan_sound 3430954735 3386127360 1 85 [(5,[]),(3,[]),(49935049027,[]),(7,[]),(3,[]),(5,[]),(59975594027,[]),(3,[]),(28794772207,[]),(65,[]),(3,[]),(6103842721,[]),(50775709847,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(8896676405,[]),(3,[]),(24278752921,[]),(7,[]),(3,[]),(115,[]),(40011808577,[]),(3,[]),(11,[]),(5,[]),(3,[]),(88868310367,[]),(95,[]),(3,[]),(5,[]),(67111717895,[]),(3,[]),(7,[]),(14709472313,[]),(3,[]),(91212102589,[]),(13,[]),(3,[]),(12700492759,[]),(5,[]),(3,[]),(63305041417,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_181 : safe 3430954735 3386127360 1 181 24 :=
  scan_sound 3430954735 3386127360 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(41542614901,[]),(43308718091,[]),(3,[]),(125958411727,[]),(113843277917,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(123918268949,[]),(3,[]),(95,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_85 : safe 3430954735 3386127360 2 85 48 :=
  scan_sound 3430954735 3386127360 2 85 [(5,[]),(3,[]),(3761780028155,[]),(7,[]),(3,[]),(5,[]),(3105836728331,[]),(3,[]),(4155861286595,[]),(3719884895099,[]),(3,[]),(65,[]),(5306017932947,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(4413020537675,[]),(3,[]),(5215907097011,[]),(7,[]),(3,[]),(687996145883,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(11996518474019,[]),(2669489105819,[]),(3,[]),(5,[]),(3726487501811,[]),(3,[]),(7,[]),(95,[]),(3,[]),(11896875362555,[]),(13,[]),(3,[]),(5654381548307,[]),(5,[]),(3,[]),(5450475088979,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_2_181 : safe 3430954735 3386127360 2 181 24 :=
  scan_sound 3430954735 3386127360 2 181 [(20210877698915,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(17279214751691,[]),(3,[]),(95,[]),(5670283309499,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(20882162333579,[]),(3,[]),(15551811369203,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_3_85 : safe 3430954735 3386127360 3 85 37 :=
  scan_sound 3430954735 3386127360 3 85 [(5,[]),(3,[]),(472673541157747,[]),(7,[]),(3,[]),(5,[]),(232097590541291,[]),(3,[]),(677501167131655,[]),(65,[]),(3,[]),(784130158691881,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(792718183266101,[]),(3,[]),(980211887735569,[]),(7,[]),(3,[]),(115,[]),(1441672308144137,[]),(3,[]),(11,[]),(5,[]),(3,[]),(563963607959767,[]),(1235,[]),(3,[]),(5,[]),(1955063453729231,[])] (by decide)

private lemma row_1_1_1_1_2 : certified 3430954735 3386127360 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=72) (join z_1_1_1_1_2_1_85 z_1_1_1_1_2_1_181) (by decide)
  · exact block (n:=72) (join z_1_1_1_1_2_2_85 z_1_1_1_1_2_2_181) (by decide)
  · exact block (n:=37) z_1_1_1_1_2_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1 : certified 1221415 1182720 [53] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ _ _ _ => wide 11743471231 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 863804126819 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 37938542906167 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_85 : safe 2783604785 2747727360 1 85 48 :=
  scan_sound 2783604785 2747727360 1 85 [(5,[]),(3,[]),(7867580957,[]),(7,[]),(3,[]),(5,[]),(40961933365,[]),(3,[]),(47479480817,[]),(65,[]),(3,[]),(56095602047,[]),(15549467977,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(2571053419,[]),(3,[]),(7862152583,[]),(7,[]),(3,[]),(115,[]),(28917045727,[]),(3,[]),(11,[]),(5,[]),(3,[]),(494851457,[]),(95,[]),(3,[]),(5,[]),(77321995225,[]),(3,[]),(7,[]),(83066227687,[]),(3,[]),(61292980451,[]),(13,[]),(3,[]),(62540722697,[]),(5,[]),(3,[]),(84593685527,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_181 : safe 2783604785 2747727360 1 181 26 :=
  scan_sound 2783604785 2747727360 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(3735098411,[]),(93377657941,[]),(3,[]),(89919505169,[]),(85701949507,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(71569477003,[]),(3,[]),(95,[]),(115,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_85 : safe 2783604785 2747727360 2 85 48 :=
  scan_sound 2783604785 2747727360 2 85 [(5,[]),(3,[]),(3757522206565,[]),(7,[]),(3,[]),(5,[]),(3823757437525,[]),(3,[]),(2988653523613,[]),(1885757810917,[]),(3,[]),(65,[]),(2369167643341,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(365961276181,[]),(3,[]),(7536895779757,[]),(7,[]),(3,[]),(8804203128709,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(10300307449405,[]),(252772435141,[]),(3,[]),(5,[]),(685698693997,[]),(3,[]),(7,[]),(95,[]),(3,[]),(7937034358117,[]),(13,[]),(3,[]),(6515105544781,[]),(5,[]),(3,[]),(15701318294797,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_2_181 : safe 2783604785 2747727360 2 181 26 :=
  scan_sound 2783604785 2747727360 2 181 [(3014005066237,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(15643440899221,[]),(3,[]),(95,[]),(3340344357541,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(25122856264405,[]),(3,[]),(15818421336685,[]),(1339465473949,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_3_85 : safe 2783604785 2747727360 3 85 40 :=
  scan_sound 2783604785 2747727360 3 85 [(5,[]),(3,[]),(356102881813997,[]),(7,[]),(3,[]),(5,[]),(385340939582581,[]),(3,[]),(543060168412121,[]),(65,[]),(3,[]),(195540764456951,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1022218355201131,[]),(3,[]),(1047685104644111,[]),(7,[]),(3,[]),(115,[]),(3652227060247,[]),(3,[]),(11,[]),(5,[]),(3,[]),(237253892104457,[]),(1235,[]),(3,[]),(5,[]),(462582885949201,[]),(3,[]),(7,[]),(192715269719599,[])] (by decide)

private lemma row_1_1_1_2_1 : certified 2783604785 2747727360 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=74) (join z_1_1_1_2_1_1_85 z_1_1_1_2_1_1_181) (by decide)
  · exact block (n:=74) (join z_1_1_1_2_1_2_85 z_1_1_1_2_1_2_181) (by decide)
  · exact block (n:=40) z_1_1_1_2_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2 : certified 52520845 50883840 [53] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ _ _ _ => wide 24911041121 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 96778727677 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5977466539433 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [53] := branch (takeCase (fun _ _ _ _ => wide 11511465151 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 87977922467 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 60062915429239 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [53] := branch (takeCase (fun _ _ _ _ => wide 1001659008445 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 52656309265001 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 53] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_85 : safe 1488904885 1471599360 1 85 48 :=
  scan_sound 1488904885 1471599360 1 85 [(5,[]),(3,[]),(14422312057,[]),(7,[]),(3,[]),(5,[]),(18603422129,[]),(3,[]),(10156055101,[]),(65,[]),(3,[]),(23383832179,[]),(4593531317,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(32957320559,[]),(3,[]),(28832547547,[]),(7,[]),(3,[]),(115,[]),(14909086547,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7962820237,[]),(95,[]),(3,[]),(5,[]),(9240506117,[]),(3,[]),(7,[]),(34872739259,[]),(3,[]),(32493606535,[]),(13,[]),(3,[]),(345686389,[]),(5,[]),(3,[]),(20785219627,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_1_181 : safe 1488904885 1471599360 1 181 39 :=
  scan_sound 1488904885 1471599360 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(34142943535,[]),(38293902161,[]),(3,[]),(14341285597,[]),(33397456487,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(61510468367,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(8843379967,[]),(57451230497,[]),(3,[]),(5,[]),(13,[]),(3,[]),(67125091171,[]),(11,[]),(3,[]),(215,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_85 : safe 1488904885 1471599360 2 85 48 :=
  scan_sound 1488904885 1471599360 2 85 [(5,[]),(3,[]),(628468835873,[]),(7,[]),(3,[]),(5,[]),(1786419091025,[]),(3,[]),(647604273401,[]),(156644537249,[]),(3,[]),(65,[]),(3330668420969,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1855130546705,[]),(3,[]),(785443047113,[]),(7,[]),(3,[]),(915017935553,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(3311963850521,[]),(4441998383873,[]),(3,[]),(5,[]),(3310244462729,[]),(3,[]),(7,[]),(95,[]),(3,[]),(837092247329,[]),(13,[]),(3,[]),(5611457042153,[]),(5,[]),(3,[]),(4153984011689,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_2_181 : safe 1488904885 1471599360 2 181 39 :=
  scan_sound 1488904885 1471599360 2 181 [(1921197757145,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(9935430810257,[]),(3,[]),(95,[]),(9224600750177,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(3500825321681,[]),(3,[]),(7614582316937,[]),(6841208950265,[]),(3,[]),(3937681421825,[]),(5,[]),(3,[]),(95,[]),(2655040269617,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(4187930108177,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_85 : safe 1488904885 1471599360 3 85 48 :=
  scan_sound 1488904885 1471599360 3 85 [(5,[]),(3,[]),(171461565142537,[]),(7,[]),(3,[]),(5,[]),(214804141688561,[]),(3,[]),(279687023302405,[]),(65,[]),(3,[]),(254604101156491,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(190689831418991,[]),(3,[]),(169745500780483,[]),(7,[]),(3,[]),(115,[]),(154275850945067,[]),(3,[]),(11,[]),(5,[]),(3,[]),(269705869381237,[]),(1235,[]),(3,[]),(5,[]),(57104496645341,[]),(3,[]),(7,[]),(487297316745059,[]),(3,[]),(825796683846391,[]),(13,[]),(3,[]),(73054713944749,[]),(5,[]),(3,[]),(825214091382067,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_2_1_1_3_181 : safe 1488904885 1471599360 3 181 3 :=
  scan_sound 1488904885 1471599360 3 181 [(65,[]),(3,[]),(5,[])] (by decide)

private lemma row_1_1_2_1_1 : certified 1488904885 1471599360 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=87) (join z_1_1_2_1_1_1_85 z_1_1_2_1_1_1_181) (by decide)
  · exact block (n:=87) (join z_1_1_2_1_1_2_85 z_1_1_2_1_1_2_181) (by decide)
  · exact block (n:=51) (join z_1_1_2_1_1_3_85 z_1_1_2_1_1_3_181) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_2_1 : certified 28092545 27251840 [53] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ _ _ _ => wide 1415082477 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 618107480537 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 43253738979733 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [53] := branch (takeCase (fun _ _ _ _ => wide 7388096627 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 190098173479 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 26574910541579 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [53] := branch (takeCase (fun _ _ _ _ => wide 31323210137 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 24325789062229 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [53] := branch (takeCase (fun _ _ _ _ => wide 12754283787275 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 53] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (capEnd (by decide))))))

private lemma row_1_1_3_1 : certified 646128535 626841600 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 53] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (capEnd (by decide)))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [53] := branch (takeCase (fun _ _ _ _ => wide 30126596609 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3815577291037 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [53] := branch (takeCase (fun _ _ _ _ => wide 2922447398147 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 53] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (capEnd (by decide))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [53] := branch (takeCase (fun _ _ _ _ => common 65 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 53] := branch (takeCase row_1_1_5_1 (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [53] := branch (takeCase (fun _ _ _ _ => wide 54197027036657 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 53] := branch (takeCase row_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1 : certified 1235 1120 [23, 43, 53] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_85 : safe 1229964905 1216664064 1 85 48 :=
  scan_sound 1229964905 1216664064 1 85 [(5,[]),(3,[]),(2871729029,[]),(7,[]),(3,[]),(5,[]),(104207520349,[]),(3,[]),(10625565689,[]),(13,[]),(3,[]),(70339890935,[]),(9109011985,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(89105034047,[]),(7,[]),(3,[]),(23,[]),(21620465239,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17393146889,[]),(19,[]),(3,[]),(5,[]),(43087494433,[]),(3,[]),(7,[]),(25662426271,[]),(3,[]),(58181818235,[]),(13,[]),(3,[]),(105449395409,[]),(5,[]),(3,[]),(2161919567,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_181 : safe 1229964905 1216664064 1 181 48 :=
  scan_sound 1229964905 1216664064 1 181 [(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(42309775619,[]),(66381124477,[]),(3,[]),(199063962137,[]),(48483570139,[(167,0)]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(53,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(162116773219,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(49939576979,[]),(255903675661,[]),(3,[]),(5,[]),(13,[]),(3,[]),(101007690023,[]),(11,[]),(3,[]),(43,[]),(7,[]),(3,[]),(233683091099,[]),(5,[]),(3,[]),(46296869105,[]),(270171566323,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_85 : safe 1229964905 1216664064 2 85 48 :=
  scan_sound 1229964905 1216664064 2 85 [(5,[]),(3,[]),(1479987902221,[]),(7,[]),(3,[]),(5,[]),(8001844646269,[]),(3,[]),(12028588218373,[]),(11868836744845,[]),(3,[]),(13,[]),(2189844480949,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(8546314963861,[]),(7,[]),(3,[]),(817422131245,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(18793118141605,[]),(27487078853485,[]),(3,[]),(5,[]),(11356973290837,[]),(3,[]),(7,[]),(19,[]),(3,[]),(27378021864205,[]),(13,[]),(3,[]),(1077343165237,[]),(5,[]),(3,[]),(8542203674101,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_2_181 : safe 1229964905 1216664064 2 181 48 :=
  scan_sound 1229964905 1216664064 2 181 [(5939315405413,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(32901222267325,[]),(3,[]),(19,[]),(24586639952461,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(37284469720573,[]),(3,[]),(42413864560213,[]),(61322415699205,[]),(3,[]),(21973080044653,[]),(5,[]),(3,[]),(19,[]),(46122322791901,[]),(3,[]),(5,[]),(13,[]),(3,[]),(43,[]),(11,[]),(3,[]),(74819705297725,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(72705065708509,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_85 : safe 1229964905 1216664064 3 85 48 :=
  scan_sound 1229964905 1216664064 3 85 [(5,[]),(3,[]),(7868240745941,[]),(7,[]),(3,[]),(5,[]),(162722420069533,[]),(3,[]),(762251835713825,[]),(65,[]),(3,[]),(28201009455407,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(635,[]),(3,[]),(453473148130823,[]),(7,[]),(3,[]),(115,[]),(264635629784143,[]),(3,[]),(11,[]),(5,[]),(3,[]),(273647920377809,[]),(247,[]),(3,[]),(5,[]),(233296438712857,[]),(3,[]),(7,[]),(774417761713447,[]),(3,[]),(452258202180395,[]),(13,[]),(3,[]),(1104082878408617,[]),(5,[]),(3,[]),(1240248906593975,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_3_181 : safe 1229964905 1216664064 3 181 7 :=
  scan_sound 1229964905 1216664064 3 181 [(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5036557767247235,[]),(270897050515453,[])] (by decide)

private lemma row_1_2_1_1_1 : certified 1229964905 1216664064 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=96) (join z_1_2_1_1_1_1_85 z_1_2_1_1_1_1_181) (by decide)
  · exact block (n:=96) (join z_1_2_1_1_1_2_85 z_1_2_1_1_1_2_181) (by decide)
  · exact block (n:=55) (join z_1_2_1_1_1_3_85 z_1_2_1_1_1_3_181) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1 : certified 23206885 22530816 [53] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ _ _ _ => wide 22398074345 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 255270790501 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 140918681679473 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_2 : certified 997896055 969337152 [53] := branch (takeCase (fun _ _ _ _ => wide 10041371191 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1322785990907 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 29361581343919 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [53] := branch (takeCase (fun _ _ _ _ => wide 312345149989 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5968937327153 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [53] := branch (takeCase (fun _ _ _ _ => wide 35055459884527 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 53] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_1 : certified 533758355 519147552 [53] := branch (takeCase (fun _ _ _ _ => wide 1416499979 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 716029152991 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9251838624227 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [53] := branch (takeCase (fun _ _ _ _ => wide 1040208720977 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5301255901093 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [53] := branch (takeCase (fun _ _ _ _ => wide 5086915083683 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 53] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 53] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (capEnd (by decide))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [53] := branch (takeCase (fun _ _ _ _ => wide 5146095505115 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 53] := branch (takeCase row_1_2_4_1 (capEnd (by decide)))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [53] := branch (takeCase (fun _ _ _ _ => common 13 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 53] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 23465 21336 [23, 43, 53] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_85 : safe 23369333195 23119810560 1 85 48 :=
  scan_sound 23369333195 23119810560 1 85 [(5,[]),(3,[]),(181304506631,[]),(7,[]),(3,[]),(5,[]),(124783568335,[]),(3,[]),(363583964483,[]),(65,[]),(3,[]),(358494046733,[]),(21196829131,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(440684336401,[]),(3,[]),(140330890661,[]),(7,[]),(3,[]),(115,[]),(270108242221,[]),(3,[]),(11,[]),(5,[]),(3,[]),(303805787891,[]),(95,[]),(3,[]),(5,[]),(725922875515,[]),(3,[]),(7,[]),(58655380165,[]),(3,[]),(347314096121,[]),(13,[]),(3,[]),(662260153355,[]),(5,[]),(3,[]),(497002817621,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_181 : safe 23369333195 23119810560 1 181 48 :=
  scan_sound 23369333195 23119810560 1 181 [(11765,[]),(3,[]),(5,[]),(11,[]),(3,[]),(361193654609,[]),(847590699055,[]),(3,[]),(609181654691,[]),(154279305241,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(556195663729,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(335085761921,[]),(817494817375,[]),(3,[]),(5,[]),(13,[]),(3,[]),(105737114909,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(877527263321,[]),(5,[]),(3,[]),(1099603455851,[]),(75752269729,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_1_277 : safe 23369333195 23119810560 1 277 2 :=
  scan_sound 23369333195 23119810560 1 277 [(774216014707,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_85 : safe 23369333195 23119810560 2 85 48 :=
  scan_sound 23369333195 23119810560 2 85 [(5,[]),(3,[]),(14829213255775,[]),(7,[]),(3,[]),(5,[]),(42107419108399,[]),(3,[]),(14186573529223,[]),(26408434248415,[]),(3,[]),(65,[]),(6856554579991,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(36377813295727,[]),(3,[]),(58011993880759,[]),(7,[]),(3,[]),(77379033755839,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(96675928606567,[]),(97461671163007,[]),(3,[]),(5,[]),(52005583816183,[]),(3,[]),(7,[]),(95,[]),(3,[]),(36670902236767,[]),(13,[]),(3,[]),(118725712461463,[]),(5,[]),(3,[]),(129347112122071,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_181 : safe 23369333195 23119810560 2 181 48 :=
  scan_sound 23369333195 23119810560 2 181 [(905,[]),(3,[]),(5,[]),(11,[]),(3,[]),(65,[]),(19616555605231,[]),(3,[]),(95,[]),(183619867551775,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(72662004046255,[]),(3,[]),(148398868901623,[]),(6042575865223,[]),(3,[]),(120422303911807,[]),(5,[]),(3,[]),(95,[]),(50537618755663,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(100335783134575,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(207439768230991,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_2_277 : safe 23369333195 23119810560 2 277 2 :=
  scan_sound 23369333195 23119810560 2 277 [(95,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_3_1_1_1_3_85 : safe 23369333195 23119810560 3 85 12 :=
  scan_sound 23369333195 23119810560 3 85 [(5,[]),(3,[]),(2625361725319031,[]),(7,[]),(3,[]),(5,[]),(259836512468623,[]),(3,[]),(3954270431363195,[]),(65,[]),(3,[]),(1297260292417013,[])] (by decide)

private lemma row_1_3_1_1_1 : certified 23369333195 23119810560 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=98) (join z_1_3_1_1_1_1_85 (join z_1_3_1_1_1_1_181 z_1_3_1_1_1_1_277)) (by decide)
  · exact block (n:=98) (join z_1_3_1_1_1_2_85 (join z_1_3_1_1_1_2_181 z_1_3_1_1_1_2_277)) (by decide)
  · exact block (n:=12) z_1_3_1_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_3_1_1 : certified 440930815 428144640 [53] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ _ _ _ => wide 129566538131 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3570261181351 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [53] := branch (takeCase (fun _ _ _ _ => wide 158132349901 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7695224291897 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [53] := branch (takeCase (fun _ _ _ _ => wide 4495895791591 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 53] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [53] := branch (takeCase (fun _ _ _ _ => wide 36992333417 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 3936117466597 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [53] := branch (takeCase (fun _ _ _ _ => wide 1090569034811 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 53] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (capEnd (by decide))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 53] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (capEnd (by decide))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [53] := branch (takeCase (fun _ _ _ _ => wide 41449462972121 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 53] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 445835 405440 [23, 43, 53] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [53] := branch (takeCase (fun _ _ _ _ => wide 250633623733 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11445184246145 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [53] := branch (takeCase (fun _ _ _ _ => wide 5096549818783 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 53] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (capEnd (by decide))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [53] := branch (takeCase (fun _ _ _ _ => wide 5376952009427 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 343982235766599 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [53] := branch (takeCase (fun _ _ _ _ => wide 275969045065817 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 53] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 53] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 53] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [53] := branch (takeCase (fun _ _ _ _ => wide 241069783831 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 34455409171355 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [53] := branch (takeCase (fun _ _ _ _ => wide 29266235540677 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 53] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [53] := branch (takeCase (fun _ _ _ _ => wide 30011856609281 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 53] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 53] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (capEnd (by decide))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [53] := branch (takeCase (fun _ _ _ _ => wide 156121596093805 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 53] := branch (takeCase row_1_6_1_1 (capEnd (by decide)))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 53] := branch (takeCase row_1_6_1 (capEnd (by decide)))

private lemma row_1 : certified 65 56 [19, 23, 43, 53] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_85 : safe 841554935 834831360 1 85 48 :=
  scan_sound 841554935 834831360 1 85 [(5,[]),(3,[]),(748330907,[]),(7,[]),(3,[]),(5,[]),(12518841283,[(37,0)]),(3,[]),(16023623591,[(0,0)]),(65,[]),(3,[]),(12756366185,[]),(8132163727,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(15054430621,[]),(3,[]),(7803941921,[]),(7,[]),(3,[]),(115,[]),(11746367497,[]),(3,[]),(11,[]),(5,[]),(3,[]),(21289759127,[]),(95,[]),(3,[]),(5,[]),(5871354751,[]),(3,[]),(7,[]),(9381754561,[]),(3,[]),(18287197541,[]),(13,[]),(3,[]),(6036739535,[]),(5,[]),(3,[]),(15147191057,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_181 : safe 841554935 834831360 1 181 48 :=
  scan_sound 841554935 834831360 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(107428061,[]),(25414249123,[]),(3,[]),(23984570759,[]),(25924988677,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(35623633021,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(28823612237,[]),(18614932243,[]),(3,[]),(5,[]),(13,[]),(3,[]),(34797428537,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(30870915653,[]),(5,[]),(3,[]),(20190437807,[]),(19692711661,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_277 : safe 841554935 834831360 1 277 48 :=
  scan_sound 841554935 834831360 1 277 [(330853399,[]),(3,[]),(6251366747,[]),(21328549849,[]),(3,[]),(7,[]),(17,[]),(3,[]),(24304642919,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(24460227985,[]),(3,[]),(65,[]),(51757886203,[(5,0)]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(39746493385,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(16907809049,[]),(2200171327,[]),(3,[]),(28423473347,[]),(5,[]),(3,[]),(23542193957,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_373 : safe 841554935 834831360 1 373 1 :=
  scan_sound 841554935 834831360 1 373 [(11446317559,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_85 : safe 841554935 834831360 2 85 48 :=
  scan_sound 841554935 834831360 2 85 [(5,[]),(3,[]),(1225244432659,[]),(7,[]),(3,[]),(5,[]),(1537375477411,[]),(3,[]),(1222650977563,[]),(1528071699859,[]),(3,[]),(65,[]),(336261961579,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(1043853628387,[]),(3,[]),(2152024124299,[]),(7,[]),(3,[]),(2140150926835,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(2713270846075,[]),(1653927841459,[]),(3,[]),(5,[]),(2041824334795,[]),(3,[]),(7,[]),(95,[]),(3,[]),(1122626750227,[]),(13,[]),(3,[]),(531946006507,[]),(5,[]),(3,[]),(2098246223659,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_181 : safe 841554935 834831360 2 181 48 :=
  scan_sound 841554935 834831360 2 181 [(2954743005883,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(358909324387,[]),(3,[]),(95,[]),(4089914572243,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(6758505201187,[]),(3,[]),(1579511810251,[]),(3024140319259,[]),(3,[]),(9011351701939,[]),(5,[]),(3,[]),(95,[]),(7508115409987,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(442513426147,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(11129672226883,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_277 : safe 841554935 834831360 2 277 48 :=
  scan_sound 841554935 834831360 2 277 [(95,[]),(3,[]),(785215900819,[]),(6436688280091,[]),(3,[]),(7,[]),(17,[]),(3,[]),(14119272324763,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(1487906324947,[]),(3,[]),(14737181472523,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2018827052731,[]),(3,[]),(5,[]),(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(13285456498579,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_2_373 : safe 841554935 834831360 2 373 1 :=
  scan_sound 841554935 834831360 2 373 [(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_85 : safe 841554935 834831360 3 85 48 :=
  scan_sound 841554935 834831360 3 85 [(5,[]),(3,[]),(54988935180107,[]),(7,[]),(3,[]),(5,[]),(61057131234691,[]),(3,[]),(162511975125887,[]),(65,[]),(3,[]),(37910207706161,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(294760635416221,[]),(3,[]),(94688900150873,[]),(7,[]),(3,[]),(115,[]),(273376748698897,[]),(3,[]),(11,[]),(5,[]),(3,[]),(188396375544527,[]),(1235,[]),(3,[]),(5,[]),(296198097362311,[]),(3,[]),(7,[]),(259237448987449,[]),(3,[]),(659710258988981,[]),(13,[]),(3,[]),(819897955455479,[]),(5,[]),(3,[]),(200972030403497,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_3_181 : safe 841554935 834831360 3 181 14 :=
  scan_sound 841554935 834831360 3 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1142595730961501,[]),(813437222895139,[]),(3,[]),(1180098089367071,[]),(975105460233877,[]),(3,[]),(7,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_4_85 : safe 841554935 834831360 4 85 1 :=
  scan_sound 841554935 834831360 4 85 [(5,[])] (by decide)

private lemma row_2_1_1_1_1 : certified 841554935 834831360 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=145) (join (join z_2_1_1_1_1_1_85 z_2_1_1_1_1_1_181) (join z_2_1_1_1_1_1_277 z_2_1_1_1_1_1_373)) (by decide)
  · exact block (n:=145) (join (join z_2_1_1_1_1_2_85 z_2_1_1_1_1_2_181) (join z_2_1_1_1_1_2_277 z_2_1_1_1_1_2_373)) (by decide)
  · exact block (n:=62) (join z_2_1_1_1_1_3_85 z_2_1_1_1_1_3_181) (by decide)
  · exact block (n:=1) z_2_1_1_1_1_4_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_85 : safe 44602411555 44261521920 1 85 48 :=
  scan_sound 44602411555 44261521920 1 85 [(5,[]),(3,[]),(314955562639,[]),(7,[]),(3,[]),(5,[]),(527535760151,[]),(3,[]),(743464308715,[]),(65,[]),(3,[]),(629798040805,[]),(295336037939,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(286934915273,[]),(3,[]),(1107992611261,[]),(7,[]),(3,[]),(115,[]),(246879001349,[]),(3,[]),(11,[]),(5,[]),(3,[]),(189910162459,[]),(95,[]),(3,[]),(5,[]),(1025205399395,[]),(3,[]),(7,[]),(1261291818461,[]),(3,[]),(175801740913,[]),(13,[]),(3,[]),(188739583603,[]),(5,[]),(3,[]),(890993101549,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_181 : safe 44602411555 44261521920 1 181 48 :=
  scan_sound 44602411555 44261521920 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1039127296777,[]),(136156936823,[]),(3,[]),(283027727947,[]),(791659589009,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1029746300969,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1971823956409,[]),(2131992118055,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1044237759349,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(1076161692625,[]),(5,[]),(3,[]),(2251464335059,[]),(1904144562905,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_277 : safe 44602411555 44261521920 1 277 48 :=
  scan_sound 44602411555 44261521920 1 277 [(2265695382683,[]),(3,[]),(494044436815,[]),(1988563051925,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1536630888619,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1935642143597,[]),(3,[]),(65,[]),(601858423919,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(2611631048645,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1443525765589,[]),(1138789991459,[]),(3,[]),(2106008984599,[]),(5,[]),(3,[]),(155754328369,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_1_373 : safe 44602411555 44261521920 1 373 10 :=
  scan_sound 44602411555 44261521920 1 373 [(1199464109819,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1387997995465,[]),(5,[]),(3,[]),(65,[]),(17,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_85 : safe 44602411555 44261521920 2 85 48 :=
  scan_sound 44602411555 44261521920 2 85 [(5,[]),(3,[]),(17668063564583,[]),(7,[]),(3,[]),(5,[]),(31404927206519,[]),(3,[]),(933084190223,[]),(63150533406119,[]),(3,[]),(65,[]),(80766505517855,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(120356795671223,[]),(3,[]),(22150706642111,[]),(7,[]),(3,[]),(103120518542471,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(181731122435567,[]),(47777908151879,[]),(3,[]),(5,[]),(33609595491839,[]),(3,[]),(7,[]),(95,[]),(3,[]),(146554026235175,[]),(13,[]),(3,[]),(69995545373087,[]),(5,[]),(3,[]),(169231364908511,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_181 : safe 44602411555 44261521920 2 181 48 :=
  scan_sound 44602411555 44261521920 2 181 [(105871566164783,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(176601425925431,[]),(3,[]),(95,[]),(340918720004327,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(85808178054647,[]),(3,[]),(289501703375615,[]),(349293240819983,[]),(3,[]),(361988110056263,[]),(5,[]),(3,[]),(95,[]),(6551984984471,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(550059180966839,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(598280349218711,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_2_277 : safe 44602411555 44261521920 2 277 9 :=
  scan_sound 44602411555 44261521920 2 277 [(95,[]),(3,[]),(222120251447975,[]),(541537269506831,[]),(3,[]),(7,[]),(17,[]),(3,[]),(68849373967247,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_2_3_85 : safe 44602411555 44261521920 3 85 5 :=
  scan_sound 44602411555 44261521920 3 85 [(5,[]),(3,[]),(771243877431679,[]),(7,[]),(3,[])] (by decide)

private lemma row_2_1_1_1_2 : certified 44602411555 44261521920 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=154) (join (join z_2_1_1_1_2_1_85 z_2_1_1_1_2_1_181) (join z_2_1_1_1_2_1_277 z_2_1_1_1_2_1_373)) (by decide)
  · exact block (n:=105) (join z_2_1_1_1_2_2_85 (join z_2_1_1_1_2_2_181 z_2_1_1_1_2_2_277)) (by decide)
  · exact block (n:=5) z_2_1_1_1_2_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1 : certified 15878395 15459840 [53] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ _ _ _ => wide 394742319547 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 15086563622447 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_85 : safe 36186862205 35916721920 1 85 48 :=
  scan_sound 36186862205 35916721920 1 85 [(5,[]),(3,[]),(257683778129,[]),(7,[]),(3,[]),(5,[]),(278050472137,[]),(3,[]),(705862679669,[]),(65,[]),(3,[]),(596193636539,[]),(329685409069,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(36914657623,[]),(3,[]),(511971940067,[]),(7,[]),(3,[]),(115,[]),(90574390939,[]),(3,[]),(11,[]),(5,[]),(3,[]),(919016990789,[]),(95,[]),(3,[]),(5,[]),(1117062361597,[]),(3,[]),(7,[]),(715013498563,[]),(3,[]),(389734856879,[]),(13,[]),(3,[]),(442985773805,[]),(5,[]),(3,[]),(706000085939,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_181 : safe 36186862205 35916721920 1 181 48 :=
  scan_sound 36186862205 35916721920 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(296534597399,[]),(178230434665,[]),(3,[]),(162359747093,[]),(772936637839,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(66378073591,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(1212231241319,[]),(288783657145,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1182436962347,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(1008526346063,[]),(5,[]),(3,[]),(738967014029,[]),(252255816007,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_277 : safe 36186862205 35916721920 1 277 48 :=
  scan_sound 36186862205 35916721920 1 277 [(1801350500293,[]),(3,[]),(1963907010449,[]),(1067009489419,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1543233503669,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(1863660047155,[]),(3,[]),(65,[]),(1054933638769,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(677895970267,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(1157380515275,[]),(984110838589,[]),(3,[]),(2215576272329,[]),(5,[]),(3,[]),(38670869999,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_1_373 : safe 36186862205 35916721920 1 373 14 :=
  scan_sound 36186862205 35916721920 1 373 [(1649986151269,[]),(3,[]),(13,[]),(95,[]),(3,[]),(893297512535,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(2616703154701,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_85 : safe 36186862205 35916721920 2 85 48 :=
  scan_sound 36186862205 35916721920 2 85 [(5,[]),(3,[]),(17390705031097,[]),(7,[]),(3,[]),(5,[]),(52482010806121,[]),(3,[]),(5051901285841,[]),(2118267738937,[]),(3,[]),(65,[]),(64014465465025,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(112095361667113,[]),(3,[]),(51646890173473,[]),(7,[]),(3,[]),(79289240027737,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(86637590432497,[]),(140918823735961,[]),(3,[]),(5,[]),(76679799558625,[]),(3,[]),(7,[]),(95,[]),(3,[]),(2559045159865,[]),(13,[]),(3,[]),(207470044610113,[]),(5,[]),(3,[]),(220209125443585,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_181 : safe 36186862205 35916721920 2 181 48 :=
  scan_sound 36186862205 35916721920 2 181 [(149636912912305,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(96285466673065,[]),(3,[]),(95,[]),(184129821964537,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(199371766175977,[]),(3,[]),(157496059851745,[]),(306889389283537,[]),(3,[]),(117664951360921,[]),(5,[]),(3,[]),(95,[]),(181392536725321,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(9934430167081,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(251412921473353,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_2_277 : safe 36186862205 35916721920 2 277 17 :=
  scan_sound 36186862205 35916721920 2 277 [(95,[]),(3,[]),(34193445202489,[]),(167256090545617,[]),(3,[]),(7,[]),(17,[]),(3,[]),(186257962180945,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_2_1_3_85 : safe 36186862205 35916721920 3 85 7 :=
  scan_sound 36186862205 35916721920 3 85 [(5,[]),(3,[]),(2363212308105569,[]),(7,[]),(3,[]),(5,[]),(2240538290050057,[])] (by decide)

private lemma row_2_1_1_2_1 : certified 36186862205 35916721920 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=158) (join (join z_2_1_1_2_1_1_85 z_2_1_1_2_1_1_181) (join z_2_1_1_2_1_1_277 z_2_1_1_2_1_1_373)) (by decide)
  · exact block (n:=113) (join z_2_1_1_2_1_2_85 (join z_2_1_1_2_1_2_181 z_2_1_1_2_1_2_277)) (by decide)
  · exact block (n:=7) z_2_1_1_2_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_2 : certified 682770985 665124480 [53] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ _ _ _ => wide 304483288997 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 10316404260529 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [53] := branch (takeCase (fun _ _ _ _ => wide 256409164027 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 11406481576559 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [53] := branch (takeCase (fun _ _ _ _ => wide 6263114237041 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 53] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_85 : safe 19355763505 19235905920 1 85 48 :=
  scan_sound 19355763505 19235905920 1 85 [(5,[]),(3,[]),(147525459229,[]),(7,[]),(3,[]),(5,[]),(124094499125,[]),(3,[]),(113770957297,[]),(65,[]),(3,[]),(250851585151,[]),(168811046729,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(194625792107,[]),(3,[]),(28687271047,[]),(7,[]),(3,[]),(115,[]),(267166737119,[]),(3,[]),(11,[]),(5,[]),(3,[]),(197337867649,[]),(95,[]),(3,[]),(5,[]),(55645127129,[]),(3,[]),(7,[]),(575538954983,[]),(3,[]),(595848370147,[]),(13,[]),(3,[]),(593462778889,[]),(5,[]),(3,[]),(479561398039,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_181 : safe 19355763505 19235905920 1 181 48 :=
  scan_sound 19355763505 19235905920 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(245430571819,[]),(371259513173,[]),(3,[]),(164722384657,[]),(139055832899,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(181504617611,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(583239549499,[]),(845818388069,[]),(3,[]),(5,[]),(13,[]),(3,[]),(362965872943,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(226688605699,[]),(5,[]),(3,[]),(801798718249,[]),(513007095707,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_277 : safe 19355763505 19235905920 1 277 48 :=
  scan_sound 19355763505 19235905920 1 277 [(710642801921,[]),(3,[]),(843954185821,[]),(893372941199,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1026748681009,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(404829070487,[]),(3,[]),(65,[]),(1193644226237,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(111589495583,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(467569188943,[]),(196689370649,[]),(3,[]),(730210546741,[]),(5,[]),(3,[]),(1026123889699,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_373 : safe 19355763505 19235905920 1 373 48 :=
  scan_sound 19355763505 19235905920 1 373 [(139868526881,[]),(3,[]),(13,[]),(95,[]),(3,[]),(1028843000683,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(1316364184745,[]),(3,[]),(1485595514437,[]),(13,[]),(3,[]),(11,[]),(733812914909,[]),(3,[]),(7,[]),(5,[]),(3,[]),(408708621799,[]),(1033976342705,[]),(3,[]),(5,[]),(7,[]),(3,[]),(95053292155,[]),(912704442533,[]),(3,[]),(19,[]),(322434336659,[]),(3,[]),(140937336175,[]),(5,[]),(3,[]),(1499825105749,[]),(11,[]),(3,[]),(5,[]),(1227602916077,[]),(3,[]),(1134516435817,[]),(449703303131,[]),(3,[]),(65,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_1_469 : safe 19355763505 19235905920 1 469 8 :=
  scan_sound 19355763505 19235905920 1 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1121809340299,[]),(13,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_85 : safe 19355763505 19235905920 2 85 48 :=
  scan_sound 19355763505 19235905920 2 85 [(5,[]),(3,[]),(30570148928357,[]),(7,[]),(3,[]),(5,[]),(19554994139861,[]),(3,[]),(39354095139869,[]),(32963141866469,[]),(3,[]),(65,[]),(18697190403149,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(16705326746645,[]),(3,[]),(55151940050861,[]),(7,[]),(3,[]),(22665537648389,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(85592507696573,[]),(72907898024261,[]),(3,[]),(5,[]),(31746043836653,[]),(3,[]),(7,[]),(95,[]),(3,[]),(35454674491493,[]),(13,[]),(3,[]),(58215796057037,[]),(5,[]),(3,[]),(75925252310669,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_181 : safe 19355763505 19235905920 2 181 48 :=
  scan_sound 19355763505 19235905920 2 181 [(64448915809661,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(37457960030357,[]),(3,[]),(95,[]),(42674831085221,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(107465816624213,[]),(3,[]),(4686959997677,[]),(137064167341853,[]),(3,[]),(115719315696197,[]),(5,[]),(3,[]),(95,[]),(2090565503669,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(183252851690261,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(125454936561461,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_2_277 : safe 19355763505 19235905920 2 277 43 :=
  scan_sound 19355763505 19235905920 2 277 [(95,[]),(3,[]),(85076282249957,[]),(225568351524893,[]),(3,[]),(7,[]),(17,[]),(3,[]),(259820115027485,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(198321812257061,[]),(3,[]),(347025442002221,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(253442289145853,[]),(3,[]),(5,[]),(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(124695326499173,[]),(19,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_2_1_1_3_85 : safe 19355763505 19235905920 3 85 14 :=
  scan_sound 19355763505 19235905920 3 85 [(5,[]),(3,[]),(1304538165555949,[]),(7,[]),(3,[]),(5,[]),(3367465847786357,[]),(3,[]),(1712733003238105,[]),(65,[]),(3,[]),(4119088805122807,[]),(65,[]),(3,[])] (by decide)

private lemma row_2_1_2_1_1 : certified 19355763505 19235905920 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=200) (join (join z_2_1_2_1_1_1_85 z_2_1_2_1_1_1_181) (join z_2_1_2_1_1_1_277 (join z_2_1_2_1_1_1_373 z_2_1_2_1_1_1_469))) (by decide)
  · exact block (n:=139) (join z_2_1_2_1_1_2_85 (join z_2_1_2_1_1_2_181 z_2_1_2_1_1_2_277)) (by decide)
  · exact block (n:=14) z_2_1_2_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_2_1 : certified 365203085 356220480 [53] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ _ _ _ => wide 66899129377 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4668967062269 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [53] := branch (takeCase (fun _ _ _ _ => wide 139924768415 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 5296846054531 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [53] := branch (takeCase (fun _ _ _ _ => wide 2210293660349 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 53] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 53] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (capEnd (by decide))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [53] := branch (takeCase (fun _ _ _ _ => wide 241012639301 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 15806413081297 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [53] := branch (takeCase (fun _ _ _ _ => wide 28088152692527 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 53] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (capEnd (by decide))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [53] := branch (takeCase (fun _ _ _ _ => common 845 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 53] := branch (takeCase row_2_1_5_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16055 14640 [23, 43, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_85 : safe 15989543765 15903537408 1 85 48 :=
  scan_sound 15989543765 15903537408 1 85 [(5,[]),(3,[]),(256763210585,[]),(7,[]),(3,[]),(5,[]),(5395455889,[]),(3,[]),(606996823709,[]),(13,[]),(3,[]),(1588705176083,[]),(242041385749,[]),(3,[]),(19,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(1154877052283,[]),(7,[]),(3,[]),(23,[]),(442657041139,[]),(3,[]),(11,[]),(5,[]),(3,[]),(332043270893,[]),(19,[]),(3,[]),(5,[]),(775414785637,[]),(3,[]),(7,[]),(357186459739,[]),(3,[]),(2426947265447,[]),(13,[]),(3,[]),(2602012536533,[]),(5,[]),(3,[]),(460305976523,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_181 : safe 15989543765 15903537408 1 181 48 :=
  scan_sound 15989543765 15903537408 1 181 [(13,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1868200059215,[]),(40122099505,[]),(3,[]),(2105314185533,[]),(235029376903,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(53,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(1006765829935,[]),(3,[]),(19,[]),(115,[]),(3,[]),(13,[]),(5,[]),(3,[]),(512433824543,[]),(1559794424065,[]),(3,[]),(5,[]),(13,[]),(3,[]),(1550874213635,[]),(11,[]),(3,[]),(43,[]),(7,[]),(3,[]),(3632350308167,[]),(5,[]),(3,[]),(769217352053,[]),(1333603063039,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_277 : safe 15989543765 15903537408 1 277 48 :=
  scan_sound 15989543765 15903537408 1 277 [(2303136987757,[]),(3,[]),(2722555905689,[]),(4383582961123,[]),(3,[]),(7,[]),(17,[]),(3,[]),(1023086413277,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(187366896715,[]),(3,[]),(13,[]),(3902357591161,[]),(3,[]),(53,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(730741519411,[]),(3,[]),(5,[]),(169,[]),(3,[]),(11,[]),(7,[]),(3,[]),(2062826679203,[]),(1033087791013,[]),(3,[]),(3341766089873,[]),(5,[]),(3,[]),(1100263791335,[]),(19,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_373 : safe 15989543765 15903537408 1 373 48 :=
  scan_sound 15989543765 15903537408 1 373 [(1525584489229,[]),(3,[]),(13,[]),(95,[]),(3,[]),(2199293475983,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[]),(3223767545077,[]),(3,[]),(3986390536289,[]),(13,[]),(3,[]),(11,[]),(1031937706009,[]),(3,[]),(7,[]),(5,[]),(3,[]),(610214113115,[]),(641313294685,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1936648963679,[]),(786395339329,[]),(3,[]),(19,[]),(986994121111,[]),(3,[]),(5049244188227,[]),(5,[]),(3,[]),(1315173251633,[]),(11,[]),(3,[]),(5,[]),(1987799787241,[]),(3,[]),(6489364556981,[]),(1215295031359,[]),(3,[]),(13,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_1_469 : safe 15989543765 15903537408 1 469 44 :=
  scan_sound 15989543765 15903537408 1 469 [(7,[]),(3,[]),(11,[]),(5,[]),(3,[]),(1274039631407,[]),(13,[]),(3,[]),(5,[]),(4429377096295,[]),(3,[]),(1239404076179,[]),(17,[]),(3,[]),(7,[]),(614498291083,[]),(3,[]),(4709878712663,[]),(5,[]),(3,[]),(324410552837,[]),(7,[]),(3,[]),(5,[]),(11,[]),(3,[]),(6164739437225,[]),(1119660981619,[]),(3,[]),(17,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(3395623016677,[]),(3,[]),(5,[]),(6895474599643,[]),(3,[]),(19,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_85 : safe 15989543765 15903537408 2 85 48 :=
  scan_sound 15989543765 15903537408 2 85 [(5,[]),(3,[]),(29086166304769,[]),(7,[]),(3,[]),(5,[]),(63470417602609,[]),(3,[]),(139020090039001,[]),(45386557964161,[]),(3,[]),(13,[]),(26861544397129,[]),(3,[]),(13,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(127,[]),(3,[]),(220881392414377,[]),(7,[]),(3,[]),(186365686500001,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(90198553844473,[]),(87273621971425,[]),(3,[]),(5,[]),(255926283659881,[]),(3,[]),(7,[]),(19,[]),(3,[]),(66814246500865,[]),(13,[]),(3,[]),(305963983783369,[]),(5,[]),(3,[]),(414002657727625,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_181 : safe 15989543765 15903537408 2 181 48 :=
  scan_sound 15989543765 15903537408 2 181 [(266706333002425,[]),(3,[]),(5,[]),(11,[]),(3,[]),(169,[]),(81126706658929,[]),(3,[]),(19,[]),(267693598484545,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(136107772262065,[]),(3,[]),(181103447425897,[]),(765261569868505,[]),(3,[]),(119418722904289,[]),(5,[]),(3,[]),(19,[]),(507282330766609,[]),(3,[]),(5,[]),(13,[]),(3,[]),(43,[]),(11,[]),(3,[]),(550078804498417,[]),(7,[]),(3,[]),(13,[]),(5,[]),(3,[]),(13,[]),(1075394198147089,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_277 : safe 15989543765 15903537408 2 277 48 :=
  scan_sound 15989543765 15903537408 2 277 [(19,[]),(3,[]),(243420403367809,[]),(815931415816153,[]),(3,[]),(7,[]),(17,[]),(3,[]),(106533689898841,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(43,[]),(3,[]),(19,[]),(941491008804673,[]),(3,[]),(621321639632425,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(936117331667641,[]),(3,[]),(5,[]),(43,[]),(3,[]),(11,[]),(7,[]),(3,[]),(13,[]),(19,[]),(3,[]),(19,[]),(5,[]),(3,[]),(75657476938369,[]),(19,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_2_373 : safe 15989543765 15903537408 2 373 4 :=
  scan_sound 15989543765 15903537408 2 373 [(13,[]),(3,[]),(13,[]),(1130121093706393,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_2_1_1_1_3_85 : safe 15989543765 15903537408 3 85 16 :=
  scan_sound 15989543765 15903537408 3 85 [(5,[]),(3,[]),(1096842299841257,[]),(7,[]),(3,[]),(5,[]),(1710287392779985,[]),(3,[]),(2994237160320101,[]),(65,[]),(3,[]),(2072133627640619,[]),(65,[]),(3,[]),(95,[]),(5,[])] (by decide)

private lemma row_2_2_1_1_1 : certified 15989543765 15903537408 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=236) (join (join z_2_2_1_1_1_1_85 z_2_2_1_1_1_1_181) (join z_2_2_1_1_1_1_277 (join z_2_2_1_1_1_1_373 z_2_2_1_1_1_1_469))) (by decide)
  · exact block (n:=148) (join (join z_2_2_1_1_1_2_85 z_2_2_1_1_1_2_181) (join z_2_2_1_1_1_2_277 z_2_2_1_1_1_2_373)) (by decide)
  · exact block (n:=16) z_2_2_1_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_2_1_1 : certified 301689505 294509952 [53] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ _ _ _ => wide 177873181133 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4832291304121 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [53] := branch (takeCase (fun _ _ _ _ => wide 244949506963 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 30293622477479 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [53] := branch (takeCase (fun _ _ _ _ => wide 199640643193 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 53] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [53] := branch (takeCase (fun _ _ _ _ => wide 126415849463 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 1729230184747 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [53] := branch (takeCase (fun _ _ _ _ => wide 9761932620077 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 53] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (capEnd (by decide))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 53] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [53] := branch (takeCase (fun _ _ _ _ => wide 94842799381607 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 53] := branch (takeCase row_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2 : certified 305045 278892 [23, 43, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (capEnd (by decide))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [53] := branch (takeCase (fun _ _ _ _ => wide 19979013739 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 47682906143 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [53] := branch (takeCase (fun _ _ _ _ => wide 1506366087361 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 53] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (capEnd (by decide))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [53] := branch (takeCase (fun _ _ _ _ => wide 1243319733197 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 69857435257273 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [53] := branch (takeCase (fun _ _ _ _ => wide 29903805418343 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 53] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (capEnd (by decide))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 53] := branch (takeCase row_2_3_3_1 (capEnd (by decide)))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (capEnd (by decide)))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [53] := branch (takeCase (fun _ _ _ _ => wide 2131200634441 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 12525375432389 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [53] := branch (takeCase (fun _ _ _ _ => wide 50547097125403 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 53] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (capEnd (by decide))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [53] := branch (takeCase (fun _ _ _ _ => wide 59364370026719 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 53] := branch (takeCase row_2_4_2_1 (capEnd (by decide)))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 53] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (capEnd (by decide))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [53] := branch (takeCase (fun _ _ _ _ => wide 13088323563187 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 53] := branch (takeCase row_2_5_1_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 53] := branch (takeCase row_2_5_1 (capEnd (by decide)))

private lemma row_2 : certified 845 732 [19, 23, 43, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_85 : safe 10940214155 10857369600 1 85 48 :=
  scan_sound 10940214155 10857369600 1 85 [(5,[]),(3,[]),(184436333639,[]),(7,[]),(3,[]),(5,[]),(148584894223,[]),(3,[]),(86414019971,[]),(65,[]),(3,[]),(121629023693,[]),(157368209419,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(178527728593,[]),(3,[]),(156831886181,[]),(7,[]),(3,[]),(115,[]),(94502935789,[]),(3,[]),(11,[]),(5,[]),(3,[]),(224715561779,[]),(95,[]),(3,[]),(5,[]),(47790475963,[]),(3,[]),(7,[]),(149489393797,[]),(3,[]),(69192066233,[]),(13,[]),(3,[]),(255522294347,[]),(5,[]),(3,[]),(66591523349,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_181 : safe 10940214155 10857369600 1 181 48 :=
  scan_sound 10940214155 10857369600 1 181 [(65,[]),(3,[]),(5,[]),(11,[]),(3,[]),(49583560721,[]),(342657515887,[]),(3,[]),(310898904803,[]),(54224704729,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(265,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(219769763377,[]),(3,[]),(95,[]),(115,[]),(3,[]),(65,[]),(5,[]),(3,[]),(399853799489,[]),(313010352031,[]),(3,[]),(5,[]),(13,[]),(3,[]),(269862343901,[]),(11,[]),(3,[]),(215,[]),(7,[]),(3,[]),(480278056217,[]),(5,[]),(3,[]),(499110495659,[]),(128920687201,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_277 : safe 10940214155 10857369600 1 277 48 :=
  scan_sound 10940214155 10857369600 1 277 [(444778260403,[]),(3,[]),(75432097031,[]),(24901396477,[]),(3,[]),(7,[]),(17,[]),(3,[]),(482062059587,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(93686757013,[]),(3,[]),(65,[]),(248334093607,[]),(3,[]),(265,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(100827930541,[]),(3,[]),(5,[]),(845,[]),(3,[]),(11,[]),(7,[]),(3,[]),(290722842173,[]),(434414899579,[]),(3,[]),(21292163087,[]),(5,[]),(3,[]),(122481442169,[]),(19,[]),(3,[]),(5,[]),(115,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_373 : safe 10940214155 10857369600 1 373 12 :=
  scan_sound 10940214155 10857369600 1 373 [(419072955667,[]),(3,[]),(13,[]),(95,[]),(3,[]),(234821403857,[]),(5,[]),(3,[]),(65,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_85 : safe 10940214155 10857369600 2 85 48 :=
  scan_sound 10940214155 10857369600 2 85 [(5,[]),(3,[]),(2155418090911,[]),(7,[]),(3,[]),(5,[]),(20163286582639,[]),(3,[]),(7675747406791,[]),(15846008721439,[]),(3,[]),(65,[]),(13765321226071,[]),(3,[]),(65,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[]),(5,[]),(22083927638959,[]),(3,[]),(10951525765111,[]),(7,[]),(3,[]),(13877403246079,[]),(65,[]),(3,[]),(11,[]),(5,[]),(3,[]),(43491423486631,[]),(1870239822271,[]),(3,[]),(5,[]),(24172958440759,[]),(3,[]),(7,[]),(95,[]),(3,[]),(31513754049439,[]),(13,[]),(3,[]),(47735808314839,[]),(5,[]),(3,[]),(62860393154071,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_181 : safe 10940214155 10857369600 2 181 48 :=
  scan_sound 10940214155 10857369600 2 181 [(58907148379111,[]),(3,[]),(5,[]),(11,[]),(3,[]),(845,[]),(77589382426159,[]),(3,[]),(95,[]),(43947030891871,[]),(3,[]),(7,[]),(5,[]),(3,[]),(11,[]),(65,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13,[]),(98473909906159,[]),(3,[]),(13641596818999,[]),(16593906358471,[]),(3,[]),(67042748791999,[]),(5,[]),(3,[]),(95,[]),(96721107884431,[]),(3,[]),(5,[]),(13,[]),(3,[]),(215,[]),(11,[]),(3,[]),(23023068931759,[]),(7,[]),(3,[]),(65,[]),(5,[]),(3,[]),(65,[]),(97495760500111,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_277 : safe 10940214155 10857369600 2 277 48 :=
  scan_sound 10940214155 10857369600 2 277 [(95,[]),(3,[]),(161439663901471,[]),(64592099005639,[]),(3,[]),(7,[]),(17,[]),(3,[]),(160919105485639,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(215,[]),(3,[]),(95,[]),(177250820927839,[]),(3,[]),(21849160398199,[]),(11,[]),(3,[]),(17,[]),(5,[]),(3,[]),(7,[]),(205975410814951,[]),(3,[]),(5,[]),(215,[]),(3,[]),(11,[]),(7,[]),(3,[]),(65,[]),(95,[]),(3,[]),(95,[]),(5,[]),(3,[]),(209336687439391,[]),(19,[]),(3,[]),(5,[]),(65,[]),(3,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_2_373 : safe 10940214155 10857369600 2 373 12 :=
  scan_sound 10940214155 10857369600 2 373 [(65,[]),(3,[]),(13,[]),(13066170242311,[]),(3,[]),(177693004341679,[]),(5,[]),(3,[]),(61794214712071,[]),(17,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_3_85 : safe 10940214155 10857369600 3 85 20 :=
  scan_sound 10940214155 10857369600 3 85 [(5,[]),(3,[]),(1498805210840759,[]),(7,[]),(3,[]),(5,[]),(1631347530930127,[]),(3,[]),(1473966500668091,[]),(65,[]),(3,[]),(7689552361397,[]),(65,[]),(3,[]),(95,[]),(5,[]),(3,[]),(7,[]),(11,[]),(3,[])] (by decide)

private lemma row_3_1_1_1_1 : certified 10940214155 10857369600 [] := by
  intro _ a lo hi
  interval_cases a
  · exact block (n:=156) (join (join z_3_1_1_1_1_1_85 z_3_1_1_1_1_1_181) (join z_3_1_1_1_1_1_277 z_3_1_1_1_1_1_373)) (by decide)
  · exact block (n:=156) (join (join z_3_1_1_1_1_2_85 z_3_1_1_1_1_2_181) (join z_3_1_1_1_1_2_277 z_3_1_1_1_1_2_373)) (by decide)
  · exact block (n:=20) z_3_1_1_1_1_3_85 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1 : certified 206419135 201062400 [53] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ _ _ _ => wide 1131617747 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4916374118119 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [53] := branch (takeCase (fun _ _ _ _ => wide 72267410317 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 4315391498489 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [53] := branch (takeCase (fun _ _ _ _ => wide 1271374263079 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 53] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [53] := branch (takeCase (fun _ _ _ _ => wide 47458980137 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 550871519909 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [53] := branch (takeCase (fun _ _ _ _ => wide 68301030779 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [53] := branch (takeCase (fun _ _ _ _ => wide 25330328789873 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 53] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (capEnd (by decide)))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 53] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (capEnd (by decide))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [53] := branch (takeCase (fun _ _ _ _ => wide 10689669682073 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 53] := branch (takeCase row_3_1_4_1 (capEnd (by decide)))

private lemma row_3_1 : certified 208715 190400 [23, 43, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [53] := branch (takeCase (fun _ _ _ _ => wide 8063598709 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 184870825793 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [53] := branch (takeCase (fun _ _ _ _ => wide 983758818271 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 31027803294659 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [53] := branch (takeCase (fun _ _ _ _ => wide 25608019258141 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 53] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [53] := branch (takeCase (fun _ _ _ _ => wide 112310134355 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 33362873788711 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [53] := branch (takeCase (fun _ _ _ _ => wide 8206192455929 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 53] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (capEnd (by decide))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 53] := branch (takeCase row_3_2_3_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [53] := branch (takeCase (fun _ _ _ _ => wide 381946653271 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 27479955577307 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [53] := branch (takeCase (fun _ _ _ _ => wide 23753123441797 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 53] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (capEnd (by decide))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [53] := branch (takeCase (fun _ _ _ _ => wide 4737319869377 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 53] := branch (takeCase row_3_3_2_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 53] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (capEnd (by decide))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [53] := branch (takeCase (fun _ _ _ _ => wide 3695070631213 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 53] := branch (takeCase row_3_4_1_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 53] := branch (takeCase row_3_4_1 (capEnd (by decide)))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (capEnd (by decide))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [53] := branch (takeCase (fun _ _ _ _ => wide 16216778923 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 548010827615 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 45027334552003 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [53] := branch (takeCase (fun _ _ _ _ => wide 1033788804481 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 7856267559965 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [53] := branch (takeCase (fun _ _ _ _ => wide 1475652263683 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 53] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [53] := branch (takeCase (fun _ _ _ _ => wide 152799711629 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 9107161398905 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [53] := branch (takeCase (fun _ _ _ _ => wide 15127620684167 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 53] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (capEnd (by decide))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [53] := branch (takeCase (fun _ _ _ _ => common 265 (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 53] := branch (takeCase row_4_1_3_1 (capEnd (by decide)))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [53] := branch (takeCase (fun _ _ _ _ => wide 793524258313 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 23838453854597 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [53] := branch (takeCase (fun _ _ _ _ => wide 63497869714459 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 53] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [53] := branch (takeCase (fun _ _ _ _ => wide 11827729262399 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 53] := branch (takeCase row_4_2_2_1 (capEnd (by decide)))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 53] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (capEnd (by decide))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [53] := branch (takeCase (fun _ _ _ _ => wide 1510471145203 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 53] := branch (takeCase row_4_3_1_1 (capEnd (by decide)))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 53] := branch (takeCase row_4_3_1 (capEnd (by decide)))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (capEnd (by decide)))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [53] := branch (takeCase (fun _ _ _ _ => wide 222023106967 (by decide) (by decide) (by decide) (by decide)) (takeCase (fun _ _ _ _ => wide 17446689305627 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [53] := branch (takeCase (fun _ _ _ _ => wide 6210662150725 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 53] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (capEnd (by decide))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [53] := branch (takeCase (fun _ _ _ _ => wide 8096106193793 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 53] := branch (takeCase row_5_1_2_1 (capEnd (by decide)))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 53] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (capEnd (by decide))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [53] := branch (takeCase (fun _ _ _ _ => wide 31997923840237 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 53] := branch (takeCase row_5_2_1_1 (capEnd (by decide)))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 53] := branch (takeCase row_5_2_1 (capEnd (by decide)))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (capEnd (by decide))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [53] := branch (takeCase (fun _ _ _ _ => wide 3166370625331 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 53] := branch (takeCase row_6_1_1_1 (capEnd (by decide)))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 53] := branch (takeCase row_6_1_1 (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [53] := branch (takeCase (fun _ _ _ _ => wide 92822457252961 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 53] := branch (takeCase row_6_2_1_1 (capEnd (by decide)))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 53] := branch (takeCase row_6_2_1 (capEnd (by decide)))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 53] := branch (takeCase row_6_1 (takeCase row_6_2 (capEnd (by decide))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [53] := branch (takeCase (fun _ _ _ _ => wide 47075619586111 (by decide) (by decide) (by decide) (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 53] := branch (takeCase row_7_1_1_1 (capEnd (by decide)))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 53] := branch (takeCase row_7_1_1 (capEnd (by decide)))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 53] := branch (takeCase row_7_1 (capEnd (by decide)))

private lemma row : certified 5 4 [13, 19, 23, 43, 53] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (capEnd (by decide)))))))))
private def start : Finset ℕ := {1,3,5,13,15,19,23,39,43,53}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 214 at hi
  have u : i ≤ 183 := by omega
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
  · exact ⟨{53},by decide,by decide⟩
  · exact ⟨{1,53},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{3,53},by decide,by decide⟩
  · exact ⟨{1,3,53},by decide,by decide⟩
  · exact ⟨{5,53},by decide,by decide⟩
  · exact ⟨{1,5,53},by decide,by decide⟩
  · exact ⟨{1,3,13,43},by decide,by decide⟩
  · exact ⟨{3,5,53},by decide,by decide⟩
  · exact ⟨{19,43},by decide,by decide⟩
  · exact ⟨{1,19,43},by decide,by decide⟩
  · exact ⟨{1,5,15,43},by decide,by decide⟩
  · exact ⟨{3,19,43},by decide,by decide⟩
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
  · exact ⟨{23,53},by decide,by decide⟩
  · exact ⟨{1,23,53},by decide,by decide⟩
  · exact ⟨{1,5,19,53},by decide,by decide⟩
  · exact ⟨{3,23,53},by decide,by decide⟩
  · exact ⟨{1,3,23,53},by decide,by decide⟩
  · exact ⟨{5,23,53},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{1,39,43},by decide,by decide⟩
  · exact ⟨{3,5,23,53},by decide,by decide⟩
  · exact ⟨{3,39,43},by decide,by decide⟩
  · exact ⟨{1,3,39,43},by decide,by decide⟩
  · exact ⟨{5,39,43},by decide,by decide⟩
  · exact ⟨{1,5,39,43},by decide,by decide⟩
  · exact ⟨{13,23,53},by decide,by decide⟩
  · exact ⟨{1,13,23,53},by decide,by decide⟩
  · exact ⟨{15,23,53},by decide,by decide⟩
  · exact ⟨{39,53},by decide,by decide⟩
  · exact ⟨{1,39,53},by decide,by decide⟩
  · exact ⟨{3,15,23,53},by decide,by decide⟩
  · exact ⟨{3,39,53},by decide,by decide⟩
  · exact ⟨{43,53},by decide,by decide⟩
  · exact ⟨{1,43,53},by decide,by decide⟩
  · exact ⟨{1,5,39,53},by decide,by decide⟩
  · exact ⟨{3,43,53},by decide,by decide⟩
  · exact ⟨{1,3,43,53},by decide,by decide⟩
  · exact ⟨{5,43,53},by decide,by decide⟩
  · exact ⟨{1,5,43,53},by decide,by decide⟩
  · exact ⟨{1,5,15,39,43},by decide,by decide⟩
  · exact ⟨{3,5,43,53},by decide,by decide⟩
  · exact ⟨{13,39,53},by decide,by decide⟩
  · exact ⟨{1,13,39,53},by decide,by decide⟩
  · exact ⟨{15,39,53},by decide,by decide⟩
  · exact ⟨{1,15,39,53},by decide,by decide⟩
  · exact ⟨{13,43,53},by decide,by decide⟩
  · exact ⟨{1,13,43,53},by decide,by decide⟩
  · exact ⟨{15,43,53},by decide,by decide⟩
  · exact ⟨{1,15,43,53},by decide,by decide⟩
  · exact ⟨{1,3,13,43,53},by decide,by decide⟩
  · exact ⟨{3,15,43,53},by decide,by decide⟩
  · exact ⟨{19,43,53},by decide,by decide⟩
  · exact ⟨{1,19,43,53},by decide,by decide⟩
  · exact ⟨{1,5,15,43,53},by decide,by decide⟩
  · exact ⟨{3,19,43,53},by decide,by decide⟩
  · exact ⟨{23,43,53},by decide,by decide⟩
  · exact ⟨{1,23,43,53},by decide,by decide⟩
  · exact ⟨{1,5,19,43,53},by decide,by decide⟩
  · exact ⟨{3,23,43,53},by decide,by decide⟩
  · exact ⟨{1,3,23,43,53},by decide,by decide⟩
  · exact ⟨{5,23,43,53},by decide,by decide⟩
  · exact ⟨{1,5,23,43,53},by decide,by decide⟩
  · exact ⟨{15,19,39,53},by decide,by decide⟩
  · exact ⟨{1,15,19,39,53},by decide,by decide⟩
  · exact ⟨{13,19,43,53},by decide,by decide⟩
  · exact ⟨{1,13,19,43,53},by decide,by decide⟩
  · exact ⟨{15,19,43,53},by decide,by decide⟩
  · exact ⟨{1,15,19,43,53},by decide,by decide⟩
  · exact ⟨{13,23,43,53},by decide,by decide⟩
  · exact ⟨{1,13,23,43,53},by decide,by decide⟩
  · exact ⟨{15,23,43,53},by decide,by decide⟩
  · exact ⟨{39,43,53},by decide,by decide⟩
  · exact ⟨{1,39,43,53},by decide,by decide⟩
  · exact ⟨{3,15,23,43,53},by decide,by decide⟩
  · exact ⟨{3,39,43,53},by decide,by decide⟩
  · exact ⟨{1,3,39,43,53},by decide,by decide⟩
  · exact ⟨{5,39,43,53},by decide,by decide⟩
  · exact ⟨{1,5,39,43,53},by decide,by decide⟩
  · exact ⟨{1,3,19,23,43,53},by decide,by decide⟩
  · exact ⟨{3,5,39,43,53},by decide,by decide⟩
  · exact ⟨{1,3,5,39,43,53},by decide,by decide⟩
  · exact ⟨{1,5,13,15,19,39,53},by decide,by decide⟩
  · exact ⟨{3,5,19,23,43,53},by decide,by decide⟩
  · exact ⟨{13,15,23,43,53},by decide,by decide⟩
  · exact ⟨{13,39,43,53},by decide,by decide⟩
  · exact ⟨{1,13,39,43,53},by decide,by decide⟩
  · exact ⟨{15,39,43,53},by decide,by decide⟩
  · exact ⟨{1,15,39,43,53},by decide,by decide⟩
  · exact ⟨{1,3,13,39,43,53},by decide,by decide⟩
  · exact ⟨{3,15,39,43,53},by decide,by decide⟩
  · exact ⟨{19,39,43,53},by decide,by decide⟩
  · exact ⟨{1,19,39,43,53},by decide,by decide⟩
  · exact ⟨{1,5,15,39,43,53},by decide,by decide⟩
  · exact ⟨{3,19,39,43,53},by decide,by decide⟩
  · exact ⟨{23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,5,19,39,43,53},by decide,by decide⟩
  · exact ⟨{3,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,3,23,39,43,53},by decide,by decide⟩
  · exact ⟨{5,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,5,23,39,43,53},by decide,by decide⟩
  · exact ⟨{3,13,15,19,23,39,53},by decide,by decide⟩
  · exact ⟨{3,5,23,39,43,53},by decide,by decide⟩
  · exact ⟨{13,19,39,43,53},by decide,by decide⟩
  · exact ⟨{1,13,19,39,43,53},by decide,by decide⟩
  · exact ⟨{15,19,39,43,53},by decide,by decide⟩
  · exact ⟨{1,15,19,39,43,53},by decide,by decide⟩
  · exact ⟨{13,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,13,23,39,43,53},by decide,by decide⟩
  · exact ⟨{15,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,15,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,3,13,23,39,43,53},by decide,by decide⟩
  · exact ⟨{3,15,23,39,43,53},by decide,by decide⟩
  · exact ⟨{19,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,19,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39,43,53},by decide,by decide⟩
  · exact ⟨{3,19,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,3,19,23,39,43,53},by decide,by decide⟩
  · exact ⟨{5,19,23,39,43,53},by decide,by decide⟩
  · exact ⟨{1,5,19,23,39,43,53},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 53, 57, 65, 69, 95, 115, 129, 159, 195, 215, 247, 265, 285, 299, 345, 437, 559, 645, 689, 741, 795, 817, 897, 989, 1007, 1219, 1235, 1311, 1495, 1677, 2067, 2185, 2279, 2451, 2795, 2967, 3021, 3445, 3657, 3705, 4085, 4485, 4945, 5035, 5681, 6095, 6555, 6837, 8385, 10335, 10621, 11395, 12255, 12857, 13091, 14835, 15105, 15847, 17043, 18285, 18791, 23161, 28405, 29627, 31863, 34185, 38571, 39273, 43301, 47541, 52417, 53105, 56373, 64285, 65455, 69483, 79235, 85215, 88881, 93955, 115805, 129903, 148135, 157251, 159315, 192855, 196365, 216505, 237705, 244283, 262085, 281865, 301093, 347415, 444405, 562913, 649515, 681421, 732849, 786255, 903279, 995923, 1221415, 1505465, 1688739, 2044263, 2814565, 2987769, 3407105, 3664245, 4516395, 4979615, 8443695, 10221315, 12946999, 14938845, 38840997, 64734995]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 194204985 39 31 188996295 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1500000 in
private lemma boxJ (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 85 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (d e f g h a b c : ℕ) (hd0 : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 15*13^d*19^e*23^f*43^g*53^h*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let N := 5*13^d*19^e*23^f*43^g*53^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 53 h
  let m := p^a*(q^b*r^c)
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top
  have vl : 194204985 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd0.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 53))
  have ml : 85^3 ≤ m := by
    change 85*(85*85) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 85 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 85 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have sum : a+b+c ≤ 7 := by
    by_contra! h
    have low : 85^8 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 85) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 194204985*85^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 85 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 85) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sigV : sig (3*N*m) = 6*D*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : (3*N).Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have sv : sig (3*N) = 6*D := by
      have base : sig 15 = 24 := by decide
      rw [show 3*N = 15*13^d*19^e*23^f*43^g*53^h by unfold N;ring]
      unfold D
      rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))), sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)), base, sigSum (by norm_num : Nat.Prime 13), sigSum (by norm_num : Nat.Prime 19), sigSum (by norm_num : Nat.Prime 23), sigSum (by norm_num : Nat.Prime 43), sigSum (by norm_num : Nat.Prime 53)]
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
    have lim : 3*N*85^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
    have cert : certified N D [] := row d hd0 (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
    exact disallow P Q R hp hq hr ha hb hc sum top eq (cert lim)
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*53^(h-1)*m
  have en : 3*N*m = 194204985*M := by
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
  have pq : 85*85 ≤ p*q := Nat.mul_le_mul hp (by omega)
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (38840997*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 194204985*M = 38840997*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dt tp tu (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo hE
  have oddN : Odd (38840997*M) := (show Odd 38840997 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (53, 1, false)] 85 3 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*53^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxJ p q r P Q R hp hq hr e2 e3 e4 e5 e6 a b c he2 he3 he4 he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := caseJ
