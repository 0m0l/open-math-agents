import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1

/-
Formal verification by Astra 6.3 Medium. Fang proved the odd weird bound
(arXiv:2207.12906). We propagate a maximal interval of subset sums
of divisors. The missing even values are two and twenty-two. Hence the
prefix and its divisor sum have gcd dividing twenty-two. A finite certificate
bounds the three unrestricted prefix exponents. Multiplicativity and
a modulus for the tail rule out the residual cases.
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
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ (d ≤ 25 ∧ d+3 ≤ u ∧ L = 23) ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (base : 421 ≤ wt z) (init : K*v+2*L ≤ wt z)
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
      rcases grow with a|⟨smallD,early,rfl⟩|a
      · have := Nat.mul_le_mul_right v a; omega
      · by_cases enough : 16 ≤ v
        · have z0 := Nat.mul_le_mul_right v early
          rw [add_mul] at z0
          omega
        · have z0 := Nat.mul_le_mul_right v smallD
          omega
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

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (base : 421 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp base ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma extendLarge {B K L S M W U P : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (base : 421 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (eq : M=U*P) (mx : bounded W U) (last : bounded W P ∨ K*P+2*L ≤ S*U)
    (hp : 0 < M) : S*M ≤ wt z := by
  subst M
  rcases last with cap|cap
  · exact extendChain includeCoin base init step ds cert (bound_prod mx cap) hp
  have up := Nat.pos_of_mul_pos_right hp
  have pp := Nat.pos_of_mul_pos_left hp
  have beginBand : S*U ≤ wt z := extendChain
    (fun x hx => includeCoin x (dvd_trans hx (by rw [← mul_assoc]; exact dvd_mul_right _ _)))
    base init step ds cert mx up
  suffices ∀ v, v ∣ U → S*(v*P) ≤ wt z from this U (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv up
    refine chain includeCoin (Nat.mul_dvd_mul hv (dvd_refl _)) (Nat.mul_pos vp pp) base ?_ ds cert
    by_cases one : v=1
    · simpa [one] using cap.trans beginBand
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have pu := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt pu
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right (u*P) ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u*P from Nat.mul_pos pu pp)
    rw [mul_one] at extra
    rw [mul_assoc p]
    omega

private lemma powFive (a : ℕ) : 4*sig (5^a) ≤ 5*5^a := by
  rw [show sig (5^a) = ∑ v ∈ range (a+1), 5^v from
    Nat.sum_divisors_prime_pow (f := fun i => i) (by decide : Nat.Prime 5)]
  induction a with
  | zero => decide
  | succ k ih => rw [sum_range_succ,pow_succ]; omega

private lemma concludeBand {B K L S M W A C U P : ℕ}
    (rel : B*M = A*C) (cop : A.Coprime C) (cp : 1 < C) (sr : 4*sig C ≤ 5*C)
    (eq : M=U*P) (last : bounded W P ∨ K*P+2*L ≤ S*U)
    (mx : bounded W U) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (base : 421 ≤ wt b) (wi : K+2*L ≤ wt b)
    (cap : B+2*L ≤ 2*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*C+E = sig (A*C) → hits b E)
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
  have full := extendLarge closed (base.trans (maxz b hmc)) (wi.trans (maxz b hmc)) step ds cert eq mx last mp
  have abundant : B*M < wt (B*M).properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2*A*C+E = sig (A*C) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop] at val
  have defA := sig_def np cp (show A*C ∣ B*M by rw [rel]) defi
  have upper : 2*E ≤ B*M := by
    have v1 := Nat.mul_le_mul_right (4*sig C) defA.le
    have v2 := Nat.mul_le_mul_left (2*A) sr
    rw [← mul_assoc, mul_comm (sig A) 4, mul_assoc] at v1
    rw [← mul_assoc (2*A) 5 C,show 2*A*5=10*A by ring,mul_assoc 10 A C] at v2
    rw [mul_assoc] at val
    omega
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc] at hcap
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

private def rejectFactor (E Y F B v p : ℕ) : Bool :=
  decide (1 < p ∧ (p < Y ∨ (v%(p*p) ≠ 0 ∧ (2*B*v+E)%(F*(p+1)) ≠ 0) ∨
    (v%(p*p)=0 ∧ v%(p*p*p) ≠ 0 ∧ (2*B*v+E)%(F*(1+p+p*p)) ≠ 0)))

private def probe (E Y F B A v : ℕ) : Bool :=
  let d := (Nat.gcd v A).minFac
  let e := (v/d).minFac
  decide (Nat.gcd v A < Y) || rejectFactor E Y F B v d || rejectFactor E Y F B v e

private def scan (E Y F B A a step start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => probe E Y F B A (a+step*(start+n)) && scan E Y F B A a step start n

private lemma checked {E Y F B A a step start n : ℕ}
    (h : scan E Y F B A a step start n = true) (j : ℕ) (hj : j < n) :
    probe E Y F B A (a+step*(start+j)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,hs⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : j = n
    · exact e.symm ▸ last
    · exact ih hs (by omega)

private lemma safe {E Y F B A M : ℕ}
    (rough : ∀ p : ℕ, p.Prime → p ∣ M → Y ≤ p)
    (g : Y ≤ Nat.gcd M A) (sigma : 2*B*M+E = F*sig M) :
    probe E Y F B A M = false := by
  have passes (d : ℕ) (dv : d ∣ M) : rejectFactor E Y F B M d.minFac = false := by
    by_contra h
    have h' : rejectFactor E Y F B M d.minFac = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨hh,fail⟩ := of_decide_eq_true h'
    have p := Nat.minFac_prime (show d ≠ 1 by intro e; simp [e] at hh)
    have dm := dvd_trans (Nat.minFac_dvd d) dv
    rcases fail with h|rest
    · exact h.not_ge (rough d.minFac p dm)
    rcases rest with h|h
    · obtain ⟨h1,h2⟩ := h
      have dv2 : ¬ d.minFac * d.minFac ∣ M := fun hd => h1 (Nat.mod_eq_zero_of_dvd hd)
      obtain ⟨t,ht⟩ := dm
      have cop : d.minFac.Coprime t := p.coprime_iff_not_dvd.mpr (fun hd => dv2 (by
        rw [ht]; exact Nat.mul_dvd_mul (dvd_refl _) hd))
      apply h2
      rw [sigma,ht,sig_mul cop,sig_prime p,add_comm 1,← mul_assoc]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    · obtain ⟨h0,h1,h2⟩ := h
      obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero h0
      have cop : d.minFac.Coprime t := p.coprime_iff_not_dvd.mpr (fun hd => h1
        (Nat.mod_eq_zero_of_dvd (by rw [ht]; exact Nat.mul_dvd_mul (dvd_refl _) hd)))
      apply h2
      have ss : sig (d.minFac*d.minFac) = 1+d.minFac+d.minFac*d.minFac := by
        unfold sig; rw [← pow_two, Nat.sum_divisors_prime_pow p]
        simp [sum_range_succ,pow_two]
      rw [sigma,ht,sig_mul (by simpa [pow_two] using cop.pow_left 2),ss,← mul_assoc]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have d := passes (Nat.gcd M A) (Nat.gcd_dvd_left _ _)
  have e := passes (M/(Nat.gcd M A).minFac) (Nat.div_dvd_of_dvd (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left M A)))
  simp [probe,d,e,not_lt.mpr g]


private def smallFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
private def pa (y A : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (decide (n < y) || decide (A%n = 0) ||
      smallFactors.any (fun d => decide (1 < d ∧ d < n ∧ n%d = 0))) && pa y A n

private lemma pa_sound {y A n : ℕ} (h : pa y A n = true) :
    ∀ p : Fin n, y ≤ p.val → Nat.Prime p.val → p.val ∣ A := by
  induction n with
  | zero => exact fun p => Fin.elim0 p
  | succ n ih =>
    intro p hp pp
    obtain ⟨last,rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : p.val = n
    · rw [← eq] at last
      rcases Bool.or_eq_true_iff.mp last with h|h
      · rcases Bool.or_eq_true_iff.mp h with bad|good
        · exact False.elim (Nat.not_lt_of_ge hp (of_decide_eq_true bad))
        · exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true good)
      · obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
        have ⟨lo,hi,dv⟩ := of_decide_eq_true hd
        rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero dv) with h|h <;> omega
    · exact ih rest ⟨p.val,by omega⟩ hp pp

private def prim0 : ℕ := 43155941916086685047740028711547441062559777340293867453200564716983862017935096283775066830394005331917331482055448081407010043521926830281319838154405954465675930949027910218981796252841937453913767515143188648374983
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes0 :
    ∀ p : Fin 608, 85 ≤ p.val → Nat.Prime p.val → p.val ∣ prim0 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma check0 : scan 2 85 14464114819 7379669025 prim0 680904055 14464114819 0 10 = true := by decide +kernel


private def prim1 : ℕ := 43155941916086685047740028711547441062559777340293867453200564716983862017935096283775066830394005331917331482055448081407010043521926830281319838154405954465675930949027910218981796252841937453913767515143188648374983
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes1 :
    ∀ p : Fin 608, 85 ≤ p.val → Nat.Prime p.val → p.val ∣ prim1 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma check1 : scan 22 85 14464114819 7379669025 prim1 7489944605 14464114819 0 10 = true := by decide +kernel

private def seed : Finset ℕ := {1,3,5,9,15,23,25,27,45}
set_option maxHeartbeats 2000000 in
private lemma initialSeed : band seed 23 := by
  intro i lo hi
  change i+23 ≤ 153 at hi
  have top : i ≤ 130 := by omega
  interval_cases i
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{5,23},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{3,5,23},by decide,by decide⟩
  · exact ⟨{9,23},by decide,by decide⟩
  · exact ⟨{1,9,23},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{5,9,23},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{15,27},by decide,by decide⟩
  · exact ⟨{5,15,23},by decide,by decide⟩
  · exact ⟨{1,5,15,23},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{1,45},by decide,by decide⟩
  · exact ⟨{9,15,23},by decide,by decide⟩
  · exact ⟨{23,25},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{23,27},by decide,by decide⟩
  · exact ⟨{3,23,25},by decide,by decide⟩
  · exact ⟨{25,27},by decide,by decide⟩
  · exact ⟨{5,23,25},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{5,23,27},by decide,by decide⟩
  · exact ⟨{3,5,23,25},by decide,by decide⟩
  · exact ⟨{9,23,25},by decide,by decide⟩
  · exact ⟨{1,9,23,25},by decide,by decide⟩
  · exact ⟨{9,23,27},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{9,25,27},by decide,by decide⟩
  · exact ⟨{5,9,23,25},by decide,by decide⟩
  · exact ⟨{15,23,25},by decide,by decide⟩
  · exact ⟨{1,15,23,25},by decide,by decide⟩
  · exact ⟨{15,23,27},by decide,by decide⟩
  · exact ⟨{3,15,23,25},by decide,by decide⟩
  · exact ⟨{15,25,27},by decide,by decide⟩
  · exact ⟨{23,45},by decide,by decide⟩
  · exact ⟨{9,15,45},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{3,23,45},by decide,by decide⟩
  · exact ⟨{27,45},by decide,by decide⟩
  · exact ⟨{5,23,45},by decide,by decide⟩
  · exact ⟨{9,15,23,27},by decide,by decide⟩
  · exact ⟨{23,25,27},by decide,by decide⟩
  · exact ⟨{9,15,25,27},by decide,by decide⟩
  · exact ⟨{9,23,45},by decide,by decide⟩
  · exact ⟨{3,23,25,27},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{5,23,25,27},by decide,by decide⟩
  · exact ⟨{9,27,45},by decide,by decide⟩
  · exact ⟨{5,9,23,45},by decide,by decide⟩
  · exact ⟨{15,23,45},by decide,by decide⟩
  · exact ⟨{9,23,25,27},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{3,15,23,45},by decide,by decide⟩
  · exact ⟨{15,27,45},by decide,by decide⟩
  · exact ⟨{5,15,23,45},by decide,by decide⟩
  · exact ⟨{5,9,23,25,27},by decide,by decide⟩
  · exact ⟨{15,23,25,27},by decide,by decide⟩
  · exact ⟨{1,15,23,25,27},by decide,by decide⟩
  · exact ⟨{9,15,23,45},by decide,by decide⟩
  · exact ⟨{23,25,45},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{23,27,45},by decide,by decide⟩
  · exact ⟨{3,23,25,45},by decide,by decide⟩
  · exact ⟨{25,27,45},by decide,by decide⟩
  · exact ⟨{5,23,25,45},by decide,by decide⟩
  · exact ⟨{9,15,23,25,27},by decide,by decide⟩
  · exact ⟨{5,23,27,45},by decide,by decide⟩
  · exact ⟨{3,5,23,25,45},by decide,by decide⟩
  · exact ⟨{9,23,25,45},by decide,by decide⟩
  · exact ⟨{1,9,23,25,45},by decide,by decide⟩
  · exact ⟨{9,23,27,45},by decide,by decide⟩
  · exact ⟨{3,9,23,25,45},by decide,by decide⟩
  · exact ⟨{9,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,23,25,45},by decide,by decide⟩
  · exact ⟨{15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,15,23,25,45},by decide,by decide⟩
  · exact ⟨{15,23,27,45},by decide,by decide⟩
  · exact ⟨{3,15,23,25,45},by decide,by decide⟩
  · exact ⟨{15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,5,15,23,25,45},by decide,by decide⟩
  · exact ⟨{5,15,23,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,23,25,45},by decide,by decide⟩
  · exact ⟨{9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{1,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{9,15,23,27,45},by decide,by decide⟩
  · exact ⟨{23,25,27,45},by decide,by decide⟩
  · exact ⟨{9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,23,25,45},by decide,by decide⟩
  · exact ⟨{3,23,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,23,27,45},by decide,by decide⟩
  · exact ⟨{5,23,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23,27,45},by decide,by decide⟩
  · exact ⟨{3,5,23,25,27,45},by decide,by decide⟩
  · exact ⟨{9,23,25,27,45},by decide,by decide⟩
  · exact ⟨{1,9,23,25,27,45},by decide,by decide⟩

private def start : Finset ℕ := insert 83 (insert 81 (insert 75 (insert 69 (seed))))
private lemma initial : band start 23 := by
  refine add_band (d:=83) (by decide) ?_ (by decide)
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  exact initialSeed

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 23, 25, 27, 45, 69, 75, 81, 83, 115, 135, 207, 225, 249, 345, 405, 415, 575, 621, 675, 747, 1035, 1245, 1725, 1863, 1909, 2025, 2075, 2241, 3105, 3735, 5175, 5727, 6225, 6723, 9315, 9545, 11205, 15525, 17181, 18675, 28635, 33615, 46575, 47725, 51543, 56025, 85905, 143175, 154629, 168075, 257715, 429525, 773145, 1288575]
set_option maxRecDepth 6000 in
private lemma verified : testChain 3865725 9 23 3696291 0 0 divisorsList := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]

private def D (a b c : ℕ) := 3865725*(5^a*23^b*83^c)
private def F (a b c : ℕ) := 121*geo 5 (2+a)*geo 23 (1+b)*geo 83 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^4*5^(2+a)*23^(1+b)*83^(1+c) by unfold D; rw [pow_add,pow_add,pow_add]; ring]
  have cp3 : Nat.Coprime (3^4*5^(2+a)*23^(1+b)) (83^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 83).pow_left _,(by decide : Nat.Coprime 5 83).pow_left _⟩,(by decide : Nat.Coprime 23 83).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^4*5^(2+a)) (23^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 23).pow_left _,(by decide : Nat.Coprime 5 23).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^4) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 83)]
  rfl

private def choices (a b c : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 3 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 4 ∧ b = 1 ∧ c = 1)
private instance (a b c : ℕ) : Decidable (choices a b c) := by unfold choices; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable : ∀ a : Fin 11, ∀ b : Fin 6, ∀ c : Fin 4,
    D a b c*52200625 < 10^21 → Nat.gcd (D a b c) (F a b c) ∣ 22 → choices a b c := by
  decide +kernel

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 85 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (bound : a0+a1+a2+a3 ≤ 7) :
    2 ∣ sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3) := by
  have tw0 (h : a0=1) : 2 ∣ sig (p0^a0) := by
    rw [h,pow_one,sig_prime P0]
    obtain ⟨k,hk⟩ := P0.odd_of_ne_two (by omega)
    omega
  have tw1 (h : a1=1) : 2 ∣ sig (p1^a1) := by
    rw [h,pow_one,sig_prime P1]
    obtain ⟨k,hk⟩ := P1.odd_of_ne_two (by omega)
    omega
  have tw2 (h : a2=1) : 2 ∣ sig (p2^a2) := by
    rw [h,pow_one,sig_prime P2]
    obtain ⟨k,hk⟩ := P2.odd_of_ne_two (by omega)
    omega
  have tw3 (h : a3=1) : 2 ∣ sig (p3^a3) := by
    rw [h,pow_one,sig_prime P3]
    obtain ⟨k,hk⟩ := P3.odd_of_ne_two (by omega)
    omega
  by_cases h0 : a0 = 1
  · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
  by_cases h1 : a1 = 1
  · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
  by_cases h2 : a2 = 1
  · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3))))
  by_cases h3 : a3 = 1
  · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3))
  clear tw0 tw1 tw2 tw3
  omega

set_option maxHeartbeats 3500000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 85 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 3865725*((5^a*23^b*83^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (3865725*((5^a*23^b*83^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (3865725*((5^a*23^b*83^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 3865725*((5^a*23^b*83^c)*M) < 10^21 at total
  have hn : 3865725*M < 10^21 := (Nat.mul_le_mul_left 3865725
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*23^b*83^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 85 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 3865725 p0 := by
    rw [show 3865725 = 3^4*5^2*23^1*83^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 83) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 85 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 3865725 p1 := by
    rw [show 3865725 = 3^4*5^2*23^1*83^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 83) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 85 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 3865725 p2 := by
    rw [show 3865725 = 3^4*5^2*23^1*83^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 83) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 85 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 3865725 p3 := by
    rw [show 3865725 = 3^4*5^2*23^1*83^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 83) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 3865725 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 614125*p3 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3)
  have max2 : p2 ≤ 410693 := by
    by_contra! h
    have top : 85*85*410694*410694 ≤ M := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 410694 ≤ p2^a2))
      (by omega : 410694 ≤ p3^a3)
    omega
  have mx : bounded 410693 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 410693) a0) (bound_pwr P1 (by omega : p1 ≤ 410693) a1)) (bound_pwr P2 (by omega : p2 ≤ 410693) a2))
  let U := (5^a*23^b*83^c)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*23^b*83^c)*M = U*p3^a3 := by unfold M U; simp only [mul_assoc]
  have last : bounded 410693 (p3^a3) ∨ 9*p3^a3+46 ≤ 3696291*U := by
    by_cases h : p3 ≤ 410693
    · exact Or.inl (bound_pwr P3 h a3)
    right
    have us : 614125 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*23^b*83^c))
    have top : 614125*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 52200625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*52200625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*23^b*83^c ≤ 4955566 := by unfold D at lt; omega
  have ha : a < 11 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h)
      (by positivity : 0 < 23^b)) (by positivity : 0 < 83^c)
    omega
  have hb : b < 6 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a)
      (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 83^c)
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := Nat.mul_le_mul (by positivity : 0 < 5^a*23^b)
      (Nat.pow_le_pow_right (by decide : 0 < 83) h)
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
       ⟨(cp.of_dvd_left (by decide : 5 ∣ 3865725)).pow_left a,(cp.of_dvd_left (by decide : 23 ∣ 3865725)).pow_left b⟩,
       (cp.of_dvd_left (by decide : 83 ∣ 3865725)).pow_left c⟩⟩
  have rel : 3865725*((5^a*23^b*83^c)*M) = (154629*(23^b*83^c)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (154629*(23^b*83^c)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 23 5).pow_left _,(by decide : Nat.Coprime 83 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 3865725)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5)
    (by decide : 5 ≤ 410693) a) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 410693) b))
    (bound_pwr (by decide : Nat.Prime 83) (by decide : 83 ≤ 410693) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 85 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 7 := by
    by_contra! h
    have low : 85^8 ≤ 85^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 85^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 85 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 85 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 85 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 85 ≤ p3) a3))
    omega
  have divM : 2 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 3865725] at he
  change 2*(D a b c*M)+E = sig (D a b c*M) at he
  rw [sig_mul cross,sigD] at he
  have ev : 2 ∣ E := by
    have left : 2 ∣ 2*(D a b c*M) := dvd_mul_right _ _
    have sum2 : 2 ∣ 2*(D a b c*M)+E := by
      rw [he]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 2) divM) _
    exact (Nat.dvd_add_iff_right left).mpr sum2
  by_cases ne : ¬ (E = 2 ∨ E = 22)
  · clear he
    have h : E = 4 ∨ E = 6 ∨ E = 8 ∨ E = 10 ∨ E = 12 ∨ E = 14 ∨ E = 16 ∨ E = 18 ∨ E = 20 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨{1,3},by decide,by decide⟩
    · exact ⟨{1,5},by decide,by decide⟩
    · exact ⟨{3,5},by decide,by decide⟩
    · exact ⟨{1,9},by decide,by decide⟩
    · exact ⟨{3,9},by decide,by decide⟩
    · exact ⟨{5,9},by decide,by decide⟩
    · exact ⟨{1,15},by decide,by decide⟩
    · exact ⟨{3,15},by decide,by decide⟩
    · exact ⟨{5,15},by decide,by decide⟩
  have eq : E = 2 ∨ E = 22 := not_not.mp ne
  exfalso
  have dv : Nat.gcd (D a b c) (F a b c) ∣ 22 := by
    have left : Nat.gcd (D a b c) (F a b c) ∣ 2*(D a b c*M) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
    have all : Nat.gcd (D a b c) (F a b c) ∣ 2*(D a b c*M)+E := by
      rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact dvd_trans ((Nat.dvd_add_iff_right left).mpr all) (by rcases eq with rfl|rfl <;> decide)
  have choice : choices a b c := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ lt dv
  clear dv
  rw [← mul_assoc] at total
  change D a b c*M < 10^21 at total
  unfold choices at choice
  rcases choice with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show D 0 1 1 = 7379669025 by decide] at total he
    rw [show F 0 1 1 = 14464114819 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*7379669025*M+2 = 14464114819*sig M := by rw [mul_assoc]; exact he
      have rem : M % 14464114819 = 680904055 := by
        have h : 7379669025*M+1 ≡ 0 [MOD 14464114819] := by
          change (7379669025*M+1)%14464114819 = 0%14464114819
          obtain ⟨k,hk⟩ := divM
          have e : 7379669025*M+1 = 14464114819*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 7379669025*680904055+1 ≡ 0 [MOD 14464114819] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 14464114819 7379669025 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have high : p0 ≤ 607 := by
        clear rem
        by_contra! h
        have top : 608^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 608 ≤ p0^a0) (by omega : 608 ≤ p1^a1)) (by omega : 608 ≤ p2^a2)) (by omega : 608 ≤ p3^a3))
        exact (not_lt_of_ge (by decide : 10^21 ≤ 7379669025*608^4)) ((Nat.mul_le_mul_left 7379669025 top).trans_lt total)
      have g : 85 ≤ Nat.gcd M prim0 := by
        clear rem
        have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
        have ap : p0 ∣ prim0 := primes0 ⟨p0,by omega⟩ l0 P0
        have mp : 0 < M := by unfold M; positivity
        exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
      have v := Nat.mod_add_div M 14464114819
      rw [rem] at v
      have inRange : M / 14464114819 < 10 := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 14464114819)).mpr
        exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 7379669025*(10*14464114819)))
      have check := checked check0 _ inRange
      rw [Nat.zero_add,v] at check
      have a := safe rough g sigma
      rw [a] at check
      exact Bool.false_ne_true check
    · have sigma : 2*7379669025*M+22 = 14464114819*sig M := by rw [mul_assoc]; exact he
      have rem : M % 14464114819 = 7489944605 := by
        have h : 7379669025*M+11 ≡ 0 [MOD 14464114819] := by
          change (7379669025*M+11)%14464114819 = 0%14464114819
          obtain ⟨k,hk⟩ := divM
          have e : 7379669025*M+11 = 14464114819*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 7379669025*7489944605+11 ≡ 0 [MOD 14464114819] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 14464114819 7379669025 = 1)
          (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
      have high : p0 ≤ 607 := by
        clear rem
        by_contra! h
        have top : 608^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 608 ≤ p0^a0) (by omega : 608 ≤ p1^a1)) (by omega : 608 ≤ p2^a2)) (by omega : 608 ≤ p3^a3))
        exact (not_lt_of_ge (by decide : 10^21 ≤ 7379669025*608^4)) ((Nat.mul_le_mul_left 7379669025 top).trans_lt total)
      have g : 85 ≤ Nat.gcd M prim1 := by
        clear rem
        have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
        have ap : p0 ∣ prim1 := primes1 ⟨p0,by omega⟩ l0 P0
        have mp : 0 < M := by unfold M; positivity
        exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
      have v := Nat.mod_add_div M 14464114819
      rw [rem] at v
      have inRange : M / 14464114819 < 10 := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 14464114819)).mpr
        exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 7379669025*(10*14464114819)))
      have check := checked check1 _ inRange
      rw [Nat.zero_add,v] at check
      have a := safe rough g sigma
      rw [a] at check
      exact Bool.false_ne_true check
  · rw [show D 0 3 1 = 3903844914225 by decide] at total he
    rw [show F 0 3 1 = 7652144476603 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*3903844914225*M+2 = 7652144476603*sig M := by rw [mul_assoc]; exact he
      have rem : M % 7652144476603 = 5666181073560 := by
        have h : 3903844914225*M+1 ≡ 0 [MOD 7652144476603] := by
          change (3903844914225*M+1)%7652144476603 = 0%7652144476603
          obtain ⟨k,hk⟩ := divM
          have e : 3903844914225*M+1 = 7652144476603*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 3903844914225*5666181073560+1 ≡ 0 [MOD 7652144476603] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7652144476603 3903844914225 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 5666181073560 ≤ M := rem ▸ Nat.mod_le M 7652144476603
      exact (not_lt_of_ge (by decide : 10^21 ≤ 3903844914225*5666181073560)) ((Nat.mul_le_mul_left 3903844914225 ge).trans_lt total)
    · have sigma : 2*3903844914225*M+22 = 7652144476603*sig M := by rw [mul_assoc]; exact he
      have rem : M % 7652144476603 = 1110835996336 := by
        have h : 3903844914225*M+11 ≡ 0 [MOD 7652144476603] := by
          change (3903844914225*M+11)%7652144476603 = 0%7652144476603
          obtain ⟨k,hk⟩ := divM
          have e : 3903844914225*M+11 = 7652144476603*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 3903844914225*1110835996336+11 ≡ 0 [MOD 7652144476603] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7652144476603 3903844914225 = 1)
          (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
      have ge : 1110835996336 ≤ M := rem ▸ Nat.mod_le M 7652144476603
      exact (not_lt_of_ge (by decide : 10^21 ≤ 3903844914225*1110835996336)) ((Nat.mul_le_mul_left 3903844914225 ge).trans_lt total)
  · rw [show D 2 1 1 = 184491725625 by decide] at total he
    rw [show F 2 1 1 = 364402376569 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*184491725625*M+2 = 364402376569*sig M := by rw [mul_assoc]; exact he
      have rem : M % 364402376569 = 363589760903 := by
        have h : 184491725625*M+1 ≡ 0 [MOD 364402376569] := by
          change (184491725625*M+1)%364402376569 = 0%364402376569
          obtain ⟨k,hk⟩ := divM
          have e : 184491725625*M+1 = 364402376569*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 184491725625*363589760903+1 ≡ 0 [MOD 364402376569] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 364402376569 184491725625 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 363589760903 ≤ M := rem ▸ Nat.mod_le M 364402376569
      exact (not_lt_of_ge (by decide : 10^21 ≤ 184491725625*363589760903)) ((Nat.mul_le_mul_left 184491725625 ge).trans_lt total)
    · have sigma : 2*184491725625*M+22 = 364402376569*sig M := by rw [mul_assoc]; exact he
      have rem : M % 364402376569 = 355463604243 := by
        have h : 184491725625*M+11 ≡ 0 [MOD 364402376569] := by
          change (184491725625*M+11)%364402376569 = 0%364402376569
          obtain ⟨k,hk⟩ := divM
          have e : 184491725625*M+11 = 364402376569*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 184491725625*355463604243+11 ≡ 0 [MOD 364402376569] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 364402376569 184491725625 = 1)
          (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
      have ge : 355463604243 ≤ M := rem ▸ Nat.mod_le M 364402376569
      exact (not_lt_of_ge (by decide : 10^21 ≤ 184491725625*355463604243)) ((Nat.mul_le_mul_left 184491725625 ge).trans_lt total)
  · rw [show D 4 1 1 = 4612293140625 by decide] at total he
    rw [show F 4 1 1 = 9112858920319 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*4612293140625*M+2 = 9112858920319*sig M := by rw [mul_assoc]; exact he
      have rem : M % 9112858920319 = 99984516425 := by
        have h : 4612293140625*M+1 ≡ 0 [MOD 9112858920319] := by
          change (4612293140625*M+1)%9112858920319 = 0%9112858920319
          obtain ⟨k,hk⟩ := divM
          have e : 4612293140625*M+1 = 9112858920319*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 4612293140625*99984516425+1 ≡ 0 [MOD 9112858920319] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9112858920319 4612293140625 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 99984516425 ≤ M := rem ▸ Nat.mod_le M 9112858920319
      exact (not_lt_of_ge (by decide : 10^21 ≤ 4612293140625*99984516425)) ((Nat.mul_le_mul_left 4612293140625 ge).trans_lt total)
    · have sigma : 2*4612293140625*M+22 = 9112858920319*sig M := by rw [mul_assoc]; exact he
      have rem : M % 9112858920319 = 1099829680675 := by
        have h : 4612293140625*M+11 ≡ 0 [MOD 9112858920319] := by
          change (4612293140625*M+11)%9112858920319 = 0%9112858920319
          obtain ⟨k,hk⟩ := divM
          have e : 4612293140625*M+11 = 9112858920319*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 4612293140625*1099829680675+11 ≡ 0 [MOD 9112858920319] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9112858920319 4612293140625 = 1)
          (Nat.ModEq.add_right_cancel' 11 (h.trans h'.symm))
      have ge : 1099829680675 ≤ M := rem ▸ Nat.mod_le M 9112858920319
      exact (not_lt_of_ge (by decide : 10^21 ≤ 4612293140625*1099829680675)) ((Nat.mul_le_mul_left 4612293140625 ge).trans_lt total)
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro xs ys ht _
  obtain ⟨s0,ht,hl0⟩ := ht
  obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
  obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain rfl := List.forall₂_nil_left_iff.mp s4
  obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons,List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, _⟩
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  intro n hn hw hd
  have en : n = 3865725*((5^a*23^b*83^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
