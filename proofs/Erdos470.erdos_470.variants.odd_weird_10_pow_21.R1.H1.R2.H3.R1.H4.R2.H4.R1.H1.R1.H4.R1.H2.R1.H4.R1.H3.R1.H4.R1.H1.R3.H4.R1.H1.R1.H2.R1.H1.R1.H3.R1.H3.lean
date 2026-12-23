import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-
Formal verification by Astra 6.3 Medium. Fang proved the odd weird bound
(arXiv:2207.12906). We propagate a maximal interval of subset sums
of divisors. The sole missing even value is two. For this value the
prefix and its divisor sum have gcd dividing two. A finite certificate
bounds the two unrestricted prefix exponents. Multiplicativity and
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
  | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ (d ≤ 17 ∧ d+3 ≤ u ∧ L = 12) ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (base : 143 ≤ wt z) (init : K*v+2*L ≤ wt z)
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
      · by_cases enough : 8 ≤ v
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
    (base : 143 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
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
    (base : 143 ≤ wt z) (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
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

private lemma concludeBand {B K L S M W A U P : ℕ}
    (rel : B*M = A*9) (cop : A.Coprime 9)
    (eq : M=U*P) (last : bounded W P ∨ K*P+2*L ≤ S*U)
    (mx : bounded W U) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (base : 143 ≤ wt b) (wi : K+2*L ≤ wt b)
    (cap : 8*B+9*L ≤ 9*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*9+E = sig (A*9) → hits b E)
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
  have he : 2*A*9+E = sig (A*9) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 9 = 13 by decide] at val
  have defA := sig_def np (by decide : 1 < 9) (show A*9 ∣ B*M by rw [rel]) defi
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

private def rejectFactor (Y F B v p : ℕ) : Bool :=
  decide (1 < p ∧ (p < Y ∨ (v%(p*p) ≠ 0 ∧ (2*B*v+2)%(F*(p+1)) ≠ 0) ∨
    (v%(p*p)=0 ∧ v%(p*p*p) ≠ 0 ∧ (2*B*v+2)%(F*(1+p+p*p)) ≠ 0)))

private def tiny : ℕ := 23984823528925228172706521638692258396210
private def wide : ℕ := 1406352282691023622377308553623849445385312372096383394837347665772327665868276271568447653108324665411849028883473418251503340812746211401093340023725954559903873965963754837321555598072711181421928142757623201239783452842550760233820007468571237033296952014163736350007237638250613705796554791510515248431052059195077468365883679795312073907423775779141606566458193221114137789199555456764842801621029847243610674493156688660415186367343840478076873246701486014370034067035181744256983815290715505788586560720991544035209213
private def probe (Y F B A v : ℕ) : Bool :=
  let d := (Nat.gcd v A).minFac
  let e := (Nat.gcd (v/d) wide).minFac
  decide (Nat.gcd v tiny ≠ 1) || decide (Nat.gcd v A < Y) ||
    decide (Nat.gcd v wide < Y^2) || rejectFactor Y F B v d || rejectFactor Y F B v e

private def scan (Y F B A a step start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => probe Y F B A (a+step*(start+n)) && scan Y F B A a step start n

private lemma checked {Y F B A a step start n : ℕ}
    (h : scan Y F B A a step start n = true) (j : ℕ) (hj : j < n) :
    probe Y F B A (a+step*(start+j)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,hs⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : j = n
    · exact e.symm ▸ last
    · exact ih hs (by omega)

private lemma safe {Y F B A M : ℕ}
    (rough : ∀ p : ℕ, p.Prime → p ∣ M → Y ≤ p)
    (g : Y ≤ Nat.gcd M A) (gw : Y^2 ≤ Nat.gcd M wide) (clean : Nat.gcd M tiny = 1) (sigma : 2*B*M+2 = F*sig M) :
    probe Y F B A M = false := by
  have passes (d : ℕ) (dv : d ∣ M) : rejectFactor Y F B M d.minFac = false := by
    by_contra h
    have h' : rejectFactor Y F B M d.minFac = true := Bool.eq_true_of_not_eq_false h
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
  have e := passes (Nat.gcd (M/(Nat.gcd M A).minFac) wide)
    (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left M A))))
  simp [probe,clean,d,e,not_lt.mpr g,not_lt.mpr gw]

private def blocks (Y F B A a step : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => scan Y F B A a step (n*256) 256 && blocks Y F B A a step n

private lemma checkedBlocks {Y F B A a step n : ℕ}
    (h : blocks Y F B A a step n = true) (j : ℕ) (hj : j < n*256) :
    probe Y F B A (a+step*j) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,hs⟩ := Bool.and_eq_true_iff.mp h
    by_cases lt : j < n*256
    · exact ih hs lt
    have t := checked last (j-n*256) (by omega)
    rwa [Nat.add_sub_of_le (by omega : n*256 ≤ j)] at t

private def smallFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 6000000 in
private lemma widePrimes :
    ∀ p : Fin 1330, 105 ≤ p.val → Nat.Prime p.val → p.val ∣ wide := pa_sound (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cleanPrimes {M : ℕ} (rough : ∀ p : ℕ, p.Prime → p ∣ M → 105 ≤ p) :
    Nat.gcd M tiny = 1 := by
  have step (xs : List ℕ) (h : ∀ x ∈ xs, Nat.Prime x ∧ x < 105) :
      Nat.Coprime M xs.prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons,Nat.coprime_mul_iff_right]
      obtain ⟨hp,lt⟩ := h x (List.mem_cons_self ..)
      exact ⟨(hp.coprime_iff_not_dvd.mpr (fun dv => lt.not_ge (rough x hp dv))).symm,
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩
  exact step [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] (by decide +kernel)

private def prim0 : ℕ := 507163447028157497967347949855904837244074517634298904571306589512440112814075556029055009756870543014398673
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes0 :
    ∀ p : Fin 372, 105 ≤ p.val → Nat.Prime p.val → p.val ∣ prim0 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma check0 : blocks 105 279238297 143640225 prim0 919969595 1116953188 25 = true := by decide +kernel


private def prim1 : ℕ := 8295344602045799763963704586638166287
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes1 :
    ∀ p : Fin 196, 105 ≤ p.val → Nat.Prime p.val → p.val ∣ prim1 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma check1 : blocks 105 7035003547 3591005625 prim1 23867535511 28140014188 1 = true := by decide +kernel

private def start : Finset ℕ := {1,3,5,9,15,17,25,45,47}
set_option maxHeartbeats 2000000 in
private lemma initial : band start 12 := by
  intro i lo hi
  change i+12 ≤ 167 at hi
  have top : i ≤ 155 := by omega
  interval_cases i
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{1,3,9},by decide,by decide⟩
  · exact ⟨{5,9},by decide,by decide⟩
  · exact ⟨{15},by decide,by decide⟩
  · exact ⟨{1,15},by decide,by decide⟩
  · exact ⟨{17},by decide,by decide⟩
  · exact ⟨{3,15},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{1,5,15},by decide,by decide⟩
  · exact ⟨{5,17},by decide,by decide⟩
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{9,17},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{3,25},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{5,9,17},by decide,by decide⟩
  · exact ⟨{15,17},by decide,by decide⟩
  · exact ⟨{1,15,17},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{3,15,17},by decide,by decide⟩
  · exact ⟨{1,3,15,17},by decide,by decide⟩
  · exact ⟨{5,15,17},by decide,by decide⟩
  · exact ⟨{1,5,15,17},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{9,15,17},by decide,by decide⟩
  · exact ⟨{17,25},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,17},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{1,45},by decide,by decide⟩
  · exact ⟨{47},by decide,by decide⟩
  · exact ⟨{3,45},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{9,17,25},by decide,by decide⟩
  · exact ⟨{5,47},by decide,by decide⟩
  · exact ⟨{3,5,45},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{1,9,45},by decide,by decide⟩
  · exact ⟨{9,47},by decide,by decide⟩
  · exact ⟨{15,17,25},by decide,by decide⟩
  · exact ⟨{1,15,17,25},by decide,by decide⟩
  · exact ⟨{5,9,45},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{1,15,45},by decide,by decide⟩
  · exact ⟨{17,45},by decide,by decide⟩
  · exact ⟨{3,15,45},by decide,by decide⟩
  · exact ⟨{17,47},by decide,by decide⟩
  · exact ⟨{5,15,45},by decide,by decide⟩
  · exact ⟨{9,15,17,25},by decide,by decide⟩
  · exact ⟨{5,17,45},by decide,by decide⟩
  · exact ⟨{3,5,15,45},by decide,by decide⟩
  · exact ⟨{9,15,45},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{9,17,45},by decide,by decide⟩
  · exact ⟨{25,47},by decide,by decide⟩
  · exact ⟨{3,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,45},by decide,by decide⟩
  · exact ⟨{5,25,45},by decide,by decide⟩
  · exact ⟨{5,9,17,45},by decide,by decide⟩
  · exact ⟨{15,17,45},by decide,by decide⟩
  · exact ⟨{1,15,17,45},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{3,15,17,45},by decide,by decide⟩
  · exact ⟨{9,25,47},by decide,by decide⟩
  · exact ⟨{5,15,17,45},by decide,by decide⟩
  · exact ⟨{1,5,15,17,45},by decide,by decide⟩
  · exact ⟨{5,9,25,45},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{9,15,17,45},by decide,by decide⟩
  · exact ⟨{17,25,45},by decide,by decide⟩
  · exact ⟨{3,15,25,45},by decide,by decide⟩
  · exact ⟨{17,25,47},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,17,45},by decide,by decide⟩
  · exact ⟨{45,47},by decide,by decide⟩
  · exact ⟨{1,45,47},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,45,47},by decide,by decide⟩
  · exact ⟨{9,17,25,45},by decide,by decide⟩
  · exact ⟨{5,45,47},by decide,by decide⟩
  · exact ⟨{9,17,25,47},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,5,45,47},by decide,by decide⟩
  · exact ⟨{9,45,47},by decide,by decide⟩
  · exact ⟨{15,17,25,45},by decide,by decide⟩
  · exact ⟨{1,15,17,25,45},by decide,by decide⟩
  · exact ⟨{15,17,25,47},by decide,by decide⟩
  · exact ⟨{3,15,17,25,45},by decide,by decide⟩
  · exact ⟨{5,9,45,47},by decide,by decide⟩
  · exact ⟨{15,45,47},by decide,by decide⟩
  · exact ⟨{1,15,45,47},by decide,by decide⟩
  · exact ⟨{17,45,47},by decide,by decide⟩
  · exact ⟨{3,15,45,47},by decide,by decide⟩
  · exact ⟨{9,15,17,25,45},by decide,by decide⟩
  · exact ⟨{5,15,45,47},by decide,by decide⟩
  · exact ⟨{9,15,17,25,47},by decide,by decide⟩
  · exact ⟨{5,17,45,47},by decide,by decide⟩
  · exact ⟨{3,5,15,45,47},by decide,by decide⟩
  · exact ⟨{9,15,45,47},by decide,by decide⟩
  · exact ⟨{25,45,47},by decide,by decide⟩
  · exact ⟨{9,17,45,47},by decide,by decide⟩
  · exact ⟨{3,9,15,45,47},by decide,by decide⟩
  · exact ⟨{3,25,45,47},by decide,by decide⟩
  · exact ⟨{5,9,15,45,47},by decide,by decide⟩
  · exact ⟨{5,25,45,47},by decide,by decide⟩
  · exact ⟨{5,9,17,45,47},by decide,by decide⟩
  · exact ⟨{15,17,45,47},by decide,by decide⟩
  · exact ⟨{1,15,17,45,47},by decide,by decide⟩
  · exact ⟨{9,25,45,47},by decide,by decide⟩
  · exact ⟨{3,15,17,45,47},by decide,by decide⟩
  · exact ⟨{1,3,15,17,45,47},by decide,by decide⟩
  · exact ⟨{5,15,17,45,47},by decide,by decide⟩
  · exact ⟨{1,5,15,17,45,47},by decide,by decide⟩
  · exact ⟨{5,9,25,45,47},by decide,by decide⟩
  · exact ⟨{15,25,45,47},by decide,by decide⟩
  · exact ⟨{9,15,17,45,47},by decide,by decide⟩
  · exact ⟨{17,25,45,47},by decide,by decide⟩
  · exact ⟨{3,15,25,45,47},by decide,by decide⟩
  · exact ⟨{3,9,15,17,45,47},by decide,by decide⟩
  · exact ⟨{5,15,25,45,47},by decide,by decide⟩
  · exact ⟨{5,9,15,17,45,47},by decide,by decide⟩
  · exact ⟨{5,17,25,45,47},by decide,by decide⟩
  · exact ⟨{3,5,15,25,45,47},by decide,by decide⟩
  · exact ⟨{9,15,25,45,47},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45,47},by decide,by decide⟩
  · exact ⟨{9,17,25,45,47},by decide,by decide⟩
  · exact ⟨{3,9,15,25,45,47},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,45,47},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45,47},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,45,47},by decide,by decide⟩
  · exact ⟨{5,9,17,25,45,47},by decide,by decide⟩
  · exact ⟨{15,17,25,45,47},by decide,by decide⟩
  · exact ⟨{1,15,17,25,45,47},by decide,by decide⟩
  · exact ⟨{3,5,9,17,25,45,47},by decide,by decide⟩
  · exact ⟨{3,15,17,25,45,47},by decide,by decide⟩
  · exact ⟨{1,3,15,17,25,45,47},by decide,by decide⟩
  · exact ⟨{5,15,17,25,45,47},by decide,by decide⟩
  · exact ⟨{1,5,15,17,25,45,47},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 17, 25, 45, 47, 51, 75, 85, 141, 153, 225, 235, 255, 289, 423, 425, 705, 765, 799, 867, 1175, 1275, 1445, 2115, 2397, 2601, 3525, 3825, 3995, 4335, 7191, 7225, 10575, 11985, 13005, 13583, 19975, 21675, 35955, 40749, 59925, 65025, 67915, 122247, 179775, 203745, 339575, 611235, 1018725]
set_option maxRecDepth 6000 in
private lemma verified : testChain 3056175 9 12 2882433 0 0 divisorsList := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]

private def D (a c : ℕ) := 3056175*(5^a*47^c)
private def F (a c : ℕ) := 13*geo 5 (2+a)*307*geo 47 (1+c)
private lemma sigD (a c : ℕ) : sig (D a c) = F a c := by
  rw [show D a c = 3^2*5^(2+a)*17^2*47^(1+c) by unfold D; rw [pow_add,pow_add]; ring]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*17^2) (47^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 47).pow_left _,(by decide : Nat.Coprime 5 47).pow_left _⟩,(by decide : Nat.Coprime 17 47).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^2*5^(2+a)) (17^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 17).pow_left _,(by decide : Nat.Coprime 5 17).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^2) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 5).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 17), pp (by decide : Nat.Prime 47)]
  rfl

private def choices (a c : ℕ) : Prop := (a = 0 ∧ c = 1) ∨ (a = 2 ∧ c = 1)
private instance (a c : ℕ) : Decidable (choices a c) := by unfold choices; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable : ∀ a : Fin 7, ∀ c : Fin 3,
    D a c*12762815625 < 10^21 → Nat.gcd (D a c) (F a c) ∣ 2 → choices a c := by
  decide +kernel
private lemma enough {p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 : ℕ}
    (l0 : 105 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2)
    (l3 : p2+2 ≤ p3) (l4 : p3+2 ≤ p4)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3) (u4 : 0 < a4)
    (bound : a0+a1+a2+a3+a4 ≤ 7) : 8 ∣ sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3)*sig (p4^a4) := by
  have tw0 (h : a0 = 1) : 2 ∣ sig (p0^a0) := by
    rw [h,pow_one,sig_prime P0]
    obtain ⟨k,hk⟩ := P0.odd_of_ne_two (by omega)
    omega
  have tw1 (h : a1 = 1) : 2 ∣ sig (p1^a1) := by
    clear tw0
    rw [h,pow_one,sig_prime P1]
    obtain ⟨k,hk⟩ := P1.odd_of_ne_two (by omega)
    omega
  have tw2 (h : a2 = 1) : 2 ∣ sig (p2^a2) := by
    clear tw0 tw1
    rw [h,pow_one,sig_prime P2]
    obtain ⟨k,hk⟩ := P2.odd_of_ne_two (by omega)
    omega
  have tw3 (h : a3 = 1) : 2 ∣ sig (p3^a3) := by
    clear tw0 tw1 tw2
    rw [h,pow_one,sig_prime P3]
    obtain ⟨k,hk⟩ := P3.odd_of_ne_two (by omega)
    omega
  have tw4 (h : a4 = 1) : 2 ∣ sig (p4^a4) := by
    clear tw0 tw1 tw2 tw3
    rw [h,pow_one,sig_prime P4]
    obtain ⟨k,hk⟩ := P4.odd_of_ne_two (by omega)
    omega
  by_cases h0 : a0 = 1
  · by_cases h1 : a1 = 1
    · by_cases h2 : a2 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3)))) (one_dvd (sig (p4^a4))))
      by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3)) (one_dvd (sig (p4^a4))))
      by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3)))) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    by_cases h2 : a2 = 1
    · by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3)) (one_dvd (sig (p4^a4))))
      by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3)))) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    by_cases h3 : a3 = 1
    · by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3)) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    clear tw0 tw1 tw2 tw3 tw4
    omega
  by_cases h1 : a1 = 1
  · by_cases h2 : a2 = 1
    · by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (tw3 h3)) (one_dvd (sig (p4^a4))))
      by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3)))) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    by_cases h3 : a3 = 1
    · by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3)) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    clear tw0 tw1 tw2 tw3 tw4
    omega
  by_cases h2 : a2 = 1
  · by_cases h3 : a3 = 1
    · by_cases h4 : a4 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3)) (tw4 h4))
      clear tw0 tw1 tw2 tw3 tw4
      omega
    clear tw0 tw1 tw2 tw3 tw4
    omega
  clear tw0 tw1 tw2 tw3 tw4
  omega

set_option maxHeartbeats 4000000 in
private lemma solve {a c : ℕ} {p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 : ℕ}
    (l0 : 105 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2)
    (l3 : p2+2 ≤ p3) (l4 : p3+2 ≤ p4)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3) (u4 : 0 < a4)
    (total : 3056175*((5^a*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)) < 10^21)
    (hw : (3056175*((5^a*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4))).Weird)
    (hd : ∀ d ∈ (3056175*((5^a*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3*p4^a4
  change 3056175*((5^a*47^c)*M) < 10^21 at total
  have hn : 3056175*M < 10^21 := (Nat.mul_le_mul_left 3056175
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*47^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 105 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 3056175 p0 := by
    change Nat.Coprime (3^2*5^2*17^2*47^1) p0
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 105 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 3056175 p1 := by
    change Nat.Coprime (3^2*5^2*17^2*47^1) p1
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 105 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 3056175 p2 := by
    change Nat.Coprime (3^2*5^2*17^2*47^1) p2
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 105 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 3056175 p3 := by
    change Nat.Coprime (3^2*5^2*17^2*47^1) p3
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have po4 := Nat.le_self_pow u4.ne' p4
  have low4 : 105 ≤ p4^a4 := by omega
  have c4 : Nat.Coprime 3056175 p4 := by
    change Nat.Coprime (3^2*5^2*17^2*47^1) p4
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P4).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P4).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P4).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 47) P4).mpr (by omega)).pow_left 1⟩
  have cross4 : Nat.Coprime (p0^a0*p1^a1*p2^a2*p3^a3) (p4^a4) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes P0 P4).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P4).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P4).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P3 P4).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 3056175 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩,c4.pow_right _⟩
  have max3 : p3 ≤ 320267 := by
    by_contra! h
    have top : 1157625*320268*320268 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) (by omega : 320268 ≤ p3^a3)) (by omega : 320268 ≤ p4^a4))
    omega
  have mx : bounded 320267 (p0^a0*p1^a1*p2^a2*p3^a3) := (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 320267) a0) (bound_pwr P1 (by omega : p1 ≤ 320267) a1)) (bound_pwr P2 (by omega : p2 ≤ 320267) a2)) (bound_pwr P3 (by omega : p3 ≤ 320267) a3))
  let U := (5^a*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3)
  have cut : (5^a*47^c)*M = U*p4^a4 := by unfold M U; simp only [mul_assoc]
  have last : bounded 320267 (p4^a4) ∨ 9*p4^a4+24 ≤ 2882433*U := by
    right
    have us : 121550625 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*47^c))
    have top : 121550625*p4^a4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) le_rfl)
    omega
  have mlow : 12762815625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) low4)
  have lt : D a c*12762815625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*47^c ≤ 25637 := by unfold D at lt; omega
  have ha : a < 7 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) (by positivity : 0 < 47^c)
    omega
  have hc : c < 3 := by
    by_contra! h
    have t := Nat.mul_le_mul (by positivity : 0 < 5^a)
      (Nat.pow_le_pow_right (by decide : 0 < 47) h)
    omega
  have cross : Nat.Coprime (D a c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr
       ⟨(cp.of_dvd_left (by decide : 5 ∣ 3056175)).pow_left a,
       (cp.of_dvd_left (by decide : 47 ∣ 3056175)).pow_left c⟩⟩
  have rel : 3056175*((5^a*47^c)*M) = 339575*((5^a*47^c)*M)*9 := by ring
  have cop : Nat.Coprime (339575*((5^a*47^c)*M)) 9 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨by decide, ⟨⟨(by decide : Nat.Coprime 5 9).pow_left _,(by decide : Nat.Coprime 47 9).pow_left _⟩,
      (cp.of_dvd_left (by decide : 9 ∣ 3056175)).symm⟩⟩
  have mx' := bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5)
    (by decide : 5 ≤ 320267) a)
    (bound_pwr (by decide : Nat.Prime 47) (by decide : 47 ≤ 320267) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 105 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with (((h|h)|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P4).mp (hp.dvd_of_dvd_pow h); omega
  have high2 : p1 ≤ 1329 := by
    by_contra! h
    have top : 105*1330*1330*1330*1330 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 1330 ≤ p1^a1)) (by omega : 1330 ≤ p2^a2)) (by omega : 1330 ≤ p3^a3)) (by omega : 1330 ≤ p4^a4))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 3056175*(105*1330*1330*1330*1330))) ((Nat.mul_le_mul_left 3056175 top).trans_lt hn)
  have gw : 105^2 ≤ Nat.gcd M wide := by
    have d : p0*p1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _) _
    have ap0 : p0 ∣ wide := widePrimes ⟨p0,by omega⟩ l0 P0
    have ap1 : p1 ∣ wide := widePrimes ⟨p1,by omega⟩ (by change 105 ≤ p1; omega) P1
    have cp0 := (Nat.coprime_primes P0 P1).mpr (by omega)
    have ap := cp0.mul_dvd_of_dvd_of_dvd ap0 ap1
    have mp : 0 < M := by unfold M; positivity
    exact (Nat.mul_le_mul l0 (by omega : 105 ≤ p1)).trans
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
  have bound : a0+a1+a2+a3+a4 ≤ 7 := by
    by_contra! h
    have low : 105^8 ≤ 105^(a0+a1+a2+a3+a4) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add,pow_add] at low
    have lt : 105^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 105 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 105 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 105 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 105 ≤ p3) a3)) (Nat.pow_le_pow_left (by omega : 105 ≤ p4) a4))
    omega
  have divM : 8 ∣ sig M := by
    unfold M
    rw [sig_mul cross4,sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 l4 P0 P1 P2 P3 P4 u0 u1 u2 u3 u4 bound
  refine concludeBand rel cop cut last mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 3056175] at he
  change 2*(D a c*M)+E = sig (D a c*M) at he
  rw [sig_mul cross,sigD] at he
  have ev : 2 ∣ E := by
    have left : 2 ∣ 2*(D a c*M) := dvd_mul_right _ _
    have sum2 : 2 ∣ 2*(D a c*M)+E := by
      rw [he]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 8) divM) _
    exact (Nat.dvd_add_iff_right left).mpr sum2
  by_cases ne : E ≠ 2
  · clear he
    have h : E = 4 ∨ E = 6 ∨ E = 8 ∨ E = 10 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨{1,3},by decide,by decide⟩
    · exact ⟨{1,5},by decide,by decide⟩
    · exact ⟨{3,5},by decide,by decide⟩
    · exact ⟨{1,9},by decide,by decide⟩
  have eq : E = 2 := not_not.mp ne
  subst E
  exfalso
  have dv : Nat.gcd (D a c) (F a c) ∣ 2 := by
    have left : Nat.gcd (D a c) (F a c) ∣ 2*(D a c*M) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
    have all : Nat.gcd (D a c) (F a c) ∣ 2*(D a c*M)+2 := by
      rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_iff_right left).mpr all
  have choice : choices a c := viable ⟨a,ha⟩ ⟨c,hc⟩ lt dv
  clear dv
  rw [← mul_assoc] at total
  change D a c*M < 10^21 at total
  unfold choices at choice
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show D 0 1 = 143640225 by decide] at total he
    rw [show F 0 1 = 279238297 by decide] at he
    have sigma : 2*143640225*M+2 = 279238297*sig M := by rw [mul_assoc]; exact he
    have rem : M % 1116953188 = 919969595 := by
      have h : 143640225*M+1 ≡ 0 [MOD 1116953188] := by
        change (143640225*M+1)%1116953188 = 0%1116953188
        obtain ⟨k,hk⟩ := divM
        have e : 143640225*M+1 = 1116953188*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 143640225*919969595+1 ≡ 0 [MOD 1116953188] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1116953188 143640225 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have high : p0 ≤ 371 := by
      clear rem
      by_contra! h
      have top : 372^5 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 372 ≤ p0^a0) (by omega : 372 ≤ p1^a1)) (by omega : 372 ≤ p2^a2)) (by omega : 372 ≤ p3^a3)) (by omega : 372 ≤ p4^a4))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 143640225*372^5)) ((Nat.mul_le_mul_left 143640225 top).trans_lt total)
    have g : 105 ≤ Nat.gcd M prim0 := by
      clear rem
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _) _
      have ap : p0 ∣ prim0 := primes0 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 1116953188
    rw [rem] at v
    have inRange : M / 1116953188 < 25*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1116953188)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 143640225*(25*256*1116953188)))
    have check := checkedBlocks check0 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) sigma
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [show D 2 1 = 3591005625 by decide] at total he
    rw [show F 2 1 = 7035003547 by decide] at he
    have sigma : 2*3591005625*M+2 = 7035003547*sig M := by rw [mul_assoc]; exact he
    have rem : M % 28140014188 = 23867535511 := by
      have h : 3591005625*M+1 ≡ 0 [MOD 28140014188] := by
        change (3591005625*M+1)%28140014188 = 0%28140014188
        obtain ⟨k,hk⟩ := divM
        have e : 3591005625*M+1 = 28140014188*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3591005625*23867535511+1 ≡ 0 [MOD 28140014188] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 28140014188 3591005625 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have high : p0 ≤ 195 := by
      clear rem
      by_contra! h
      have top : 196^5 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 196 ≤ p0^a0) (by omega : 196 ≤ p1^a1)) (by omega : 196 ≤ p2^a2)) (by omega : 196 ≤ p3^a3)) (by omega : 196 ≤ p4^a4))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 3591005625*196^5)) ((Nat.mul_le_mul_left 3591005625 top).trans_lt total)
    have g : 105 ≤ Nat.gcd M prim1 := by
      clear rem
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _) _
      have ap : p0 ∣ prim1 := primes1 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 28140014188
    rw [rem] at v
    have inRange : M / 28140014188 < 1*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 28140014188)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 3591005625*(1*256*28140014188)))
    have check := checkedBlocks check1 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) sigma
    rw [a] at check
    exact Bool.false_ne_true check
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  obtain ⟨⟨p4,a4⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons,List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, l4, _, P4, _, u4, _⟩
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  have eq2 : 2 = e2 := g2 rfl
  subst e2
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h3
  intro n hn hw hd
  have en : n = 3056175*((5^a*47^c)*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (c:=c) l0 l1 l2 l3 l4 P0 P1 P2 P3 P4 u0 u1 u2 u3 u4 hn hw hd
