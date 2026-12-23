import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H1_R1_H2_R1

/-
Formal verification by Astra 6.3 Medium. Fang proved the odd weird bound
(arXiv:2207.12906). We propagate a maximal interval of subset sums
of divisors. The sole missing even value is two. For this value the
prefix and its divisor sum have gcd dividing two. A finite certificate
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

private lemma concludeBand {B K L S M W A : ℕ}
    (rel : B*M = A*9) (cop : A.Coprime 9)
    (mx : bounded W M) (step : K*W+2*L ≤ S)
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
  have full := extendChain closed (base.trans (maxz b hmc)) (wi.trans (maxz b hmc)) step ds cert mx mp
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

private def tiny : ℕ := 10014646650599190067509233131649940057366334653200433090
private def wide : ℕ := 12099019748205214386714411189357250380443269302687766842364859052237992179484407842300976607757216302385180378629937604564110125449076684228392348890256259435070946797468673096019147596230049321056485107603034157057959745309624944949641638673467177789518989492080642247495713351518801823658462491669538338449906156226587591083559388746560304140306051068941457790111982651944227705227264602520508628318002221480745619305637276164445039983805384365100966277207332248007019201152583370578898765803053344147904806784435564327675633341770407061227863543579394578472777225163975303014803585645826339052009956460063912002233575446455782101055532920159564865899835381778643131876290074178165712797904620841513540756696703528274657608386440347557416013276823740241091108186179215300360503380308453688065866234492204536271637599209955450275811858478799547365232836204340893428282967835661766105307286654407263064128052579663119630604173584974244722481135135165439960842933185803112004913435932746888609701425536014146150101321572095819467853175463313080837933157139303756177137342157001479527419102734478104866754130884758117144734959571364598199358794478291578200681090114214568237906436908979843378416810207984161240809400169139716851639546531290122385757127418233990526938046890859343692783199061535419240632775422985990348091369469628528348614538053408367495430760189163620075726375473696688635884946966780711543542986877824488593345408125294428129445017731057739929551027752481854243969903013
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
    ∀ p : Fin 3618, 144 ≤ p.val → Nat.Prime p.val → p.val ∣ wide := pa_sound (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cleanPrimes {M : ℕ} (rough : ∀ p : ℕ, p.Prime → p ∣ M → 144 ≤ p) :
    Nat.gcd M tiny = 1 := by
  have step (xs : List ℕ) (h : ∀ x ∈ xs, Nat.Prime x ∧ x < 144) :
      Nat.Coprime M xs.prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons,Nat.coprime_mul_iff_right]
      obtain ⟨hp,lt⟩ := h x (List.mem_cons_self ..)
      exact ⟨(hp.coprime_iff_not_dvd.mpr (fun dv => lt.not_ge (rough x hp dv))).symm,
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩
  exact step [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139] (by decide +kernel)

private def prim0 : ℕ := 13359824204082854020373082216420092122807815253142421398009228846135504483586891606516907300678975758066878363936104981420513309043673719746683976096811962573038175820163429743102560234808113076649893379455979169986675547236984688636223307646012718784580204319049425550224373914508826683056837447862223252074510606171437325563624588295253418758572042739674215839733738143334198547142088762339542618314953740157752853989971041564663256306042706349093662716482269274976269792457902695860069109621137018456363348385131861684547446647111713025239957281817973651854056290049855838522641431879419864862777548451985779990565520774700012113
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes0 :
    ∀ p : Fin 1617, 144 ≤ p.val → Nat.Prime p.val → p.val ∣ prim0 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma check0 : blocks 144 291486676 146761425 prim0 178135391 1165946704 23 = true := by decide +kernel


private def prim2 : ℕ := 990959191269320832095040792415276735075592429632942102170697470071756901132551689659505011088747724880311659832176371640206494957266912392991748508310624029751172339627556273410480893534632429035824739973992041559160227674970207132821702555817
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes2 :
    ∀ p : Fin 724, 144 ≤ p.val → Nat.Prime p.val → p.val ∣ prim2 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma check2 : blocks 144 7343583676 3669035625 prim2 3280802871 29374334704 1 = true := by decide +kernel

private def start : Finset ℕ := {1,3,5,9,15,17,25,37,45}
set_option maxHeartbeats 2000000 in
private lemma initial : band start 12 := by
  intro i lo hi
  change i+12 ≤ 157 at hi
  have top : i ≤ 145 := by omega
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
  · exact ⟨{37},by decide,by decide⟩
  · exact ⟨{1,37},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{9,15,17},by decide,by decide⟩
  · exact ⟨{17,25},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,17},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{9,37},by decide,by decide⟩
  · exact ⟨{5,17,25},by decide,by decide⟩
  · exact ⟨{3,45},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{9,17,25},by decide,by decide⟩
  · exact ⟨{15,37},by decide,by decide⟩
  · exact ⟨{1,15,37},by decide,by decide⟩
  · exact ⟨{17,37},by decide,by decide⟩
  · exact ⟨{3,15,37},by decide,by decide⟩
  · exact ⟨{5,9,17,25},by decide,by decide⟩
  · exact ⟨{15,17,25},by decide,by decide⟩
  · exact ⟨{1,15,17,25},by decide,by decide⟩
  · exact ⟨{5,17,37},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{9,15,37},by decide,by decide⟩
  · exact ⟨{25,37},by decide,by decide⟩
  · exact ⟨{9,17,37},by decide,by decide⟩
  · exact ⟨{3,9,15,37},by decide,by decide⟩
  · exact ⟨{3,25,37},by decide,by decide⟩
  · exact ⟨{9,15,17,25},by decide,by decide⟩
  · exact ⟨{5,25,37},by decide,by decide⟩
  · exact ⟨{5,9,17,37},by decide,by decide⟩
  · exact ⟨{15,17,37},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{9,25,37},by decide,by decide⟩
  · exact ⟨{3,15,17,37},by decide,by decide⟩
  · exact ⟨{3,25,45},by decide,by decide⟩
  · exact ⟨{5,15,17,37},by decide,by decide⟩
  · exact ⟨{5,25,45},by decide,by decide⟩
  · exact ⟨{5,9,25,37},by decide,by decide⟩
  · exact ⟨{15,25,37},by decide,by decide⟩
  · exact ⟨{9,15,17,37},by decide,by decide⟩
  · exact ⟨{17,25,37},by decide,by decide⟩
  · exact ⟨{3,15,25,37},by decide,by decide⟩
  · exact ⟨{3,9,15,17,37},by decide,by decide⟩
  · exact ⟨{37,45},by decide,by decide⟩
  · exact ⟨{1,37,45},by decide,by decide⟩
  · exact ⟨{5,17,25,37},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{9,15,25,37},by decide,by decide⟩
  · exact ⟨{17,25,45},by decide,by decide⟩
  · exact ⟨{9,17,25,37},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{9,37,45},by decide,by decide⟩
  · exact ⟨{5,17,25,45},by decide,by decide⟩
  · exact ⟨{5,9,17,25,37},by decide,by decide⟩
  · exact ⟨{15,17,25,37},by decide,by decide⟩
  · exact ⟨{1,15,17,25,37},by decide,by decide⟩
  · exact ⟨{9,17,25,45},by decide,by decide⟩
  · exact ⟨{15,37,45},by decide,by decide⟩
  · exact ⟨{1,15,37,45},by decide,by decide⟩
  · exact ⟨{17,37,45},by decide,by decide⟩
  · exact ⟨{3,15,37,45},by decide,by decide⟩
  · exact ⟨{5,9,17,25,45},by decide,by decide⟩
  · exact ⟨{15,17,25,45},by decide,by decide⟩
  · exact ⟨{9,15,17,25,37},by decide,by decide⟩
  · exact ⟨{5,17,37,45},by decide,by decide⟩
  · exact ⟨{3,15,17,25,45},by decide,by decide⟩
  · exact ⟨{9,15,37,45},by decide,by decide⟩
  · exact ⟨{25,37,45},by decide,by decide⟩
  · exact ⟨{9,17,37,45},by decide,by decide⟩
  · exact ⟨{3,9,15,37,45},by decide,by decide⟩
  · exact ⟨{3,25,37,45},by decide,by decide⟩
  · exact ⟨{9,15,17,25,45},by decide,by decide⟩
  · exact ⟨{5,25,37,45},by decide,by decide⟩
  · exact ⟨{5,9,17,37,45},by decide,by decide⟩
  · exact ⟨{15,17,37,45},by decide,by decide⟩
  · exact ⟨{1,15,17,37,45},by decide,by decide⟩
  · exact ⟨{9,25,37,45},by decide,by decide⟩
  · exact ⟨{3,15,17,37,45},by decide,by decide⟩
  · exact ⟨{1,3,15,17,37,45},by decide,by decide⟩
  · exact ⟨{5,15,17,37,45},by decide,by decide⟩
  · exact ⟨{1,5,15,17,37,45},by decide,by decide⟩
  · exact ⟨{5,9,25,37,45},by decide,by decide⟩
  · exact ⟨{15,25,37,45},by decide,by decide⟩
  · exact ⟨{9,15,17,37,45},by decide,by decide⟩
  · exact ⟨{17,25,37,45},by decide,by decide⟩
  · exact ⟨{3,15,25,37,45},by decide,by decide⟩
  · exact ⟨{3,9,15,17,37,45},by decide,by decide⟩
  · exact ⟨{5,15,25,37,45},by decide,by decide⟩
  · exact ⟨{5,9,15,17,37,45},by decide,by decide⟩
  · exact ⟨{5,17,25,37,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,37,45},by decide,by decide⟩
  · exact ⟨{9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{9,17,25,37,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,37,45},by decide,by decide⟩
  · exact ⟨{5,9,17,25,37,45},by decide,by decide⟩
  · exact ⟨{15,17,25,37,45},by decide,by decide⟩
  · exact ⟨{1,15,17,25,37,45},by decide,by decide⟩
  · exact ⟨{3,5,9,17,25,37,45},by decide,by decide⟩
  · exact ⟨{3,15,17,25,37,45},by decide,by decide⟩
  · exact ⟨{1,3,15,17,25,37,45},by decide,by decide⟩
  · exact ⟨{5,15,17,25,37,45},by decide,by decide⟩
  · exact ⟨{1,5,15,17,25,37,45},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 17, 25, 37, 45, 51, 61, 75, 85, 111, 153, 183, 185, 225, 255, 289, 305, 333, 425, 549, 555, 629, 765, 867, 915, 925, 1037, 1275, 1445, 1525, 1665, 1887, 2257, 2601, 2745, 2775, 3111, 3145, 3825, 4335, 4575, 5185, 5661, 6771, 7225, 8325, 9333, 9435, 10693, 11285, 13005, 13725, 15555, 15725, 17629, 20313, 21675, 25925, 28305, 32079, 33855, 38369, 46665, 47175, 52887, 53465, 56425, 65025, 77775, 88145, 96237, 101565, 115107, 141525, 158661, 160395, 169275, 191845, 233325, 264435, 267325, 345321, 440725, 481185, 507825, 575535, 652273, 793305, 801975, 959225, 1322175, 1726605, 1956819, 2405925, 2877675, 3261365, 3966525, 5870457, 8633025, 9784095, 16306825, 29352285, 48920475]
set_option maxRecDepth 6000 in
private lemma verified : testChain 146761425 9 12 144725251 0 0 divisorsList := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]

private def D (a b c : ℕ) := 146761425*(5^a*37^b*61^c)
private def F (a b c : ℕ) := 13*geo 5 (2+a)*307*geo 37 (1+b)*geo 61 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^2*5^(2+a)*17^2*37^(1+b)*61^(1+c) by unfold D; rw [pow_add,pow_add,pow_add]; ring]
  have cp4 : Nat.Coprime (3^2*5^(2+a)*17^2*37^(1+b)) (61^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 61).pow_left _,(by decide : Nat.Coprime 5 61).pow_left _⟩,(by decide : Nat.Coprime 17 61).pow_left _⟩,(by decide : Nat.Coprime 37 61).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^2*5^(2+a)*17^2) (37^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 37).pow_left _,(by decide : Nat.Coprime 5 37).pow_left _⟩,(by decide : Nat.Coprime 17 37).pow_left _⟩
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
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 17), pp (by decide : Nat.Prime 37), pp (by decide : Nat.Prime 61)]
  rfl

private def choices (a b c : ℕ) : Prop := (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 4 ∧ b = 0 ∧ c = 0) ∨ (a = 6 ∧ b = 0 ∧ c = 0)
private instance (a b c : ℕ) : Decidable (choices a b c) := by unfold choices; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable : ∀ a : Fin 9, ∀ b c : Fin 4,
    D a b c*429981696 < 10^21 → Nat.gcd (D a b c) (F a b c) ∣ 2 → choices a b c := by
  decide +kernel

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 144 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (bound : a0+a1+a2+a3 ≤ 5) :
    8 ∣ sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3) := by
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
  · by_cases h1 : a1 = 1
    · by_cases h2 : a2 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3))))
      by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3))
      clear tw0 tw1 tw2 tw3
      omega
    by_cases h2 : a2 = 1
    · by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3))
      clear tw0 tw1 tw2 tw3
      omega
    clear tw0 tw1 tw2 tw3
    omega
  by_cases h1 : a1 = 1
  · by_cases h2 : a2 = 1
    · by_cases h3 : a3 = 1
      · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (tw3 h3))
      clear tw0 tw1 tw2 tw3
      omega
    clear tw0 tw1 tw2 tw3
    omega
  clear tw0 tw1 tw2 tw3
  omega

set_option maxHeartbeats 3500000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 144 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 146761425*((5^a*37^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (146761425*((5^a*37^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (146761425*((5^a*37^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 146761425*((5^a*37^b*61^c)*M) < 10^21 at total
  have hn : 146761425*M < 10^21 := (Nat.mul_le_mul_left 146761425
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*37^b*61^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 144 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 146761425 p0 := by
    rw [show 146761425 = 3^2*5^2*17^2*37^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 144 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 146761425 p1 := by
    rw [show 146761425 = 3^2*5^2*17^2*37^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 144 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 146761425 p2 := by
    rw [show 146761425 = 3^2*5^2*17^2*37^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 144 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 146761425 p3 := by
    rw [show 146761425 = 3^2*5^2*17^2*37^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 146761425 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 2985984*p3 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3)
  have mx : bounded 16080580 M := (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 16080580) a0) (bound_pwr P1 (by omega : p1 ≤ 16080580) a1)) (bound_pwr P2 (by omega : p2 ≤ 16080580) a2)) (bound_pwr P3 (by omega : p3 ≤ 16080580) a3))
  have mlow : 429981696 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*429981696 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*37^b*61^c ≤ 15846 := by unfold D at lt; omega
  have ha : a < 9 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h)
      (by positivity : 0 < 37^b)) (by positivity : 0 < 61^c)
    omega
  have hb : b < 4 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a)
      (Nat.pow_le_pow_right (by decide : 0 < 37) h)) (by positivity : 0 < 61^c)
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := Nat.mul_le_mul (by positivity : 0 < 5^a*37^b)
      (Nat.pow_le_pow_right (by decide : 0 < 61) h)
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
       ⟨(cp.of_dvd_left (by decide : 5 ∣ 146761425)).pow_left a,(cp.of_dvd_left (by decide : 37 ∣ 146761425)).pow_left b⟩,
       (cp.of_dvd_left (by decide : 61 ∣ 146761425)).pow_left c⟩⟩
  have rel : 146761425*((5^a*37^b*61^c)*M) = 16306825*((5^a*37^b*61^c)*M)*9 := by ring
  have cop : Nat.Coprime (16306825*((5^a*37^b*61^c)*M)) 9 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨by decide, ⟨⟨⟨(by decide : Nat.Coprime 5 9).pow_left _,
        (by decide : Nat.Coprime 37 9).pow_left _⟩,(by decide : Nat.Coprime 61 9).pow_left _⟩,
      (cp.of_dvd_left (by decide : 9 ∣ 146761425)).symm⟩⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5)
    (by decide : 5 ≤ 16080580) a) (bound_pwr (by decide : Nat.Prime 37) (by decide : 37 ≤ 16080580) b))
    (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 16080580) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 144 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have high2 : p1 ≤ 3617 := by
    by_contra! h
    have top : 144*3618*3618*3618 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 3618 ≤ p1^a1)) (by omega : 3618 ≤ p2^a2)) (by omega : 3618 ≤ p3^a3))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 146761425*(144*3618*3618*3618))) ((Nat.mul_le_mul_left 146761425 top).trans_lt hn)
  have gw : 144^2 ≤ Nat.gcd M wide := by
    have d : p0*p1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _
    have ap0 : p0 ∣ wide := widePrimes ⟨p0,by omega⟩ l0 P0
    have ap1 : p1 ∣ wide := widePrimes ⟨p1,by omega⟩ (by change 144 ≤ p1; omega) P1
    have cp0 := (Nat.coprime_primes P0 P1).mpr (by omega)
    have ap := cp0.mul_dvd_of_dvd_of_dvd ap0 ap1
    have mp : 0 < M := by unfold M; positivity
    exact (Nat.mul_le_mul l0 (by omega : 144 ≤ p1)).trans
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
  have bound : a0+a1+a2+a3 ≤ 5 := by
    by_contra! h
    have low : 144^6 ≤ 144^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 144^6 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 144 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 144 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 144 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 144 ≤ p3) a3))
    omega
  have divM : 8 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 146761425] at he
  change 2*(D a b c*M)+E = sig (D a b c*M) at he
  rw [sig_mul cross,sigD] at he
  have ev : 2 ∣ E := by
    have left : 2 ∣ 2*(D a b c*M) := dvd_mul_right _ _
    have sum2 : 2 ∣ 2*(D a b c*M)+E := by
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
  have dv : Nat.gcd (D a b c) (F a b c) ∣ 2 := by
    have left : Nat.gcd (D a b c) (F a b c) ∣ 2*(D a b c*M) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
    have all : Nat.gcd (D a b c) (F a b c) ∣ 2*(D a b c*M)+2 := by
      rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_iff_right left).mpr all
  have choice : choices a b c := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ lt dv
  clear dv
  rw [← mul_assoc] at total
  change D a b c*M < 10^21 at total
  unfold choices at choice
  rcases choice with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show D 0 0 0 = 146761425 by decide] at total he
    rw [show F 0 0 0 = 291486676 by decide] at he
    have sigma : 2*146761425*M+2 = 291486676*sig M := by rw [mul_assoc]; exact he
    have rem : M % 1165946704 = 178135391 := by
      have h : 146761425*M+1 ≡ 0 [MOD 1165946704] := by
        change (146761425*M+1)%1165946704 = 0%1165946704
        obtain ⟨k,hk⟩ := divM
        have e : 146761425*M+1 = 1165946704*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 146761425*178135391+1 ≡ 0 [MOD 1165946704] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1165946704 146761425 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have high : p0 ≤ 1616 := by
      clear rem
      by_contra! h
      have top : 1617^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1617 ≤ p0^a0) (by omega : 1617 ≤ p1^a1)) (by omega : 1617 ≤ p2^a2)) (by omega : 1617 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 146761425*1617^4)) ((Nat.mul_le_mul_left 146761425 top).trans_lt total)
    have g : 144 ≤ Nat.gcd M prim0 := by
      clear rem
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim0 := primes0 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 1165946704
    rw [rem] at v
    have inRange : M / 1165946704 < 23*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1165946704)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 146761425*(23*256*1165946704)))
    have check := checkedBlocks check0 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) sigma
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [show D 0 0 2 = 546099262425 by decide] at total he
    rw [show F 0 0 2 = 1084913408072 by decide] at he
    have sigma : 2*546099262425*M+2 = 1084913408072*sig M := by rw [mul_assoc]; exact he
    have rem : M % 4339653632288 = 3811236669623 := by
      have h : 546099262425*M+1 ≡ 0 [MOD 4339653632288] := by
        change (546099262425*M+1)%4339653632288 = 0%4339653632288
        obtain ⟨k,hk⟩ := divM
        have e : 546099262425*M+1 = 4339653632288*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 546099262425*3811236669623+1 ≡ 0 [MOD 4339653632288] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4339653632288 546099262425 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 3811236669623 ≤ M := rem ▸ Nat.mod_le M 4339653632288
    exact (not_lt_of_ge (by decide : 10^21 ≤ 546099262425*3811236669623)) ((Nat.mul_le_mul_left 546099262425 ge).trans_lt total)
  · rw [show D 2 0 0 = 3669035625 by decide] at total he
    rw [show F 2 0 0 = 7343583676 by decide] at he
    have sigma : 2*3669035625*M+2 = 7343583676*sig M := by rw [mul_assoc]; exact he
    have rem : M % 29374334704 = 3280802871 := by
      have h : 3669035625*M+1 ≡ 0 [MOD 29374334704] := by
        change (3669035625*M+1)%29374334704 = 0%29374334704
        obtain ⟨k,hk⟩ := divM
        have e : 3669035625*M+1 = 29374334704*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3669035625*3280802871+1 ≡ 0 [MOD 29374334704] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 29374334704 3669035625 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have high : p0 ≤ 723 := by
      clear rem
      by_contra! h
      have top : 724^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 724 ≤ p0^a0) (by omega : 724 ≤ p1^a1)) (by omega : 724 ≤ p2^a2)) (by omega : 724 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 3669035625*724^4)) ((Nat.mul_le_mul_left 3669035625 top).trans_lt total)
    have g : 144 ≤ Nat.gcd M prim2 := by
      clear rem
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim2 := primes2 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 29374334704
    rw [rem] at v
    have inRange : M / 29374334704 < 1*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 29374334704)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 3669035625*(1*256*29374334704)))
    have check := checkedBlocks check2 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) sigma
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [show D 4 0 0 = 91725890625 by decide] at total he
    rw [show F 4 0 0 = 183646008676 by decide] at he
    have sigma : 2*91725890625*M+2 = 183646008676*sig M := by rw [mul_assoc]; exact he
    have rem : M % 734584034704 = 493110047487 := by
      have h : 91725890625*M+1 ≡ 0 [MOD 734584034704] := by
        change (91725890625*M+1)%734584034704 = 0%734584034704
        obtain ⟨k,hk⟩ := divM
        have e : 91725890625*M+1 = 734584034704*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 91725890625*493110047487+1 ≡ 0 [MOD 734584034704] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 734584034704 91725890625 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 493110047487 ≤ M := rem ▸ Nat.mod_le M 734584034704
    exact (not_lt_of_ge (by decide : 10^21 ≤ 91725890625*493110047487)) ((Nat.mul_le_mul_left 91725890625 ge).trans_lt total)
  · rw [show D 6 0 0 = 2293147265625 by decide] at total he
    rw [show F 6 0 0 = 4591206633676 by decide] at he
    have sigma : 2*2293147265625*M+2 = 4591206633676*sig M := by rw [mul_assoc]; exact he
    have rem : M % 18364826534704 = 17579832574871 := by
      have h : 2293147265625*M+1 ≡ 0 [MOD 18364826534704] := by
        change (2293147265625*M+1)%18364826534704 = 0%18364826534704
        obtain ⟨k,hk⟩ := divM
        have e : 2293147265625*M+1 = 18364826534704*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 2293147265625*17579832574871+1 ≡ 0 [MOD 18364826534704] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 18364826534704 2293147265625 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 17579832574871 ≤ M := rem ▸ Nat.mod_le M 18364826534704
    exact (not_lt_of_ge (by decide : 10^21 ≤ 2293147265625*17579832574871)) ((Nat.mul_le_mul_left 2293147265625 ge).trans_lt total)
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H1_R1_H2_R1.H3 := by
  intro xs ys ht _
  obtain ⟨s0,ht,hl0⟩ := ht
  obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
  obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain ⟨⟨v4,e4⟩, _, ⟨_,rfl,h4,g4⟩, s5,rfl⟩ := List.forall₂_cons_left_iff.mp s4
  obtain rfl := List.forall₂_nil_left_iff.mp s5
  obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons,List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, _⟩
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  have eq2 : 2 = e2 := g2 rfl
  subst e2
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 146761425*((5^a*37^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  have high0 : 144 ≤ p0 := by
    have dvd : 146761425*p0*p1 ∣ 146761425*((5^a*37^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by
      rw [mul_assoc 146761425 p0 p1]
      exact Nat.mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _) _)
    have c0 : Nat.Coprime 146761425 p0 := by
      rw [show 146761425 = 3^2*5^2*17^2*37^1*61^1 by decide]
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 2,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 37) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P0).mpr (by omega)).pow_left 1⟩
    have hs : sig 146761425 = 291486676 := sigD 0 0 0
    have val := sig_def hw.1.pos P1.one_lt dvd hd
    rw [sig_mul c0,hs,sig_prime P0] at val
    omega
  exact solve (a:=a) (b:=b) (c:=c) high0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
