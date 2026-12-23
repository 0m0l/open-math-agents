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

private def rejectFactor (Y F B v p : ℕ) : Bool :=
  decide (1 < p ∧ (p < Y ∨ (v%(p*p) ≠ 0 ∧ (2*B*v+2)%(F*(p+1)) ≠ 0) ∨
    (v%(p*p)=0 ∧ v%(p*p*p) ≠ 0 ∧ (2*B*v+2)%(F*(1+p+p*p)) ≠ 0)))

private def tiny : ℕ := 40729680599249024150621323470
private def wide : ℕ := 105786317002238801616681293154320261108919672497577285019018026643001767153039532203295583644532291846294981161975947503993929223414644960642225225505472539956985700126727062222302145854346823430875648642405013890762946897192814993828654350866857689362433544872398417905203650915096556843238548682087420825917396989594917046377958980007274523179255716963511621777591157742763014564451960942702314452076503938850687213753587878102709686633792469735761538931986178396814392302331199995818298958896472799683305993495699565304690766259425989084648851837295599081192585177498359895277032578113240206089398011112363574509458097720539160240356766168634426478480103627428313461020845756762953261856558069173020045868552883115772636026912736182914249001278886029784081720671301742145115626103911267828500794992259148406020631255991020823810583829659259914830279879151724716475397069533258165109072657315354016650078977830774646388224815554445384050243467371587580377549666162199835541922073585008724363419160870912085826602889745904016858154761778603776262782178950249997435540451442070332710201476450116894104006319365833450548287985617613055803915768375666554782957441518861999711488714125075084728068501880067389076044313627546665649679073329722669570571295032620179752212256516604191501084992726815550943406347100931141478298666157096622988464901382622965367344732846296514708370482893331692032618740658716548293916989154988066618966190235238664809244358938715467496877731412991352170453289269609789138895093008937043144253061297628341025883319365806624576991360924811670334888989993021671044765691149528748408427961570108242802429247809936793202352569445866903933109901953533534937304259987610125263277684042510659902068060557281937501384971107952257106100635734862196794092533511790530737799233984777130530062615850359044037827164441050428608856167112853270731254986914492173338114297500184485257778031982858959377643391287067890437693863120730436820551630355887123308511210966025519820467158067623774261555707917447178707995341241480983133617092204628595202638304161440568830542463377686137475854312184488397574865752974219610097515482399290929633123439015063976772956871507159098025031535942830907740874690096851315184969030766982010456187717531629870921563022650642006700254185698923299912512681991802374462905563589323300657954993024039703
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

private def smallFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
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
    ∀ p : Fin 5547, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ wide := pa_sound (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cleanPrimes {M : ℕ} (rough : ∀ p : ℕ, p.Prime → p ∣ M → 75 ≤ p) :
    Nat.gcd M tiny = 1 := by
  have step (xs : List ℕ) (h : ∀ x ∈ xs, Nat.Prime x ∧ x < 75) :
      Nat.Coprime M xs.prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons,Nat.coprime_mul_iff_right]
      obtain ⟨hp,lt⟩ := h x (List.mem_cons_self ..)
      exact ⟨(hp.coprime_iff_not_dvd.mpr (fun dv => lt.not_ge (rough x hp dv))).symm,
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩
  exact step [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] (by decide +kernel)

private lemma shifted {Y F B A a step j off k : ℕ}
    (hb : blocks Y F B A (a+step*off) step k = true)
    (lo : off ≤ j) (hi : j < off+k*256) :
    probe Y F B A (a+step*j) = true := by
  have hh := checkedBlocks hb (j-off) (by omega)
  rwa [add_assoc,← mul_add,Nat.add_sub_of_le lo] at hh

private def prim0 : ℕ := 1169363533092685666493058223602175456969159455378456213523375640871842295855801240870770331751629944932009214558313460564353555779021802892856830890828649978151952302648513767974332741098383262199707571300964673202511465716186639077857261137944213770413564988968806605665786867519122425883002501121232558384985767138577484118370919194459999013343439732295305213658336254097832555544840811675326222105998201560670795300092405309853419888626722611324035371583132497925171620488862874079262328879681266786487337345512080460658154239144531097498050274954065119946480931512596758220298859414859599725629693845951976311436833809031038898746622120073054977202386071051149427574681452750669551102145253710810823969854238912578280095142233863506017488731528018780188173143561442653
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes0 :
    ∀ p : Fin 1893, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ prim0 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma seg0_0 : blocks 75 153498422 78199425 prim0 (275770399+920990532*0) 920990532 32 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg0_32 : blocks 75 153498422 78199425 prim0 (275770399+920990532*8192) 920990532 23 = true := by decide +kernel

private lemma check0 (k : ℕ) (hk : k < 55*256) : probe 75 153498422 78199425 prim0 (275770399+920990532*k) = true := by
  by_cases lt0 : k < 8192
  · exact shifted (off := 0) seg0_0 (by omega) (by omega)
  exact shifted (off := 8192) seg0_32 (by omega) (by omega)

private def prim8 : ℕ := 2932552284142857487128339720673076505617684799591740829605152602924590388123504787839670082353254579904624341444575165354193086964516493108725188155074945198959891604494027371139565064025838814779517118795256322656110839219241331656672473298550815653774184687522632812029978029919001004404839887101747140256331419289976017
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes8 :
    ∀ p : Fin 847, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ prim8 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma seg8_0 : blocks 75 3867169922 1954985625 prim8 (1090075207+7734339844*0) 7734339844 1 = true := by decide +kernel

private lemma check8 (k : ℕ) (hk : k < 1*256) : probe 75 3867169922 1954985625 prim8 (1090075207+7734339844*k) = true := by
  exact shifted (off := 0) seg8_0 (by omega) (by omega)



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

private def start : Finset ℕ := insert 81 (insert 75 (insert 73 (insert 69 (seed))))
private lemma initial : band start 23 := by
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=73) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  exact initialSeed

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 23, 25, 27, 45, 69, 73, 75, 81, 115, 135, 207, 219, 225, 345, 365, 405, 575, 621, 657, 675, 1035, 1095, 1679, 1725, 1825, 1863, 1971, 2025, 3105, 3285, 5037, 5175, 5475, 5913, 8395, 9315, 9855, 15111, 15525, 16425, 25185, 29565, 41975, 45333, 46575, 49275, 75555, 125925, 135999, 147825, 226665, 377775, 679995, 1133325]
set_option maxRecDepth 6000 in
private lemma verified : testChain 3399975 9 23 3261801 0 0 divisorsList := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]

private lemma localThree {p a : ℕ} (hp : p.Prime) (big : 3 < p)
    (h : ¬ 3 ∣ sig (p^a)) : p^a % 3 = 1 := by
  have n3 : ¬ 3 ∣ p := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp dv
    omega
  by_cases one : p % 3 = 1
  · rw [Nat.pow_mod,one,one_pow] <;> decide
  have two : p % 3 = 2 := by omega
  have pattern (t : ℕ) : (p^t % 3 = 1 ∧ geo p t % 3 = 1) ∨
      (p^t % 3 = 2 ∧ geo p t % 3 = 0) := by
    induction t with
    | zero => left; simp [geo]
    | succ t ih =>
      rw [geo,pow_succ,Nat.add_mod,Nat.mul_mod,two]
      rcases ih with ⟨e,v⟩|⟨e,v⟩
      · right; rw [e,v]; decide
      · left; rw [e,v]; decide
  rw [pp hp] at h
  exact (pattern a).resolve_right (fun t => h (Nat.dvd_of_mod_eq_zero t.2)) |>.1

private def D (a b c : ℕ) := 3399975*(5^a*23^b*73^c)
private def F (a b c : ℕ) := 121*geo 5 (2+a)*geo 23 (1+b)*geo 73 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^4*5^(2+a)*23^(1+b)*73^(1+c) by unfold D; rw [pow_add,pow_add,pow_add]; ring]
  have cp3 : Nat.Coprime (3^4*5^(2+a)*23^(1+b)) (73^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 73).pow_left _,(by decide : Nat.Coprime 5 73).pow_left _⟩,(by decide : Nat.Coprime 23 73).pow_left _⟩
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
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 73)]
  rfl

private def choices (a b c : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 5 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 3 ∧ c = 0) ∨ (a = 4 ∧ b = 1 ∧ c = 0) ∨ (a = 4 ∧ b = 3 ∧ c = 0) ∨ (a = 6 ∧ b = 1 ∧ c = 0) ∨ (a = 8 ∧ b = 1 ∧ c = 0)
private instance (a b c : ℕ) : Decidable (choices a b c) := by unfold choices; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable : ∀ a : Fin 11, ∀ b : Fin 6, ∀ c : Fin 4,
    D a b c*31640625 < 10^21 → Nat.gcd (D a b c) (F a b c) ∣ 22 → choices a b c := by
  decide +kernel

private lemma strong {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 75 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (bound : a0+a1+a2+a3 ≤ 6) :
    4 ∣ sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3) := by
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
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (one_dvd (sig (p2^a2)))) (one_dvd (sig (p3^a3))))
    by_cases h2 : a2 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (tw2 h2)) (one_dvd (sig (p3^a3))))
    by_cases h3 : a3 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (one_dvd (sig (p1^a1)))) (one_dvd (sig (p2^a2)))) (tw3 h3))
    clear tw0 tw1 tw2 tw3
    omega
  by_cases h1 : a1 = 1
  · by_cases h2 : a2 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (tw2 h2)) (one_dvd (sig (p3^a3))))
    by_cases h3 : a3 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (tw1 h1)) (one_dvd (sig (p2^a2)))) (tw3 h3))
    clear tw0 tw1 tw2 tw3
    omega
  by_cases h2 : a2 = 1
  · by_cases h3 : a3 = 1
    · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (one_dvd (sig (p0^a0))) (one_dvd (sig (p1^a1)))) (tw2 h2)) (tw3 h3))
    clear tw0 tw1 tw2 tw3
    omega
  clear tw0 tw1 tw2 tw3
  omega

private lemma positiveB {a b c : ℕ} (h : choices a b c) : b ≠ 0 := by
  unfold choices at h
  omega

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 75 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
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

set_option maxHeartbeats 6500000 in
private lemma solve {a b c : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 75 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 3399975*((5^a*23^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (3399975*((5^a*23^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (3399975*((5^a*23^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 3399975*((5^a*23^b*73^c)*M) < 10^21 at total
  have hn : 3399975*M < 10^21 := (Nat.mul_le_mul_left 3399975
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*23^b*73^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 75 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 3399975 p0 := by
    rw [show 3399975 = 3^4*5^2*23^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 75 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 3399975 p1 := by
    rw [show 3399975 = 3^4*5^2*23^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 75 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 3399975 p2 := by
    rw [show 3399975 = 3^4*5^2*23^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 75 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 3399975 p3 := by
    rw [show 3399975 = 3^4*5^2*23^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 3399975 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 421875*p3 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3)
  have max2 : p2 ≤ 362417 := by
    by_contra! h
    have top : 75*75*362418*362418 ≤ M := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 362418 ≤ p2^a2))
      (by omega : 362418 ≤ p3^a3)
    omega
  have mx : bounded 362417 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 362417) a0) (bound_pwr P1 (by omega : p1 ≤ 362417) a1)) (bound_pwr P2 (by omega : p2 ≤ 362417) a2))
  let U := (5^a*23^b*73^c)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*23^b*73^c)*M = U*p3^a3 := by unfold M U; simp only [mul_assoc]
  have last : bounded 362417 (p3^a3) ∨ 9*p3^a3+46 ≤ 3261801*U := by
    by_cases h : p3 ≤ 362417
    · exact Or.inl (bound_pwr P3 h a3)
    right
    have us : 421875 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*23^b*73^c))
    have top : 421875*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 31640625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*31640625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*23^b*73^c ≤ 9295638 := by unfold D at lt; omega
  have ha : a < 11 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h)
      (by positivity : 0 < 23^b)) (by positivity : 0 < 73^c)
    omega
  have hb : b < 6 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a)
      (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 73^c)
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := Nat.mul_le_mul (by positivity : 0 < 5^a*23^b)
      (Nat.pow_le_pow_right (by decide : 0 < 73) h)
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
       ⟨(cp.of_dvd_left (by decide : 5 ∣ 3399975)).pow_left a,(cp.of_dvd_left (by decide : 23 ∣ 3399975)).pow_left b⟩,
       (cp.of_dvd_left (by decide : 73 ∣ 3399975)).pow_left c⟩⟩
  have rel : 3399975*((5^a*23^b*73^c)*M) = (135999*(23^b*73^c)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (135999*(23^b*73^c)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 23 5).pow_left _,(by decide : Nat.Coprime 73 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 3399975)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5)
    (by decide : 5 ≤ 362417) a) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 362417) b))
    (bound_pwr (by decide : Nat.Prime 73) (by decide : 73 ≤ 362417) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 75 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 7 := by
    by_contra! h
    have low : 75^8 ≤ 75^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 75^8 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 75 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 75 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 75 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 75 ≤ p3) a3))
    omega
  have divM : 2 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (by omega : 2+a ≠ 0)) (powFive _) cut last mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 3399975] at he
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
  have divStrong : 4 ∣ sig M := by
    clear he dv
    have hb : b ≠ 0 := positiveB choice
    have d : 23 ≤ 5^a*23^b*73^c := by
      have v : 23 ≤ 23^b := Nat.le_self_pow hb _
      have m := Nat.le_mul_of_pos_left (23^b) (by positivity : 0 < 5^a)
      exact (v.trans m).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 73^c))
    have cap := (Nat.mul_le_mul_left 3399975 (Nat.mul_le_mul_right M d)).trans_lt total
    have ge : 79 ≤ p0 := by
      by_contra! h
      have small : ∀ p : Fin 79, 75 ≤ p.val → ¬ p.val.Prime := by decide +kernel
      exact small ⟨p0,h⟩ l0 P0
    have sum : a0+a1+a2+a3 ≤ 6 := by
      by_contra! h
      have low : 79^7 ≤ 79^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
      rw [pow_add,pow_add,pow_add] at low
      have lim : 79^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 79 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 79 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 79 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 79 ≤ p3) a3))
      omega
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact strong l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 sum
  have minB : 23 ≤ 5^a*23^b*73^c := by
    have hb1 : b ≠ 0 := positiveB choice
    have v : 23 ≤ 23^b := Nat.le_self_pow hb1 _
    have m := Nat.le_mul_of_pos_left (23^b) (by positivity : 0 < 5^a)
    exact (v.trans m).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 73^c))
  have capGlobal : 78199425*M < 10^21 := by
    have h := (Nat.mul_le_mul_left 3399975 (Nat.mul_le_mul_right M minB)).trans_lt total
    rw [← mul_assoc] at h
    exact h
  have high2 : p1 ≤ 5546 := by
    clear he dv
    by_contra! h
    have top : 75*5547*5547*5547 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 5547 ≤ p1^a1)) (by omega : 5547 ≤ p2^a2)) (by omega : 5547 ≤ p3^a3))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 78199425*(75*5547*5547*5547))) ((Nat.mul_le_mul_left 78199425 top).trans_lt capGlobal)
  have gw : 75^2 ≤ Nat.gcd M wide := by
    clear he dv
    have d : p0*p1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _
    have ap0 : p0 ∣ wide := widePrimes ⟨p0,by omega⟩ l0 P0
    have ap1 : p1 ∣ wide := widePrimes ⟨p1,by omega⟩ (by change 75 ≤ p1; omega) P1
    have cp0 := (Nat.coprime_primes P0 P1).mpr (by omega)
    have ap := cp0.mul_dvd_of_dvd_of_dvd ap0 ap1
    have mp : 0 < M := by unfold M; positivity
    exact (Nat.mul_le_mul l0 (by omega : 75 ≤ p1)).trans
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
  clear dv
  rw [← mul_assoc] at total
  change D a b c*M < 10^21 at total
  unfold choices at choice
  rcases choice with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show D 0 1 0 = 78199425 by decide] at total he
    rw [show F 0 1 0 = 153498422 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*78199425*M+2 = 153498422*sig M := by rw [mul_assoc]; exact he
      have initialRem : M % 306996844 = 275770399 := by
        have h : 78199425*M+1 ≡ 0 [MOD 306996844] := by
          change (78199425*M+1)%306996844 = 0%306996844
          obtain ⟨k,hk⟩ := divStrong
          have e : 78199425*M+1 = 306996844*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 78199425*275770399+1 ≡ 0 [MOD 306996844] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 306996844 78199425 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have clear3 : ¬ 3 ∣ sig M := by
        intro dv
        have v : 3 ∣ 2*78199425*M+2 := by rw [sigma]; exact dvd_mul_of_dvd_right dv _
        exact (by decide : ¬ 3 ∣ 2) ((Nat.dvd_add_iff_right
          (dvd_mul_of_dvd_left (by decide : 3 ∣ 2*78199425) M)).mpr v)
      have third : M % 3 = 1 := by
        clear he sigma initialRem
        unfold M at clear3 ⊢
        rw [sig_mul cross3,sig_mul cross2,sig_mul cross1] at clear3
        simp only [(by decide : Nat.Prime 3).dvd_mul,not_or] at clear3
        have e0 := localThree P0 (by clear * - l0 l1 l2 l3; omega) clear3.1.1.1
        have e1 := localThree P1 (by clear * - l0 l1 l2 l3; omega) clear3.1.1.2
        have e2 := localThree P2 (by clear * - l0 l1 l2 l3; omega) clear3.1.2
        have e3 := localThree P3 (by clear * - l0 l1 l2 l3; omega) clear3.2
        rw [Nat.mul_mod,Nat.mul_mod (p0^a0*p1^a1),Nat.mul_mod (p0^a0),e0,e1,e2,e3] <;> decide
      have rem : M % 920990532 = 275770399 := by
        have h : M ≡ 275770399 [MOD 3*306996844] := by
          apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 306996844)).mp
          constructor
          · exact third
          · exact initialRem
        exact h
      clear initialRem third clear3
      have high : p0 ≤ 1892 := by
        clear rem he sigma
        by_contra! h
        have top : 1893^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1893 ≤ p0^a0) (by omega : 1893 ≤ p1^a1)) (by omega : 1893 ≤ p2^a2)) (by omega : 1893 ≤ p3^a3))
        exact (not_lt_of_ge (by decide : 10^21 ≤ 78199425*1893^4)) ((Nat.mul_le_mul_left 78199425 top).trans_lt total)
      have g : 75 ≤ Nat.gcd M prim0 := by
        clear rem he sigma
        have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
        have ap : p0 ∣ prim0 := primes0 ⟨p0,by omega⟩ l0 P0
        have mp : 0 < M := by unfold M; positivity
        exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
      have v := Nat.mod_add_div M 920990532
      rw [rem] at v
      have inRange : M / 920990532 < 55*256 := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 920990532)).mpr
        exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 78199425*(55*256*920990532)))
      have check := check0 _ inRange
      rw [v] at check
      have a := safe rough g gw (cleanPrimes rough) sigma
      rw [a] at check
      exact Bool.false_ne_true check
    · have h : 11 ∣ 2*78199425*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 0 1 3 = 30420905715225 by decide] at total he
    rw [show F 0 1 3 = 59724703090283 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*30420905715225*M+2 = 59724703090283*sig M := by rw [mul_assoc]; exact he
      have rem : M % 119449406180566 = 67940204626103 := by
        have h : 30420905715225*M+1 ≡ 0 [MOD 119449406180566] := by
          change (30420905715225*M+1)%119449406180566 = 0%119449406180566
          obtain ⟨k,hk⟩ := divStrong
          have e : 30420905715225*M+1 = 119449406180566*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 30420905715225*67940204626103+1 ≡ 0 [MOD 119449406180566] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 119449406180566 30420905715225 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 67940204626103 ≤ M := rem ▸ Nat.mod_le M 119449406180566
      exact (not_lt_of_ge (by decide : 10^21 ≤ 30420905715225*67940204626103)) ((Nat.mul_le_mul_left 30420905715225 ge).trans_lt total)
    · have h : 11 ∣ 2*30420905715225*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 0 3 0 = 41367495825 by decide] at total he
    rw [show F 0 3 0 = 81207327014 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*41367495825*M+2 = 81207327014*sig M := by rw [mul_assoc]; exact he
      have rem : M % 162414654028 = 129063350595 := by
        have h : 41367495825*M+1 ≡ 0 [MOD 162414654028] := by
          change (41367495825*M+1)%162414654028 = 0%162414654028
          obtain ⟨k,hk⟩ := divStrong
          have e : 41367495825*M+1 = 162414654028*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 41367495825*129063350595+1 ≡ 0 [MOD 162414654028] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 162414654028 41367495825 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 129063350595 ≤ M := rem ▸ Nat.mod_le M 162414654028
      exact (not_lt_of_ge (by decide : 10^21 ≤ 41367495825*129063350595)) ((Nat.mul_le_mul_left 41367495825 ge).trans_lt total)
    · have h : 11 ∣ 2*41367495825*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 0 5 0 = 21883405291425 by decide] at total he
    rw [show F 0 5 0 = 42958682652182 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*21883405291425*M+2 = 42958682652182*sig M := by rw [mul_assoc]; exact he
      have rem : M % 85917365304364 = 74620392011927 := by
        have h : 21883405291425*M+1 ≡ 0 [MOD 85917365304364] := by
          change (21883405291425*M+1)%85917365304364 = 0%85917365304364
          obtain ⟨k,hk⟩ := divStrong
          have e : 21883405291425*M+1 = 85917365304364*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 21883405291425*74620392011927+1 ≡ 0 [MOD 85917365304364] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 85917365304364 21883405291425 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 74620392011927 ≤ M := rem ▸ Nat.mod_le M 85917365304364
      exact (not_lt_of_ge (by decide : 10^21 ≤ 21883405291425*74620392011927)) ((Nat.mul_le_mul_left 21883405291425 ge).trans_lt total)
    · have h : 11 ∣ 2*21883405291425*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 2 1 0 = 1954985625 by decide] at total he
    rw [show F 2 1 0 = 3867169922 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*1954985625*M+2 = 3867169922*sig M := by rw [mul_assoc]; exact he
      have rem : M % 7734339844 = 1090075207 := by
        have h : 1954985625*M+1 ≡ 0 [MOD 7734339844] := by
          change (1954985625*M+1)%7734339844 = 0%7734339844
          obtain ⟨k,hk⟩ := divStrong
          have e : 1954985625*M+1 = 7734339844*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 1954985625*1090075207+1 ≡ 0 [MOD 7734339844] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7734339844 1954985625 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have high : p0 ≤ 846 := by
        clear rem he sigma
        by_contra! h
        have top : 847^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 847 ≤ p0^a0) (by omega : 847 ≤ p1^a1)) (by omega : 847 ≤ p2^a2)) (by omega : 847 ≤ p3^a3))
        exact (not_lt_of_ge (by decide : 10^21 ≤ 1954985625*847^4)) ((Nat.mul_le_mul_left 1954985625 top).trans_lt total)
      have g : 75 ≤ Nat.gcd M prim8 := by
        clear rem he sigma
        have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
        have ap : p0 ∣ prim8 := primes8 ⟨p0,by omega⟩ l0 P0
        have mp : 0 < M := by unfold M; positivity
        exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
      have v := Nat.mod_add_div M 7734339844
      rw [rem] at v
      have inRange : M / 7734339844 < 1*256 := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 7734339844)).mpr
        exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 1954985625*(1*256*7734339844)))
      have check := check8 _ inRange
      rw [v] at check
      have a := safe rough g gw (cleanPrimes rough) sigma
      rw [a] at check
      exact Bool.false_ne_true check
    · have h : 11 ∣ 2*1954985625*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 2 3 0 = 1034187395625 by decide] at total he
    rw [show F 2 3 0 = 2045900722514 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*1034187395625*M+2 = 2045900722514*sig M := by rw [mul_assoc]; exact he
      have rem : M % 4091801445028 = 2223432357103 := by
        have h : 1034187395625*M+1 ≡ 0 [MOD 4091801445028] := by
          change (1034187395625*M+1)%4091801445028 = 0%4091801445028
          obtain ⟨k,hk⟩ := divStrong
          have e : 1034187395625*M+1 = 4091801445028*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 1034187395625*2223432357103+1 ≡ 0 [MOD 4091801445028] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4091801445028 1034187395625 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 2223432357103 ≤ M := rem ▸ Nat.mod_le M 4091801445028
      exact (not_lt_of_ge (by decide : 10^21 ≤ 1034187395625*2223432357103)) ((Nat.mul_le_mul_left 1034187395625 ge).trans_lt total)
    · have h : 11 ∣ 2*1034187395625*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 4 1 0 = 48874640625 by decide] at total he
    rw [show F 4 1 0 = 96708957422 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*48874640625*M+2 = 96708957422*sig M := by rw [mul_assoc]; exact he
      have rem : M % 193417914844 = 106673311991 := by
        have h : 48874640625*M+1 ≡ 0 [MOD 193417914844] := by
          change (48874640625*M+1)%193417914844 = 0%193417914844
          obtain ⟨k,hk⟩ := divStrong
          have e : 48874640625*M+1 = 193417914844*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 48874640625*106673311991+1 ≡ 0 [MOD 193417914844] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 193417914844 48874640625 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 106673311991 ≤ M := rem ▸ Nat.mod_le M 193417914844
      exact (not_lt_of_ge (by decide : 10^21 ≤ 48874640625*106673311991)) ((Nat.mul_le_mul_left 48874640625 ge).trans_lt total)
    · have h : 11 ∣ 2*48874640625*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 4 3 0 = 25854684890625 by decide] at total he
    rw [show F 4 3 0 = 51163235610014 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*25854684890625*M+2 = 51163235610014*sig M := by rw [mul_assoc]; exact he
      have rem : M % 102326471220028 = 54989072134363 := by
        have h : 25854684890625*M+1 ≡ 0 [MOD 102326471220028] := by
          change (25854684890625*M+1)%102326471220028 = 0%102326471220028
          obtain ⟨k,hk⟩ := divStrong
          have e : 25854684890625*M+1 = 102326471220028*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 25854684890625*54989072134363+1 ≡ 0 [MOD 102326471220028] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 102326471220028 25854684890625 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 54989072134363 ≤ M := rem ▸ Nat.mod_le M 102326471220028
      exact (not_lt_of_ge (by decide : 10^21 ≤ 25854684890625*54989072134363)) ((Nat.mul_le_mul_left 25854684890625 ge).trans_lt total)
    · have h : 11 ∣ 2*25854684890625*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 6 1 0 = 1221866015625 by decide] at total he
    rw [show F 6 1 0 = 2417753644922 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*1221866015625*M+2 = 2417753644922*sig M := by rw [mul_assoc]; exact he
      have rem : M % 4835507289844 = 1873359184867 := by
        have h : 1221866015625*M+1 ≡ 0 [MOD 4835507289844] := by
          change (1221866015625*M+1)%4835507289844 = 0%4835507289844
          obtain ⟨k,hk⟩ := divStrong
          have e : 1221866015625*M+1 = 4835507289844*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 1221866015625*1873359184867+1 ≡ 0 [MOD 4835507289844] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4835507289844 1221866015625 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 1873359184867 ≤ M := rem ▸ Nat.mod_le M 4835507289844
      exact (not_lt_of_ge (by decide : 10^21 ≤ 1221866015625*1873359184867)) ((Nat.mul_le_mul_left 1221866015625 ge).trans_lt total)
    · have h : 11 ∣ 2*1221866015625*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 8 1 0 = 30546650390625 by decide] at total he
    rw [show F 8 1 0 = 60443870832422 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*30546650390625*M+2 = 60443870832422*sig M := by rw [mul_assoc]; exact he
      have rem : M % 120887741664844 = 71840969426587 := by
        have h : 30546650390625*M+1 ≡ 0 [MOD 120887741664844] := by
          change (30546650390625*M+1)%120887741664844 = 0%120887741664844
          obtain ⟨k,hk⟩ := divStrong
          have e : 30546650390625*M+1 = 120887741664844*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 30546650390625*71840969426587+1 ≡ 0 [MOD 120887741664844] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 120887741664844 30546650390625 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 71840969426587 ≤ M := rem ▸ Nat.mod_le M 120887741664844
      exact (not_lt_of_ge (by decide : 10^21 ≤ 30546650390625*71840969426587)) ((Nat.mul_le_mul_left 30546650390625 ge).trans_lt total)
    · have h : 11 ∣ 2*30546650390625*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have en : n = 3399975*((5^a*23^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
