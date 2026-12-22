import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-
Formal verification by Astra 6.3 Medium. Fang proved the odd weird bound
(arXiv:2207.12906). The divisor sums cover a band beginning at 7.
The exceptional excesses force congruences for the product of the four
remaining prime powers. We use the divisibility of the local divisor sums
and the global size bound to eliminate those congruences.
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
    (rel : B*M = A*27) (cop : A.Coprime 27)
    (eq : M=U*P) (last : bounded W P ∨ K*P+2*L ≤ S*U)
    (mx : bounded W U) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (base : 143 ≤ wt b) (wi : K+2*L ≤ wt b)
    (cap : 26*B+27*L ≤ 27*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*27+E = sig (A*27) → hits b E)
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
  have he : 2*A*27+E = sig (A*27) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 27 = 40 by decide] at val
  have defA := sig_def np (by decide : 1 < 27) (show A*27 ∣ B*M by rw [rel]) defi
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

private def rejectFactor (E Y F B v p : ℕ) : Bool :=
  decide (1 < p ∧ (p < Y ∨ (v%(p*p) ≠ 0 ∧ (2*B*v+E)%(F*(p+1)) ≠ 0) ∨
    (v%(p*p)=0 ∧ v%(p*p*p) ≠ 0 ∧ (2*B*v+E)%(F*(1+p+p*p)) ≠ 0)))

private def tiny : ℕ := 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190
private def wide : ℕ := 66501928425240625892990035582533943578561874150400554184179449761104906013048009229538191473373721727716845549280928316701968570457645891885222503710169981686246680924555966068892153777705595455180480539115696520931592949288000576255786601508988483696161378953557855706530953152680373405179919316175023192539069449049378398723795754143390309973191999602083077099321639433075874685849364963410860167452082023587918787372604431979308128318392244512880965349005927228230907337041881980193268528717297924025719929135462913569542716824934783041758327376525825471582983027011350301540485973335945314494461517022546107779742472916223752966851378023660413166865883481691585308696385181695268977371910477712813027925302664177959654576090280925760429016390974101985517819144032118222155458042626981675182568185232384978191186875007701761624210345541294574795015884798219560042514708654316351221118353357946858413237281474714679408758506524697016360994345345370542166978593868083303422114674506695132678477655524589176659036299197363172296425146630929036190166503567386098028894174412316466963970560906400565591620147779450219897391921807817346084953347947091255024586722188982540826078137950769859776417137604574339641150468445952777108309263880283968662975996526775326726152230699565576293842630262307763152571025757610869875649575419996725707876989678995107962431265490954819176482234622168188376450409136834665235846165938948519760265413443981671288525459123573794064278927520175791087307820759457503540675342817625757880066789083583981574765562821295528756919600270473807816839338459198515863564508941870655347619641689220091831759727450559442677200440348296088150653152609860315564939293976645879032268426928653849790094680502499306851994732143367571034591574134444291199670481754983082012547722992500038327288572037554371245141742416978001542622012078080152352358664341630410820946379361276831891315630518803557270868175234630961996196466171762530295586656949939211089834056887160272603520452571303003422530150634262168643057331005023233964158459448776035100197577188475998721847040802725731777597333596660911
private def probe (E Y F B A v : ℕ) : Bool :=
  let d := (Nat.gcd v A).minFac
  let e := (Nat.gcd (v/d) wide).minFac
  decide (Nat.gcd v tiny ≠ 1) || decide (Nat.gcd v A < Y) ||
    decide (Nat.gcd v wide < Y^2) || rejectFactor E Y F B v d || rejectFactor E Y F B v e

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
    (g : Y ≤ Nat.gcd M A) (gw : Y^2 ≤ Nat.gcd M wide) (clean : Nat.gcd M tiny = 1) (sigma : 2*B*M+E = F*sig M) :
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
  have e := passes (Nat.gcd (M/(Nat.gcd M A).minFac) wide)
    (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left M A))))
  simp [probe,clean,d,e,not_lt.mpr g,not_lt.mpr gw]

private def blocks (E Y F B A a step : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => scan E Y F B A a step (n*256) 256 && blocks E Y F B A a step n

private lemma checkedBlocks {E Y F B A a step n : ℕ}
    (h : blocks E Y F B A a step n = true) (j : ℕ) (hj : j < n*256) :
    probe E Y F B A (a+step*j) = true := by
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
    ∀ p : Fin 5150, 231 ≤ p.val → Nat.Prime p.val → p.val ∣ wide := pa_sound (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cleanPrimes {M : ℕ} (rough : ∀ p : ℕ, p.Prime → p ∣ M → 231 ≤ p) :
    Nat.gcd M tiny = 1 := by
  have step (xs : List ℕ) (h : ∀ x ∈ xs, Nat.Prime x ∧ x < 231) :
      Nat.Coprime M xs.prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons,Nat.coprime_mul_iff_right]
      obtain ⟨hp,lt⟩ := h x (List.mem_cons_self ..)
      exact ⟨(hp.coprime_iff_not_dvd.mpr (fun dv => lt.not_ge (rough x hp dv))).symm,
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩
  exact step [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] (by decide +kernel)

private lemma shifted {E Y F B A a step j off k : ℕ}
    (hb : blocks E Y F B A (a+step*off) step k = true)
    (lo : off ≤ j) (hi : j < off+k*256) :
    probe E Y F B A (a+step*j) = true := by
  have hh := checkedBlocks hb (j-off) (by omega)
  rwa [add_assoc,← mul_add,Nat.add_sub_of_le lo] at hh


private def prim0 : ℕ := 449007081623355869154726807270716684318293919549961094053550710589368548258122522193413192505736141801112906218000522412127798802996834495832100868540586393301881668370004930850077126311260146794297541525675760080528207449215055178097050396909482007399034103814073205997155580952490901047507454957331238302701328156853670333055052148252997186183226486043968779016808442888912079301231184236353078369393592671589972951936022334798903251952575836795150917990999
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes0 :
    ∀ p : Fin 1303, 231 ≤ p.val → Nat.Prime p.val → p.val ∣ prim0 := pa_sound (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg0_0 : blocks 6 231 693350400 348912333 prim0 (161217009+924467200*0) 924467200 13 = true := by decide +kernel

private lemma check0 (k : ℕ) (hk : k < 13*256) : probe 6 231 693350400 348912333 prim0 (161217009+924467200*k) = true := by
  exact shifted (off := 0) seg0_0 (by omega) (by omega)

private def prim2 : ℕ := 723475103194529269539954505652637116082277098708095104380769719409208359920115695138619844817726124448565967038341965395754640042581908776601823916518316305631560077458577089076878513988860650457921951273
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes2 :
    ∀ p : Fin 716, 231 ≤ p.val → Nat.Prime p.val → p.val ∣ prim2 := pa_sound (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg2_0 : blocks 2 231 7627328000 3838035663 prim2 (12137656273+30509312000*0) 30509312000 1 = true := by decide +kernel

private lemma check2 (k : ℕ) (hk : k < 1*256) : probe 2 231 7627328000 3838035663 prim2 (12137656273+30509312000*k) = true := by
  exact shifted (off := 0) seg2_0 (by omega) (by omega)

private def prim3 : ℕ := 723475103194529269539954505652637116082277098708095104380769719409208359920115695138619844817726124448565967038341965395754640042581908776601823916518316305631560077458577089076878513988860650457921951273
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes3 :
    ∀ p : Fin 716, 231 ≤ p.val → Nat.Prime p.val → p.val ∣ prim3 := pa_sound (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg3_0 : blocks 6 231 7627328000 3838035663 prim3 (5903656819+30509312000*0) 30509312000 1 = true := by decide +kernel

private lemma check3 (k : ℕ) (hk : k < 1*256) : probe 6 231 7627328000 3838035663 prim3 (5903656819+30509312000*k) = true := by
  exact shifted (off := 0) seg3_0 (by omega) (by omega)
private def start : Finset ℕ := {1,3,7,9,11,19,21,27,33,57}
set_option maxHeartbeats 2000000 in
private lemma initial : band start 7 := by
  intro i lo hi
  change i+7 ≤ 188 at hi
  have top : i ≤ 181 := by omega
  interval_cases i
  · exact ⟨{7},by decide,by decide⟩
  · exact ⟨{1,7},by decide,by decide⟩
  · exact ⟨{9},by decide,by decide⟩
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{11},by decide,by decide⟩
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{1,3,9},by decide,by decide⟩
  · exact ⟨{3,11},by decide,by decide⟩
  · exact ⟨{1,3,11},by decide,by decide⟩
  · exact ⟨{7,9},by decide,by decide⟩
  · exact ⟨{1,7,9},by decide,by decide⟩
  · exact ⟨{7,11},by decide,by decide⟩
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{9,11},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{3,19},by decide,by decide⟩
  · exact ⟨{3,9,11},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{1,3,21},by decide,by decide⟩
  · exact ⟨{7,19},by decide,by decide⟩
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{9,19},by decide,by decide⟩
  · exact ⟨{3,7,19},by decide,by decide⟩
  · exact ⟨{11,19},by decide,by decide⟩
  · exact ⟨{3,9,19},by decide,by decide⟩
  · exact ⟨{11,21},by decide,by decide⟩
  · exact ⟨{33},by decide,by decide⟩
  · exact ⟨{7,27},by decide,by decide⟩
  · exact ⟨{7,9,19},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{7,11,19},by decide,by decide⟩
  · exact ⟨{11,27},by decide,by decide⟩
  · exact ⟨{9,11,19},by decide,by decide⟩
  · exact ⟨{19,21},by decide,by decide⟩
  · exact ⟨{9,11,21},by decide,by decide⟩
  · exact ⟨{9,33},by decide,by decide⟩
  · exact ⟨{3,19,21},by decide,by decide⟩
  · exact ⟨{11,33},by decide,by decide⟩
  · exact ⟨{7,11,27},by decide,by decide⟩
  · exact ⟨{19,27},by decide,by decide⟩
  · exact ⟨{7,19,21},by decide,by decide⟩
  · exact ⟨{21,27},by decide,by decide⟩
  · exact ⟨{9,19,21},by decide,by decide⟩
  · exact ⟨{3,7,19,21},by decide,by decide⟩
  · exact ⟨{11,19,21},by decide,by decide⟩
  · exact ⟨{19,33},by decide,by decide⟩
  · exact ⟨{7,19,27},by decide,by decide⟩
  · exact ⟨{21,33},by decide,by decide⟩
  · exact ⟨{9,19,27},by decide,by decide⟩
  · exact ⟨{7,9,19,21},by decide,by decide⟩
  · exact ⟨{57},by decide,by decide⟩
  · exact ⟨{1,57},by decide,by decide⟩
  · exact ⟨{11,21,27},by decide,by decide⟩
  · exact ⟨{27,33},by decide,by decide⟩
  · exact ⟨{9,19,33},by decide,by decide⟩
  · exact ⟨{7,9,19,27},by decide,by decide⟩
  · exact ⟨{11,19,33},by decide,by decide⟩
  · exact ⟨{7,57},by decide,by decide⟩
  · exact ⟨{11,21,33},by decide,by decide⟩
  · exact ⟨{9,57},by decide,by decide⟩
  · exact ⟨{19,21,27},by decide,by decide⟩
  · exact ⟨{11,57},by decide,by decide⟩
  · exact ⟨{9,27,33},by decide,by decide⟩
  · exact ⟨{3,19,21,27},by decide,by decide⟩
  · exact ⟨{11,27,33},by decide,by decide⟩
  · exact ⟨{9,11,19,33},by decide,by decide⟩
  · exact ⟨{19,21,33},by decide,by decide⟩
  · exact ⟨{7,19,21,27},by decide,by decide⟩
  · exact ⟨{7,11,57},by decide,by decide⟩
  · exact ⟨{19,57},by decide,by decide⟩
  · exact ⟨{9,11,57},by decide,by decide⟩
  · exact ⟨{21,57},by decide,by decide⟩
  · exact ⟨{19,27,33},by decide,by decide⟩
  · exact ⟨{7,19,21,33},by decide,by decide⟩
  · exact ⟨{21,27,33},by decide,by decide⟩
  · exact ⟨{9,19,21,33},by decide,by decide⟩
  · exact ⟨{7,19,57},by decide,by decide⟩
  · exact ⟨{27,57},by decide,by decide⟩
  · exact ⟨{9,19,57},by decide,by decide⟩
  · exact ⟨{7,19,27,33},by decide,by decide⟩
  · exact ⟨{11,19,57},by decide,by decide⟩
  · exact ⟨{9,19,27,33},by decide,by decide⟩
  · exact ⟨{11,21,57},by decide,by decide⟩
  · exact ⟨{33,57},by decide,by decide⟩
  · exact ⟨{7,27,57},by decide,by decide⟩
  · exact ⟨{11,21,27,33},by decide,by decide⟩
  · exact ⟨{9,27,57},by decide,by decide⟩
  · exact ⟨{7,11,19,57},by decide,by decide⟩
  · exact ⟨{11,27,57},by decide,by decide⟩
  · exact ⟨{9,11,19,57},by decide,by decide⟩
  · exact ⟨{19,21,57},by decide,by decide⟩
  · exact ⟨{9,11,21,57},by decide,by decide⟩
  · exact ⟨{9,33,57},by decide,by decide⟩
  · exact ⟨{19,21,27,33},by decide,by decide⟩
  · exact ⟨{11,33,57},by decide,by decide⟩
  · exact ⟨{7,11,27,57},by decide,by decide⟩
  · exact ⟨{19,27,57},by decide,by decide⟩
  · exact ⟨{7,19,21,57},by decide,by decide⟩
  · exact ⟨{21,27,57},by decide,by decide⟩
  · exact ⟨{9,19,21,57},by decide,by decide⟩
  · exact ⟨{7,19,21,27,33},by decide,by decide⟩
  · exact ⟨{11,19,21,57},by decide,by decide⟩
  · exact ⟨{19,33,57},by decide,by decide⟩
  · exact ⟨{7,19,27,57},by decide,by decide⟩
  · exact ⟨{21,33,57},by decide,by decide⟩
  · exact ⟨{9,19,27,57},by decide,by decide⟩
  · exact ⟨{7,9,19,21,57},by decide,by decide⟩
  · exact ⟨{11,19,27,57},by decide,by decide⟩
  · exact ⟨{7,11,19,21,57},by decide,by decide⟩
  · exact ⟨{11,21,27,57},by decide,by decide⟩
  · exact ⟨{27,33,57},by decide,by decide⟩
  · exact ⟨{9,19,33,57},by decide,by decide⟩
  · exact ⟨{7,9,19,27,57},by decide,by decide⟩
  · exact ⟨{11,19,33,57},by decide,by decide⟩
  · exact ⟨{7,11,19,27,57},by decide,by decide⟩
  · exact ⟨{11,21,33,57},by decide,by decide⟩
  · exact ⟨{9,11,19,27,57},by decide,by decide⟩
  · exact ⟨{19,21,27,57},by decide,by decide⟩
  · exact ⟨{9,11,21,27,57},by decide,by decide⟩
  · exact ⟨{9,27,33,57},by decide,by decide⟩
  · exact ⟨{3,19,21,27,57},by decide,by decide⟩
  · exact ⟨{11,27,33,57},by decide,by decide⟩
  · exact ⟨{9,11,19,33,57},by decide,by decide⟩
  · exact ⟨{19,21,33,57},by decide,by decide⟩
  · exact ⟨{7,19,21,27,57},by decide,by decide⟩
  · exact ⟨{7,9,11,21,27,57},by decide,by decide⟩
  · exact ⟨{9,19,21,27,57},by decide,by decide⟩
  · exact ⟨{3,7,19,21,27,57},by decide,by decide⟩
  · exact ⟨{11,19,21,27,57},by decide,by decide⟩
  · exact ⟨{19,27,33,57},by decide,by decide⟩
  · exact ⟨{7,19,21,33,57},by decide,by decide⟩
  · exact ⟨{21,27,33,57},by decide,by decide⟩
  · exact ⟨{9,19,21,33,57},by decide,by decide⟩
  · exact ⟨{7,9,19,21,27,57},by decide,by decide⟩
  · exact ⟨{11,19,21,33,57},by decide,by decide⟩
  · exact ⟨{7,11,19,21,27,57},by decide,by decide⟩
  · exact ⟨{7,19,27,33,57},by decide,by decide⟩
  · exact ⟨{9,11,19,21,27,57},by decide,by decide⟩
  · exact ⟨{9,19,27,33,57},by decide,by decide⟩
  · exact ⟨{7,9,19,21,33,57},by decide,by decide⟩
  · exact ⟨{11,19,27,33,57},by decide,by decide⟩
  · exact ⟨{7,11,19,21,33,57},by decide,by decide⟩
  · exact ⟨{11,21,27,33,57},by decide,by decide⟩
  · exact ⟨{9,11,19,21,33,57},by decide,by decide⟩
  · exact ⟨{7,9,11,19,21,27,57},by decide,by decide⟩
  · exact ⟨{7,9,19,27,33,57},by decide,by decide⟩
  · exact ⟨{3,9,11,19,21,33,57},by decide,by decide⟩
  · exact ⟨{7,11,19,27,33,57},by decide,by decide⟩
  · exact ⟨{3,7,9,19,27,33,57},by decide,by decide⟩
  · exact ⟨{9,11,19,27,33,57},by decide,by decide⟩
  · exact ⟨{19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{9,11,21,27,33,57},by decide,by decide⟩
  · exact ⟨{3,9,11,19,27,33,57},by decide,by decide⟩
  · exact ⟨{3,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{3,9,11,21,27,33,57},by decide,by decide⟩
  · exact ⟨{1,3,9,11,21,27,33,57},by decide,by decide⟩
  · exact ⟨{7,9,11,19,27,33,57},by decide,by decide⟩
  · exact ⟨{7,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{7,9,11,21,27,33,57},by decide,by decide⟩
  · exact ⟨{9,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{3,7,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{11,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{3,9,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{1,3,9,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{3,11,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{1,3,11,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{7,9,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{1,7,9,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{7,11,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{3,7,9,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{9,11,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{3,7,11,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{1,3,7,11,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{3,9,11,19,21,27,33,57},by decide,by decide⟩
  · exact ⟨{1,3,9,11,19,21,27,33,57},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 7, 9, 11, 19, 21, 27, 33, 57, 63, 73, 77, 99, 121, 133, 171, 189, 209, 219, 231, 297, 363, 399, 511, 513, 627, 657, 693, 803, 847, 1089, 1197, 1387, 1463, 1533, 1881, 1971, 2079, 2299, 2409, 2541, 3267, 3591, 4161, 4389, 4599, 5621, 5643, 6897, 7227, 7623, 8833, 9709, 12483, 13167, 13797, 15257, 16093, 16863, 20691, 21681, 22869, 26499, 29127, 37449, 39501, 45771, 48279, 50589, 61831, 62073, 79497, 87381, 106799, 137313, 144837, 151767, 167827, 185493, 238491, 262143, 320397, 411939, 434511, 503481, 556479, 961191, 1174789, 1510443, 1669437, 2883573, 3524367, 4531329, 10573101]
set_option maxRecDepth 6000 in
private lemma verified : testChain 31719303 38 7 31269497 0 0 divisorsList := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (a b c : ℕ) := 31719303*(11^a*19^b*73^c)
private def F (a b c : ℕ) := 40*8*geo 11 (2+a)*geo 19 (1+b)*geo 73 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^3*7^1*11^(2+a)*19^(1+b)*73^(1+c) by unfold D; rw [pow_add,pow_add,pow_add]; ring]
  have cp4 : Nat.Coprime (3^3*7^1*11^(2+a)*19^(1+b)) (73^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 73).pow_left _,(by decide : Nat.Coprime 7 73).pow_left _⟩,(by decide : Nat.Coprime 11 73).pow_left _⟩,(by decide : Nat.Coprime 19 73).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^3*7^1*11^(2+a)) (19^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 19).pow_left _,(by decide : Nat.Coprime 7 19).pow_left _⟩,(by decide : Nat.Coprime 11 19).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^3*7^1) (11^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 11).pow_left _,(by decide : Nat.Coprime 7 11).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^3) (7^1) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 11), pp (by decide : Nat.Prime 19), pp (by decide : Nat.Prime 73)]
  rfl

private def choices (a b c E : ℕ) : Prop := (a = 1 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ E = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ E = 6) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ E = 6) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ E = 6)
private instance (a b c E : ℕ) : Decidable (choices a b c E) := by unfold choices; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable : ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 3, ∀ E : Fin 7,
    (E.val = 2 ∨ E.val = 6) → D a b c*2847396321 < 10^21 →
    Nat.gcd (2*D a b c) (F a b c) ∣ E.val → choices a b c E := by
  decide +kernel

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 231 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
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
    (l0 : 231 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 31719303*((11^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (31719303*((11^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (31719303*((11^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 31719303*((11^a*19^b*73^c)*M) < 10^21 at total
  have hn : 31719303*M < 10^21 := (Nat.mul_le_mul_left 31719303
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 11^a*19^b*73^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 231 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 31719303 p0 := by
    rw [show 31719303 = 3^3*7^1*11^2*19^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 231 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 31719303 p1 := by
    rw [show 31719303 = 3^3*7^1*11^2*19^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 231 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 31719303 p2 := by
    rw [show 31719303 = 3^3*7^1*11^2*19^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 231 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 31719303 p3 := by
    rw [show 31719303 = 3^3*7^1*11^2*19^1*73^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 3,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 11) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 73) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 31719303 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have mlow : 2847396321 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*2847396321 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 11^a*19^b*73^c ≤ 11072 := by unfold D at lt; omega
  have ha : a < 4 := by
    by_contra! hh
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 11) hh) (by positivity : 0 < 19^b)) (by positivity : 0 < 73^c))
    omega
  have hb : b < 4 := by
    by_contra! hh
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 11^a) (Nat.pow_le_pow_right (by decide : 0 < 19) hh)) (by positivity : 0 < 73^c))
    omega
  have hc : c < 3 := by
    by_contra! hh
    have t := (Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 11^a) (by positivity : 0 < 19^b)) (Nat.pow_le_pow_right (by decide : 0 < 73) hh))
    omega
  have max2 : p2 ≤ 822881 := by
    by_contra! h
    have top : 53361*822882*822882 ≤ M := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 822882 ≤ p2^a2))
      (by omega : 822882 ≤ p3^a3)
    omega
  have mx : bounded 822881 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 822881) a0) (bound_pwr P1 (by omega : p1 ≤ 822881) a1)) (bound_pwr P2 (by omega : p2 ≤ 822881) a2))
  let U := (11^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2)
  have cut : (11^a*19^b*73^c)*M = U*p3^a3 := by unfold M U; simp only [mul_assoc]
  have last : bounded 822881 (p3^a3) ∨ 38*p3^a3+14 ≤ 31269497*U := by
    right
    have us : 12326391 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 11^a*19^b*73^c))
    have top : 12326391*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨(cp.of_dvd_left (by decide : 11 ∣ 31719303)).pow_left a,(cp.of_dvd_left (by decide : 19 ∣ 31719303)).pow_left b⟩,
      (cp.of_dvd_left (by decide : 73 ∣ 31719303)).pow_left c⟩⟩
  have rel : 31719303*((11^a*19^b*73^c)*M) = 1174789*((11^a*19^b*73^c)*M)*27 := by ring
  have cop : Nat.Coprime (1174789*((11^a*19^b*73^c)*M)) 27 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨by decide,⟨⟨⟨(by decide : Nat.Coprime 11 27).pow_left _,(by decide : Nat.Coprime 19 27).pow_left _⟩,
      (by decide : Nat.Coprime 73 27).pow_left _⟩,(cp.of_dvd_left (by decide : 27 ∣ 31719303)).symm⟩⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 11) (by decide : 11 ≤ 822881) a) (bound_pwr (by decide : Nat.Prime 19) (by decide : 19 ≤ 822881) b)) (bound_pwr (by decide : Nat.Prime 73) (by decide : 73 ≤ 822881) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 231 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have high2 : p1 ≤ 5149 := by
    by_contra! h
    have top : 231*5150*5150*5150 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 5150 ≤ p1^a1)) (by omega : 5150 ≤ p2^a2)) (by omega : 5150 ≤ p3^a3))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 31719303*(231*5150*5150*5150))) ((Nat.mul_le_mul_left 31719303 top).trans_lt hn)
  have gw : 231^2 ≤ Nat.gcd M wide := by
    have d : p0*p1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _
    have ap0 : p0 ∣ wide := widePrimes ⟨p0,by omega⟩ l0 P0
    have ap1 : p1 ∣ wide := widePrimes ⟨p1,by omega⟩ (by change 231 ≤ p1; omega) P1
    have cp0 := (Nat.coprime_primes P0 P1).mpr (by omega)
    have ap := cp0.mul_dvd_of_dvd_of_dvd ap0 ap1
    have mp : 0 < M := by unfold M; positivity
    exact (Nat.mul_le_mul l0 (by omega : 231 ≤ p1)).trans
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
  have bound : a0+a1+a2+a3 ≤ 5 := by
    by_contra! h
    have low : 231^6 ≤ 231^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 231^6 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 231 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 231 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 231 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 231 ≤ p3) a3))
    omega
  have divM : 8 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop cut last mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 31719303] at he
  change 2*(D a b c*M)+E = sig (D a b c*M) at he
  rw [sig_mul cross,sigD,← mul_assoc] at he
  have ev : 2 ∣ E := by
    have left : 2 ∣ 2*D a b c*M := by
      apply dvd_mul_of_dvd_left
      unfold D
      rw [← mul_assoc 2 31719303]
      exact dvd_mul_of_dvd_left (by decide : 2 ∣ 2*31719303) _
    have sum6 : 2 ∣ 2*D a b c*M+E := by
      rw [he]
      unfold F
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _
    exact (Nat.dvd_add_iff_right left).mpr sum6
  by_cases ne : E = 4
  · subst E; exact ⟨{1,3},by decide,by decide⟩
  exfalso
  have eq : E = 2 ∨ E = 6 := by omega
  have dv : Nat.gcd (2*D a b c) (F a b c) ∣ E := by
    have left : Nat.gcd (2*D a b c) (F a b c) ∣ 2*D a b c*M :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have all : Nat.gcd (2*D a b c) (F a b c) ∣ 2*D a b c*M+E := by
      rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_iff_right left).mpr all
  have choice : choices a b c E := viable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨E,lo⟩ eq lt dv
  clear dv
  rw [← mul_assoc] at total
  change D a b c*M < 10^21 at total
  unfold choices at choice
  rcases choice with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · rw [show D 1 0 0 = 348912333 by decide] at total he
    rw [show F 1 0 0 = 693350400 by decide] at he
    have rem : M % 924467200 = 161217009 := by
      have h : 116304111*M+1 ≡ 0 [MOD 924467200] := by
        change (116304111*M+1)%924467200 = 0%924467200
        obtain ⟨k,hk⟩ := divM
        have e : 116304111*M+1 = 924467200*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 116304111*161217009+1 ≡ 0 [MOD 924467200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 924467200 116304111 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have high : p0 ≤ 1302 := by
      clear rem he
      by_contra! h
      have top : 1303^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1303 ≤ p0^a0) (by omega : 1303 ≤ p1^a1)) (by omega : 1303 ≤ p2^a2)) (by omega : 1303 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 348912333*1303^4)) ((Nat.mul_le_mul_left 348912333 top).trans_lt total)
    have g : 231 ≤ Nat.gcd M prim0 := by
      clear rem he
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim0 := primes0 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 924467200
    rw [rem] at v
    have inRange : M / 924467200 < 13*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 924467200)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 348912333*(13*256*924467200)))
    have check := check0 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) he
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [show D 1 2 0 = 125957352213 by decide] at total he
    rw [show F 1 2 0 = 250992844800 by decide] at he
    have rem : M % 334657126400 = 221831600969 := by
      have h : 41985784071*M+1 ≡ 0 [MOD 334657126400] := by
        change (41985784071*M+1)%334657126400 = 0%334657126400
        obtain ⟨k,hk⟩ := divM
        have e : 41985784071*M+1 = 334657126400*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 41985784071*221831600969+1 ≡ 0 [MOD 334657126400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 334657126400 41985784071 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 221831600969 ≤ M := rem ▸ Nat.mod_le M 334657126400
    exact (not_lt_of_ge (by decide : 10^21 ≤ 125957352213*221831600969)) ((Nat.mul_le_mul_left 125957352213 ge).trans_lt total)
  · rw [show D 2 0 0 = 3838035663 by decide] at total he
    rw [show F 2 0 0 = 7627328000 by decide] at he
    have rem : M % 30509312000 = 12137656273 := by
      have h : 3838035663*M+1 ≡ 0 [MOD 30509312000] := by
        change (3838035663*M+1)%30509312000 = 0%30509312000
        obtain ⟨k,hk⟩ := divM
        have e : 3838035663*M+1 = 30509312000*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3838035663*12137656273+1 ≡ 0 [MOD 30509312000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 30509312000 3838035663 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have high : p0 ≤ 715 := by
      clear rem he
      by_contra! h
      have top : 716^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 716 ≤ p0^a0) (by omega : 716 ≤ p1^a1)) (by omega : 716 ≤ p2^a2)) (by omega : 716 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 3838035663*716^4)) ((Nat.mul_le_mul_left 3838035663 top).trans_lt total)
    have g : 231 ≤ Nat.gcd M prim2 := by
      clear rem he
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim2 := primes2 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 30509312000
    rw [rem] at v
    have inRange : M / 30509312000 < 1*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 30509312000)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 3838035663*(1*256*30509312000)))
    have check := check2 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) he
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [show D 2 0 0 = 3838035663 by decide] at total he
    rw [show F 2 0 0 = 7627328000 by decide] at he
    have rem : M % 30509312000 = 5903656819 := by
      have h : 3838035663*M+3 ≡ 0 [MOD 30509312000] := by
        change (3838035663*M+3)%30509312000 = 0%30509312000
        obtain ⟨k,hk⟩ := divM
        have e : 3838035663*M+3 = 30509312000*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 3838035663*5903656819+3 ≡ 0 [MOD 30509312000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 30509312000 3838035663 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    have high : p0 ≤ 715 := by
      clear rem he
      by_contra! h
      have top : 716^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 716 ≤ p0^a0) (by omega : 716 ≤ p1^a1)) (by omega : 716 ≤ p2^a2)) (by omega : 716 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 3838035663*716^4)) ((Nat.mul_le_mul_left 3838035663 top).trans_lt total)
    have g : 231 ≤ Nat.gcd M prim3 := by
      clear rem he
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim3 := primes3 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 30509312000
    rw [rem] at v
    have inRange : M / 30509312000 < 1*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 30509312000)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 3838035663*(1*256*30509312000)))
    have check := check3 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) he
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [show D 2 0 1 = 280176603399 by decide] at total he
    rw [show F 2 0 1 = 556898016000 by decide] at he
    have rem : M % 742530688000 = 464672970203 := by
      have h : 93392201133*M+1 ≡ 0 [MOD 742530688000] := by
        change (93392201133*M+1)%742530688000 = 0%742530688000
        obtain ⟨k,hk⟩ := divM
        have e : 93392201133*M+1 = 742530688000*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 93392201133*464672970203+1 ≡ 0 [MOD 742530688000] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 742530688000 93392201133 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 464672970203 ≤ M := rem ▸ Nat.mod_le M 742530688000
    exact (not_lt_of_ge (by decide : 10^21 ≤ 280176603399*464672970203)) ((Nat.mul_le_mul_left 280176603399 ge).trans_lt total)
  · rw [show D 2 1 0 = 72922677597 by decide] at total he
    rw [show F 2 1 0 = 145300598400 by decide] at he
    have rem : M % 193734131200 = 176783002401 := by
      have h : 24307559199*M+1 ≡ 0 [MOD 193734131200] := by
        change (24307559199*M+1)%193734131200 = 0%193734131200
        obtain ⟨k,hk⟩ := divM
        have e : 24307559199*M+1 = 193734131200*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 24307559199*176783002401+1 ≡ 0 [MOD 193734131200] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 193734131200 24307559199 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have ge : 176783002401 ≤ M := rem ▸ Nat.mod_le M 193734131200
    exact (not_lt_of_ge (by decide : 10^21 ≤ 72922677597*176783002401)) ((Nat.mul_le_mul_left 72922677597 ge).trans_lt total)
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have eq0 : 3 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
  intro n hn hw hd
  have en : n = 31719303*((11^a*19^b*73^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
