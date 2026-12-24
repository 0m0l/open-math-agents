import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1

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
private def wide : ℕ := 42378155836058712558955194082551400727791442465407967108900550912767724598726710826153536094708931590889899550882607870696471545174473688162972452668237600471817988954467741469115877619816742405104023525128558189108641618707145768323537359505972871748462790565467667160977871590463299446696359529802970999794307640431466054905558851082638398943847682836118139421483149728002318607257779205032681805367979246207925690304608547115899288307120075505133043267310864099480491553829288839725493178201991651155135311297182020741151034648029434121580350090641296988328855096800150614082126743873140873433657328069409675164861300393040316957258766688328433359014022599254456650655732833616482019645027439993437499434486644337652331650691257295062280638054760172092423511345446728466917672582820192564178287616928291905368195007617602089922103716964411930674039562438263850896463483741191352795824518868108587502397366277840507169440188872722695708494269335631018102828922674117342507660958697619499778273412456403162743287568357801370632971510611571064830354509320814432667783376276612748657665032532848999922589714092187231743303071541161658010166572341004382144454529791753968340618059594241680648406249859191673945707690218904999948204834020862646662046908120622086394159502213862248411870428906527108823494324541124748127382218278721035858557254807940587058886302151086882323935746380300310799424935365319155217428571865080756481422827279287998572463080407188658118471081823267478336804704663687544098042757961224804661755645253754158667545493364177750259149538914771317438703259257323335415227503733380647974143855017203653536580960895611340823522812713014276510376596593536485367663252767455048036321468127107817332989736926688822695069926549318840366563586142335942680143670693856396667639827020965130710525619784135022568310306180893401660744713608923797023834422139921796176318556232158167350707300531287827047359240973323081440744706973695990201204867076419607284716362793717921057721499055368757021668101432148858266989234080648016472024775253130603502498124310170679104866653049611052253919324264530194866922009590502497918434674746492450160274807229385237934698319995218574654582311723978446122409728839527142143282095667913203750038088967697566187882677736753607452975563868918635153851674926116065876440889769928782084785937516708247626519694287353778891436327204780117224572101375603969170942610441131133037738867955964352525449364984836480898988444844287769181983151923994918773508470835130891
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
    ∀ p : Fin 5889, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ wide := pa_sound (by decide +kernel)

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

private def prim0 : ℕ := 227095039357863635256680645132299582367899771774188725404726448530106647689317539607665539959105387828132127493621023631172170477432885448851299423797384966034102293615490732559154938568773974544910981773577709217337110978169926595178333292458551798657593840834951189526128327881507987563280006595346230923158827828337740383320130869164782524017331467134118736683153244375447771007791021943699656732818592832707242858450047387873879730873201863200687526053484468306518122977904418987929369330198455779413621303044658233024338000674988743612336600941518623154856110648980025315982894226938971476406198678093086141961686635708616522156594818489128892842134522450939421269318443487612350322824430599300762081750217631632398415395176033485602915629458089567852099316414579167330537677943280477126934483
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes0 :
    ∀ p : Fin 1979, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ prim0 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma seg0_0 : blocks 75 128606786 65344725 prim0 (768276331+771640716*0) 771640716 32 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg0_32 : blocks 75 128606786 65344725 prim0 (768276331+771640716*8192) 771640716 32 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg0_64 : blocks 75 128606786 65344725 prim0 (768276331+771640716*16384) 771640716 14 = true := by decide +kernel

private lemma check0 (k : ℕ) (hk : k < 78*256) : probe 75 128606786 65344725 prim0 (768276331+771640716*k) = true := by
  by_cases lt0 : k < 8192
  · exact shifted (off := 0) seg0_0 (by omega) (by omega)
  by_cases lt32 : k < 16384
  · exact shifted (off := 8192) seg0_32 (by omega) (by omega)
  exact shifted (off := 16384) seg0_64 (by omega) (by omega)

private def prim8 : ℕ := 1084215924783325999453243448343173893145295211001458141413097195249050846942735378403471165468948382048312075353000207269097910386370118258959723877037012002904142147863839089748065548642343949397027967710658345449397893298639428403990404453031559571722321629673398214948206175161731363374700581542213915298245694063659793288788688186268812599
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes8 :
    ∀ p : Fin 886, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ prim8 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma seg8_0 : blocks 75 3240061286 1633618125 prim8 (5245362851+6480122572*0) 6480122572 1 = true := by decide +kernel

private lemma check8 (k : ℕ) (hk : k < 1*256) : probe 75 3240061286 1633618125 prim8 (5245362851+6480122572*k) = true := by
  exact shifted (off := 0) seg8_0 (by omega) (by omega)



private def prim14 : ℕ := 6290278658768943222795123774644400810252018234797479306348577938151546849413512019671920679169228368279113923029298511809522953731
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes14 :
    ∀ p : Fin 397, 75 ≤ p.val → Nat.Prime p.val → p.val ∣ prim14 := pa_sound (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private lemma seg14_0 : blocks 75 81026423786 40840453125 prim14 (5711529847+162052847572*0) 162052847572 1 = true := by decide +kernel

private lemma check14 (k : ℕ) (hk : k < 1*256) : probe 75 81026423786 40840453125 prim14 (5711529847+162052847572*k) = true := by
  exact shifted (off := 0) seg14_0 (by omega) (by omega)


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

private def start : Finset ℕ := insert 81 (insert 75 (insert 69 (insert 61 (seed))))
private lemma initial : band start 23 := by
  refine add_band (d:=81) (by decide) ?_ (by decide)
  refine add_band (d:=75) (by decide) ?_ (by decide)
  refine add_band (d:=69) (by decide) ?_ (by decide)
  refine add_band (d:=61) (by decide) ?_ (by decide)
  exact initialSeed

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 23, 25, 27, 45, 61, 69, 75, 81, 115, 135, 183, 207, 225, 305, 345, 405, 549, 575, 621, 675, 915, 1035, 1403, 1525, 1647, 1725, 1863, 2025, 2745, 3105, 4209, 4575, 4941, 5175, 7015, 8235, 9315, 12627, 13725, 15525, 21045, 24705, 35075, 37881, 41175, 46575, 63135, 105225, 113643, 123525, 189405, 315675, 568215, 947025]
set_option maxRecDepth 6000 in
private lemma verified : testChain 2841075 9 23 2740413 0 0 divisorsList := by decide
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

private def D (a b c : ℕ) := 2841075*(5^a*23^b*61^c)
private def F (a b c : ℕ) := 121*geo 5 (2+a)*geo 23 (1+b)*geo 61 (1+c)
private lemma sigD (a b c : ℕ) : sig (D a b c) = F a b c := by
  rw [show D a b c = 3^4*5^(2+a)*23^(1+b)*61^(1+c) by unfold D; rw [pow_add,pow_add,pow_add]; ring]
  have cp3 : Nat.Coprime (3^4*5^(2+a)*23^(1+b)) (61^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 61).pow_left _,(by decide : Nat.Coprime 5 61).pow_left _⟩,(by decide : Nat.Coprime 23 61).pow_left _⟩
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
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 5), pp (by decide : Nat.Prime 23), pp (by decide : Nat.Prime 61)]
  rfl

private def choices (a b c : ℕ) : Prop := (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 5 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 0) ∨ (a = 4 ∧ b = 1 ∧ c = 0) ∨ (a = 4 ∧ b = 3 ∧ c = 0) ∨ (a = 6 ∧ b = 1 ∧ c = 0) ∨ (a = 8 ∧ b = 1 ∧ c = 0)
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
    (total : 2841075*((5^a*23^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (2841075*((5^a*23^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (2841075*((5^a*23^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 2841075*((5^a*23^b*61^c)*M) < 10^21 at total
  have hn : 2841075*M < 10^21 := (Nat.mul_le_mul_left 2841075
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 5^a*23^b*61^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 75 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 2841075 p0 := by
    rw [show 2841075 = 3^4*5^2*23^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 75 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 2841075 p1 := by
    rw [show 2841075 = 3^4*5^2*23^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 75 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 2841075 p2 := by
    rw [show 2841075 = 3^4*5^2*23^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 75 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 2841075 p3 := by
    rw [show 2841075 = 3^4*5^2*23^1*61^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 61) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 2841075 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 421875*p3 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3)
  have max2 : p2 ≤ 304485 := by
    by_contra! h
    have top : 75*75*304486*304486 ≤ M := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) (by omega : 304486 ≤ p2^a2))
      (by omega : 304486 ≤ p3^a3)
    omega
  have mx : bounded 304485 (p0^a0*p1^a1*p2^a2) := (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 304485) a0) (bound_pwr P1 (by omega : p1 ≤ 304485) a1)) (bound_pwr P2 (by omega : p2 ≤ 304485) a2))
  let U := (5^a*23^b*61^c)*(p0^a0*p1^a1*p2^a2)
  have cut : (5^a*23^b*61^c)*M = U*p3^a3 := by unfold M U; simp only [mul_assoc]
  have last : bounded 304485 (p3^a3) ∨ 9*p3^a3+46 ≤ 2740413*U := by
    by_cases h : p3 ≤ 304485
    · exact Or.inl (bound_pwr P3 h a3)
    right
    have us : 421875 ≤ U := (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a*23^b*61^c))
    have top : 421875*p3^a3 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) le_rfl
    omega
  have mlow : 31640625 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D a b c*31640625 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 5^a*23^b*61^c ≤ 11124288 := by unfold D at lt; omega
  have ha : a < 11 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h)
      (by positivity : 0 < 23^b)) (by positivity : 0 < 61^c)
    omega
  have hb : b < 6 := by
    by_contra! h
    have t := Nat.mul_le_mul (Nat.mul_le_mul (by positivity : 0 < 5^a)
      (Nat.pow_le_pow_right (by decide : 0 < 23) h)) (by positivity : 0 < 61^c)
    omega
  have hc : c < 4 := by
    by_contra! h
    have t := Nat.mul_le_mul (by positivity : 0 < 5^a*23^b)
      (Nat.pow_le_pow_right (by decide : 0 < 61) h)
    omega
  have cross : Nat.Coprime (D a b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
       ⟨(cp.of_dvd_left (by decide : 5 ∣ 2841075)).pow_left a,(cp.of_dvd_left (by decide : 23 ∣ 2841075)).pow_left b⟩,
       (cp.of_dvd_left (by decide : 61 ∣ 2841075)).pow_left c⟩⟩
  have rel : 2841075*((5^a*23^b*61^c)*M) = (113643*(23^b*61^c)*M)*5^(2+a) := by rw [pow_add]; ring
  have cop : Nat.Coprime (113643*(23^b*61^c)*M) (5^(2+a)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide,⟨(by decide : Nat.Coprime 23 5).pow_left _,(by decide : Nat.Coprime 61 5).pow_left _⟩⟩,
      (cp.of_dvd_left (by decide : 5 ∣ 2841075)).symm⟩
  have mx' := bound_prod (bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 5)
    (by decide : 5 ≤ 304485) a) (bound_pwr (by decide : Nat.Prime 23) (by decide : 23 ≤ 304485) b))
    (bound_pwr (by decide : Nat.Prime 61) (by decide : 61 ≤ 304485) c)) mx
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
  rw [mul_assoc,← rel,← mul_assoc 2841075] at he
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
    have d : 23 ≤ 5^a*23^b*61^c := by
      have v : 23 ≤ 23^b := Nat.le_self_pow hb _
      have m := Nat.le_mul_of_pos_left (23^b) (by positivity : 0 < 5^a)
      exact (v.trans m).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 61^c))
    have cap := (Nat.mul_le_mul_left 2841075 (Nat.mul_le_mul_right M d)).trans_lt total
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
  have minB : 23 ≤ 5^a*23^b*61^c := by
    have hb1 : b ≠ 0 := positiveB choice
    have v : 23 ≤ 23^b := Nat.le_self_pow hb1 _
    have m := Nat.le_mul_of_pos_left (23^b) (by positivity : 0 < 5^a)
    exact (v.trans m).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 61^c))
  have capGlobal : 65344725*M < 10^21 := by
    have h := (Nat.mul_le_mul_left 2841075 (Nat.mul_le_mul_right M minB)).trans_lt total
    rw [← mul_assoc] at h
    exact h
  have high2 : p1 ≤ 5888 := by
    clear he dv
    by_contra! h
    have top : 75*5889*5889*5889 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 5889 ≤ p1^a1)) (by omega : 5889 ≤ p2^a2)) (by omega : 5889 ≤ p3^a3))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 65344725*(75*5889*5889*5889))) ((Nat.mul_le_mul_left 65344725 top).trans_lt capGlobal)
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
  rcases choice with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show D 0 1 0 = 65344725 by decide] at total he
    rw [show F 0 1 0 = 128606786 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*65344725*M+2 = 128606786*sig M := by rw [mul_assoc]; exact he
      have initialRem : M % 257213572 = 253849187 := by
        have h : 65344725*M+1 ≡ 0 [MOD 257213572] := by
          change (65344725*M+1)%257213572 = 0%257213572
          obtain ⟨k,hk⟩ := divStrong
          have e : 65344725*M+1 = 257213572*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 65344725*253849187+1 ≡ 0 [MOD 257213572] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 257213572 65344725 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have clear3 : ¬ 3 ∣ sig M := by
        intro dv
        have v : 3 ∣ 2*65344725*M+2 := by rw [sigma]; exact dvd_mul_of_dvd_right dv _
        exact (by decide : ¬ 3 ∣ 2) ((Nat.dvd_add_iff_right
          (dvd_mul_of_dvd_left (by decide : 3 ∣ 2*65344725) M)).mpr v)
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
      have rem : M % 771640716 = 768276331 := by
        have h : M ≡ 768276331 [MOD 3*257213572] := by
          apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 257213572)).mp
          constructor
          · exact third
          · exact initialRem
        exact h
      clear initialRem third clear3
      have high : p0 ≤ 1978 := by
        clear rem he sigma
        by_contra! h
        have top : 1979^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1979 ≤ p0^a0) (by omega : 1979 ≤ p1^a1)) (by omega : 1979 ≤ p2^a2)) (by omega : 1979 ≤ p3^a3))
        exact (not_lt_of_ge (by decide : 10^21 ≤ 65344725*1979^4)) ((Nat.mul_le_mul_left 65344725 top).trans_lt total)
      have g : 75 ≤ Nat.gcd M prim0 := by
        clear rem he sigma
        have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
        have ap : p0 ∣ prim0 := primes0 ⟨p0,by omega⟩ l0 P0
        have mp : 0 < M := by unfold M; positivity
        exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
      have v := Nat.mod_add_div M 771640716
      rw [rem] at v
      have inRange : M / 771640716 < 78*256 := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 771640716)).mpr
        exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 65344725*(78*256*771640716)))
      have check := check0 _ inRange
      rw [v] at check
      have a := safe rough g gw (cleanPrimes rough) sigma
      rw [a] at check
      exact Bool.false_ne_true check
    · have h : 11 ∣ 2*65344725*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 0 1 2 = 243147721725 by decide] at total he
    rw [show F 0 1 2 = 478674457492 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*243147721725*M+2 = 478674457492*sig M := by rw [mul_assoc]; exact he
      have rem : M % 957348914984 = 24548238443 := by
        have h : 243147721725*M+1 ≡ 0 [MOD 957348914984] := by
          change (243147721725*M+1)%957348914984 = 0%957348914984
          obtain ⟨k,hk⟩ := divStrong
          have e : 243147721725*M+1 = 957348914984*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 243147721725*24548238443+1 ≡ 0 [MOD 957348914984] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 957348914984 243147721725 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 24548238443 ≤ M := rem ▸ Nat.mod_le M 957348914984
      exact (not_lt_of_ge (by decide : 10^21 ≤ 243147721725*24548238443)) ((Nat.mul_le_mul_left 243147721725 ge).trans_lt total)
    · have h : 11 ∣ 2*243147721725*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 0 3 0 = 34567359525 by decide] at total he
    rw [show F 0 3 0 = 68038571282 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*34567359525*M+2 = 68038571282*sig M := by rw [mul_assoc]; exact he
      have rem : M % 136077142564 = 32623881563 := by
        have h : 34567359525*M+1 ≡ 0 [MOD 136077142564] := by
          change (34567359525*M+1)%136077142564 = 0%136077142564
          obtain ⟨k,hk⟩ := divStrong
          have e : 34567359525*M+1 = 136077142564*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 34567359525*32623881563+1 ≡ 0 [MOD 136077142564] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 136077142564 34567359525 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 32623881563 ≤ M := rem ▸ Nat.mod_le M 136077142564
      exact (not_lt_of_ge (by decide : 10^21 ≤ 34567359525*32623881563)) ((Nat.mul_le_mul_left 34567359525 ge).trans_lt total)
    · have h : 11 ∣ 2*34567359525*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 0 5 0 = 18286133188725 by decide] at total he
    rw [show F 0 5 0 = 35992409789666 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*18286133188725*M+2 = 35992409789666*sig M := by rw [mul_assoc]; exact he
      have rem : M % 71984819579332 = 58998429792619 := by
        have h : 18286133188725*M+1 ≡ 0 [MOD 71984819579332] := by
          change (18286133188725*M+1)%71984819579332 = 0%71984819579332
          obtain ⟨k,hk⟩ := divStrong
          have e : 18286133188725*M+1 = 71984819579332*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 18286133188725*58998429792619+1 ≡ 0 [MOD 71984819579332] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 71984819579332 18286133188725 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 58998429792619 ≤ M := rem ▸ Nat.mod_le M 71984819579332
      exact (not_lt_of_ge (by decide : 10^21 ≤ 18286133188725*58998429792619)) ((Nat.mul_le_mul_left 18286133188725 ge).trans_lt total)
    · have h : 11 ∣ 2*18286133188725*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 2 1 0 = 1633618125 by decide] at total he
    rw [show F 2 1 0 = 3240061286 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*1633618125*M+2 = 3240061286*sig M := by rw [mul_assoc]; exact he
      have rem : M % 6480122572 = 5245362851 := by
        have h : 1633618125*M+1 ≡ 0 [MOD 6480122572] := by
          change (1633618125*M+1)%6480122572 = 0%6480122572
          obtain ⟨k,hk⟩ := divStrong
          have e : 1633618125*M+1 = 6480122572*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 1633618125*5245362851+1 ≡ 0 [MOD 6480122572] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 6480122572 1633618125 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have high : p0 ≤ 885 := by
        clear rem he sigma
        by_contra! h
        have top : 886^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 886 ≤ p0^a0) (by omega : 886 ≤ p1^a1)) (by omega : 886 ≤ p2^a2)) (by omega : 886 ≤ p3^a3))
        exact (not_lt_of_ge (by decide : 10^21 ≤ 1633618125*886^4)) ((Nat.mul_le_mul_left 1633618125 top).trans_lt total)
      have g : 75 ≤ Nat.gcd M prim8 := by
        clear rem he sigma
        have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
        have ap : p0 ∣ prim8 := primes8 ⟨p0,by omega⟩ l0 P0
        have mp : 0 < M := by unfold M; positivity
        exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
      have v := Nat.mod_add_div M 6480122572
      rw [rem] at v
      have inRange : M / 6480122572 < 1*256 := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 6480122572)).mpr
        exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 1633618125*(1*256*6480122572)))
      have check := check8 _ inRange
      rw [v] at check
      have a := safe rough g gw (cleanPrimes rough) sigma
      rw [a] at check
      exact Bool.false_ne_true check
    · have h : 11 ∣ 2*1633618125*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 2 1 2 = 6078693043125 by decide] at total he
    rw [show F 2 1 2 = 12059508106492 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*6078693043125*M+2 = 12059508106492*sig M := by rw [mul_assoc]; exact he
      have rem : M % 24119016212984 = 2117031853883 := by
        have h : 6078693043125*M+1 ≡ 0 [MOD 24119016212984] := by
          change (6078693043125*M+1)%24119016212984 = 0%24119016212984
          obtain ⟨k,hk⟩ := divStrong
          have e : 6078693043125*M+1 = 24119016212984*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 6078693043125*2117031853883+1 ≡ 0 [MOD 24119016212984] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 24119016212984 6078693043125 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 2117031853883 ≤ M := rem ▸ Nat.mod_le M 24119016212984
      exact (not_lt_of_ge (by decide : 10^21 ≤ 6078693043125*2117031853883)) ((Nat.mul_le_mul_left 6078693043125 ge).trans_lt total)
    · have h : 11 ∣ 2*6078693043125*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 2 3 0 = 864183988125 by decide] at total he
    rw [show F 2 3 0 = 1714133037782 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*864183988125*M+2 = 1714133037782*sig M := by rw [mul_assoc]; exact he
      have rem : M % 3428266075564 = 2388888161179 := by
        have h : 864183988125*M+1 ≡ 0 [MOD 3428266075564] := by
          change (864183988125*M+1)%3428266075564 = 0%3428266075564
          obtain ⟨k,hk⟩ := divStrong
          have e : 864183988125*M+1 = 3428266075564*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 864183988125*2388888161179+1 ≡ 0 [MOD 3428266075564] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3428266075564 864183988125 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 2388888161179 ≤ M := rem ▸ Nat.mod_le M 3428266075564
      exact (not_lt_of_ge (by decide : 10^21 ≤ 864183988125*2388888161179)) ((Nat.mul_le_mul_left 864183988125 ge).trans_lt total)
    · have h : 11 ∣ 2*864183988125*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 4 1 0 = 40840453125 by decide] at total he
    rw [show F 4 1 0 = 81026423786 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*40840453125*M+2 = 81026423786*sig M := by rw [mul_assoc]; exact he
      have rem : M % 162052847572 = 5711529847 := by
        have h : 40840453125*M+1 ≡ 0 [MOD 162052847572] := by
          change (40840453125*M+1)%162052847572 = 0%162052847572
          obtain ⟨k,hk⟩ := divStrong
          have e : 40840453125*M+1 = 162052847572*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 40840453125*5711529847+1 ≡ 0 [MOD 162052847572] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 162052847572 40840453125 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have high : p0 ≤ 396 := by
        clear rem he sigma
        by_contra! h
        have top : 397^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 397 ≤ p0^a0) (by omega : 397 ≤ p1^a1)) (by omega : 397 ≤ p2^a2)) (by omega : 397 ≤ p3^a3))
        exact (not_lt_of_ge (by decide : 10^21 ≤ 40840453125*397^4)) ((Nat.mul_le_mul_left 40840453125 top).trans_lt total)
      have g : 75 ≤ Nat.gcd M prim14 := by
        clear rem he sigma
        have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
        have ap : p0 ∣ prim14 := primes14 ⟨p0,by omega⟩ l0 P0
        have mp : 0 < M := by unfold M; positivity
        exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
      have v := Nat.mod_add_div M 162052847572
      rw [rem] at v
      have inRange : M / 162052847572 < 1*256 := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 162052847572)).mpr
        exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 40840453125*(1*256*162052847572)))
      have check := check14 _ inRange
      rw [v] at check
      have a := safe rough g gw (cleanPrimes rough) sigma
      rw [a] at check
      exact Bool.false_ne_true check
    · have h : 11 ∣ 2*40840453125*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 4 3 0 = 21604599703125 by decide] at total he
    rw [show F 4 3 0 = 42866494700282 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*21604599703125*M+2 = 42866494700282*sig M := by rw [mul_assoc]; exact he
      have rem : M % 85732989400564 = 17431607905691 := by
        have h : 21604599703125*M+1 ≡ 0 [MOD 85732989400564] := by
          change (21604599703125*M+1)%85732989400564 = 0%85732989400564
          obtain ⟨k,hk⟩ := divStrong
          have e : 21604599703125*M+1 = 85732989400564*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 21604599703125*17431607905691+1 ≡ 0 [MOD 85732989400564] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 85732989400564 21604599703125 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 17431607905691 ≤ M := rem ▸ Nat.mod_le M 85732989400564
      exact (not_lt_of_ge (by decide : 10^21 ≤ 21604599703125*17431607905691)) ((Nat.mul_le_mul_left 21604599703125 ge).trans_lt total)
    · have h : 11 ∣ 2*21604599703125*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 6 1 0 = 1021011328125 by decide] at total he
    rw [show F 6 1 0 = 2025685486286 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*1021011328125*M+2 = 2025685486286*sig M := by rw [mul_assoc]; exact he
      have rem : M % 4051370972572 = 4045830880095 := by
        have h : 1021011328125*M+1 ≡ 0 [MOD 4051370972572] := by
          change (1021011328125*M+1)%4051370972572 = 0%4051370972572
          obtain ⟨k,hk⟩ := divStrong
          have e : 1021011328125*M+1 = 4051370972572*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 1021011328125*4045830880095+1 ≡ 0 [MOD 4051370972572] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4051370972572 1021011328125 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 4045830880095 ≤ M := rem ▸ Nat.mod_le M 4051370972572
      exact (not_lt_of_ge (by decide : 10^21 ≤ 1021011328125*4045830880095)) ((Nat.mul_le_mul_left 1021011328125 ge).trans_lt total)
    · have h : 11 ∣ 2*1021011328125*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
  · rw [show D 8 1 0 = 25525283203125 by decide] at total he
    rw [show F 8 1 0 = 50642162048786 by decide] at he
    rcases eq with rfl | rfl
    · have sigma : 2*25525283203125*M+2 = 50642162048786*sig M := by rw [mul_assoc]; exact he
      have rem : M % 101284324097572 = 49766214025599 := by
        have h : 25525283203125*M+1 ≡ 0 [MOD 101284324097572] := by
          change (25525283203125*M+1)%101284324097572 = 0%101284324097572
          obtain ⟨k,hk⟩ := divStrong
          have e : 25525283203125*M+1 = 101284324097572*k := by linarith only [sigma,hk]
          rw [e,Nat.mul_mod_right,Nat.zero_mod]
        have h' : 25525283203125*49766214025599+1 ≡ 0 [MOD 101284324097572] := by decide
        exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 101284324097572 25525283203125 = 1)
          (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
      have ge : 49766214025599 ≤ M := rem ▸ Nat.mod_le M 101284324097572
      exact (not_lt_of_ge (by decide : 10^21 ≤ 25525283203125*49766214025599)) ((Nat.mul_le_mul_left 25525283203125 ge).trans_lt total)
    · have h : 11 ∣ 2*25525283203125*M+22 := by
        rw [mul_assoc,he]
        exact dvd_mul_of_dvd_left (by decide) _
      have dv := (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h
      have p : Nat.Prime 11 := by decide
      have d := (p.dvd_mul.mp dv).resolve_left (by decide)
      exact (by decide : ¬ 75 ≤ 11) (rough 11 p d)
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have en : n = 2841075*((5^a*23^b*61^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (a:=a) (b:=b) (c:=c) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
