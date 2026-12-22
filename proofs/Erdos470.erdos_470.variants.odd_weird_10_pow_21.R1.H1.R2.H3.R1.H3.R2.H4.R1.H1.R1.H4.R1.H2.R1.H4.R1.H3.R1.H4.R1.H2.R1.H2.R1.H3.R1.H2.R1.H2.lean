import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-
Formal verification by Astra 6.3 Medium. Fang proved the parent
odd weird number bound (arXiv:2207.12906). For this branch, maximal
subset intervals of divisors are propagated from the fixed prefix
along all divisors of the remaining factor. A small even excess must
be two. The exponent of the last specified prime leaves only one
case compatible with divisibility, checked by a kernel residue sieve.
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
    (rel : B*M = A*25) (cop : A.Coprime 25)
    (mx : bounded W M) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (base : 143 ≤ wt b) (wi : K+2*L ≤ wt b)
    (cap : 12*B+25*L ≤ 25*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*25+E = sig (A*25) → hits b E)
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
  have he : 2*A*25+E = sig (A*25) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 25 = 31 by decide] at val
  have defA := sig_def np (by decide : 1 < 25) (show A*25 ∣ B*M by rw [rel]) defi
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

private def tiny : ℕ := 4014476939333036189094441199026045136645885247730
private def wide : ℕ := 41254576942572074904412299388944370601186523036423761111729110931682423943481129373184065266364154680295962520515983375769275807793883042883183855263212223225993704051738694537680190646797905177620829091545984718621391925997150681671234009075537919776127970529088660249272309893931138324121457179000899070441281534042238495762696723816687158950769069722579524515041833511162275867331307519657158444320826898231352190606513462935131076534471523830288626119022025438324089324072687693958381632745780287028302841221725002279000599122449201611863933152936394480995944480973448523493940354157171463329125791997412584728089776226857302151405326467921145692833396038702056154149314600084417373328814877115502355523379047764453195867983742717000097720418620209853898076661860371973945137096635779689406334569673806900356852873736343475863669418670026190139073750410097526057552189139329601411727051045549050630545404275964138955106142725927772609622962069733200757531682690542705794252717059413774597907579974818855741754884733701271446142417142320031657608767188557187993629668575988265135193086615717647871413427487761199398433873335136340426349084855106425597922657521771382184311051734259323123650071781784536136822504157695646193770561650377064699383515075446857365453317136264743966325216522206568670748983552986185491838631813022824868395425294442604196964616888439661392427486445527782231465146543103876720123393899099754934075979281857389487824527066780641310231051312740774070823091083875177917890009651223249292491279335945571950554818015713448650068042861828892097801908788619881990978274611160947435587643795988358098909087189594098732404366612140903218744568429490922792474073303168861907662506336353660115105777039571934041107300479704394708932091416207154114350015458061795303025550738402142324058693531923505529135682189512278972929833602499639223921838083551436059166365839794947629084447347840963406564493143193212471323528033082839632762455321350195549863686519355914253564292077800820939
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
    ∀ p : Fin 4801, 129 ≤ p.val → Nat.Prime p.val → p.val ∣ wide := pa_sound (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cleanPrimes {M : ℕ} (rough : ∀ p : ℕ, p.Prime → p ∣ M → 129 ≤ p) :
    Nat.gcd M tiny = 1 := by
  have step (xs : List ℕ) (h : ∀ x ∈ xs, Nat.Prime x ∧ x < 129) :
      Nat.Coprime M xs.prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons,Nat.coprime_mul_iff_right]
      obtain ⟨hp,lt⟩ := h x (List.mem_cons_self ..)
      exact ⟨(hp.coprime_iff_not_dvd.mpr (fun dv => lt.not_ge (rough x hp dv))).symm,
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩
  exact step [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127] (by decide +kernel)

private def prim : ℕ := 72082775996970156922163470244307077598687973998029174330525246627728606233948126020830278561466240005580235078844735729041163336386374036391937454861509264705372018357243473698161906754113680498383960030896898502199191673349861496755679825389049657070803609691430551820024237602257281937152006263494425325811327506517889913721960890771687743622517989366811168052342084208592286285570443689507084000355280397435563319298203409019383513092907273607063757851440279409788480450658664658432895922729667939055639997362109384384057345292850911536590749696236055198597280258511709513851059272904536317881768793602100586172213080306236416606275180048174645542064790776251019464800876759787188406791302462686267776471318945517275417980825382020195639558853961175641120567691810192543266066237628566680879
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma primesInInterval :
    ∀ p : Fin 2001, 129 ≤ p.val → Nat.Prime p.val → p.val ∣ prim := pa_sound (by decide +kernel)
private lemma shifted {Y F B A a step j off k : ℕ}
    (hb : blocks Y F B A (a+step*off) step k = true)
    (lo : off ≤ j) (hi : j < off+k*256) :
    probe Y F B A (a+step*j) = true := by
  have hh := checkedBlocks hb (j-off) (by omega)
  rwa [add_assoc,← mul_add,Nat.add_sub_of_le lo] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment0 : blocks 129 147399296 74323575 prim (183383225+294798592*0) 294798592 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment32 : blocks 129 147399296 74323575 prim (183383225+294798592*8192) 294798592 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment64 : blocks 129 147399296 74323575 prim (183383225+294798592*16384) 294798592 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment96 : blocks 129 147399296 74323575 prim (183383225+294798592*24576) 294798592 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment128 : blocks 129 147399296 74323575 prim (183383225+294798592*32768) 294798592 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment160 : blocks 129 147399296 74323575 prim (183383225+294798592*40960) 294798592 19 = true := by
  decide +kernel

private lemma residueCheck (j : ℕ) (hj : j < 179*256) : probe 129 147399296 74323575 prim (183383225+294798592*j) = true := by
  by_cases le0 : j < 8192
  · exact shifted (off := 0) segment0 (by omega) (by omega)
  by_cases le8192 : j < 16384
  · exact shifted (off := 8192) segment32 (by omega) (by omega)
  by_cases le16384 : j < 24576
  · exact shifted (off := 16384) segment64 (by omega) (by omega)
  by_cases le24576 : j < 32768
  · exact shifted (off := 24576) segment96 (by omega) (by omega)
  by_cases le32768 : j < 40960
  · exact shifted (off := 32768) segment128 (by omega) (by omega)
  exact shifted (off := 40960) segment160 (by omega) (by omega)

private def start : Finset ℕ := {1,3,5,9,15,17,25,27,45}
set_option maxHeartbeats 2000000 in
private lemma initial : band start 12 := by
  intro i lo hi
  change i+12 ≤ 147 at hi
  have top : i ≤ 135 := by omega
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
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{3,25},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{5,9,17},by decide,by decide⟩
  · exact ⟨{15,17},by decide,by decide⟩
  · exact ⟨{1,15,17},by decide,by decide⟩
  · exact ⟨{9,25},by decide,by decide⟩
  · exact ⟨{3,15,17},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{5,15,17},by decide,by decide⟩
  · exact ⟨{1,5,15,17},by decide,by decide⟩
  · exact ⟨{5,9,25},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{9,15,17},by decide,by decide⟩
  · exact ⟨{17,25},by decide,by decide⟩
  · exact ⟨{3,15,25},by decide,by decide⟩
  · exact ⟨{17,27},by decide,by decide⟩
  · exact ⟨{45},by decide,by decide⟩
  · exact ⟨{1,45},by decide,by decide⟩
  · exact ⟨{5,17,25},by decide,by decide⟩
  · exact ⟨{3,45},by decide,by decide⟩
  · exact ⟨{9,15,25},by decide,by decide⟩
  · exact ⟨{5,45},by decide,by decide⟩
  · exact ⟨{9,17,25},by decide,by decide⟩
  · exact ⟨{25,27},by decide,by decide⟩
  · exact ⟨{9,17,27},by decide,by decide⟩
  · exact ⟨{9,45},by decide,by decide⟩
  · exact ⟨{3,25,27},by decide,by decide⟩
  · exact ⟨{5,9,17,25},by decide,by decide⟩
  · exact ⟨{15,17,25},by decide,by decide⟩
  · exact ⟨{1,15,17,25},by decide,by decide⟩
  · exact ⟨{15,17,27},by decide,by decide⟩
  · exact ⟨{15,45},by decide,by decide⟩
  · exact ⟨{9,25,27},by decide,by decide⟩
  · exact ⟨{17,45},by decide,by decide⟩
  · exact ⟨{3,15,45},by decide,by decide⟩
  · exact ⟨{5,15,17,27},by decide,by decide⟩
  · exact ⟨{5,15,45},by decide,by decide⟩
  · exact ⟨{9,15,17,25},by decide,by decide⟩
  · exact ⟨{15,25,27},by decide,by decide⟩
  · exact ⟨{9,15,17,27},by decide,by decide⟩
  · exact ⟨{17,25,27},by decide,by decide⟩
  · exact ⟨{25,45},by decide,by decide⟩
  · exact ⟨{9,17,45},by decide,by decide⟩
  · exact ⟨{27,45},by decide,by decide⟩
  · exact ⟨{3,25,45},by decide,by decide⟩
  · exact ⟨{5,17,25,27},by decide,by decide⟩
  · exact ⟨{5,25,45},by decide,by decide⟩
  · exact ⟨{9,15,25,27},by decide,by decide⟩
  · exact ⟨{15,17,45},by decide,by decide⟩
  · exact ⟨{9,17,25,27},by decide,by decide⟩
  · exact ⟨{9,25,45},by decide,by decide⟩
  · exact ⟨{3,15,17,45},by decide,by decide⟩
  · exact ⟨{9,27,45},by decide,by decide⟩
  · exact ⟨{5,15,17,45},by decide,by decide⟩
  · exact ⟨{5,9,17,25,27},by decide,by decide⟩
  · exact ⟨{15,17,25,27},by decide,by decide⟩
  · exact ⟨{15,25,45},by decide,by decide⟩
  · exact ⟨{9,15,17,45},by decide,by decide⟩
  · exact ⟨{17,25,45},by decide,by decide⟩
  · exact ⟨{3,15,25,45},by decide,by decide⟩
  · exact ⟨{17,27,45},by decide,by decide⟩
  · exact ⟨{5,15,25,45},by decide,by decide⟩
  · exact ⟨{5,9,15,17,45},by decide,by decide⟩
  · exact ⟨{5,17,25,45},by decide,by decide⟩
  · exact ⟨{9,15,17,25,27},by decide,by decide⟩
  · exact ⟨{9,15,25,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,45},by decide,by decide⟩
  · exact ⟨{9,17,25,45},by decide,by decide⟩
  · exact ⟨{25,27,45},by decide,by decide⟩
  · exact ⟨{9,17,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,45},by decide,by decide⟩
  · exact ⟨{3,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,17,25,45},by decide,by decide⟩
  · exact ⟨{15,17,25,45},by decide,by decide⟩
  · exact ⟨{1,15,17,25,45},by decide,by decide⟩
  · exact ⟨{15,17,27,45},by decide,by decide⟩
  · exact ⟨{3,15,17,25,45},by decide,by decide⟩
  · exact ⟨{9,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,17,25,45},by decide,by decide⟩
  · exact ⟨{1,5,15,17,25,45},by decide,by decide⟩
  · exact ⟨{5,15,17,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,17,25,45},by decide,by decide⟩
  · exact ⟨{9,15,17,25,45},by decide,by decide⟩
  · exact ⟨{15,25,27,45},by decide,by decide⟩
  · exact ⟨{9,15,17,27,45},by decide,by decide⟩
  · exact ⟨{17,25,27,45},by decide,by decide⟩
  · exact ⟨{3,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,17,25,45},by decide,by decide⟩
  · exact ⟨{5,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,17,27,45},by decide,by decide⟩
  · exact ⟨{5,17,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,15,25,27,45},by decide,by decide⟩
  · exact ⟨{9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{9,17,25,27,45},by decide,by decide⟩
  · exact ⟨{3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{1,5,9,15,25,27,45},by decide,by decide⟩
  · exact ⟨{5,9,17,25,27,45},by decide,by decide⟩
  · exact ⟨{15,17,25,27,45},by decide,by decide⟩
  · exact ⟨{1,15,17,25,27,45},by decide,by decide⟩
  · exact ⟨{3,5,9,17,25,27,45},by decide,by decide⟩
  · exact ⟨{3,15,17,25,27,45},by decide,by decide⟩
  · exact ⟨{1,3,15,17,25,27,45},by decide,by decide⟩
  · exact ⟨{5,15,17,25,27,45},by decide,by decide⟩
  · exact ⟨{1,5,15,17,25,27,45},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 17, 25, 27, 45, 51, 75, 81, 85, 127, 135, 153, 225, 255, 289, 381, 405, 425, 459, 635, 675, 765, 867, 1143, 1275, 1377, 1445, 1905, 2025, 2159, 2295, 2601, 3175, 3429, 3825, 4335, 5715, 6477, 6885, 7225, 7803, 9525, 10287, 10795, 11475, 13005, 17145, 19431, 21675, 23409, 28575, 32385, 34425, 36703, 39015, 51435, 53975, 58293, 65025, 85725, 97155, 110109, 117045, 161925, 174879, 183515, 195075, 257175, 291465, 330327, 485775, 550545, 585225, 874395, 917575, 990981, 1457325, 1651635, 2752725, 2972943, 4371975, 4954905, 8258175, 14864715, 24774525]
set_option maxRecDepth 6000 in
private lemma verified : testChain 74323575 9 12 73075721 0 0 divisorsList := by decide
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) :
    sig (q^a) = ∑ v ∈ range (a+1), q^v := Nat.sum_divisors_prime_pow (f := fun i => i) hp
private lemma pref0 : sig (74323575*127^0) = 147399296 := by
  rw [show 74323575*127^0 = 3^4*5^2*17^2*127^1 by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^4*5^2*17^2) (127^1)),
    sig_mul (by decide : Nat.Coprime (3^4*5^2) (17^2)),sig_mul (by decide : Nat.Coprime (3^4) (5^2)),
    pp (by decide : Nat.Prime 3),pp (by decide : Nat.Prime 5),
    pp (by decide : Nat.Prime 17),pp (by decide : Nat.Prime 127)]
  decide
private lemma pref1 : sig (74323575*127^1) = 18720862149 := by
  rw [show 74323575*127^1 = 3^4*5^2*17^2*127^2 by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^4*5^2*17^2) (127^2)),
    sig_mul (by decide : Nat.Coprime (3^4*5^2) (17^2)),sig_mul (by decide : Nat.Coprime (3^4) (5^2)),
    pp (by decide : Nat.Prime 3),pp (by decide : Nat.Prime 5),
    pp (by decide : Nat.Prime 17),pp (by decide : Nat.Prime 127)]
  decide
private lemma pref2 : sig (74323575*127^2) = 2377550644480 := by
  rw [show 74323575*127^2 = 3^4*5^2*17^2*127^3 by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^4*5^2*17^2) (127^3)),
    sig_mul (by decide : Nat.Coprime (3^4*5^2) (17^2)),sig_mul (by decide : Nat.Coprime (3^4) (5^2)),
    pp (by decide : Nat.Prime 3),pp (by decide : Nat.Prime 5),
    pp (by decide : Nat.Prime 17),pp (by decide : Nat.Prime 127)]
  decide

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 129 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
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

set_option maxHeartbeats 3500000 in
private lemma solve {b : ℕ} {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 129 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 74323575*(127^b*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (74323575*(127^b*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (74323575*(127^b*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 74323575*(127^b*M) < 10^21 at total
  have hn : 74323575*M < 10^21 := (Nat.mul_le_mul_left 74323575
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 127^b))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 129 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 74323575 p0 := by
    rw [show 74323575 = 3^4*5^2*17^2*127^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 127) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 129 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 74323575 p1 := by
    rw [show 74323575 = 3^4*5^2*17^2*127^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 127) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 129 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 74323575 p2 := by
    rw [show 74323575 = 3^4*5^2*17^2*127^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 127) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 129 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 74323575 p3 := by
    rw [show 74323575 = 3^4*5^2*17^2*127^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 127) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 74323575 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 2146689*p3 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3)
  have mx : bounded 8119521 M := (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 8119521) a0) (bound_pwr P1 (by omega : p1 ≤ 8119521) a1)) (bound_pwr P2 (by omega : p2 ≤ 8119521) a2)) (bound_pwr P3 (by omega : p3 ≤ 8119521) a3))
  have smallB : b ≤ 2 := by
    by_contra! h
    have top : 74323575*(127^3*276922881) ≤ 74323575*(127^b*M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 74323575*(127^3*276922881))) (top.trans_lt total)
  have cross : Nat.Coprime (74323575*127^b) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(cp.of_dvd_left (by decide : 127 ∣ 74323575)).pow_left b⟩
  have rel : 74323575*(127^b*M) = 2972943*(127^b*M)*25 := by ring
  have cop : Nat.Coprime (2972943*(127^b*M)) 25 := Nat.coprime_mul_iff_left.mpr
    ⟨by decide, Nat.coprime_mul_iff_left.mpr ⟨(by decide : Nat.Coprime 127 25).pow_left b,
      (cp.of_dvd_left (by decide : 25 ∣ 74323575)).symm⟩⟩
  have mx' := bound_prod (bound_pwr (by decide : Nat.Prime 127) (by decide : 127 ≤ 8119521) b) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 129 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 129^7 ≤ 129^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 129^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 129 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 129 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 129 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 129 ≤ p3) a3))
    omega
  have divM : 4 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 74323575,sig_mul cross] at he
  have ev : 2 ∣ E := by
    have left : 2 ∣ 2*(74323575*127^b*M) := dvd_mul_right _ _
    have sum2 : 2 ∣ 2*(74323575*127^b*M)+E := by
      rw [he]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 4) divM) _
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
  interval_cases b
  · rw [pref0] at he
    have sigma : 2*74323575*M+2 = 147399296*sig M := by rw [mul_assoc]; exact he
    rw [← mul_assoc] at total
    have high : p0 ≤ 2000 := by
      by_contra! h
      have top : 2001^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2001 ≤ p0^a0) (by omega : 2001 ≤ p1^a1)) (by omega : 2001 ≤ p2^a2)) (by omega : 2001 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 74323575*2001^4)) ((Nat.mul_le_mul_left 74323575 top).trans_lt total)
    have g : 129 ≤ Nat.gcd M prim := by
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim := primesInInterval ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have high2 : p1 ≤ 4800 := by
      by_contra! h
      have top : 129*4801*4801*4801 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 4801 ≤ p1^a1)) (by omega : 4801 ≤ p2^a2)) (by omega : 4801 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 74323575*(129*4801*4801*4801))) ((Nat.mul_le_mul_left 74323575 top).trans_lt total)
    have gw : 129^2 ≤ Nat.gcd M wide := by
      have d : p0*p1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _
      have ap0 : p0 ∣ wide := widePrimes ⟨p0,by omega⟩ l0 P0
      have ap1 : p1 ∣ wide := widePrimes ⟨p1,by omega⟩ (by change 129 ≤ p1; omega) P1
      have cp0 := (Nat.coprime_primes P0 P1).mpr (by omega)
      have ap := cp0.mul_dvd_of_dvd_of_dvd ap0 ap1
      have mp : 0 < M := by unfold M; positivity
      exact (Nat.mul_le_mul l0 (by omega : 129 ≤ p1)).trans
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have rem : M % 294798592 = 183383225 := by
      have h : 74323575*M+1 ≡ 0 [MOD 294798592] := by
        change (74323575*M+1)%294798592 = 0%294798592
        obtain ⟨k,hk⟩ := divM
        have e : 74323575*M+1 = 294798592*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 74323575*183383225+1 ≡ 0 [MOD 294798592] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 294798592 74323575 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have v := Nat.mod_add_div M 294798592
    rw [rem] at v
    have inRange : M / 294798592 < 179*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 294798592)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 74323575*(179*256*294798592)))
    have check := residueCheck _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) sigma
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [pref1] at he
    have left : 3 ∣ 2*(74323575*127^1*M) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (by decide) _) _
    have all : 3 ∣ 2*(74323575*127^1*M)+2 := by
      rw [he]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 3 ∣ 2) ((Nat.dvd_add_iff_right left).mpr all)
  · rw [pref2] at he
    have left : 5 ∣ 2*(74323575*127^2*M) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (by decide) _) _
    have all : 5 ∣ 2*(74323575*127^2*M)+2 := by
      rw [he]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 5 ∣ 2) ((Nat.dvd_add_iff_right left).mpr all)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have eq1 : 2 = e1 := g1 rfl
  subst e1
  have eq2 : 2 = e2 := g2 rfl
  subst e2
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  intro n hn hw hd
  have en : n = 74323575*(127^b*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (b := b) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
