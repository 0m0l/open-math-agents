import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-
Formal verification by Astra 6.3 Medium. Fang proved the odd weird bound
(arXiv:2207.12906). A maximal band of divisor sums covers all excesses
at least nineteen. The two gaps six and eighteen force explicit congruences
for the product of the four remaining prime powers. A finite sieve tests
these progressions using the exact local divisor-sum factors.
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
    (rel : B*M = A*7) (cop : A.Coprime 7)
    (mx : bounded W M) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (base : 143 ≤ wt b) (wi : K+2*L ≤ wt b)
    (cap : 2*B+7*L ≤ 7*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*7+E = sig (A*7) → hits b E)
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
  have he : 2*A*7+E = sig (A*7) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 7 = 8 by decide] at val
  have defA := sig_def np (by decide : 1 < 7) (show A*7 ∣ B*M by rw [rel]) defi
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

private def tiny : ℕ := 2942626865402493898331284542303571951088352644057408163982241834590761494552755795081340947570555476723564832943786222982984870085996747879272304344859483158326560985889390
private def wide : ℕ := 21726265307940260354290263238873249474212130294755733990048227099093040859838092981578807975609715293274300814377635515768568112443908171602970195400747128049202305284244932719640015102961657468780594928281139753361474551582562835324036242709859930993559829564534894728158933467711495004773525312202842894864877944138273510471933839069543159211319503283478998694962317468406848559678569497501563061293716459598617559089937396045961014246030854602434802165603802981343295730854577062846381433690435917331832390125615447999516483833898999892325464206257628934101839000706162315215658698657216510542539048688764454853798770224258625139336809139376811193542234176115995055329476704876392886470473099147564176602179902371101325274943532529624963464928715354706776031587942709515052344257015425099012348122880786763811517846655108689886507423372005650941225939783948622455325613674933234216640132014166545925277037754059019416431171289647335098229730595477717768781123846209659455738205945476896168813475969796926428102570206159049372317967510198819576696364449009997776865331140606221545483098328163208402781565034780653795354870247480414745161444476407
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
    ∀ p : Fin 3116, 423 ≤ p.val → Nat.Prime p.val → p.val ∣ wide := pa_sound (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cleanPrimes {M : ℕ} (rough : ∀ p : ℕ, p.Prime → p ∣ M → 423 ≤ p) :
    Nat.gcd M tiny = 1 := by
  have step (xs : List ℕ) (h : ∀ x ∈ xs, Nat.Prime x ∧ x < 423) :
      Nat.Coprime M xs.prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons,Nat.coprime_mul_iff_right]
      obtain ⟨hp,lt⟩ := h x (List.mem_cons_self ..)
      exact ⟨(hp.coprime_iff_not_dvd.mpr (fun dv => lt.not_ge (rough x hp dv))).symm,
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩
  exact step [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] (by decide +kernel)

private lemma shifted {E Y F B A a step j off k : ℕ}
    (hb : blocks E Y F B A (a+step*off) step k = true)
    (lo : off ≤ j) (hi : j < off+k*256) :
    probe E Y F B A (a+step*j) = true := by
  have hh := checkedBlocks hb (j-off) (by omega)
  rwa [add_assoc,← mul_add,Nat.add_sub_of_le lo] at hh


private def prim0 : ℕ := 16185471480346829535082434416150170245634332834865327534260777382856305016545234810061746441697842657156612581268380815956024790979842949772076966384209038216981937245062455324793924993068783004624258465113895458255384124148338049036549028057282772714830124463243259949311089896151742810017582077440723596244169245068575389160285667543207134412362131585342459853252244376280553271182224279772623921779351914706578513010078391741080752026358409466438868772646845079861456651966417810187344103140945631692027394905021773008591600968880049760391102906502406862707541497648295386599703955202376016086020487544109178142681656710748269
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes0 :
    ∀ p : Fin 1892, 423 ≤ p.val → Nat.Prime p.val → p.val ∣ prim0 := pa_sound (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg0_0 : blocks 6 423 155886720 78287391 prim0 (3325470307+3741281280*0) 3741281280 14 = true := by decide +kernel

private lemma check0 (k : ℕ) (hk : k < 14*256) : probe 6 423 155886720 78287391 prim0 (3325470307+3741281280*k) = true := by
  exact shifted (off := 0) seg0_0 (by omega) (by omega)

private def prim1 : ℕ := 16185471480346829535082434416150170245634332834865327534260777382856305016545234810061746441697842657156612581268380815956024790979842949772076966384209038216981937245062455324793924993068783004624258465113895458255384124148338049036549028057282772714830124463243259949311089896151742810017582077440723596244169245068575389160285667543207134412362131585342459853252244376280553271182224279772623921779351914706578513010078391741080752026358409466438868772646845079861456651966417810187344103140945631692027394905021773008591600968880049760391102906502406862707541497648295386599703955202376016086020487544109178142681656710748269
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes1 :
    ∀ p : Fin 1892, 423 ≤ p.val → Nat.Prime p.val → p.val ∣ prim1 := pa_sound (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg1_0 : blocks 18 423 155886720 78287391 prim1 (831056681+1247093760*0) 1247093760 32 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg1_32 : blocks 18 423 155886720 78287391 prim1 (831056681+1247093760*8192) 1247093760 9 = true := by decide +kernel

private lemma check1 (k : ℕ) (hk : k < 41*256) : probe 18 423 155886720 78287391 prim1 (831056681+1247093760*k) = true := by
  by_cases lt0 : k < 8192
  · exact shifted (off := 0) seg1_0 (by omega) (by omega)
  exact shifted (off := 8192) seg1_32 (by omega) (by omega)

private def prim2 : ℕ := 1328125236229292026768067594825059369636596410381286894105422343662522381251844421807768229259517500617077613270586994878608579354390223
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primes2 :
    ∀ p : Fin 740, 423 ≤ p.val → Nat.Prime p.val → p.val ∣ prim2 := pa_sound (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma seg2_0 : blocks 18 423 6706671840 3366357813 prim2 (4026241787+5961486080*0) 5961486080 1 = true := by decide +kernel

private lemma check2 (k : ℕ) (hk : k < 1*256) : probe 18 423 6706671840 3366357813 prim2 (4026241787+5961486080*k) = true := by
  exact shifted (off := 0) seg2_0 (by omega) (by omega)
set_option maxHeartbeats 3500000 in
private lemma fourResidues : ∀ a b c d : Fin 9,
    a.val % 3 ≠ 0 → b.val % 3 ≠ 0 → c.val % 3 ≠ 0 → d.val % 3 ≠ 0 →
    (((1+a.val)*(1+b.val)*(1+c.val)*(1+d.val))%9 = 1 → (a.val*b.val*c.val*d.val)%9 = 7) ∧
    (((1+a.val)*(1+b.val)*(1+c.val)*(1+d.val))%9 = 3 → (a.val*b.val*c.val*d.val)%9%3 = 2) := by
  decide +kernel

private lemma sumRule {a b c d : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 3 < a) (hb : 3 < b) (hc : 3 < c) (hd : 3 < d) :
    (((1+a)*(1+b)*(1+c)*(1+d))%9 = 1 → (a*b*c*d)%9 = 7) ∧
    (((1+a)*(1+b)*(1+c)*(1+d))%9 = 3 → (a*b*c*d)%3 = 2) := by
  let t (n : ℕ) : Fin 9 := ⟨n%9,Nat.mod_lt _ (by decide)⟩
  have unit (p : ℕ) (pr : p.Prime) (hp : 3 < p) : (t p).val % 3 ≠ 0 := by
    change p%9%3 ≠ 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h := fourResidues (t a) (t b) (t c) (t d) (unit a pa ha) (unit b pb hb)
    (unit c pc hc) (unit d pd hd)
  have modp (n : ℕ) : (t n).val ≡ n [MOD 9] := Nat.mod_mod _ _
  have m : ((t a).val*(t b).val*(t c).val*(t d).val)%9 = (a*b*c*d)%9 :=
    (((modp a).mul (modp b)).mul (modp c)).mul (modp d)
  have m1 (n : ℕ) : 1+(t n).val ≡ 1+n [MOD 9] := (modp n).add_left 1
  have s : ((1+(t a).val)*(1+(t b).val)*(1+(t c).val)*(1+(t d).val))%9 =
      ((1+a)*(1+b)*(1+c)*(1+d))%9 := (((m1 a).mul (m1 b)).mul (m1 c)).mul (m1 d)
  rw [m,s,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at h
  exact h

private lemma sumRule6 {M t : ℕ} (he : 2*78287391*M+6 = 155886720*t) : t%9 = 1 := by omega
private lemma sumRule18 {M t : ℕ} (he : 2*78287391*M+18 = 155886720*t) : t%9 = 3 := by omega

private def start : Finset ℕ := {1,3,7,9,13,19,21,27,39,43}
set_option maxHeartbeats 2000000 in
private lemma initial : band start 19 := by
  intro i lo hi
  change i+19 ≤ 182 at hi
  have top : i ≤ 163 := by omega
  interval_cases i
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{7,13},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{9,13},by decide,by decide⟩
  · exact ⟨{3,7,13},by decide,by decide⟩
  · exact ⟨{3,21},by decide,by decide⟩
  · exact ⟨{3,9,13},by decide,by decide⟩
  · exact ⟨{7,19},by decide,by decide⟩
  · exact ⟨{27},by decide,by decide⟩
  · exact ⟨{9,19},by decide,by decide⟩
  · exact ⟨{7,9,13},by decide,by decide⟩
  · exact ⟨{9,21},by decide,by decide⟩
  · exact ⟨{3,9,19},by decide,by decide⟩
  · exact ⟨{13,19},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{13,21},by decide,by decide⟩
  · exact ⟨{7,9,19},by decide,by decide⟩
  · exact ⟨{9,27},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{3,7,9,19},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{19,21},by decide,by decide⟩
  · exact ⟨{9,13,19},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{1,43},by decide,by decide⟩
  · exact ⟨{1,3,9,13,19},by decide,by decide⟩
  · exact ⟨{19,27},by decide,by decide⟩
  · exact ⟨{7,19,21},by decide,by decide⟩
  · exact ⟨{21,27},by decide,by decide⟩
  · exact ⟨{9,19,21},by decide,by decide⟩
  · exact ⟨{7,43},by decide,by decide⟩
  · exact ⟨{3,21,27},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{13,19,21},by decide,by decide⟩
  · exact ⟨{1,13,19,21},by decide,by decide⟩
  · exact ⟨{9,19,27},by decide,by decide⟩
  · exact ⟨{13,43},by decide,by decide⟩
  · exact ⟨{9,21,27},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{13,19,27},by decide,by decide⟩
  · exact ⟨{21,39},by decide,by decide⟩
  · exact ⟨{13,21,27},by decide,by decide⟩
  · exact ⟨{19,43},by decide,by decide⟩
  · exact ⟨{3,21,39},by decide,by decide⟩
  · exact ⟨{21,43},by decide,by decide⟩
  · exact ⟨{7,19,39},by decide,by decide⟩
  · exact ⟨{27,39},by decide,by decide⟩
  · exact ⟨{19,21,27},by decide,by decide⟩
  · exact ⟨{9,13,19,27},by decide,by decide⟩
  · exact ⟨{9,21,39},by decide,by decide⟩
  · exact ⟨{27,43},by decide,by decide⟩
  · exact ⟨{13,19,39},by decide,by decide⟩
  · exact ⟨{1,13,19,39},by decide,by decide⟩
  · exact ⟨{13,21,39},by decide,by decide⟩
  · exact ⟨{7,19,21,27},by decide,by decide⟩
  · exact ⟨{9,27,39},by decide,by decide⟩
  · exact ⟨{9,19,21,27},by decide,by decide⟩
  · exact ⟨{13,21,43},by decide,by decide⟩
  · exact ⟨{7,13,19,39},by decide,by decide⟩
  · exact ⟨{19,21,39},by decide,by decide⟩
  · exact ⟨{13,19,21,27},by decide,by decide⟩
  · exact ⟨{1,13,19,21,27},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{19,21,43},by decide,by decide⟩
  · exact ⟨{9,13,19,43},by decide,by decide⟩
  · exact ⟨{19,27,39},by decide,by decide⟩
  · exact ⟨{7,19,21,39},by decide,by decide⟩
  · exact ⟨{21,27,39},by decide,by decide⟩
  · exact ⟨{9,19,21,39},by decide,by decide⟩
  · exact ⟨{19,27,43},by decide,by decide⟩
  · exact ⟨{3,21,27,39},by decide,by decide⟩
  · exact ⟨{21,27,43},by decide,by decide⟩
  · exact ⟨{13,19,21,39},by decide,by decide⟩
  · exact ⟨{1,13,19,21,39},by decide,by decide⟩
  · exact ⟨{9,19,27,39},by decide,by decide⟩
  · exact ⟨{13,39,43},by decide,by decide⟩
  · exact ⟨{9,21,27,39},by decide,by decide⟩
  · exact ⟨{3,9,19,27,39},by decide,by decide⟩
  · exact ⟨{13,19,27,39},by decide,by decide⟩
  · exact ⟨{7,13,19,21,39},by decide,by decide⟩
  · exact ⟨{13,21,27,39},by decide,by decide⟩
  · exact ⟨{19,39,43},by decide,by decide⟩
  · exact ⟨{13,19,27,43},by decide,by decide⟩
  · exact ⟨{21,39,43},by decide,by decide⟩
  · exact ⟨{13,21,27,43},by decide,by decide⟩
  · exact ⟨{7,13,19,27,39},by decide,by decide⟩
  · exact ⟨{19,21,27,39},by decide,by decide⟩
  · exact ⟨{9,13,19,27,39},by decide,by decide⟩
  · exact ⟨{7,19,39,43},by decide,by decide⟩
  · exact ⟨{27,39,43},by decide,by decide⟩
  · exact ⟨{19,21,27,43},by decide,by decide⟩
  · exact ⟨{9,13,19,27,43},by decide,by decide⟩
  · exact ⟨{9,21,39,43},by decide,by decide⟩
  · exact ⟨{7,19,21,27,39},by decide,by decide⟩
  · exact ⟨{13,19,39,43},by decide,by decide⟩
  · exact ⟨{9,19,21,27,39},by decide,by decide⟩
  · exact ⟨{13,21,39,43},by decide,by decide⟩
  · exact ⟨{7,19,21,27,43},by decide,by decide⟩
  · exact ⟨{9,27,39,43},by decide,by decide⟩
  · exact ⟨{13,19,21,27,39},by decide,by decide⟩
  · exact ⟨{1,13,19,21,27,39},by decide,by decide⟩
  · exact ⟨{7,13,19,39,43},by decide,by decide⟩
  · exact ⟨{19,21,39,43},by decide,by decide⟩
  · exact ⟨{13,19,21,27,43},by decide,by decide⟩
  · exact ⟨{1,13,19,21,27,43},by decide,by decide⟩
  · exact ⟨{9,13,21,39,43},by decide,by decide⟩
  · exact ⟨{7,13,19,21,27,39},by decide,by decide⟩
  · exact ⟨{1,7,13,19,21,27,39},by decide,by decide⟩
  · exact ⟨{19,27,39,43},by decide,by decide⟩
  · exact ⟨{7,19,21,39,43},by decide,by decide⟩
  · exact ⟨{21,27,39,43},by decide,by decide⟩
  · exact ⟨{9,19,21,39,43},by decide,by decide⟩
  · exact ⟨{9,13,19,21,27,43},by decide,by decide⟩
  · exact ⟨{3,21,27,39,43},by decide,by decide⟩
  · exact ⟨{3,9,19,21,39,43},by decide,by decide⟩
  · exact ⟨{13,19,21,39,43},by decide,by decide⟩
  · exact ⟨{1,13,19,21,39,43},by decide,by decide⟩
  · exact ⟨{9,19,27,39,43},by decide,by decide⟩
  · exact ⟨{7,9,19,21,39,43},by decide,by decide⟩
  · exact ⟨{9,21,27,39,43},by decide,by decide⟩
  · exact ⟨{3,9,19,27,39,43},by decide,by decide⟩
  · exact ⟨{13,19,27,39,43},by decide,by decide⟩
  · exact ⟨{7,13,19,21,39,43},by decide,by decide⟩
  · exact ⟨{13,21,27,39,43},by decide,by decide⟩
  · exact ⟨{9,13,19,21,39,43},by decide,by decide⟩
  · exact ⟨{3,7,13,19,21,39,43},by decide,by decide⟩
  · exact ⟨{7,9,21,27,39,43},by decide,by decide⟩
  · exact ⟨{3,9,13,19,21,39,43},by decide,by decide⟩
  · exact ⟨{7,13,19,27,39,43},by decide,by decide⟩
  · exact ⟨{19,21,27,39,43},by decide,by decide⟩
  · exact ⟨{9,13,19,27,39,43},by decide,by decide⟩
  · exact ⟨{7,9,13,19,21,39,43},by decide,by decide⟩
  · exact ⟨{9,13,21,27,39,43},by decide,by decide⟩
  · exact ⟨{3,9,13,19,27,39,43},by decide,by decide⟩
  · exact ⟨{3,7,9,13,19,21,39,43},by decide,by decide⟩
  · exact ⟨{3,9,13,21,27,39,43},by decide,by decide⟩
  · exact ⟨{7,19,21,27,39,43},by decide,by decide⟩
  · exact ⟨{7,9,13,19,27,39,43},by decide,by decide⟩
  · exact ⟨{9,19,21,27,39,43},by decide,by decide⟩
  · exact ⟨{7,9,13,21,27,39,43},by decide,by decide⟩
  · exact ⟨{3,7,9,13,19,27,39,43},by decide,by decide⟩
  · exact ⟨{3,9,19,21,27,39,43},by decide,by decide⟩
  · exact ⟨{13,19,21,27,39,43},by decide,by decide⟩
  · exact ⟨{1,13,19,21,27,39,43},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 7, 9, 13, 19, 21, 27, 39, 43, 57, 63, 81, 91, 117, 129, 133, 169, 171, 189, 247, 273, 301, 351, 387, 399, 507, 513, 559, 567, 741, 817, 819, 903, 1053, 1161, 1183, 1197, 1521, 1539, 1677, 1729, 2223, 2451, 2457, 2709, 3211, 3483, 3549, 3591, 3913, 4563, 5031, 5187, 5719, 6669, 7267, 7353, 7371, 8127, 9633, 10621, 10647, 10773, 11739, 13689, 15093, 15561, 17157, 20007, 21801, 22059, 22477, 24381, 28899, 31863, 31941, 35217, 45279, 46683, 50869, 51471, 65403, 66177, 67431, 74347, 86697, 95589, 95823, 105651, 138073, 140049, 152607, 154413, 196209, 202293, 223041, 260091, 286767, 316953, 414219, 457821, 463239, 588627, 606879, 669123, 860301, 966511, 1242657, 1373463, 1820637, 2007369, 2899533, 3727971, 4120389, 6022107, 8698599, 11183913, 26095797]
set_option maxRecDepth 6000 in
private lemma verified : testChain 78287391 38 19 77599329 0 0 divisorsList := by decide
private def geo (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo r k + r^(k+1)
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) : sig (q^a) = geo q a := by
  rw [show sig (q^a) = ∑ v ∈ range (a+1), q^v from Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction a with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ,ih,geo]


private def D (b c : ℕ) := 78287391*(19^b*43^c)
private def F (b c : ℕ) := 121*8*183*geo 19 (1+b)*geo 43 (1+c)
private lemma sigD (b c : ℕ) : sig (D b c) = F b c := by
  rw [show D b c = 3^4*7^1*13^2*19^(1+b)*43^(1+c) by unfold D; rw [pow_add,pow_add]; ring]
  have cp4 : Nat.Coprime (3^4*7^1*13^2*19^(1+b)) (43^(1+c)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(by decide : Nat.Coprime 3 43).pow_left _,(by decide : Nat.Coprime 7 43).pow_left _⟩,(by decide : Nat.Coprime 13 43).pow_left _⟩,(by decide : Nat.Coprime 19 43).pow_left _⟩
  rw [sig_mul cp4]
  have cp3 : Nat.Coprime (3^4*7^1*13^2) (19^(1+b)) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨(by decide : Nat.Coprime 3 19).pow_left _,(by decide : Nat.Coprime 7 19).pow_left _⟩,(by decide : Nat.Coprime 13 19).pow_left _⟩
  rw [sig_mul cp3]
  have cp2 : Nat.Coprime (3^4*7^1) (13^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨(by decide : Nat.Coprime 3 13).pow_left _,(by decide : Nat.Coprime 7 13).pow_left _⟩
  rw [sig_mul cp2]
  have cp1 : Nat.Coprime (3^4) (7^1) := by
    apply Nat.Coprime.pow_right
    exact (by decide : Nat.Coprime 3 7).pow_left _
  rw [sig_mul cp1]
  rw [pp (by decide : Nat.Prime 3), pp (by decide : Nat.Prime 7), pp (by decide : Nat.Prime 13), pp (by decide : Nat.Prime 19), pp (by decide : Nat.Prime 43)]
  rfl

private def choices (b c E : ℕ) : Prop := (b = 0 ∧ c = 0 ∧ E = 6) ∨ (b = 0 ∧ c = 0 ∧ E = 18) ∨ (b = 0 ∧ c = 1 ∧ E = 18)
private instance (b c E : ℕ) : Decidable (choices b c E) := by unfold choices; infer_instance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma viable : ∀ b : Fin 1, ∀ c : Fin 3, ∀ E : Fin 19,
    (E.val = 6 ∨ E.val = 18) → D b c*32015587041 < 10^21 →
    Nat.gcd (2*D b c) (F b c) ∣ E.val → choices b c E := by
  decide +kernel

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 423 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (bound : a0+a1+a2+a3 ≤ 4) :
    16 ∣ sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3) := by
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
      · by_cases h3 : a3 = 1
        · exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tw0 h0) (tw1 h1)) (tw2 h2)) (tw3 h3))
        clear tw0 tw1 tw2 tw3
        omega
      clear tw0 tw1 tw2 tw3
      omega
    clear tw0 tw1 tw2 tw3
    omega
  clear tw0 tw1 tw2 tw3
  omega

set_option maxHeartbeats 3500000 in
private lemma solve {b c : ℕ} (hb0 : b = 0)  {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 423 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 78287391*((19^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (78287391*((19^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (78287391*((19^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 78287391*((19^b*43^c)*M) < 10^21 at total
  have hn : 78287391*M < 10^21 := (Nat.mul_le_mul_left 78287391
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 19^b*43^c))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 423 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 78287391 p0 := by
    rw [show 78287391 = 3^4*7^1*13^2*19^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 423 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 78287391 p1 := by
    rw [show 78287391 = 3^4*7^1*13^2*19^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 423 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 78287391 p2 := by
    rw [show 78287391 = 3^4*7^1*13^2*19^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 423 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 78287391 p3 := by
    rw [show 78287391 = 3^4*7^1*13^2*19^1*43^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 7) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 13) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)).pow_left 1⟩,((Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 78287391 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 75686967*p3 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3)
  have mx : bounded 2042086 M := (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 2042086) a0) (bound_pwr P1 (by omega : p1 ≤ 2042086) a1)) (bound_pwr P2 (by omega : p2 ≤ 2042086) a2)) (bound_pwr P3 (by omega : p3 ≤ 2042086) a3))
  have mlow : 32015587041 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3)
  have lt : D b c*32015587041 < 10^21 := by
    rw [← mul_assoc] at total
    exact (Nat.mul_le_mul_left _ mlow).trans_lt total
  have lim : 19^b*43^c ≤ 398 := by unfold D at lt; omega
  have hb : b < 1 := by omega
  have hc : c < 3 := by
    by_contra! h
    have t := Nat.mul_le_mul (by positivity : 0 < 19^b) (Nat.pow_le_pow_right (by decide : 0 < 43) h)
    omega
  have cross : Nat.Coprime (D b c) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,Nat.coprime_mul_iff_left.mpr ⟨(cp.of_dvd_left (by decide : 19 ∣ 78287391)).pow_left b,
       (cp.of_dvd_left (by decide : 43 ∣ 78287391)).pow_left c⟩⟩
  have rel : 78287391*((19^b*43^c)*M) = 11183913*((19^b*43^c)*M)*7 := by ring
  have cop : Nat.Coprime (11183913*((19^b*43^c)*M)) 7 := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨by decide,⟨⟨(by decide : Nat.Coprime 19 7).pow_left _,
      (by decide : Nat.Coprime 43 7).pow_left _⟩,(cp.of_dvd_left (by decide : 7 ∣ 78287391)).symm⟩⟩
  have mx' := bound_prod (bound_prod (bound_pwr (by decide : Nat.Prime 19) (by decide : 19 ≤ 2042086) b)
    (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 2042086) c)) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 423 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have high2 : p1 ≤ 3115 := by
    by_contra! h
    have top : 423*3116*3116*3116 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 3116 ≤ p1^a1)) (by omega : 3116 ≤ p2^a2)) (by omega : 3116 ≤ p3^a3))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 78287391*(423*3116*3116*3116))) ((Nat.mul_le_mul_left 78287391 top).trans_lt hn)
  have gw : 423^2 ≤ Nat.gcd M wide := by
    have d : p0*p1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) _) _
    have ap0 : p0 ∣ wide := widePrimes ⟨p0,by omega⟩ l0 P0
    have ap1 : p1 ∣ wide := widePrimes ⟨p1,by omega⟩ (by change 423 ≤ p1; omega) P1
    have cp0 := (Nat.coprime_primes P0 P1).mpr (by omega)
    have ap := cp0.mul_dvd_of_dvd_of_dvd ap0 ap1
    have mp : 0 < M := by unfold M; positivity
    exact (Nat.mul_le_mul l0 (by omega : 423 ≤ p1)).trans
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
  have bound : a0+a1+a2+a3 ≤ 4 := by
    by_contra! h
    have low : 423^5 ≤ 423^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 423^5 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 423 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 423 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 423 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 423 ≤ p3) a3))
    omega
  have divM : 16 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  have rule : (sig M%9 = 1 → M%9 = 7) ∧ (sig M%9 = 3 → M%3 = 2) := by
    have h0 : a0 = 1 := by omega
    have h1 : a1 = 1 := by omega
    have h2 : a2 = 1 := by omega
    have h3 : a3 = 1 := by omega
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1,h0,h1,h2,h3]
    simp only [pow_one,sig_prime P0,sig_prime P1,sig_prime P2,sig_prime P3]
    exact sumRule P0 P1 P2 P3 (by omega) (by omega) (by omega) (by omega)
  refine concludeBand rel cop mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 78287391] at he
  change 2*(D b c*M)+E = sig (D b c*M) at he
  rw [sig_mul cross,sigD,← mul_assoc] at he
  have ev : 6 ∣ E := by
    have left : 6 ∣ 2*D b c*M := by
      apply dvd_mul_of_dvd_left
      unfold D
      rw [← mul_assoc 2 78287391]
      exact dvd_mul_of_dvd_left (by decide : 6 ∣ 2*78287391) _
    have sum6 : 6 ∣ 2*D b c*M+E := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    exact (Nat.dvd_add_iff_right left).mpr sum6
  by_cases ne : E = 12
  · subst E; exact ⟨{3,9},by decide,by decide⟩
  exfalso
  have eq : E = 6 ∨ E = 18 := by omega
  have dv : Nat.gcd (2*D b c) (F b c) ∣ E := by
    have left : Nat.gcd (2*D b c) (F b c) ∣ 2*D b c*M :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have all : Nat.gcd (2*D b c) (F b c) ∣ 2*D b c*M+E := by
      rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_iff_right left).mpr all
  have choice : choices b c E := viable ⟨b,hb⟩ ⟨c,hc⟩ ⟨E,lo⟩ eq lt dv
  clear dv
  rw [← mul_assoc] at total
  change D b c*M < 10^21 at total
  unfold choices at choice
  rcases choice with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show D 0 0 = 78287391 by decide] at total he
    rw [show F 0 0 = 155886720 by decide] at he
    have rem1 : M % 415697920 = 415584867 := by
      have h : 26095797*M+1 ≡ 0 [MOD 415697920] := by
        change (26095797*M+1)%415697920 = 0%415697920
        obtain ⟨k,hk⟩ := divM
        have e : 26095797*M+1 = 415697920*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26095797*415584867+1 ≡ 0 [MOD 415697920] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 415697920 26095797 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have rem : M % 3741281280 = 3325470307 := by
      have h : M ≡ 3325470307 [MOD 9*415697920] := by
        apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 415697920)).mp
        exact ⟨rule.1 (sumRule6 he),rem1⟩
      exact h
    clear rem1
    have high : p0 ≤ 1891 := by
      clear rem he
      by_contra! h
      have top : 1892^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1892 ≤ p0^a0) (by omega : 1892 ≤ p1^a1)) (by omega : 1892 ≤ p2^a2)) (by omega : 1892 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 78287391*1892^4)) ((Nat.mul_le_mul_left 78287391 top).trans_lt total)
    have g : 423 ≤ Nat.gcd M prim0 := by
      clear rem he
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim0 := primes0 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 3741281280
    rw [rem] at v
    have inRange : M / 3741281280 < 14*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3741281280)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 78287391*(14*256*3741281280)))
    have check := check0 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) he
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [show D 0 0 = 78287391 by decide] at total he
    rw [show F 0 0 = 155886720 by decide] at he
    have rem1 : M % 415697920 = 415358761 := by
      have h : 26095797*M+3 ≡ 0 [MOD 415697920] := by
        change (26095797*M+3)%415697920 = 0%415697920
        obtain ⟨k,hk⟩ := divM
        have e : 26095797*M+3 = 415697920*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 26095797*415358761+3 ≡ 0 [MOD 415697920] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 415697920 26095797 = 1)
        (Nat.ModEq.add_right_cancel' 3 (h.trans h'.symm))
    have rem : M % 1247093760 = 831056681 := by
      have h : M ≡ 831056681 [MOD 3*415697920] := by
        apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 415697920)).mp
        exact ⟨rule.2 (sumRule18 he),rem1⟩
      exact h
    clear rem1
    have high : p0 ≤ 1891 := by
      clear rem he
      by_contra! h
      have top : 1892^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1892 ≤ p0^a0) (by omega : 1892 ≤ p1^a1)) (by omega : 1892 ≤ p2^a2)) (by omega : 1892 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 78287391*1892^4)) ((Nat.mul_le_mul_left 78287391 top).trans_lt total)
    have g : 423 ≤ Nat.gcd M prim1 := by
      clear rem he
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim1 := primes1 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 1247093760
    rw [rem] at v
    have inRange : M / 1247093760 < 41*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1247093760)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 78287391*(41*256*1247093760)))
    have check := check1 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) he
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [show D 0 1 = 3366357813 by decide] at total he
    rw [show F 0 1 = 6706671840 by decide] at he
    have rem : M % 5961486080 = 4026241787 := by
      have h : 374039757*M+1 ≡ 0 [MOD 5961486080] := by
        change (374039757*M+1)%5961486080 = 0%5961486080
        obtain ⟨k,hk⟩ := divM
        have e : 374039757*M+1 = 5961486080*k := by linarith only [he,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 374039757*4026241787+1 ≡ 0 [MOD 5961486080] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5961486080 374039757 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have high : p0 ≤ 739 := by
      clear rem he
      by_contra! h
      have top : 740^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 740 ≤ p0^a0) (by omega : 740 ≤ p1^a1)) (by omega : 740 ≤ p2^a2)) (by omega : 740 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 3366357813*740^4)) ((Nat.mul_le_mul_left 3366357813 top).trans_lt total)
    have g : 423 ≤ Nat.gcd M prim2 := by
      clear rem he
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim2 := primes2 ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have v := Nat.mod_add_div M 5961486080
    rw [rem] at v
    have inRange : M / 5961486080 < 1*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 5961486080)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 3366357813*(1*256*5961486080)))
    have check := check2 _ inRange
    rw [v] at check
    have a := safe rough g gw (cleanPrimes rough) he
    rw [a] at check
    exact Bool.false_ne_true check
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have eq0 : 4 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 2 = e2 := g2 rfl
  subst e2
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h4
  have eq3 : 1 = 1+b := g3 rfl
  have hb0 : b = 0 := by omega
  intro n hn hw hd
  have en : n = 78287391*((19^b*43^c)*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (b:=b) (c:=c) hb0 l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
