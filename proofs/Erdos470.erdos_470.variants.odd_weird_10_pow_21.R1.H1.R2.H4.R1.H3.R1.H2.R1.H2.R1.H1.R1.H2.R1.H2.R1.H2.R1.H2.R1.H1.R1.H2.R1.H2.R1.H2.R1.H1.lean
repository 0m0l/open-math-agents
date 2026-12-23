import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-
Formal verification by Astra 6.3 Medium. Fang established the odd weird
number bound (arXiv:2207.12906). For this leaf the team's maximal
divisor-band argument leaves only excess 30. That equation forces the
tail into a single residue class. Three distinct primes from the tail
divide the primorial over the specified interval. For each surviving
residue, the first four prime factors give a further divisibility test.
The last fixed prime may occur once, twice, or three times. Each exponent
has its own residue test or direct divisibility obstruction. All sieve computations are reduced in the kernel.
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

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp ?_ ds cert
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
    (rel : B*M = A*5) (cop : A.Coprime 5) (d3 : 3 ∣ A)
    (mx : bounded W M) (step : K*W+2*L ≤ S)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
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

private def rejectFactor (Y F B v p : ℕ) : Bool :=
  decide (1 < p ∧ (p < Y ∨ (v%(p*p) ≠ 0 ∧ (2*B*v+30)%(F*(p+1)) ≠ 0) ∨
    (v%(p*p)=0 ∧ v%(p*p*p) ≠ 0 ∧ (2*B*v+30)%(F*(1+p+p*p)) ≠ 0)))

private def probe (Y F B A v : ℕ) : Bool :=
  let d := v.minFac
  let e := (v/d).minFac
  let f := (v/d/e).minFac
  let g := (v/d/e/f).minFac
  decide (Nat.gcd v A < Y^3) || rejectFactor Y F B v d || rejectFactor Y F B v e ||
    rejectFactor Y F B v f || rejectFactor Y F B v g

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
    (g : Y^3 ≤ Nat.gcd M A) (sigma : 2*B*M+30 = F*sig M) :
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
  have d := passes M (dvd_refl M)
  have e := passes (M/M.minFac) (Nat.div_dvd_of_dvd (Nat.minFac_dvd M))
  let d1 := M/M.minFac
  let d2 := d1/d1.minFac
  let d3 := d2/d2.minFac
  have dv1 : d1 ∣ M := Nat.div_dvd_of_dvd (Nat.minFac_dvd _)
  have dv2 : d2 ∣ M := dvd_trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) dv1
  have dv3 : d3 ∣ M := dvd_trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) dv2
  have f := passes d2 dv2
  have k := passes d3 dv3
  simp only [d3,d2,d1] at f k
  simp [probe,d,e,f,k,not_lt.mpr g]

private lemma prodLower {x y z t M A L : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (lo : L ≤ x) (xy : x+2 ≤ y) (yz : y+2 ≤ z)
    (mp : 0 < M) (dvd : x*y*z ∣ M) (bound : z ≤ t)
    (ap : ∀ p : Fin (t+1), L ≤ p.val → Nat.Prime p.val → p.val ∣ A) :
    L^3 ≤ Nat.gcd M A := by
  have dx : x ∣ A := ap ⟨x,by omega⟩ lo px
  have dy : y ∣ A := ap ⟨y,by omega⟩ (by change L ≤ y; omega) py
  have dz : z ∣ A := ap ⟨z,by omega⟩ (by change L ≤ z; omega) pz
  have cxy := (Nat.coprime_primes px py).mpr (by omega)
  have cz : Nat.Coprime (x*y) z := Nat.coprime_mul_iff_left.mpr ⟨
    (Nat.coprime_primes px pz).mpr (by omega),(Nat.coprime_primes py pz).mpr (by omega)⟩
  have dd := cz.mul_dvd_of_dvd_of_dvd (cxy.mul_dvd_of_dvd_of_dvd dx dy) dz
  have mg := Nat.dvd_gcd dvd dd
  have l : L^3 ≤ x*y*z := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul lo (by omega)) (by omega)
  exact l.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left A mp) mg)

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

private def smallFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]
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

private def prim : ℕ := 12724472905651446496028566150459702892246445945726207833328011271947496533939840533966698691319901581134989177850564692306263086437867085587462833015766941968386431556522977692814458957994424765513075709486783964190533583585730455585634597415515573052140012744529279091809092526381858043135828577647848234332211404377441274803677091581078574362761727750905948848700405305895405264888006676029887842052530409750428210701086437078341029407866691759980691605882604408935633067551049675868515441601846269870489345379246511875536444391934276449918299723109783953702342579
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primesInInterval :
    ∀ p : Fin 1401, 45 ≤ p.val → Nat.Prime p.val → p.val ∣ prim := pa_sound (by decide +kernel)

private lemma shifted {Y F B A a step j off k : ℕ}
    (hb : blocks Y F B A (a+step*off) step k = true)
    (lo : off ≤ j) (hi : j < off+k*256) :
    probe Y F B A (a+step*j) = true := by
  have hh := checkedBlocks hb (j-off) (by omega)
  rwa [add_assoc,← mul_add,Nat.add_sub_of_le lo] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment0 : blocks 45 397393920 202489365 prim (101584237+105971712*0) 105971712 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment32 : blocks 45 397393920 202489365 prim (101584237+105971712*8192) 105971712 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment64 : blocks 45 397393920 202489365 prim (101584237+105971712*16384) 105971712 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment96 : blocks 45 397393920 202489365 prim (101584237+105971712*24576) 105971712 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment128 : blocks 45 397393920 202489365 prim (101584237+105971712*32768) 105971712 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment160 : blocks 45 397393920 202489365 prim (101584237+105971712*40960) 105971712 23 = true := by
  decide +kernel

private lemma residueCheck (j : ℕ) (hj : j < 183*256) : probe 45 397393920 202489365 prim (101584237+105971712*j) = true := by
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

private def start : Finset ℕ := {1,3,5,13,15,19,31,39,41}
set_option maxHeartbeats 1800000 in
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 167 at hi
  have top : i ≤ 136 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{13,19},by decide,by decide⟩
  · exact ⟨{5,13,15},by decide,by decide⟩
  · exact ⟨{15,19},by decide,by decide⟩
  · exact ⟨{3,13,19},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{5,13,19},by decide,by decide⟩
  · exact ⟨{1,5,13,19},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{1,3,39},by decide,by decide⟩
  · exact ⟨{13,31},by decide,by decide⟩
  · exact ⟨{1,13,31},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{13,15,19},by decide,by decide⟩
  · exact ⟨{1,13,15,19},by decide,by decide⟩
  · exact ⟨{5,13,31},by decide,by decide⟩
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{5,15,31},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{3,19,31},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{5,19,31},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{5,13,39},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{13,15,31},by decide,by decide⟩
  · exact ⟨{19,41},by decide,by decide⟩
  · exact ⟨{3,19,39},by decide,by decide⟩
  · exact ⟨{3,13,15,31},by decide,by decide⟩
  · exact ⟨{13,19,31},by decide,by decide⟩
  · exact ⟨{5,13,15,31},by decide,by decide⟩
  · exact ⟨{15,19,31},by decide,by decide⟩
  · exact ⟨{3,13,19,31},by decide,by decide⟩
  · exact ⟨{13,15,39},by decide,by decide⟩
  · exact ⟨{5,13,19,31},by decide,by decide⟩
  · exact ⟨{13,15,41},by decide,by decide⟩
  · exact ⟨{31,39},by decide,by decide⟩
  · exact ⟨{13,19,39},by decide,by decide⟩
  · exact ⟨{31,41},by decide,by decide⟩
  · exact ⟨{15,19,39},by decide,by decide⟩
  · exact ⟨{3,13,19,39},by decide,by decide⟩
  · exact ⟨{5,31,39},by decide,by decide⟩
  · exact ⟨{5,13,19,39},by decide,by decide⟩
  · exact ⟨{5,31,41},by decide,by decide⟩
  · exact ⟨{13,15,19,31},by decide,by decide⟩
  · exact ⟨{1,13,15,19,31},by decide,by decide⟩
  · exact ⟨{39,41},by decide,by decide⟩
  · exact ⟨{1,39,41},by decide,by decide⟩
  · exact ⟨{1,3,13,15,19,31},by decide,by decide⟩
  · exact ⟨{13,31,39},by decide,by decide⟩
  · exact ⟨{1,13,31,39},by decide,by decide⟩
  · exact ⟨{15,31,39},by decide,by decide⟩
  · exact ⟨{13,15,19,39},by decide,by decide⟩
  · exact ⟨{15,31,41},by decide,by decide⟩
  · exact ⟨{5,13,31,39},by decide,by decide⟩
  · exact ⟨{19,31,39},by decide,by decide⟩
  · exact ⟨{5,15,31,39},by decide,by decide⟩
  · exact ⟨{19,31,41},by decide,by decide⟩
  · exact ⟨{3,19,31,39},by decide,by decide⟩
  · exact ⟨{13,39,41},by decide,by decide⟩
  · exact ⟨{5,19,31,39},by decide,by decide⟩
  · exact ⟨{15,39,41},by decide,by decide⟩
  · exact ⟨{5,19,31,41},by decide,by decide⟩
  · exact ⟨{3,5,19,31,39},by decide,by decide⟩
  · exact ⟨{13,15,31,39},by decide,by decide⟩
  · exact ⟨{19,39,41},by decide,by decide⟩
  · exact ⟨{13,15,31,41},by decide,by decide⟩
  · exact ⟨{3,13,15,31,39},by decide,by decide⟩
  · exact ⟨{13,19,31,39},by decide,by decide⟩
  · exact ⟨{5,13,15,31,39},by decide,by decide⟩
  · exact ⟨{15,19,31,39},by decide,by decide⟩
  · exact ⟨{3,13,19,31,39},by decide,by decide⟩
  · exact ⟨{15,19,31,41},by decide,by decide⟩
  · exact ⟨{5,13,19,31,39},by decide,by decide⟩
  · exact ⟨{13,15,39,41},by decide,by decide⟩
  · exact ⟨{5,15,19,31,39},by decide,by decide⟩
  · exact ⟨{3,5,13,19,31,39},by decide,by decide⟩
  · exact ⟨{31,39,41},by decide,by decide⟩
  · exact ⟨{13,19,39,41},by decide,by decide⟩
  · exact ⟨{5,13,15,39,41},by decide,by decide⟩
  · exact ⟨{15,19,39,41},by decide,by decide⟩
  · exact ⟨{3,13,19,39,41},by decide,by decide⟩
  · exact ⟨{5,31,39,41},by decide,by decide⟩
  · exact ⟨{13,15,19,31,39},by decide,by decide⟩
  · exact ⟨{1,13,15,19,31,39},by decide,by decide⟩
  · exact ⟨{13,15,19,31,41},by decide,by decide⟩
  · exact ⟨{3,13,15,19,31,39},by decide,by decide⟩
  · exact ⟨{1,3,13,15,19,31,39},by decide,by decide⟩
  · exact ⟨{5,13,15,19,31,39},by decide,by decide⟩
  · exact ⟨{1,5,13,15,19,31,39},by decide,by decide⟩
  · exact ⟨{13,31,39,41},by decide,by decide⟩
  · exact ⟨{1,13,31,39,41},by decide,by decide⟩
  · exact ⟨{15,31,39,41},by decide,by decide⟩
  · exact ⟨{13,15,19,39,41},by decide,by decide⟩
  · exact ⟨{1,13,15,19,39,41},by decide,by decide⟩
  · exact ⟨{5,13,31,39,41},by decide,by decide⟩
  · exact ⟨{19,31,39,41},by decide,by decide⟩
  · exact ⟨{5,15,31,39,41},by decide,by decide⟩
  · exact ⟨{5,13,15,19,39,41},by decide,by decide⟩
  · exact ⟨{3,19,31,39,41},by decide,by decide⟩
  · exact ⟨{3,5,15,31,39,41},by decide,by decide⟩
  · exact ⟨{5,19,31,39,41},by decide,by decide⟩
  · exact ⟨{1,5,19,31,39,41},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 5, 13, 15, 19, 31, 39, 41, 43, 57, 65, 93, 95, 123, 129, 155, 195, 205, 215, 247, 285, 403, 465, 533, 559, 589, 615, 645, 741, 779, 817, 1209, 1235, 1271, 1333, 1599, 1677, 1763, 1767, 2015, 2337, 2451, 2665, 2795, 2945, 3705, 3813, 3895, 3999, 4085, 5289, 6045, 6355, 6665, 7657, 7995, 8385, 8815, 8835, 10127, 10621, 11685, 12255, 16523, 17329, 19065, 19995, 22919, 22971, 24149, 25327, 26445, 30381, 31863, 33497, 38285, 49569, 50635, 51987, 53105, 54653, 68757, 72447, 75981, 82615, 86645, 100491, 114595, 114855, 120745, 126635, 151905, 159315, 163959, 167485, 247845, 259935, 273265, 313937, 329251, 343785, 362235, 379905, 435461, 502455, 710489, 819795, 941811, 987753, 1038407, 1306383, 1569685, 1646255, 2131467, 2177305, 3115221, 3552445, 4709055, 4938765, 5192035, 6531915, 10657335, 13499291, 15576105, 40497873, 67496455]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
private lemma verified : testChain 202489365 39 31 194904555 0 0 divisorsList := by decide

private lemma sigmaPrefix : sig 202489365 = 397393920 := by
  change sig (3*5*13*19*31*41*43) = _
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*31*41) 43)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*31) 41)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19) 31)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13) 19)]
  rw [sig_mul (by decide : Nat.Coprime (3*5) 13)]
  rw [sig_mul (by decide : Nat.Coprime (3) 5)]
  rw [sig_prime (by decide : Nat.Prime 3), sig_prime (by decide : Nat.Prime 5), sig_prime (by decide : Nat.Prime 13), sig_prime (by decide : Nat.Prime 19), sig_prime (by decide : Nat.Prime 31), sig_prime (by decide : Nat.Prime 41), sig_prime (by decide : Nat.Prime 43)]

set_option maxHeartbeats 4000000 in
private lemma enough {p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 : ℕ}
    (l0 : 45 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2)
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

private lemma sigmaMore1 : sig (202489365*43^1) = 17096970240 := by
  have base : sig (4709055*43) = 397393920 := sigmaPrefix
  rw [sig_mul (by decide : Nat.Coprime 4709055 43),sig_prime (by decide : Nat.Prime 43)] at base
  have val : sig 4709055 = 9031680 := by omega
  rw [show 202489365*43^1 = 4709055*43^2 by decide]
  rw [sig_mul (by decide : Nat.Coprime 4709055 (43^2)),val]
  have last : sig (43^2) = 1893 := by
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 43)]
    decide
  rw [last]

set_option maxRecDepth 12000 in
private lemma checkMore1 : blocks 45 17096970240 8707042695 prim 433425607 569899008 1 = true := by decide +kernel

private lemma sigmaMore2 : sig (202489365*43^2) = 735178752000 := by
  have base : sig (4709055*43) = 397393920 := sigmaPrefix
  rw [sig_mul (by decide : Nat.Coprime 4709055 43),sig_prime (by decide : Nat.Prime 43)] at base
  have val : sig 4709055 = 9031680 := by omega
  rw [show 202489365*43^2 = 4709055*43^3 by decide]
  rw [sig_mul (by decide : Nat.Coprime 4709055 (43^3)),val]
  have last : sig (43^3) = 81400 := by
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 43)]
    decide
  rw [last]

set_option maxRecDepth 12000 in
private lemma checkMore2 : blocks 45 735178752000 374402835885 prim 14209147861 24505958400 1 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma solve {b p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 : ℕ}
    (l0 : 45 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2)
    (l3 : p2+2 ≤ p3) (l4 : p3+2 ≤ p4)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3) (u4 : 0 < a4)
    (total : 202489365*(43^b*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)) < 10^21)
    (hw : (202489365*(43^b*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4))).Weird)
    (hd : ∀ d ∈ (202489365*(43^b*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3*p4^a4
  change 202489365*(43^b*M) < 10^21 at total
  have hn : 202489365*M < 10^21 := (Nat.mul_le_mul_left 202489365
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 43^b))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 45 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 202489365 p0 := by
    change Nat.Coprime (3*5*13*19*31*41*43) p0
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 13) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 43) P0).mpr (by omega)⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 45 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 202489365 p1 := by
    change Nat.Coprime (3*5*13*19*31*41*43) p1
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 13) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 43) P1).mpr (by omega)⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 45 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 202489365 p2 := by
    change Nat.Coprime (3*5*13*19*31*41*43) p2
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 13) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 43) P2).mpr (by omega)⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 45 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 202489365 p3 := by
    change Nat.Coprime (3*5*13*19*31*41*43) p3
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 13) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 43) P3).mpr (by omega)⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have po4 := Nat.le_self_pow u4.ne' p4
  have low4 : 45 ≤ p4^a4 := by omega
  have c4 : Nat.Coprime 202489365 p4 := by
    change Nat.Coprime (3*5*13*19*31*41*43) p4
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P4).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 13) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 43) P4).mpr (by omega)⟩
  have cross4 : Nat.Coprime (p0^a0*p1^a1*p2^a2*p3^a3) (p4^a4) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes P0 P4).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P4).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P4).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P3 P4).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 202489365 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩,c4.pow_right _⟩
  have hm : 4100625*p4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) po4)
  have mx : bounded 4997551 M := (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 4997551) a0) (bound_pwr P1 (by omega : p1 ≤ 4997551) a1)) (bound_pwr P2 (by omega : p2 ≤ 4997551) a2)) (bound_pwr P3 (by omega : p3 ≤ 4997551) a3)) (bound_pwr P4 (by omega : p4 ≤ 4997551) a4))
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 45 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with (((h|h)|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P4).mp (hp.dvd_of_dvd_pow h); omega
  have high : p2 ≤ 1400 := by
    by_contra! h
    have top : 45*47*1401*1401*1401 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 47 ≤ p1^a1)) (by omega : 1401 ≤ p2^a2)) (by omega : 1401 ≤ p3^a3)) (by omega : 1401 ≤ p4^a4))
    omega
  have dv : p0*p1*p2 ∣ M := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) (dvd_pow_self _ u2.ne')) _) _
  have g := prodLower P0 P1 P2 l0 l1 l2 (by unfold M; positivity) dv high primesInInterval
  have smallB : b ≤ 2 := by
    by_contra! h
    have top : 202489365*(43^3*184528125) ≤ 202489365*(43^b*M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) low4))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 202489365*(43^3*184528125))) (top.trans_lt total)
  have cross : Nat.Coprime (202489365*43^b) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(cp.of_dvd_left (by decide : 43 ∣ 202489365)).pow_left b⟩
  have rel : 202489365*(43^b*M) = 40497873*(43^b*M)*5 := by ring
  have cop : Nat.Coprime (40497873*(43^b*M)) 5 := Nat.coprime_mul_iff_left.mpr
    ⟨by decide, Nat.coprime_mul_iff_left.mpr ⟨(by decide : Nat.Coprime 43 5).pow_left b,
      (cp.of_dvd_left (by decide : 5 ∣ 202489365)).symm⟩⟩
  have div : 3 ∣ 40497873*(43^b*M) := dvd_mul_of_dvd_left (by decide) _
  have mx' := bound_prod (bound_pwr (by decide : Nat.Prime 43) (by decide : 43 ≤ 4997551) b) mx
  refine concludeBand rel cop div mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  rw [mul_assoc,← rel,← mul_assoc 202489365,sig_mul cross] at he
  have fourSig : 4 ∣ sig (202489365*43^b) := by
    interval_cases b
    · simp only [pow_zero,mul_one,sigmaPrefix]; decide
    · rw [sigmaMore1]; decide
    · rw [sigmaMore2]; decide
  by_cases ne : E ≠ 30
  · have oddM : Odd M := (((((P0.odd_of_ne_two (by omega)).pow).mul ((P1.odd_of_ne_two (by omega)).pow)).mul ((P2.odd_of_ne_two (by omega)).pow)).mul ((P3.odd_of_ne_two (by omega)).pow)).mul ((P4.odd_of_ne_two (by omega)).pow)
    have not4 : ¬ 4 ∣ E := by
      intro four
      have all4 : 4 ∣ 2*(202489365*43^b*M)+E := by rw [he]; exact dvd_mul_of_dvd_left fourSig _
      have d4 : 2*2 ∣ 2*(202489365*43^b*M) := (Nat.dvd_add_iff_left four).mpr all4
      have d2 : 2 ∣ 202489365*43^b*M := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d4)
      exact (Nat.not_even_iff_odd.mpr (((by decide : Odd 202489365).mul ((by decide : Odd 43).pow)).mul oddM)) (even_iff_two_dvd.mpr d2)
    clear he
    have h : E = 6 ∨ E = 18 := by omega
    rcases h with rfl|rfl
    · exact ⟨{1,5},by decide,by decide⟩
    · exact ⟨{5,13},by decide,by decide⟩
  have e30 : E = 30 := not_not.mp ne
  subst E
  exfalso
  interval_cases b
  · simp only [pow_zero,mul_one,sigmaPrefix] at he
    have sigma : 2*202489365*M+30 = 397393920*sig M := by rw [mul_assoc]; exact he
    have val : sig M = sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3)*sig (p4^a4) := by
      unfold M
      rw [sig_mul cross4,sig_mul cross3,sig_mul cross2,sig_mul cross1]
    have bound : a0+a1+a2+a3+a4 ≤ 7 := by
      clear he sigma val
      by_contra! h
      have low : 45^3 ≤ 45^((a0-1)+(a1-1)+(a2-1)+(a3-1)+(a4-1)) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_add,pow_add,pow_add,pow_add] at low
      have factors : 280125405 ≤ p0*p1*p2*p3*p4 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 45 ≤ p0) (by omega : 47 ≤ p1)) (by omega : 49 ≤ p2)) (by omega : 51 ≤ p3)) (by omega : 53 ≤ p4))
      have extra : 45^3 ≤ p0^(a0-1)*p1^(a1-1)*p2^(a2-1)*p3^(a3-1)*p4^(a4-1) :=
        low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 45 ≤ p0) (a0-1)) (Nat.pow_le_pow_left (by omega : 45 ≤ p1) (a1-1))) (Nat.pow_le_pow_left (by omega : 45 ≤ p2) (a2-1))) (Nat.pow_le_pow_left (by omega : 45 ≤ p3) (a3-1))) (Nat.pow_le_pow_left (by omega : 45 ≤ p4) (a4-1)))
      have lt := Nat.mul_le_mul factors extra
      have exp (p a : ℕ) (ha : 0 < a) : p*p^(a-1) = p^a := by
        rw [← pow_succ',Nat.sub_add_cancel ha]
      rw [mul_mul_mul_comm (p0*p1*p2*p3) p4, mul_mul_mul_comm (p0*p1*p2) p3, mul_mul_mul_comm (p0*p1) p2, mul_mul_mul_comm p0 p1,
        exp _ _ u0,exp _ _ u1,exp _ _ u2,exp _ _ u3,exp _ _ u4] at lt
      omega
    have div8 : 8 ∣ sig M := by
      rw [val]
      exact enough l0 l1 l2 l3 l4 P0 P1 P2 P3 P4 u0 u1 u2 u3 u4 bound
    have rem : M % 105971712 = 101584237 := by
      have h : 13499291*M+1 ≡ 0 [MOD 105971712] := by
        change (13499291*M+1)%105971712 = 0%105971712
        obtain ⟨k,hk⟩ := div8
        have h0 : 13499291*M+1 = 105971712*k := by linarith only [sigma,hk]
        rw [h0,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 13499291*101584237+1 ≡ 0 [MOD 105971712] := by decide
      exact (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 105971712 13499291 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm)))
    have v := Nat.mod_add_div M 105971712
    rw [rem] at v
    have inRange : M / 105971712 < 183*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 105971712)).mpr
      exact Nat.lt_of_mul_lt_mul_left (hn.trans_le (by decide : 10^21 ≤ 202489365*(183*256*105971712)))
    have check := residueCheck _ inRange
    rw [v] at check
    have a := safe rough g sigma
    rw [a] at check
    exact Bool.false_ne_true check

  · rw [sigmaMore1] at he
    have sigma : 2*8707042695*M+30 = 17096970240*sig M := by rw [mul_assoc]; exact he
    have rem : M % 569899008 = 433425607 := by
      have h : 580469513*M+1 ≡ 0 [MOD 569899008] := by
        change (580469513*M+1)%569899008 = 0%569899008
        have e : 580469513*M+1 = 569899008*sig M := by linarith only [sigma]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 580469513*433425607+1 ≡ 0 [MOD 569899008] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 569899008 580469513 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have v := Nat.mod_add_div M 569899008
    rw [rem] at v
    have inRange : M / 569899008 < 1*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 569899008)).mpr
      rw [← mul_assoc] at total
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 8707042695*(1*256*569899008)))
    have check := checkedBlocks checkMore1 _ inRange
    rw [v] at check
    have a := safe rough g sigma
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [sigmaMore2] at he
    have sigma : 2*374402835885*M+30 = 735178752000*sig M := by rw [mul_assoc]; exact he
    have rem : M % 24505958400 = 14209147861 := by
      have h : 24960189059*M+1 ≡ 0 [MOD 24505958400] := by
        change (24960189059*M+1)%24505958400 = 0%24505958400
        have e : 24960189059*M+1 = 24505958400*sig M := by linarith only [sigma]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 24960189059*14209147861+1 ≡ 0 [MOD 24505958400] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 24505958400 24960189059 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have v := Nat.mod_add_div M 24505958400
    rw [rem] at v
    have inRange : M / 24505958400 < 1*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 24505958400)).mpr
      rw [← mul_assoc] at total
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 374402835885*(1*256*24505958400)))
    have check := checkedBlocks checkMore2 _ inRange
    rw [v] at check
    have a := safe rough g sigma
    rw [a] at check
    exact Bool.false_ne_true check

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ht _
  obtain ⟨s0,ht,hl0⟩ := ht
  obtain ⟨⟨v0,e0⟩, _, ⟨_,rfl,h0,g0⟩, s1,rfl⟩ := List.forall₂_cons_left_iff.mp s0
  obtain ⟨⟨v1,e1⟩, _, ⟨_,rfl,h1,g1⟩, s2,rfl⟩ := List.forall₂_cons_left_iff.mp s1
  obtain ⟨⟨v2,e2⟩, _, ⟨_,rfl,h2,g2⟩, s3,rfl⟩ := List.forall₂_cons_left_iff.mp s2
  obtain ⟨⟨v3,e3⟩, _, ⟨_,rfl,h3,g3⟩, s4,rfl⟩ := List.forall₂_cons_left_iff.mp s3
  obtain ⟨⟨v4,e4⟩, _, ⟨_,rfl,h4,g4⟩, s5,rfl⟩ := List.forall₂_cons_left_iff.mp s4
  obtain ⟨⟨v5,e5⟩, _, ⟨_,rfl,h5,g5⟩, s6,rfl⟩ := List.forall₂_cons_left_iff.mp s5
  obtain ⟨⟨v6,e6⟩, _, ⟨_,rfl,h6,g6⟩, s7,rfl⟩ := List.forall₂_cons_left_iff.mp s6
  obtain rfl := List.forall₂_nil_left_iff.mp s7
  obtain ⟨⟨p0,a0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨p1,a1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨p2,a2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨p3,a3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨p4,a4⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons,List.foldr_nil] at ht
  rcases ht with ⟨l0, _, P0, _, u0, l1, _, P1, _, u1, l2, _, P2, _, u2, l3, _, P3, _, u3, l4, _, P4, _, u4, _⟩
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  have eq3 : 1 = e3 := g3 rfl
  subst e3
  have eq4 : 1 = e4 := g4 rfl
  subst e4
  have eq5 : 1 = e5 := g5 rfl
  subst e5
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h6
  intro n hn hw hd
  have en : n = 202489365*(43^b*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (b := b) l0 l1 l2 l3 l4 P0 P1 P2 P3 P4 u0 u1 u2 u3 u4 hn hw hd
