import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-
Formal verification by Astra 6.3 Medium. Fang established the odd weird
number bound (arXiv:2207.12906). For this leaf the team's maximal
divisor-band argument leaves only excess 30. That equation forces the
tail into a single residue class. Three distinct primes from the tail
divide the primorial over the specified interval. For each surviving
residue, the first four prime factors give a further divisibility test.
All sieve computations are reduced in the kernel.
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

private def prim : ℕ := 65857886732257219130535130750416215787285469962216884342683216390466680015825118209240804684857396061964684699868706117097537120307483542467856257254959097173220853891128736874284529476513914764465863544885733343732587473075972115168129932502146942390802362192277492800126589499474575129367918804860473260352162106091000860999859936056195991734782643894995884231693514740432403398026726786731398701815878893081097753466516658345607775303519788008776715817962774830417160165647781363030846686946297749661455590806667122007018883482437068954729776958464183054327885604764506291833695518522550237963752837856628607650199767306865063429989115004627018759317255583
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma primesInInterval :
    ∀ p : Fin 1601, 43 ≤ p.val → Nat.Prime p.val → p.val ∣ prim := pa_sound (by decide +kernel)

private lemma shifted {Y F B A a step j off k : ℕ}
    (hb : blocks Y F B A (a+step*off) step k = true)
    (lo : off ≤ j) (hi : j < off+k*256) :
    probe Y F B A (a+step*j) = true := by
  have hh := checkedBlocks hb (j-off) (by omega)
  rwa [add_assoc,← mul_add,Nat.add_sub_of_le lo] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment0 : blocks 43 278691840 141633885 prim (12403621+74317824*0) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment32 : blocks 43 278691840 141633885 prim (12403621+74317824*8192) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment64 : blocks 43 278691840 141633885 prim (12403621+74317824*16384) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment96 : blocks 43 278691840 141633885 prim (12403621+74317824*24576) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment128 : blocks 43 278691840 141633885 prim (12403621+74317824*32768) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment160 : blocks 43 278691840 141633885 prim (12403621+74317824*40960) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment192 : blocks 43 278691840 141633885 prim (12403621+74317824*49152) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment224 : blocks 43 278691840 141633885 prim (12403621+74317824*57344) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment256 : blocks 43 278691840 141633885 prim (12403621+74317824*65536) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment288 : blocks 43 278691840 141633885 prim (12403621+74317824*73728) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment320 : blocks 43 278691840 141633885 prim (12403621+74317824*81920) 74317824 32 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment352 : blocks 43 278691840 141633885 prim (12403621+74317824*90112) 74317824 20 = true := by
  decide +kernel

private lemma residueCheck (j : ℕ) (hj : j < 372*256) : probe 43 278691840 141633885 prim (12403621+74317824*j) = true := by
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
  by_cases le40960 : j < 49152
  · exact shifted (off := 40960) segment160 (by omega) (by omega)
  by_cases le49152 : j < 57344
  · exact shifted (off := 49152) segment192 (by omega) (by omega)
  by_cases le57344 : j < 65536
  · exact shifted (off := 57344) segment224 (by omega) (by omega)
  by_cases le65536 : j < 73728
  · exact shifted (off := 65536) segment256 (by omega) (by omega)
  by_cases le73728 : j < 81920
  · exact shifted (off := 73728) segment288 (by omega) (by omega)
  by_cases le81920 : j < 90112
  · exact shifted (off := 81920) segment320 (by omega) (by omega)
  exact shifted (off := 90112) segment352 (by omega) (by omega)

private def start : Finset ℕ := {1,3,5,15,17,19,23,31,41}
set_option maxHeartbeats 1800000 in
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 155 at hi
  have top : i ≤ 124 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{15,17},by decide,by decide⟩
  · exact ⟨{1,15,17},by decide,by decide⟩
  · exact ⟨{15,19},by decide,by decide⟩
  · exact ⟨{3,15,17},by decide,by decide⟩
  · exact ⟨{17,19},by decide,by decide⟩
  · exact ⟨{5,15,17},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{5,15,19},by decide,by decide⟩
  · exact ⟨{17,23},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{19,23},by decide,by decide⟩
  · exact ⟨{5,15,23},by decide,by decide⟩
  · exact ⟨{3,41},by decide,by decide⟩
  · exact ⟨{5,17,23},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{5,19,23},by decide,by decide⟩
  · exact ⟨{17,31},by decide,by decide⟩
  · exact ⟨{3,15,31},by decide,by decide⟩
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{15,17,19},by decide,by decide⟩
  · exact ⟨{1,15,17,19},by decide,by decide⟩
  · exact ⟨{5,17,31},by decide,by decide⟩
  · exact ⟨{23,31},by decide,by decide⟩
  · exact ⟨{15,17,23},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{15,19,23},by decide,by decide⟩
  · exact ⟨{17,41},by decide,by decide⟩
  · exact ⟨{17,19,23},by decide,by decide⟩
  · exact ⟨{19,41},by decide,by decide⟩
  · exact ⟨{5,15,41},by decide,by decide⟩
  · exact ⟨{5,15,19,23},by decide,by decide⟩
  · exact ⟨{15,17,31},by decide,by decide⟩
  · exact ⟨{23,41},by decide,by decide⟩
  · exact ⟨{15,19,31},by decide,by decide⟩
  · exact ⟨{3,15,17,31},by decide,by decide⟩
  · exact ⟨{17,19,31},by decide,by decide⟩
  · exact ⟨{5,15,17,31},by decide,by decide⟩
  · exact ⟨{15,23,31},by decide,by decide⟩
  · exact ⟨{5,15,19,31},by decide,by decide⟩
  · exact ⟨{17,23,31},by decide,by decide⟩
  · exact ⟨{31,41},by decide,by decide⟩
  · exact ⟨{19,23,31},by decide,by decide⟩
  · exact ⟨{15,17,19,23},by decide,by decide⟩
  · exact ⟨{15,19,41},by decide,by decide⟩
  · exact ⟨{5,17,23,31},by decide,by decide⟩
  · exact ⟨{17,19,41},by decide,by decide⟩
  · exact ⟨{5,19,23,31},by decide,by decide⟩
  · exact ⟨{15,23,41},by decide,by decide⟩
  · exact ⟨{5,15,19,41},by decide,by decide⟩
  · exact ⟨{17,23,41},by decide,by decide⟩
  · exact ⟨{15,17,19,31},by decide,by decide⟩
  · exact ⟨{19,23,41},by decide,by decide⟩
  · exact ⟨{5,15,23,41},by decide,by decide⟩
  · exact ⟨{3,15,17,19,31},by decide,by decide⟩
  · exact ⟨{15,17,23,31},by decide,by decide⟩
  · exact ⟨{15,31,41},by decide,by decide⟩
  · exact ⟨{15,19,23,31},by decide,by decide⟩
  · exact ⟨{17,31,41},by decide,by decide⟩
  · exact ⟨{17,19,23,31},by decide,by decide⟩
  · exact ⟨{19,31,41},by decide,by decide⟩
  · exact ⟨{15,17,19,41},by decide,by decide⟩
  · exact ⟨{5,15,19,23,31},by decide,by decide⟩
  · exact ⟨{5,17,31,41},by decide,by decide⟩
  · exact ⟨{23,31,41},by decide,by decide⟩
  · exact ⟨{15,17,23,41},by decide,by decide⟩
  · exact ⟨{5,15,17,19,41},by decide,by decide⟩
  · exact ⟨{15,19,23,41},by decide,by decide⟩
  · exact ⟨{3,15,17,23,41},by decide,by decide⟩
  · exact ⟨{17,19,23,41},by decide,by decide⟩
  · exact ⟨{5,15,17,23,41},by decide,by decide⟩
  · exact ⟨{1,5,15,17,23,41},by decide,by decide⟩
  · exact ⟨{5,15,19,23,41},by decide,by decide⟩
  · exact ⟨{15,17,31,41},by decide,by decide⟩
  · exact ⟨{15,17,19,23,31},by decide,by decide⟩
  · exact ⟨{15,19,31,41},by decide,by decide⟩
  · exact ⟨{3,15,17,31,41},by decide,by decide⟩
  · exact ⟨{17,19,31,41},by decide,by decide⟩
  · exact ⟨{5,15,17,31,41},by decide,by decide⟩
  · exact ⟨{15,23,31,41},by decide,by decide⟩
  · exact ⟨{5,15,19,31,41},by decide,by decide⟩
  · exact ⟨{17,23,31,41},by decide,by decide⟩
  · exact ⟨{5,17,19,31,41},by decide,by decide⟩
  · exact ⟨{19,23,31,41},by decide,by decide⟩
  · exact ⟨{15,17,19,23,41},by decide,by decide⟩
  · exact ⟨{1,15,17,19,23,41},by decide,by decide⟩
  · exact ⟨{5,17,23,31,41},by decide,by decide⟩
  · exact ⟨{3,15,17,19,23,41},by decide,by decide⟩
  · exact ⟨{5,19,23,31,41},by decide,by decide⟩
  · exact ⟨{5,15,17,19,23,41},by decide,by decide⟩
  · exact ⟨{1,5,15,17,19,23,41},by decide,by decide⟩
  · exact ⟨{3,5,19,23,31,41},by decide,by decide⟩
  · exact ⟨{15,17,19,31,41},by decide,by decide⟩
  · exact ⟨{1,15,17,19,31,41},by decide,by decide⟩

private def divisorsList : List ℕ := [1, 3, 5, 15, 17, 19, 23, 31, 41, 51, 57, 69, 85, 93, 95, 115, 123, 155, 205, 255, 285, 323, 345, 391, 437, 465, 527, 589, 615, 697, 713, 779, 943, 969, 1173, 1271, 1311, 1581, 1615, 1767, 1955, 2091, 2139, 2185, 2337, 2635, 2829, 2945, 3485, 3565, 3813, 3895, 4715, 4845, 5865, 6355, 6555, 7429, 7905, 8835, 10013, 10455, 10695, 11685, 12121, 13243, 13547, 14145, 16031, 17917, 19065, 21607, 22287, 24149, 29233, 30039, 36363, 37145, 39729, 40641, 48093, 50065, 53751, 60605, 64821, 66215, 67735, 72447, 80155, 87699, 89585, 108035, 111435, 120745, 146165, 150195, 181815, 198645, 203205, 230299, 240465, 268755, 304589, 324105, 362235, 410533, 438495, 496961, 555427, 690897, 913767, 1151495, 1231599, 1490883, 1522945, 1666281, 2052665, 2484805, 2777135, 3454485, 4568835, 6157995, 7454415, 8331405, 9442259, 28326777, 47211295]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
private lemma verified : testChain 141633885 31 31 137057955 0 0 divisorsList := by decide

private lemma sigmaPrefix : sig 141633885 = 278691840 := by
  change sig (3*5*17*19*23*31*41) = _
  rw [sig_mul (by decide : Nat.Coprime (3*5*17*19*23*31) 41)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*17*19*23) 31)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*17*19) 23)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*17) 19)]
  rw [sig_mul (by decide : Nat.Coprime (3*5) 17)]
  rw [sig_mul (by decide : Nat.Coprime (3) 5)]
  rw [sig_prime (by decide : Nat.Prime 3), sig_prime (by decide : Nat.Prime 5), sig_prime (by decide : Nat.Prime 17), sig_prime (by decide : Nat.Prime 19), sig_prime (by decide : Nat.Prime 23), sig_prime (by decide : Nat.Prime 31), sig_prime (by decide : Nat.Prime 41)]

set_option maxHeartbeats 4000000 in
private lemma enough {p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 : ℕ}
    (l0 : 43 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2)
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
private lemma solve {p0 p1 p2 p3 p4 a0 a1 a2 a3 a4 : ℕ}
    (l0 : 43 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2)
    (l3 : p2+2 ≤ p3) (l4 : p3+2 ≤ p4)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3) (u4 : 0 < a4)
    (hn : 141633885*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4) < 10^21)
    (hw : (141633885*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)).Weird)
    (hd : ∀ d ∈ (141633885*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4)).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3*p4^a4
  change 141633885*M < 10^21 at hn
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 43 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 141633885 p0 := by
    change Nat.Coprime (3*5*17*19*23*31*41) p0
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 23) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P0).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P0).mpr (by omega)⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 43 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 141633885 p1 := by
    change Nat.Coprime (3*5*17*19*23*31*41) p1
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 17) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 23) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P1).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P1).mpr (by omega)⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 43 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 141633885 p2 := by
    change Nat.Coprime (3*5*17*19*23*31*41) p2
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 17) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 23) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P2).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P2).mpr (by omega)⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 43 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 141633885 p3 := by
    change Nat.Coprime (3*5*17*19*23*31*41) p3
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 17) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 23) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P3).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P3).mpr (by omega)⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have po4 := Nat.le_self_pow u4.ne' p4
  have low4 : 43 ≤ p4^a4 := by omega
  have c4 : Nat.Coprime 141633885 p4 := by
    change Nat.Coprime (3*5*17*19*23*31*41) p4
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(Nat.coprime_primes (by decide : Nat.Prime 3) P4).mpr (by omega),(Nat.coprime_primes (by decide : Nat.Prime 5) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 17) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 19) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 23) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 31) P4).mpr (by omega)⟩,(Nat.coprime_primes (by decide : Nat.Prime 41) P4).mpr (by omega)⟩
  have cross4 : Nat.Coprime (p0^a0*p1^a1*p2^a2*p3^a3) (p4^a4) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes P0 P4).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P4).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P4).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P3 P4).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 141633885 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩,c4.pow_right _⟩
  have hm : 3418801*p4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3) po4)
  have mx : bounded 4421222 M := (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 4421222) a0) (bound_pwr P1 (by omega : p1 ≤ 4421222) a1)) (bound_pwr P2 (by omega : p2 ≤ 4421222) a2)) (bound_pwr P3 (by omega : p3 ≤ 4421222) a3)) (bound_pwr P4 (by omega : p4 ≤ 4421222) a4))
  have rel : 141633885*M = 28326777*M*5 := by ring
  have cop : Nat.Coprime (28326777*M) 5 := Nat.coprime_mul_iff_left.mpr
    ⟨by decide,(cp.of_dvd_left (by decide : 5 ∣ 141633885)).symm⟩
  have div : 3 ∣ 28326777*M := dvd_mul_of_dvd_left (by decide) _
  refine concludeBand rel cop div mx (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo he
  rw [mul_assoc,← rel,sig_mul cp,sigmaPrefix] at he
  have dt : 30 ∣ E := by
    have one : 30 ∣ 2*(141633885*M) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    have both : 30 ∣ 2*(141633885*M)+E := by
      rw [he]; exact dvd_mul_of_dvd_left (by decide) _
    exact (Nat.dvd_add_iff_right one).mpr both
  have e30 : E = 30 := by
    clear he
    omega
  subst E
  exfalso
  have sigma : 2*141633885*M+30 = 278691840*sig M := by rw [mul_assoc]; exact he
  have val : sig M = sig (p0^a0)*sig (p1^a1)*sig (p2^a2)*sig (p3^a3)*sig (p4^a4) := by
    unfold M
    rw [sig_mul cross4,sig_mul cross3,sig_mul cross2,sig_mul cross1]
  have bound : a0+a1+a2+a3+a4 ≤ 7 := by
    clear he sigma val
    by_contra! h
    have low : 43^3 ≤ 43^((a0-1)+(a1-1)+(a2-1)+(a3-1)+(a4-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add,pow_add,pow_add,pow_add] at low
    have factors : 227271555 ≤ p0*p1*p2*p3*p4 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 43 ≤ p0) (by omega : 45 ≤ p1)) (by omega : 47 ≤ p2)) (by omega : 49 ≤ p3)) (by omega : 51 ≤ p4))
    have extra : 43^3 ≤ p0^(a0-1)*p1^(a1-1)*p2^(a2-1)*p3^(a3-1)*p4^(a4-1) :=
      low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 43 ≤ p0) (a0-1)) (Nat.pow_le_pow_left (by omega : 43 ≤ p1) (a1-1))) (Nat.pow_le_pow_left (by omega : 43 ≤ p2) (a2-1))) (Nat.pow_le_pow_left (by omega : 43 ≤ p3) (a3-1))) (Nat.pow_le_pow_left (by omega : 43 ≤ p4) (a4-1)))
    have lt := Nat.mul_le_mul factors extra
    have exp (p a : ℕ) (ha : 0 < a) : p*p^(a-1) = p^a := by
      rw [← pow_succ',Nat.sub_add_cancel ha]
    rw [mul_mul_mul_comm (p0*p1*p2*p3) p4, mul_mul_mul_comm (p0*p1*p2) p3, mul_mul_mul_comm (p0*p1) p2, mul_mul_mul_comm p0 p1,
      exp _ _ u0,exp _ _ u1,exp _ _ u2,exp _ _ u3,exp _ _ u4] at lt
    omega
  have div8 : 8 ∣ sig M := by
    rw [val]
    exact enough l0 l1 l2 l3 l4 P0 P1 P2 P3 P4 u0 u1 u2 u3 u4 bound
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 43 ≤ p := by
    clear he sigma val div8
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with (((h|h)|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P4).mp (hp.dvd_of_dvd_pow h); omega
  have high : p2 ≤ 1600 := by
    clear he sigma val div8
    by_contra! h
    have top : 43*45*1601*1601*1601 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 (by omega : 45 ≤ p1^a1)) (by omega : 1601 ≤ p2^a2)) (by omega : 1601 ≤ p3^a3)) (by omega : 1601 ≤ p4^a4))
    omega
  have dv : p0*p1*p2 ∣ M := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_pow_self _ u0.ne') (dvd_pow_self _ u1.ne')) (dvd_pow_self _ u2.ne')) _) _
  have g := prodLower P0 P1 P2 l0 l1 l2 (by unfold M; positivity) dv high primesInInterval
  have rem : M % 74317824 = 12403621 := by
    have h : 9442259*M+1 ≡ 0 [MOD 74317824] := by
      change (9442259*M+1)%74317824 = 0%74317824
      obtain ⟨k,hk⟩ := div8
      have h0 : 9442259*M+1 = 74317824*k := by linarith only [sigma,hk]
      rw [h0,Nat.mul_mod_right,Nat.zero_mod]
    have h' : 9442259*12403621+1 ≡ 0 [MOD 74317824] := by decide
    exact (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 74317824 9442259 = 1)
      (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm)))
  have v := Nat.mod_add_div M 74317824
  rw [rem] at v
  have inRange : M / 74317824 < 372*256 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 74317824)).mpr
    exact Nat.lt_of_mul_lt_mul_left (hn.trans_le (by decide : 10^21 ≤ 141633885*(372*256*74317824)))
  have check := residueCheck _ inRange
  rw [v] at check
  have a := safe rough g sigma
  rw [a] at check
  exact Bool.false_ne_true check

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have eq6 : 1 = e6 := g6 rfl
  subst e6
  intro n hn hw hd
  have en : n = 141633885*(p0^a0*p1^a1*p2^a2*p3^a3*p4^a4) := by simp [n]; ring
  rw [en] at hn hw hd
  exact solve l0 l1 l2 l3 l4 P0 P1 P2 P3 P4 u0 u1 u2 u3 u4 hn hw hd
