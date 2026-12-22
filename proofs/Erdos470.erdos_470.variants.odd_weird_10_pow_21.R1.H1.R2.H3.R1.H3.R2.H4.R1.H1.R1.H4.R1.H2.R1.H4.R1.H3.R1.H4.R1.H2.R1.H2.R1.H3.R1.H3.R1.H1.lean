import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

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

private def probe (Y F B A v : ℕ) : Bool :=
  let d := v.minFac
  let e := (v/d).minFac
  decide (Nat.gcd v A < Y) || rejectFactor Y F B v d || rejectFactor Y F B v e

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
    (g : Y ≤ Nat.gcd M A) (sigma : 2*B*M+2 = F*sig M) :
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
  simp [probe,d,e,not_lt.mpr g]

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

private def smallFactors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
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

private def prim : ℕ := 60074942211039798964754884913551778838002697023691181036228833063699280621428865586071029260724642796481154330492435261296127379640050481366102983331900931288513427348736912391135365113422827777
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma primesInInterval :
    ∀ p : Fin 601, 133 ≤ p.val → Nat.Prime p.val → p.val ∣ prim := pa_sound (by decide +kernel)
private lemma shifted {Y F B A a step j off k : ℕ}
    (hb : blocks Y F B A (a+step*off) step k = true)
    (lo : off ≤ j) (hi : j < off+k*256) :
    probe Y F B A (a+step*j) = true := by
  have hh := checkedBlocks hb (j-off) (by omega)
  rwa [add_assoc,← mul_add,Nat.add_sub_of_le lo] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma segment0 : blocks 133 19913875201 10043046225 prim (1729582147+39827750402*0) 39827750402 1 = true := by
  decide +kernel

private lemma residueCheck (j : ℕ) (hj : j < 1*256) : probe 133 19913875201 10043046225 prim (1729582147+39827750402*j) = true := by
  exact shifted (off := 0) segment0 (by omega) (by omega)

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

private def divisorsList : List ℕ := [1, 3, 5, 9, 15, 17, 25, 27, 45, 51, 75, 81, 85, 131, 135, 153, 225, 255, 289, 393, 405, 425, 459, 655, 675, 765, 867, 1179, 1275, 1377, 1445, 1965, 2025, 2227, 2295, 2601, 3275, 3537, 3825, 4335, 5895, 6681, 6885, 7225, 7803, 9825, 10611, 11135, 11475, 13005, 17685, 20043, 21675, 23409, 29475, 33405, 34425, 37859, 39015, 53055, 55675, 60129, 65025, 88425, 100215, 113577, 117045, 167025, 180387, 189295, 195075, 265275, 300645, 340731, 501075, 567885, 585225, 901935, 946475, 1022193, 1503225, 1703655, 2839425, 3066579, 4509675, 5110965, 8518275, 15332895, 25554825]
set_option maxRecDepth 6000 in
private lemma verified : testChain 76664475 9 12 75341049 0 0 divisorsList := by decide
private lemma pp {q : ℕ} (hp : q.Prime) (a : ℕ) :
    sig (q^a) = ∑ v ∈ range (a+1), q^v := Nat.sum_divisors_prime_pow (f := fun i => i) hp
private lemma pref0 : sig (76664475*131^0) = 152005524 := by
  rw [show 76664475*131^0 = 3^4*5^2*17^2*131^1 by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^4*5^2*17^2) (131^1)),
    sig_mul (by decide : Nat.Coprime (3^4*5^2) (17^2)),sig_mul (by decide : Nat.Coprime (3^4) (5^2)),
    pp (by decide : Nat.Prime 3),pp (by decide : Nat.Prime 5),
    pp (by decide : Nat.Prime 17),pp (by decide : Nat.Prime 131)]
  decide
private lemma pref1 : sig (76664475*131^1) = 19913875201 := by
  rw [show 76664475*131^1 = 3^4*5^2*17^2*131^2 by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^4*5^2*17^2) (131^2)),
    sig_mul (by decide : Nat.Coprime (3^4*5^2) (17^2)),sig_mul (by decide : Nat.Coprime (3^4) (5^2)),
    pp (by decide : Nat.Prime 3),pp (by decide : Nat.Prime 5),
    pp (by decide : Nat.Prime 17),pp (by decide : Nat.Prime 131)]
  decide
private lemma pref2 : sig (76664475*131^2) = 2608718802888 := by
  rw [show 76664475*131^2 = 3^4*5^2*17^2*131^3 by decide]
  rw [sig_mul (by decide : Nat.Coprime (3^4*5^2*17^2) (131^3)),
    sig_mul (by decide : Nat.Coprime (3^4*5^2) (17^2)),sig_mul (by decide : Nat.Coprime (3^4) (5^2)),
    pp (by decide : Nat.Prime 3),pp (by decide : Nat.Prime 5),
    pp (by decide : Nat.Prime 17),pp (by decide : Nat.Prime 131)]
  decide

private lemma enough {p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (l0 : 133 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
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
    (l0 : 133 ≤ p0) (l1 : p0+2 ≤ p1) (l2 : p1+2 ≤ p2) (l3 : p2+2 ≤ p3)
    (P0 : p0.Prime) (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime)
    (u0 : 0 < a0) (u1 : 0 < a1) (u2 : 0 < a2) (u3 : 0 < a3)
    (total : 76664475*(131^b*(p0^a0*p1^a1*p2^a2*p3^a3)) < 10^21)
    (hw : (76664475*(131^b*(p0^a0*p1^a1*p2^a2*p3^a3))).Weird)
    (hd : ∀ d ∈ (76664475*(131^b*(p0^a0*p1^a1*p2^a2*p3^a3))).properDivisors, d.Deficient) : False := by
  let M := p0^a0*p1^a1*p2^a2*p3^a3
  change 76664475*(131^b*M) < 10^21 at total
  have hn : 76664475*M < 10^21 := (Nat.mul_le_mul_left 76664475
    (Nat.le_mul_of_pos_left M (by positivity : 0 < 131^b))).trans_lt total
  have po0 := Nat.le_self_pow u0.ne' p0
  have low0 : 133 ≤ p0^a0 := by omega
  have c0 : Nat.Coprime 76664475 p0 := by
    rw [show 76664475 = 3^4*5^2*17^2*131^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P0).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P0).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 131) P0).mpr (by omega)).pow_left 1⟩
  have po1 := Nat.le_self_pow u1.ne' p1
  have low1 : 133 ≤ p1^a1 := by omega
  have c1 : Nat.Coprime 76664475 p1 := by
    rw [show 76664475 = 3^4*5^2*17^2*131^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P1).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P1).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 131) P1).mpr (by omega)).pow_left 1⟩
  have cross1 : Nat.Coprime (p0^a0) (p1^a1) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_primes P0 P1).mpr (by omega)).pow_left _
  have po2 := Nat.le_self_pow u2.ne' p2
  have low2 : 133 ≤ p2^a2 := by omega
  have c2 : Nat.Coprime 76664475 p2 := by
    rw [show 76664475 = 3^4*5^2*17^2*131^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P2).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P2).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 131) P2).mpr (by omega)).pow_left 1⟩
  have cross2 : Nat.Coprime (p0^a0*p1^a1) (p2^a2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes P0 P2).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P2).mpr (by omega)).pow_left _⟩
  have po3 := Nat.le_self_pow u3.ne' p3
  have low3 : 133 ≤ p3^a3 := by omega
  have c3 : Nat.Coprime 76664475 p3 := by
    rw [show 76664475 = 3^4*5^2*17^2*131^1 by decide]
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by decide : Nat.Prime 3) P3).mpr (by omega)).pow_left 4,((Nat.coprime_primes (by decide : Nat.Prime 5) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 17) P3).mpr (by omega)).pow_left 2⟩,((Nat.coprime_primes (by decide : Nat.Prime 131) P3).mpr (by omega)).pow_left 1⟩
  have cross3 : Nat.Coprime (p0^a0*p1^a1*p2^a2) (p3^a3) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨((Nat.coprime_primes P0 P3).mpr (by omega)).pow_left _,((Nat.coprime_primes P1 P3).mpr (by omega)).pow_left _⟩,((Nat.coprime_primes P2 P3).mpr (by omega)).pow_left _⟩
  have cp : Nat.Coprime 76664475 M := by
    simp only [M,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨c0.pow_right _,c1.pow_right _⟩,c2.pow_right _⟩,c3.pow_right _⟩
  have hm : 2352637*p3 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) po3)
  have mx : bounded 8371225 M := (bound_prod (bound_prod (bound_prod (bound_pwr P0 (by omega : p0 ≤ 8371225) a0) (bound_pwr P1 (by omega : p1 ≤ 8371225) a1)) (bound_pwr P2 (by omega : p2 ≤ 8371225) a2)) (bound_pwr P3 (by omega : p3 ≤ 8371225) a3))
  have smallB : b ≤ 2 := by
    by_contra! h
    have top : 76664475*(131^3*312900721) ≤ 76664475*(131^b*M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul low0 low1) low2) low3))
    exact (not_lt_of_ge (by decide : 10^21 ≤ 76664475*(131^3*312900721))) (top.trans_lt total)
  have cross : Nat.Coprime (76664475*131^b) M := Nat.coprime_mul_iff_left.mpr
    ⟨cp,(cp.of_dvd_left (by decide : 131 ∣ 76664475)).pow_left b⟩
  have rel : 76664475*(131^b*M) = 3066579*(131^b*M)*25 := by ring
  have cop : Nat.Coprime (3066579*(131^b*M)) 25 := Nat.coprime_mul_iff_left.mpr
    ⟨by decide, Nat.coprime_mul_iff_left.mpr ⟨(by decide : Nat.Coprime 131 25).pow_left b,
      (cp.of_dvd_left (by decide : 25 ∣ 76664475)).symm⟩⟩
  have mx' := bound_prod (bound_pwr (by decide : Nat.Prime 131) (by decide : 131 ≤ 8371225) b) mx
  have rough : ∀ p : ℕ, p.Prime → p ∣ M → 133 ≤ p := by
    intro p hp dv
    simp only [M,hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq hp P0).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P1).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P2).mp (hp.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp P3).mp (hp.dvd_of_dvd_pow h); omega
  have bound : a0+a1+a2+a3 ≤ 6 := by
    by_contra! h
    have low : 133^7 ≤ 133^(a0+a1+a2+a3) := Nat.pow_le_pow_right (by decide) h
    rw [pow_add,pow_add,pow_add] at low
    have lt : 133^7 ≤ M := low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 133 ≤ p0) a0) (Nat.pow_le_pow_left (by omega : 133 ≤ p1) a1)) (Nat.pow_le_pow_left (by omega : 133 ≤ p2) a2)) (Nat.pow_le_pow_left (by omega : 133 ≤ p3) a3))
    omega
  have divM : 4 ∣ sig M := by
    unfold M
    rw [sig_mul cross3,sig_mul cross2,sig_mul cross1]
    exact enough l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 bound
  refine concludeBand rel cop mx' (by decide) divisorsList verified start (by decide) initial (by decide) (by decide) (by decide) ?_ hw hd
  intro E pos lo he
  rw [mul_assoc,← rel,← mul_assoc 76664475,sig_mul cross] at he
  have ev : 2 ∣ E := by
    have left : 2 ∣ 2*(76664475*131^b*M) := dvd_mul_right _ _
    have sum2 : 2 ∣ 2*(76664475*131^b*M)+E := by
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
    have left : 3 ∣ 2*(76664475*131^0*M) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (by decide) _) _
    have all : 3 ∣ 2*(76664475*131^0*M)+2 := by
      rw [he]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 3 ∣ 2) ((Nat.dvd_add_iff_right left).mpr all)
  · rw [pref1] at he
    have sigma : 2*10043046225*M+2 = 19913875201*sig M := by rw [mul_assoc]; exact he
    rw [← mul_assoc] at total
    have high : p0 ≤ 600 := by
      by_contra! h
      have top : 601^4 ≤ M := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 601 ≤ p0^a0) (by omega : 601 ≤ p1^a1)) (by omega : 601 ≤ p2^a2)) (by omega : 601 ≤ p3^a3))
      exact (not_lt_of_ge (by decide : 10^21 ≤ 10043046225*601^4)) ((Nat.mul_le_mul_left 10043046225 top).trans_lt total)
    have g : 133 ≤ Nat.gcd M prim := by
      have d : p0 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ u0.ne') _) _) _
      have ap : p0 ∣ prim := primesInInterval ⟨p0,by omega⟩ l0 P0
      have mp : 0 < M := by unfold M; positivity
      exact l0.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ mp) (Nat.dvd_gcd d ap))
    have rem : M % 39827750402 = 1729582147 := by
      have h : 10043046225*M+1 ≡ 0 [MOD 39827750402] := by
        change (10043046225*M+1)%39827750402 = 0%39827750402
        obtain ⟨k,hk⟩ := divM
        have e : 10043046225*M+1 = 39827750402*k := by linarith only [sigma,hk]
        rw [e,Nat.mul_mod_right,Nat.zero_mod]
      have h' : 10043046225*1729582147+1 ≡ 0 [MOD 39827750402] := by decide
      exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 39827750402 10043046225 = 1)
        (Nat.ModEq.add_right_cancel' 1 (h.trans h'.symm))
    have v := Nat.mod_add_div M 39827750402
    rw [rem] at v
    have inRange : M / 39827750402 < 1*256 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 39827750402)).mpr
      exact Nat.lt_of_mul_lt_mul_left (total.trans_le (by decide : 10^21 ≤ 10043046225*(1*256*39827750402)))
    have check := residueCheck _ inRange
    rw [v] at check
    have a := safe rough g sigma
    rw [a] at check
    exact Bool.false_ne_true check
  · rw [pref2] at he
    have left : 3 ∣ 2*(76664475*131^2*M) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (by decide) _) _
    have all : 3 ∣ 2*(76664475*131^2*M)+2 := by
      rw [he]; exact dvd_mul_of_dvd_left (by decide) _
    exact (by decide : ¬ 3 ∣ 2) ((Nat.dvd_add_iff_right left).mpr all)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have en : n = 76664475*(131^b*(p0^a0*p1^a1*p2^a2*p3^a3)) := by simp [n,pow_add]; ring
  rw [en] at hn hw hd
  exact solve (b := b) l0 l1 l2 l3 P0 P1 P2 P3 u0 u1 u2 u3 hn hw hd
