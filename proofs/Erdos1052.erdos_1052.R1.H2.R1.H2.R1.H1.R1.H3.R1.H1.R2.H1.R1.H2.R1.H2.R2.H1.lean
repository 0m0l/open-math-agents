import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H2_R2
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R1.H2.R1.H2.R2
-- Credit: @para1lel

/-!
We use the path bound and smooth reciprocal estimate of @adammcarter,
imported through @Dugongue's reduction. The three exclusions were previously
established by Daniel Zagaynov in his research fork (see PR 147041).

Use the least simple odd prime divisor of p+1 as the next vertex. The table
bounds all path products, with a separate certificate for each improved
weight. Away from the known paths the possible small cofactors are powers of
two, with one additional case at 223. The large repeated prime is treated
by summing its smooth multiples in the admissible residue class.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

namespace ThreeExclusions

private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1 : ℚ)

-- The excess over one, rounded up in units of 10^(-13).
private def table : List (ℕ × ℕ) :=
  [(3,6870828882524), (5,2653121661893), (7,1479828332895), (19,544268051577),
   (31,322580645162), (223,44849791283), (607,17054648998), (7933,1418188885),
   (8191,1831688233), (16381,610761513), (19423,579230167), (33037,312152694),
   (42061,378921182), (45061,388382894), (63463,157611850), (84121,141167891),
   (90121,166457804), (126943,79400569), (131071,78995406), (132151,120601816),
   (155383,64373328), (168247,59451407), (180241,55495259), (180247,57214862),
   (264301,44930463), (524287,28619625), (672967,22291245), (720991,20806462),
   (1048573,9546084), (1057183,9461485), (1345933,7431664), (1441981,6936653),
   (1769281,6711857), (2031103,5539019), (2114407,7094786), (4194271,2700858),
   (4228813,2365326), (5767903,1735426), (8457727,1182649), (14154247,1059842),
   (16248703,625050), (16248823,615585), (28308493,353340), (33548287,298153),
   (33554167,316653), (33830911,300207)]

private def special := table.map Prod.fst
private def weight (p : ℕ) : ℚ :=
  if p ∈ special then 1 + ((table.lookup p).getD 0 : ℕ) / (10000000000000 : ℚ) else B p

private def divisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,79,83,89,97,101,127,179,181,
   199,211,229,233,239,263,281,311,317,331,337,367,373,379,397,569,653,821,1429,1447,
   1483,2069,2089,2239,2377,2693,2711,5101,6619,11083,68699]

private def composite (v : ℕ) : Prop := ∃ d ∈ divisors, d ∣ v ∧ 1 < d ∧ d < v
private instance (v : ℕ) : Decidable (composite v) := by unfold composite; infer_instance

private lemma prime {v : ℕ} (hv : v.Prime) : ¬ composite v := by
  rintro ⟨d,_,hd,h1,h2⟩
  rcases (Nat.dvd_prime hv).mp hd with he|he <;> omega

private def fixed : List ℕ := [3,5,7,19,31,607,8191]
private def cut (c : ℕ) := if c = 223 then 15866 else 7934
private def valid (c p : ℕ) : Prop :=
  2224 ≤ p → p % 3 = 1 → composite p ∨ A c * weight p ≤ weight c
private instance (c p : ℕ) : Decidable (valid c p) := by unfold valid; infer_instance

private def checked (c : ℕ) : Prop :=
  c ∉ fixed → (c = 223 ∨ 7933 ≤ c) ∧ 2 ≤ c * cut c - 1 ∧
    A c * B (c * cut c - 1) ≤ weight c ∧ (∀ i < 14, valid c (c * 2^i - 1)) ∧
    (c = 223 → valid c (c * 7934 - 1))
private instance (c : ℕ) : Decidable (checked c) := by unfold checked; infer_instance

private lemma table_ok : ∀ c ∈ special, checked c := by decide +kernel

private lemma bounds {p : ℕ} (hp : p.Prime) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h : p ∈ special
  · exact (by decide +kernel : ∀ q ∈ special, A q ≤ weight q ∧ weight q ≤ B q) p h
  rw [weight, if_neg h]
  exact ⟨one_add_le_B hp.two_le,le_rfl⟩

private def options : List ℕ := [16519,21031,22531]
private def roots (w : ℕ) : Finset ℕ :=
  {3,7,31,8191,7933,126943,131071,524287,2031103,519962623,2147483647} ∪
  (if w = 16519 then {33037,132151,8457727,33830911,135323647}
   else if w = 21031 then {42061,168247,3538423687} else {45061,180247,720991,738295807})

private def box (w : ℕ) : Finset ℕ :=
  (([(0,0,32),(0,1,20),(0,2,8),(1,0,18),(1,1,6),(2,0,if w = 22531 then 3 else 4)] :
    List (ℕ × ℕ × ℕ)).flatMap fun t => (List.range t.2.2).map fun i =>
    w^t.1 * 3967^t.2.1 * 2^i).toFinset

private def removed (w p : ℕ) : Prop :=
  2224 ≤ p → p % 3 = 1 → p ∈ roots w ∨ composite p
private instance (w p : ℕ) : Decidable (removed w p) := by unfold removed; infer_instance

private lemma box_ok : ∀ w ∈ options, ∀ u ∈ box w, removed w (2*u-1) := by decide +kernel

private lemma box_sum : ∀ w ∈ options,
    (2:ℚ) * (3967 / 3966) * (w / ((w:ℚ)-1)) ≤ (∑ u ∈ box w, 1/(u:ℚ)) + 3/1000000000 := by
  decide +kernel

private lemma roots_bound : ∀ w ∈ options, (∏ p ∈ roots w, weight p) ≤
    (1999999325 / 1000000000 : ℚ) := by decide +kernel

private lemma wLarge {w : ℕ} (hw : w ∈ options) : 16519 ≤ w :=
  (by decide : ∀ q ∈ options, 16519 ≤ q) w hw

private def Smooth (N : Finset ℕ) (u : ℕ) : Prop :=
  u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N

private lemma box_smooth {w : ℕ} (hw : w.Prime) (u : ℕ) (hu : u ∈ box w) :
    Smooth {2,3967,w} u := by
  simp only [box,List.mem_toFinset,List.mem_flatMap,List.mem_map] at hu
  obtain ⟨t,_,i,_,rfl⟩ := hu
  have := hw.pos
  refine ⟨by positivity, fun r hr hd => ?_⟩
  simp only [mem_insert,mem_singleton]
  rcases hr.dvd_mul.mp hd with h|h
  · rcases hr.dvd_mul.mp h with h|h
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr hw).mp (hr.dvd_of_dvd_pow h)))
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3967)).mp
        (hr.dvd_of_dvd_pow h)))
  exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))

private lemma remaining (T N U : Finset ℕ) (b : ℕ) (hb : 0 < b)
    (hn : ∀ r ∈ N, Nat.Prime r) (hu : ∀ u ∈ U, Smooth N u)
    (ht : ∀ p ∈ T, 2224 ≤ p ∧ b ∣ p+1 ∧ (p+1)/b ∉ U ∧
      ∀ r : ℕ, r.Prime → r ∣ p+1 → r ∈ N)
    (d : ℚ) (h : ∏ r ∈ N, ((r:ℚ)/(r-1:ℚ)) ≤ (∑ u ∈ U, 1/(u:ℚ)) + d) :
    ∑ p ∈ T, (2 : ℚ) / (p-1:ℚ) ≤ (1001 / 1000) * (2 / b) * d := by
  let f := fun p => (p+1)/b
  have eq (p) (hp : p ∈ T) : b * f p = p+1 := Nat.mul_div_cancel' (ht p hp).2.1
  have dis : Disjoint U (T.image f) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact (ht p hp).2.2.1 hx
  have hs : ∀ u ∈ U ∪ T.image f, Smooth N u := by
    intro u h
    rcases mem_union.mp h with h|h
    · exact hu u h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have e := eq p hp
    refine ⟨fun hz => by rw [hz,mul_zero] at e; omega, fun r hr hd => ?_⟩
    apply (ht p hp).2.2.2 r hr
    rw [← e]
    exact dvd_mul_of_dvd_right hd _
  have bound := (smooth_recip N hn _ hs).trans h
  rw [sum_union dis,sum_image] at bound
  · have small := le_of_add_le_add_left bound
    refine le_trans ?_ (mul_le_mul_of_nonneg_left small (by positivity :
      (0:ℚ) ≤ (1001 / 1000) * (2 / b)))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hi : (2224:ℚ) ≤ p := by exact_mod_cast (ht p hp).1
    have ep : (b:ℚ) * f p = p+1 := by exact_mod_cast eq p hp
    have hp1 : 0 < (p:ℚ)-1 := by linarith
    rw [mul_assoc,div_mul_div_comm,ep]
    field_simp
    linarith
  · intro p hp q hq he
    have := eq p hp
    rw [he,eq q hq] at this
    omega

private def skips : Finset ℕ := (range 6).image (fun i => 4^i)

private lemma z_bound {w z : ℕ} (hw : w ∈ options) (hz : 2097153 ≤ z) :
    ∏ r ∈ ({2,3967,w,z} : Finset ℕ), ((r:ℚ)/(r-1:ℚ)) ≤
      (∑ u ∈ skips, 1/(u:ℚ)) + 668/1000 := by
  have wl := wLarge hw
  have wu := (by decide : ∀ v ∈ options, v ≤ 22531) w hw
  rw [prod_insert (by simp;omega),prod_insert (by simp;omega),prod_insert (by simp;omega),
    prod_singleton]
  have mono (a r : ℕ) (ha : 2 ≤ a) (h : a ≤ r) :
      (r:ℚ)/(r-1:ℚ) ≤ (a:ℚ)/(a-1:ℚ) := by
    have aa : (2:ℚ) ≤ a := by exact_mod_cast ha
    have rr : (a:ℚ) ≤ r := by exact_mod_cast h
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have wq : (16519:ℚ) ≤ w := by exact_mod_cast wl
  have zq : (2097153:ℚ) ≤ z := by exact_mod_cast hz
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (mono _ _ (by decide) wl) (mono _ _ (by decide) hz)
      (div_nonneg (by positivity) (by linarith)) (by norm_num)) (by norm_num)) (by norm_num)) ?_
  decide +kernel

private lemma tail_sum {w z : ℕ} (hw : w ∈ options) (hz : 2097153 ≤ z) (hz3 : z % 3 = 2)
    (pw : w.Prime) (pz : z.Prime) (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 2224 ≤ p ∧ p % 3 = 1 ∧ p ∉ roots w ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ ({3967,z,w} : Finset ℕ)) :
    ∑ p ∈ T, (2:ℚ)/(p-1:ℚ) ≤ 324 / 1000000000 := by
  have even (p) (hp : p ∈ T) : 2 ∣ p+1 := by
    have h := ht p hp
    have hodd := h.1.odd_of_ne_two (by have := h.2.1; omega)
    rw [Nat.odd_iff] at hodd
    omega
  have P : Nat.Prime 3967 := by norm_num
  have wl := wLarge hw
  have no := remaining (T.filter fun p => ¬z ∣ p+1) {2,3967,w} (box w) 2 (by decide)
    (by simp [P,pw,Nat.prime_two]) (box_smooth pw) (by
      intro p hp
      obtain ⟨h,nz⟩ := mem_filter.mp hp
      obtain ⟨pp,lo,res,out,s⟩ := ht p h
      refine ⟨lo,even p h,fun hin => ?_,fun r hr hd => ?_⟩
      · have bad := box_ok w hw _ hin
        rw [Nat.mul_div_cancel' (even p h),Nat.add_sub_cancel] at bad
        exact prime pp ((bad lo res).resolve_left out)
      by_cases h2 : r = 2
      · simp [h2]
      have := s r hr h2 hd
      simp only [mem_insert,mem_singleton] at this ⊢
      exact .inr (this.imp_right fun h => h.resolve_left (fun e => nz (e ▸ hd))))
    (3/1000000000) (by
      rw [prod_insert (by simp;omega),prod_insert (by simp;omega),prod_singleton,←mul_assoc]
      push_cast
      rw [show (2:ℚ)/(2-1) = 2 by norm_num,show (3967:ℚ)-1 = 3966 by norm_num]
      exact box_sum w hw)
  have yes := remaining (T.filter fun p => z ∣ p+1) {2,3967,w,z} skips (2*z) (by positivity)
    (by simp [P,pw,pz,Nat.prime_two]) (by
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      refine ⟨by positivity,fun r hr hd => ?_⟩
      have h := hr.dvd_of_dvd_pow hd
      rw [show (4:ℕ) = 2^2 by decide] at h
      have e := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      simp [e]) (by
      intro p hp
      obtain ⟨h,zd⟩ := mem_filter.mp hp
      obtain ⟨pp,lo,res,_,s⟩ := ht p h
      have dv := (Nat.coprime_primes Nat.prime_two pz).mpr (by omega)
      have du := dv.mul_dvd_of_dvd_of_dvd (even p h) zd
      refine ⟨lo,du,fun hin => ?_,fun r hr hd => ?_⟩
      · have he := Nat.mul_div_cancel' du
        have u3 := (by decide : ∀ x ∈ skips, x % 3 = 1) _ hin
        have bad : (2*z*((p+1)/(2*z))) % 3 = (p+1) % 3 := congrArg (fun t => t % 3) he
        rw [Nat.mul_mod,u3,Nat.mul_mod 2 z,hz3] at bad
        omega
      by_cases h2 : r = 2
      · simp [h2]
      have := s r hr h2 hd
      simp only [mem_insert,mem_singleton] at this ⊢
      exact .inr (this.imp_right Or.symm)) (668/1000) (z_bound hw hz)
  rw [←sum_filter_add_sum_filter_not T (fun p => z ∣ p+1)]
  have zq : (2097153:ℚ) ≤ z := by exact_mod_cast hz
  refine (add_le_add yes no).trans ?_
  push_cast
  have k : (2:ℚ)/(2*z:ℚ) ≤ 2/(2*2097153) := by gcongr
  linarith

private structure Conditions (P : Finset ℕ) where
  oddPrime : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2
  small : ∀ p ∈ P, p < 2224 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607
  residue : ∀ p ∈ P, 2224 ≤ p → p % 3 = 1
  closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r < 7933 → r ∣ p+1 → r ∈ P ∨ r = 3967
  simple : ∀ p ∈ P, ¬ 223 * 223 ∣ p+1
  known : ∀ p ∈ P, ∀ c ∈ fixed, c ∣ p+1 →
    (c = 3 ∧ p = 5) ∨ (c = 5 ∧ p = 19) ∨ (c = 7 ∧ p = 223) ∨
    (c = 19 ∧ p = 607) ∨ (c = 607 ∧ p = 19423) ∨ (c = 8191 ∧ p = 16381)

private lemma shapes {m d : ℕ} (hm : 0 < m) (ns : ¬d*d ∣ m)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ m → r = d) :
    ∃ i : ℕ, m = 2^i ∨ m = 2^i*d := by
  let u := m / 2^m.factorization 2
  have eq : 2^m.factorization 2 * u = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have odd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  have du : u ∣ m := ⟨_,eq.symm.trans (mul_comm _ _)⟩
  have unique (r : ℕ) (hr : r.Prime) (hd : r ∣ u) : r = d :=
    h r hr (fun e => odd (e ▸ hd)) (hd.trans du)
  refine ⟨m.factorization 2, ?_⟩
  by_cases huv : u = 1
  · left; simpa only [huv,mul_one] using eq.symm
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd huv
  rw [unique r hr rd] at rd
  obtain ⟨a,ha⟩ := rd
  by_cases he : a = 1
  · right; simpa only [ha,he,mul_one] using eq.symm
  obtain ⟨s,hs,sd⟩ := Nat.exists_prime_and_dvd he
  have ed := unique s hs (sd.trans ⟨d,ha.trans (mul_comm _ _)⟩)
  rw [ed] at sd
  exact (ns ((show d*d ∣ u from ha.symm ▸ mul_dvd_mul_left _ sd).trans du)).elim

private lemma gap {P : Finset ℕ} (H : Conditions P) (p : ℕ) (hp : p ∈ P)
    (upper : p < 7933) : p < 2224 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_contra! lo
    have hp' := H.oddPrime p hp
    have all223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r = 223 := by
      intro r hr h2 hd
      have hh := two_mul_le hr h2 hp'.1 hp'.2 hd
      have rg : r ∈ P := (H.closed p hp r hr h2 (by omega) hd).resolve_right (by omega)
      have sm := H.small r rg (ih r (by omega) rg (by omega))
      by_contra ne
      have hf : r ∈ fixed := by simp only [fixed,List.mem_cons,List.not_mem_nil]; omega
      have := H.known p hp r hf hd
      omega
    obtain ⟨i,hi⟩ := shapes (by omega : 0 < p+1) (H.simple p hp) all223
    have il : i < 13 := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
      omega
    have disc : ∀ j < 13, ¬(2225 ≤ 2^j ∧ 2^j ≤ 7933 ∧ (2^j-1)%3 = 1) ∧
        (2225 ≤ 2^j*223 → 2^j*223 ≤ 7933 → (2^j*223-1)%3 = 1 → 2^j*223 = 7136) := by decide
    have := disc i il
    have := H.residue p hp lo
    have ne : p ≠ 7135 := fun e => (by norm_num : ¬ Nat.Prime 7135) (e ▸ hp'.1)
    omega

private lemma fixed_link {P : Finset ℕ} (H : Conditions P) {p c : ℕ} (hp : p ∈ P)
    (cf : c ∈ fixed) (hd : c ∣ p+1) : A c * weight p ≤ weight c := by
  rcases H.known p hp c cf hd with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide +kernel

private lemma multipliers {k : ℕ} (kp : 0 < k) (ke : 2 ∣ k) (ku : k < 15866)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 3967) :
    (∃ i < 14, k = 2 ^ i) ∨ k = 7934 := by
  obtain ⟨i,shape⟩ := shapes kp (d:=3967)
    (fun hd => (not_le.mpr (ku.trans (by decide))) (Nat.le_of_dvd kp hd)) h
  rcases shape with e|e
  · left
    refine ⟨i,?_,e⟩
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  right
  have : i < 2 := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  interval_cases i <;> omega

private lemma cofactor {P : Finset ℕ} (H : Conditions P) {p c k : ℕ} (hp : p ∈ P)
    (pc : c.Prime ∧ c ≠ 2) (cl : c = 223 ∨ 7933 ≤ c) (eq : p+1 = c*k)
    (least : ∀ r ∈ P, r ∣ p+1 → c ≤ r) (big : ¬ cut c ≤ k) :
    (∃ i < 14, k = 2^i) ∨ (c = 223 ∧ k = 7934) := by
  have pp := (H.oddPrime p hp).1
  have kp : 0 < k := by by_contra! b; rw [show k = 0 by omega,mul_zero] at eq; omega
  have ke : 2 ∣ k := by
    have odd := pp.odd_of_ne_two (H.oddPrime p hp).2
    rw [Nat.odd_iff] at odd
    have dv : 2 ∣ c*k := eq ▸ (by omega : 2 ∣ p+1)
    exact (Nat.prime_two.dvd_mul.mp dv).resolve_left
      (fun h => pc.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pc.1).mp h).symm)
  have ku : k < 15866 := by unfold cut at big; split at big <;> omega
  suffices h : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k → r = 3967 by
    rcases multipliers kp ke ku h with h|h
    · exact .inl h
    exact .inr ⟨by unfold cut at big; split at big <;> omega,h⟩
  intro r hr h2 dv
  have dr := ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm h2)).mul_dvd_of_dvd_of_dvd ke dv
  have h2r := Nat.le_of_dvd kp dr
  have rd : r ∣ p+1 := by rw [eq]; exact dvd_mul_of_dvd_right dv c
  rcases H.closed p hp r hr h2 (by omega) rd with rt|rt
  · have hcr := least r rt rd
    have sm := H.small r rt (gap H r rt (by omega))
    have ec : c = 223 := by omega
    rcases show r = 223 ∨ r = 607 by omega with he|he
    · subst c r
      exact (H.simple p hp (by rw [eq]; exact mul_dvd_mul_left _ dv)).elim
    subst r
    have := H.known p hp 607 (by decide) rd
    subst c
    omega
  exact rt

private lemma link {P : Finset ℕ} (H : Conditions P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (hd : c ∣ p+1) (least : ∀ r ∈ P, r ∣ p+1 → c ≤ r) : A c * weight p ≤ weight c := by
  have pp := (H.oddPrime p hp).1
  have pc := H.oddPrime c hc
  have lo := two_mul_le pc.1 pc.2 pp (H.oddPrime p hp).2 hd
  have pos : 0 ≤ A c := by unfold A; positivity
  by_cases sc : c ∈ special
  · by_cases cf : c ∈ fixed
    · exact fixed_link H hp cf hd
    obtain ⟨cl,lb,far,dyadic,extra⟩ := table_ok c sc cf
    have hi : 2224 ≤ p := by
      by_contra! bad
      have := H.small p hp bad
      rcases cl with rfl|h
      · omega
      omega
    have valid' : valid c p → A c * weight p ≤ weight c := fun h =>
      (h hi (H.residue p hp hi)).resolve_left (prime pp)
    obtain ⟨k,eq⟩ := hd
    by_cases big : cut c ≤ k
    · have g := Nat.mul_le_mul_left c big
      exact (mul_le_mul_of_nonneg_left ((bounds pp).2.trans (B_anti lb (by omega))) pos).trans far
    rcases cofactor H hp pc cl eq least big with ⟨i,b,rfl⟩ | ⟨ce,e'⟩
    · apply valid'
      have h := dyadic i b
      rwa [←eq,Nat.add_sub_cancel] at h
    apply valid'
    rw [e'] at eq
    have h := extra ce
    rwa [←eq,Nat.add_sub_cancel] at h
  rw [show weight c = B c by rw [weight,if_neg sc]]
  exact (mul_le_mul_of_nonneg_left (bounds pp).2 pos).trans (B_step pc.1.two_le lo)

private lemma weight_pos {p : ℕ} (hp : p.Prime) : 0 ≤ weight p :=
  (show 0 ≤ A p by unfold A; positivity).trans (bounds hp).1

private lemma product_tail (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p)
    (sum : ∑ p ∈ T, (2:ℚ)/(p-1:ℚ) ≤ 324 / 1000000000) :
    (∏ p ∈ T, weight p) ≤ 1000000000 / 999999676 := by
  let f := fun p : ℕ => (2:ℚ)/(p-1:ℚ)
  have pos (p : ℕ) (hp : p ∈ T) : (0:ℚ) < (p:ℚ)-1 := by
    have : (1:ℚ) < p := by exact_mod_cast (ht p hp).one_lt
    linarith
  have w (p) (hp : p ∈ T) : weight p ≤ 1 + f p := by
    refine (bounds (ht p hp)).2.trans_eq ?_
    unfold B f
    have := pos p hp
    field_simp
    ring
  have h := one_sub_sum_mul_prod_le T f (fun p hp => div_nonneg (by norm_num) (pos p hp).le)
  have hi : (999999676 / 1000000000:ℚ) ≤ 1 - ∑ i ∈ T, f i := by unfold f; linarith
  have pp := prod_nonneg (s:=T) (f:=weight) (fun p hp => weight_pos (ht p hp))
  have := (mul_le_mul hi (prod_le_prod (fun p hp => weight_pos (ht p hp)) w) pp
    ((by norm_num : (0:ℚ) ≤ 999999676/1000000000).trans hi)).trans h
  linarith

private lemma leaves {w z : ℕ} (hw : w ∈ options) (hz : 2097153 ≤ z) (hz3 : z % 3 = 2)
    (pw : w.Prime) (pz : z.Prime) {P : Finset ℕ} (H : Conditions P)
    (L : Finset ℕ) (sub : L ⊆ P) (form : ∀ p ∈ L, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ p+1 → r ∈ ({3967,z,w} : Finset ℕ)) :
    (∏ p ∈ L, weight p) ≤ (1999999325/1000000000) * (1000000000/999999676) := by
  let T := L \ roots w
  have ht (p) (hp : p ∈ T) := sub (mem_sdiff.mp hp).1
  have wl := wLarge hw
  have lo (p) (hp : p ∈ T) : 2224 ≤ p := by
    by_contra! bad
    have low := H.small p (ht p hp) bad
    have out := (mem_sdiff.mp hp).2
    have h := form p (mem_sdiff.mp hp).1
    have forbid : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 3967 → ¬ r ∣ p+1 := by
      intro r hr h2 rlo dv
      have := h r hr h2 dv
      simp only [mem_insert,mem_singleton] at this
      omega
    have a := forbid 3 (by norm_num) (by decide) (by decide)
    have b := forbid 5 (by norm_num) (by decide) (by decide)
    have c := forbid 7 (by norm_num) (by decide) (by decide)
    have d := forbid 19 (by norm_num) (by decide) (by decide)
    have i : p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 31 := by
      simp only [roots,mem_union,mem_insert,mem_singleton] at out
      omega
    omega
  have pr (p) (hp : p ∈ L) := (H.oddPrime p (sub hp)).1
  have t := product_tail T (fun p hp => (H.oddPrime p (ht p hp)).1)
    (tail_sum hw hz hz3 pw pz T (fun p hp => ⟨(H.oddPrime p (ht p hp)).1, lo p hp,
      H.residue p (ht p hp) (lo p hp), (mem_sdiff.mp hp).2, form p (mem_sdiff.mp hp).1⟩))
  have big := (by decide +kernel : ∀ q ∈ options, ∀ p ∈ roots q, (1:ℚ) ≤ weight p) w hw
  have small : ∏ p ∈ L ∩ roots w, weight p ≤ ∏ p ∈ roots w, weight p := by
    exact prod_le_prod_of_subset_of_one_le inter_subset_right
      (fun p hp => weight_pos (pr p (mem_inter.mp hp).1)) (fun p hp _ => big p hp)
  rw [←prod_inter_mul_prod_sdiff L (roots w)]
  exact mul_le_mul (small.trans (roots_bound w hw)) t
    (prod_nonneg (fun p hp => weight_pos (pr p (mem_sdiff.mp hp).1))) (by norm_num)

private lemma path_product {w z : ℕ} (hw : w ∈ options) (hz : 2097153 ≤ z) (hz3 : z % 3 = 2)
    (pw : w.Prime) (pz : z.Prime) {P : Finset ℕ} (H : Conditions P)
    (out : ∀ p ∈ P, p ∉ ({3967,z,w} : Finset ℕ))
    (closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3967,z,w} : Finset ℕ) →
      ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (uniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3967,z,w} : Finset ℕ) →
      ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p = q) :
    (∏ p ∈ P, A p) ≤ (1999999325/1000000000) * (1000000000/999999676) := by
  obtain ⟨g,hg⟩ := exists_child {3967,z,w}
  have r := path_bound g weight P.card P rfl (fun p hp => (H.oddPrime p hp).1.pos)
    (by
      intro p hp h
      have c := H.oddPrime _ h
      have := two_mul_le c.1 c.2 (H.oddPrime p hp).1 (H.oddPrime p hp).2 (hg p).1
      have := c.1.two_le
      omega)
    (fun p hp q hq h e => uniq _ (H.oddPrime _ h).1 (H.oddPrime _ h).2 (out _ h)
      p hp q hq (hg p).1 (e ▸ (hg q).1))
    (fun p hp => (bounds (H.oddPrime p hp).1).1)
    (fun p hp h => link H hp h (hg p).1 (fun r hr dv => (hg p).2.2.2 r
      (H.oddPrime r hr).1 (H.oddPrime r hr).2 (out r hr) dv))
  refine r.trans (leaves hw hz hz3 pw pz H _ (filter_subset _ _) ?_)
  intro p hp
  obtain ⟨h,hgout⟩ := mem_filter.mp hp
  by_cases one : g p = 1
  · exact (hg p).2.1 one
  have c := (hg p).2.2.1 one
  exact (hgout (closed _ c.1 c.2.1 c.2.2 p h (hg p).1)).elim

private lemma abundance {P : Finset ℕ} {m K K' : ℕ} (pos : ∀ p ∈ P, 0 < p)
    (hK : 0 < K) (hm : 64 < m) (kr : (K':ℚ)/K ≤ 1 + 1/100000000)
    (E : (2^m+1)*K'*(∏ p ∈ P, (p+1)) = 2^(m+1)*K*∏ p ∈ P,p)
    (cap : (∏ p ∈ P, A p) ≤ (1999999325/1000000000) * (1000000000/999999676)) : False := by
  have C : ((2:ℚ)^m+1)*K'*(∏ p ∈ P, ((p:ℚ)+1)) = 2^(m+1)*K*∏ p ∈ P,(p:ℚ) := by
    have e := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at e
    exact e
  have pp : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have eq : (1 + 1/(2:ℚ)^m) * ((K':ℚ)/K) * (∏ p ∈ P, A p) = 2 := by
    have e : ∏ p ∈ P, A p = (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P,(p:ℚ) := by
      rw [←prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      have := pos p hp
      unfold A
      field_simp
    rw [e]
    field_simp
    rw [pow_succ] at C
    linarith
  have bin : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^64 := by
    gcongr
    norm_num
  have r := mul_le_mul (mul_le_mul bin kr (by positivity) (by positivity)) cap
    (prod_nonneg (fun p _ => by unfold A; positivity)) (by positivity)
  rw [eq] at r
  norm_num at r

private lemma repeated {w z : ℕ} (hw : w ∈ options) (hz : 2097153 ≤ z)
    (e : ℕ → ℕ) (h3 : 7 ≤ e 3967) (hw2 : 2 ≤ e w) (hz2 : 2 ≤ e z) :
    ((↑(∏ q ∈ ({3967,z,w} : Finset ℕ), (1+q^e q):ℕ):ℚ) /
      ↑(∏ q ∈ ({3967,z,w} : Finset ℕ), q^e q:ℕ)) ≤ 1 + 1/100000000 := by
  have wl := (by decide : ∀ q ∈ options, 16519 ≤ q ∧ q ≤ 22531) w hw
  have pos := wl.1
  push_cast
  rw [←prod_div_distrib,prod_insert (by simp;omega),prod_insert (by simp;omega),prod_singleton]
  have mono (a q b : ℕ) (ha : 1 ≤ a) (le : a ≤ q) (t : b ≤ e q) :
      (1 + (q:ℚ)^e q) / (q:ℚ)^e q ≤ 1 + 1/(a:ℚ)^b := by
    have hp : 0 < q := by omega
    rw [add_comm,add_div,div_self (by positivity)]
    gcongr
    exact_mod_cast ((Nat.pow_le_pow_left le b).trans (Nat.pow_le_pow_right hp t))
  have h := mul_le_mul (mono 3967 _ 7 (by decide) le_rfl h3)
    (mul_le_mul (mono 2097153 _ 2 (by decide) hz hz2) (mono 16519 _ 2 (by decide) wl.1 hw2)
      (by positivity) (by positivity)) (by positivity) (by positivity)
  exact h.trans (by norm_num)

private lemma bound_from_balance {P : Finset ℕ} {m w z K K' : ℕ} (hw : w ∈ options)
    (hz : 2097153 ≤ z) (hz3 : z % 3 = 2) (pw : w.Prime) (pz : z.Prime)
    (H : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (out : ∀ p ∈ P, p ∉ ({3967,z,w} : Finset ℕ))
    (small : ∀ p ∈ P, p < 2224 → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (res : ∀ p ∈ P, 2224 ≤ p → p % 3 = 1)
    (given : ∀ p ∈ ([5,19,223,607,16381,19423] : List ℕ), p ∈ P)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({3967,z,w} : Finset ℕ)) (h31 : 31 ∣ K')
    (E : (2^m+1)*K'*(∏ p ∈ P, (p+1)) = 2^(m+1)*K*∏ p ∈ P,p) :
    (∏ p ∈ P, A p) ≤ (1999999325/1000000000) * (1000000000/999999676) := by
  obtain ⟨closed,_,uniq,_,_,free,_,used⟩ := facts H hK E
  have wl := wLarge hw
  have ex (c : ℕ) (lo : c ≤ 8191) (ne : c ≠ 3967) : c ∉ ({3967,z,w} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]; omega
  refine path_product hw hz hz3 pw pz ⟨H,small,res,?_,?_,?_⟩ out closed uniq
  · intro p hp r pr h2 lt dv
    by_cases e : r = 3967
    · exact .inr e
    exact .inl (closed r pr h2 (ex r (by omega) e) p hp dv)
  · exact fun p hp => free 223 (by norm_num) (by decide) (ex _ (by decide) (by decide)) p hp
  intro p hp c hc dv
  have known (c q : ℕ) (pc : c.Prime) (c2 : c ≠ 2) (lo : c ≤ 8191) (ne : c ≠ 3967)
      (h : q ∈ ([5,19,223,607,16381,19423] : List ℕ)) (dq : c ∣ q+1) (dp : c ∣ p+1) :
      p = q := uniq c pc c2 (ex c lo ne) p hp q (given q h) dp dq
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨rfl,known 3 5 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) dv⟩
  · exact .inr (.inl ⟨rfl,known 5 19 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) dv⟩)
  · exact .inr (.inr (.inl ⟨rfl,known 7 223 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) dv⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl,known 19 607 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) dv⟩)))
  · exact (used 31 (by norm_num) (by decide) (ex _ (by decide) (by decide)) h31 p hp dv).elim
  · right; right; right; right; left
    exact ⟨rfl,known 607 19423 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) dv⟩
  right; right; right; right; right
  exact ⟨rfl,known 8191 16381 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) dv⟩

private lemma exclude {n z w : ℕ} (hw : w ∈ options) (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ ({3967,z,w} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (small : ∀ p : ℕ, p.Prime → p ∣ n → p < 2224 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (res : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ ({3967,z,w} : Finset ℕ) ∧ Even (n.factorization q) ∧ 7756 ≤ q)
    (hodd : n.factorization 3967 % 2 = 1) (he : 7 ≤ n.factorization 3967)
    (h16381 : 16381 ∣ n) (h19423 : 19423 ∣ n) (hz3 : z % 3 = 2)
    (hz : 2097153 ≤ z) (hm : 64 < padicValNat 2 n) : False := by
  let S : Finset ℕ := {3967,z,w}
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
  have n0 := h.2.ne'
  have fac := Nat.factorization_def n Nat.prime_two
  have two : 2 ∣ n := by
    simpa only [pow_one] using (Nat.prime_two.pow_dvd_iff_le_factorization n0).mpr
      (show 1 ≤ n.factorization 2 by rw [fac]; exact Nat.le_trans (by decide : 1 ≤ 64) hm.le)
  have Z := (hS z).mp (by simp)
  have W := (hS w).mp (by simp)
  have E := kernel_balance (N:=S) h two (by
    intro r hr h2 out
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hr)
    have bad : ¬ 2 ≤ n.factorization r := fun le =>
      out ((hS r).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization n0).mpr le⟩)
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge bad)) pos)
  have eq : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = S := by
    ext p
    refine ⟨fun x => (mem_filter.mp x).2,fun x => mem_filter.mpr ⟨?_,x⟩⟩
    obtain ⟨pr,h2,dv⟩ := (hS p).mp x
    exact mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_pow_dvd (by decide) dv,n0⟩⟩
  rw [eq,fac] at E
  have pk : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S := by
    intro p hp
    obtain ⟨hx,out⟩ := mem_filter.mp hp
    have mp := mem_of_mem_erase hx
    exact ⟨Nat.prime_of_mem_primeFactors mp,ne_of_mem_erase hx,Nat.dvd_of_mem_primeFactors mp,out⟩
  have kp : 0 < ∏ q ∈ S, q^n.factorization q := prod_pos (fun q hq =>
    pow_pos ((hS q).mp hq).1.pos _)
  refine abundance (P:=P) (fun p hp => (pk p hp).1.pos) kp hm
    (repeated hw hz n.factorization he ((W.1.pow_dvd_iff_le_factorization n0).mp W.2.2)
      ((Z.1.pow_dvd_iff_le_factorization n0).mp Z.2.2)) E ?_
  refine bound_from_balance hw hz hz3 W.1 Z.1
    (fun p hp => ⟨(pk p hp).1,(pk p hp).2.1⟩) (fun p hp => (pk p hp).2.2.2)
    (fun p hp lo => (small p (pk p hp).1 (pk p hp).2.2.1 lo).resolve_left (pk p hp).2.1)
    ?_ ?_ ?_ ?_ E
  · intro p hp lo
    obtain ⟨pr,h2,dv,out⟩ := pk p hp
    have bad : p % 3 ≠ 2 := fun he => out (res p pr h2
      (ne_of_gt (lt_of_lt_of_le (by decide : 5 < 2224) lo)) he dv).1
    have ne : ¬ 3 ∣ p := fun h' => (ne_of_gt (lt_of_lt_of_le (by decide : 3 < 2224) lo))
      ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) pr).mp h').symm
    clear * - bad ne
    omega
  · intro p hp
    have ne : p ∉ S := by
      have hh := (by decide : ∀ a ∈ options, ∀ q ∈ ([5,19,223,607,16381,19423] : List ℕ),
        q ≠ 3967 ∧ q < 2097153 ∧ q ≠ a) w hw p hp
      simp only [S,mem_insert,mem_singleton]
      exact fun h => (h.resolve_left hh.1).elim (ne_of_lt (hh.2.1.trans_le hz)) hh.2.2
    have pr : p.Prime ∧ p ≠ 2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨pr.2,Nat.mem_primeFactors.mpr ⟨pr.1,?_,n0⟩⟩,ne⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro c pc dvd
    obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff pc.prime _).mp dvd
    rw [(Nat.prime_dvd_prime_iff_eq pc ((hS p).mp hp).1).mp (pc.dvd_of_dvd_pow dp)]
    exact hp
  · refine Dvd.dvd.trans ?_ (dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q)
      (show 3967 ∈ S by simp [S]))
    have odd : Odd (n.factorization 3967) := Nat.odd_iff.mpr hodd
    rw [add_comm]
    apply (by decide : 31 ∣ (3967:ℕ)+1).trans
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 3967 1

end ThreeExclusions

open ThreeExclusions

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H2_R2.H1 := by
  rintro n z w S h hs _ h5 _ h19 _ h223 h607 small res odd he _ _ h16381 h19423 rfl hz3 _ hz hm
  have out : w ∉ options := fun hw => exclude hw h hs h5 h19 h223 h607 small res odd he
    h16381 h19423 hz3 hz hm
  simpa [options] using out
