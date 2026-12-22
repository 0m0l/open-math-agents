import OMAStatements.S_oeis_a265652

-- Reduction oeis-a265652.R2 of OEIS A265652.
-- Credit: @yuka30240
--
-- The odd route uses the distinct-prime Goldbach condition of the OEIS
-- entry. For even values, vary the exponents of 3 on the two sides.
-- The prime coefficients are deliberately unequal. Switching the first
-- anchor from 3 to 21 moves the forbidden class at 13.
--
-- All three binary prime assertions remain open.

namespace OMA.R_oeis_a265652_R2

open OMA.S_oeis_a265652 ArithmeticFunction Finset

/-- Distinct-prime Goldbach. -/
def H1 : Prop := ∀ r : ℕ, 6 < r → Even r →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = r

/-- The form with coefficients 4 and 13 on its admissible classes. -/
def H2 : Prop := ∀ r : ℕ, 4083 < r → Odd r → ¬ 13 ∣ r →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 < p ∧ 7 < q ∧ p ≠ q ∧ 4*p + 13*q = r

/-- The alternate form is only needed on one progression. -/
def H3 : Prop := ∀ r : ℕ, 65495 < r → r % 26 = 11 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 < p ∧ 7 < q ∧ p ≠ q ∧ 32*p + 13*q = r

lemma ordered {n k m : ℕ} (hn : 0 < n) (hk : 0 < k) (he : T n k = m) :
    ∃ a b : ℕ, 1 ≤ b ∧ b ≤ a ∧ T a b = m := by
  rcases le_total k n with h|h
  · exact ⟨n, k, hk, h, he⟩
  · exact ⟨k, n, hn, h, by simpa only [T, union_comm] using he⟩

lemma add_common {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    T n k + sigma 1 (n.gcd k) = sigma 1 n + sigma 1 k := by
  have hi : n.divisors ∩ k.divisors = (n.gcd k).divisors := by
    ext d
    simp [Nat.mem_divisors, hn.ne', hk.ne', (Nat.gcd_pos_of_pos_left k hn).ne',
      Nat.dvd_gcd_iff]
  simp only [T, sigma_one_apply, ← hi]
  exact sum_union_inter

lemma prime_sum {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simp [sigma_one_apply, hp.divisors, hp.ne_one.symm, add_comm]

lemma one_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hpk : p.Coprime k) :
    T p k = p + sigma 1 k := by
  have h := add_common hp.pos hk
  rw [hpk.gcd_eq_one, prime_sum hp, sigma_one_apply 1, Nat.divisors_one,
    sum_singleton] at h
  omega

lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    T p q = p + q + 1 := by
  rw [one_prime hp hq.pos ((Nat.coprime_primes hp hq).mpr hne), prime_sum hq]
  omega

/-- Adding separate primes preserves the common divisors of the anchors. -/
lemma linear_pair {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpa : p.Coprime a) (hpb : p.Coprime b)
    (hqa : q.Coprime a) (hqb : q.Coprime b) :
    T (a*p) (b*q) + sigma 1 (a.gcd b) =
      sigma 1 a * (p+1) + sigma 1 b * (q+1) := by
  have h := add_common (Nat.mul_pos ha hp.pos) (Nat.mul_pos hb hq.pos)
  have hpq := (Nat.coprime_primes hp hq).mpr hne
  rw [(hpb.mul_right hpq).gcd_mul_right_cancel a, hqa.gcd_mul_right_cancel_right b,
    isMultiplicative_sigma.map_mul_of_coprime hpa.symm.gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime hqb.symm.gcd_eq_one,
    prime_sum hp, prime_sum hq] at h
  exact h

lemma small_factors {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    p.Coprime 3 ∧ p.Coprime 9 ∧ p.Coprime 21 := by
  have h3 : p.Coprime 3 :=
    hp.coprime_iff_not_dvd.mpr (fun d => (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) d))
  have h7 : p.Coprime 7 :=
    hp.coprime_iff_not_dvd.mpr (fun d => (by omega : ¬p ≤ 7) (Nat.le_of_dvd (by decide) d))
  exact ⟨h3, h3.mul_right h3, h3.mul_right h7⟩

lemma even_first {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : 7 < p)
    (k : 7 < q) (hne : p ≠ q) : T (3*p) (9*q) = 4*p + 13*q + 13 := by
  obtain ⟨pa,pb,_⟩ := small_factors hp h
  obtain ⟨qa,qb,_⟩ := small_factors hq k
  have e := linear_pair (by decide) (by decide) hp hq hne pa pb qa qb
  rw [show Nat.gcd 3 9 = 3 by decide, show sigma 1 3 = 4 by decide,
    show sigma 1 9 = 13 by decide] at e
  omega

lemma even_second {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : 7 < p)
    (k : 7 < q) (hne : p ≠ q) : T (21*p) (9*q) = 32*p + 13*q + 41 := by
  obtain ⟨_,pb,pa⟩ := small_factors hp h
  obtain ⟨_,qb,qa⟩ := small_factors hq k
  have e := linear_pair (by decide) (by decide) hp hq hne pa pb qa qb
  rw [show Nat.gcd 21 9 = 3 by decide, show sigma 1 3 = 4 by decide,
    show sigma 1 9 = 13 by decide, show sigma 1 21 = 32 by decide] at e
  omega

/-- A nondegenerate affine expression misses zero except in at most
one residue class modulo a prime. -/
lemma at_most_one {l c x y i j : ℕ} (hl : l.Prime)
    (guard : l ∣ c → ¬ (x ≡ y [MOD l])) (hi : i < l) (hj : j < l)
    (ei : x + c*i ≡ y [MOD l]) (ej : x + c*j ≡ y [MOD l]) : i = j := by
  have hc : ¬ l ∣ c := by
    intro hd
    have hm : c*i ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)
    apply guard hd
    exact (show x ≡ x+c*i [MOD l] by simpa using (hm.add_left x).symm).trans ei
  have h := Nat.ModEq.add_left_cancel' x (ei.trans ej.symm)
  exact (h.cancel_left_of_coprime (hl.coprime_iff_not_dvd.mpr hc).gcd_eq_one).eq_of_lt_of_lt hi hj

lemma avoid_two {l a b x y : ℕ} (hl : l.Prime) (hx : Odd x) (hy : Odd y)
    (hbx : b.Coprime x) (hay : a.Coprime y) :
    ∃ t : ℕ, ¬ (x+b*t ≡ 0 [MOD l]) ∧ ¬ (a*t ≡ y [MOD l]) := by
  by_cases ht : l = 2
  · subst l
    rw [Nat.odd_iff] at hx hy
    exact ⟨0, by simp [Nat.ModEq, hx], by simp [Nat.ModEq, hy]⟩
  have gt : 2 < l := lt_of_le_of_ne hl.two_le (Ne.symm ht)
  let P := fun i => x+b*i ≡ 0 [MOD l]
  let Q := fun i => a*i ≡ y [MOD l]
  have singleP (i j) (hi : i < l) (hj : j < l) (p : P i) (q : P j) : i = j := by
    apply at_most_one hl _ hi hj p q
    intro hd h
    exact hl.ne_one (Nat.dvd_one.mp
      (hbx.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.modEq_zero_iff_dvd.mp h)))
  have singleQ (i j) (hi : i < l) (hj : j < l) (p : Q i) (q : Q j) : i = j := by
    apply at_most_one (x := 0) (c := a) (y := y) hl _ hi hj
      (by simpa only [zero_add] using p) (by simpa only [zero_add] using q)
    intro hd h
    exact hl.ne_one (Nat.dvd_one.mp
      (hay.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.modEq_zero_iff_dvd.mp h.symm)))
  by_contra none
  have cover (i : ℕ) : P i ∨ Q i := by
    by_cases h : P i
    · exact .inl h
    · exact .inr (by by_contra q; exact none ⟨i, h, q⟩)
  have impossible (i j : ℕ) (hi : i < l) (hj : j < l) (ne : i ≠ j) :
      ¬(P i ∧ P j) ∧ ¬(Q i ∧ Q j) :=
    ⟨fun h => ne (singleP i j hi hj h.1 h.2), fun h => ne (singleQ i j hi hj h.1 h.2)⟩
  have i01 := impossible 0 1 (by omega) (by omega) (by decide)
  have i02 := impossible 0 2 (by omega) gt (by decide)
  have i12 := impossible 1 2 (by omega) gt (by decide)
  have c0 := cover 0
  have c1 := cover 1
  have c2 := cover 2
  rcases c0 with h|h
  · exact i12.2 ⟨c1.resolve_left (fun e => i01.1 ⟨h,e⟩),
      c2.resolve_left (fun e => i02.1 ⟨h,e⟩)⟩
  · exact i12.1 ⟨c1.resolve_right (fun e => i01.2 ⟨h,e⟩),
      c2.resolve_right (fun e => i02.2 ⟨h,e⟩)⟩

/-- Move on the line of solutions by (b*t,-a*t), first avoiding
each prime divisor of the modulus and then combining the choices.
The correction to the second coordinate is kept nonnegative. -/
lemma lift_linear {a b x y D : ℕ} (hD : 0 < D) (hx : Odd x) (hy : Odd y)
    (hbx : b.Coprime x) (hay : a.Coprime y) (L : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ L < p ∧ p < q ∧
      a*p + b*q ≡ a*x + b*y [MOD D] := by
  have local_ok (l : ℕ) (hl : l ∈ D.primeFactors) :
      ∃ t : ℕ, ¬ (x+b*t ≡ 0 [MOD l]) ∧ ¬ (a*t ≡ y [MOD l]) :=
    avoid_two (Nat.prime_of_mem_primeFactors hl) hx hy hbx hay
  choose! w hw using local_ok
  obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset w id D.primeFactors
    (fun _ hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)
    (fun _ hl _ hm => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl)
      (Nat.prime_of_mem_primeFactors hm)).mpr)
  let u := x + b*t
  let v := y + a*(D-t%D)
  have vt : v + a*t ≡ y [MOD D] := by
    have hm : t ≡ t%D [MOD D] := by simp [Nat.ModEq]
    have hz : D-t%D + t ≡ 0 [MOD D] := by
      apply (hm.add_left (D-t%D)).trans
      rw [Nat.sub_add_cancel (Nat.mod_lt t hD).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)
    unfold v
    rw [add_assoc, ← mul_add]
    simpa only [mul_zero, add_zero] using (hz.mul_left a).add_left y
  have hu : u.Coprime D := by
    apply Nat.coprime_of_dvd
    intro l hl du dD
    have hmem := Nat.mem_primeFactors.mpr ⟨hl,dD,hD.ne'⟩
    have e : t ≡ w l [MOD l] := ht l hmem
    apply (hw l hmem).1
    exact ((e.mul_left b).add_left x).symm.trans (Nat.modEq_zero_iff_dvd.mpr du)
  have hv : v.Coprime D := by
    apply Nat.coprime_of_dvd
    intro l hl dv dD
    have hmem := Nat.mem_primeFactors.mpr ⟨hl,dD,hD.ne'⟩
    have e : t ≡ w l [MOD l] := ht l hmem
    have z := Nat.modEq_zero_iff_dvd.mpr dv
    apply (hw l hmem).2
    have left : a * w l ≡ v + a*t [MOD l] := by
      simpa only [zero_add] using (z.add (e.mul_left a)).symm
    exact left.trans (vt.of_dvd dD)
  obtain ⟨p,pl,hp,pu⟩ := Nat.forall_exists_prime_gt_and_modEq L hD.ne' hu
  obtain ⟨q,qp,hq,qv⟩ := Nat.forall_exists_prime_gt_and_modEq p hD.ne' hv
  refine ⟨p,q,hp,hq,pl,qp,((pu.mul_left a).add (qv.mul_left b)).trans ?_⟩
  rw [show a*u + b*v = a*x + b*(v+a*t) by unfold u; ring]
  exact (vt.mul_left b).add_left (a*x)

lemma local_goldbach {r D : ℕ} (hD : 0 < D) (hr : Even r) (L : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ L < p ∧ p < q ∧ p + q ≡ r [MOD D] := by
  rw [Nat.even_iff] at hr
  have hx : Odd (r+1) := by rw [Nat.odd_iff]; omega
  have hy : Odd (2*D-1) := by rw [Nat.odd_iff]; omega
  obtain ⟨p,q,hp,hq,l,k,e⟩ :=
    lift_linear hD hx hy (Nat.coprime_one_left _) (Nat.coprime_one_left _) L
  simp only [one_mul] at e
  refine ⟨p,q,hp,hq,l,k,e.trans ?_⟩
  rw [show r+1+(2*D-1) = r+2*D by omega]
  exact Nat.add_mul_mod_self_right _ _ _

lemma local_first {r D : ℕ} (hD : 0 < D) (hr : Odd r) (hd : ¬13 ∣ r) (L : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ L < p ∧ p < q ∧ 4*p + 13*q ≡ r [MOD D] := by
  have hx := (by decide : Odd (23:ℕ)).mul hr
  have hy := ((by decide : Odd (7:ℕ)).mul hr).mul
    (show Odd (2*D-1) by rw [Nat.odd_iff]; omega)
  have bx := (by decide : Nat.Coprime 13 23).mul_right
    ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hd)
  have ay : Nat.Coprime 4 (7*r*(2*D-1)) := (Nat.coprime_two_left.mpr hy).pow_left 2
  obtain ⟨p,q,hp,hq,l,k,e⟩ := lift_linear hD hx hy bx ay L
  refine ⟨p,q,hp,hq,l,k,e.trans ?_⟩
  have iden : 4*(23*r) + 13*(7*r*(2*D-1)) = r+D*(182*r) := by
    have h : (2*D-1)+1 = 2*D := by omega
    calc
      _ = r + 91*r*((2*D-1)+1) := by ring
      _ = _ := by rw [h]; ring
  rw [iden]
  exact Nat.add_mul_mod_self_left _ _ _

lemma local_second {r D : ℕ} (hD : 0 < D) (hr : Odd r) (hd : ¬13 ∣ r) (L : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ L < p ∧ p < q ∧ 32*p + 13*q ≡ r [MOD D] := by
  have hx := (by decide : Odd (11:ℕ)).mul hr
  have hy := ((by decide : Odd (27:ℕ)).mul hr).mul
    (show Odd (2*D-1) by rw [Nat.odd_iff]; omega)
  have bx := (by decide : Nat.Coprime 13 11).mul_right
    ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hd)
  have ay : Nat.Coprime 32 (27*r*(2*D-1)) := (Nat.coprime_two_left.mpr hy).pow_left 5
  obtain ⟨p,q,hp,hq,l,k,e⟩ := lift_linear hD hx hy bx ay L
  refine ⟨p,q,hp,hq,l,k,e.trans ?_⟩
  have iden : 32*(11*r) + 13*(27*r*(2*D-1)) = r+D*(702*r) := by
    have h : (2*D-1)+1 = 2*D := by omega
    calc
      _ = r + 351*r*((2*D-1)+1) := by ring
      _ = _ := by rw [h]; ring
  rw [iden]
  exact Nat.add_mul_mod_self_left _ _ _

lemma ordered_mod {a b m D L : ℕ} (ha : L < a) (hb : L < b) (h : T a b ≡ m [MOD D]) :
    ∃ n k : ℕ, L < k ∧ k ≤ n ∧ T n k ≡ m [MOD D] := by
  rcases le_total b a with low|low
  · exact ⟨a,b,hb,low,h⟩
  · exact ⟨b,a,ha,low,by simpa only [T, union_comm] using h⟩

/-- Unconditional local result. Every residue class contains values
with both indices arbitrarily large, using just these three families.
No Goldbach conjecture is used in this theorem. -/
theorem all_residues (D m L : ℕ) (hD : 0 < D) :
    ∃ n k : ℕ, L < k ∧ k ≤ n ∧ T n k ≡ m [MOD D] := by
  let M := m+52*D
  have big : 41 < M := by unfold M; omega
  have mm : M ≡ m [MOD D] := Nat.add_mul_mod_self_right _ _ _
  by_cases parity : M % 2 = 0
  · by_cases d : 13 ∣ M
    · obtain ⟨p,q,hp,hq,l,k,e⟩ := local_second (r := M-41) hD
        (by rw [Nat.odd_iff]; omega) (by omega) (L+7)
      have h := e.add_right 41
      rw [Nat.sub_add_cancel (by omega : 41 ≤ M)] at h
      apply ordered_mod (a := 21*p) (b := 9*q) (by omega) (by omega)
      rw [even_second hp hq (by omega) (by omega) k.ne]
      exact h.trans mm
    · obtain ⟨p,q,hp,hq,l,k,e⟩ := local_first (r := M-13) hD
        (by rw [Nat.odd_iff]; omega) (by omega) (L+7)
      have h := e.add_right 13
      rw [Nat.sub_add_cancel (by omega : 13 ≤ M)] at h
      apply ordered_mod (a := 3*p) (b := 9*q) (by omega) (by omega)
      rw [even_first hp hq (by omega) (by omega) k.ne]
      exact h.trans mm
  · obtain ⟨p,q,hp,hq,l,k,e⟩ := local_goldbach (r := M-1) hD
      (by rw [Nat.even_iff]; omega) L
    have h := e.add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at h
    apply ordered_mod l (l.trans k)
    rw [two_primes hp hq k.ne]
    exact h.trans mm

/-- Below 256² a composite has a prime factor dividing 255!. -/
lemma prime_test {p : ℕ} (hp : 1 < p) (lt : p < 256^2)
    (h : (if p ≤ 255 then decide p.Prime else decide (p.Coprime (Nat.factorial 255))) = true) :
    p.Prime := by
  split at h
  · exact of_decide_eq_true h
  · have hcop := of_decide_eq_true h
    by_contra hc
    have hsq := Nat.minFac_sq_le_self (by omega) hc
    have hs : p.minFac ≤ 255 := by
      by_contra! bad
      have : 256^2 ≤ p.minFac^2 := Nat.pow_le_pow_left bad 2
      omega
    have hd := Nat.dvd_factorial (Nat.minFac_pos p) hs
    have hu := Nat.dvd_gcd (Nat.minFac_dvd p) hd
    rw [hcop.gcd_eq_one] at hu
    exact (Nat.minFac_prime hp.ne').ne_one (Nat.dvd_one.mp hu)

lemma shift_test (shifts : List (ℕ × ℕ))
    (correct : (shifts.all (fun z => decide (0 < z.1) && (sigma 1 z.1 == z.2))) = true)
    (m : ℕ) (lt : m < 256^2)
    (h : (shifts.any (fun z =>
      let p := m - z.2
      (decide (1 < p) && decide (p.Coprime z.1)) &&
      (if p ≤ 255 then decide p.Prime else decide (p.Coprime (Nat.factorial 255))))) = true) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ T n k = m := by
  obtain ⟨⟨k,s⟩, hk, hp⟩ := List.any_eq_true.mp h
  have hks := List.all_eq_true.mp correct (k,s) hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hks
  change ((decide (1 < m-s) && decide ((m-s).Coprime k)) &&
      (if m-s ≤ 255 then decide (m-s).Prime else decide ((m-s).Coprime (Nat.factorial 255))))
    = true at hp
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨hpos, hc⟩, htest⟩ := hp
  have prim := prime_test hpos (by omega) htest
  apply ordered prim.pos hks.1
  rw [one_prime prim hks.1 hc, hks.2]
  omega

/- Check two short lists of targets, rather than every even input up to
65536. The shift list is shared by both checks. All 28 divisor sums
and all the prime tests are evaluated inside the kernel. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
lemma finite_even {m : ℕ} (hm : 2 < m) (he : Even m)
    (small : m ≤ 4096 ∨ (13 ∣ m ∧ m ≤ 65536)) :
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ T n k = m := by
  let shifts : List (ℕ × ℕ) :=
    [(8,15), (16,31), (32,63), (64,127), (361,381), (121,133), (2401,2801),
     (162,363), (289,307), (648,1815), (81,121), (529,553), (338,549),
     (4,7), (49,57), (2209,2257), (676,1281), (2,3), (625,781), (578,921),
     (50,93), (729,1093), (4624,9517), (128,255), (2116,3871), (1,1),
     (18,39), (392,855)]
  let check := fun t : ℕ => shifts.any (fun z =>
    let p := t - z.2
    (decide (1 < p) && decide (p.Coprime z.1)) &&
    (if p ≤ 255 then decide p.Prime else decide (p.Coprime (Nat.factorial 255))))
  have correct : (shifts.all (fun z => decide (0 < z.1) && (sigma 1 z.1 == z.2))) = true := by
    unfold shifts
    decide +kernel
  have small1 : ((List.range 2047).all fun i => check (2*(i+2))) = true := by
    unfold check shifts
    decide +kernel
  have small2 : ((List.range 2520).all fun i => check (26*(i+1))) = true := by
    unfold check shifts
    decide +kernel
  rw [Nat.even_iff] at he
  apply shift_test shifts correct m (by omega)
  change check m = true
  rcases small with s|⟨d,s⟩
  · have h := List.all_eq_true.mp small1 (m/2-2) (List.mem_range.mpr (by omega))
    rwa [show 2*(m/2-2+2) = m by omega] at h
  · have h := List.all_eq_true.mp small2 (m/26-1) (List.mem_range.mpr (by omega))
    rwa [show 26*(m/26-1+1) = m by omega] at h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a265652.main := by
  intro oddPair first second m pos h2 h5
  by_cases he : Even m
  · by_cases small : m ≤ 4096 ∨ (13 ∣ m ∧ m ≤ 65536)
    · apply finite_even _ he small
      rw [Nat.even_iff] at he
      omega
    rw [Nat.even_iff] at he
    by_cases d : 13 ∣ m
    · obtain ⟨p,q,hp,hq,h,k,hne,eqn⟩ := second (m-41) (by omega) (by omega)
      exact ordered (Nat.mul_pos (by decide : 0 < 21) hp.pos)
        (Nat.mul_pos (by decide : 0 < 9) hq.pos) ((even_second hp hq h k hne).trans (by omega))
    · obtain ⟨p,q,hp,hq,h,k,hne,eqn⟩ := first (m-13) (by omega)
        (by rw [Nat.odd_iff]; omega) (by omega)
      exact ordered (Nat.mul_pos (by decide : 0 < 3) hp.pos)
        (Nat.mul_pos (by decide : 0 < 9) hq.pos) ((even_first hp hq h k hne).trans (by omega))
  · rw [Nat.even_iff] at he
    by_cases h : 7 < m
    · obtain ⟨p,q,hp,hq,hne,eqn⟩ := oddPair (m-1) (by omega) (by rw [Nat.even_iff]; omega)
      exact ordered hp.pos hq.pos ((two_primes hp hq hne).trans (by omega))
    · have : m = 1 ∨ m = 3 ∨ m = 7 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨1,1,by decide,by decide,by decide⟩
      · exact ⟨2,1,by decide,by decide,by decide⟩
      · exact ⟨4,1,by decide,by decide,by decide⟩

end OMA.R_oeis_a265652_R2
