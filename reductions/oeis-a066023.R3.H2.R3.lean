import OMAReductions.R_oeis_a066023_R3

/-!
The dominant primary divisor determines the canonical candidate M.
Every interior root has a nontrivial cyclotomic witness, even when a
shifted witness is available. After removing the principal residue, the
remaining cyclotomic modulus has size at least the base. Its prime
divisors keep their full multiplicities. The two cases distinguish
one such prime from multiple distinct primes.

The primary lifting and canonical remainder proof are inherited from
the merged reduction oeis-a066023.R3.H2.R2.
-/

namespace OMA.R_oeis_a066023_R3_H2_R3


/-- Cancellation of the simple common seventh root lifts to the full prime power. -/
theorem lift_seven {p k : ℕ} (hp : p.Prime) (h7 : p ≠ 7) {x y : ℤ}
    (hy : ¬ (p : ℤ) ∣ y) (hxy : (p : ℤ) ∣ x-y)
    (hd : (p : ℤ)^k ∣ x^7-y^7) : (p : ℤ)^k ∣ x-y := by
  let T := x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6
  have he : x^7-y^7 = (x-y)*T := by dsimp [T]; ring
  rw [he] at hd
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right _ ?_ hd
  intro h
  let : Fact p.Prime := ⟨hp⟩
  have hX : (x : ZMod p) = y := sub_eq_zero.mp (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hxy)
  have hY : (y : ZMod p) ≠ 0 := fun h => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hs : (7 : ZMod p) ≠ 0 := by
    intro hh
    have hnat : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp hh
    exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hnat)
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  dsimp [T] at ht
  push_cast at ht
  rw [hX] at ht
  exact (mul_ne_zero hs (pow_ne_zero 6 hY)) (by linear_combination ht)

theorem seven_square_excluded (n : ℤ) :
    ¬ (49 : ℤ) ∣ n^6-n^5+n^4-n^3+n^2-n+1 := by
  intro h
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr h
  push_cast at z
  exact (show ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1 ≠ 0 from by decide) n z


theorem lift_ramified {k : ℕ} {x y : ℤ} (hy : ¬ (7 : ℤ) ∣ y)
    (h : (7 : ℤ)^k ∣ y^7-x^7) : (7 : ℤ)^k ∣ 7*(y-x) := by
  cases k with
  | zero => simp
  | succ k =>
    have hdiff : (7 : ℤ) ∣ y-x := by
      have hd := (dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k)).trans h
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast at hz ⊢
      simpa only [show ∀ z : ZMod 7, z^7=z from by decide] using hz
    apply pow_dvd_of_le_emultiplicity
    have ht := le_emultiplicity_of_pow_dvd h
    have he := Int.emultiplicity_pow_sub_pow (p := 7) (by decide) (by decide) hdiff hy 7
    norm_num only [Nat.cast_ofNat] at he
    rw [he] at ht
    have hc : emultiplicity (7 : ℤ) 7 = emultiplicity (7 : ℕ) 7 := Int.natCast_emultiplicity 7 7
    rw [emultiplicity_mul (by norm_num : Prime (7 : ℤ)), hc, add_comm (emultiplicity (7 : ℕ) 7)]
    exact ht

/-- If two seventh roots coincide at every unramified prime, their difference
times seven vanishes modulo the whole modulus. -/
theorem witness {N x y : ℕ} (hxy : x ≤ y) (hy : N.Coprime y)
    (hroot : N ∣ y^7-x^7) (hsep : ¬ N ∣ 7*(y-x)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ N ∧ r ≠ 7 ∧ ¬ r ∣ y-x := by
  by_contra! bad
  apply hsep
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r k hr hk
  rcases k with _ | k
  · simp
  have hrN : r ∣ N := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hk
  have hry : ¬ (r : ℤ) ∣ (y : ℤ) := by
    intro h
    exact hr.not_dvd_one (hy.gcd_eq_one ▸ Nat.dvd_gcd hrN (Int.natCast_dvd_natCast.mp h))
  have hrootZ : (r : ℤ)^(k+1) ∣ (y : ℤ)^7-(x : ℤ)^7 := by
    exact_mod_cast (Int.ofNat_sub (Nat.pow_le_pow_left hxy 7) ▸
      (Int.natCast_dvd_natCast.mpr (hk.trans hroot)) :
      ((r^(k+1) : ℕ) : ℤ) ∣ ((y^7 : ℕ) : ℤ)-((x^7 : ℕ) : ℤ))
  suffices hz : (r : ℤ)^(k+1) ∣ 7*((y : ℤ)-x) by
    exact_mod_cast (by simpa [Int.ofNat_sub hxy] using hz :
      ((r^(k+1) : ℕ) : ℤ) ∣ ((7*(y-x) : ℕ) : ℤ))
  by_cases h7 : r = 7
  · subst r; exact lift_ramified hry hrootZ
  · have hd := Int.natCast_dvd_natCast.mpr (bad r hr hrN h7)
    rw [Int.ofNat_sub hxy] at hd
    exact dvd_mul_of_dvd_right (lift_seven hr h7 (by
      intro h
      exact hry (by simpa using dvd_add hd h)) hd hrootZ) _


theorem seven_order {r x y : ℕ} (hr : r.Prime) (hy : ¬r ∣ y) (hle : x ≤ y)
    (hh : r ∣ y^7-x^7) (hne : ¬r ∣ y-x) : 7 ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hy0 : (y : ZMod r) ≠ 0 := fun h => hy ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hpow := (ZMod.natCast_eq_zero_iff _ _).mpr hh
  rw [Nat.cast_sub (Nat.pow_le_pow_left hle 7)] at hpow
  push_cast at hpow
  have he := sub_eq_zero.mp hpow
  have hu : ((x : ZMod r)/y)^7 = 1 := by rw [div_pow, ← he, div_self (pow_ne_zero _ hy0)]
  have hne1 : (x : ZMod r)/y ≠ 1 := by
    intro h
    apply hne
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hle, (div_eq_one_iff_eq hy0).mp h, sub_self]
  have horder := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one hu)
  have h7 := horder.resolve_left (fun h => hne1 (orderOf_eq_one_iff.mp h))
  rw [← h7]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h
  simp [h] at hu

/-- On the exceptional chart a single input and a prime determine the entire
candidate: even a relation given only at the first power lifts to the full
primary divisor of n^7+1. -/
theorem canonical {n m p : ℕ} (hp : p.Prime) (h7 : p ≠ 7) (hpN : p ∣ n^7+1) (hm : m ≤ n^5)
    (hd : n^7+1 ∣ m^7+1) (hbase : p ∣ n^5-m) (hlarge : m < p^((n^7+1).factorization p)) :
    m = n^5 % (p^((n^7+1).factorization p)) := by
  let N := n^7+1
  let Q := p^(N.factorization p)
  have hQN : Q ∣ N := Nat.ordProj_dvd _ _
  have hym : (n^5)^7+1 = (n^7)^5+1 := by ring
  have hNy : N ∣ (n^5)^7+1 := by
    rw [hym]
    have hh := (show Odd 5 by decide).add_dvd_pow_add_pow ((n:ℤ)^7) 1
    simp only [one_pow] at hh
    exact_mod_cast hh
  have hzy : ¬ (p : ℤ) ∣ (m : ℤ) := by
    intro h
    have hm' := Int.natCast_dvd_natCast.mp h
    have h1 := Nat.dvd_sub ((hpN.trans hd)) (hm'.trans (dvd_pow_self m (by decide : 7 ≠ 0)))
    exact hp.not_dvd_one (by simpa using h1)
  have hdiff := Int.natCast_dvd_natCast.mpr (hQN.trans (Nat.dvd_sub hNy hd))
  simp only [Nat.add_sub_add_right, Nat.cast_sub (Nat.pow_le_pow_left hm 7),
    Nat.cast_pow] at hdiff
  have hb := Int.natCast_dvd_natCast.mpr hbase
  rw [Nat.cast_sub hm,Nat.cast_pow] at hb
  have hl := lift_seven hp h7 hzy hb hdiff
  have hmZ : (Q : ℤ) ∣ ((n^5-m : ℕ) : ℤ) := by simpa [Q,Nat.cast_sub hm] using hl
  have he := (Nat.modEq_iff_dvd' hm).mpr (Int.natCast_dvd_natCast.mp hmZ)
  exact (Nat.mod_eq_of_lt hlarge).symm.trans he


/-- For the canonical candidate the complementary-modulus test is exact. -/
theorem complementary_test (n p : ℕ) (hp : p.Prime) :
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5 % Q
    N ∣ M^7+1 ↔ N/Q ∣ M^7+1 := by
  intro N Q M
  have hd : Q ∣ N := Nat.ordProj_dvd _ _
  refine ⟨fun h => (Nat.div_dvd_of_dvd hd).trans h, fun h => ?_⟩
  have hc : Q.Coprime (N/Q) := (Nat.coprime_ordCompl hp (by dsimp [N]; omega)).pow_left _
  have hz : Q ∣ (n^5)^7+1 := by
    apply hd.trans
    have H := (show Odd 5 by decide).add_dvd_pow_add_pow ((n:ℤ)^7) 1
    simp only [one_pow] at H
    have hi : n^7+1 ∣ (n^7)^5+1 := by exact_mod_cast H
    change n^7+1 ∣ (n^5)^7+1
    rwa [show (n^5)^7=(n^7)^5 by ring]
  have hM : M ≡ n^5 [MOD Q] := Nat.mod_modEq _ _
  have hQ : Q ∣ M^7+1 := (Nat.modEq_zero_iff_dvd).mp
    (((hM.pow 7).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hz))
  simpa only [Nat.mul_div_cancel' hd] using hc.mul_dvd_of_dvd_of_dvd hQ h

/-- The shifted factor divides the original modulus. -/
theorem shifted_dvd (n : ℕ) : n+1∣n^7+1 := by
  have h := (show Odd 7 by decide).add_dvd_pow_add_pow (n : ℤ) 1
  simp only [one_pow] at h
  exact_mod_cast h

theorem cyclo_cast (n : ℕ) : (((n^7+1)/(n+1):ℕ):ℤ) =
    (n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1 := by
  apply mul_left_cancel₀ (by positivity : (n:ℤ)+1≠0)
  have hn : ((n:ℤ)+1)*((((n^7+1)/(n+1):ℕ):ℤ))=(n:ℤ)^7+1 := by
    exact_mod_cast Nat.mul_div_cancel' (shifted_dvd n)
  rw [hn]
  ring

/-- An unramified prime of the cyclotomic factor cannot also be shifted. -/
theorem unramified_not_shifted {n r : ℕ} (hr : r.Prime) (hr7 : r≠7)
    (hrF : r∣(n^7+1)/(n+1)) : ¬r∣n+1 := by
  intro hrShift
  let F := (n^7+1)/(n+1)
  let f : ℤ := (n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1
  have hFz : (F:ℤ)=f := cyclo_cast n
  let : Fact r.Prime := ⟨hr⟩
  have hShift := (ZMod.natCast_eq_zero_iff _ _).mpr hrShift
  push_cast at hShift
  have hX : (n:ZMod r)=-1 := by linear_combination hShift
  have hF := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr
    (Int.natCast_dvd_natCast.mpr (show r∣F from hrF))
  rw [hFz] at hF
  dsimp [f] at hF
  push_cast at hF
  rw [hX] at hF
  have hSeven : (7:ZMod r)=0 := by linear_combination hF
  have hDvd : r∣7 := (ZMod.natCast_eq_zero_iff 7 r).mp hSeven
  exact hr7 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hDvd)

/-- For every base at least eight, an interior solution requires a
nontrivial witness in the cyclotomic factor itself. -/
theorem separated {n m : ℕ} (hn : 8≤n) (hm : m<n^3) (hRoot : n^7+1∣m^7+1) :
    ∃ r : ℕ, r.Prime ∧ r∣(n^7+1)/(n+1) ∧ ¬r∣n+1 ∧
      7∣r-1 ∧ r∣m^7+1 ∧ ¬r∣n^5-m := by
  let N := n^7+1
  let F := N/(n+1)
  have hFn : (n+1)*F=N := Nat.mul_div_cancel' (shifted_dvd n)
  have hFN : F∣N := Nat.div_dvd_of_dvd (shifted_dvd n)
  have hHeight : 7*n^5<F := by
    apply Nat.lt_of_mul_lt_mul_left (a := n+1)
    rw [hFn]
    have hSquare : 7*(n+1)<n^2 := by
      nlinarith [Nat.mul_le_mul_left n hn]
    have hScale := Nat.mul_lt_mul_of_pos_right hSquare (by positivity : 0<n^5)
    dsimp [N]
    nlinarith only [hScale]
  have hm5 : m<n^5 := hm.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  have hCoprimeN : N.Coprime (n^5) := by
    apply Nat.Coprime.pow_right
    change (n^7+1).Coprime n
    apply Nat.Coprime.of_dvd_right (dvd_pow_self n (by decide : 7≠0))
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hCoprimeF : F.Coprime (n^5) := hCoprimeN.of_dvd_left hFN
  have hnRoot : N∣(n^5)^7+1 := by
    change n^7+1∣(n^5)^7+1
    rw [show (n^5)^7=(n^7)^5 by ring]
    have h := (show Odd 5 by decide).add_dvd_pow_add_pow ((n:ℤ)^7) 1
    simp only [one_pow] at h
    exact_mod_cast h
  have hDiff : F∣(n^5)^7-m^7 := by
    exact hFN.trans (by simpa using Nat.dvd_sub hnRoot hRoot)
  have hNoDvd : ¬F∣7*(n^5-m) := by
    intro h
    have hBound := Nat.le_of_dvd (show 0<7*(n^5-m) by omega) h
    have hScale := Nat.mul_le_mul_left 7 (Nat.sub_le (n^5) m)
    omega
  obtain ⟨r,hr,hrF,hr7,hrDiff⟩ := witness hm5.le hCoprimeF hDiff hNoDvd
  have hrY : ¬r∣n^5 := fun h => hr.not_dvd_one
    (hCoprimeF.gcd_eq_one ▸ Nat.dvd_gcd hrF h)
  exact ⟨r,hr,hrF,unramified_not_shifted hr hr7 hrF,
    seven_order hr hrY hm5.le (hrF.trans hDiff) hrDiff,
    hrF.trans (hFN.trans hRoot),hrDiff⟩

/-- The cyclotomic modulus remaining after cancellation of the principal
residue has size at least the base. -/
theorem active_height {n m : ℕ} (hn : 1<n) (hm : m<n^5) :
    let F := (n^7+1)/(n+1)
    n ≤ F / F.gcd (n^5-m) := by
  intro F
  let G := F.gcd (n^5-m)
  have hGle := Nat.le_of_dvd (show 0<n^5-m by omega) (Nat.gcd_dvd_right F (n^5-m))
  have hFn : (n+1)*F=n^7+1 := Nat.mul_div_cancel' (shifted_dvd n)
  have hHeight : (n-1)*n^5 < F := by
    apply Nat.lt_of_mul_lt_mul_left (a := n+1)
    rw [hFn]
    have hPrev : n-1+1=n := by omega
    have hPrevMul := congrArg (fun t : ℕ => (n+1)*t) hPrev
    have hSquare : (n+1)*(n-1)<n^2 := by nlinarith only [hPrevMul]
    have hScale := Nat.mul_lt_mul_of_pos_right hSquare (by positivity : 0<n^5)
    nlinarith only [hScale]
  have hGap : n-1 < F/G := by
    apply Nat.lt_of_mul_lt_mul_left (a := G)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left F (n^5-m))]
    have hScale := Nat.mul_le_mul_right (n-1) (hGle.trans (Nat.sub_le (n^5) m))
    nlinarith only [hScale,hHeight]
  change n≤F/G
  omega

/-- The root comparison against the principal residue on the cyclotomic modulus. -/
theorem root_comparison {n m : ℕ} (hRoot : n^7+1∣m^7+1) :
    let F := (n^7+1)/(n+1)
    F.Coprime (n^5) ∧ F∣(n^5)^7-m^7 := by
  intro F
  have hFN : F∣n^7+1 := Nat.div_dvd_of_dvd (shifted_dvd n)
  have hNco : (n^7+1).Coprime (n^5) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.of_dvd_right (dvd_pow_self n (by decide : 7≠0))
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hnRoot : n^7+1∣(n^5)^7+1 := by
    rw [show (n^5)^7=(n^7)^5 by ring]
    have h := (show Odd 5 by decide).add_dvd_pow_add_pow ((n:ℤ)^7) 1
    simp only [one_pow] at h
    exact_mod_cast h
  exact ⟨hNco.of_dvd_left hFN,hFN.trans (by simpa using Nat.dvd_sub hnRoot hRoot)⟩

theorem seven_dvd_diff {n m : ℕ} (hm : m≤n^5) (h : 7∣(n^5)^7-m^7) :
    7∣n^5-m := by
  have hC := (ZMod.natCast_eq_zero_iff _ 7).mpr h
  rw [Nat.cast_sub (Nat.pow_le_pow_left hm 7)] at hC
  push_cast at hC
  have hz : ∀ z : ZMod 7, z^7=z := by decide
  rw [hz,hz] at hC
  apply (ZMod.natCast_eq_zero_iff _ 7).mp
  simpa [Nat.cast_sub hm] using hC

/-- Each active cyclotomic prime keeps its complete multiplicity. The prime
seven and every unramified prime with the principal residue cancel. -/
theorem active_factorization {n m r : ℕ} (hm : m<n^5)
    (hRoot : n^7+1∣m^7+1) (hr : r.Prime) :
    let F := (n^7+1)/(n+1)
    let D := n^5-m
    (F/F.gcd D).factorization r = if r∣D then 0 else F.factorization r := by
  intro F D
  have hF0 : F≠0 := by
    have hFn : (n+1)*F=n^7+1 := Nat.mul_div_cancel' (shifted_dvd n)
    intro h
    rw [h,mul_zero] at hFn
    omega
  have hD0 : D≠0 := Nat.sub_ne_zero_of_lt hm
  rw [Nat.factorization_div (Nat.gcd_dvd_left F D),Nat.factorization_gcd hF0 hD0]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply]
  change F.factorization r - min (F.factorization r) (D.factorization r) = _
  by_cases hrD : r∣D
  · rw [if_pos hrD]
    apply Nat.sub_eq_zero_of_le
    apply le_min le_rfl
    apply (hr.pow_dvd_iff_le_factorization hD0).mp
    by_cases hrF : r∣F
    · have hComparison := root_comparison hRoot
      have hDiff := (Nat.ordProj_dvd F r).trans hComparison.2
      have hrY : ¬r∣n^5 := fun h => hr.not_dvd_one
        (hComparison.1.gcd_eq_one ▸ Nat.dvd_gcd hrF h)
      by_cases h7 : r=7
      · subst r
        have hCap : F.factorization 7≤1 := by
          by_contra! hc
          have hDiv : 7^2∣F := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hF0).mpr hc
          have hz : (49:ℤ)∣(F:ℤ) := by exact_mod_cast hDiv
          rw [cyclo_cast n] at hz
          exact seven_square_excluded n hz
        exact (pow_dvd_pow 7 hCap).trans (by simpa using hrD)
      · have hDz := Int.natCast_dvd_natCast.mpr hrD
        change (r:ℤ)∣((n^5-m:ℕ):ℤ) at hDz
        rw [Nat.cast_sub hm.le,Nat.cast_pow] at hDz
        have hrM : ¬(r:ℤ)∣(m:ℤ) := by
          intro h
          have hz : (r:ℤ)∣(n:ℤ)^5 := by simpa only [sub_add_cancel] using dvd_add hDz h
          exact hrY (by exact_mod_cast hz)
        have hLift : (r:ℤ)^(F.factorization r)∣(n:ℤ)^5-m := by
          apply lift_seven hr h7 hrM hDz
          have hz := Int.natCast_dvd_natCast.mpr hDiff
          rw [Nat.cast_sub (Nat.pow_le_pow_left hm.le 7)] at hz
          push_cast at hz
          exact hz
        have hz : (r:ℤ)^(F.factorization r)∣(D:ℤ) := by
          simpa [D,Nat.cast_sub hm.le] using hLift
        exact_mod_cast hz
    · simp [Nat.factorization_eq_zero_of_not_dvd hrF]
  · simp [hrD,Nat.factorization_eq_zero_of_not_dvd hrD]

/-- Every prime of the residual cyclotomic modulus supplies all the
nontrivial cyclotomic witness conditions. -/
theorem active_witness {n m r : ℕ} (hn : 1<n) (hm : m<n^5)
    (hRoot : n^7+1∣m^7+1) (hr : r.Prime) :
    let F := (n^7+1)/(n+1)
    let D := n^5-m
    r∣F/F.gcd D → 7∣r-1 ∧ r∣F ∧ ¬r∣n+1 ∧ r∣m^7+1 ∧ ¬r∣D := by
  intro F D hrS
  have hHeight := active_height hn hm
  have hS0 : F/F.gcd D≠0 := by
    exact (lt_of_lt_of_le (by omega : 0<n) hHeight).ne'
  have hPos := hr.factorization_pos_of_dvd hS0 hrS
  rw [active_factorization hm hRoot hr] at hPos
  change 0 < (if r∣D then 0 else F.factorization r) at hPos
  have hrD : ¬r∣D := by
    intro h
    simp [h] at hPos
  rw [if_neg hrD] at hPos
  have hrF : r∣F := Nat.dvd_of_factorization_pos hPos.ne'
  have hComparison := root_comparison hRoot
  have hDiff := hrF.trans hComparison.2
  have hr7 : r≠7 := by
    intro h
    subst r
    exact hrD (seven_dvd_diff hm.le hDiff)
  have hrY : ¬r∣n^5 := fun h => hr.not_dvd_one
    (hComparison.1.gcd_eq_one ▸ Nat.dvd_gcd hrF h)
  have hFN : F∣n^7+1 := Nat.div_dvd_of_dvd (shifted_dvd n)
  exact ⟨seven_order hr hrY hm.le hDiff hrD,hrF,
    unramified_not_shifted hr hr7 hrF,hrF.trans (hFN.trans hRoot),hrD⟩

/-- A single nontrivial cyclotomic prime must supply a full power at
least as large as the base. -/
def H1 : Prop := ∀ n p r : ℕ, 3≤n → p.Prime →
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5 % Q
    let F := N/(n+1)
    let S := F/F.gcd (n^5-M)
    Q∣F → n^3<Q → Q<2*n^4 → n<M → M<n^3 →
    r.Prime → r≠p → 7∣r-1 → r∣F → ¬r∣n+1 → r∣M^7+1 → ¬r∣n^5-M → n≤S → S=r^(F.factorization r) →
    ¬N/Q∣M^7+1

/-- Multiple nontrivial cyclotomic primes supply two distinct witnesses. -/
def H2 : Prop := ∀ n p r s : ℕ, 3≤n → p.Prime → r≠s →
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5 % Q
    let F := N/(n+1)
    let S := F/F.gcd (n^5-M)
    Q∣F → n^3<Q → Q<2*n^4 → n<M → M<n^3 →
    r.Prime → r≠p → 7∣r-1 → r∣F → ¬r∣n+1 → r∣M^7+1 → ¬r∣n^5-M →
    s.Prime → s≠p → 7∣s-1 → s∣F → ¬s∣n+1 → s∣M^7+1 → ¬s∣n^5-M → n≤S →
    ¬N/Q∣M^7+1

theorem exclude_complement (hSingle : H1) (hMultiple : H2) :
    ∀ n p r : ℕ, 3≤n → p.Prime → r.Prime → r≠p →
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5 % Q
    Q∣N/(n+1) → n^3<Q → Q<2*n^4 → n<M → M<n^3 →
    7∣r-1 → r∣N/(n+1) → ¬r∣n+1 → r∣M^7+1 → ¬r∣n^5-M →
    ¬N/Q∣M^7+1 := by
  intro n p r hn hp hr hrP N Q M hQF hQlo hQhi hMlo hMhi
    hrOrder hrF hrShift hrRoot hrDiff hRest
  let F := N/(n+1)
  let S := F/F.gcd (n^5-M)
  have hRoot : N∣M^7+1 := (complementary_test n p hp).2 hRest
  have hM5 : M<n^5 := hMhi.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  have hHeight : n≤S := active_height (by omega) hM5
  have hS0 : S≠0 := (lt_of_lt_of_le (by omega : 0<n) hHeight).ne'
  by_cases hPair : ∃ s : ℕ, s.Prime ∧ s∣S ∧ s≠r
  · obtain ⟨s,hs,hsS,hsR⟩ := hPair
    have ⟨hsOrder,hsF,hsShift,hsRoot,hsDiff⟩ := active_witness (by omega) hM5 hRoot hs hsS
    have hsP : s≠p := by
      intro hsP
      subst s
      have hExp : N.factorization p≠0 := by
        intro hExp
        have hN3 : 0<n^3 := by positivity
        simp [Q,hExp] at hQlo
        omega
      have hEq : M ≡ n^5 [MOD Q] := Nat.mod_modEq _ _
      exact hsDiff ((dvd_pow_self p hExp).trans ((Nat.modEq_iff_dvd' hM5.le).mp hEq))
    exact hMultiple n p r s hn hp hsR.symm hQF hQlo hQhi hMlo hMhi
      hr hrP hrOrder hrF hrShift hrRoot hrDiff hs hsP hsOrder hsF hsShift hsRoot hsDiff hHeight hRest
  · have hFull : S.factorization = Finsupp.single r (F.factorization r) := by
      ext s
      by_cases hsR : s=r
      · subst s
        rw [Finsupp.single_eq_same]
        change (F/F.gcd (n^5-M)).factorization r=F.factorization r
        rw [active_factorization hM5 hRoot hr,if_neg hrDiff]
      · rw [Finsupp.single_eq_of_ne hsR]
        by_contra hs0
        have hs : s.Prime := Nat.prime_of_mem_primeFactors
          (by simpa [← Nat.support_factorization] using Finsupp.mem_support_iff.mpr hs0)
        exact hPair ⟨s,hs,Nat.dvd_of_factorization_pos hs0,hsR⟩
    have hOne := Nat.eq_pow_of_factorization_eq_single hS0 hFull
    exact hSingle n p r hn hp hQF hQlo hQhi hMlo hMhi hr hrP hrOrder hrF hrShift hrRoot hrDiff hHeight hOne hRest

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a066023_R3.H2 := by
  intro linear cyclo
  unfold OMA.R_oeis_a066023_R3.H2
  intro F G n m p e hn hl ht hp u v q caps hF hlarge _ a ell _ _ hqa _ _ _ _ hd
  have hn8 : 8≤n := by
    by_contra! hh
    interval_cases n
    · exact (show ∀ t : Fin 8, 2<t.val → ¬(2^7+1∣t.val^7+1) from by decide) ⟨m,ht⟩ hl hd
    · exact (show ∀ t : Fin 27, 3<t.val → ¬(3^7+1∣t.val^7+1) from by decide) ⟨m,ht⟩ hl hd
    · exact (show ∀ t : Fin 64, 4<t.val → ¬(4^7+1∣t.val^7+1) from by decide) ⟨m,ht⟩ hl hd
    · exact (show ∀ t : Fin 125, 5<t.val → ¬(5^7+1∣t.val^7+1) from by decide) ⟨m,ht⟩ hl hd
    · exact (show ∀ t : Fin 216, 6<t.val → ¬(6^7+1∣t.val^7+1) from by decide) ⟨m,ht⟩ hl hd
    · exact (show ∀ t : Fin 343, 7<t.val → ¬(7^7+1∣t.val^7+1) from by decide) ⟨m,ht⟩ hl hd
  have hn3 : 3≤n := by omega
  let g := Nat.gcd (n+1) (m+1)
  have hg := Nat.gcd_pos_of_pos_left (m+1) (Nat.succ_pos n)
  have hnu : (n:ℤ)+1 = (g:ℤ)*u := by
    dsimp [u,g]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left (n+1) (m+1))).symm
  have hmv : (m:ℤ)+1 = (g:ℤ)*v := by
    dsimp [v,g]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right (n+1) (m+1))).symm
  have hu : 1 ≤ u := by
    dsimp [u]
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_left ..)) hg
  have hq : (n:ℤ)^3 < q := lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hu) hlarge
  have he : e ≠ 0 := by
    rintro rfl
    dsimp [q] at hq
    have : (1:ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [one_le_pow₀ this (n := 3)]
  have hpF : (p:ℤ) ∣ F n := (dvd_pow_self _ he).trans hF
  have h7 : p ≠ 7 := by
    rintro rfl
    have hlt : e < 2 := by
      by_contra! hge
      exact seven_square_excluded n ((pow_dvd_pow (7:ℤ) hge).trans hF)
    obtain rfl : e=1 := by omega
    dsimp [q] at hq
    have hh : (3:ℤ) ≤ n := by exact_mod_cast hn3
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 3) hh 3]
  let N := n^7+1
  let Q := p^(N.factorization p)
  have hfact : (N:ℤ) = ((n:ℤ)+1)*F n := by dsimp [N,F]; ring
  have hQN : Q ∣ N := Nat.ordProj_dvd _ _
  have hqN : p^e ∣ N := by
    have hz : (p:ℤ)^e ∣ (N:ℤ) := hfact ▸ dvd_mul_of_dvd_right hF _
    exact_mod_cast hz
  have hpN := (dvd_pow_self p he).trans hqN
  have heQ := (hp.pow_dvd_iff_le_factorization (by dsimp [N]; omega : N ≠ 0)).mp hqN
  have hnQ : n^3 < Q := by
    have hz : n^3 < p^e := by dsimp [q] at hq; exact_mod_cast hq
    exact hz.trans_le (Nat.pow_le_pow_right hp.pos heQ)
  have hpn : ¬(p:ℤ) ∣ ((n:ℤ)+1) := by
    intro h
    let : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at hz
    have hx : (n : ZMod p) = -1 := by linear_combination hz
    have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpF
    dsimp [F] at hf
    push_cast at hf
    rw [hx] at hf
    have hh : (7 : ZMod p) = 0 := by linear_combination hf
    exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hh))
  have hQF : (Q:ℤ) ∣ F n := by
    have hz := Int.natCast_dvd_natCast.mpr hQN
    rw [hfact] at hz
    exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hpn (by simpa [Q] using hz)
  have hQcap : Q < 2*n^4 := by exact_mod_cast caps p _ hp (by simpa [Q] using hQF)
  have hNshift : n+1 ∣ N := by
    have hz : ((n:ℤ)+1) ∣ (N:ℤ) := ⟨F n,hfact⟩
    exact_mod_cast hz
  have hFcast : ((N/(n+1) : ℕ) : ℤ) = F n := by
    apply mul_left_cancel₀ (by positivity : ((n:ℤ)+1) ≠ 0)
    calc
      _ = (N:ℤ) := by exact_mod_cast Nat.mul_div_cancel' hNshift
      _ = _ := hfact
  have hQdvd : Q ∣ N/(n+1) := Int.natCast_dvd_natCast.mp (hFcast.symm ▸ hQF)
  have hG : ((n:ℤ)+1)*G n = (n:ℤ)^5+1 := by dsimp [G]; ring
  have hrel : (n:ℤ)^5-m = q*((g:ℤ)*a) := by
    linear_combination -(g:ℤ)*hqa + (G n)*hnu - hmv - hG
  have hle : m ≤ n^5 := ht.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hpbase : p ∣ n^5-m := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub hle,Nat.cast_pow,hrel]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ he) _
  have hM := canonical hp h7 hpN hle hd hpbase (ht.trans hnQ)
  have hRootM : N∣(n^5 % Q)^7+1 := hM ▸ hd
  obtain ⟨r,hr,hrF,hrShift,hrOrder,hrRoot,hrDiff⟩ := separated hn8 (hM ▸ ht) hRootM
  have hrP : r≠p := fun h => hrDiff (h ▸ (hM ▸ hpbase))
  have hrest := (Nat.div_dvd_of_dvd hQN).trans hRootM
  exact exclude_complement linear cyclo n p r hn3 hp hr hrP hQdvd hnQ hQcap (hM ▸ hl)
    (hM ▸ ht) hrOrder hrF hrShift hrRoot hrDiff hrest

end OMA.R_oeis_a066023_R3_H2_R3
