import OMAStatements.S_oeis_a214033
open OMA.S_oeis_a214033

private abbrev QA (R : Type) [OfNat R 15] [OfNat R 0] :=
  QuadraticAlgebra R 15 0

private def q (R : Type) [CommSemiring R] : QA R := ⟨4, 1⟩

private def X (k : ℕ) := ((q ℕ) ^ k).re
private def Y (k : ℕ) := ((q ℕ) ^ k).im

private lemma qa_mul_re {R : Type} [CommSemiring R] (x y : QA R) :
    (x*y).re = x.re*y.re + 15*x.im*y.im := by
  rfl

private lemma qa_mul_im {R : Type} [CommSemiring R] (x y : QA R) :
    (x*y).im = x.re*y.im + x.im*y.re := by
  change _ + _ + _ = _
  simp

private lemma XY_step (k : ℕ) :
    X (k+1) = 4*X k + 15*Y k ∧ Y (k+1) = X k + 4*Y k := by
  unfold X Y
  rw [pow_succ, qa_mul_re, qa_mul_im]
  simp [q, mul_comm]

private lemma U_pair (k : ℕ) :
    U (2*k) = 2*Y k ∧ U (2*k+1) = X k + 3*Y k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hx,hy⟩ := XY_step k
    have e : U (2*k+2) = 2*U (2*k+1) + U (2*k) := by
      conv_lhs => rw [U]
      simp
    have o : U ((2*k+1)+2) = 3*U ((2*k+1)+1) + U (2*k+1) := by
      conv_lhs => rw [U]
      simp
    have h₀ : 2*(k+1) = 2*k+2 := by omega
    have h₁ : 2*(k+1)+1 = (2*k+1)+2 := by omega
    rw [h₁, o, h₀, e, ih.1, ih.2, hx, hy]
    constructor <;> ring

private lemma U_odd (k : ℕ) : ¬ 2 ∣ U (2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, U]
    have h : (2*k+1)%2 ≠ 0 := by omega
    simp only [h, if_false]
    rw [show 2*k+1+1 = 2*(k+1) by omega, (U_pair (k+1)).1]
    omega

private lemma qa_cast (n k : ℕ) :
    ((q (ZMod n)) ^ k).re = (X k : ZMod n) ∧
    ((q (ZMod n)) ^ k).im = (Y k : ZMod n) := by
  induction k with
  | zero =>
    change (1 : ZMod n) = ((1 : ℕ) : ZMod n) ∧ (0 : ZMod n) = ((0 : ℕ) : ZMod n)
    simp
  | succ k ih =>
    obtain ⟨hx,hy⟩ := XY_step k
    rw [pow_succ, qa_mul_re, qa_mul_im, ih.1, ih.2, hx, hy]
    push_cast
    simp [q, mul_comm]

private lemma qa_norm (n k : ℕ) (x : QA (ZMod n)) (hx : x = q (ZMod n) ^ k) :
    x.re ^ 2 - 15*x.im ^ 2 = 1 := by
  subst x
  induction k with
  | zero =>
    change (1 : ZMod n)^2 - 15*0^2 = 1
    simp
  | succ k ih =>
    rw [show q (ZMod n) ^ (k+1) = q (ZMod n)^k * q (ZMod n) from pow_succ _ _,
      qa_mul_re, qa_mul_im]
    change ((q (ZMod n)^k).re*4 + 15*(q (ZMod n)^k).im*1)^2 -
      15*((q (ZMod n)^k).re*1 + (q (ZMod n)^k).im*4)^2 = 1
    linear_combination ih

private abbrev scalar (R : Type) [CommSemiring R] : R →+* QA R := algebraMap R (QA R)

private lemma scalar_eq {R : Type} [CommSemiring R] (a : R) :
    scalar R a = ⟨a, 0⟩ :=
  QuadraticAlgebra.algebraMap_eq a

private lemma qa_dvd (n k : ℕ) :
    (q (ZMod n)^k).im = 0 ↔ n ∣ Y k := by
  rw [(qa_cast n k).2, ZMod.natCast_eq_zero_iff]

private lemma dvd_shift (n a b : ℕ) (ha : n ∣ Y a) :
    n ∣ Y (a+b) ↔ n ∣ Y b := by
  have hz := (qa_dvd n a).2 ha
  have hn := qa_norm n a _ rfl
  rw [hz] at hn
  simp at hn
  rw [← qa_dvd, ← qa_dvd, pow_add, qa_mul_im, hz, zero_mul, add_zero]
  constructor
  · intro h
    calc
      (q (ZMod n)^b).im = (q (ZMod n)^a).re^2 * (q (ZMod n)^b).im := by rw [hn, one_mul]
      _ = 0 := by rw [pow_two, mul_assoc, h, mul_zero]
  · intro h
    rw [h, mul_zero]

private lemma dvd_index_mul (n a : ℕ) (h : n ∣ Y a) (b : ℕ) :
    n ∣ Y (a*b) := by
  induction b with
  | zero => simp [Y]; exact dvd_zero n
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact (dvd_shift n a _ h).2 ih

private lemma dvd_index_gcd (n a b : ℕ) (ha : n ∣ Y a) (hb : n ∣ Y b) :
    n ∣ Y (a.gcd b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases h : a = 0
    · simpa [h] using hb
    have hm := Nat.mod_add_div b a
    have hz : n ∣ Y (b % a) := by
      apply (dvd_shift n (a*(b/a)) _ (dvd_index_mul n a ha _)).1
      rwa [Nat.add_comm, hm]
    rw [Nat.gcd_rec]
    exact ih _ (Nat.mod_lt _ (by omega)) _ hz ha

private lemma qa_char (p : ℕ) : CharP (QA (ZMod p)) p where
  cast_eq_zero_iff a := by
    rw [← map_natCast (scalar (ZMod p)), scalar_eq]
    constructor
    · intro h
      exact (ZMod.natCast_eq_zero_iff a p).1 (congrArg QuadraticAlgebra.re h)
    · intro h
      rw [(ZMod.natCast_eq_zero_iff a p).2 h]
      rfl

private lemma prime_period (p : ℕ) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    ∃ b, 0 < b ∧ p ∣ Y b ∧ (2*b ≤ p+1 ∨ b = p) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let := qa_char p
  let j : QA (ZMod p) := ⟨0, 1⟩
  let d : ZMod p := 15
  have hj : j^2 = scalar (ZMod p) d := by
    rw [pow_two, scalar_eq]
    apply QuadraticAlgebra.ext
    · rw [qa_mul_re]
      change (0 : ZMod p)*0 + 15*1*1 = 15
      simp
    · rw [qa_mul_im]
      change (0 : ZMod p)*1 + 1*0 = 0
      simp
  have he : p = 2*(p/2)+1 := by omega
  have hjp : j^p = scalar (ZMod p) (d^(p/2)) * j := by
    calc
      j^p = j^(2*(p/2)+1) := congrArg (j ^ ·) he
      _ = _ := by rw [pow_succ, pow_mul, hj, map_pow]
  let t : ZMod p := d^(p/2)
  have hq : q (ZMod p)^p = (⟨4, t⟩ : QA (ZMod p)) := by
    have hsplit : q (ZMod p) = scalar (ZMod p) 4 + j := by
      rw [scalar_eq]
      apply QuadraticAlgebra.ext
      · change (4 : ZMod p) = 4+0
        simp
      · change (1 : ZMod p) = 0+1
        simp
    rw [hsplit, add_pow_char _ _ p, ← map_pow, ZMod.pow_card, hjp, scalar_eq, scalar_eq]
    apply QuadraticAlgebra.ext
    · change 4 + ((_ : QA (ZMod p)) * j).re = 4
      rw [qa_mul_re]
      change (4 : ZMod p) + (t*0+15*0*1) = 4
      simp
    · change 0 + ((_ : QA (ZMod p)) * j).im = t
      rw [qa_mul_im]
      change (0 : ZMod p) + (t*1+0*0) = t
      simp
  by_cases hd : d = 0
  · refine ⟨p, hp.pos, (qa_dvd _ _).1 ?_, Or.inr rfl⟩
    rw [hq]
    change d^(p/2) = 0
    rw [hd, zero_pow (show p/2 ≠ 0 by have := hp.two_le; omega)]
  have hnorm := qa_norm p p _ hq.symm
  change (4 : ZMod p)^2 - d*t^2 = 1 at hnorm
  have ht : t^2 = 1 := by
    have hh : d*(t^2-1) = 0 := by
      dsimp [d] at *
      linear_combination -hnorm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)
  let qi : QA (ZMod p) := ⟨4, -1⟩
  have hqi : q (ZMod p) * qi = 1 := by
    apply QuadraticAlgebra.ext
    · rw [qa_mul_re]
      change (4 : ZMod p)*4 + 15*1*(-1) = 1
      ring
    · rw [qa_mul_im]
      change (4 : ZMod p)*(-1) + 1*4 = 0
      ring
  have hsign : t = 1 ∨ t = -1 := by
    have hz : (t-1)*(t+1) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      linear_combination h
  have half (b : ℕ) (hb : q (ZMod p)^(2*b) = 1) : p ∣ Y b := by
    apply (qa_dvd _ _).1
    let x := q (ZMod p)^b
    have hs : x*x = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm b 2]
      exact hb
    have hs' := congrArg QuadraticAlgebra.re hs
    rw [qa_mul_re] at hs'
    change x.re*x.re + d*x.im*x.im = 1 at hs'
    have hn := qa_norm p b x rfl
    have hz : (2 : ZMod p)*d*x.im*x.im = 0 := by
      change x.re^2 - d*x.im^2 = 1 at hn
      linear_combination hs' - hn
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hh := (ZMod.natCast_eq_zero_iff 2 p).1 h
      have := Nat.le_of_dvd (by decide : 0 < 2) hh
      have := hp.two_le
      omega
    rcases mul_eq_zero.mp hz with hh | hh
    · rcases mul_eq_zero.mp hh with hh | hh
      · exact False.elim (hd ((mul_eq_zero.mp hh).resolve_left htwo))
      · exact hh
    · exact hh
  rcases hsign with ht' | ht'
  · refine ⟨p/2, by have := hp.two_le; omega, half _ ?_, Or.inl (by omega)⟩
    have hh := congrArg (· * qi) hq
    rw [show (⟨4, t⟩ : QA (ZMod p)) = q (ZMod p) by rw [ht']; rfl, hqi] at hh
    have hh' : q (ZMod p)^(2*(p/2)+1) * qi = 1 :=
      (congrArg (fun a : ℕ => q (ZMod p)^a * qi) he).symm.trans hh
    rwa [pow_succ, mul_assoc, hqi, mul_one] at hh'
  · refine ⟨p/2+1, by omega, half _ ?_, Or.inl (by omega)⟩
    rw [show 2*(p/2+1) = p+1 by omega, pow_succ, hq,
      show (⟨4, t⟩ : QA (ZMod p)) = qi by rw [ht'], mul_comm, hqi]

private lemma sq_zero_add_pow {R : Type} [CommRing R] (u v : R)
    (hv : v*v = 0) (a : ℕ) :
    (u+v)^(a+1) = u^(a+1) + ((a+1 : ℕ) : R)*u^a*v := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ (u+v) (a+1), ih, pow_succ u (a+1)]
    push_cast
    have hh : ((a : R)+1)*u^a*(v*v) = 0 := by rw [hv, mul_zero]
    rw [pow_succ u a]
    linear_combination hh

private lemma dvd_lift (p m b : ℕ) (hp : 0 < p) (hpm : p ∣ m) (hm : m ∣ Y b) :
    p*m ∣ Y (b*p) := by
  let R := ZMod (p*m)
  let x : QA R := q R ^ b
  let y : R := x.im
  let u := scalar R x.re
  let v : QA R := ⟨0, y⟩
  have hx : x = u+v := by
    dsimp only [u]
    rw [scalar_eq]
    apply QuadraticAlgebra.ext
    · change x.re = x.re + 0
      simp
    · change x.im = 0 + y
      simp [y]
  have hy : y = (Y b : R) := (qa_cast (p*m) b).2
  have hpY : p ∣ Y b := dvd_trans hpm hm
  have hpy : (p : R)*y = 0 := by
    rw [hy, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.mul_dvd_mul_left p hm)
  have hyy : y*y = 0 := by
    obtain ⟨c,hc⟩ := hpY
    have he : y = (p : R)*(c : R) := by rw [hy, hc, Nat.cast_mul]
    rw [he, mul_right_comm, ← he, hpy, zero_mul]
  have hv : v*v = 0 := by
    apply QuadraticAlgebra.ext
    · rw [qa_mul_re]
      change (0 : R)*0 + 15*y*y = 0
      rw [mul_assoc, hyy]
      simp
    · rw [qa_mul_im]
      change (0 : R)*y + y*0 = 0
      simp
  have hpv : (p : QA R)*v = 0 := by
    rw [← map_natCast (scalar R), scalar_eq]
    apply QuadraticAlgebra.ext
    · rw [qa_mul_re]
      change (p : R)*0 + 15*0*y = 0
      simp
    · rw [qa_mul_im]
      change (p : R)*y + 0*0 = 0
      simp [hpy]
  have hh : (u+v)^p = u^p := by
    obtain ⟨a, ha⟩ : ∃ a : ℕ, p = a+1 := ⟨p-1, by omega⟩
    calc
      (u+v)^p = u^p + (p : QA R)*u^a*v := by
        simpa only [← ha] using sq_zero_add_pow u v hv a
      _ = u^p := by rw [mul_right_comm, hpv, zero_mul, add_zero]
  apply (qa_dvd _ _).1
  change ((q R)^(b*p)).im = 0
  rw [pow_mul, show q R ^ b = x from rfl, hx, hh, ← map_pow, scalar_eq]

private lemma short_period (n k : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hc : n.Coprime k) (hd : n ∣ Y k) :
    ∃ b, 0 < b ∧ b ∣ k ∧ n ∣ Y b ∧ 2*b ≤ n+1 ∧
      (¬ Nat.Prime n → 2*b+1 < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : Nat.Prime n
    · obtain ⟨c, hcpos, hcd, hcb⟩ := prime_period n hn' ho
      refine ⟨c.gcd k, Nat.gcd_pos_of_pos_left _ hcpos, Nat.gcd_dvd_right _ _,
        dvd_index_gcd n c k hcd hd, ?_, fun h => (h hn').elim⟩
      rcases hcb with h | rfl
      · have := Nat.le_of_dvd hcpos (Nat.gcd_dvd_left c k)
        omega
      · rw [hc.gcd_eq_one]
        omega
    let p := n.minFac
    let m := n / p
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hmnp : p * m = n := by
      exact (Nat.mul_comm p m).trans (Nat.div_mul_cancel hpn)
    have hmn : m ∣ n := ⟨p, by rw [← hmnp, Nat.mul_comm]⟩
    have hpm : p ≤ m := Nat.minFac_le_div (by omega) hn'
    have hpo : p % 2 = 1 := by
      by_contra h
      have hh : 2 ∣ p := by omega
      have := dvd_trans hh hpn
      omega
    have hmo : m % 2 = 1 := by
      by_contra h
      have hh : 2 ∣ m := by omega
      have := dvd_trans hh hmn
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hm3 : 3 ≤ m := hp3.trans hpm
    have hmul₁ := Nat.mul_le_mul_right m hp3
    have hmul₂ := Nat.mul_le_mul_left p hm3
    have hpc := Nat.Coprime.of_dvd_left hpn hc
    obtain ⟨a, ha, hak, had, hab, _⟩ :=
      ih m (by omega) hm3 hmo (Nat.Coprime.of_dvd_left hmn hc) (dvd_trans hmn hd)
    by_cases hpd : p ∣ m
    · have hL : n ∣ Y (a*p) := by
        rw [← hmnp]
        exact dvd_lift p m a hp.pos hpd had
      have hg : (a*p).gcd k = a := by
        rw [Nat.mul_comm, hpc.gcd_mul_left_cancel]
        exact Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl hak)
      have := dvd_index_gcd n _ _ hL hd
      rw [hg] at this
      exact ⟨a, ha, hak, this, by omega, fun _ => by omega⟩
    · obtain ⟨b, hb, _, hbd, hbb, _⟩ :=
        ih p (by omega) hp3 hpo hpc (dvd_trans hpn hd)
      have hcpos : 0 < b*a := Nat.mul_pos hb ha
      have hcd : n ∣ Y (b*a) := by
        rw [← hmnp]
        apply (hp.coprime_iff_not_dvd.mpr hpd).mul_dvd_of_dvd_of_dvd
        · exact dvd_index_mul p b hbd a
        · rw [Nat.mul_comm]
          exact dvd_index_mul m a had b
      have h12 : 12 ≤ p*m := by
        by_cases h : p = 3
        · have : m ≠ 3 := by
            intro hh
            apply hpd
            rw [h, hh]
          rw [h]
          omega
        · exact Nat.mul_le_mul (show 4 ≤ p by omega) hm3
      have hstrict : 2*(b*a)+1 < n := by
        have hprod := Nat.mul_le_mul hbb hab
        have hprod' : 4*(b*a) ≤ p*m+p+m+1 := by
          calc
            4*(b*a) = (2*b)*(2*a) := by ring
            _ ≤ (p+1)*(m+1) := hprod
            _ = p*m+p+m+1 := by ring
        omega
      have hle := Nat.le_of_dvd hcpos (Nat.gcd_dvd_left (b*a) k)
      exact ⟨(b*a).gcd k, Nat.gcd_pos_of_pos_left _ hcpos, Nat.gcd_dvd_right _ _,
        dvd_index_gcd n _ _ hcd hd, by omega, fun _ => by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a214033.main := by
  intro n hn hA
  by_cases hn' : n = 2
  · subst n
    exact Nat.prime_two
  have hn3 : 3 ≤ n := by omega
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ n ∣ U k}
  let z := sInf S
  change z - 1 = n ∨ z - 1 = n - 2 at hA
  have hz : z = n+1 ∨ z = n-1 := by omega
  have hzp : 0 < z := by omega
  have hS : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hz0 : z = 0 := by
      change sInf S = 0
      simp [he]
    omega
  have hzd : n ∣ U z := (Nat.sInf_mem hS).2
  have ho : n % 2 = 1 := by
    by_contra h
    have hne : 2 ∣ n := by omega
    have he : z = 2*(z/2)+1 := by omega
    have hua := dvd_trans hne hzd
    rw [he] at hua
    exact U_odd _ hua
  let k := z/2
  have hkz : z = 2*k := by dsimp [k]; omega
  have hc : n.Coprime k := by
    change n.gcd k = 1
    have h₁ := Nat.gcd_dvd_left n k
    have h₂ : n.gcd k ∣ 2*k := dvd_mul_of_dvd_right (Nat.gcd_dvd_right n k) 2
    apply Nat.dvd_one.mp
    rcases hz with h | h
    · simpa only [show 2*k-n = 1 by omega] using Nat.dvd_sub h₂ h₁
    · simpa only [show n-2*k = 1 by omega] using Nat.dvd_sub h₁ h₂
  have hd : n ∣ Y k := by
    have hc₂ : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    apply hc₂.dvd_of_dvd_mul_left
    calc
      n ∣ U z := hzd
      _ = 2*Y k := by rw [hkz, (U_pair k).1]
  obtain ⟨b, hb, _, hbd, _, hshort⟩ := short_period n k hn3 ho hc hd
  have hmem : 2*b ∈ S := by
    change 1 ≤ 2*b ∧ n ∣ U (2*b)
    exact ⟨by omega, by rw [(U_pair b).1]; exact dvd_mul_of_dvd_right hbd 2⟩
  have hzle : z ≤ 2*b := Nat.sInf_le hmem
  by_contra h
  have := hshort h
  omega
