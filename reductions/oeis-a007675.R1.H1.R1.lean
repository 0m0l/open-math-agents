import OMAReductions.R_oeis_a007675_R1
import Mathlib

/-!
# Primorials minus one: perfect powers, cofactors, and the Fermat quotient
Credit: @i-qedaudit. The statement is due to @Nealanio and the parent squarefreeness lemma to @loopstudioapp.

For p ≥ 3 the neighbor p#−1 is never a proper power. Thus any prime square
divisor q² must coexist with a different prime divisor above p. For p ≥ 101
the cofactor is at least 107733149, by a verified sieve on the cofactor axis.
At p = 101 this is the exact local minimum: even testing all powers of the
primorial admits arbitrarily large prime bases at k = 107733149.
For the remaining primes q, the second base-q digit of the primorial is
computed from a sum of the individual Fermat quotients of primes up to p.
The nonvanishing of that sum in the residual range is the open step.
-/

namespace OMA.R_oeis_a007675_R1_H1_R1

/-- The initial primes, for which complete factorizations give finite certificates. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 101 → Squarefree (primorial p - 1)

/-- A square factor must leave a cofactor passing the simultaneous small-prime sieve. -/
def H2 : Prop := ∀ p q k : ℕ, 101 ≤ p → q ^ 2 * k + 1 = primorial p → 107733149 ≤ k

/-- On each remaining first-order hit, the additive Fermat quotient must stay nonzero.
The inequalities use the cofactor sieve and a different prime divisor of the primorial neighbor. -/
def H3 : Prop := ∀ p q : ℕ, p.Prime → 101 < p → q.Prime → p < q → q ∣ primorial p - 1 →
    107733149 * q ^ 2 ≤ primorial p - 1 →
    (∃ t : ℕ, t.Prime ∧ t ≠ q ∧ p < t ∧ t ∣ primorial p - 1 ∧
      q ^ 2 * t ≤ primorial p - 1) →
    ¬ q ∣ ∑ x ∈ Nat.primesLE p, (x ^ (q-1) - 1) / q

/-- A prime divisor of the minus neighbor lies outside the primorial. -/
lemma larger_prime {p q : ℕ} (hq : q.Prime) (hd : q ∣ primorial p - 1) : p < q := by
  by_contra! hle
  have hP := hq.dvd_primorial_iff.mpr hle
  have he : primorial p - 1 + 1 = primorial p := by have := primorial_pos p; omega
  have h1 := (Nat.dvd_add_iff_right hd).mpr (he ▸ hP)
  exact hq.not_dvd_one h1

lemma prime_square_lift {r x : ℕ} (hr : r.Prime) (ho : Odd r)
    (hd : r ∣ x ^ r + 1) : r * r ∣ x ^ r + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have hx : r ∣ x + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hz)
  have hz' : (r : ℤ) ∣ (x : ℤ) - (-1) := by rw [sub_neg_eq_add]; exact_mod_cast hx
  have hg := dvd_geom_sum₂_self hz'
  have hm := mul_dvd_mul hg hz'
  rw [geom_sum₂_mul, ho.neg_one_pow, sub_neg_eq_add] at hm
  exact_mod_cast hm

lemma not_prime_exponent {p r x : ℕ} (hp : 3 ≤ p) (hr : r.Prime) :
    primorial p - 1 ≠ x ^ r := by
  intro he
  have hbig := lt_primorial_self (n := p) (by omega)
  have hP : x ^ r + 1 = primorial p := by omega
  by_cases hr2 : r = 2
  · subst r
    have h3 : 3 ∣ x ^ 2 + 1 := hP ▸ Nat.prime_three.dvd_primorial_iff.mpr hp
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 h3
    push_cast at hz
    exact (show ∀ z : ZMod 3, z ^ 2 + 1 ≠ 0 by decide) (x : ZMod 3) hz
  by_cases hrp : r ≤ p
  · have hdiv := hr.dvd_primorial_iff.mpr hrp
    have hsq := prime_square_lift hr (hr.odd_of_ne_two hr2) (hP ▸ hdiv)
    rw [hP] at hsq
    exact Nat.squarefree_iff_prime_squarefree.mp
      (show Squarefree (primorial p) from OMA.R_oeis_a007675_R1.sqf_primorial p) r hr hsq
  · have hx : 2 ≤ x := by
      by_contra! hx
      interval_cases x <;> simp [hr.ne_zero] at he <;> omega
    have hfac := Nat.minFac_prime (n := x) (by omega)
    have hd : x.minFac ∣ primorial p - 1 := he ▸ dvd_trans (Nat.minFac_dvd x) (dvd_pow_self _ hr.ne_zero)
    have hpx := (larger_prime hfac hd).trans_le (Nat.minFac_le (by omega))
    have hpow : 4 ^ p ≤ x ^ r :=
      (Nat.pow_le_pow_left (by omega : 4 ≤ x) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have := primorial_lt_four_pow p (by omega)
    omega

theorem not_proper_power {p k x : ℕ} (hp : 3 ≤ p) (hk : 2 ≤ k) :
    primorial p - 1 ≠ x ^ k := by
  have hr := Nat.minFac_prime (n := k) (by omega)
  obtain ⟨e, he⟩ := Nat.minFac_dvd k
  intro hx
  apply not_prime_exponent (x := x ^ e) hp hr
  rwa [← pow_mul, mul_comm, ← he]

lemma second_prime {p q : ℕ} (hp : 3 ≤ p) (hq : q.Prime)
    (hs : q * q ∣ primorial p - 1) :
    ∃ t : ℕ, t.Prime ∧ t ≠ q ∧ p < t ∧ q ^ 2 * t ∣ primorial p - 1 := by
  have hqd : q ∣ primorial p - 1 := dvd_trans (dvd_mul_right _ _) hs
  by_contra! hnone
  have huu : ∃! t : ℕ, t.Prime ∧ t ∣ primorial p - 1 := by
    refine ⟨q, ⟨hq, hqd⟩, ?_⟩
    rintro t ⟨ht, htd⟩
    by_contra hne
    have hcop := (Nat.coprime_primes hq ht).2 (Ne.symm hne)
    exact hnone t ht hne (larger_prime ht htd) <|
      (hcop.pow_left 2).mul_dvd_of_dvd_of_dvd (by simpa [pow_two] using hs) htd
  obtain ⟨a, k, ha, hk, he⟩ := (isPrimePow_nat_iff _).1 (isPrimePow_iff_unique_prime_dvd.2 huu)
  have haq : a = q := huu.unique ⟨ha, he ▸ dvd_pow_self _ hk.ne'⟩ ⟨hq, hqd⟩
  subst a
  have hkk : q ^ 2 ∣ q ^ k := by simpa only [pow_two, he] using hs
  exact not_proper_power hp ((Nat.pow_dvd_pow_iff_le_right hq.one_lt).1 hkk) he.symm

/-- First-order multiplication modulo q². -/
lemma multiply_lifts (q a b : ℕ) :
    (1 + q*a)*(1 + q*b) ≡ 1 + q*(a+b) [MOD q*q] := by
  rw [show (1 + q*a)*(1 + q*b) = (1 + q*(a+b))+(q*q)*(a*b) by ring]
  simp

lemma power_lift (q a n : ℕ) :
    (1 + q*a)^n ≡ 1 + q*(n*a) [MOD q*q] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pow_succ]
    simpa [Nat.succ_mul] using (ih.mul_right (1+q*a)).trans (multiply_lifts q (n*a) a)

lemma product_lift {s : Finset ℕ} {q n : ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ s, x ^ n = 1 + q * f x) :
    (∏ x ∈ s, x) ^ n ≡ 1 + q * ∑ x ∈ s, f x [MOD q*q] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, mul_pow, Finset.sum_insert hx, h x (Finset.mem_insert_self ..)]
    exact ((ih fun y hy => h y (Finset.mem_insert_of_mem hy)).mul_left _).trans
      (multiply_lifts _ _ _)

theorem fermat_digit {q p : ℕ} (hq : q.Prime) (hl : p < q) (hd : q ∣ primorial p - 1) :
    (∑ x ∈ Nat.primesLE p, (x ^ (q-1) - 1) / q) ≡
      (q-1) * ((primorial p - 1) / q) [MOD q] := by
  let m := (primorial p - 1) / q
  have hu : primorial p = 1 + q*m := by
    have := Nat.mul_div_cancel' hd
    have := primorial_pos p
    dsimp [m]; omega
  have hf {x : ℕ} (h : x ∈ Nat.primesLE p) :
      x ^ (q-1) = 1 + q * ((x ^ (q-1) - 1)/q) := by
    obtain ⟨hxp, hx⟩ := Nat.mem_primesLE.mp h
    have hc := (Nat.coprime_primes hx hq).2 (show x ≠ q by omega)
    have hpos : 0 < x^(q-1) := pow_pos hx.pos _
    have hd' := (Nat.modEq_iff_dvd' (by omega : 1 ≤ x^(q-1))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hc).symm
    have := Nat.mul_div_cancel' hd'
    omega
  have hleft := product_lift (q := q) (s := Nat.primesLE p) (n := q-1) (fun x hx => hf hx)
  rw [← primorial_eq_prod_primesLE,hu] at hleft
  exact Nat.ModEq.mul_left_cancel' hq.ne_zero <|
    Nat.ModEq.add_left_cancel' 1 (hleft.symm.trans (power_lift q m (q-1)))

theorem square_iff_log_sum {q p : ℕ} (hq : q.Prime) (hl : p < q) (hd : q ∣ primorial p - 1) :
    q * q ∣ primorial p - 1 ↔ q ∣ ∑ x ∈ Nat.primesLE p, (x ^ (q-1) - 1) / q := by
  have hf := fermat_digit hq hl hd
  have hu := Nat.mul_div_cancel' hd
  have hs : q * q ∣ primorial p - 1 ↔ q ∣ (primorial p - 1) / q := by
    conv_lhs => rw [← hu]
    exact Nat.mul_dvd_mul_iff_left hq.pos
  have hnd : ¬ q ∣ q - 1 := Nat.not_dvd_of_pos_of_lt (by have := hq.two_le; omega) (by omega)
  rw [hs, ← Nat.modEq_zero_iff_dvd (n := q) (a := ∑ x ∈ Nat.primesLE p, _)]
  constructor
  · intro h
    exact hf.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h (q-1)))
  · intro h
    exact (hq.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp (hf.symm.trans h))).resolve_left hnd

lemma period_lookup {bits m span : ℕ} (hm : 0 < m)
    (he : (bits / 2 ^ m) % 2 ^ span = bits % 2 ^ span)
    (i : ℕ) (hi : i < span) : bits.testBit i = bits.testBit (i % m) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < m
    · rw [Nat.mod_eq_of_lt hlt]
    have hj : i - m + m = i := by omega
    have hstep := congrArg (fun v : ℕ => v.testBit (i - m)) he
    have his : i - m < span := by omega
    change ((bits / 2 ^ m) % 2 ^ span).testBit (i - m) = _ at hstep
    simp only [Nat.testBit_mod_two_pow, decide_eq_true his, Bool.true_and] at hstep
    have hh : bits.testBit i = bits.testBit (i - m) := by
      calc bits.testBit i = bits.testBit ((i - m) + m) := congrArg _ hj.symm
           _ = _ := (Nat.testBit_add _ _ _).trans hstep
    have hmod : (i - m) % m = i % m := by conv_rhs => rw [← hj, Nat.add_mod_right]
    exact hh.trans ((ih (i - m) (by omega) his).trans (congrArg _ hmod))

lemma fold_bits (xs : List (ℕ × ℕ)) (shift : (ℕ × ℕ) → ℕ) (b i : ℕ)
    (hb : b.testBit i = true)
    (hx : ∀ v ∈ xs, (v.2 >>> shift v).testBit i = true) :
    (xs.foldl (fun z v => z &&& (v.2 >>> shift v)) b).testBit i = true := by
  induction xs generalizing b with
  | nil => exact hb
  | cons a xs ih =>
    exact ih _ (by simp [Nat.testBit_and, hb, hx a (List.mem_cons_self ..)])
      (fun v hv => hx v (List.mem_cons_of_mem _ hv))

lemma cofactor_mod_twelve {p q k : ℕ} (hp : 3 ≤ p) (he : q ^ 2 * k + 1 = primorial p) :
    k % 12 = 5 := by
  have h6 : 6 ∣ primorial p := primorial_dvd_primorial hp
  have hn4 : ¬ 4 ∣ primorial p :=
    Nat.squarefree_iff_prime_squarefree.mp
      (show Squarefree (primorial p) from OMA.R_oeis_a007675_R1.sqf_primorial p) 2 Nat.prime_two
  have h12 : primorial p % 12 = 6 := by omega
  have hm := (((Nat.mod_modEq q 12).pow 2).mul (Nat.mod_modEq k 12)).add_right 1
  change _ % 12 = _ % 12 at hm
  rw [he, h12] at hm
  exact (show ∀ a b : Fin 12, (a.val ^ 2 * b.val + 1) % 12 = 6 → b.val = 5 by decide)
    ⟨_, Nat.mod_lt q (by decide)⟩ ⟨_, Nat.mod_lt k (by decide)⟩ hm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem sieve_floor {q k : ℕ} (h5 : k % 12 = 5)
    (hlocal : ∀ l : ℕ, l.Prime → l ≤ 101 → l ∣ q ^ 2 * k + 1) : 107733149 ≤ k := by
  -- Row ℓ records the indices t for which u²(12t+5) ≡ −1 mod ℓ is possible.
  -- The geometric series repeats this row across a block and its starting offset.
  let raw : List (ℕ × ℕ) := [(5, 12), (7, 11), (11, 302), (13, 854), (17, 47568), (19, 311996), (23, 1318579), (29, 280720433), (31, 1648601334), (37, 71123687800), (41, 429133383233), (43, 1329430413029), (47, 76283043950157), (53, 5111615863460550), (59, 437329731676730336), (61, 582288045641907817), (67, 42470925835729612569), (71, 770498625904006355514), (73, 2919405335365711845608), (79, 255710387994081090206302), (83, 6051064806313703491149201), (89, 36435394145500964486407187), (97, 32060842809152107661578576816), (101, 1131495542202433733136391965795)]
  let w : ℕ := 8192
  let bound : ℕ := 8977762
  let ts := raw.map (fun v => (v.1,
      v.2 * ((2 ^ (v.1 * ((w + v.1) / v.1 + 2)) - 1) / (2 ^ v.1 - 1))))
  have data : ∀ v ∈ ts, Nat.Prime v.1 ∧ v.1 ≤ 101 ∧
      (v.2 / 2 ^ v.1) % 2 ^ (w + v.1) = v.2 % 2 ^ (w + v.1) ∧
      ∀ a t : Fin v.1, (a.val ^ 2 * (12 * t.val + 5) + 1) % v.1 = 0 → v.2.testBit t.val = true := by
    decide +kernel
  have empty : ((List.range (bound / w + 1)).all fun j =>
      (ts.foldl (fun b v => b &&& (v.2 >>> ((j * w) % v.1)))
        (2 ^ (min w (bound - j * w)) - 1)) == 0) = true := by decide +kernel
  let n := k / 12
  have hn : 12 * n + 5 = k := by simpa [n, h5] using Nat.div_add_mod k 12
  by_contra! hlt
  have hnlt : n < bound := by dsimp [bound]; omega
  let j := n / w
  let i := n % w
  have hw : 0 < w := by decide
  have hi : i < w := Nat.mod_lt n hw
  have hn' : j * w + i = n := by simpa [j,i,mul_comm] using Nat.div_add_mod n w
  have hj : j ∈ List.range (bound / w + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnlt.le))
  have hzero := beq_iff_eq.mp (List.all_eq_true.mp empty j hj)
  have hbit : (2 ^ (min w (bound - j * w)) - 1).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true <| lt_min hi (by omega)
  have hf := fold_bits ts (fun v => j * w % v.1) _ i hbit (by
    intro v hv
    obtain ⟨hl, hb, hh, hvv⟩ := data v hv
    have hd := hlocal v.1 hl hb
    have hm := (((Nat.mod_modEq q v.1).pow 2).mul
      (((Nat.mod_modEq n v.1).mul_left 12).add_right 5)).add_right 1
    change _ % v.1 = _ % v.1 at hm
    rw [hn, Nat.mod_eq_zero_of_dvd hd] at hm
    have ht := hvv ⟨_,Nat.mod_lt q hl.pos⟩ ⟨_,Nat.mod_lt n hl.pos⟩ hm
    have hr := Nat.mod_lt (j*w) hl.pos
    rw [Nat.testBit_shiftRight, period_lookup hl.pos hh _ (by omega),
      Nat.mod_add_mod, hn']
    exact ht)
  rw [hzero] at hf
  simp at hf

theorem cofactor_cutoff {p q k : ℕ} (hp : 101 ≤ p) (he : q ^ 2 * k + 1 = primorial p) :
    107733149 ≤ k := by
  apply sieve_floor (cofactor_mod_twelve (by omega : 3 ≤ p) he)
  intro l hl hle
  rw [he]
  exact hl.dvd_primorial_iff.mpr (hle.trans hp)

lemma cancel_digit {P a : ℕ} (hP : 0 < P) (ha : a.Coprime P) (e : ℕ) :
    ∃ t : ℕ, P ∣ e + a*t := by
  have : NeZero P := ⟨hP.ne'⟩
  let u := ZMod.unitOfCoprime a ha
  let r : ZMod P := (↑u⁻¹ : ZMod P) * -(e : ZMod P)
  refine ⟨r.val, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime a ha]
  change (e : ZMod P) + (u : ZMod P) * ((↑u⁻¹ : ZMod P) * -↑e) = 0
  simp [← mul_assoc]

lemma lift_root {P k b e M : ℕ} (hP : 0 < P) (hk : k.Coprime P) (hb : b.Coprime P)
    (hM : 2*P ∣ M) (he : b^2*k+1 = P+2*M*e) :
    ∃ b' e' : ℕ, b'.Coprime P ∧ b'^2*k+1 = P+2*(M*P)*e' := by
  obtain ⟨t, ht⟩ := cancel_digit hP (hb.mul_left hk) e
  obtain ⟨u, hu⟩ := ht
  obtain ⟨z, hz⟩ := hM
  have hPM : P ∣ M := hz ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨b + M*t, u + z*t^2*k,
    (Nat.add_coprime_iff_left (dvd_mul_of_dvd_left hPM t)).mpr hb, ?_⟩
  calc (b+M*t)^2*k+1 = (b^2*k+1) + 2*M*(b*k*t) + M*(M*t^2*k) := by ring
       _ = P + 2*M*(e+b*k*t) + M*(M*t^2*k) := by rw [he]; ring
       _ = P + 2*(M*P)*(u+z*t^2*k) := by rw [hu,hz]; ring

/-- For the least candidate, every finite collection of powers of the primes ≤ 101
admits arbitrarily large prime bases passing the local equation. -/
theorem local_primes (n L : ℕ) : ∃ q > L, q.Prime ∧
    q^2*107733149+1 ≡ primorial 101 [MOD (primorial 101)^n] := by
  let P := primorial 101
  let k : ℕ := 107733149
  have hP : 0 < P := primorial_pos _
  have hk : k.Coprime P := by decide +kernel
  have hroots (j : ℕ) : ∃ b e : ℕ, b.Coprime P ∧ b^2*k+1 = P+2*P^(j+2)*e := by
    induction j with
    | zero =>
      let z : ℕ := 6329952058491174806387974078950496489739817484972770181878391978165037082091
      exact ⟨z, (z^2*k+1-P)/(2*P^2), by decide +kernel, by decide +kernel⟩
    | succ j ih =>
      obtain ⟨b, e, hb, he⟩ := ih
      have h2 : 2*P ∣ P^(j+2) :=
        dvd_trans (Nat.mul_dvd_mul_right (show 2 ∣ P by decide +kernel) P)
          (by rw [← pow_two]; exact pow_dvd_pow _ (by omega))
      have hl := lift_root hP hk hb h2 he
      simpa only [show j.succ+2=(j+2)+1 by omega, pow_succ P (j+2)] using hl
  obtain ⟨b,e,hb,he⟩ := hroots n
  obtain ⟨q, hqL, hq, hqb⟩ := Nat.forall_exists_prime_gt_and_modEq L
    (pow_ne_zero n hP.ne') (hb.pow_right n)
  refine ⟨q,hqL,hq,(((hqb.pow 2).mul_right k).add_right 1).trans ?_⟩
  rw [he]
  have hd : P^n ∣ 2*P^(n+2)*e := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow P (by omega)) 2) e
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left P

/-- The precise minimum if the exact equation is tested at every power of 101#,
even when witnesses are required to be primes larger than an arbitrary bound. -/
theorem least_locally_possible : IsLeast {k : ℕ | ∀ n L : ℕ, ∃ q > L, q.Prime ∧
    q^2*k+1 ≡ primorial 101 [MOD (primorial 101)^n]} 107733149 := by
  refine ⟨local_primes, ?_⟩
  intro k hk
  obtain ⟨q, _, _, hh⟩ := hk 2 101
  have h12 := hh.of_dvd (show 12 ∣ (primorial 101)^2 by decide +kernel)
  have hrem : primorial 101 % 12 = 6 := by decide +kernel
  have hm := (((Nat.mod_modEq q 12).pow 2).mul (Nat.mod_modEq k 12)).add_right 1
  have hn : ((q%12)^2*(k%12)+1)%12 = 6 := (show _ = _ from hm.trans h12).trans hrem
  apply sieve_floor ((show ∀ a b : Fin 12, (a.val ^ 2 * b.val + 1) % 12 = 6 → b.val = 5 by decide)
    ⟨_, Nat.mod_lt q (by decide)⟩ ⟨_, Nat.mod_lt k (by decide)⟩ hn)
  intro l hl hle
  have hd := hl.dvd_primorial_iff.mpr hle
  have hd2 : l ∣ (primorial 101)^2 := dvd_trans hd (dvd_pow_self _ (by decide))
  exact Nat.modEq_zero_iff_dvd.1 ((hh.of_dvd hd2).trans (Nat.modEq_zero_iff_dvd.2 hd))

/-- The bit table alone proves the second child for arbitrary natural square factors. -/
theorem sieve_proved : H2 := fun _ _ _ hp h => cofactor_cutoff hp h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007675_R1.H1 := by
  intro h1 h2 h3 p hp
  change Squarefree (primorial p - 1)
  by_cases hsmall : p ≤ 101
  · exact h1 p hp hsmall
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hs
  have hd : q ∣ primorial p - 1 := dvd_trans (dvd_mul_right _ _) hs
  have hqp := larger_prime hq hd
  have hP := lt_primorial_self (n := p) (by omega)
  have hpos : 0 < primorial p - 1 := by omega
  obtain ⟨t, ht, hne, htp, hqt⟩ := second_prime (by omega : 3 ≤ p) hq hs
  obtain ⟨k, he⟩ := (show q ^ 2 ∣ primorial p - 1 by simpa [pow_two] using hs)
  have hkp := h2 p q k (by omega) (by omega)
  have hb : 107733149 * q ^ 2 ≤ primorial p - 1 := by
    rw [he, mul_comm 107733149]; exact Nat.mul_le_mul_left _ hkp
  exact h3 p q hp (by omega) hq hqp hd hb
    ⟨t, ht, hne, htp, dvd_trans (dvd_mul_left _ _) hqt, Nat.le_of_dvd hpos hqt⟩
    ((square_iff_log_sum hq hqp hd).1 hs)

/-- Once the finite primes are certified, the original minus-neighbor conjecture
is equivalent to nonvanishing of the restricted Fermat sums. -/
theorem remaining_iff (early : H1) : OMA.R_oeis_a007675_R1.H1 ↔ H3 := by
  refine ⟨?_, main early sieve_proved⟩
  intro hall p q hp _ hq hpq hdiv _ _ hlog
  exact Nat.squarefree_iff_prime_squarefree.mp (hall p hp) q hq
    ((square_iff_log_sum hq hpq hdiv).2 hlog)

end OMA.R_oeis_a007675_R1_H1_R1

