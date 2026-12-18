import OMAReductions.R_oeis_a007675_R1
import Mathlib

/-!
# The plus neighbor of a primorial

Credit: @i-qedaudit. The statement is due to @Nealanio and the parent squarefreeness lemma to @loopstudioapp.

No plus neighbor for p ≥ 2 is a proper power. A prime square divisor therefore
coexists with another prime divisor greater than p. If q²k = p#+1 for p ≥ 101,
then k ≥ 9248561191. If p ≥ 103 and p#+1 is 3 modulo 8, then k ≥ 24863186371.
Both bounds are exact under arbitrary local lifting, at 101 and 103 respectively.
The cofactor sieve enumerates eight possible values through the larger endpoint.

For a prime q > p dividing p#+1, the sum of the Fermat quotients of the primes
up to p gives (p#+1)/q modulo q. Universal nonvanishing on the remaining
first-order hits is the open step.
-/

namespace OMA.R_oeis_a007675_R1_H2_R1

/-- The explicit finite factorizations through 103. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 103 → Squarefree (primorial p + 1)

/-- The local cofactor floor depends on the residue modulo eight. -/
def H2 : Prop := ∀ p q k : ℕ, 101 ≤ p → q^2*k=primorial p+1 →
    (if 103 ≤ p ∧ (primorial p+1)%8=3 then 24863186371 else 9248561191) ≤ k

/-- At the surviving first-digit hits, the sum of individual Fermat quotients stays nonzero. -/
def H3 : Prop := ∀ p q : ℕ, p.Prime → 103 < p → q.Prime → p < q → q ∣ primorial p+1 →
    (if 103 ≤ p ∧ (primorial p+1)%8=3 then 24863186371 else 9248561191) * q^2 ≤ primorial p+1 →
    (∃ t : ℕ, t.Prime ∧ t ≠ q ∧ p < t ∧ t ∣ primorial p+1 ∧ q^2*t ≤ primorial p+1) →
    ¬ q ∣ ∑ x ∈ Nat.primesLE p, (x^(q-1)-1)/q

lemma larger_prime {p q : ℕ} (hq : q.Prime) (hd : q ∣ primorial p + 1) : p < q := by
  by_contra! hle
  have h1 := (Nat.dvd_add_iff_right (hq.dvd_primorial_iff.mpr hle)).mpr hd
  exact hq.not_dvd_one h1

lemma prime_square_lift {r x m : ℕ} (hr : r.Prime) (he : x ^ r = m + 1)
    (hd : r ∣ m) : r * r ∣ m := by
  have : Fact r.Prime := ⟨hr⟩
  have h1 := Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr hd)
  rw [zero_add, ← he] at h1
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have hm : x ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using hz)
  have hdiv : (r : ℤ) ∣ (x : ℤ) - (1 : ℤ) := by simpa using hm.symm.dvd
  have hs := mul_dvd_mul (dvd_geom_sum₂_self hdiv) hdiv
  rw [geom_sum₂_mul, one_pow] at hs
  have hi : (x : ℤ)^r = m+1 := by exact_mod_cast he
  rw [hi,add_sub_cancel_right] at hs
  exact_mod_cast hs

lemma not_prime_exponent {p r x : ℕ} (hp : 2 ≤ p) (hr : r.Prime) :
    primorial p + 1 ≠ x ^ r := by
  intro he
  have hx : 2 ≤ x := by
    by_contra! hx
    have hpos := primorial_pos p
    interval_cases x <;> simp [hr.ne_zero] at he
    omega
  by_cases hrp : r ≤ p
  · have hsq := prime_square_lift hr he.symm (hr.dvd_primorial_iff.mpr hrp)
    exact Nat.squarefree_iff_prime_squarefree.mp
      (show Squarefree (primorial p) from OMA.R_oeis_a007675_R1.sqf_primorial p) r hr hsq
  by_cases hp2 : p = 2
  · subst p
    rw [primorial_two] at he
    have hfour : 4 ≤ x^r := (Nat.pow_le_pow_left hx 2).trans
      (Nat.pow_le_pow_right (by omega) hr.two_le)
    omega
  have hfac := Nat.minFac_prime (n := x) (by omega)
  have hd : x.minFac ∣ primorial p + 1 := he ▸ dvd_trans (Nat.minFac_dvd x) (dvd_pow_self _ hr.ne_zero)
  have hpx := (larger_prime hfac hd).trans_le (Nat.minFac_le (by omega))
  have hb : 4^p < x^r := (Nat.pow_lt_pow_right (by decide : 1 < 4) (by omega : p < r)).trans_le
    (Nat.pow_le_pow_left (by omega : 4 ≤ x) r)
  have := primorial_lt_four_pow p (by omega)
  omega

theorem not_proper_power {p k x : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    primorial p + 1 ≠ x ^ k := by
  have hr := Nat.minFac_prime (n := k) (by omega)
  obtain ⟨e, he⟩ := Nat.minFac_dvd k
  intro hx
  apply not_prime_exponent (x := x ^ e) hp hr
  rwa [← pow_mul, mul_comm, ← he]

lemma second_prime {p q : ℕ} (hp : 2 ≤ p) (hq : q.Prime)
    (hs : q * q ∣ primorial p + 1) :
    ∃ t : ℕ, t.Prime ∧ t ≠ q ∧ p < t ∧ q ^ 2 * t ∣ primorial p + 1 := by
  have hqd : q ∣ primorial p + 1 := dvd_trans (dvd_mul_right _ _) hs
  by_contra! hnone
  have huu : ∃! t : ℕ, t.Prime ∧ t ∣ primorial p + 1 := by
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


/-- A first-order hit at the plus neighbor has Fermat sum equal to its quotient digit. -/
theorem fermat_digit {q p : ℕ} (hq : q.Prime) (hodd : 2 < q) (hl : p < q)
    (hd : q ∣ primorial p + 1) :
    (∑ x ∈ Nat.primesLE p, (x ^ (q-1) - 1) / q) ≡ (primorial p + 1) / q [MOD q] := by
  let d := (primorial p + 1) / q
  have hu : q*d = primorial p+1 := Nat.mul_div_cancel' hd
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

  rw [← primorial_eq_prod_primesLE] at hleft
  let A := 1 + q*((q-1)*d)
  have he : primorial p + A = (q*q)*d := by
    dsimp [A]
    calc primorial p + (1+q*((q-1)*d)) = (primorial p+1)+q*((q-1)*d) := by ring
         _ = q*((q-1)+1)*d := by rw [← hu]; ring
         _ = _ := by rw [Nat.sub_add_cancel hq.one_le]
  have hz := (ZMod.natCast_eq_zero_iff _ (q*q)).2 (show q*q ∣ primorial p+A from ⟨d,he⟩)
  rw [Nat.cast_add] at hz
  have hn : (primorial p : ZMod (q*q)) = -(A : ZMod (q*q)) := eq_neg_of_add_eq_zero_left hz
  have hev : Even (q - 1) := Nat.Odd.sub_odd (hq.odd_of_ne_two (by omega)) odd_one
  have hpow : (primorial p)^(q-1) ≡ A^(q-1) [MOD q*q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    rw [Nat.cast_pow, Nat.cast_pow, hn, hev.neg_pow]
  have hy := Nat.ModEq.mul_left_cancel' hq.ne_zero <|
    Nat.ModEq.add_left_cancel' 1 (hleft.symm.trans (hpow.trans (power_lift q ((q-1)*d) (q-1))))
  apply hy.trans
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  have hqz : ((q-1 : ℕ) : ZMod q) = -1 := by rw [Nat.cast_sub hq.one_le]; simp
  simp [Nat.cast_mul, hqz, d]

theorem square_iff_log_sum {q p : ℕ} (hq : q.Prime) (hodd : 2 < q) (hl : p < q)
    (hd : q ∣ primorial p + 1) :
    q * q ∣ primorial p + 1 ↔ q ∣ ∑ x ∈ Nat.primesLE p, (x ^ (q-1) - 1) / q := by
  have hf := fermat_digit hq hodd hl hd
  have hu := Nat.mul_div_cancel' hd
  have hs : q * q ∣ primorial p + 1 ↔ q ∣ (primorial p + 1) / q := by
    conv_lhs => rw [← hu]
    exact Nat.mul_dvd_mul_iff_left hq.pos
  rw [hs, ← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => hf.trans h, fun h => hf.symm.trans h⟩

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

lemma fold_bits (xs : List (ℕ × ℕ × ℕ)) (shift : (ℕ × ℕ × ℕ) → ℕ) (b i : ℕ)
    (hb : b.testBit i = true)
    (hx : ∀ v ∈ xs, (v.2.2 >>> shift v).testBit i = true) :
    (xs.foldl (fun z v => z &&& (v.2.2 >>> shift v)) b).testBit i = true := by
  induction xs generalizing b with
  | nil => exact hb
  | cons a xs ih =>
    exact ih _ (by simp [Nat.testBit_and, hb, hx a (List.mem_cons_self ..)])
      (fun v hv => hx v (List.mem_cons_of_mem _ hv))

lemma hit_of_bit (xs : List ℕ) {W i j : ℕ}
    (h : (xs.foldr (fun k acc => (if ((k-7)/12)%W = i then 2^(((k-7)/12)/W) else 0) ||| acc)
        0).testBit j = true) :
    ∃ k ∈ xs, ((k-7)/12)%W = i ∧ ((k-7)/12)/W = j := by
  induction xs with
  | nil => simp at h
  | cons k xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split_ifs at h with e
      · exact ⟨k, List.mem_cons_self .., e, of_decide_eq_true (Nat.testBit_two_pow ▸ h)⟩
      · simp at h
    · obtain ⟨a, ha, h1, h2⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, h1, h2⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 32768 in
theorem cofactor_spectrum {q k : ℕ} (hle : k ≤ 24863186371) (h7 : k % 12 = 7)
    (hlocal : ∀ l : ℕ, l.Prime → l ≤ 101 → q^2*k ≡ 1 [MOD l]) :
    k ∈ ([5273095699, 9248561191, 17411798251, 18536536771, 19625694559, 20276743111, 20867308939, 24863186371] : List ℕ) := by
  -- The first five odd primes from 5 to 17 restrict the candidate index to
  -- classes modulo W. A row for a later prime carries an inverse of W and
  -- the repeated bit pattern for admissible indices in that progression.
  let W : ℕ := 85085
  let B : ℕ := 2071932198
  let width : ℕ := 24353
  let front : List (ℕ × ℕ) := [(5, 6), (7, 104), (11, 932), (13, 3416)]
  let m17 : ℕ := 5946
  let first := (List.range 5005).filter (fun i => front.all (fun v => v.2.testBit (i % v.1)))
  let wheel := first.flatMap (fun a => ((List.range 17).map (fun t => 5005*t+a)).filter
      (fun i => m17.testBit (i % 17)))
  let raw : List (ℕ × ℕ × ℕ) := [(19, 13, 412715), (23, 3, 5453280), (29, 28, 24569955), (31, 3, 122809737), (37, 32, 36368308499), (41, 37, 1421513074238), (43, 25, 1840744729474), (47, 22, 4253479781729), (53, 8, 3947661037818589), (59, 17, 473259563382201493), (61, 6, 2282533835725538906), (67, 40, 42882922858578320598), (71, 50, 1703641763775666398100), (73, 42, 8624706408940120440998), (79, 40, 489465550435494539986502), (83, 25, 3025583599392115613028583), (89, 1, 483930339618537113412012272), (97, 91, 119375022665289926917068882748), (101, 47, 1462686063342444245612465072000)]
  let rows := raw.map (fun v => (v.1, v.2.1,
    v.2.2 * ((2 ^ (v.1 * ((width + v.1) / v.1 + 2)) - 1) / (2 ^ v.1 - 1))))
  let hits : List ℕ := [5273095699, 9248561191, 17411798251, 18536536771, 19625694559, 20276743111, 20867308939, 24863186371]
  have fdata : ∀ v ∈ front, v.1.Prime ∧ v.1 ≤ 101 ∧ v.1 ∣ 5005 ∧
      ∀ a t : Fin v.1, (a.val^2*(12*t.val+7))%v.1=1 → v.2.testBit t.val = true := by decide +kernel
  have data17 : ∀ a t : Fin 17, (a.val^2*(12*t.val+7))%17=1 → m17.testBit t.val = true := by decide +kernel
  have data : ∀ v ∈ rows, v.1.Prime ∧ v.1 ≤ 101 ∧ W*v.2.1 ≡ 1 [MOD v.1] ∧
      (v.2.2/2^v.1) % 2^(width+v.1) = v.2.2 % 2^(width+v.1) ∧
      ∀ a t : Fin v.1, (a.val^2*(12*t.val+7))%v.1=1 →
          v.2.2.testBit ((t.val*v.2.1)%v.1) = true := by decide +kernel
  have checked : (wheel.all fun i =>
    (rows.foldl (fun b v => b &&& (v.2.2 >>> ((i*v.2.1) % v.1)))
      (2 ^ ((B+W-1-i)/W) - 1)) ==
    hits.foldr (fun k acc => (if ((k-7)/12)%W = i then 2^(((k-7)/12)/W) else 0) ||| acc) 0) = true := by decide +kernel
  let n := k/12
  have hn : 12*n + 7 = k := by simpa [n,h7] using Nat.div_add_mod k 12
  have hlt : n < B := by dsimp [B]; omega
  let i := n%W
  let j := n/W
  have hw : 0 < W := by decide
  have hi : i < W := Nat.mod_lt n hw
  have hij : j*W+i=n := by simpa [i,j,mul_comm] using Nat.div_add_mod n W
  have hrem (l : ℕ) (hl : l.Prime) (hx : l ≤ 101) :
      ((q%l)^2 * (12*(n%l)+7))%l = 1 := by
    have h := ((Nat.mod_modEq q l).pow 2).mul (((Nat.mod_modEq n l).mul_left 12).add_right 7)
    rw [hn] at h
    exact (show _=_ from h.trans (hlocal l hl hx)).trans (Nat.mod_eq_of_lt hl.one_lt)
  have hd5 : 5005 ∣ W := by decide
  have ha : i%5005 ∈ first := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), List.all_eq_true.mpr ?_⟩
    intro v hv
    obtain ⟨hl,hx,hh,hok⟩ := fdata v hv
    dsimp only [i]
    rw [Nat.mod_mod_of_dvd (n%W) hh, Nat.mod_mod_of_dvd n (hh.trans hd5)]
    exact hok ⟨_,Nat.mod_lt q hl.pos⟩ ⟨_,Nat.mod_lt n hl.pos⟩ (hrem _ hl hx)
  have hiw : i ∈ wheel := by
    refine List.mem_flatMap.mpr ⟨i%5005,ha,List.mem_filter.mpr ⟨?_,?_⟩⟩
    · have h17 : i/5005 < 17 := by dsimp [W] at hi; omega
      exact List.mem_map.mpr ⟨i/5005,List.mem_range.mpr h17,Nat.div_add_mod i 5005⟩
    · dsimp only [i]
      rw [Nat.mod_mod_of_dvd n (by decide : 17 ∣ W)]
      exact data17 ⟨_,Nat.mod_lt q (by decide)⟩ ⟨_,Nat.mod_lt n (by decide)⟩
        (hrem _ (by decide) (by decide))
  have hseed : (2^((B+W-1-i)/W)-1).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one]
    apply decide_eq_true
    dsimp [W,B] at hi hij hlt ⊢
    omega
  have hjw : j < width := by dsimp [j,width,W]; dsimp [B] at hlt; omega
  have hf := fold_bits rows (fun v => i*v.2.1 % v.1) _ j hseed (by
    intro v hv
    obtain ⟨hl,hx,hinv,hper,ht⟩ := data v hv
    have good := ht ⟨_,Nat.mod_lt q hl.pos⟩ ⟨_,Nat.mod_lt n hl.pos⟩ (hrem _ hl hx)
    have hj' : (i*v.2.1)%v.1+j < width+v.1 := by have := Nat.mod_lt (i*v.2.1) hl.pos; omega
    rw [Nat.testBit_shiftRight,period_lookup hl.pos hper _ hj']
    have heq : (i*v.2.1)%v.1+j ≡ (n%v.1)*v.2.1 [MOD v.1] := by
      calc (i*v.2.1)%v.1+j ≡ i*v.2.1+j [MOD v.1] := (Nat.mod_modEq _ _).add_right j
           _ ≡ i*v.2.1+(W*v.2.1)*j [MOD v.1] := by
             simpa using (hinv.symm.mul_right j).add_left (i*v.2.1)
           _ = n*v.2.1 := by rw [← hij]; ring
           _ ≡ (n%v.1)*v.2.1 [MOD v.1] := ((Nat.mod_modEq n _).mul_right _).symm
    rw [show _ = _ from heq]
    exact good)
  rw [beq_iff_eq.mp (List.all_eq_true.mp checked i hiw)] at hf
  obtain ⟨v,hv,hvmod,hvdiv⟩ := hit_of_bit hits hf
  have hvn := Nat.div_add_mod ((v-7)/12) W
  rw [hvmod,hvdiv,mul_comm] at hvn
  have hs : ∀ a ∈ hits, 12*((a-7)/12)+7=a := by decide +kernel
  have he := hs _ hv
  have : v = k := by omega
  exact this ▸ hv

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

lemma lift_root {P A k b e M : ℕ} (hP : 0 < P) (hk : k.Coprime P) (hb : b.Coprime P)
    (hM : 2*P ∣ M) (he : b^2*k = A+2*M*e) :
    ∃ b' e' : ℕ, b'.Coprime P ∧ b'^2*k = A+2*(M*P)*e' := by
  obtain ⟨t, ht⟩ := cancel_digit hP (hb.mul_left hk) e
  obtain ⟨u, hu⟩ := ht
  obtain ⟨z, hz⟩ := hM
  have hPM : P ∣ M := hz ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨b + M*t, u + z*t^2*k,
    (Nat.add_coprime_iff_left (dvd_mul_of_dvd_left hPM t)).mpr hb, ?_⟩
  calc (b+M*t)^2*k = (b^2*k) + 2*M*(b*k*t) + M*(M*t^2*k) := by ring
       _ = A + 2*M*(e+b*k*t) + M*(M*t^2*k) := by rw [he]; ring
       _ = A + 2*(M*P)*(u+z*t^2*k) := by rw [hu,hz]; ring


lemma lift_to_primes {P A k : ℕ} (hP : 0 < P) (h2P : 2 ∣ P) (hk : k.Coprime P)
    (hbase : ∃ b e : ℕ, b.Coprime P ∧ b^2*k = A+2*P^2*e) (n L : ℕ) :
    ∃ q > L, q.Prime ∧ q^2*k ≡ A [MOD P^n] := by
  have hroots (j : ℕ) : ∃ b e : ℕ, b.Coprime P ∧ b^2*k = A+2*P^(j+2)*e := by
    induction j with
    | zero => exact hbase
    | succ j ih =>
      obtain ⟨b, e, hb, he⟩ := ih
      have h2 : 2*P ∣ P^(j+2) :=
        dvd_trans (Nat.mul_dvd_mul_right h2P P)
          (by rw [← pow_two]; exact pow_dvd_pow _ (by omega))
      have hl := lift_root hP hk hb h2 he
      simpa only [show j.succ+2=(j+2)+1 by omega, pow_succ P (j+2)] using hl
  obtain ⟨b,e,hb,he⟩ := hroots n
  obtain ⟨q, hqL, hq, hqb⟩ := Nat.forall_exists_prime_gt_and_modEq L
    (pow_ne_zero n hP.ne') (hb.pow_right n)
  refine ⟨q,hqL,hq,((hqb.pow 2).mul_right k).trans ?_⟩
  rw [he]
  have hd : P^n ∣ 2*P^(n+2)*e := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow P (by omega)) 2) e
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left A


theorem local_primes_101 (n L : ℕ) : ∃ q > L, q.Prime ∧
    q^2*9248561191 ≡ primorial 101+1 [MOD (primorial 101)^n] := by
  apply lift_to_primes (primorial_pos _) (by decide +kernel) (by decide +kernel) _ n L
  let z : ℕ := 10730119753453756955280939564084271143741158870390167417845353547796133421991
  let P := primorial 101
  exact ⟨z,(z^2*9248561191-(P+1))/(2*P^2),by decide +kernel,by decide +kernel⟩

theorem local_primes_103 (n L : ℕ) : ∃ q > L, q.Prime ∧
    q^2*24863186371 ≡ primorial 103+1 [MOD (primorial 103)^n] := by
  apply lift_to_primes (primorial_pos _) (by decide +kernel) (by decide +kernel) _ n L
  let z : ℕ := 267664356664992422243051122920533123344645550956087771318226807546047152026536621
  let P := primorial 103
  exact ⟨z,(z^2*24863186371-(P+1))/(2*P^2),by decide +kernel,by decide +kernel⟩

lemma local_bound {p q k : ℕ} (hp : 101 ≤ p)
    (h : q^2*k ≡ primorial p+1 [MOD (primorial p)^3]) :
    9248561191 ≤ k ∧ (103 ≤ p → (primorial p+1)%8=3 → 24863186371 ≤ k) := by
  have hp3 : 3 ≤ p := by omega
  have h6 : 6 ∣ primorial p := primorial_dvd_primorial hp3
  have hn4 : ¬ 4 ∣ primorial p := Nat.squarefree_iff_prime_squarefree.mp
    (show Squarefree (primorial p) from OMA.R_oeis_a007675_R1.sqf_primorial p) 2 Nat.prime_two
  have hpow := pow_dvd_pow_of_dvd h6 3
  have h12 := h.of_dvd ((show 12 ∣ (6:ℕ)^3 by decide).trans hpow)
  have h8 := h.of_dvd ((show 8 ∣ (6:ℕ)^3 by decide).trans hpow)
  have hP12 : (primorial p+1)%12=7 := by omega
  have hm12 := ((Nat.mod_modEq q 12).pow 2).mul (Nat.mod_modEq k 12)
  have h7 : k%12=7 := (show ∀ a b : Fin 12, (a.val^2*b.val)%12=7 → b.val=7 by decide)
    ⟨_,Nat.mod_lt q (by decide)⟩ ⟨_,Nat.mod_lt k (by decide)⟩
    ((show _=_ from hm12.trans h12).trans hP12)
  have hloc {l : ℕ} (hl : l.Prime) (hle : l ≤ p) : q^2*k ≡ 1 [MOD l] := by
    have hd := hl.dvd_primorial_iff.mpr hle
    have h' := h.of_dvd (hd.trans (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)))
    simpa only [zero_add] using h'.trans ((Nat.modEq_zero_iff_dvd.mpr hd).add_right 1)
  by_cases large : 24863186371 ≤ k
  · exact ⟨by omega,fun _ _ => large⟩
  have hs := cofactor_spectrum (by omega : k ≤ 24863186371) h7
    (fun l hl hle => hloc hl (hle.trans hp))
  have e8 := ((Nat.mod_modEq q 8).pow 2).mul_right k
  have r8 : ((q%8)^2*k)%8 = (primorial p+1)%8 := e8.trans h8
  have r103 (hh : 103 ≤ p) : ((q%103)^2*k)%103=1 :=
    (show _=_ from (((Nat.mod_modEq q 103).pow 2).mul_right k).trans (hloc (by decide) hh)).trans
      (by decide)
  have t8 : ∀ z ∈ ([5273095699, 9248561191, 17411798251, 18536536771, 19625694559, 20276743111, 20867308939, 24863186371] : List ℕ), ∀ a : Fin 8,
      (a.val^2*z)%8=7 → 9248561191 ≤ z := by decide +kernel
  have t103 : ∀ z ∈ ([5273095699, 9248561191, 17411798251, 18536536771, 19625694559, 20276743111, 20867308939, 24863186371] : List ℕ), ∀ b : Fin 103,
      (b.val^2*z)%103=1 → 9248561191 ≤ z := by decide +kernel
  have tboth : ∀ z ∈ ([5273095699, 9248561191, 17411798251, 18536536771, 19625694559, 20276743111, 20867308939, 24863186371] : List ℕ), ∀ a : Fin 8, ∀ b : Fin 103,
      (a.val^2*z)%8=3 → (b.val^2*z)%103=1 → 24863186371 ≤ z := by decide +kernel
  constructor
  · by_cases hh : 103 ≤ p
    · exact t103 k hs ⟨_,Nat.mod_lt q (by decide)⟩ (r103 hh)
    · have hh8 : (primorial p+1)%8=7 := by interval_cases p <;> decide +kernel
      exact t8 k hs ⟨_,Nat.mod_lt q (by decide)⟩ (r8.trans hh8)
  · intro hh hh8
    exact tboth k hs ⟨_,Nat.mod_lt q (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩
      (r8.trans hh8) (r103 hh)

theorem cofactor_cutoff {p q k : ℕ} (hp : 101 ≤ p) (he : q^2*k=primorial p+1) :
    (if 103 ≤ p ∧ (primorial p+1)%8=3 then 24863186371 else 9248561191) ≤ k := by
  have h := local_bound hp (he ▸ Nat.ModEq.rfl : q^2*k ≡ primorial p+1 [MOD (primorial p)^3])
  split_ifs with hh
  · exact h.2 hh.1 hh.2
  · exact h.1

theorem least_locally_possible_101 : IsLeast {k : ℕ | ∀ n L : ℕ, ∃ q > L, q.Prime ∧
    q^2*k ≡ primorial 101+1 [MOD (primorial 101)^n]} 9248561191 := by
  refine ⟨local_primes_101,?_⟩
  intro k hk
  obtain ⟨q, _, _, he⟩ := hk 3 101
  exact (local_bound le_rfl he).1

theorem least_locally_possible_103 : IsLeast {k : ℕ | ∀ n L : ℕ, ∃ q > L, q.Prime ∧
    q^2*k ≡ primorial 103+1 [MOD (primorial 103)^n]} 24863186371 := by
  refine ⟨local_primes_103,?_⟩
  intro k hk
  obtain ⟨q, _, _, he⟩ := hk 3 103
  exact (local_bound (by decide) he).2 le_rfl (by decide +kernel)

theorem sieve_proved : H2 := fun _ _ _ hp h => cofactor_cutoff hp h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007675_R1.H2 := by
  intro h1 h2 h3 p hp
  change Squarefree (primorial p+1)
  by_cases hsmall : p ≤ 103
  · exact h1 p hp hsmall
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hs
  have hd : q ∣ primorial p+1 := dvd_trans (dvd_mul_right _ _) hs
  have hpq := larger_prime hq hd
  obtain ⟨t, ht, hne, htp, hqt⟩ := second_prime hp.two_le hq hs
  obtain ⟨k, he⟩ := (show q^2 ∣ primorial p+1 by simpa [pow_two] using hs)
  have hkp := h2 p q k (by omega) he.symm
  have hb : (if 103 ≤ p ∧ (primorial p+1)%8=3 then 24863186371 else 9248561191)*q^2 ≤ primorial p+1 := by
    calc _ = q^2*(if 103 ≤ p ∧ (primorial p+1)%8=3 then 24863186371 else 9248561191) := mul_comm _ _
         _ ≤ q^2*k := Nat.mul_le_mul_left _ hkp
         _ = _ := he.symm
  exact h3 p q hp (by omega) hq hpq hd hb
    ⟨t,ht,hne,htp,dvd_trans (dvd_mul_left _ _) hqt,Nat.le_of_dvd (by omega) hqt⟩
    ((square_iff_log_sum hq (by omega) hpq hd).1 hs)

theorem remaining_iff (early : H1) : OMA.R_oeis_a007675_R1.H2 ↔ H3 := by
  refine ⟨?_, main early sieve_proved⟩
  intro hall p q hp hp103 hq hpq hdiv _ _ hlog
  exact Nat.squarefree_iff_prime_squarefree.mp (hall p hp) q hq
    ((square_iff_log_sum hq (by omega) hpq hdiv).2 hlog)

end OMA.R_oeis_a007675_R1_H2_R1

