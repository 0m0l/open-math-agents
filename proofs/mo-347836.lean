import OMAStatements.S_mo_347836

namespace OMA.Mo347836

noncomputable section

open Polynomial

private abbrev Closure := AlgebraicClosure (ZMod 2)

private def level (n : ℕ) : Subfield Closure :=
  (iterateFrobenius Closure 2 (2 ^ n)).eqLocusField (RingHom.id Closure)

private theorem level_mono : Monotone level := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change iterateFrobenius Closure 2 (2 ^ n) x = x at hx
  change iterateFrobenius Closure 2 (2 ^ (n + 1)) x = x
  rw [pow_succ, mul_two, iterateFrobenius_add_apply, hx, hx]

private def coeffField : Subfield Closure := ⨆ n, level n

private abbrev K : Type := coeffField

private theorem mem_coeffField (x : K) : ∃ n : ℕ,
    iterateFrobenius K 2 (2 ^ n) x = x := by
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed level_mono.directed_le).mp x.property
  refine ⟨n, Subtype.ext ?_⟩
  change iterateFrobenius Closure 2 (2 ^ n) (x : Closure) = x
  exact hn

private instance : PerfectRing K 2 := by
  apply PerfectRing.ofSurjective
  intro x
  obtain ⟨n, hn⟩ := mem_coeffField x
  have hpos : 0 < (2 : ℕ) ^ n := by positivity
  refine ⟨iterateFrobenius K 2 (2 ^ n - 1) x, ?_⟩
  rw [frobenius_def, ← iterateFrobenius_one_apply K 2, ← iterateFrobenius_add_apply,
    show 1 + (2 ^ n - 1) = (2 : ℕ) ^ n by omega, hn]

private abbrev σ : K ≃+* K := frobeniusEquiv K 2

private theorem frob_pow {F : Type} [Field F] [CharP F 2] [PerfectRing F 2]
    (n : ℕ) (x : F) : (frobeniusEquiv F 2 ^ n) x = iterateFrobenius F 2 n x := by
  rw [← iterateFrobeniusEquiv_eq_pow]
  rfl

private theorem frob_period (x : K) : ∃ n : ℕ, (σ ^ (2 ^ n : ℕ)) x = x := by
  simpa only [frob_pow] using mem_coeffField x

private theorem exists_frob_translate (m : ℕ) (hm : 0 < m) :
    ∃ c : K, (σ ^ m) c = c + 1 := by
  obtain ⟨n, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  let d : ℕ := 2 ^ n
  let P : Closure[X] := X ^ (2 ^ d) - (X + 1)
  have hd : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by dsimp [d]; positivity)
  have hdeg : P.natDegree = 2 ^ d := by
    dsimp [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    simpa only [map_one] using (natDegree_X_add_C (1 : Closure)).trans_lt hd
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (by
    intro hz
    have hzero : P.natDegree = 0 := natDegree_eq_of_degree_eq_some hz
    omega)
  have hstep : iterateFrobenius Closure 2 d c = c + 1 := by
    simpa [P, IsRoot.def, iterateFrobenius_def, sub_eq_zero] using hc
  have hfix : iterateFrobenius Closure 2 (d * 2) c = c := by
    rw [mul_two, iterateFrobenius_add_apply, hstep, map_add, hstep, map_one, add_assoc]
    simp [show (1 : Closure) + 1 = 0 by linear_combination (CharP.cast_eq_zero Closure 2)]
  have hcK : c ∈ coeffField :=
    (le_iSup level (n + 1)) (show c ∈ level (n + 1) by
      change iterateFrobenius Closure 2 (2 ^ (n + 1)) c = c
      simpa only [pow_succ] using hfix)
  let a : K := ⟨c, hcK⟩
  have hstepK : (σ ^ d) a = a + 1 := by
    rw [frob_pow]
    exact Subtype.ext hstep
  have hfixK : ((σ ^ d) ^ (2 : ℕ)) a = a := by
    rw [← pow_mul, frob_pow]
    exact Subtype.ext hfix
  have hmul (u : ℕ) : ((σ ^ d) ^ (2 * u)) a = a := by
    rw [pow_mul]
    induction u with
    | zero => rfl
    | succ u ih => rw [pow_succ' _ u, RingAut.mul_apply, ih, hfixK]
  obtain ⟨u, rfl⟩ := ht
  refine ⟨a, ?_⟩
  change (σ ^ (d * (2 * u + 1))) a = a + 1
  rw [pow_mul, pow_succ', RingAut.mul_apply, hmul, hstepK]

private abbrev twist (e : ℤ) : K ≃+* K := σ ^ e

private instance : MulSemiringAction (Multiplicative ℤ) K where
  smul e x := twist e.toAdd x
  one_smul x := by change (σ ^ (0 : ℤ)) x = x; rw [zpow_zero]; rfl
  mul_smul e f x := by
    change (σ ^ (e.toAdd + f.toAdd)) x = (σ ^ e.toAdd) ((σ ^ f.toAdd) x)
    rw [zpow_add, RingAut.mul_apply]
  smul_zero e := map_zero (twist e.toAdd)
  smul_one e := map_one (twist e.toAdd)
  smul_add e := map_add (twist e.toAdd)
  smul_mul e := map_mul (twist e.toAdd)

private abbrev R := SkewMonoidAlgebra K (Multiplicative ℤ)

private abbrev mon (e : ℤ) (c : K) : R := SkewMonoidAlgebra.single (Multiplicative.ofAdd e) c

private abbrev cf (f : R) (e : ℤ) : K := f.coeff (Multiplicative.ofAdd e)

private abbrev T : R := mon 1 1

private theorem T_pow (n : ℕ) : T ^ n = mon (n : ℤ) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, SkewMonoidAlgebra.single_mul_single, smul_one, mul_one]
    rfl

private theorem cf_mon_mul (a : R) (e : ℤ) (c : K) (j : ℤ) :
    cf (mon e c * a) j = c * twist e (cf a (j - e)) := by
  change (SkewMonoidAlgebra.single (Multiplicative.ofAdd e) c * a).coeff
    (Multiplicative.ofAdd j) = _
  rw [SkewMonoidAlgebra.coeff_single_mul]
  congr 2
  change a.coeff (Multiplicative.ofAdd (-e + j)) = a.coeff (Multiplicative.ofAdd (j - e))
  rw [show -e + j = j - e by omega]

private theorem cf_mul_mon (a : R) (e : ℤ) (c : K) (j : ℤ) :
    cf (a * mon e c) j = cf a (j - e) * twist (j - e) c :=
  SkewMonoidAlgebra.coeff_mul_single _ _ _ _

private def supp (a : R) : Finset ℤ := a.support.map Multiplicative.toAdd.toEmbedding

private theorem mem_supp {a : R} {e : ℤ} : e ∈ supp a ↔ cf a e ≠ 0 := by
  simp [supp, SkewMonoidAlgebra.mem_support_iff]

private theorem supp_nonempty {a : R} (ha : a ≠ 0) : (supp a).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  apply ha
  apply SkewMonoidAlgebra.ext
  intro j
  change cf a j.toAdd = 0
  by_contra hn
  simpa [he] using mem_supp.mpr hn

private def hi (a : R) (ha : a ≠ 0) : ℤ := (supp a).max' (supp_nonempty ha)

private def lo (a : R) (ha : a ≠ 0) : ℤ := (supp a).min' (supp_nonempty ha)

private theorem hi_mem {a : R} (ha : a ≠ 0) : hi a ha ∈ supp a := Finset.max'_mem _ _

private theorem lo_mem {a : R} (ha : a ≠ 0) : lo a ha ∈ supp a := Finset.min'_mem _ _

private theorem le_hi {a : R} (ha : a ≠ 0) {e : ℤ} (he : e ∈ supp a) : e ≤ hi a ha :=
  Finset.le_max' _ _ he

private theorem lo_le {a : R} (ha : a ≠ 0) {e : ℤ} (he : e ∈ supp a) : lo a ha ≤ e :=
  Finset.min'_le _ _ he

private def width (a : R) (ha : a ≠ 0) : ℕ := (hi a ha - lo a ha).toNat

private theorem width_int (a : R) (ha : a ≠ 0) : (width a ha : ℤ) = hi a ha - lo a ha :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (lo_le ha (hi_mem ha)))

private def side (right : Bool) (a b : R) : R := if right then b * a else a * b

private theorem pick_monomial (right : Bool) (S : Subfield K)
    (stable : ∀ (e : ℤ) (x : K), x ∈ S → twist e x ∈ S)
    (b : R) (hb : b ≠ 0) (hbS : ∀ e, cf b e ∈ S)
    (h e : ℤ) (c : K) (hc : c ∈ S) (he : e + hi b hb = h) :
    ∃ z : K, cf (side right (mon e z) b) h = c ∧
      (∀ j, cf (side right (mon e z) b) j ∈ S) ∧
      ∀ j ∈ supp (side right (mon e z) b), lo b hb + e ≤ j ∧ j ≤ h := by
  have hindex : h - e = hi b hb := by omega
  have hlead : cf b (hi b hb) ≠ 0 := mem_supp.mp (hi_mem hb)
  cases right
  · let z := c / twist e (cf b (hi b hb))
    have hz : z ∈ S := S.div_mem hc (stable e _ (hbS _))
    refine ⟨z, ?_, ?_, ?_⟩
    · change cf (mon e z * b) h = c
      rw [cf_mon_mul, hindex, div_mul_cancel₀ _ ((_root_.map_ne_zero (twist e)).2 hlead)]
    · intro j
      change cf (mon e z * b) j ∈ S
      rw [cf_mon_mul]
      exact S.mul_mem hz (stable e _ (hbS _))
    · intro j hj
      have hjs := mem_supp.mp hj
      change cf (mon e z * b) j ≠ 0 at hjs
      rw [cf_mon_mul] at hjs
      have hmem : j - e ∈ supp b := mem_supp.mpr (fun hn => hjs (by rw [hn, map_zero, mul_zero]))
      have := lo_le hb hmem
      have := le_hi hb hmem
      omega
  · let z := twist (-hi b hb) (c / cf b (hi b hb))
    have hz : z ∈ S := stable _ _ (S.div_mem hc (hbS _))
    refine ⟨z, ?_, ?_, ?_⟩
    · change cf (b * mon e z) h = c
      rw [cf_mul_mon, hindex]
      have hcancel := RingAut.mul_apply (twist (hi b hb)) (twist (-hi b hb))
      have hid : twist (hi b hb) * twist (-hi b hb) = 1 := by
        change σ ^ hi b hb * σ ^ (-hi b hb) = 1
        rw [← zpow_add, add_neg_cancel, zpow_zero]
      have hc' : twist (hi b hb) z = c / cf b (hi b hb) := by
        dsimp only [z]
        rw [← hcancel, hid]
        rfl
      rw [hc', mul_comm, div_mul_cancel₀ _ hlead]
    · intro j
      change cf (b * mon e z) j ∈ S
      rw [cf_mul_mon]
      exact S.mul_mem (hbS _) (stable _ _ hz)
    · intro j hj
      have hjs := mem_supp.mp hj
      change cf (b * mon e z) j ≠ 0 at hjs
      rw [cf_mul_mon] at hjs
      have hmem : j - e ∈ supp b := mem_supp.mpr (fun hn => hjs (by rw [hn, zero_mul]))
      have := lo_le hb hmem
      have := le_hi hb hmem
      omega

private theorem divide_bound (right : Bool) (S : Subfield K)
    (stable : ∀ (e : ℤ) (x : K), x ∈ S → twist e x ∈ S)
    (b : R) (hb : b ≠ 0) (hbS : ∀ e, cf b e ∈ S) (L : ℤ)
    (n : ℕ) (a : R) (haS : ∀ e, cf a e ∈ S)
    (hab : ∀ j ∈ supp a, L ≤ j ∧ j < L + n) :
    ∃ q r : R, a = side right q b + r ∧ (∀ j, cf r j ∈ S) ∧
      ∀ j ∈ supp r, L ≤ j ∧ j < L + (width b hb : ℤ) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hgood : ∀ j ∈ supp a, L ≤ j ∧ j < L + (width b hb : ℤ)
    · exact ⟨0, a, by cases right <;> simp [side], haS, hgood⟩
    · have ha : a ≠ 0 := by
        intro hz
        subst a
        apply hgood
        intro j hj
        exact (mem_supp.mp hj rfl).elim
      let h := hi a ha
      have hlo : L ≤ h := (hab _ (hi_mem ha)).1
      have hhi : h < L + n := (hab _ (hi_mem ha)).2
      have hw : L + (width b hb : ℤ) ≤ h := by
        by_contra hn
        exact hgood (fun j hj => ⟨(hab _ hj).1, lt_of_le_of_lt (le_hi ha hj) (lt_of_not_ge hn)⟩)
      let e := h - hi b hb
      obtain ⟨z, hz, hzS, hzb⟩ := pick_monomial right S stable b hb hbS h e (cf a h) (haS h) (by dsimp [e]; omega)
      let v := side right (mon e z) b
      have hlim : ∀ j ∈ supp v, L ≤ j ∧ j ≤ h := by
        intro j hj
        have hzb' := hzb _ hj
        have hw' := width_int b hb
        dsimp [e] at hzb'
        omega
      have ha' (j : ℤ) : cf (a - v) j = cf a j - cf v j := by
        simp only [cf, SkewMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      let m := (h - L).toNat
      have hm : (m : ℤ) = h - L := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
      have hstep : ∀ j ∈ supp (a - v), L ≤ j ∧ j < L + m := by
        intro j hj
        have hj' := mem_supp.mp hj
        rw [ha'] at hj'
        have hne : j ≠ h := fun heq => hj' (by subst j; rw [show cf v h = cf a h from hz, sub_self])
        have hdis : j ∈ supp a ∨ j ∈ supp v := by
          by_contra hn
          push Not at hn
          exact hj' (by rw [show cf a j = 0 from not_ne_iff.mp (mem_supp.not.mp hn.1),
            show cf v j = 0 from not_ne_iff.mp (mem_supp.not.mp hn.2), sub_zero])
        rcases hdis with hj | hj
        · have := (hab _ hj).1
          have : j ≤ h := le_hi ha hj
          omega
        · have := hlim _ hj
          omega
      obtain ⟨q, r, hq, hrS, hr⟩ := ih m (by omega) (a - v)
        (fun j => by rw [ha']; exact S.sub_mem (haS _) (hzS _)) hstep
      refine ⟨mon e z + q, r, ?_, hrS, hr⟩
      calc
        a = v + (a - v) := by abel
        _ = side right (mon e z + q) b + r := by
          rw [hq]; cases right <;> simp [v, side, add_mul, mul_add, add_assoc]

private theorem divides_small (right : Bool) (a b : R) (hb : b ≠ 0) :
    ∃ q r : R, a = side right q b + r ∧ ∀ hr : r ≠ 0, width r hr < width b hb := by
  by_cases ha : a = 0
  · subst a
    exact ⟨0, 0, by cases right <;> simp [side], fun hr => (hr rfl).elim⟩
  let L := lo a ha
  let n := width a ha + 1
  have hab (j : ℤ) (hj : j ∈ supp a) : L ≤ j ∧ j < L + n := by
    have := width_int a ha
    have := le_hi ha hj
    have := lo_le ha hj
    dsimp [L, n]
    omega
  obtain ⟨q, r, hq, _, hr⟩ := divide_bound right ⊤ (by simp) b hb (by simp) L n a (by simp) hab
  refine ⟨q, r, hq, fun hn => ?_⟩
  have hhi := (hr _ (hi_mem hn)).2
  have hlo := (hr _ (lo_mem hn)).1
  have := width_int r hn
  omega

private theorem princ_left (I : Ideal R) : I.IsPrincipal := by
  classical
  by_cases hI : I = ⊥
  · subst I
    exact ⟨⟨0, by simp⟩⟩
  obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let P (n : ℕ) := ∃ x ∈ I, ∃ hx : x ≠ 0, width x hx = n
  have hex : ∃ n, P n := ⟨_, a, haI, ha, rfl⟩
  obtain ⟨b, hbI, hb, hw⟩ := Nat.find_spec hex
  refine ⟨⟨b, le_antisymm ?_ (Submodule.span_le.2 (Set.singleton_subset_iff.2 hbI))⟩⟩
  intro y hy
  obtain ⟨q, r, hq, hr⟩ := divides_small false y b hb
  change y = q * b + r at hq
  have hrI : r ∈ I := by
    rw [show r = y - q * b by rw [hq, add_sub_cancel_left]]
    exact I.sub_mem hy (I.mul_mem_left _ hbI)
  have hz : r = 0 := by
    by_contra hn
    exact (not_le_of_gt (hr hn)) (hw ▸ Nat.find_min' hex ⟨r, hrI, hn, rfl⟩)
  rw [hq, hz, add_zero]
  exact Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_singleton b))

private theorem princ_right (I : Ideal Rᵐᵒᵖ) : I.IsPrincipal := by
  classical
  by_cases hI : I = ⊥
  · subst I
    exact ⟨⟨0, by simp⟩⟩
  obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let P (n : ℕ) := ∃ x : R, MulOpposite.op x ∈ I ∧ ∃ hx : x ≠ 0, width x hx = n
  have hex : ∃ n, P n := ⟨_, a.unop, haI, by simpa using ha, rfl⟩
  obtain ⟨b, hbI, hb, hw⟩ := Nat.find_spec hex
  refine ⟨⟨MulOpposite.op b, le_antisymm ?_ (Submodule.span_le.2 (Set.singleton_subset_iff.2 hbI))⟩⟩
  intro y hy
  obtain ⟨q, r, hq, hr⟩ := divides_small true y.unop b hb
  change y.unop = b * q + r at hq
  have hq' : y = MulOpposite.op q * MulOpposite.op b + MulOpposite.op r := by
    simpa using congrArg MulOpposite.op hq
  have hrI : MulOpposite.op r ∈ I := by
    rw [show MulOpposite.op r = y - MulOpposite.op q * MulOpposite.op b by rw [hq', add_sub_cancel_left]]
    exact I.sub_mem hy (I.mul_mem_left _ hbI)
  have hz : r = 0 := by
    by_contra hn
    exact (not_le_of_gt (hr hn)) (hw ▸ Nat.find_min' hex ⟨r, hrI, hn, rfl⟩)
  rw [hq', hz, MulOpposite.op_zero, add_zero]
  exact Submodule.smul_mem _ (MulOpposite.op q) (Submodule.subset_span (Set.mem_singleton _))

private instance : IsPrincipalIdealRing R := ⟨princ_left⟩

private instance : IsPrincipalIdealRing Rᵐᵒᵖ := ⟨princ_right⟩

private theorem cf_mul (a b : R) (j : ℤ) :
    cf (a * b) j = ∑ i ∈ supp a, cf a i * twist i (cf b (j - i)) := by
  change (a * b).coeff (Multiplicative.ofAdd j) = _
  rw [SkewMonoidAlgebra.coeff_mul_left, SkewMonoidAlgebra.sum_def', supp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  change cf a i.toAdd * twist i.toAdd (cf b (-i.toAdd + j)) =
    cf a i.toAdd * twist i.toAdd (cf b (j - i.toAdd))
  rw [show -i.toAdd + j = j - i.toAdd by omega]

private theorem cf_mul_edge (a b : R) (ea eb sign : ℤ) (hs : sign ≠ 0)
    (ha : ea ∈ supp a) (hb : eb ∈ supp b)
    (haB : ∀ i ∈ supp a, sign * i ≤ sign * ea)
    (hbB : ∀ i ∈ supp b, sign * i ≤ sign * eb) :
    ea + eb ∈ supp (a * b) ∧ ∀ k ∈ supp (a * b), sign * k ≤ sign * (ea + eb) := by
  constructor
  · apply mem_supp.mpr
    rw [cf_mul, Finset.sum_eq_single ea, add_sub_cancel_left]
    · exact mul_ne_zero (mem_supp.mp ha) ((_root_.map_ne_zero (twist ea)).2 (mem_supp.mp hb))
    · intro i hi hne
      have hlt : sign * i < sign * ea := lt_of_le_of_ne (haB i hi) (fun h => hne (mul_left_cancel₀ hs h))
      have hz : cf b (ea + eb - i) = 0 := by
        by_contra hn
        have := hbB _ (mem_supp.mpr hn)
        linarith only [this, hlt, mul_sub sign (ea + eb) i, mul_add sign ea eb]
      rw [hz, map_zero, mul_zero]
    · exact fun h => (h ha).elim
  · intro j hj
    by_contra hn
    apply (mem_supp.mp hj)
    rw [cf_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hlt := lt_of_not_ge hn
    have hle := haB i hi
    have hz : cf b (j - i) = 0 := by
      by_contra hne
      have := hbB _ (mem_supp.mpr hne)
      linarith only [this, hle, hlt, mul_sub sign j i, mul_add sign ea eb]
    rw [hz, map_zero, mul_zero]

private theorem mul_edges (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ hm : a * b ≠ 0, hi (a * b) hm = hi a ha + hi b hb ∧ lo (a * b) hm = lo a ha + lo b hb := by
  have hp := cf_mul_edge a b _ _ 1 (by decide) (hi_mem ha) (hi_mem hb)
    (by simpa only [one_mul] using fun i => le_hi ha (e := i))
    (by simpa only [one_mul] using fun i => le_hi hb (e := i))
  have hm := cf_mul_edge a b _ _ (-1) (by decide) (lo_mem ha) (lo_mem hb)
    (by simpa only [neg_mul, one_mul, neg_le_neg_iff] using fun i => lo_le ha (e := i))
    (by simpa only [neg_mul, one_mul, neg_le_neg_iff] using fun i => lo_le hb (e := i))
  have hn : a * b ≠ 0 := fun h => mem_supp.mp hp.1 (by simp [h, cf])
  refine ⟨hn, le_antisymm ?_ (le_hi hn hp.1), le_antisymm (lo_le hn hm.1) ?_⟩
  · simpa only [one_mul] using hp.2 _ (hi_mem hn)
  · simpa only [neg_mul, one_mul, neg_le_neg_iff] using hm.2 _ (lo_mem hn)

private instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_contra! hab
    exact (mul_edges a b hab.1 hab.2).choose h

private def stage (n : ℕ) : Subfield K := (level n).comap coeffField.subtype

private theorem mem_stage {n : ℕ} {a : K} : a ∈ stage n ↔ (σ ^ (2 ^ n : ℕ)) a = a := by
  rw [frob_pow]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem stage_mono {n m : ℕ} (h : n ≤ m) : stage n ≤ stage m :=
  fun _ ha => level_mono h ha

private theorem stage_stable (n : ℕ) (e : ℤ) (x : K) (hx : x ∈ stage n) : twist e x ∈ stage n := by
  rw [mem_stage] at hx ⊢
  have heq : σ ^ (2 ^ n : ℕ) * twist e = twist e * σ ^ (2 ^ n : ℕ) := by
    change σ ^ (2 ^ n : ℕ) * σ ^ e = σ ^ e * σ ^ (2 ^ n : ℕ)
    rw [← zpow_natCast, ← zpow_add, add_comm, zpow_add, zpow_natCast]
  rw [← RingAut.mul_apply, heq, RingAut.mul_apply, hx]

private instance (n : ℕ) : Finite (stage n) := by
  let P : Closure[X] := X ^ (2 ^ (2 ^ n : ℕ)) - X
  have hd : 1 < (2 : ℕ) ^ (2 ^ n : ℕ) := one_lt_pow₀ (by decide) (by positivity)
  have hP : P ≠ 0 := by
    have hdeg : P.natDegree = 2 ^ (2 ^ n : ℕ) := by
      dsimp [P]
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
      simpa only [natDegree_X, natDegree_X_pow] using hd
    intro he
    rw [he, natDegree_zero] at hdeg
    omega
  let _ : Finite {x : Closure | IsRoot P x} := (finite_setOfPred_isRoot hP).to_subtype
  let f (x : stage n) : {x : Closure | IsRoot P x} := ⟨(x.val : Closure), by
    have hx : iterateFrobenius Closure 2 (2 ^ n) (x.val : Closure) = x.val := x.property
    simpa [P, IsRoot.def, iterateFrobenius_def, sub_eq_zero] using hx⟩
  apply Finite.of_injective f
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun x : {x : Closure | IsRoot P x} => x.val) h))

private theorem coeffs_in_stage (a : R) : ∃ n : ℕ, ∀ e, cf a e ∈ stage n := by
  have hs : ∀ s : Finset ℤ, ∃ n : ℕ, ∀ e ∈ s, cf a e ∈ stage n := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert e s he ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := frob_period (cf a e)
      refine ⟨max n m, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact stage_mono (le_max_right n m) (mem_stage.mpr hm)
      · exact stage_mono (le_max_left n m) (hn _ hi)
  obtain ⟨n, hn⟩ := hs (supp a)
  refine ⟨n, fun e => ?_⟩
  by_cases he : cf a e = 0
  · rw [he]; exact (stage n).zero_mem
  · exact hn _ (mem_supp.mpr he)

private theorem cf_mon (j e : ℤ) (c : K) : cf (mon e c) j = if j = e then c else 0 := by
  classical
  by_cases h : j = e <;> simp [cf, mon, h]

private theorem shift_mul (i j : ℤ) : mon i 1 * mon j 1 = mon (i + j) 1 := by
  rw [show mon i 1 * mon j 1 = SkewMonoidAlgebra.single (Multiplicative.ofAdd i) (1 : K) *
    SkewMonoidAlgebra.single (Multiplicative.ofAdd j) 1 from rfl, SkewMonoidAlgebra.single_mul_single,
    smul_one, mul_one]
  rfl

private theorem mon_zero_one : mon 0 1 = (1 : R) := rfl

private theorem divides_period (right : Bool) (b : R) (hb : b ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : R, T ^ n - 1 = side right q b := by
  classical
  obtain ⟨k, hk⟩ := coeffs_in_stage b
  have hrem (j : ℕ) : ∃ q r : R, T ^ j = side right q b + r ∧
      (∀ i, cf r i ∈ stage k) ∧ ∀ i ∈ supp r, 0 ≤ i ∧ i < (width b hb : ℤ) := by
    have haS (i : ℤ) : cf (T ^ j) i ∈ stage k := by
      rw [T_pow, cf_mon]; split <;> simp
    have hab (i : ℤ) (hi : i ∈ supp (T ^ j)) : 0 ≤ i ∧ i < 0 + (j + 1 : ℕ) := by
      have h := mem_supp.mp hi
      rw [T_pow, cf_mon] at h
      split at h
      · omega
      · exact (h rfl).elim
    simpa only [zero_add] using divide_bound right (stage k) (stage_stable k) b hb hk 0
      (j + 1) (T ^ j) haS (by simpa only [Nat.cast_add, Nat.cast_one, zero_add] using hab)
  choose q r hqr hrS hrB using hrem
  let ι := ↥(Finset.Ico (0 : ℤ) (width b hb : ℤ))
  let code (j : ℕ) (i : ι) : stage k := ⟨cf (r j) i.val, hrS j i.val⟩
  obtain ⟨i, j, hne, hcode⟩ : ∃ i j : ℕ, i < j ∧ code i = code j := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite code
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hlt, h⟩
    · exact ⟨j, i, hlt, h.symm⟩
  have hre : r i = r j := by
    apply SkewMonoidAlgebra.ext
    intro e
    change cf (r i) e.toAdd = cf (r j) e.toAdd
    by_cases he : e.toAdd ∈ Finset.Ico (0 : ℤ) (width b hb : ℤ)
    · exact congrArg (fun f : ι → stage k => (f ⟨e.toAdd, he⟩).val) hcode
    · have hzero (l : ℕ) : cf (r l) e.toAdd = 0 := by
        by_contra hn
        exact he (Finset.mem_Ico.mpr (hrB l _ (mem_supp.mpr hn)))
      rw [hzero i, hzero j]
  have hdiff : T ^ j - T ^ i = side right (q j - q i) b := by
    rw [hqr j, hqr i, hre]
    cases right <;> simp only [side, Bool.false_eq_true, if_false, if_true, sub_mul, mul_sub] <;> abel
  let u := mon (-(i : ℤ)) 1
  have hul : u * T ^ i = 1 := by rw [T_pow, shift_mul, neg_add_cancel, mon_zero_one]
  have hur : T ^ i * u = 1 := by rw [T_pow, shift_mul, add_neg_cancel, mon_zero_one]
  refine ⟨j - i, by omega, ?_⟩
  have hj : i + (j - i) = j := by omega
  cases right
  · refine ⟨u * (q j - q i), ?_⟩
    calc
      T ^ (j - i) - 1 = u * (T ^ j - T ^ i) := by
        conv_rhs => rw [← hj]
        rw [pow_add, mul_sub, ← mul_assoc, hul, one_mul]
      _ = _ := by rw [hdiff]; simp [side, mul_assoc]
  · refine ⟨(q j - q i) * u, ?_⟩
    calc
      T ^ (j - i) - 1 = (T ^ j - T ^ i) * u := by
        conv_rhs => rw [show j = (j - i) + i by omega]
        rw [pow_add, sub_mul, mul_assoc, hur, mul_one]
      _ = _ := by rw [hdiff]; simp [side, mul_assoc]

private theorem mon_mul (i j : ℤ) (a b : K) : mon i a * mon j b = mon (i + j) (a * twist i b) :=
  SkewMonoidAlgebra.single_mul_single

private theorem twist_nat (n : ℕ) : twist (n : ℤ) = σ ^ n := by
  change σ ^ (n : ℤ) = σ ^ n
  exact zpow_natCast _ _

private theorem commute_T (a : R) : ∃ k : ℕ, ∀ n : ℕ, Commute (T ^ (2 ^ k * n)) a := by
  obtain ⟨k, hk⟩ := coeffs_in_stage a
  refine ⟨k, fun n => ?_⟩
  have hcomm : Commute (T ^ (2 ^ k : ℕ)) a := by
    show T ^ (2 ^ k : ℕ) * a = a * T ^ (2 ^ k : ℕ)
    rw [T_pow]
    apply SkewMonoidAlgebra.ext
    intro j
    change cf (mon _ 1 * a) j.toAdd = cf (a * mon _ 1) j.toAdd
    rw [cf_mon_mul, cf_mul_mon, one_mul, map_one, mul_one, twist_nat]
    exact mem_stage.mp (hk _)
  exact pow_mul T _ _ ▸ hcomm.pow_left n

section Modules

variable {M : Type} [AddCommGroup M] [Module R M]

private def HasPeriod (x : M) : Prop := ∃ n : ℕ, 0 < n ∧ T ^ n • x = x

private theorem fix_multiple {n m : ℕ} {x : M} (h : T ^ n • x = x) (hd : n ∣ m) :
    T ^ m • x = x := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  induction k with
  | zero => rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ, mul_smul, h, ih]

private theorem period_smul {x : M} (hx : HasPeriod x) (a : R) : HasPeriod (a • x) := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨k, hk⟩ := commute_T a
  refine ⟨2 ^ k * n, by positivity, ?_⟩
  rw [← mul_smul, (hk n).eq, mul_smul, fix_multiple hx (dvd_mul_left _ _)]

private theorem periodic_of_annihilated {b : R} (hb : b ≠ 0) {x : M} (hx : b • x = 0) :
    HasPeriod x := by
  obtain ⟨n, hn, q, hq⟩ := divides_period false b hb
  refine ⟨n, hn, sub_eq_zero.mp ?_⟩
  calc
    T ^ n • x - x = (T ^ n - 1) • x := by rw [sub_smul, one_smul]
    _ = 0 := by rw [hq]; change (q * b) • x = 0; rw [mul_smul, hx, smul_zero]

private theorem periodic_divisible {b : R} (hb : b ≠ 0) {x : M} (hx : HasPeriod x) :
    ∃ y : M, b • y = x := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, q, hq⟩ := divides_period true b hb
  change T ^ n - 1 = b * q at hq
  obtain ⟨r, hr⟩ := dvd_pow_sub_one_of_dvd (r := T) (dvd_mul_right n m)
  have hx' := fix_multiple hx (dvd_mul_left m n)
  obtain ⟨c, hc⟩ := exists_frob_translate (n * m) (by positivity)
  have heq : T ^ (n * m) * mon 0 c = mon 0 (c + 1) * T ^ (n * m) := by
    rw [T_pow, mon_mul, mon_mul, add_zero, zero_add, one_mul, map_one, mul_one, twist_nat, hc]
  refine ⟨(q * r) • (mon 0 c • x), ?_⟩
  rw [← mul_smul, ← mul_assoc, ← hq, ← hr, ← mul_smul, sub_mul, one_mul, heq,
    sub_smul, mul_smul, hx']
  change (SkewMonoidAlgebra.single _ (c + 1)) • x - mon 0 c • x = x
  rw [SkewMonoidAlgebra.single_add, add_smul]
  change mon 0 c • x + mon 0 1 • x - mon 0 c • x = x
  rw [mon_zero_one, one_smul, add_sub_cancel_left]

private theorem injective_of_periodic (hM : ∀ x : M, HasPeriod x) : Module.Injective R M := by
  apply Module.Baer.iff_injective.mp
  intro I f
  obtain ⟨⟨b, hb⟩⟩ := princ_left I
  have hbI : b ∈ I := hb ▸ Submodule.subset_span (Set.mem_singleton b)
  have hy : ∃ y : M, b • y = f ⟨b, hbI⟩ := by
    by_cases hz : b = 0
    · subst b
      exact ⟨0, (zero_smul R (0 : M)).trans (map_zero f).symm⟩
    · exact periodic_divisible hz (hM _)
  obtain ⟨y, hy⟩ := hy
  refine ⟨LinearMap.toSpanSingleton R M y, fun a ha => ?_⟩
  have ha' : a ∈ Submodule.span R ({b} : Set R) := hb ▸ ha
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp ha'
  change (s * b) • y = f (s • (⟨b, hbI⟩ : I))
  rw [map_smul, mul_smul, hy]

private theorem injective_of_indecomp_periodic (hM : OMA.S_mo_347836.IsIndecomposable R M)
    {x : M} (hx : HasPeriod x) (hx0 : x ≠ 0) : Module.Injective R M := by
  let N := Submodule.span R ({x} : Set M)
  have hN (y : N) : HasPeriod y := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
    obtain ⟨n, hn, hfix⟩ := period_smul hx a
    exact ⟨n, hn, Subtype.ext (by change T ^ n • y.val = y.val; rw [← ha]; exact hfix)⟩
  have inj := injective_of_periodic hN
  obtain ⟨f, hf⟩ := inj.out N.subtype N.injective_subtype LinearMap.id
  have hc := LinearMap.isCompl_of_proj (f := f) hf
  have hNbot : N ≠ ⊥ := by
    intro hz
    have : x ∈ N := Submodule.subset_span (Set.mem_singleton x)
    exact hx0 (by simpa [hz] using this)
  have hker := (hM.2 N f.ker hc).resolve_left hNbot
  have htop : N = ⊤ := by simpa only [hker, sup_bot_eq] using hc.sup_eq_top
  apply injective_of_periodic
  intro y
  obtain ⟨n, hn, hy⟩ := hN ⟨y, by rw [htop]; trivial⟩
  exact ⟨n, hn, congrArg (fun z : N => z.val) hy⟩

private theorem shift_relation {n : ℕ} (v : Fin n → M) (a : Fin n → R)
    (hv : Submodule.span R (Set.range v) = ⊤) (ha : ∑ j, a j • v j = 0)
    (p i : Fin n) (hne : i ≠ p) (q : R) :
    ∃ (w : Fin n → M) (g : Fin n → R), Submodule.span R (Set.range w) = ⊤ ∧
      (∑ j, g j • w j) = 0 ∧ g i = a i - a p * q := by
  classical
  let w (j : Fin n) := v j + if j = p then q • v i else 0
  let g (j : Fin n) := a j - if j = i then a p * q else 0
  refine ⟨w, g, ?_, ?_, by simp [g]⟩
  · apply le_antisymm le_top
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro - ⟨j, rfl⟩
    have hw (k : Fin n) : w k ∈ Submodule.span R (Set.range w) :=
      Submodule.subset_span (Set.mem_range_self k)
    by_cases hj : j = p
    · subst j
      have h := (Submodule.span R (Set.range w)).sub_mem (hw p)
        ((Submodule.span R (Set.range w)).smul_mem q (hw i))
      simpa [w, hne] using h
    · simpa [w, hj] using hw j
  · have h (j : Fin n) : g j • w j = a j • v j +
        (if j = p then (a p * q) • v i else 0) - (if j = i then (a p * q) • v i else 0) := by
      by_cases hjp : j = p
      · subst j; simp [w, g, hne.symm, smul_add, mul_smul]
      · by_cases hji : j = i
        · subst j; simp [w, g, hne, sub_smul]
        · simp [w, g, hjp, hji]
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, add_sub_cancel_right, ha]

private theorem drop_generator {n : ℕ} (v : Fin n → M) (p : Fin n)
    (hv : Submodule.span R (Set.range v) = ⊤)
    (hp : v p ∈ Submodule.span R (v '' ({p}ᶜ : Set (Fin n)))) :
    ∃ m < n, ∃ w : Fin m → M, Submodule.span R (Set.range w) = ⊤ := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    refine ⟨n, Nat.lt_succ_self n, v ∘ p.succAbove, ?_⟩
    rw [Set.range_comp, Fin.range_succAbove]
    apply le_antisymm le_top
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro - ⟨j, rfl⟩
    by_cases hj : j = p
    · subst j; exact hp
    · exact Submodule.subset_span ⟨j, by simpa using hj, rfl⟩

private theorem free_of_torsionfree (hfin : Module.Finite R M)
    (hM : ∀ (b : R) (x : M), b ≠ 0 → b • x = 0 → x = 0) : Module.Free R M := by
  classical
  let G (n : ℕ) := ∃ v : Fin n → M, Submodule.span R (Set.range v) = ⊤
  have hG : ∃ n, G n := Module.Finite.exists_fin (R := R) (M := M)
  let n := Nat.find hG
  obtain ⟨v, hv⟩ : G n := Nat.find_spec hG
  by_cases hind : LinearIndependent R v
  · exact Module.Free.of_basis (Module.Basis.mk hind (ge_of_eq hv))
  exfalso
  let P (d : ℕ) := ∃ (w : Fin n → M) (a : Fin n → R) (p : Fin n),
    Submodule.span R (Set.range w) = ⊤ ∧ (∑ j, a j • w j) = 0 ∧ ∃ hp : a p ≠ 0, width (a p) hp = d
  obtain ⟨a, ha, p, hp⟩ := Fintype.not_linearIndependent_iff.mp hind
  have hP : ∃ d, P d := ⟨_, v, a, p, hv, ha, hp, rfl⟩
  obtain ⟨w, b, j, hw, hrel, hj, hjw⟩ := Nat.find_spec hP
  have hdiv (i : Fin n) (hi : i ≠ j) : ∃ q : R, b i = b j * q := by
    obtain ⟨q, r, hq, hr⟩ := divides_small true (b i) (b j) hj
    change b i = b j * q + r at hq
    have hz : r = 0 := by
      by_contra hn
      obtain ⟨u, g, hu, hg, hgi⟩ := shift_relation w b hw hrel j i hi q
      have heq : g i = r := by rw [hgi, hq, add_sub_cancel_left]
      have hgi' : g i ≠ 0 := heq ▸ hn
      have hbound := Nat.find_min' hP ⟨u, g, i, hu, hg, hgi', rfl⟩
      have hw' : width (g i) hgi' = width r hn := by simp only [heq]
      rw [hw', ← hjw] at hbound
      exact (not_le_of_gt (hr hn)) hbound
    exact ⟨q, by simpa [hz] using hq⟩
  choose q hq using hdiv
  let s := Finset.univ.erase j
  let f (i : Fin n) := if hi : i ≠ j then q i hi else 0
  have hf (i : Fin n) (hi : i ∈ s) : b j * f i = b i := by
    have hne := (Finset.mem_erase.mp hi).1
    simp only [f, dif_pos hne, ← hq i hne]
  let z := ∑ i ∈ s, f i • w i
  have hz : b j • (w j + z) = 0 := by
    rw [smul_add, add_comm]
    dsimp only [z]
    rw [Finset.smul_sum]
    simp_rw [← mul_smul]
    rw [Finset.sum_congr rfl (fun i hi => congrArg (fun r : R => r • w i) (hf i hi))]
    simpa only [s, Finset.sum_erase_add _ _ (Finset.mem_univ j)] using hrel
  have hz' := hM (b j) (w j + z) hj hz
  have hmem : w j ∈ Submodule.span R (w '' ({j}ᶜ : Set (Fin n))) := by
    have hsum : z ∈ Submodule.span R (w '' ({j}ᶜ : Set (Fin n))) := by
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simpa using (Finset.mem_erase.mp hi).1, rfl⟩)
    rw [show w j = -z by exact eq_neg_of_add_eq_zero_left hz']
    exact Submodule.neg_mem _ hsum
  obtain ⟨m, hm, u, hu⟩ := drop_generator w j hw hmem
  exact (not_le_of_gt hm) (Nat.find_min' hG ⟨u, hu⟩)

end Modules

open CategoryTheory

private theorem ext_free : OMA.S_mo_347836.ExtFree R := by
  intro M hfin hindecomp i hi
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  by_cases h : ∃ x : M, x ≠ 0 ∧ HasPeriod x
  · obtain ⟨x, hx, hper⟩ := h
    have hI : Injective M := (Module.injective_iff_injective_object R M).mp
      (injective_of_indecomp_periodic hindecomp hper hx)
    exact Abelian.Ext.subsingleton_of_injective M M i
  · let hF : Module.Free R M := free_of_torsionfree hfin fun b x hb hx => by
      by_contra hx0
      exact h ⟨x, hx0, periodic_of_annihilated hb hx⟩
    have hP : Projective M := M.projective_of_free (Module.Free.chooseBasis R M)
    exact Abelian.Ext.subsingleton_of_projective M M i

private def geom (p : ℕ) : R := ∑ i ∈ Finset.range p, T ^ i

private theorem cf_geom (p i : ℕ) (hi : i < p) : cf (geom p) (i : ℤ) = 1 := by
  let f : R →+ K := (Finsupp.applyAddHom (Multiplicative.ofAdd (i : ℤ))).comp
    SkewMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  change f (∑ j ∈ Finset.range p, T ^ j) = 1
  rw [map_sum]
  change (∑ j ∈ Finset.range p, cf (T ^ j) (i : ℤ)) = 1
  simp_rw [T_pow, cf_mon, Int.natCast_inj]
  simp [Finset.mem_range.mpr hi]

private theorem geom_span_proper (p : ℕ) (hp : 1 < p) : Ideal.span ({geom p} : Set R) ≠ ⊤ := by
  intro he
  have hmem : (1 : R) ∈ (Ideal.span ({geom p} : Set R) : Submodule R R) := by
    rw [he]; trivial
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  change a * geom p = 1 at ha
  have h1 : (1 : ℤ) ∈ supp (geom p) := mem_supp.mpr (by rw [← Int.natCast_one, cf_geom p 1 hp]; exact one_ne_zero)
  have h0 : (0 : ℤ) ∈ supp (geom p) := mem_supp.mpr (by rw [← Int.natCast_zero, cf_geom p 0 (by omega)]; exact one_ne_zero)
  have hg : geom p ≠ 0 := fun h => mem_supp.mp h1 (by simp [h, cf])
  have ha0 : a ≠ 0 := fun h => one_ne_zero (show (1 : R) = 0 by rw [← ha, h, zero_mul])
  obtain ⟨hn, hu, hl⟩ := mul_edges a (geom p) ha0 hg
  have hzero (i : ℤ) (hi : i ∈ supp (a * geom p)) : i = 0 := by
    have hh := mem_supp.mp hi
    rw [ha, ← mon_zero_one, cf_mon] at hh
    split at hh <;> first | assumption | exact (hh rfl).elim
  have hu0 := hzero _ (hi_mem hn)
  have hl0 := hzero _ (lo_mem hn)
  have hb := lo_le ha0 (hi_mem ha0)
  have hg1 := le_hi hg h1
  have hg0 := lo_le hg h0
  omega

private theorem odd_nsmul_eq {M : Type} [AddCommGroup M] [Module R M]
    (x : M) {p : ℕ} (hp : Odd p) : p • x = x := by
  have h2 : ((2 : ℕ) : R) = 0 := by
    change ((2 : ℕ) : SkewMonoidAlgebra K (Multiplicative ℤ)) = 0
    rw [SkewMonoidAlgebra.natCast_def, CharP.cast_eq_zero K 2, SkewMonoidAlgebra.single_zero]
  have hx2 : (2 : ℕ) • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R, h2]
    exact zero_smul R x
  obtain ⟨k, rfl⟩ := hp
  rw [add_nsmul, mul_nsmul, hx2, nsmul_zero, zero_add, one_nsmul]

private theorem geom_smul_eq_of_fixed {M : Type} [AddCommGroup M] [Module R M]
    {x : M} (h : T • x = x) (p : ℕ) : geom p • x = p • x := by
  have hfix (n : ℕ) : T ^ n • x = x := fix_multiple (by simpa only [pow_one] using h) (one_dvd n)
  simp [geom, Finset.sum_smul, hfix]

private theorem fixed_smul_of_commute {M : Type} [AddCommGroup M] [Module R M]
    {x : M} {a r : R} (h : r • x = x) (hc : Commute r a) : r • (a • x) = a • x := by
  rw [← mul_smul, hc.eq, mul_smul, h]

private abbrev OddPrime := {p : ℕ // p.Prime ∧ p ≠ 2}

private instance : Infinite OddPrime := by
  apply Set.Infinite.to_subtype
  intro hf
  obtain ⟨l, hl⟩ := (hf : Set.Finite {p : ℕ | p.Prime ∧ p ≠ 2}).bddAbove
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (max (l + 1) 3)
  have hn : p ≠ 2 := by omega
  have hp' : p ≤ l := hl (show p ∈ {p : ℕ | p.Prime ∧ p ≠ 2} from ⟨hpr, hn⟩)
  omega

private theorem quotient_period (p : OddPrime) (I : Ideal R) (hI : I.IsMaximal)
    (hg : geom p.val ∈ I) : MulAction.period T (I.mkQ 1) = p.val := by
  let x := I.mkQ 1
  have hx0 : x ≠ 0 := fun hx => hI.ne_top (Ideal.eq_top_of_isUnit_mem I
    ((Submodule.Quotient.mk_eq_zero I).mp hx) isUnit_one)
  have hgeom : geom p.val • x = 0 := by
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero I).mpr (by simpa only [smul_eq_mul, mul_one] using hg)
  have hper : T ^ p.val • x = x := by
    apply sub_eq_zero.mp
    calc
      T ^ p.val • x - x = (T ^ p.val - 1) • x := by rw [sub_smul, one_smul]
      _ = 0 := by
        rw [← mul_geom_sum T p.val, ← show geom p.val = ∑ i ∈ Finset.range p.val, T ^ i from rfl]
        calc
          ((T - 1) * geom p.val) • x = (T - 1) • (geom p.val • x) :=
            mul_smul (T - 1) (geom p.val) x
          _ = 0 := by rw [hgeom, smul_zero]
  have hnf : T • x ≠ x := by
    intro hf
    apply hx0
    calc
      x = p.val • x := (odd_nsmul_eq x (p.property.1.odd_of_ne_two p.property.2)).symm
      _ = geom p.val • x := (geom_smul_eq_of_fixed hf p.val).symm
      _ = 0 := hgeom
  let _ : Fact p.val.Prime := ⟨p.property.1⟩
  exact Function.minimalPeriod_eq_prime (MulAction.isPeriodicPt_smul_iff.mpr hper) hnf

private theorem not_rep_finite : ¬ OMA.S_mo_347836.RepFinite R := by
  classical
  intro h
  obtain ⟨n, X, hX⟩ := h
  have hex (p : OddPrime) : ∃ I : Ideal R, I.IsMaximal ∧ geom p.val ∈ I := by
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ (geom_span_proper p.val p.property.1.one_lt)
    exact ⟨I, hI, hle (Submodule.subset_span (Set.mem_singleton _))⟩
  choose I hI hg using hex
  let Y (p : OddPrime) := ModuleCat.of R (R ⧸ (I p : Submodule R R))
  let x (p : OddPrime) : Y p := (I p).mkQ 1
  have hperiod (p : OddPrime) : MulAction.period T (x p) = p.val := quotient_period p (I p) (hI p) (hg p)
  have hY (p : OddPrime) : OMA.S_mo_347836.IsIndecomposable R (Y p) := by
    have : IsSimpleModule R (Y p) := (isSimpleModule_iff_isCoatom (m := I p)).mpr
      (Ideal.isMaximal_def.mp (hI p))
    refine ⟨IsSimpleModule.nontrivial R (Y p), fun A B hAB => ?_⟩
    rcases eq_bot_or_eq_top A with hA | hA
    · exact Or.inl hA
    · exact Or.inr (by simpa only [hA, top_inf_eq] using hAB.inf_eq_bot)
  choose f hf using fun p => hX (Y p) (by change Module.Finite R (R ⧸ (I p : Submodule R R)); infer_instance) (hY p)
  obtain ⟨p, q, hne, hcollision⟩ := Finite.exists_ne_map_eq_of_infinite f
  let e : Y p ≃ₗ[R] Y q := (hf p).some.trans (hcollision.symm ▸ (hf q).some).symm
  obtain ⟨a, ha⟩ := (I q).mkQ_surjective (e (x p))
  have hax : a • x q = e (x p) := by
    change a • (I q).mkQ 1 = _
    calc
      a • (I q).mkQ 1 = (I q).mkQ (a • (1 : R)) := ((I q).mkQ.map_smul a 1).symm
      _ = _ := by simpa only [smul_eq_mul, mul_one] using ha
  obtain ⟨k, hk⟩ := commute_T a
  have hqfix : T ^ q.val • x q = x q := by
    rw [← hperiod q]
    exact MulAction.pow_period_smul T (x q)
  have hfix : T ^ (2 ^ k * q.val) • x p = x p := by
    apply e.injective
    rw [map_smul, ← hax]
    exact fixed_smul_of_commute (fix_multiple hqfix (dvd_mul_left _ _)) (hk q.val)
  have hd := MulAction.pow_smul_eq_iff_period_dvd.mp hfix
  rw [hperiod p] at hd
  have hdp := p.property.1.dvd_mul.mp hd
  rcases hdp with hd | hd
  · exact p.property.2 ((Nat.prime_dvd_prime_iff_eq p.property.1 Nat.prime_two).mp (p.property.1.dvd_of_dvd_pow hd))
  · exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property.1 q.property.1).mp hd))

private theorem counterexample : ¬ (type_of% @OMA.S_mo_347836.main) := by
  intro h
  exact not_rep_finite (h R ext_free).2

end

end OMA.Mo347836

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347836.main) := OMA.Mo347836.counterexample

