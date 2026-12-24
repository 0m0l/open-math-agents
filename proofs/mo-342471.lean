import OMAStatements.S_mo_342471

/-!
Source: https://mathoverflow.net/questions/342471
Credit: @Cameron-Lyons (Codex)

We give a basis directly in a weighted hypersurface quotient. Reduction of
a monomial decreases its X₀ exponent and preserves its grade. In the other
direction degreeOf_mul_eq excludes any relation among the proposed basis
vectors. Estimate the resulting lattice count, identify its greatest
growth exponent, and use inclusion to prove both monotonicity assertions.
-/

namespace OMA.S_mo_342471
noncomputable section
open scoped Classical
open MvPolynomial Module
variable {n : ℕ}

theorem pos {a : Powers n} (ha : valid a) : 0 < common a :=
  Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 2) (ha i)

theorem scale {a : Powers n} (_ha : valid a) (i : Fin (n+1)) :
    w a i * a i = common a :=
  Nat.div_mul_cancel (Finset.dvd_prod_of_mem a (Finset.mem_univ i))

theorem weight_pos {a : Powers n} (ha : valid a) (i : Fin (n+1)) : 0 < w a i := by
  have h := pos ha
  by_contra! hz
  rw [← scale ha i, Nat.eq_zero_of_le_zero hz, zero_mul] at h
  omega

theorem slope {a : Powers n} (ha : valid a) :
    (common a : ℚ) * reciprocal a = s a := by
  unfold reciprocal s
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (a i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
  rw [← mul_div_assoc, mul_one, div_eq_iff hi]
  exact_mod_cast (scale ha i).symm

theorem dehom (a : Powers n) (x : Fin (n+1) → ℂ) :
    MvPolynomial.eval (fun j => Option.elim j 1 x) (equation a) = (∑ i, x i ^ a i) - 1 := by
  simp [equation]

theorem coneTest {a : Powers n} (ha : valid a) (x : Vars n → ℂ)
    (hg : ∀ i, MvPolynomial.eval x (pderiv (some i) (equation a)) = 0)
    (he : MvPolynomial.eval x (equation a) = 0) : x = 0 := by
  have hv (i : Fin (n+1)) : x (some i) = 0 := by
    have hi := ha i
    have hx := hg i
    unfold equation at hx
    rw [map_sub, map_sum, Finset.sum_eq_single i] at hx
    · simp only [pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (show none ≠ some i by simp), mul_zero, mul_one, sub_zero,
        map_mul, map_natCast, map_pow, eval_X] at hx
      have hn : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact of_not_not fun hy => pow_ne_zero _ hy ((mul_eq_zero.mp hx).resolve_left hn)
    · intro j _ hji
      simp [pderiv_X_of_ne (show some j ≠ some i by simpa)]
    · simp
  funext j
  cases j with
  | some i => exact hv i
  | none =>
    have hz : (∑ i, x (some i) ^ a i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hi := ha i
        rw [hv i, zero_pow (by omega)]
    unfold equation at he
    simp only [map_sub, map_sum, map_pow, eval_X, hz, zero_sub, neg_eq_zero] at he
    exact of_not_not fun hy => pow_ne_zero _ hy he

theorem atHead {a : Powers n} (ha : valid a) :
    coeff (Finsupp.single (some 0) (a 0)) (equation a) = 1 := by
  have h0 := ha 0
  have hb (i : Vars n) (k : ℕ) (hi : i ≠ some 0) :
      (Finsupp.single i k : Exps n) ≠ Finsupp.single (some 0) (a 0) := by
    intro h
    have e := DFunLike.congr_fun h (some 0)
    simp [hi] at e
    omega
  rw [equation, coeff_sub, coeff_sum, Finset.sum_eq_single (0 : Fin (n+1))]
  · simp [coeff_X_pow, hb none _ (by simp)]
  · intro j _ hj
    rw [coeff_X_pow, if_neg (hb _ _ (by simpa))]
  · simp

theorem noSmall {a : Powers n} (ha : valid a) (p : Forms n)
    (hdeg : degreeOf (some 0) p < a 0) (h : project a p = 0) : p = 0 := by
  have hv := atHead ha
  have hm : Finsupp.single (some 0) (a 0) ∈ (equation a).support :=
    mem_support_iff.mpr (by rw [hv]; exact one_ne_zero)
  have hd : a 0 ≤ degreeOf (some 0) (equation a) := by
    simpa using monomial_le_degreeOf (some 0) hm
  have hne : equation a ≠ 0 := by intro he; simp [he] at hv
  have hdvd : equation a ∣ p := (Ideal.Quotient.eq_zero_iff_dvd ..).mp h
  obtain ⟨q, rfl⟩ := hdvd
  by_cases hq : q = 0
  · simp [hq]
  rw [degreeOf_mul_eq hne hq] at hdeg
  omega

theorem homog_some (a : Powers n) (m : ℕ) (u : Powers n) (i : Fin (n+1)) :
    homogenize a m u (some i) = u i := rfl

theorem homog_none (a : Powers n) (m : ℕ) (u : Powers n) :
    homogenize a m u none = m * common a - ∑ i, w a i * (m + u i) := rfl

theorem homog_inj (a : Powers n) (m : ℕ) : Function.Injective (homogenize a m) := by
  intro u v h
  exact funext fun i => DFunLike.congr_fun h (some i)

theorem boundedIndex {a : Powers n} (ha : valid a) (m : ℕ) (u : ↥(lattice a m))
    (i : Fin (n+1)) : u.val i ≤ m * common a := by
  have hh : w a i * (m + u.val i) ≤ m * common a :=
    (Finset.single_le_sum (f := fun j => w a j * (m + u.val j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans u.property.2
  have := Nat.le_mul_of_pos_left (m + u.val i) (weight_pos ha i)
  omega

def codeIndex {a : Powers n} (ha : valid a) (m : ℕ) (u : ↥(lattice a m)) :
    Fin (a 0) × (Fin n → Fin (m*common a + 1)) :=
  (⟨u.val 0, u.property.1⟩, fun i => ⟨u.val i.succ, Nat.lt_succ_of_le (boundedIndex ha m u _)⟩)

theorem code_inj {a : Powers n} (ha : valid a) (m : ℕ) :
    Function.Injective (codeIndex ha m) := by
  intro u v h
  refine Subtype.ext (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => exact congrArg (fun c => c.1.val) h
  | succ i => exact congrArg (fun c => (c.2 i).val) h

theorem latticeFinite {a : Powers n} (ha : valid a) (m : ℕ) : Finite ↥(lattice a m) :=
  Finite.of_injective _ (code_inj ha m)

theorem coefficients (a : Powers n) (m : ℕ) [Fintype ↥(lattice a m)]
    (g : ↥(lattice a m) → ℂ) (v : Exps n) :
    coeff v (∑ u, g u • (monomial (homogenize a m u.val) 1 : Forms n)) =
      ∑ u, if homogenize a m u.val = v then g u else 0 := by
  rw [coeff_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp [coeff_smul, coeff_monomial]

theorem independent {a : Powers n} (ha : valid a) (m : ℕ) :
    LinearIndependent ℂ (normalMonomial a m) := by
  let := latticeFinite ha m
  let := Fintype.ofFinite ↥(lattice a m)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let p : Forms n := ∑ u, g u • monomial (homogenize a m u.val) 1
  have hp : p = 0 := by
    apply noSmall ha
    · rw [degreeOf_lt_iff (show 0 < a 0 by have := ha 0; omega)]
      intro v hv
      by_contra! h
      apply (mem_support_iff.mp hv)
      rw [show p = _ from rfl, coefficients]
      apply Finset.sum_eq_zero
      intro u _
      apply if_neg
      rintro rfl
      exact not_le.mpr u.property.1 h
    · unfold p
      rw [map_sum]
      simp only [map_smul]
      exact hg
  intro i
  have he := congrArg (coeff (homogenize a m i.val)) hp
  unfold p at he
  rw [coefficients, coeff_zero, Finset.sum_eq_single i] at he
  · simpa using he
  · intro j _ hji
    exact if_neg (fun h => hji (Subtype.ext (homog_inj _ _ h)))
  · simp

theorem criterion (a : Powers n) (m : ℕ) (v : Exps n) :
    wt a v + m * s a = v none + ∑ i, w a i * (m + v (some i)) := by
  simp only [wt, s, Nat.mul_add, Finset.sum_add_distrib, Finset.sum_mul, Nat.mul_comm m]
  omega

theorem normal_info (a : Powers n) (m : ℕ) (v : Exps n) :
    v (some 0) < a 0 ∧ wt a v + m * s a = m * common a ↔
      ∃ u : ↥(lattice a m), homogenize a m u.val = v := by
  rw [criterion]
  constructor
  · rintro ⟨h, hv⟩
    have hl : (fun i => v (some i)) ∈ lattice a m := ⟨h, by dsimp; omega⟩
    refine ⟨⟨_, hl⟩, ?_⟩
    ext i
    cases i
    · rw [homog_none]
      dsimp
      omega
    · rfl
  · rintro ⟨u, rfl⟩
    exact ⟨u.property.1, by
      simp only [homog_none, homog_some]
      exact Nat.sub_add_cancel u.property.2⟩

theorem wt_add (a : Powers n) (u v : Exps n) : wt a (u + v) = wt a u + wt a v := by
  simp only [wt, Finsupp.add_apply, Nat.mul_add, Finset.sum_add_distrib]
  omega

def vertexExp (a : Powers n) (i : Vars n) : Exps n :=
  Finsupp.single i (Option.elim i (common a) a)

theorem same_wt {a : Powers n} (ha : valid a) (i : Vars n) :
    wt a (vertexExp a i) = common a := by
  cases i
  · simp [wt, vertexExp]
  · rename_i i
    simp [wt, vertexExp, Finsupp.single_apply, mul_ite, scale ha]

theorem quotient_relation (a : Powers n) (v : Exps n) :
    term a (v + vertexExp a (some 0)) = term a (v + vertexExp a none) -
      ∑ j : Fin n, term a (v + vertexExp a (some j.succ)) := by
  have he : project a (equation a) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd ..).mpr (dvd_refl _)
  have hx : equation a = X (some 0) ^ a 0 +
      (∑ j : Fin n, X (some j.succ) ^ a j.succ) - X none ^ common a := by
    unfold equation
    rw [Fin.sum_univ_succ]
  have he := (congrArg (project a) hx.symm).trans he
  rw [map_sub, map_add, map_sum, sub_eq_zero] at he
  have h := congrArg (fun z : coord a => project a (monomial v 1) * z) he
  rw [mul_add, Finset.mul_sum] at h
  rw [eq_sub_iff_add_eq]
  simp only [term, vertexExp, Option.elim_none, Option.elim_some, monomial_add_single, map_mul]
  exact h

theorem reduceMono {a : Powers n} (ha : valid a) (m : ℕ) (v : Exps n)
    (he : wt a v + m * s a = m * common a) :
    term a v ∈ Submodule.span ℂ (Set.range (normalMonomial a m)) := by
  induction v using WellFounded.induction
      (measure (fun z : Exps n => z (some 0))).wf with
  | h v ih =>
    by_cases h : v (some 0) < a 0
    · obtain ⟨u, rfl⟩ := (normal_info a m v).mp ⟨h, he⟩
      exact Submodule.subset_span (Set.mem_range_self (f := normalMonomial a m) u)
    let z := v - vertexExp a (some 0)
    have hv : z + vertexExp a (some 0) = v := tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr (not_lt.mp h))
    have help (i : Vars n) (hi : i ≠ some 0) :
        term a (z + vertexExp a i) ∈ Submodule.span ℂ (Set.range (normalMonomial a m)) := by
      apply ih
      · change (z + vertexExp a i) (some 0) < v (some 0)
        have hs : z (some 0) + a 0 = v (some 0) := by
          simpa [vertexExp] using DFunLike.congr_fun hv (some 0)
        have hp := ha 0
        simp only [Finsupp.add_apply, vertexExp, Finsupp.single_eq_of_ne hi.symm, add_zero]
        omega
      · rw [← hv, wt_add, same_wt ha] at he
        rw [wt_add, same_wt ha]
        exact he
    rw [← hv, quotient_relation]
    exact Submodule.sub_mem _ (help none (by simp))
      (Submodule.sum_mem _ fun j _ => help (some j.succ) (by simp))

theorem spanning {a : Powers n} (ha : valid a) (m : ℕ) :
    logSections a m = Submodule.span ℂ (Set.range (normalMonomial a m)) := by
  apply le_antisymm
  · rw [logSections, Submodule.span_le]
    rintro _ ⟨v, he, rfl⟩
    exact reduceMono ha m v he
  · rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact Submodule.subset_span (show normalMonomial a m u ∈ term a ''
      {v | wt a v + m * s a = m * common a} from
      ⟨_, ((normal_info _ _ _).mpr ⟨u, rfl⟩).2, rfl⟩)

theorem exact_count {a : Powers n} (ha : valid a) (m : ℕ) :
    pluri a m = Nat.card ↥(lattice a m) := by
  let := latticeFinite ha m
  let := Fintype.ofFinite ↥(lattice a m)
  unfold pluri
  rw [spanning ha, finrank_span_eq_card (independent ha m), Nat.card_eq_fintype_card]

theorem budget (a u : Powers n) (m : ℕ) :
    ∑ i, w a i * (m + u i) = m * s a + ∑ i, w a i * u i := by
  simp only [s, Nat.mul_add, Finset.sum_add_distrib, Nat.mul_comm m, Finset.sum_mul]

theorem vanishes {a : Powers n} (ha : valid a) (hs : common a < s a) (m : ℕ) (hm : 0 < m) :
    pluri a m = 0 := by
  rw [exact_count ha, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨u, _, hu⟩
  rw [budget] at hu
  have := (Nat.mul_lt_mul_left hm).mpr hs
  omega

theorem unique_section {a : Powers n} (ha : valid a) (hs : s a = common a) (m : ℕ) :
    pluri a m = 1 := by
  rw [exact_count ha]
  have hzero : (0 : Powers n) ∈ lattice a m := by
    refine ⟨show 0 < a 0 by have := ha 0; omega, ?_⟩
    rw [budget, hs]
    simp
  have hu (u : ↥(lattice a m)) : u.val = 0 := by
    have he := u.property.2
    rw [budget, hs] at he
    have hz : ∑ i, w a i * u.val i = 0 := by omega
    funext i
    exact (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ _))).resolve_left
      (weight_pos ha i).ne'
  have hn : Nonempty ↥(lattice a m) := ⟨⟨0, hzero⟩⟩
  have ht : Subsingleton ↥(lattice a m) :=
    ⟨fun u v => Subtype.ext ((hu u).trans (hu v).symm)⟩
  exact Nat.card_unique

theorem upper {a : Powers n} (ha : valid a) (m : ℕ) :
    pluri a m ≤ a 0 * (m * common a + 1)^n := by
  rw [exact_count ha]
  have he := Nat.card_le_card_of_injective (codeIndex ha m) (code_inj ha m)
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using he

def boxIndex (j : ℕ) (x : Fin n → Fin (j+1)) : Powers n :=
  Fin.cons 0 (fun i => (x i).val)

theorem boxIndex_inj (j : ℕ) : Function.Injective (boxIndex (n := n) j) := by
  intro x y e
  funext i
  exact Fin.ext (congrFun e i.succ)

theorem box_mem {a : Powers n} (ha : valid a) (hs : s a < common a) (m j : ℕ)
    (hj : j * common a ≤ m) (x : Fin n → Fin (j+1)) : boxIndex j x ∈ lattice a m := by
  have hb (i : Fin (n+1)) : boxIndex j x i ≤ j := by
    cases i using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ i => exact Nat.le_of_lt_succ (x i).isLt
  refine ⟨show 0 < a 0 by have := ha 0; omega, ?_⟩
  rw [budget]
  have h1 : ∑ i, w a i * boxIndex j x i ≤ s a * j := by
    rw [s, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hb i)
  have h2 := Nat.mul_le_mul_left j hs.le
  have h3 := Nat.mul_le_mul_left m (show s a + 1 ≤ common a from hs)
  nlinarith

theorem lower {a : Powers n} (ha : valid a) (hs : s a < common a) (m : ℕ) :
    m^n ≤ common a ^ n * pluri a m := by
  let j := m / common a
  let := latticeFinite ha m
  have hj : j * common a ≤ m := Nat.div_mul_le_self ..
  let f : (Fin n → Fin (j+1)) → ↥(lattice a m) :=
    fun x => ⟨boxIndex j x, box_mem ha hs m j hj x⟩
  have hi : Function.Injective f := fun _ _ h => boxIndex_inj _ (congrArg Subtype.val h)
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin] at hc
  rw [exact_count ha]
  have he : m ≤ common a * (j+1) := (Nat.lt_mul_div_succ m (pos ha)).le
  exact (Nat.pow_le_pow_left he n).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hc)

theorem zeroDim (a : Powers 0) (ha : valid a) (m : ℕ) (hm : 0 < m) :
    pluri a m = a 0 := by
  apply le_antisymm
  · simpa using upper ha m
  let := latticeFinite ha m
  have h0 := ha 0
  have hl : common a = a 0 := by simp [common]
  have hw : w a 0 = 1 := by
    have he := scale ha 0
    rw [hl] at he
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < a 0) (by rw [he, one_mul])
  have hmemb (i : Fin (a 0)) : (fun _ => i.val) ∈ lattice a m := by
    refine ⟨i.isLt, ?_⟩
    simp [hw, hl]
    nlinarith [i.isLt]
  let f : Fin (a 0) → ↥(lattice a m) := fun i => ⟨_, hmemb i⟩
  have hi : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun u => u.val 0) h)
  rw [exact_count ha]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem order_rates {a : Powers n} {d A B : ℕ} (hA : 0 < A)
    (hlo : ∀ m : ℕ, 0 < m → m^d ≤ A * pluri a m)
    (hhi : ∀ m : ℕ, 0 < m → pluri a m ≤ B * m^d) :
    IsGreatest (rates a) (↑d) := by
  refine ⟨Or.inr ⟨d, rfl, A, hA, fun N => ⟨N+1, by omega, hlo _ (by omega)⟩⟩, ?_⟩
  rintro _ (rfl|⟨k, rfl, C, _, hc⟩)
  · exact bot_le
  suffices k ≤ d from WithBot.coe_le_coe.mpr this
  by_contra! hkd
  obtain ⟨m, hm, hh⟩ := hc (C*B)
  have hp : 0 < m := by omega
  have he : m^d * m ≤ C*B * m^d := calc
    _ = m^(d+1) := (pow_succ ..).symm
    _ ≤ m^k := Nat.pow_le_pow_right hp hkd
    _ ≤ C * pluri a m := hh
    _ ≤ C * (B * m^d) := Nat.mul_le_mul_left C (hhi m hp)
    _ = _ := (mul_assoc ..).symm
  rw [Nat.mul_comm (m^d)] at he
  exact not_le.mpr hm (Nat.le_of_mul_le_mul_right he (pow_pos hp d))

theorem empty_rates {a : Powers n} (ha : valid a) (hs : common a < s a) :
    IsGreatest (rates a) ⊥ := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro _ (rfl|⟨k, rfl, C, -, hc⟩)
  · exact le_rfl
  obtain ⟨m, hm, h⟩ := hc 0
  rw [vanishes ha hs m hm, mul_zero] at h
  exact absurd h (not_le.mpr (pow_pos hm k))

theorem big_rates {a : Powers n} (ha : valid a) (hs : s a < common a) :
    IsGreatest (rates a) (↑n) := by
  refine order_rates (B := a 0 * (common a + 1)^n) (pow_pos (pos ha) n)
    (fun m _ => lower ha hs m) (fun m hm => (upper ha m).trans ?_)
  rw [mul_assoc, ← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  nlinarith

theorem small_rates {a : Powers n} (ha : valid a) (hs : s a = common a) :
    IsGreatest (rates a) (↑(0 : ℕ)) := by
  exact order_rates (A := 1) (B := 1) (by decide)
    (fun m _ => by simp [unique_section ha hs]) (fun m _ => by simp [unique_section ha hs])

theorem formula {a : Powers n} (ha : valid a) :
    IsGreatest (rates a) (if 1 < reciprocal a then ⊥ else
      if reciprocal a = 1 then (↑(0 : ℕ)) else (↑n)) := by
  have hp : (0 : ℚ) < common a := by exact_mod_cast pos ha
  have he := slope ha
  split
  next h =>
    have hh : (common a : ℚ) < s a := by rw [← he]; nlinarith
    exact empty_rates ha (by exact_mod_cast hh)
  next h =>
    split
    next h1 =>
      rw [h1, mul_one] at he
      exact small_rates ha (by exact_mod_cast he.symm)
    next h2 =>
      have hh : (s a : ℚ) < common a := by
        rw [← he]
        have h3 := lt_of_le_of_ne (not_lt.mp h) h2
        nlinarith
      exact big_rates ha (by exact_mod_cast hh)

theorem identified {a : Powers n} (ha : valid a) :
    IsGreatest (rates a) (logKodaira a) := by
  unfold logKodaira
  rw [(formula ha).csSup_eq]
  exact formula ha

theorem rationalCut {a : Powers n} (ha : valid a) (m : ℕ) (u : Powers n) :
    u ∈ lattice a m ↔
      u 0 < a 0 ∧ ∑ i, ((m : ℚ) + u i) / (a i : ℚ) ≤ m := by
  have hx : (common a : ℚ) * (∑ i, ((m : ℚ) + u i) / (a i : ℚ)) =
      ((∑ i, w a i * (m + u i) : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (a i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
    rw [← mul_div_assoc, div_eq_iff hi, ← scale ha i]
    push_cast
    ring
  have hp : (0 : ℚ) < common a := by exact_mod_cast pos ha
  unfold lattice
  rw [Set.mem_ofPred, ← mul_le_mul_iff_right₀ hp, hx, mul_comm (common a : ℚ)]
  norm_cast

theorem monotone_lattice {a b : Powers n} (ha : valid a) (hb : valid b)
    (hab : ∀ i, a i ≤ b i) (m : ℕ) : lattice a m ⊆ lattice b m := by
  intro u hu
  rw [rationalCut ha] at hu
  rw [rationalCut hb]
  refine ⟨hu.1.trans_le (hab 0), le_trans (Finset.sum_le_sum fun i _ => ?_) hu.2⟩
  have hp : (0 : ℚ) < a i := by exact_mod_cast (by have := ha i; omega : 0 < a i)
  exact div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast hab i)

theorem monotone_pluri {a b : Powers n} (ha : valid a) (hb : valid b)
    (hab : ∀ i, a i ≤ b i) (m : ℕ) : pluri a m ≤ pluri b m := by
  rw [exact_count ha, exact_count hb]
  let := latticeFinite hb m
  exact Nat.card_le_card_of_injective
    (Set.inclusion (monotone_lattice ha hb hab m)) (Set.inclusion_injective _)

theorem monotone_kodaira {a b : Powers n} (ha : valid a) (hb : valid b)
    (hab : ∀ i, a i ≤ b i) : logKodaira a ≤ logKodaira b := by
  apply (identified hb).2
  have sub : rates a ⊆ rates b := by
    rintro r (h|⟨d, h, C, hp, hh⟩)
    · exact Or.inl h
    refine Or.inr ⟨d, h, C, hp, fun N => ?_⟩
    obtain ⟨m, hm, he⟩ := hh N
    exact ⟨m, hm, le_trans he (Nat.mul_le_mul_left C (monotone_pluri ha hb hab m))⟩
  exact sub (identified ha).1

theorem brieskorn_open :
    (∀ (d : ℕ) (a : Powers d), valid a →
      (∀ x : Fin (d+1) → ℂ, MvPolynomial.eval (fun i => Option.elim i 1 x)
        (equation a) = (∑ i, x i ^ a i) - 1) ∧
      (∀ x : Vars d → ℂ, (∀ i, MvPolynomial.eval x (pderiv (some i) (equation a)) = 0) →
        MvPolynomial.eval x (equation a) = 0 → x = 0) ∧
      (∀ m : ℕ, Finite ↥(lattice a m) ∧
        (∀ u, u ∈ lattice a m ↔ u 0 < a 0 ∧ ∑ i, ((m : ℚ) + u i) / (a i : ℚ) ≤ m) ∧
        LinearIndependent ℂ (normalMonomial a m) ∧
        logSections a m = Submodule.span ℂ (Set.range (normalMonomial a m)) ∧
        pluri a m = Nat.card ↥(lattice a m) ∧
        pluri a m ≤ a 0 * (m * common a + 1)^d ∧
        (common a < s a → 0 < m → pluri a m = 0) ∧
        (s a = common a → pluri a m = 1) ∧
        (s a < common a → m^d ≤ common a ^ d * pluri a m)) ∧
      IsGreatest (rates a) (logKodaira a) ∧
      logKodaira a = if 1 < reciprocal a then ⊥ else
        if reciprocal a = 1 then (↑(0 : ℕ)) else (↑d)) ∧
    (∀ a : Powers 0, valid a → ∀ m, 0 < m → pluri a m = a 0) ∧
    (∀ (d : ℕ) (a b : Powers d), valid a → valid b → (∀ i, a i ≤ b i) →
      (∀ m, lattice a m ⊆ lattice b m ∧ pluri a m ≤ pluri b m) ∧
      logKodaira a ≤ logKodaira b) := by
  refine ⟨?_, zeroDim, ?_⟩
  · intro d a ha
    exact ⟨dehom a, coneTest ha, fun m =>
      ⟨latticeFinite ha m, rationalCut ha m, independent ha m, spanning ha m, exact_count ha m,
        upper ha m, fun h => vanishes ha h m, fun h => unique_section ha h m,
        fun h => lower ha h m⟩, identified ha, (formula ha).csSup_eq⟩
  · intro d a b ha hb h
    exact ⟨fun m => ⟨monotone_lattice ha hb h m, monotone_pluri ha hb h m⟩,
      monotone_kodaira ha hb h⟩

end
end OMA.S_mo_342471

open OMA.S_mo_342471

theorem OMA.solution : type_of% @OMA.S_mo_342471.main := by
  exact brieskorn_open
