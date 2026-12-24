import OMAStatements.S_mo_268509

/-!
# Circle coefficients on the manifold E₈
Source: https://mathoverflow.net/questions/268509/cohomology-of-lie-group-e-8-e-g-hde-8-mathbbr-mathbbz
Credit: @Cameron-Lyons

In the range 0 through 248 the cohomology vanishes exactly at
  1, 2, 4, 6, 13, 16, 231, 234, 241, 243, 244, 246, 247.
At each degree the theorem also gives the full additive group.
Use the elementary divisor description and the integral and
field-coefficient inputs detailed in the statement.

For a p-pair starting in degree d the mod-p ranks see both d
and d+1. Over the additive circle the target disappears because
multiplication is surjective. The source leaves a cyclic group of
order p. Thus the series for the p-parts is the excess mod-p
series divided by 1+X, with no extra shift.

There is a useful positive form of this division. In one block,
expand (1+X^w) times the geometric sum of X^(w+1) from exponent
0 through k. Retain the two extreme monomials. Everything else
pairs up into adjacent degrees beginning at w, 2w+1, ..., k(w+1)-1.
Telescoping handles the product of blocks.

Finally we prove a coefficient-support algorithm on polynomials
over the naturals. Bitwise union represents addition. Shifting by n
represents multiplication by X^n. All integer checks are by the
Lean kernel. The calculation also excludes every degree above 248.
-/

namespace OMA.S_mo_268509

open Function Polynomial
open scoped Classical BigOperators Polynomial

noncomputable section

/-! ## A positive quotient by 1+X -/

lemma ladder_last (w k : ℕ) :
    ladder w (k+1) = ladder w k + X ^ ((w+1) * k) :=
  Finset.sum_range_succ _ k

lemma ladder_first (w k : ℕ) :
    ladder w (k+1) = X ^ (w+1) * ladder w k + 1 := by
  unfold ladder
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.mul_zero, pow_zero, Nat.mul_succ, pow_add, mul_comm, one_mul]

/-- Split off the two endpoints of a truncated block. The remaining
terms come in adjacent pairs, with an explicit positive quotient. -/
lemma block_split (a : Block) :
    modularBlock a = rationalBlock a + (1 + X) * shortBlock a := by
  rcases a with ⟨w,k⟩
  change (1 + X ^ w) * ladder w (k+1) =
    (1 + X ^ (w + (w+1) * k)) + (1 + X) * (X ^ w * ladder w k)
  rw [add_mul, one_mul]
  refine (congrArg₂ (· + ·) (ladder_first w k)
    (congrArg ((X ^ w : Poly) * ·) (ladder_last w k))).trans ?_
  rw [pow_add X w ((w+1)*k), pow_succ]
  ring

lemma telescope (as : List Block) :
    factors modularBlock as = factors rationalBlock as + (1 + X) * peeled as := by
  induction as with
  | nil => simp [peeled, factors]
  | cons a as ih =>
    rw [factors, factors, peeled, ih, mul_add, block_split]
    ring

/-! ## Existence and uniqueness from the four Poincaré series -/

lemma series_formula (a : Data)
    (h : oddFactors a.common * factors rationalBlock a.blocks = betti) :
    fieldSeries a = betti + (1 + X) * answer a := by
  rw [fieldSeries, answer, telescope, mul_add, h, mul_left_comm (oddFactors a.common)]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1100000 in
lemma correct : Compatible solutionCounts := by
  refine ⟨series_formula atTwo ?_, series_formula atThree ?_, series_formula atFive ?_⟩
  · unfold atTwo
    norm_num [betti, oddFactors, factors, rationalBlock, mul_assoc, mul_left_comm, mul_comm]
  · unfold atThree
    norm_num [betti, oddFactors, factors, rationalBlock, mul_assoc, mul_left_comm, mul_comm]
  · unfold atFive
    norm_num [betti, oddFactors, factors, rationalBlock, mul_assoc, mul_left_comm, mul_comm]

lemma series_unique {P x y : Poly} (h : P = betti + (1 + X) * x)
    (k : P = betti + (1 + X) * y) : x = y := by
  have hne : (1 + X : Poly) ≠ 0 := by
    intro h0
    have ho := congrArg (fun f : Poly => f.coeff 0) h0
    simp at ho
  apply mul_left_cancel₀ hne
  ext n
  have he := congrArg (fun f : Poly => f.coeff n) (h.symm.trans k)
  simp only [coeff_add] at he
  exact Nat.add_left_cancel he

lemma compatible_unique (m : Counts) (h : Compatible m) : m = solutionCounts := by
  have h2 := series_unique h.1 correct.1
  have h3 := series_unique h.2.1 correct.2.1
  have h5 := series_unique h.2.2 correct.2.2
  cases m
  simp only at h2 h3 h5
  rw [h2, h3, h5]

/-! ## Torsion and divisibility in ℝ/ℤ -/

lemma killed_iff (n : ℕ) (x : T) : x ∈ killed n ↔ n • x = 0 := by
  simp [killed]

/-- The p-torsion in the actual additive circle, via j ↦ j/p. -/
def finiteSubgroup (n : ℕ) [NeZero n] : killed n ≃+ ZMod n := by
  have h (x : ZMod n) : ZMod.toAddCircle x ∈ killed n := by
    rw [killed_iff, ← map_nsmul, nsmul_eq_mul]
    simp
  let f := ZMod.toAddCircle.codRestrict (killed n) h
  symm
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    exact ZMod.toAddCircle_injective n (congrArg Subtype.val he)
  · intro x
    have h0 := (killed_iff n x.val).mp x.property
    obtain ⟨j, _, hj⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp h0
    refine ⟨(j : ZMod n), Subtype.ext ?_⟩
    change ZMod.toAddCircle (j : ZMod n) = x.val
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hj

lemma circle_surj (n : ℕ) (hn : n ≠ 0) (r : ℕ) :
    Surjective (fun v : Vec T r => n • v) := by
  intro z
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  refine ⟨fun i => DivisibleBy.div (z i) (n : ℤ), ?_⟩
  funext i
  change n • (DivisibleBy.div (z i) (n : ℤ)) = z i
  simpa using (DivisibleBy.div_cancel (z i) hn')

/-! ## Cocycles modulo coboundaries -/

def forgetLasts (m : Counts) (d : ℕ) : Cycles m d →+ Firsts m d :=
  AddMonoidHom.fst _ _

lemma boundaries (m : Counts) (d : ℕ) :
    (coboundary m d).range = (forgetLasts m d).ker := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    rfl
  · rcases z with ⟨f, x, y, z⟩
    intro h
    change f = 0 at h
    subst f
    obtain ⟨a, ha⟩ := circle_surj 2 (by decide) _ x
    obtain ⟨b, hb⟩ := circle_surj 3 (by decide) _ y
    obtain ⟨c, hc⟩ := circle_surj 5 (by decide) _ z
    refine ⟨(a, b, c), ?_⟩
    exact Prod.ext rfl (Prod.ext ha (Prod.ext hb hc))

def cohomologyEquiv (m : Counts) (d : ℕ) : Cohomology m d ≃+ Firsts m d :=
  (QuotientAddGroup.quotientAddEquivOfEq (boundaries m d)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (forgetLasts m d)
      fun x => ⟨(x, 0), rfl⟩)

def many (n : ℕ) [NeZero n] (r : ℕ) : Vec ↥(killed n) r ≃+ Vec (ZMod n) r :=
  AddEquiv.piCongrRight fun _ => finiteSubgroup n

def degreeEquiv (d : ℕ) : Cohomology solutionCounts d ≃+ Result d :=
  (cohomologyEquiv solutionCounts d).trans
    ((AddEquiv.refl _).prodCongr ((many 2 _).prodCongr
      ((many 3 _).prodCongr (many 5 _))))

/-! ## Support arithmetic on natural polynomials -/

/-- k has precisely the bits of the nonzero coefficients of P. -/
def Marks (P : Poly) (k : ℕ) : Prop :=
  ∀ i, k.testBit i = true ↔ P.coeff i ≠ 0

/-- A uniform operation on degree sets for multiplying by P. -/
def ShiftRule (P : Poly) (f : ℕ → ℕ) : Prop :=
  ∀ Q k, Marks Q k → Marks (P * Q) (f k)

lemma marks_one : Marks 1 1 := by
  intro i
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, coeff_one]
  by_cases h : i = 0
  · subst i; decide
  · rw [if_neg h, decide_eq_false (Ne.symm h)]
    simp

lemma rule_one : ShiftRule 1 id :=
  fun _ _ h => by simpa only [one_mul, id] using h

lemma rule_zero : ShiftRule 0 (fun _ => 0) := by
  intro Q k h i
  simp

lemma rule_pow (n : ℕ) : ShiftRule (X ^ n) (fun a => a <<< n) := by
  intro Q k h i
  rw [Nat.testBit_shiftLeft, coeff_X_pow_mul']
  by_cases hi : n ≤ i
  · simpa [hi] using h (i - n)
  · simp [hi]

lemma rule_add {P Q : Poly} {f g : ℕ → ℕ} (u : ShiftRule P f) (v : ShiftRule Q g) :
    ShiftRule (P + Q) (fun k => f k ||| g k) := by
  intro R k h i
  rw [add_mul, coeff_add, Nat.testBit_or, Bool.or_eq_true, u R k h i, v R k h i]
  omega

lemma rule_mul {P Q : Poly} {f g : ℕ → ℕ} (u : ShiftRule P f) (v : ShiftRule Q g) :
    ShiftRule (P * Q) (fun k => f (g k)) := by
  intro R k h
  rw [mul_assoc]
  exact u _ _ (v _ _ h)

lemma rule_eval {P : Poly} {f : ℕ → ℕ} (u : ShiftRule P f) : Marks P (f 1) := by
  simpa only [mul_one] using u _ _ marks_one

/-! ## Degree sets of the individual factors -/

def markOdd : List ℕ → ℕ → ℕ
  | [] => id
  | n :: ns => fun k => let a := markOdd ns k; a ||| (a <<< n)

def markLadder (w : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k+1 => fun n => markLadder w k n ||| (n <<< ((w+1)*k))

def markR (a : Block) (k : ℕ) := k ||| (k <<< (a.1 + (a.1+1)*a.2))
def markS (a : Block) (k : ℕ) := (markLadder a.1 a.2 k) <<< a.1
def markM (a : Block) (k : ℕ) :=
  let z := markLadder a.1 (a.2+1) k
  z ||| (z <<< a.1)

lemma odd_rule (ds : List ℕ) : ShiftRule (oddFactors ds) (markOdd ds) := by
  induction ds with
  | nil => exact rule_one
  | cons n ns ih =>
    have h := rule_mul (rule_add rule_one (rule_pow n)) ih
    exact h

lemma ladder_rule (w k : ℕ) : ShiftRule (ladder w k) (markLadder w k) := by
  induction k with
  | zero =>
    rw [show ladder w 0 = 0 by simp [ladder]]
    exact rule_zero
  | succ k ih =>
    rw [ladder_last]
    exact rule_add ih (rule_pow _)

lemma rational_rule (a : Block) : ShiftRule (rationalBlock a) (markR a) :=
  rule_add rule_one (rule_pow _)

lemma modular_rule (a : Block) : ShiftRule (modularBlock a) (markM a) :=
  by
    have h := rule_mul (rule_add rule_one (rule_pow a.1)) (ladder_rule a.1 (a.2+1))
    exact h

lemma short_rule (a : Block) : ShiftRule (shortBlock a) (markS a) :=
  by
    have h := rule_mul (rule_pow a.1) (ladder_rule a.1 a.2)
    exact h

/-! ## Compute the union of the four sets of degrees -/

def markBase : List Block → ℕ → ℕ
  | [] => id
  | a :: as => fun k => markR a (markBase as k)

def markPairs : List Block → ℕ → ℕ
  | [] => fun _ => 0
  | a :: as => fun k => markS a (markBase as k) ||| markM a (markPairs as k)

def markAnswer (a : Data) (k : ℕ) := markOdd a.common (markPairs a.blocks k)

lemma base_rule (as : List Block) :
    ShiftRule (factors rationalBlock as) (markBase as) := by
  induction as with
  | nil => exact rule_one
  | cons a as ih =>
    have h := rule_mul (rational_rule a) ih
    exact h

lemma pairs_rule (as : List Block) : ShiftRule (peeled as) (markPairs as) := by
  induction as with
  | nil => exact rule_zero
  | cons a as ih =>
    have h := rule_add (rule_mul (short_rule a) (base_rule as)) (rule_mul (modular_rule a) ih)
    exact h

lemma answer_rule (a : Data) : ShiftRule (answer a) (markAnswer a) := by
  have h := rule_mul (odd_rule a.common) (pairs_rule a.blocks)
  exact h

def total : Poly := betti + answer atTwo + answer atThree + answer atFive

def bits : ℕ :=
  markOdd [3,15,23,27,35,39,47,59] 1 ||| markAnswer atTwo 1 |||
    markAnswer atThree 1 ||| markAnswer atFive 1

lemma bits_correct : Marks total bits := by
  have h := rule_eval (rule_add (rule_add (rule_add
    (odd_rule [3,15,23,27,35,39,47,59]) (answer_rule atTwo)) (answer_rule atThree))
    (answer_rule atFive))
  exact h

/-! ## The exact list of vanishing degrees -/

def mask : ℕ := 519421979186284435360446008817037797038744235691057206948253991821023043497

lemma compute_bits : bits = mask := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma mask_inside : ∀ i : Fin 249, mask.testBit i.val = true ↔ i.val ∉ gaps := by
  decide +kernel

lemma nonzero_degrees (d : ℕ) :
    total.coeff d ≠ 0 ↔ d ≤ 248 ∧ d ∉ gaps := by
  rw [← bits_correct d, compute_bits]
  by_cases h : d ≤ 248
  · rw [and_iff_right h]
    exact mask_inside ⟨d, by omega⟩
  · have hlt : mask < 2 ^ d := lt_of_lt_of_le (show mask < 2 ^ 249 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt, h]

/-! ## From the coefficient test to the group -/

lemma prod_nontrivial (A B : Type) [Nonempty A] [Nonempty B] :
    Nontrivial (A × B) ↔ Nontrivial A ∨ Nontrivial B := by
  constructor
  · intro h
    by_contra he
    rw [not_or, not_nontrivial_iff_subsingleton, not_nontrivial_iff_subsingleton] at he
    let := he.1
    let := he.2
    exact not_subsingleton_iff_nontrivial.mpr h inferInstance
  · rintro (h | h) <;> infer_instance

lemma vec_nontrivial (A : Type) [Nontrivial A] (n : ℕ) :
    Nontrivial (Vec A n) ↔ n ≠ 0 := by
  cases n with
  | zero =>
    have h : Subsingleton (Vec A 0) := inferInstance
    simp [not_nontrivial_iff_subsingleton, h]
  | succ n => exact iff_of_true inferInstance (Nat.succ_ne_zero _)

lemma result_nontrivial (d : ℕ) : Nontrivial (Result d) ↔ d ≤ 248 ∧ d ∉ gaps := by
  have : Nontrivial T := (ZMod.toAddCircle_injective 2).nontrivial
  have : Fact (1 < 5) := ⟨by decide⟩
  rw [← nonzero_degrees]
  simp only [Result, prod_nontrivial, vec_nontrivial, total, coeff_add]
  omega

end

end OMA.S_mo_268509

open OMA.S_mo_268509

theorem OMA.solution : type_of% @OMA.S_mo_268509.main := by
  refine ⟨correct, ?_, result_nontrivial⟩
  intro m hm
  obtain rfl := compatible_unique m hm
  exact ⟨rfl, fun d => ⟨degreeEquiv d⟩⟩
