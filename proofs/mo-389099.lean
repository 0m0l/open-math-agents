import OMAStatements.S_mo_389099
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_389099.Aux

instance i0 (F : OrderedField23) : Zero F.carrier := ⟨F.zero⟩
instance i1 (F : OrderedField23) : One F.carrier := ⟨F.one⟩
instance iadd (F : OrderedField23) : Add F.carrier := ⟨F.add⟩
instance imul (F : OrderedField23) : Mul F.carrier := ⟨F.mul⟩
instance ineg (F : OrderedField23) : Neg F.carrier := ⟨F.neg⟩

instance acg (F : OrderedField23) : AddCommGroup F.carrier where
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero a := by
    show F.add a F.zero = a
    rw [F.add_comm]; exact F.zero_add a
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem mul_zero' (F : OrderedField23) (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero = F.mul a F.zero + F.mul a F.zero := by
    have := F.left_distrib a F.zero F.zero
    rw [F.zero_add] at this
    exact this
  have h2 : F.mul a F.zero + F.mul a F.zero = F.mul a F.zero + 0 := by
    rw [← h]; exact (add_zero _).symm
  exact add_left_cancel h2

open Classical in
noncomputable instance fld (F : OrderedField23) : Field F.carrier where
  __ := acg F
  mul := F.mul
  one := F.one
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one a := by
    show F.mul a F.one = a
    rw [F.mul_comm]; exact F.one_mul a
  mul_comm := F.mul_comm
  left_distrib := F.left_distrib
  right_distrib a b c := by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]
  zero_mul a := by
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact mul_zero' F a
  mul_zero := mul_zero' F
  inv a := if a = F.zero then F.zero else F.inv a
  inv_zero := if_pos rfl
  mul_inv_cancel a ha := by
    show F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
    rw [if_neg (show ¬ a = F.zero from ha)]; exact F.mul_inv_cancel a ha
  exists_pair_ne := ⟨F.zero, F.one, fun h => F.lt_irrefl F.zero (by
    have := F.zero_lt_one; rw [← h] at this; exact this)⟩
  nnqsmul := _
  qsmul := _

open Classical in
noncomputable instance lord (F : OrderedField23) : LinearOrder F.carrier where
  le a b := F.lt a b ∨ a = b
  lt := F.lt
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h | rfl
    · rcases hbc with h' | rfl
      · exact Or.inl (F.lt_trans _ _ _ h h')
      · exact Or.inl h
    · exact hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | rfl)
      · exact F.lt_irrefl _ (F.lt_trans _ _ _ h h')
      · exact F.lt_irrefl _ h
    · rintro ⟨h | rfl, h'⟩
      · exact h
      · exact absurd (Or.inr rfl) h'
  le_antisymm a b hab hba := by
    rcases hab with h | h
    · rcases hba with h' | h'
      · exact absurd (F.lt_trans _ _ _ h h') (F.lt_irrefl _)
      · exact h'.symm
    · exact h
  le_total a b := by
    rcases F.lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

theorem lt_iff (F : OrderedField23) (a b : F.carrier) : a < b ↔ F.lt a b := Iff.rfl

instance ioam (F : OrderedField23) : IsOrderedAddMonoid F.carrier where
  add_le_add_left a b h c := by
    rcases h with h | rfl
    · left
      have := F.add_lt_add_left a b c h
      rw [F.add_comm c, F.add_comm c] at this
      exact this
    · exact Or.inr rfl

instance isor (F : OrderedField23) : IsStrictOrderedRing F.carrier := by
  have : ZeroLEOneClass F.carrier := ⟨Or.inl F.zero_lt_one⟩
  exact IsStrictOrderedRing.of_mul_pos (fun a b ha hb => F.mul_pos a b ha hb)

theorem add_eq (F : OrderedField23) (a b : F.carrier) : F.add a b = a + b := rfl
theorem mul_eq (F : OrderedField23) (a b : F.carrier) : F.mul a b = a * b := rfl
theorem neg_eq (F : OrderedField23) (a : F.carrier) : F.neg a = -a := rfl
theorem zero_eq (F : OrderedField23) : F.zero = 0 := rfl
theorem one_eq (F : OrderedField23) : F.one = 1 := rfl
theorem inv_eq (F : OrderedField23) (a : F.carrier) (h : a ≠ 0) : F.inv a = a⁻¹ := by
  exact eq_inv_of_mul_eq_one_right (F.mul_inv_cancel a h)

theorem ofNatF_eq (F : OrderedField23) (n : ℕ) : ofNatF F n = (n : F.carrier) := by
  induction n with
  | zero => simp [ofNatF, zero_eq]
  | succ n ih => simp [ofNatF, ih, add_eq, one_eq]

theorem ofIntF_eq (F : OrderedField23) (k : ℤ) : ofIntF F k = (k : F.carrier) := by
  cases k with
  | ofNat n => simp [ofIntF, ofNatF_eq]
  | negSucc n => simp [ofIntF, ofNatF_eq, neg_eq, Int.cast_negSucc]

theorem finSumF_eq (F : OrderedField23) (n : ℕ) (f : Fin n → F.carrier) :
    finSumF F n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumF, zero_eq]
  | succ n ih => rw [finSumF, ih, Fin.sum_univ_castSucc, add_eq]; rfl



theorem sqdesc (m : ℤ) (hm : m % 2 = 1) : ∀ n : ℕ, ∀ p q : ℤ, q.natAbs = n →
    p * p = 2 * m * (q * q) → p = 0 ∧ q = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hn h
  by_cases hq : q = 0
  · subst hq
    have : p * p = 0 := by rw [h]; ring
    exact ⟨mul_self_eq_zero.mp this, rfl⟩
  have h2p : (2 : ℤ) ∣ p * p := ⟨m * (q * q), by rw [h]; ring⟩
  have hp : (2 : ℤ) ∣ p := by
    rcases Int.prime_two.dvd_mul.mp h2p with h' | h' <;> exact h'
  obtain ⟨a, rfl⟩ := hp
  have h3 : 2 * (a * a) = m * (q * q) := by linarith
  have h2q : (2 : ℤ) ∣ q * q := by
    have : (2 : ℤ) ∣ m * (q * q) := ⟨a * a, by rw [← h3]⟩
    rcases Int.prime_two.dvd_mul.mp this with h' | h'
    · omega
    · exact h'
  have hq2 : (2 : ℤ) ∣ q := by
    rcases Int.prime_two.dvd_mul.mp h2q with h' | h' <;> exact h'
  obtain ⟨b, rfl⟩ := hq2
  have h4 : a * a = 2 * m * (b * b) := by linarith
  have hlt : b.natAbs < n := by
    rw [← hn]; have : b ≠ 0 := by rintro rfl; simp at hq
    rw [Int.natAbs_mul]; have := Int.natAbs_pos.mpr this; simp; omega
  obtain ⟨ha, hb⟩ := ih _ hlt a b rfl h4
  subst ha hb; simp

theorem z3 (a b : ZMod 3) : a ^ 2 + 2 * b ^ 2 = 0 → a * b = 0 → a = 0 ∧ b = 0 := by
  revert a b; decide

theorem desc3 : ∀ n : ℕ, ∀ x y z w : ℤ, (z * z + 2 * (w * w)).natAbs = n →
    x * x + 2 * (y * y) = 3 * (z * z + 2 * (w * w)) → x * y = 3 * (z * w) →
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z w hn h1 h2
  by_cases hM : z * z + 2 * (w * w) = 0
  · have hz : z = 0 := by nlinarith [mul_self_nonneg z, mul_self_nonneg w]
    have hw : w = 0 := by nlinarith [mul_self_nonneg z, mul_self_nonneg w]
    subst hz hw
    have hx : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    have hy : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    exact ⟨hx, hy, rfl, rfl⟩
  have hc : ((x : ZMod 3)) ^ 2 + 2 * (y : ZMod 3) ^ 2 = 0 ∧ (x : ZMod 3) * (y : ZMod 3) = 0 := by
    constructor
    · have := congrArg (fun t : ℤ => (t : ZMod 3)) h1
      push_cast at this
      rw [show (3 : ZMod 3) = 0 from rfl] at this
      linear_combination this
    · have := congrArg (fun t : ℤ => (t : ZMod 3)) h2
      push_cast at this
      rw [show (3 : ZMod 3) = 0 from rfl] at this
      linear_combination this
  obtain ⟨hx3, hy3⟩ := z3 _ _ hc.1 hc.2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx3 hy3
  obtain ⟨a, rfl⟩ := hx3
  obtain ⟨b, rfl⟩ := hy3
  push_cast at h1 h2
  have e1 : z * z + 2 * (w * w) = 3 * (a * a + 2 * (b * b)) := by linarith
  have e2 : z * w = 3 * (a * b) := by linarith
  have hpos : 0 < z * z + 2 * (w * w) := by
    rcases lt_or_eq_of_le (show 0 ≤ z * z + 2 * (w * w) by nlinarith [mul_self_nonneg z, mul_self_nonneg w]) with h | h
    · exact h
    · exact absurd h.symm hM
  have hlt : (a * a + 2 * (b * b)).natAbs < n := by
    rw [← hn]; omega
  obtain ⟨hz, hw, ha, hb⟩ := ih _ hlt z w a b rfl e1 e2
  subst hz hw ha hb; simp

theorem indep (F : OrderedField23) (c0 c1 c2 c3 : ℤ)
    (h : (c0 : F.carrier) + c1 * F.alpha + c2 * F.beta + c3 * (F.alpha * F.beta) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have hα : F.alpha * F.alpha = 2 := by
    have := F.alpha_sq; simp only [mul_eq, add_eq, one_eq] at this; rw [this]; norm_num
  have hβ : F.beta * F.beta = 3 := by
    have := F.beta_sq; simp only [mul_eq, add_eq, one_eq] at this; rw [this]; norm_num
  have h2 : (((c0 * c0 + 2 * (c1 * c1) - 3 * (c2 * c2) - 6 * (c3 * c3) : ℤ)) : F.carrier) +
      ((2 * (c0 * c1) - 6 * (c2 * c3) : ℤ) : F.carrier) * F.alpha = 0 := by
    push_cast
    linear_combination ((c0 : F.carrier) + c1 * F.alpha - F.beta * (c2 + c3 * F.alpha)) * h +
      ((c2 : F.carrier) + c3 * F.alpha) ^ 2 * hβ - ((c1 : F.carrier) ^ 2 - 3 * c3 ^ 2) * hα
  set A : ℤ := c0 * c0 + 2 * (c1 * c1) - 3 * (c2 * c2) - 6 * (c3 * c3) with hA
  set B : ℤ := 2 * (c0 * c1) - 6 * (c2 * c3) with hB
  have h3 : ((A * A : ℤ) : F.carrier) = ((2 * 1 * (B * B) : ℤ) : F.carrier) := by
    push_cast
    linear_combination ((A : F.carrier) - B * F.alpha) * h2 + (B : F.carrier) ^ 2 * hα
  have h4 := sqdesc 1 rfl _ A B rfl (Int.cast_injective h3)
  obtain ⟨hA0, hB0⟩ := h4
  have := desc3 _ c0 c1 c2 c3 rfl (by linarith) (by linarith)
  exact this

theorem pillar3 : Pillar3LinearIndependenceSqrt23 := by
  refine ⟨fun p q h => sqdesc 1 rfl _ p q rfl (by linarith),
    fun p q h => sqdesc 3 rfl _ p q rfl (by linarith), ?_⟩
  intro F c0 c1 c2 c3 h
  simp only [add_eq, mul_eq, ofIntF_eq, zero_eq] at h
  exact indep F c0 c1 c2 c3 h


theorem two_eq (F : OrderedField23) : F.add F.one F.one = 2 := by
  rw [add_eq, one_eq]; norm_num

theorem sum21 (F : OrderedField23) (f : Fin (2 * 1) → F.carrier) :
    finSumF F (2 * 1) f = f 0 + f 1 := by
  rw [finSumF_eq]; exact Fin.sum_univ_two f

theorem g1 (F : OrderedField23) (x y : F.carrier) (hy : y ≠ 0) :
    genusOneJMat F x y 0 0 = -(x * y⁻¹) ∧ genusOneJMat F x y 0 1 = -(y + x * x * y⁻¹) ∧
    genusOneJMat F x y 1 0 = y⁻¹ ∧ genusOneJMat F x y 1 1 = x * y⁻¹ := by
  simp only [genusOneJMat, inv_eq F y hy]
  exact ⟨rfl, rfl, rfl, rfl⟩

def E1 : IntAltForm 1 where
  mat := ![![0, -1], ![1, 0]]
  diag_zero := by decide
  skew := by decide

theorem pillar2 : Pillar2RiemannConditionsAndGenusOne := by
  intro F x y hy0
  have hy : (0 : F.carrier) < y := hy0
  have hyne : y ≠ 0 := hy.ne'
  obtain ⟨j00, j01, j10, j11⟩ := g1 F x y hyne
  refine ⟨⟨genusOneJMat F x y, ?_⟩, rfl, E1, ?_, ?_⟩
  · intro u i
    simp only [matApply, sum21, j00, j01, j10, j11, mul_eq, neg_eq]
    fin_cases i
    · simp [genusOneJMat, inv_eq F y hyne, add_eq, mul_eq, neg_eq]
      field_simp
      ring
    · simp [genusOneJMat, inv_eq F y hyne, add_eq, mul_eq, neg_eq]
      field_simp
      ring
  · intro u v
    simp only [evalAltForm, matApply, sum21, mul_eq, ofIntF_eq, E1]
    simp [genusOneJMat, inv_eq F y hyne, add_eq, mul_eq, neg_eq]
    field_simp
    ring
  · intro u hu
    simp only [evalAltForm, matApply, sum21, mul_eq, ofIntF_eq, E1, zero_eq]
    simp [genusOneJMat, inv_eq F y hyne, add_eq, mul_eq, neg_eq]
    rw [← lt_iff]
    have key : -((-(x * y⁻¹ * u 0) + (-(x * x * y⁻¹) + -y) * u 1) * u 1) +
        (y⁻¹ * u 0 + x * y⁻¹ * u 1) * u 0 = (u 0 + x * u 1) ^ 2 * y⁻¹ + y * u 1 ^ 2 := by
      field_simp
      ring
    rw [key]
    have hyi : 0 < y⁻¹ := inv_pos.mpr hy
    by_cases h1 : u 1 = 0
    · have h0 : u 0 ≠ 0 := by
        intro h0
        obtain ⟨i, hi⟩ := hu
        fin_cases i
        · exact hi h0
        · exact hi h1
      rw [h1]
      have : 0 < (u 0 + x * 0) ^ 2 := by
        rw [mul_zero, add_zero]; exact sq_pos_of_ne_zero h0
      positivity
    · have : 0 < u 1 ^ 2 := sq_pos_of_ne_zero h1
      have : 0 < y * u 1 ^ 2 := mul_pos hy this
      have : 0 ≤ (u 0 + x * u 1) ^ 2 * y⁻¹ := by positivity
      linarith


theorem sum22 (F : OrderedField23) (f : Fin (2 * 2) → F.carrier) :
    finSumF F (2 * 2) f = f 0 + f 1 + f 2 + f 3 := by
  rw [finSumF_eq]; exact Fin.sum_univ_four f

theorem hab (F : OrderedField23) : F.alpha * F.beta ≠ 0 :=
  (mul_pos (show (0 : F.carrier) < F.alpha from F.alpha_pos)
    (show (0 : F.carrier) < F.beta from F.beta_pos)).ne'

theorem hα (F : OrderedField23) : F.alpha * F.alpha = 2 := by
  have := F.alpha_sq; simp only [mul_eq, add_eq, one_eq] at this; rw [this]; norm_num

theorem hβ (F : OrderedField23) : F.beta * F.beta = 3 := by
  have := F.beta_sq; simp only [mul_eq, add_eq, one_eq] at this; rw [this]; norm_num

def J0 (F : OrderedField23) : ComplexStruct F 2 where
  J := nonProjJMat F
  sq_eq_neg_id u i := by
    have h := hab F
    have ha : F.alpha ≠ 0 := (show (0 : F.carrier) < F.alpha from F.alpha_pos).ne'
    have hb : F.beta ≠ 0 := (show (0 : F.carrier) < F.beta from F.beta_pos).ne'
    simp only [matApply, sum22, mul_eq, neg_eq]
    fin_cases i <;>
    · simp [nonProjJMat, inv_eq F _ h, add_eq, mul_eq, neg_eq, one_eq, zero_eq]
      field_simp
      ring

theorem ns (F : OrderedField23) (E : IntAltForm 2) (hE : SatisfiesRiemann1 F (J0 F) E) :
    ∀ i j : Fin 4, E.mat i j = 0 := by
  have h := hab F
  have h23 := hE (fun k => if k = 2 then 1 else 0) (fun k => if k = 3 then 1 else 0)
  simp only [evalAltForm, matApply, sum22, mul_eq, ofIntF_eq, J0] at h23
  simp [nonProjJMat, inv_eq F _ h, add_eq, mul_eq, neg_eq, one_eq, zero_eq, E.diag_zero,
    E.skew 1 0, E.skew 2 0, E.skew 3 0, E.skew 2 1, E.skew 3 1, E.skew 3 2] at h23
  have e1 := indep F (E.mat 2 3) 0 0 (-E.mat 0 1) (by push_cast; linear_combination -h23)
  have h02 := hE (fun k => if k = 0 then 1 else 0) (fun k => if k = 2 then 1 else 0)
  simp only [evalAltForm, matApply, sum22, mul_eq, ofIntF_eq, J0] at h02
  simp [nonProjJMat, inv_eq F _ h, add_eq, mul_eq, neg_eq, one_eq, zero_eq, E.diag_zero,
    E.skew 1 0, E.skew 2 0, E.skew 3 0, E.skew 2 1, E.skew 3 1, E.skew 3 2] at h02
  have ha : F.alpha ≠ 0 := (show (0 : F.carrier) < F.alpha from F.alpha_pos).ne'
  have hb : F.beta ≠ 0 := (show (0 : F.carrier) < F.beta from F.beta_pos).ne'
  have hai : F.alpha * F.alpha⁻¹ = 1 := mul_inv_cancel₀ ha
  have hbi : F.beta * F.beta⁻¹ = 1 := mul_inv_cancel₀ hb
  have e2 := indep F (-2 * E.mat 0 3) (E.mat 0 2) (-E.mat 1 3) (E.mat 1 2) (by
    push_cast
    linear_combination F.alpha * h02 - (-2 * (E.mat 0 3 : F.carrier) - E.mat 1 3 * F.beta) *
      (F.beta * F.beta⁻¹ * hai + hbi))
  have z01 : E.mat 0 1 = 0 := by omega
  have z23 : E.mat 2 3 = 0 := by omega
  have z02 : E.mat 0 2 = 0 := by omega
  have z03 : E.mat 0 3 = 0 := by omega
  have z12 : E.mat 1 2 = 0 := by omega
  have z13 : E.mat 1 3 = 0 := by omega
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [E.diag_zero, E.skew 1 0, E.skew 2 0, E.skew 3 0, E.skew 2 1, E.skew 3 1, E.skew 3 2,
      z01, z23, z02, z03, z12, z13]


theorem notproj (F : OrderedField23) : ¬ IsProjectiveTorus F (J0 F) := by
  rintro ⟨E, h1, h2⟩
  have hz : ∀ i j : Fin (2 * 2), E.mat i j = 0 := ns F E h1
  have := h2 (fun k => if k = 0 then F.one else F.zero) ⟨0, by
    simp only [if_pos rfl]; intro h; rw [one_eq, zero_eq] at h; exact one_ne_zero h⟩
  simp only [evalAltForm, hz, ofIntF_eq, sum22, mul_eq, Int.cast_zero, zero_mul, add_zero,
    zero_eq] at this
  exact F.lt_irrefl _ this

abbrev grpOfAdd (A : Type) [AddCommGroup A] : GrpData where
  carrier := A
  one := 0
  mul a b := a + b
  inv a := -a
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  mul_left_inv := neg_add_cancel

def autIso (G : GrpData) : GrpIso (autGroup (classifyingStack G) ()) G where
  toFun g := g.1
  invFun g := ⟨g, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul _ _ := rfl

noncomputable def latt (F : OrderedField23) : AddSubgroup (Fin 4 → F.carrier) :=
  (AddMonoidHom.compLeft (Int.castAddHom F.carrier) (Fin 4)).range

theorem mem_latt (F : OrderedField23) (w : Fin 4 → F.carrier) :
    w ∈ latt F ↔ ∃ k : Fin 4 → ℤ, ∀ i, w i = (k i : F.carrier) := by
  unfold latt
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, fun i => rfl⟩
  · rintro ⟨k, hk⟩; exact ⟨k, funext fun i => (hk i).symm⟩

theorem pillar4d (F : OrderedField23) : ∃ (T0 : GrpData) (q : (Fin 4 → F.carrier) → T0.carrier),
      (∀ u v, q u = q v ↔ LatticeEquiv F u v) ∧
      (∀ a, ∃ u, q u = a) ∧
      (∀ u v, q (fun i => F.add (u i) (v i)) = T0.mul (q u) (q v)) ∧
      Nonempty (GrpIso (autGroup (classifyingStack T0) ()) T0) ∧
      (∃ t : T0.carrier, t ≠ T0.one ∧ T0.mul t t = T0.one) := by
  refine ⟨grpOfAdd ((Fin 4 → F.carrier) ⧸ latt F), QuotientAddGroup.mk, ?_, ?_, ?_,
    ⟨autIso _⟩, ?_⟩
  · intro u v
    show (QuotientAddGroup.mk u : (Fin 4 → F.carrier) ⧸ latt F) = QuotientAddGroup.mk v ↔ _
    rw [QuotientAddGroup.eq, mem_latt]
    unfold LatticeEquiv
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨fun i => -k i, fun i => ?_⟩
      have := hk i
      simp only [Pi.add_apply, Pi.neg_apply] at this
      rw [ofIntF_eq, add_eq]; push_cast; linear_combination -this
    · rintro ⟨k, hk⟩
      refine ⟨fun i => -k i, fun i => ?_⟩
      have := hk i
      rw [ofIntF_eq, add_eq] at this
      simp only [Pi.add_apply, Pi.neg_apply]; push_cast; linear_combination -this
  · intro a
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨u, rfl⟩
  · intro u v
    rfl
  · refine ⟨QuotientAddGroup.mk (fun k => if k = 0 then (2 : F.carrier)⁻¹ else 0), ?_, ?_⟩
    · intro h
      have h' : (QuotientAddGroup.mk (fun k => if k = 0 then (2 : F.carrier)⁻¹ else 0) :
          (Fin 4 → F.carrier) ⧸ latt F) = 0 := h
      rw [QuotientAddGroup.eq_zero_iff, mem_latt] at h'
      obtain ⟨k, hk⟩ := h'
      have h0 := hk 0
      simp only [if_pos rfl] at h0
      have h2 : ((2 * k 0 : ℤ) : F.carrier) = ((1 : ℤ) : F.carrier) := by
        push_cast; rw [← h0]; norm_num
      have := Int.cast_injective h2
      omega
    · show (QuotientAddGroup.mk (fun k => if k = 0 then (2 : F.carrier)⁻¹ else 0) :
          (Fin 4 → F.carrier) ⧸ latt F) + QuotientAddGroup.mk
            (fun k => if k = 0 then (2 : F.carrier)⁻¹ else 0) = (0 : (Fin 4 → F.carrier) ⧸ latt F)
      rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff, mem_latt]
      refine ⟨fun k => if k = 0 then 1 else 0, fun i => ?_⟩
      simp only [Pi.add_apply]
      split_ifs <;> norm_num

theorem pillar4 : Pillar4NonProjectiveTorusAndStackWitness := by
  intro F
  exact ⟨⟨J0 F, rfl, ns F, notproj F⟩, pillar4d F⟩

theorem pillar1 : Pillar1ClassifyingStackAutomorphisms := by
  refine ⟨fun G X A x => ⟨⟨fun g => g, fun g => g, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩,
    fun G => ⟨autIso G⟩⟩

instance gmul (G : GrpData) : Mul G.carrier := ⟨G.mul⟩
instance gone (G : GrpData) : One G.carrier := ⟨G.one⟩
instance ginv (G : GrpData) : Inv G.carrier := ⟨G.inv⟩
instance ggrp (G : GrpData) : Group G.carrier :=
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

theorem pull_one (D : SectionDiagram) (i : D.I) : D.pull i (D.G D.top).one = (D.G i).one := by
  have h := D.pull_mul i (D.G D.top).one (D.G D.top).one
  rw [(D.G D.top).one_mul] at h
  have h' : D.pull i (D.G D.top).one * D.pull i (D.G D.top).one =
      D.pull i (D.G D.top).one * 1 := by
    rw [mul_one]; exact h.symm
  exact mul_left_cancel h'

theorem torsor : TrivialTorsorAutomorphisms := by
  intro D
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨a D.top (D.G D.top).one, ?_, ?_⟩
    · funext i x
      unfold translate
      have e1 : a i (D.G i).one = D.pull i (a D.top (D.G D.top).one) := by
        rw [← ha2, pull_one]
      have e2 := ha1 i (D.G i).one x
      rw [(D.G i).one_mul] at e2
      rw [e2, e1]
    · intro h hh
      have := congrFun (congrFun hh D.top) (D.G D.top).one
      unfold translate at this
      rw [this, D.pull_top, (D.G D.top).mul_one]
  · intro g
    refine ⟨fun i x y => ?_, fun i x => ?_, fun i j f x => ?_⟩
    · unfold translate; rw [(D.G i).mul_assoc]
    · unfold translate; rw [D.pull_mul, D.pull_top]
    · unfold translate; rw [D.restrict_mul, D.restrict_pull]
  · intro g h i x
    unfold translate; rw [D.pull_mul, (D.G i).mul_assoc]
  · intro g i x
    unfold translate
    constructor
    · rw [← (D.G i).mul_assoc, ← D.pull_mul, (D.G D.top).mul_left_inv, pull_one, (D.G i).one_mul]
    · have hr : (D.G D.top).mul g ((D.G D.top).inv g) = (D.G D.top).one := mul_inv_cancel (G := (D.G D.top).carrier) g
      rw [← (D.G i).mul_assoc, ← D.pull_mul, hr, pull_one, (D.G i).one_mul]

end OMA.S_mo_389099.Aux

theorem OMA.solution : type_of% @OMA.S_mo_389099.main :=
  ⟨OMA.S_mo_389099.Aux.torsor, OMA.S_mo_389099.Aux.pillar1, OMA.S_mo_389099.Aux.pillar2,
    OMA.S_mo_389099.Aux.pillar3, OMA.S_mo_389099.Aux.pillar4⟩
