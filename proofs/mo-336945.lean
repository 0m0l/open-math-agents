import OMAStatements.S_mo_336945
import Mathlib

open OMA.S_mo_336945

namespace OMA.P_mo_336945

theorem add_zero' (K : DiffField) (a : K.F) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem mul_zero' (K : DiffField) (a : K.F) : K.mul a K.zero = K.zero := by
  have h : K.mul a K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    rw [← K.mul_add, K.zero_add]
  have h2 := congrArg (fun t => K.add t (K.neg (K.mul a K.zero))) h
  rw [K.add_neg, K.add_assoc, K.add_neg, add_zero'] at h2
  exact h2.symm

def cr (K : DiffField) : CommRing K.F where
  add := K.add
  add_assoc := K.add_assoc
  zero := K.zero
  zero_add := K.zero_add
  add_zero := add_zero' K
  nsmul := @nsmulRec K.F ⟨K.zero⟩ ⟨K.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := K.neg
  zsmul := @zsmulRec K.F ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec K.F ⟨K.zero⟩ ⟨K.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    show K.add (K.neg a) a = K.zero
    rw [K.add_comm]; exact K.add_neg a
  add_comm := K.add_comm
  mul := K.mul
  mul_assoc := K.mul_assoc
  one := K.one
  one_mul := K.one_mul
  mul_one a := by
    show K.mul a K.one = a
    rw [K.mul_comm]; exact K.one_mul a
  left_distrib := K.mul_add
  right_distrib a b c := by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.mul_add, K.mul_comm c, K.mul_comm c]
  zero_mul a := by
    show K.mul K.zero a = K.zero
    rw [K.mul_comm]; exact mul_zero' K a
  mul_zero := mul_zero' K
  mul_comm := K.mul_comm

theorem isF (K : DiffField) : @IsField K.F (cr K).toSemiring :=
  letI := cr K
  { exists_pair_ne := ⟨K.zero, K.one, fun h => K.one_ne_zero h.symm⟩
    mul_comm := K.mul_comm
    mul_inv_cancel := fun {a} h => ⟨K.inv a, K.mul_inv a h⟩ }

noncomputable instance fld (K : DiffField) : Field K.F :=
  @IsField.toField K.F (cr K).toRing (isF K)

section
variable (K : DiffField)

theorem e_add (a b : K.F) : K.add a b = a + b := rfl
theorem e_mul (a b : K.F) : K.mul a b = a * b := rfl
theorem e_neg (a : K.F) : K.neg a = -a := rfl
theorem e_zero : K.zero = 0 := rfl
theorem e_one : K.one = 1 := rfl
theorem e_inv (a : K.F) (h : a ≠ 0) : K.inv a = a⁻¹ :=
  (inv_eq_of_mul_eq_one_right (K.mul_inv a h)).symm
theorem e_inv0 (h0 : K.inv K.zero = K.zero) (a : K.F) : K.inv a = a⁻¹ := by
  by_cases h : a = 0
  · subst h; rw [inv_zero]; exact h0
  · exact e_inv K a h

theorem D_add' (a b : K.F) : K.D (a + b) = K.D a + K.D b := K.D_add a b
theorem D_mul' (a b : K.F) : K.D (a * b) = K.D a * b + a * K.D b := K.D_mul a b
theorem D_zero' : K.D 0 = 0 := by
  have h := D_add' K 0 0
  rw [add_zero] at h
  linear_combination -h
theorem D_one' : K.D 1 = 0 := by
  have h := D_mul' K 1 1
  rw [mul_one] at h
  linear_combination -h
theorem D_neg' (a : K.F) : K.D (-a) = -K.D a := by
  have h := D_add' K a (-a)
  rw [add_neg_cancel, D_zero'] at h
  linear_combination -h
theorem D_inv' (a : K.F) : K.D a⁻¹ = -K.D a * a⁻¹ ^ 2 := by
  by_cases h : a = 0
  · subst h; simp [D_zero']
  · have h1 := D_mul' K a a⁻¹
    rw [mul_inv_cancel₀ h, D_one'] at h1
    linear_combination (-a⁻¹) * h1 - K.D a⁻¹ * (mul_inv_cancel₀ h)
theorem D_sq' (a : K.F) : K.D (a ^ 2) = 2 * a * K.D a := by
  rw [pow_two, D_mul']; ring
theorem D_two' : K.D 2 = 0 := by
  rw [← one_add_one_eq_two, D_add', D_one', add_zero]
end

theorem part1 (L : DiffField) (a b r : L.F) (hr : r ≠ L.zero) :
    (IsODE2Sol L a b r ↔
        IsRiccatiSol L (normalFormR L a b)
          (L.add (divF L (L.D r) r) (divF L a (twoF L)))) := by
  have h2 : (1 + 1 : L.F) ≠ 0 := L.two_ne_zero
  have h4 : ((1 + 1) * (1 + 1) : L.F) ≠ 0 := mul_ne_zero h2 h2
  have hr' : r ≠ 0 := hr
  unfold IsODE2Sol IsRiccatiSol normalFormR subF divF fourF twoF
  simp only [e_add, e_mul, e_neg, e_zero, e_one]
  rw [e_inv L r hr', e_inv L _ h2, e_inv L _ h4]
  simp only [D_add', D_mul', D_inv', D_one', D_neg']
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr'
  have hi2 : (1 + 1) * (1 + 1 : L.F)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hi4 : ((1 + 1) * (1 + 1)) * ((1 + 1) * (1 + 1) : L.F)⁻¹ = 1 := mul_inv_cancel₀ h4
  set ri := r⁻¹
  set i2 := (1 + 1 : L.F)⁻¹
  set i4 := ((1 + 1) * (1 + 1) : L.F)⁻¹
  constructor
  · intro h
    linear_combination ri * h + a * L.D r * ri * hi2 +
      a ^ 2 * (-i2 ^ 2 * hi4 + i4 * (2 * i2 + 1) * hi2) - b * hri
  · intro h
    linear_combination r * h - r * (a * L.D r * ri * hi2 +
      a ^ 2 * (-i2 ^ 2 * hi4 + i4 * (2 * i2 + 1) * hi2) - b * hri) -
      (L.D (L.D r) + a * L.D r + b * r) * hri

theorem part2a (L : DiffField) (R : L.F) :
    ∀ z1 z2 : L.F,
        IsODE2Sol L L.zero (L.neg R) z1 →
        IsODE2Sol L L.zero (L.neg R) z2 →
        IsSym2Sol L R (L.mul z1 z2) := by
  intro z1 z2 h1 h2
  unfold IsODE2Sol at h1 h2
  unfold IsSym2Sol subF fourF twoF
  simp only [e_add, e_mul, e_neg, e_zero, e_one] at h1 h2 ⊢
  have f1 := congrArg L.D h1
  have f2 := congrArg L.D h2
  simp only [D_add', D_mul', D_neg', D_zero', D_one'] at f1 f2 ⊢
  linear_combination z2 * f1 + 3 * L.D z2 * h1 + 3 * L.D z1 * h2 + z1 * f2

theorem part2b (L : DiffField) (R : L.F) :
    ∀ P : L.F, IsSym2Sol L R P →
        L.D (wronskianSq L R P) = L.zero ∧
        ∀ W : L.F, P ≠ L.zero → L.mul W W = wronskianSq L R P → L.D W = L.zero →
          IsRiccatiSol L R (divF L (L.add (L.D P) W) (L.mul (twoF L) P)) ∧
          IsRiccatiSol L R (divF L (subF L (L.D P) W) (L.mul (twoF L) P)) := by
  intro P hS
  unfold IsSym2Sol subF fourF twoF at hS
  simp only [e_add, e_mul, e_neg, e_zero, e_one] at hS
  constructor
  · unfold wronskianSq subF fourF twoF
    simp only [e_add, e_mul, e_neg, e_zero, e_one, D_add', D_mul', D_neg', D_zero', D_one']
    linear_combination (-2 * P) * hS
  · intro W hP hW hDW
    have h2 : (1 + 1 : L.F) ≠ 0 := L.two_ne_zero
    have hP' : P ≠ 0 := hP
    have h2P : ((1 + 1) * P : L.F) ≠ 0 := mul_ne_zero h2 hP'
    unfold wronskianSq subF fourF twoF at hW
    unfold IsRiccatiSol divF subF twoF
    simp only [e_add, e_mul, e_neg, e_zero, e_one] at hW hDW ⊢
    rw [e_inv L _ h2P]
    have hip : ((1 + 1) * P) * ((1 + 1) * P : L.F)⁻¹ = 1 := mul_inv_cancel₀ h2P
    simp only [D_add', D_mul', D_neg', D_zero', D_one', D_inv']
    set ip := ((1 + 1) * P : L.F)⁻¹
    constructor
    · linear_combination ip * hDW + ip ^ 2 * hW - L.D (L.D P) * ip * hip +
        R * (2 * P * ip + 1) * hip
    · linear_combination -ip * hDW + ip ^ 2 * hW - L.D (L.D P) * ip * hip +
        R * (2 * P * ip + 1) * hip


def qN (K : DiffField) (g : K.F) (u : K.F × K.F) : K.F :=
  K.add (K.mul u.1 u.1) (K.neg (K.mul g (K.mul u.2 u.2)))

def qInv (K : DiffField) (g : K.F) (u : K.F × K.F) : K.F × K.F :=
  (K.mul u.1 (K.inv (qN K g u)), K.mul (K.neg u.2) (K.inv (qN K g u)))

noncomputable def qL (K : DiffField) (g : K.F) (hg : g ≠ K.zero)
    (hs : ∀ s : K.F, K.mul s s ≠ g) : DiffField where
  F := K.F × K.F
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add := qAdd K
  neg := qNeg K
  mul := qMul K g
  inv := qInv K g
  D := qDeriv K g
  add_assoc := by
    intros; simp only [qAdd, e_add, Prod.ext_iff]; constructor <;> ring
  add_comm := by
    intros; simp only [qAdd, e_add, Prod.ext_iff]; constructor <;> ring
  zero_add := by
    intros; simp only [qAdd, e_add, e_zero, Prod.ext_iff]; constructor <;> ring
  add_neg := by
    intros; simp only [qAdd, qNeg, e_add, e_neg, e_zero, Prod.ext_iff]; constructor <;> ring
  mul_assoc := by
    intros; simp only [qMul, e_add, e_mul, Prod.ext_iff]; constructor <;> ring
  mul_comm := by
    intros; simp only [qMul, e_add, e_mul, Prod.ext_iff]; constructor <;> ring
  one_mul := by
    intros; simp only [qMul, e_add, e_mul, e_zero, e_one, Prod.ext_iff]; constructor <;> ring
  mul_add := by
    intros; simp only [qMul, qAdd, e_add, e_mul, Prod.ext_iff]; constructor <;> ring
  mul_inv u hu := by
    obtain ⟨u1, u2⟩ := u
    have hN : u1 * u1 + -(g * (u2 * u2)) ≠ 0 := by
      intro hN0
      by_cases hq : u2 = 0
      · apply hu
        have h3 : u1 * u1 = 0 := by rw [hq] at hN0; linear_combination hN0
        have h1 : u1 = 0 := mul_self_eq_zero.mp h3
        rw [h1, hq]; rfl
      · apply hs (u1 * u2⁻¹)
        show u1 * u2⁻¹ * (u1 * u2⁻¹) = g
        field_simp
        linear_combination hN0
    simp only [qMul, qInv, qN, e_add, e_mul, e_neg, e_zero, e_one, Prod.ext_iff]
    rw [e_inv K _ hN]
    constructor
    · linear_combination mul_inv_cancel₀ hN
    · ring
  one_ne_zero h := K.one_ne_zero (congrArg Prod.fst h)
  two_ne_zero h := K.two_ne_zero (congrArg Prod.fst h)
  D_add := by
    intros; simp only [qAdd, qDeriv, e_add, e_mul, Prod.ext_iff, D_add']; constructor
    · trivial
    · ring
  D_mul u v := by
    have h2g : ((1 + 1) * g : K.F) ≠ 0 := mul_ne_zero K.two_ne_zero hg
    simp only [qAdd, qMul, qDeriv, divF, twoF, e_add, e_mul, e_neg, e_zero, e_one, Prod.ext_iff,
      D_add', D_mul']
    rw [e_inv K _ h2g]
    have hig := mul_inv_cancel₀ h2g
    constructor
    · linear_combination (-u.2 * v.2 * K.D g) * hig
    · ring

section
variable (K : DiffField) (g : K.F) (hg : g ≠ K.zero) (hs : ∀ s : K.F, K.mul s s ≠ g)
theorem qL_add (a b) : (qL K g hg hs).add a b = qAdd K a b := rfl
theorem qL_mul (a b) : (qL K g hg hs).mul a b = qMul K g a b := rfl
theorem qL_neg (a) : (qL K g hg hs).neg a = qNeg K a := rfl
theorem qL_D (a) : (qL K g hg hs).D a = qDeriv K g a := rfl
theorem qL_zero : (qL K g hg hs).zero = (K.zero, K.zero) := rfl
theorem qL_one : (qL K g hg hs).one = (K.one, K.zero) := rfl
end

theorem part3 (K : DiffField) (g : K.F) (hg : g ≠ K.zero) (hs : ∀ s : K.F, K.mul s s ≠ g) :
      ∃ L : DiffField,
        L.F = (K.F × K.F) ∧
        (∃ hF : L.F = (K.F × K.F),
          let cast := fun u : K.F × K.F => hF ▸ u
          cast (K.zero, K.zero) = L.zero ∧
          cast (K.one, K.zero) = L.one ∧
          (∀ u v, cast (qAdd K u v) = L.add (cast u) (cast v)) ∧
          (∀ u, cast (qNeg K u) = L.neg (cast u)) ∧
          (∀ u v, cast (qMul K g u v) = L.mul (cast u) (cast v)) ∧
          (∀ u, cast (qDeriv K g u) = L.D (cast u)) ∧
          (∀ a b r, IsODE2Sol L (cast a) (cast b) (cast r) ↔ IsCoupledODESol K g a b r)) ∧
        (∀ D' : K.F × K.F → K.F × K.F,
          (∀ u v, D' (qAdd K u v) = qAdd K (D' u) (D' v)) →
          (∀ u v, D' (qMul K g u v) = qAdd K (qMul K g (D' u) v) (qMul K g u (D' v))) →
          (∀ c, D' (c, K.zero) = (K.D c, K.zero)) →
          ∀ u, D' u = qDeriv K g u) := by
  refine ⟨qL K g hg hs, rfl, ⟨rfl, rfl, rfl, fun u v => rfl, fun u => rfl, fun u v => rfl,
    fun u => rfl, fun a b r => Prod.ext_iff⟩, ?_⟩
  intro D' hadd hmul hc u
  obtain ⟨u1, u2⟩ := u
  have h2 : (1 + 1 : K.F) ≠ 0 := K.two_ne_zero
  have h2g : ((1 + 1) * g : K.F) ≠ 0 := mul_ne_zero h2 hg
  have hee := hmul (K.zero, K.one) (K.zero, K.one)
  have hq : qMul K g (K.zero, K.one) (K.zero, K.one) = (g, K.zero) := by
    simp only [qMul, e_add, e_mul, e_zero, e_one, Prod.ext_iff]; constructor <;> ring
  rw [hq, hc] at hee
  have hdec : ((u1, u2) : K.F × K.F) =
      qAdd K (u1, K.zero) (qMul K g (u2, K.zero) (K.zero, K.one)) := by
    simp only [qAdd, qMul, e_add, e_mul, e_zero, e_one, Prod.ext_iff]; constructor <;> ring
  rw [hdec, hadd, hmul, hc, hc]
  generalize D' (K.zero, K.one) = p at hee ⊢
  obtain ⟨α, β⟩ := p
  simp only [qAdd, qMul, qDeriv, divF, twoF, e_add, e_mul, e_neg, e_zero, e_one, Prod.ext_iff,
    D_add', D_mul', D_zero', D_one'] at hee ⊢
  rw [e_inv K _ h2g]
  obtain ⟨h1, h0⟩ := hee
  have hα : α = 0 := by
    have h3 : (1 + 1) * α = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h h2
    · exact h
  have hig := mul_inv_cancel₀ h2g
  subst hα
  constructor
  · ring
  · linear_combination (-u2 * β) * hig - u2 * ((1 + 1) * g)⁻¹ * h1

theorem part4 (K : DiffField) (x : K.F) (hx : x ≠ K.zero) (hD : K.D x = K.one)
    (hs : ∀ s : K.F, K.mul s s ≠ x) (h0 : K.inv K.zero = K.zero) :
      ∃ (L : DiffField) (hF : L.F = (K.F × K.F)),
        let cast := fun u : K.F × K.F => hF ▸ u
        (∀ u v, cast (qMul K x u v) = L.mul (cast u) (cast v)) ∧
        (∀ u, cast (qDeriv K x u) = L.D (cast u)) ∧
        let invX := K.inv x
        let x2 := K.mul x x
        let R1 : K.F × K.F := (invX, K.neg (divF K K.one (K.mul (twoF K) x2)))
        let w1 : K.F × K.F := (K.zero, invX)
        let sixteen := K.mul (fourF K) (fourF K)
        let three := K.add (twoF K) K.one
        let R2 : K.F × K.F := (subF K invX (divF K three (K.mul sixteen x2)), K.zero)
        let P2 : K.F × K.F := (K.zero, K.one)
        let wp : K.F × K.F := (divF K K.one (K.mul (fourF K) x), invX)
        let wm : K.F × K.F := (divF K K.one (K.mul (fourF K) x), K.neg invX)
        R1.2 ≠ K.zero ∧
        w1.2 ≠ K.zero ∧
        IsRiccatiSol L (cast R1) (cast w1) ∧
        P2.2 ≠ K.zero ∧
        IsSym2Sol L (cast R2) (cast P2) ∧
        wronskianSq L (cast R2) (cast P2) = cast (fourF K, K.zero) ∧
        cast (fourF K, K.zero) ≠ L.zero ∧
        wp ≠ wm ∧
        IsRiccatiSol L (cast R2) (cast wp) ∧
        IsRiccatiSol L (cast R2) (cast wm) := by
  refine ⟨qL K x hx hs, rfl, fun u v => rfl, fun u => rfl, ?_⟩
  dsimp only
  have hx' : x ≠ 0 := hx
  have h2 : (1 + 1 : K.F) ≠ 0 := K.two_ne_zero
  have h2' : (2 : K.F) ≠ 0 := by rwa [one_add_one_eq_two] at h2
  have hD' : K.D x = 1 := hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [IsRiccatiSol, IsSym2Sol, wronskianSq, subF, divF, fourF, twoF]
  all_goals try dsimp only [qL]
  all_goals try simp only [qAdd, qMul, qDeriv, qNeg, divF, twoF, fourF, e_add, e_mul, e_neg, e_zero, e_one,
    e_inv0 K h0, Prod.ext_iff, D_add', D_mul', D_neg', D_inv', D_zero', D_one', hD', ne_eq, D_sq']
  · simp [h2, h2', hx']
  · simp [hx']
  · constructor <;> (try field_simp) <;> ring
  · exact one_ne_zero
  · constructor <;> (try field_simp) <;> ring
  · constructor <;> (try field_simp) <;> ring
  · simp [h2, h2']
  · rintro ⟨-, h⟩
    have h3 : (2 : K.F) * x⁻¹ = 0 := by linear_combination h
    rcases mul_eq_zero.mp h3 with h' | h'
    · exact h2' h'
    · exact inv_ne_zero hx' h'
  · constructor <;> (try field_simp) <;> ring
  · constructor <;> (try field_simp) <;> ring


noncomputable def gpoly : Polynomial ℚ →+* DualNumber (RatFunc ℚ) :=
  Polynomial.eval₂RingHom (algebraMap ℚ (DualNumber (RatFunc ℚ)))
    (TrivSqZeroExt.inl RatFunc.X + DualNumber.eps)

theorem fst_gpoly (p : Polynomial ℚ) :
    (gpoly p).fst = algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
  have h : ((TrivSqZeroExt.fstHom ℚ (RatFunc ℚ) (RatFunc ℚ)).toRingHom.comp gpoly) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [gpoly]
    · simp [gpoly]
  exact RingHom.congr_fun h p

theorem hunit : ∀ y : nonZeroDivisors (Polynomial ℚ), IsUnit (gpoly y) := by
  intro y
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_gpoly]
  exact isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2)

noncomputable def phi : RatFunc ℚ →+* DualNumber (RatFunc ℚ) :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial ℚ)) hunit

theorem fst_phi (a : RatFunc ℚ) : (phi a).fst = a := by
  have h : ((TrivSqZeroExt.fstHom ℚ (RatFunc ℚ) (RatFunc ℚ)).toRingHom.comp phi) =
      RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
    refine RingHom.ext fun p => ?_
    simp [phi, IsLocalization.lift_eq, fst_gpoly]
  exact RingHom.congr_fun h a

noncomputable def Dq (a : RatFunc ℚ) : RatFunc ℚ := (phi a).snd

theorem Dq_add (a b : RatFunc ℚ) : Dq (a + b) = Dq a + Dq b := by
  simp [Dq, map_add]

theorem Dq_mul (a b : RatFunc ℚ) : Dq (a * b) = Dq a * b + a * Dq b := by
  simp only [Dq, map_mul, TrivSqZeroExt.snd_mul, fst_phi, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

theorem Dq_X : Dq RatFunc.X = 1 := by
  rw [Dq, ← RatFunc.algebraMap_X, phi, IsLocalization.lift_eq]
  simp [gpoly]

noncomputable def Kq : DiffField where
  F := RatFunc ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  D := Dq
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_add := mul_add
  mul_inv := fun _ h => mul_inv_cancel₀ h
  one_ne_zero := one_ne_zero
  two_ne_zero := by
    show (1 : RatFunc ℚ) + 1 ≠ 0
    norm_num
  D_add := Dq_add
  D_mul := Dq_mul

theorem nsq (s : RatFunc ℚ) : s * s ≠ RatFunc.X := by
  intro h
  have hs : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact RatFunc.X_ne_zero h.symm
  have h3 := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_mul hs hs, RatFunc.intDegree_X] at h3
  omega

end OMA.P_mo_336945

theorem OMA.solution : type_of% @OMA.S_mo_336945.main :=
  ⟨fun L a b r hr => OMA.P_mo_336945.part1 L a b r hr,
   fun L R => ⟨OMA.P_mo_336945.part2a L R, OMA.P_mo_336945.part2b L R⟩,
   fun K g hg hs => OMA.P_mo_336945.part3 K g hg hs,
   ⟨OMA.P_mo_336945.Kq, (RatFunc.X : RatFunc ℚ), RatFunc.X_ne_zero, OMA.P_mo_336945.Dq_X,
    OMA.P_mo_336945.nsq,
    OMA.P_mo_336945.part4 OMA.P_mo_336945.Kq (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
      OMA.P_mo_336945.Dq_X OMA.P_mo_336945.nsq (inv_zero : (0 : RatFunc ℚ)⁻¹ = 0)⟩⟩
