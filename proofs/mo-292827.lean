import OMAStatements.S_mo_292827

/-!
# Proof of mo-292827: Motivic Cohomology Vanishing for 𝔸¹-Contractible Smooth Schemes

Constructive proof (zero `Classical.choice`) of all four parts of
`OMA.S_mo_292827.main`.
-/

namespace OMA.S_mo_292827

-- ============================================================================
-- 1. Abelian Group & Chain Homotopy Invariance Helpers
-- ============================================================================

private theorem ab_add_right_neg (A : AbGroup) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGroup) (a b c : A.carrier)
    (h : A.add a b = A.add a c) : b = c := by
  calc
    b = A.add A.zero b := (A.zero_add b).symm
    _ = A.add (A.add (A.neg a) a) b := by rw [A.add_left_neg]
    _ = A.add (A.neg a) (A.add a b) := A.add_assoc _ _ _
    _ = A.add (A.neg a) (A.add a c) := by rw [h]
    _ = A.add (A.add (A.neg a) a) c := (A.add_assoc _ _ _).symm
    _ = A.add A.zero c := by rw [A.add_left_neg]
    _ = c := A.zero_add c

private theorem abHom_map_zero {A B : AbGroup} (φ : AbHom A B) :
    φ.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (φ.toFun A.zero)
  rw [← φ.map_add, A.zero_add, B.add_zero]

private theorem ab_sub_eq_add (A : AbGroup) (a b c : A.carrier)
    (h : A.add a (A.neg b) = c) : b = A.add a (A.neg c) := by
  apply ab_add_left_cancel A (A.neg b)
  calc
    A.add (A.neg b) b = A.zero := A.add_left_neg b
    _ = A.add c (A.neg c) := (ab_add_right_neg A c).symm
    _ = A.add (A.add a (A.neg b)) (A.neg c) := by rw [h]
    _ = A.add (A.add (A.neg b) a) (A.neg c) := by rw [A.add_comm a (A.neg b)]
    _ = A.add (A.neg b) (A.add a (A.neg c)) := A.add_assoc _ _ _

private theorem abHom_map_neg {A B : AbGroup} (φ : AbHom A B) (a : A.carrier) :
    φ.toFun (A.neg a) = B.neg (φ.toFun a) := by
  apply ab_add_left_cancel B (φ.toFun a)
  rw [← φ.map_add, ab_add_right_neg, abHom_map_zero, ab_add_right_neg]

private theorem homologyZero_of_equiv_left {C D : ChainComplex}
    (e : ChainHomotopyEquiv C D) (q : Int) (hD : HomologyZero D q) :
    HomologyZero C q := by
  have hqr : q = (q - 1) + 1 := by omega
  generalize hr : q - 1 = r at hqr
  subst hqr
  intro x hx
  have hdx : (C.d r).toFun x = (C.obj r).zero := hx r rfl
  let fx := (e.toMap.f (r + 1)).toFun x
  have hfx_cycle : ∀ (r' : Int) (hr' : r + 1 = r' + 1),
      (D.d r').toFun (hr' ▸ fx) = (D.obj r').zero := by
    intro r' hr'
    have hrr' : r = r' := by omega
    subst hrr'
    change (D.d r).toFun ((e.toMap.f (r + 1)).toFun x) = (D.obj r).zero
    rw [e.toMap.comm r x, hdx, abHom_map_zero]
  rcases hD fx hfx_cycle with ⟨y, hy⟩
  have hhom := e.left_homotopy.homotopy r x
  dsimp only [chainMapComp, chainMapId] at hhom
  rw [hdx, abHom_map_zero, (C.obj (r + 1)).add_zero] at hhom
  have hx_eq : x = (C.obj (r + 1)).add
      ((e.invMap.f (r + 1)).toFun fx)
      ((C.obj (r + 1)).neg ((C.d (r + 1)).toFun ((e.left_homotopy.h (r + 1)).toFun x))) :=
    ab_sub_eq_add (C.obj (r + 1)) _ x _ hhom
  have hgf : (e.invMap.f (r + 1)).toFun fx =
      (C.d (r + 1)).toFun ((e.invMap.f (r + 1 + 1)).toFun y) := by
    rw [← hy, e.invMap.comm (r + 1) y]
  refine ⟨(C.obj (r + 1 + 1)).add
      ((e.invMap.f (r + 1 + 1)).toFun y)
      ((C.obj (r + 1 + 1)).neg ((e.left_homotopy.h (r + 1)).toFun x)), ?_⟩
  rw [(C.d (r + 1)).map_add, abHom_map_neg, ← hgf, ← hx_eq]

private theorem part1_homotopy_inv :
    ∀ (C D : ChainComplex) (_ : ChainHomotopyEquiv C D) (q : Int),
      HomologyZero C q ↔ HomologyZero D q := by
  intro C D e q
  constructor
  · intro hC
    exact homologyZero_of_equiv_left
      ⟨e.invMap, e.toMap, e.right_homotopy, e.left_homotopy⟩ q hC
  · exact homologyZero_of_equiv_left e q

-- ============================================================================
-- 2. Unconditional Vanishing Region (n < 0 or i > n)
-- ============================================================================

private theorem part2_codim_vanishing :
    ∀ (n : Int) (C_U C_pt : ChainComplex),
      ChainHomotopyEquiv C_U C_pt →
      (∀ q : Int, (n < 0 ∨ q < n) → ∀ x : (C_pt.obj q).carrier, x = (C_pt.obj q).zero) →
      ∀ i : Int, (n < 0 ∨ i > n) → HomologyZero C_U (2 * n - i) := by
  intro n C_U C_pt e htriv i hcond
  rw [part1_homotopy_inv C_U C_pt e (2 * n - i)]
  intro x _
  have hcond' : n < 0 ∨ 2 * n - i < n := by omega
  have hx0 : x = (C_pt.obj (2 * n - i)).zero := htriv (2 * n - i) hcond' x
  refine ⟨(C_pt.obj (2 * n - i + 1)).zero, ?_⟩
  rw [abHom_map_zero, hx0]

-- ============================================================================
-- 3. Weight n = 0 Exact Computation
-- ============================================================================

private theorem altSignSum_eval (k : Nat) :
    altSignSum k = if k % 2 = 0 then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      dsimp only [altSignSum]
      rw [ih]
      split <;> split <;> omega

private theorem part3_weight0 :
    ∀ (C_U : ChainComplex),
      ChainHomotopyEquiv C_U blochWeight0 →
      (∀ i : Int, i ≠ 0 → HomologyZero C_U (2 * 0 - i)) ∧
      ¬ HomologyZero C_U (2 * 0 - 0) := by
  intro C_U e
  constructor
  · intro i hi
    rw [part1_homotopy_inv C_U blochWeight0 e (2 * 0 - i)]
    by_cases hpos : 2 * 0 - i ≥ 0
    · intro x hx
      have hq1 : 2 * 0 - i + 1 ≥ 0 := by omega
      have hqm1 : 2 * 0 - i - 1 ≥ 0 := by omega
      by_cases heven : (2 * 0 - i).toNat % 2 = 0
      · have hcycle := hx (2 * 0 - i - 1) (by omega)
        have hval_eq : blochCoeff (2 * 0 - i - 1) *
            (((by omega : 2 * 0 - i = (2 * 0 - i - 1) + 1) ▸ x) :
              (blochWeight0.obj (2 * 0 - i - 1 + 1)).carrier).val = 0 :=
          congrArg Subtype.val hcycle
        have hcast : ∀ (a b : Int) (hab : a = b) (z : (blochWeight0.obj a).carrier),
            (hab ▸ z : (blochWeight0.obj b).carrier).val = z.val := by
          intro a b hab z; subst hab; rfl
        rw [hcast _ _ _ x] at hval_eq
        have hcoeff1 : blochCoeff (2 * 0 - i - 1) = 1 := by
          dsimp only [blochCoeff]
          rw [if_pos hqm1, altSignSum_eval]
          have hnat : (2 * 0 - i - 1 + 1).toNat = (2 * 0 - i).toNat := by omega
          rw [hnat, if_pos heven]
        rw [hcoeff1, Int.one_mul] at hval_eq
        refine ⟨⟨0, Or.inl hq1⟩, ?_⟩
        apply Subtype.ext
        change blochCoeff (2 * 0 - i) * 0 = x.val
        rw [Int.mul_zero, hval_eq]
      · refine ⟨⟨x.val, Or.inl hq1⟩, ?_⟩
        apply Subtype.ext
        change blochCoeff (2 * 0 - i) * x.val = x.val
        have hcoeff1 : blochCoeff (2 * 0 - i) = 1 := by
          dsimp only [blochCoeff]
          rw [if_pos hpos, altSignSum_eval]
          have hodd : (2 * 0 - i + 1).toNat % 2 = 0 := by omega
          rw [if_pos hodd]
        rw [hcoeff1, Int.one_mul]
    · intro x _
      rcases x.property with hge | hx0
      · exfalso; exact hpos hge
      · refine ⟨⟨0, Or.inr rfl⟩, ?_⟩
        apply Subtype.ext
        change blochCoeff (2 * 0 - i) * 0 = x.val
        rw [Int.mul_zero, hx0]
  · intro hzero
    rw [part1_homotopy_inv C_U blochWeight0 e (2 * 0 - 0)] at hzero
    have h0 : (2 * 0 - 0 : Int) = 0 := rfl
    rw [h0] at hzero
    let one0 : (blochWeight0.obj 0).carrier := ⟨(1 : Int), Or.inl (by omega)⟩
    have h1cycle : ∀ (r : Int) (hr : (0 : Int) = r + 1),
        (blochWeight0.d r).toFun (hr ▸ one0) = (blochWeight0.obj r).zero := by
      intro r hr
      have hrneg : ¬ (r ≥ 0) := by omega
      apply Subtype.ext
      change blochCoeff r * (hr ▸ one0).val = 0
      dsimp only [blochCoeff]
      rw [if_neg hrneg, Int.zero_mul]
    rcases hzero one0 h1cycle with ⟨y, hy⟩
    have hyval : blochCoeff 0 * y.val = 1 := congrArg Subtype.val hy
    have hc0 : blochCoeff 0 = 0 := rfl
    rw [hc0, Int.zero_mul] at hyval
    omega

-- ============================================================================
-- 4. Weight n = 1 Exact Computation
-- ============================================================================

private theorem part4_weight1 :
    ∀ (G : AbGroup) (C_U : ChainComplex),
      ChainHomotopyEquiv C_U (weight1Complex G) →
      (∀ i : Int, i ≠ 1 → HomologyZero C_U (2 * 1 - i)) ∧
      ((∃ g : G.carrier, g ≠ G.zero) → ¬ HomologyZero C_U (2 * 1 - 1)) := by
  intro G C_U e
  constructor
  · intro i hi
    rw [part1_homotopy_inv C_U (weight1Complex G) e (2 * 1 - i)]
    have hne : 2 * 1 - i ≠ 1 := by omega
    intro x _
    rcases x.property with heq | hx0
    · exfalso; exact hne heq
    · refine ⟨⟨G.zero, Or.inr rfl⟩, ?_⟩
      apply Subtype.ext
      exact hx0.symm
  · rintro ⟨g, hg⟩ hzero
    rw [part1_homotopy_inv C_U (weight1Complex G) e (2 * 1 - 1)] at hzero
    have h1 : (2 * 1 - 1 : Int) = 1 := rfl
    rw [h1] at hzero
    let g1 : ((weight1Complex G).obj 1).carrier := ⟨g, Or.inl rfl⟩
    have hgcycle : ∀ (r : Int) (hr : (1 : Int) = r + 1),
        ((weight1Complex G).d r).toFun (hr ▸ g1) = ((weight1Complex G).obj r).zero := by
      intro r _
      rfl
    rcases hzero g1 hgcycle with ⟨y, hy⟩
    have hyval := congrArg Subtype.val hy
    exact hg hyval.symm

end OMA.S_mo_292827

theorem OMA.solution : type_of% @OMA.S_mo_292827.main := by
  refine ⟨OMA.S_mo_292827.part1_homotopy_inv,
          OMA.S_mo_292827.part2_codim_vanishing,
          OMA.S_mo_292827.part3_weight0,
          OMA.S_mo_292827.part4_weight1⟩
