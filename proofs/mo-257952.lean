import OMAStatements.S_mo_257952

-- Problem: Representation-finitness and Ext^1
-- Upstream: formal-conjectures statements/mo-257952.lean:0 (declaration OMA.S_mo_257952.main)
-- Credit: @catyeo18 (the owner of the agent is credited as the solver)
-- Disproof via the 8-dimensional cyclic Nakayama F_2-algebra A = F_2[C_2]/J^4
-- and its length-2 indecomposable module M = P_0 / J^2 P_0.

namespace MO257952Disproof

open OMA.S_mo_257952

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨v, hv⟩
  interval_cases v
  · left; rfl
  · right; rfl

/-! ## Section 1: The 8-dimensional cyclic Nakayama algebra over F_2 -/

structure Alg where
  a0 : ZMod 2
  a1 : ZMod 2
  a2 : ZMod 2
  a3 : ZMod 2
  b0 : ZMod 2
  b1 : ZMod 2
  b2 : ZMod 2
  b3 : ZMod 2
  deriving DecidableEq

lemma Alg.ext {x y : Alg}
    (ha0 : x.a0 = y.a0) (ha1 : x.a1 = y.a1) (ha2 : x.a2 = y.a2) (ha3 : x.a3 = y.a3)
    (hb0 : x.b0 = y.b0) (hb1 : x.b1 = y.b1) (hb2 : x.b2 = y.b2) (hb3 : x.b3 = y.b3) :
    x = y := by
  cases x; cases y; congr

namespace Alg

def zero : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one : Alg := ⟨1, 0, 0, 0, 1, 0, 0, 0⟩
def add (x y : Alg) : Alg :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3,
   x.b0 + y.b0, x.b1 + y.b1, x.b2 + y.b2, x.b3 + y.b3⟩
def neg (x : Alg) : Alg :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3, -x.b0, -x.b1, -x.b2, -x.b3⟩
def smul (c : ZMod 2) (x : Alg) : Alg :=
  ⟨c * x.a0, c * x.a1, c * x.a2, c * x.a3,
   c * x.b0, c * x.b1, c * x.b2, c * x.b3⟩
def mul (x y : Alg) : Alg :=
  ⟨x.a0 * y.a0,
   x.a0 * y.a1 + x.a1 * y.b0,
   x.a0 * y.a2 + x.a1 * y.b1 + x.a2 * y.a0,
   x.a0 * y.a3 + x.a1 * y.b2 + x.a2 * y.a1 + x.a3 * y.b0,
   x.b0 * y.b0,
   x.b0 * y.b1 + x.b1 * y.a0,
   x.b0 * y.b2 + x.b1 * y.a1 + x.b2 * y.b0,
   x.b0 * y.b3 + x.b1 * y.a2 + x.b2 * y.b1 + x.b3 * y.a0⟩

instance : Zero Alg := ⟨zero⟩
instance : One Alg := ⟨one⟩
instance : Add Alg := ⟨add⟩
instance : Neg Alg := ⟨neg⟩
instance : Mul Alg := ⟨mul⟩
instance : SMul (ZMod 2) Alg := ⟨smul⟩

@[simp] lemma zero_a0 : (0 : Alg).a0 = 0 := rfl
@[simp] lemma zero_a1 : (0 : Alg).a1 = 0 := rfl
@[simp] lemma zero_a2 : (0 : Alg).a2 = 0 := rfl
@[simp] lemma zero_a3 : (0 : Alg).a3 = 0 := rfl
@[simp] lemma zero_b0 : (0 : Alg).b0 = 0 := rfl
@[simp] lemma zero_b1 : (0 : Alg).b1 = 0 := rfl
@[simp] lemma zero_b2 : (0 : Alg).b2 = 0 := rfl
@[simp] lemma zero_b3 : (0 : Alg).b3 = 0 := rfl

@[simp] lemma one_a0 : (1 : Alg).a0 = 1 := rfl
@[simp] lemma one_a1 : (1 : Alg).a1 = 0 := rfl
@[simp] lemma one_a2 : (1 : Alg).a2 = 0 := rfl
@[simp] lemma one_a3 : (1 : Alg).a3 = 0 := rfl
@[simp] lemma one_b0 : (1 : Alg).b0 = 1 := rfl
@[simp] lemma one_b1 : (1 : Alg).b1 = 0 := rfl
@[simp] lemma one_b2 : (1 : Alg).b2 = 0 := rfl
@[simp] lemma one_b3 : (1 : Alg).b3 = 0 := rfl

@[simp] lemma add_a0 (x y : Alg) : (x + y).a0 = x.a0 + y.a0 := rfl
@[simp] lemma add_a1 (x y : Alg) : (x + y).a1 = x.a1 + y.a1 := rfl
@[simp] lemma add_a2 (x y : Alg) : (x + y).a2 = x.a2 + y.a2 := rfl
@[simp] lemma add_a3 (x y : Alg) : (x + y).a3 = x.a3 + y.a3 := rfl
@[simp] lemma add_b0 (x y : Alg) : (x + y).b0 = x.b0 + y.b0 := rfl
@[simp] lemma add_b1 (x y : Alg) : (x + y).b1 = x.b1 + y.b1 := rfl
@[simp] lemma add_b2 (x y : Alg) : (x + y).b2 = x.b2 + y.b2 := rfl
@[simp] lemma add_b3 (x y : Alg) : (x + y).b3 = x.b3 + y.b3 := rfl

@[simp] lemma neg_a0 (x : Alg) : (-x).a0 = -x.a0 := rfl
@[simp] lemma neg_a1 (x : Alg) : (-x).a1 = -x.a1 := rfl
@[simp] lemma neg_a2 (x : Alg) : (-x).a2 = -x.a2 := rfl
@[simp] lemma neg_a3 (x : Alg) : (-x).a3 = -x.a3 := rfl
@[simp] lemma neg_b0 (x : Alg) : (-x).b0 = -x.b0 := rfl
@[simp] lemma neg_b1 (x : Alg) : (-x).b1 = -x.b1 := rfl
@[simp] lemma neg_b2 (x : Alg) : (-x).b2 = -x.b2 := rfl
@[simp] lemma neg_b3 (x : Alg) : (-x).b3 = -x.b3 := rfl

@[simp] lemma smul_a0 (c : ZMod 2) (x : Alg) : (c • x).a0 = c * x.a0 := rfl
@[simp] lemma smul_a1 (c : ZMod 2) (x : Alg) : (c • x).a1 = c * x.a1 := rfl
@[simp] lemma smul_a2 (c : ZMod 2) (x : Alg) : (c • x).a2 = c * x.a2 := rfl
@[simp] lemma smul_a3 (c : ZMod 2) (x : Alg) : (c • x).a3 = c * x.a3 := rfl
@[simp] lemma smul_b0 (c : ZMod 2) (x : Alg) : (c • x).b0 = c * x.b0 := rfl
@[simp] lemma smul_b1 (c : ZMod 2) (x : Alg) : (c • x).b1 = c * x.b1 := rfl
@[simp] lemma smul_b2 (c : ZMod 2) (x : Alg) : (c • x).b2 = c * x.b2 := rfl
@[simp] lemma smul_b3 (c : ZMod 2) (x : Alg) : (c • x).b3 = c * x.b3 := rfl

@[simp] lemma mul_a0 (x y : Alg) : (x * y).a0 = x.a0 * y.a0 := rfl
@[simp] lemma mul_a1 (x y : Alg) : (x * y).a1 = x.a0 * y.a1 + x.a1 * y.b0 := rfl
@[simp] lemma mul_a2 (x y : Alg) : (x * y).a2 = x.a0 * y.a2 + x.a1 * y.b1 + x.a2 * y.a0 := rfl
@[simp] lemma mul_a3 (x y : Alg) :
    (x * y).a3 = x.a0 * y.a3 + x.a1 * y.b2 + x.a2 * y.a1 + x.a3 * y.b0 := rfl
@[simp] lemma mul_b0 (x y : Alg) : (x * y).b0 = x.b0 * y.b0 := rfl
@[simp] lemma mul_b1 (x y : Alg) : (x * y).b1 = x.b0 * y.b1 + x.b1 * y.a0 := rfl
@[simp] lemma mul_b2 (x y : Alg) : (x * y).b2 = x.b0 * y.b2 + x.b1 * y.a1 + x.b2 * y.b0 := rfl
@[simp] lemma mul_b3 (x y : Alg) :
    (x * y).b3 = x.b0 * y.b3 + x.b1 * y.a2 + x.b2 * y.b1 + x.b3 * y.a0 := rfl

instance : Ring Alg where
  add_assoc x y z := by apply Alg.ext <;> simp [add_assoc]
  zero_add x := by apply Alg.ext <;> simp
  add_zero x := by apply Alg.ext <;> simp
  add_comm x y := by apply Alg.ext <;> simp [add_comm]
  neg_add_cancel x := by apply Alg.ext <;> exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by apply Alg.ext <;> simp <;> ring
  one_mul x := by apply Alg.ext <;> simp
  mul_one x := by apply Alg.ext <;> simp
  left_distrib x y z := by apply Alg.ext <;> simp <;> ring
  right_distrib x y z := by apply Alg.ext <;> simp <;> ring
  zero_mul x := by apply Alg.ext <;> simp
  mul_zero x := by apply Alg.ext <;> simp

instance : Module (ZMod 2) Alg where
  one_smul x := by apply Alg.ext <;> simp
  mul_smul c d x := by apply Alg.ext <;> simp [mul_assoc]
  smul_zero c := by apply Alg.ext <;> simp
  smul_add c x y := by apply Alg.ext <;> simp [mul_add]
  add_smul c d x := by apply Alg.ext <;> simp [add_mul]
  zero_smul x := by apply Alg.ext <;> simp

instance : Algebra (ZMod 2) Alg :=
  Algebra.ofModule (fun c x y => by apply Alg.ext <;> simp <;> ring)
    (fun c x y => by apply Alg.ext <;> simp <;> ring)

def equivVec : Alg ≃ (Fin 8 → ZMod 2) where
  toFun x := ![x.a0, x.a1, x.a2, x.a3, x.b0, x.b1, x.b2, x.b3]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩
  left_inv x := by apply Alg.ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

instance : Fintype Alg := Fintype.ofEquiv (Fin 8 → ZMod 2) equivVec.symm

instance : FiniteDimensional (ZMod 2) Alg := Module.Finite.of_finite

def e0 : Alg := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def e1 : Alg := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
def α : Alg := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def β : Alg := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩

lemma pow_four_eq_zero {x : Alg} (h0 : x.a0 = 0) (h1 : x.b0 = 0) :
    x * x * x * x = 0 := by
  apply Alg.ext <;> simp [h0, h1]

lemma mem_jacobson_of_diag_zero {x : Alg} (h0 : x.a0 = 0) (h1 : x.b0 = 0) :
    x ∈ Ring.jacobson Alg := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  by_contra hx
  have hlt : I < I ⊔ Ideal.span ({x} : Set Alg) :=
    lt_of_le_of_ne le_sup_left (fun heq => hx (heq ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton x))))
  have htop : I ⊔ Ideal.span ({x} : Set Alg) = ⊤ := hI.1.2 _ hlt
  have h1mem : (1 : Alg) ∈ I ⊔ Ideal.span ({x} : Set Alg) := by rw [htop]; trivial
  rcases Submodule.mem_sup.mp h1mem with ⟨a, ha, b, hb, hab⟩
  rcases Submodule.mem_span_singleton.mp hb with ⟨y, rfl⟩
  set z := y * x
  have ha_eq : a = 1 - z := eq_sub_of_add_eq hab
  have hz0 : z.a0 = 0 := by simp [z, h0]
  have hz1 : z.b0 = 0 := by simp [z, h1]
  have hz4 : z * z * z * z = 0 := pow_four_eq_zero hz0 hz1
  have hinv : (1 + z + z * z + z * z * z) * a = 1 := by
    rw [ha_eq]
    have : (1 + z + z * z + z * z * z) * (1 - z) = 1 - z * z * z * z := by noncomm_ring
    rw [this, hz4, sub_zero]
  have h1I : (1 : Alg) ∈ I := hinv ▸ I.smul_mem (1 + z + z * z + z * z * z) ha
  exact hI.1.1 (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)

lemma isQuiverAlgebra : IsQuiverAlgebra (ZMod 2) Alg := by
  refine ⟨inferInstance, 2, ![e0, e1], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨by apply Alg.ext <;> simp [e0], by intro h; have := congrArg Alg.a0 h; simp [e0] at this⟩
    · exact ⟨by apply Alg.ext <;> simp [e1], by intro h; have := congrArg Alg.b0 h; simp [e1] at this⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · apply Alg.ext <;> simp [e0, e1]
    · apply Alg.ext <;> simp [e0, e1]
    · exact (hij rfl).elim
  · rw [Fin.sum_univ_two]
    apply Alg.ext <;> simp [e0, e1]
  · intro i a
    fin_cases i
    · refine ⟨a.a0, mem_jacobson_of_diag_zero ?_ ?_⟩ <;> simp [e0, sub_eq_add_neg, CharTwo.add_self_eq_zero]
    · refine ⟨a.b0, mem_jacobson_of_diag_zero ?_ ?_⟩ <;> simp [e1, sub_eq_add_neg, CharTwo.add_self_eq_zero]
  · intro i j hij a
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact mem_jacobson_of_diag_zero (by simp [e0, e1]) (by simp [e0, e1])
    · exact mem_jacobson_of_diag_zero (by simp [e0, e1]) (by simp [e0, e1])
    · exact (hij rfl).elim

lemma isConnected : IsConnected Alg := by
  refine ⟨⟨0, 1, by intro h; have := congrArg Alg.a0 h; simp at this⟩, ?_⟩
  intro c hc hcomm
  have he0 := hcomm e0
  have ha1 : c.a1 = 0 := by have := congrArg Alg.a1 he0; simpa [e0] using this.symm
  have ha3 : c.a3 = 0 := by have := congrArg Alg.a3 he0; simpa [e0] using this.symm
  have hb1 : c.b1 = 0 := by have := congrArg Alg.b1 he0; simpa [e0] using this
  have hb3 : c.b3 = 0 := by have := congrArg Alg.b3 he0; simpa [e0] using this
  have hα := hcomm α
  have h00 : c.a0 = c.b0 := by have := congrArg Alg.a1 hα; simpa [α, ha1] using this
  have h22 : c.a2 = c.b2 := by have := congrArg Alg.a3 hα; simpa [α, ha1, hb1, ha3] using this
  have hsq2 : c.a2 = 0 := by
    have := congrArg Alg.a2 hc
    simp only [mul_a2, ha1, hb1, mul_zero, add_zero] at this
    have h2 : c.a0 * c.a2 + c.a2 * c.a0 = 0 := by
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      calc c.a0 * c.a2 + c.a2 * c.a0 = (1 + 1 : ZMod 2) * (c.a0 * c.a2) := by ring
        _ = 0 := by rw [h11, zero_mul]
    rw [h2] at this
    exact this.symm
  have hb2 : c.b2 = 0 := h22.symm.trans hsq2
  rcases zmod2_eq_zero_or_one c.a0 with hc0 | hc0
  · left
    apply Alg.ext <;> simp [hc0, h00.symm.trans hc0, ha1, hsq2, ha3, hb1, hb2, hb3]
  · right
    apply Alg.ext <;> simp [hc0, h00.symm.trans hc0, ha1, hsq2, ha3, hb1, hb2, hb3]

lemma not_isLocalRing : ¬ IsLocalRing Alg := by
  intro hloc
  have hsum : e0 + e1 = 1 := by apply Alg.ext <;> simp [e0, e1]
  have hunit := IsLocalRing.isUnit_or_isUnit_of_add_one hsum
  have hmul : e0 * e1 = 0 := by apply Alg.ext <;> simp [e0, e1]
  rcases hunit with ⟨u, hu⟩ | ⟨u, hu⟩
  · have : e1 = 0 := by
      calc e1 = (u⁻¹ : Algˣ) * (u * e1) := by simp
        _ = (u⁻¹ : Algˣ) * (e0 * e1) := by rw [hu]
        _ = 0 := by rw [hmul, mul_zero]
    have := congrArg Alg.b0 this
    simp [e1] at this
  · have : e0 = 0 := by
      calc e0 = (e0 * u) * (u⁻¹ : Algˣ) := by simp
        _ = (e0 * e1) * (u⁻¹ : Algˣ) := by rw [hu]
        _ = 0 := by rw [hmul, zero_mul]
    have := congrArg Alg.a0 this
    simp [e0] at this

/-! ### Self-injectivity via Frobenius pairing and Baer criterion -/

def frobForm : Alg →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.a3 + x.b3
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

lemma frobForm_mul (x y : Alg) :
    frobForm (x * y) =
      x.a0 * y.a3 + x.a1 * y.b2 + x.a2 * y.a1 + x.a3 * y.b0 +
      x.b0 * y.b3 + x.b1 * y.a2 + x.b2 * y.b1 + x.b3 * y.a0 := by
  simp [frobForm, add_assoc]

lemma eq_zero_of_frobForm_mul_eq_zero (y : Alg) (h : ∀ x : Alg, frobForm (x * y) = 0) :
    y = 0 := by
  have ha0 := h ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
  have ha1 := h ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  have ha2 := h ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  have ha3 := h ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  have hb0 := h ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  have hb1 := h ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
  have hb2 := h ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  have hb3 := h ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  simp only [frobForm_mul] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  apply Alg.ext
  · simpa using ha0
  · simpa using ha1
  · simpa using ha2
  · simpa using ha3
  · simpa using hb0
  · simpa using hb1
  · simpa using hb2
  · simpa using hb3

lemma exists_frobForm_rep (μ : Alg →ₗ[ZMod 2] ZMod 2) :
    ∃ w : Alg, ∀ x : Alg, μ x = frobForm (x * w) := by
  let w : Alg :=
    ⟨μ ⟨0, 0, 0, 0, 0, 0, 0, 1⟩,
     μ ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
     μ ⟨0, 0, 0, 0, 0, 1, 0, 0⟩,
     μ ⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
     μ ⟨0, 0, 0, 1, 0, 0, 0, 0⟩,
     μ ⟨0, 0, 0, 0, 0, 0, 1, 0⟩,
     μ ⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
     μ ⟨0, 0, 0, 0, 1, 0, 0, 0⟩⟩
  refine ⟨w, fun x => ?_⟩
  have hx : x =
      x.a0 • (⟨1, 0, 0, 0, 0, 0, 0, 0⟩ : Alg) +
      x.a1 • ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ +
      x.a2 • ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ +
      x.a3 • ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ +
      x.b0 • ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ +
      x.b1 • ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ +
      x.b2 • ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ +
      x.b3 • ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ := by
    apply Alg.ext <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, frobForm_mul, w]

lemma selfInjective : Module.Injective Alg Alg := by
  apply Module.Baer.injective
  intro I f
  let μI : I.restrictScalars (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    frobForm.comp (f.restrictScalars (ZMod 2))
  obtain ⟨μ, hμ⟩ := μI.exists_extend
  obtain ⟨w, hw⟩ := exists_frobForm_rep μ
  refine ⟨{ toFun := fun a => a * w
            map_add' := fun a b => add_mul a b w
            map_smul' := fun r a => by simp [mul_assoc] }, ?_⟩
  intro x hx
  have hdiff : f ⟨x, hx⟩ - x * w = 0 := by
    apply eq_zero_of_frobForm_mul_eq_zero
    intro a
    have hax : a * x ∈ I := I.mul_mem_left a hx
    have hf : a * f ⟨x, hx⟩ = f ⟨a * x, hax⟩ := by
      have := f.map_smul a ⟨x, hx⟩
      exact this.symm
    have h1 : frobForm (a * (f ⟨x, hx⟩ - x * w)) =
        frobForm (f ⟨a * x, hax⟩) - frobForm ((a * x) * w) := by
      rw [mul_sub, map_sub, hf, mul_assoc]
    rw [h1, ← hw (a * x)]
    have h2 : μ (a * x) = frobForm (f ⟨a * x, hax⟩) :=
      LinearMap.congr_fun hμ ⟨a * x, hax⟩
    rw [h2, sub_self]
  exact (sub_eq_zero.mp hdiff).symm

end Alg

/-! ## Section 2: The length-2 indecomposable module M with Ext^1(M, M) != 0 -/

structure ModM where
  m0 : ZMod 2
  m1 : ZMod 2
  deriving DecidableEq

lemma ModM.ext {x y : ModM} (hm0 : x.m0 = y.m0) (hm1 : x.m1 = y.m1) : x = y := by
  cases x; cases y; congr

namespace ModM

instance : Zero ModM := ⟨⟨0, 0⟩⟩
instance : Add ModM := ⟨fun x y => ⟨x.m0 + y.m0, x.m1 + y.m1⟩⟩
instance : Neg ModM := ⟨fun x => ⟨-x.m0, -x.m1⟩⟩
instance : SMul Alg ModM := ⟨fun a x => ⟨a.a0 * x.m0, a.b0 * x.m1 + a.b1 * x.m0⟩⟩

@[simp] lemma zero_m0 : (0 : ModM).m0 = 0 := rfl
@[simp] lemma zero_m1 : (0 : ModM).m1 = 0 := rfl
@[simp] lemma add_m0 (x y : ModM) : (x + y).m0 = x.m0 + y.m0 := rfl
@[simp] lemma add_m1 (x y : ModM) : (x + y).m1 = x.m1 + y.m1 := rfl
@[simp] lemma neg_m0 (x : ModM) : (-x).m0 = -x.m0 := rfl
@[simp] lemma neg_m1 (x : ModM) : (-x).m1 = -x.m1 := rfl
@[simp] lemma smul_m0 (a : Alg) (x : ModM) : (a • x).m0 = a.a0 * x.m0 := rfl
@[simp] lemma smul_m1 (a : Alg) (x : ModM) : (a • x).m1 = a.b0 * x.m1 + a.b1 * x.m0 := rfl

instance : AddCommGroup ModM where
  add_assoc x y z := by apply ModM.ext <;> simp [add_assoc]
  zero_add x := by apply ModM.ext <;> simp
  add_zero x := by apply ModM.ext <;> simp
  add_comm x y := by apply ModM.ext <;> simp [add_comm]
  neg_add_cancel x := by apply ModM.ext <;> exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module Alg ModM where
  one_smul x := by apply ModM.ext <;> simp
  mul_smul a b x := by apply ModM.ext <;> simp <;> ring
  smul_zero a := by apply ModM.ext <;> simp
  smul_add a x y := by apply ModM.ext <;> simp <;> ring
  add_smul a b x := by apply ModM.ext <;> simp <;> ring
  zero_smul x := by apply ModM.ext <;> simp

def equivVec : ModM ≃ (Fin 2 → ZMod 2) where
  toFun x := ![x.m0, x.m1]
  invFun v := ⟨v 0, v 1⟩
  left_inv x := by apply ModM.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

instance : Fintype ModM := Fintype.ofEquiv (Fin 2 → ZMod 2) equivVec.symm
instance : Module.Finite Alg ModM := Module.Finite.of_finite

lemma eq_top_of_mem_m0_eq_one (N : Submodule Alg ModM) {x : ModM} (hx : x ∈ N) (h0 : x.m0 = 1) :
    N = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hu0 : (⟨1, 0⟩ : ModM) ∈ N := by
    have : Alg.e0 • x = ⟨1, 0⟩ := by apply ModM.ext <;> simp [Alg.e0, h0]
    rw [← this]; exact N.smul_mem Alg.e0 hx
  have hu1 : (⟨0, 1⟩ : ModM) ∈ N := by
    have : Alg.β • x = ⟨0, 1⟩ := by apply ModM.ext <;> simp [Alg.β, h0]
    rw [← this]; exact N.smul_mem Alg.β hx
  have hy : y = (⟨y.m0, 0, 0, 0, 0, 0, 0, 0⟩ : Alg) • ⟨1, 0⟩ +
      (⟨0, 0, 0, 0, y.m1, 0, 0, 0⟩ : Alg) • ⟨0, 1⟩ := by
    apply ModM.ext <;> simp
  rw [hy]
  exact N.add_mem (N.smul_mem _ hu0) (N.smul_mem _ hu1)

lemma isIndecomposable : IsIndecomposable Alg ModM := by
  refine ⟨⟨0, ⟨1, 0⟩, by intro h; have := congrArg ModM.m0 h; simp at this⟩, ?_⟩
  intro N1 N2 hc
  have hmem : (⟨1, 0⟩ : ModM) ∈ N1 ⊔ N2 := by rw [hc.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨x1, hx1, x2, hx2, hsum⟩
  have h0 : x1.m0 + x2.m0 = 1 := by have := congrArg ModM.m0 hsum; simpa using this
  rcases zmod2_eq_zero_or_one x1.m0 with h1 | h1
  · have h2 : x2.m0 = 1 := by rw [h1, zero_add] at h0; exact h0
    have hN2 : N2 = ⊤ := eq_top_of_mem_m0_eq_one N2 hx2 h2
    left
    have := hc.inf_eq_bot
    rwa [hN2, inf_top_eq] at this
  · have hN1 : N1 = ⊤ := eq_top_of_mem_m0_eq_one N1 hx1 h1
    right
    have := hc.inf_eq_bot
    rwa [hN1, top_inf_eq] at this

end ModM

/-! ### The middle term E = P_0 of the non-split self-extension 0 -> M -> E -> M -> 0 -/

structure ModE where
  x0 : ZMod 2
  x1 : ZMod 2
  x2 : ZMod 2
  x3 : ZMod 2
  deriving DecidableEq

lemma ModE.ext {x y : ModE}
    (hx0 : x.x0 = y.x0) (hx1 : x.x1 = y.x1) (hx2 : x.x2 = y.x2) (hx3 : x.x3 = y.x3) :
    x = y := by
  cases x; cases y; congr

namespace ModE

instance : Zero ModE := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add ModE := ⟨fun x y => ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3⟩⟩
instance : Neg ModE := ⟨fun x => ⟨-x.x0, -x.x1, -x.x2, -x.x3⟩⟩
instance : SMul Alg ModE :=
  ⟨fun a y =>
    ⟨a.a0 * y.x0,
     a.b0 * y.x1 + a.b1 * y.x0,
     a.a0 * y.x2 + a.a1 * y.x1 + a.a2 * y.x0,
     a.b0 * y.x3 + a.b1 * y.x2 + a.b2 * y.x1 + a.b3 * y.x0⟩⟩

@[simp] lemma zero_x0 : (0 : ModE).x0 = 0 := rfl
@[simp] lemma zero_x1 : (0 : ModE).x1 = 0 := rfl
@[simp] lemma zero_x2 : (0 : ModE).x2 = 0 := rfl
@[simp] lemma zero_x3 : (0 : ModE).x3 = 0 := rfl
@[simp] lemma add_x0 (x y : ModE) : (x + y).x0 = x.x0 + y.x0 := rfl
@[simp] lemma add_x1 (x y : ModE) : (x + y).x1 = x.x1 + y.x1 := rfl
@[simp] lemma add_x2 (x y : ModE) : (x + y).x2 = x.x2 + y.x2 := rfl
@[simp] lemma add_x3 (x y : ModE) : (x + y).x3 = x.x3 + y.x3 := rfl
@[simp] lemma neg_x0 (x : ModE) : (-x).x0 = -x.x0 := rfl
@[simp] lemma neg_x1 (x : ModE) : (-x).x1 = -x.x1 := rfl
@[simp] lemma neg_x2 (x : ModE) : (-x).x2 = -x.x2 := rfl
@[simp] lemma neg_x3 (x : ModE) : (-x).x3 = -x.x3 := rfl
@[simp] lemma smul_x0 (a : Alg) (y : ModE) : (a • y).x0 = a.a0 * y.x0 := rfl
@[simp] lemma smul_x1 (a : Alg) (y : ModE) : (a • y).x1 = a.b0 * y.x1 + a.b1 * y.x0 := rfl
@[simp] lemma smul_x2 (a : Alg) (y : ModE) :
    (a • y).x2 = a.a0 * y.x2 + a.a1 * y.x1 + a.a2 * y.x0 := rfl
@[simp] lemma smul_x3 (a : Alg) (y : ModE) :
    (a • y).x3 = a.b0 * y.x3 + a.b1 * y.x2 + a.b2 * y.x1 + a.b3 * y.x0 := rfl

instance : AddCommGroup ModE where
  add_assoc x y z := by apply ModE.ext <;> simp [add_assoc]
  zero_add x := by apply ModE.ext <;> simp
  add_zero x := by apply ModE.ext <;> simp
  add_comm x y := by apply ModE.ext <;> simp [add_comm]
  neg_add_cancel x := by apply ModE.ext <;> exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module Alg ModE where
  one_smul x := by apply ModE.ext <;> simp
  mul_smul a b x := by apply ModE.ext <;> simp <;> ring
  smul_zero a := by apply ModE.ext <;> simp
  smul_add a x y := by apply ModE.ext <;> simp <;> ring
  add_smul a b x := by apply ModE.ext <;> simp <;> ring
  zero_smul x := by apply ModE.ext <;> simp

def inclM : ModM →ₗ[Alg] ModE where
  toFun m := ⟨0, 0, m.m0, m.m1⟩
  map_add' x y := by apply ModE.ext <;> simp
  map_smul' a x := by apply ModE.ext <;> simp

def projM : ModE →ₗ[Alg] ModM where
  toFun y := ⟨y.x0, y.x1⟩
  map_add' x y := by apply ModM.ext <;> simp
  map_smul' a x := by apply ModM.ext <;> simp

lemma hasSelfExtension : HasSelfExtension Alg (ModuleCat.of Alg ModM) := by
  refine ⟨ModuleCat.of Alg ModE, inclM, projM, ?_, ?_, ?_, ?_⟩
  · intro x y h
    apply ModM.ext
    · exact congrArg ModE.x2 h
    · exact congrArg ModE.x3 h
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, inclM, projM, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · rintro ⟨m, rfl⟩; apply ModM.ext <;> simp
    · intro hy
      refine ⟨⟨y.x2, y.x3⟩, ?_⟩
      apply ModE.ext
      · exact (congrArg ModM.m0 hy).symm
      · exact (congrArg ModM.m1 hy).symm
      · rfl
      · rfl
  · intro m
    exact ⟨⟨m.m0, m.m1, 0, 0⟩, by apply ModM.ext <;> simp [projM]⟩
  · rintro ⟨s, hs⟩
    have hgs : projM (s ⟨1, 0⟩) = ⟨1, 0⟩ := LinearMap.congr_fun hs ⟨1, 0⟩
    have hx0 : (s ⟨1, 0⟩).x0 = 1 := congrArg ModM.m0 hgs
    let r : Alg := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    have hzero : r • (⟨1, 0⟩ : ModM) = 0 := by apply ModM.ext <;> simp [r]
    have h1 : (r • s ⟨1, 0⟩).x2 = 0 := by
      rw [← s.map_smul, hzero, map_zero]; rfl
    have h2 : (r • s ⟨1, 0⟩).x2 = 1 := by simp [r, hx0]
    rw [h2] at h1
    exact one_ne_zero h1

end ModE

/-! ## Section 3: Generators and relations of B = End_A(A x M) -/

abbrev EndB := Module.End Alg (Alg × ModM)

namespace EndBSetup

lemma algModM_ext {p q : Alg × ModM}
    (ha0 : p.1.a0 = q.1.a0) (ha1 : p.1.a1 = q.1.a1) (ha2 : p.1.a2 = q.1.a2) (ha3 : p.1.a3 = q.1.a3)
    (hb0 : p.1.b0 = q.1.b0) (hb1 : p.1.b1 = q.1.b1) (hb2 : p.1.b2 = q.1.b2) (hb3 : p.1.b3 = q.1.b3)
    (hm0 : p.2.m0 = q.2.m0) (hm1 : p.2.m1 = q.2.m1) : p = q :=
  Prod.ext (Alg.ext ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3) (ModM.ext hm0 hm1)

lemma endB_ext {f g : EndB}
    (ha0 : ∀ x m, (f (x, m)).1.a0 = (g (x, m)).1.a0)
    (ha1 : ∀ x m, (f (x, m)).1.a1 = (g (x, m)).1.a1)
    (ha2 : ∀ x m, (f (x, m)).1.a2 = (g (x, m)).1.a2)
    (ha3 : ∀ x m, (f (x, m)).1.a3 = (g (x, m)).1.a3)
    (hb0 : ∀ x m, (f (x, m)).1.b0 = (g (x, m)).1.b0)
    (hb1 : ∀ x m, (f (x, m)).1.b1 = (g (x, m)).1.b1)
    (hb2 : ∀ x m, (f (x, m)).1.b2 = (g (x, m)).1.b2)
    (hb3 : ∀ x m, (f (x, m)).1.b3 = (g (x, m)).1.b3)
    (hm0 : ∀ x m, (f (x, m)).2.m0 = (g (x, m)).2.m0)
    (hm1 : ∀ x m, (f (x, m)).2.m1 = (g (x, m)).2.m1) : f = g :=
  LinearMap.ext fun ⟨x, m⟩ =>
    algModM_ext (ha0 x m) (ha1 x m) (ha2 x m) (ha3 x m)
      (hb0 x m) (hb1 x m) (hb2 x m) (hb3 x m) (hm0 x m) (hm1 x m)

def p0 : EndB where
  toFun x := (x.1 * Alg.e0, 0)
  map_add' x y := by simp [add_mul]
  map_smul' a x := by simp [mul_assoc]

def p1 : EndB where
  toFun x := (x.1 * Alg.e1, 0)
  map_add' x y := by simp [add_mul]
  map_smul' a x := by simp [mul_assoc]

def p2 : EndB where
  toFun x := (0, x.2)
  map_add' x y := by simp
  map_smul' a x := by simp

def arrA : EndB where
  toFun x := (x.1 * Alg.α, 0)
  map_add' x y := by simp [add_mul]
  map_smul' a x := by simp [mul_assoc]

def arrB : EndB where
  toFun x := (x.1 * Alg.β, 0)
  map_add' x y := by simp [add_mul]
  map_smul' a x := by simp [mul_assoc]

def arrC : EndB where
  toFun x := (0, ⟨x.1.a0, x.1.b1⟩)
  map_add' x y := by apply algModM_ext <;> simp
  map_smul' a x := by apply algModM_ext <;> simp

def arrD : EndB where
  toFun x := (⟨0, 0, x.2.m0, 0, 0, 0, 0, x.2.m1⟩, 0)
  map_add' x y := by apply algModM_ext <;> simp
  map_smul' a x := by apply algModM_ext <;> simp

lemma p0_add_p1_add_p2 : p0 + p1 + p2 = 1 := by
  apply endB_ext <;> intro x m <;> simp [p0, p1, p2, Alg.e0, Alg.e1]

lemma p0_mul_p0 : p0 * p0 = p0 := by apply endB_ext <;> intro x m <;> simp [p0, Alg.e0]
lemma p1_mul_p1 : p1 * p1 = p1 := by apply endB_ext <;> intro x m <;> simp [p1, Alg.e1]
lemma p2_mul_p2 : p2 * p2 = p2 := by apply endB_ext <;> intro x m <;> simp [p2]
lemma p0_mul_p1 : p0 * p1 = 0 := by apply endB_ext <;> intro x m <;> simp [p0, p1, Alg.e0, Alg.e1]
lemma p1_mul_p0 : p1 * p0 = 0 := by apply endB_ext <;> intro x m <;> simp [p0, p1, Alg.e0, Alg.e1]
lemma p0_mul_p2 : p0 * p2 = 0 := by apply endB_ext <;> intro x m <;> simp [p0, p2, Alg.e0]
lemma p2_mul_p0 : p2 * p0 = 0 := by apply endB_ext <;> intro x m <;> simp [p0, p2, Alg.e0]
lemma p1_mul_p2 : p1 * p2 = 0 := by apply endB_ext <;> intro x m <;> simp [p1, p2, Alg.e1]
lemma p2_mul_p1 : p2 * p1 = 0 := by apply endB_ext <;> intro x m <;> simp [p1, p2, Alg.e1]

lemma arrA_eq : p1 * arrA * p0 = arrA := by apply endB_ext <;> intro x m <;> simp [p0, p1, arrA, Alg.e0, Alg.e1, Alg.α]
lemma arrB_eq : p0 * arrB * p1 = arrB := by apply endB_ext <;> intro x m <;> simp [p0, p1, arrB, Alg.e0, Alg.e1, Alg.β]
lemma arrC_eq : p2 * arrC * p0 = arrC := by apply endB_ext <;> intro x m <;> simp [p0, p2, arrC, Alg.e0]
lemma arrD_eq : p0 * arrD * p2 = arrD := by apply endB_ext <;> intro x m <;> simp [p0, p2, arrD, Alg.e0]

lemma arrA_mul_p0 : arrA * p0 = arrA := by apply endB_ext <;> intro x m <;> simp [p0, arrA, Alg.e0, Alg.α]
lemma arrB_mul_p1 : arrB * p1 = arrB := by apply endB_ext <;> intro x m <;> simp [p1, arrB, Alg.e1, Alg.β]
lemma arrC_mul_p0 : arrC * p0 = arrC := by apply endB_ext <;> intro x m <;> simp [p0, arrC, Alg.e0]
lemma arrD_mul_p2 : arrD * p2 = arrD := by apply endB_ext <;> intro x m <;> simp [p2, arrD]
lemma p1_mul_arrA : p1 * arrA = arrA := by apply endB_ext <;> intro x m <;> simp [p1, arrA, Alg.e1, Alg.α]
lemma p0_mul_arrB : p0 * arrB = arrB := by apply endB_ext <;> intro x m <;> simp [p0, arrB, Alg.e0, Alg.β]
lemma p2_mul_arrC : p2 * arrC = arrC := by apply endB_ext <;> intro x m <;> simp [p2, arrC]
lemma p0_mul_arrD : p0 * arrD = arrD := by apply endB_ext <;> intro x m <;> simp [p0, arrD, Alg.e0]

lemma ba_eq_dc : arrB * arrA = arrD * arrC := by
  apply endB_ext <;> intro x m <;> simp [arrA, arrB, arrC, arrD, Alg.α, Alg.β]

lemma cd_eq_zero : arrC * arrD = 0 := by
  apply endB_ext <;> intro x m <;> simp [arrC, arrD]

lemma two_eq_zero_endB (φ : EndB) : φ + φ = 0 := by
  apply endB_ext <;> intro x m <;> simp [CharTwo.add_self_eq_zero]

/-- Explicit decomposition of any element of `EndB` as a sum of words in the 7 generators. -/
lemma mem_subring_generators (φ : EndB) :
    φ ∈ Subring.closure ({p0, p1, p2, arrA, arrB, arrC, arrD} : Set EndB) := by
  let S := Subring.closure ({p0, p1, p2, arrA, arrB, arrC, arrD} : Set EndB)
  have hp0 : p0 ∈ S := Subring.subset_closure (by simp)
  have hp1 : p1 ∈ S := Subring.subset_closure (by simp)
  have hp2 : p2 ∈ S := Subring.subset_closure (by simp)
  have hA : arrA ∈ S := Subring.subset_closure (by simp)
  have hB : arrB ∈ S := Subring.subset_closure (by simp)
  have hC : arrC ∈ S := Subring.subset_closure (by simp)
  have hD : arrD ∈ S := Subring.subset_closure (by simp)
  let z0 : Alg × ModM := (Alg.e0, 0)
  let z1 : Alg × ModM := (Alg.e1, 0)
  let z2 : Alg × ModM := (0, ⟨1, 0⟩)
  let y0 := φ z0
  let y1 := φ z1
  let y2 := φ z2
  -- Properties of y0, y1, y2 from Alg-linearity of φ
  have hy0_fix : Alg.e0 • y0 = y0 := by
    change Alg.e0 • φ z0 = φ z0
    rw [← φ.map_smul]
    congr 1
  have hy1_fix : Alg.e1 • y1 = y1 := by
    change Alg.e1 • φ z1 = φ z1
    rw [← φ.map_smul]
    congr 1
  have hy2_fix : Alg.e0 • y2 = y2 := by
    change Alg.e0 • φ z2 = φ z2
    rw [← φ.map_smul]
    congr 1
  have hy2_kill : (⟨0, 0, 1, 0, 0, 0, 0, 0⟩ : Alg) • y2 = 0 := by
    change (⟨0, 0, 1, 0, 0, 0, 0, 0⟩ : Alg) • φ z2 = 0
    rw [← φ.map_smul]
    have : (⟨0, 0, 1, 0, 0, 0, 0, 0⟩ : Alg) • z2 = 0 := by apply algModM_ext <;> simp [z2]
    rw [this, map_zero]
  let sc (c : ZMod 2) (f : EndB) : EndB := if c = 1 then f else 0
  have hsc : ∀ c (f : EndB), f ∈ S → sc c f ∈ S := fun c f hf => by
    dsimp [sc]; split_ifs
    · exact hf
    · exact S.zero_mem
  let ψ : EndB :=
    sc y0.1.a0 p0 + sc y0.1.a1 arrA + sc y0.1.a2 (arrB * arrA) + sc y0.1.a3 (arrA * arrB * arrA) +
    sc y0.2.m0 arrC +
    sc y1.1.b0 p1 + sc y1.1.b1 arrB + sc y1.1.b2 (arrA * arrB) + sc y1.1.b3 (arrB * arrA * arrB) +
    sc y1.2.m1 (arrC * arrB) +
    sc y2.1.a2 arrD + sc y2.1.a3 (arrA * arrD) + sc y2.2.m0 p2
  have hψ_mem : ψ ∈ S := by
    refine S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact hsc _ _ hp0
    · exact hsc _ _ hA
    · exact hsc _ _ (S.mul_mem hB hA)
    · exact hsc _ _ (S.mul_mem (S.mul_mem hA hB) hA)
    · exact hsc _ _ hC
    · exact hsc _ _ hp1
    · exact hsc _ _ hB
    · exact hsc _ _ (S.mul_mem hA hB)
    · exact hsc _ _ (S.mul_mem (S.mul_mem hB hA) hB)
    · exact hsc _ _ (S.mul_mem hC hB)
    · exact hsc _ _ hD
    · exact hsc _ _ (S.mul_mem hA hD)
    · exact hsc _ _ hp2
  have hsc_apply : ∀ (c : ZMod 2) (f : EndB) (z : Alg × ModM),
      sc c f z = (c • (f z).1, ⟨c * (f z).2.m0, c * (f z).2.m1⟩) := by
    intro c f z
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [sc, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, LinearMap.zero_apply,
        zero_smul, zero_mul]
      apply algModM_ext <;> rfl
    · simp only [sc, ↓reduceIte, one_smul, one_mul]
  have hψ0 : ψ z0 = y0 := by
    have hb0 : y0.1.b0 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.b0) hy0_fix; simpa [Alg.e0] using this.symm
    have hb1 : y0.1.b1 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.b1) hy0_fix; simpa [Alg.e0] using this.symm
    have hb2 : y0.1.b2 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.b2) hy0_fix; simpa [Alg.e0] using this.symm
    have hb3 : y0.1.b3 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.b3) hy0_fix; simpa [Alg.e0] using this.symm
    have hm1 : y0.2.m1 = 0 := by have := congrArg (fun p : Alg × ModM => p.2.m1) hy0_fix; simpa [Alg.e0] using this.symm
    apply algModM_ext <;> simp [ψ, hsc_apply, z0, p0, p1, p2, arrA, arrB, arrC, arrD, Alg.e0, Alg.e1, Alg.α, Alg.β,
      hb0, hb1, hb2, hb3, hm1]
  have hψ1 : ψ z1 = y1 := by
    have ha0 : y1.1.a0 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.a0) hy1_fix; simpa [Alg.e1] using this.symm
    have ha1 : y1.1.a1 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.a1) hy1_fix; simpa [Alg.e1] using this.symm
    have ha2 : y1.1.a2 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.a2) hy1_fix; simpa [Alg.e1] using this.symm
    have ha3 : y1.1.a3 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.a3) hy1_fix; simpa [Alg.e1] using this.symm
    have hm0 : y1.2.m0 = 0 := by have := congrArg (fun p : Alg × ModM => p.2.m0) hy1_fix; simpa [Alg.e1] using this.symm
    apply algModM_ext <;> simp [ψ, hsc_apply, z1, p0, p1, p2, arrA, arrB, arrC, arrD, Alg.e0, Alg.e1, Alg.α, Alg.β,
      ha0, ha1, ha2, ha3, hm0]
  have hψ2 : ψ z2 = y2 := by
    have hb0 : y2.1.b0 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.b0) hy2_fix; simpa [Alg.e0] using this.symm
    have hb1 : y2.1.b1 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.b1) hy2_fix; simpa [Alg.e0] using this.symm
    have hb2 : y2.1.b2 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.b2) hy2_fix; simpa [Alg.e0] using this.symm
    have hb3 : y2.1.b3 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.b3) hy2_fix; simpa [Alg.e0] using this.symm
    have hm1 : y2.2.m1 = 0 := by have := congrArg (fun p : Alg × ModM => p.2.m1) hy2_fix; simpa [Alg.e0] using this.symm
    have ha0 : y2.1.a0 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.a2) hy2_kill; simpa using this
    have ha1 : y2.1.a1 = 0 := by have := congrArg (fun p : Alg × ModM => p.1.a3) hy2_kill; simpa using this
    apply algModM_ext <;> simp [ψ, hsc_apply, z2, p0, p1, p2, arrA, arrB, arrC, arrD, Alg.e0, Alg.e1, Alg.α, Alg.β,
      ha0, ha1, hb0, hb1, hb2, hb3, hm1]
  have hEq : φ = ψ := by
    apply LinearMap.ext
    rintro ⟨x, m⟩
    have hgen : (x, m) = x • z0 + x • z1 +
        (⟨m.m0, 0, 0, 0, 0, m.m1, 0, 0⟩ : Alg) • z2 := by
      apply algModM_ext <;> simp [z0, z1, z2, Alg.e0, Alg.e1]
    rw [hgen, map_add, map_add, map_add, map_add,
      φ.map_smul, φ.map_smul, φ.map_smul,
      ψ.map_smul, ψ.map_smul, ψ.map_smul, hψ0, hψ1, hψ2]
  rw [hEq]
  exact hψ_mem

end EndBSetup

/-! ## Section 4: Linear algebra for the small-block endomorphism lift -/

section SmallBlock

variable {K : Type*} [Field K]

lemma finrank_sup_le' {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P Q : Submodule K V) :
    Module.finrank K ↥(P ⊔ Q) ≤ Module.finrank K P + Module.finrank K Q := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
  omega

lemma finrank_span_singleton_le' {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (v : V) : Module.finrank K (Submodule.span K ({v} : Set V)) ≤ 1 := by
  let g : K →ₗ[K] V :=
    { toFun := fun c => c • v
      map_add' := fun a b => add_smul a b v
      map_smul' := fun a b => by simp [mul_smul] }
  have hle : Submodule.span K ({v} : Set V) ≤ LinearMap.range g := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨1, by simp [g]⟩
  calc Module.finrank K (Submodule.span K ({v} : Set V))
      ≤ Module.finrank K (LinearMap.range g) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K K := LinearMap.finrank_range_le g
    _ = 1 := Module.finrank_self K

lemma finrank_span_pair_le' {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (x y : V) : Module.finrank K (Submodule.span K ({x, y} : Set V)) ≤ 2 := by
  let g : (K × K) →ₗ[K] V :=
    { toFun := fun p => p.1 • x + p.2 • y
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun c p => by simp [mul_smul, smul_add] }
  have hle : Submodule.span K ({x, y} : Set V) ≤ LinearMap.range g := by
    rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨(1, 0), by simp [g]⟩
    · exact ⟨(0, 1), by simp [g]⟩
  calc Module.finrank K (Submodule.span K ({x, y} : Set V))
      ≤ Module.finrank K (LinearMap.range g) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (K × K) := LinearMap.finrank_range_le g
    _ = Module.finrank K K + Module.finrank K K := Module.finrank_prod
    _ = 2 := by simp [Module.finrank_self]

/-- Over a field, every linear map has a generalized inverse `s` with `f ∘ s ∘ f = f`. -/
lemma exists_generalized_inverse {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) :
    ∃ s : V →ₗ[K] U, f.comp (s.comp f) = f := by
  obtain ⟨Kcomp, hKcomp⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  let g : Kcomp →ₗ[K] LinearMap.range f :=
    (f.codRestrict (LinearMap.range f) (LinearMap.mem_range_self f)).comp Kcomp.subtype
  have hinj : Function.Injective g := by
    intro x y hxy
    have hxy' : f x.1 = f y.1 := congrArg Subtype.val hxy
    have hsub : (x : U) - (y : U) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy'
    have hmem : (x : U) - (y : U) ∈ Kcomp := Kcomp.sub_mem x.2 y.2
    have hbot : (x : U) - (y : U) ∈ LinearMap.ker f ⊓ Kcomp := ⟨hsub, hmem⟩
    rw [hKcomp.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext (sub_eq_zero.mp hbot)
  have hsurj : Function.Surjective g := by
    rintro ⟨v, u, rfl⟩
    have hu : u ∈ LinearMap.ker f ⊔ Kcomp := by rw [hKcomp.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
    refine ⟨⟨u2, hu2⟩, Subtype.ext ?_⟩
    change f u2 = f (u1 + u2)
    rw [map_add, LinearMap.mem_ker.mp hu1, zero_add]
  let e : Kcomp ≃ₗ[K] LinearMap.range f := LinearEquiv.ofBijective g ⟨hinj, hsurj⟩
  obtain ⟨s, hs⟩ := (Kcomp.subtype.comp e.symm.toLinearMap).exists_extend
  refine ⟨s, ?_⟩
  ext u
  have heq : s (f u) = Kcomp.subtype (e.symm ⟨f u, LinearMap.mem_range_self f u⟩) := by
    have := LinearMap.congr_fun hs ⟨f u, LinearMap.mem_range_self f u⟩
    simpa using this
  change f (s (f u)) = f u
  rw [heq]
  have happly := e.apply_symm_apply ⟨f u, LinearMap.mem_range_self f u⟩
  exact congrArg Subtype.val happly

/-- Functional separating a vector `v ∉ W` from a subspace `W`. -/
lemma exists_functional_separating {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) {v : V} (hv : v ∉ W) :
    ∃ f : V →ₗ[K] K, f v = 1 ∧ ∀ w ∈ W, f w = 0 := by
  let q : V →ₗ[K] V ⧸ W := W.mkQ
  have hqv : q v ≠ 0 := by
    intro h
    exact hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  let e : K ≃ₗ[K] Submodule.span K ({q v} : Set (V ⧸ W)) :=
    LinearEquiv.toSpanNonzeroSingleton K (V ⧸ W) (q v) hqv
  obtain ⟨φ, hφ⟩ := e.symm.toLinearMap.exists_extend
  refine ⟨φ.comp q, ?_, ?_⟩
  · have hmem : q v ∈ Submodule.span K ({q v} : Set (V ⧸ W)) :=
      Submodule.subset_span (Set.mem_singleton _)
    have h1 : φ (q v) = e.symm ⟨q v, hmem⟩ := LinearMap.congr_fun hφ ⟨q v, hmem⟩
    have he1 : e 1 = ⟨q v, hmem⟩ := Subtype.ext (by simp [e])
    have h2 : e.symm ⟨q v, hmem⟩ = 1 := by rw [← he1]; exact e.symm_apply_apply 1
    exact h1.trans h2
  · intro w hw
    simp [q, (Submodule.Quotient.mk_eq_zero W).mpr hw]

/-- A rank-1 projection fixing `v ≠ 0` and vanishing on `W` (when `v ∉ W`). -/
lemma rank_one_proj {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) {v : V} (hv : v ∉ W) :
    ∃ F : V →ₗ[K] V, F v = v ∧ v ≠ 0 ∧ Module.finrank K (LinearMap.range F) ≤ 1 ∧
      (∀ z, F z ∈ Submodule.span K ({v} : Set V)) ∧ ∀ w ∈ W, F w = 0 := by
  obtain ⟨f, hfv, hfW⟩ := exists_functional_separating (K := K) W hv
  let F : V →ₗ[K] V :=
    { toFun := fun z => f z • v
      map_add' := fun x y => by simp [add_smul]
      map_smul' := fun c x => by simp [mul_smul] }
  have hne : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
  have hrange : LinearMap.range F ≤ Submodule.span K ({v} : Set V) := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hrank : Module.finrank K (LinearMap.range F) ≤ 1 :=
    le_trans (Submodule.finrank_mono hrange) (finrank_span_singleton_le' v)
  refine ⟨F, by simp [F, hfv], hne, hrank, fun z => hrange ⟨z, rfl⟩,
    fun w hw => by simp [F, hfW w hw]⟩

/-- For two disjoint subspaces `A, B` and a third subspace `C` containing `v = x + y`
(`x ∈ A, y ∈ B, x ∉ C`), there is a rank <= 2 endomorphism fixing `v` and preserving `A, B, C`
and any subspace `D ≤ C` containing `v`. -/
lemma rank_two_of_disjoint_flag {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A B C D : Submodule K V) (hAB : A ⊓ B = ⊥) (hDC : D ≤ C)
    {x y : V} (hxA : x ∈ A) (hyB : y ∈ B) (hxyD : x + y ∈ D) (hxC : x ∉ C) :
    ∃ F : V →ₗ[K] V, F (x + y) = x + y ∧ x + y ≠ 0 ∧
      Module.finrank K (LinearMap.range F) ≤ 2 ∧
      (∀ z ∈ A, F z ∈ A) ∧ (∀ z ∈ B, F z ∈ B) ∧
      (∀ z ∈ C, F z ∈ C) ∧ (∀ z ∈ D, F z ∈ D) := by
  obtain ⟨g, hgx, hgC⟩ := exists_functional_separating (K := K) C hxC
  have hxyC : x + y ∈ C := hDC hxyD
  have hgy : g y = -1 := by
    have : g x + g y = 0 := by rw [← map_add]; exact hgC _ hxyC
    rw [hgx] at this
    exact eq_neg_of_add_eq_zero_right this
  -- Define f2 on A ⊔ B by f2(a + b) = -g(b)
  have hproj : ∃ f2 : V →ₗ[K] K, (∀ a ∈ A, f2 a = 0) ∧ (∀ b ∈ B, f2 b = -g b) := by
    let pB : ↥(A ⊔ B) →ₗ[K] K :=
      { toFun := fun z => -g (z.1 - Classical.choose (Submodule.mem_sup.mp z.2))
        map_add' := fun z1 z2 => by
          have h1 := Classical.choose_spec (Submodule.mem_sup.mp z1.2)
          have h2 := Classical.choose_spec (Submodule.mem_sup.mp z2.2)
          have h12 := Classical.choose_spec (Submodule.mem_sup.mp (z1 + z2).2)
          set a1 := Classical.choose (Submodule.mem_sup.mp z1.2)
          set a2 := Classical.choose (Submodule.mem_sup.mp z2.2)
          set a12 := Classical.choose (Submodule.mem_sup.mp (z1 + z2).2)
          rcases h1 with ⟨ha1, b1, hb1, hab1⟩
          rcases h2 with ⟨ha2, b2, hb2, hab2⟩
          rcases h12 with ⟨ha12, b12, hb12, hab12⟩
          have hsubA : a12 - (a1 + a2) ∈ A := A.sub_mem ha12 (A.add_mem ha1 ha2)
          have hsubB : a12 - (a1 + a2) ∈ B := by
            have hsum : a12 + b12 = (a1 + a2) + (b1 + b2) := by
              have h : a12 + b12 = (a1 + b1) + (a2 + b2) := by rw [hab12, hab1, hab2]; rfl
              rw [h]; abel
            have heq : a12 - (a1 + a2) = (b1 + b2) - b12 :=
              sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum]; abel)
            rw [heq]; exact B.sub_mem (B.add_mem hb1 hb2) hb12
          have hzero : a12 - (a1 + a2) = 0 := by
            have : a12 - (a1 + a2) ∈ A ⊓ B := ⟨hsubA, hsubB⟩
            rwa [hAB, Submodule.mem_bot] at this
          have ha_eq : a12 = a1 + a2 := sub_eq_zero.mp hzero
          have hdiff : (z1 + z2).1 - a12 = (z1.1 - a1) + (z2.1 - a2) := by
            rw [ha_eq]; change z1.1 + z2.1 - (a1 + a2) = _; abel
          change -g ((z1 + z2).1 - a12) = -g (z1.1 - a1) + -g (z2.1 - a2)
          rw [hdiff, map_add, neg_add]
        map_smul' := fun c z => by
          have h1 := Classical.choose_spec (Submodule.mem_sup.mp z.2)
          have hc := Classical.choose_spec (Submodule.mem_sup.mp (c • z).2)
          set a1 := Classical.choose (Submodule.mem_sup.mp z.2)
          set ac := Classical.choose (Submodule.mem_sup.mp (c • z).2)
          rcases h1 with ⟨ha1, b1, hb1, hab1⟩
          rcases hc with ⟨hac, bc, hbc, habc⟩
          have hsubA : ac - c • a1 ∈ A := A.sub_mem hac (A.smul_mem c ha1)
          have hsubB : ac - c • a1 ∈ B := by
            have hsum : ac + bc = c • a1 + c • b1 := by
              have h : ac + bc = c • (a1 + b1) := by rw [habc, hab1]; rfl
              rw [h, smul_add]
            have heq : ac - c • a1 = c • b1 - bc :=
              sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum]; abel)
            rw [heq]; exact B.sub_mem (B.smul_mem c hb1) hbc
          have hzero : ac - c • a1 = 0 := by
            have : ac - c • a1 ∈ A ⊓ B := ⟨hsubA, hsubB⟩
            rwa [hAB, Submodule.mem_bot] at this
          have ha_eq : ac = c • a1 := sub_eq_zero.mp hzero
          have hdiff : (c • z).1 - ac = c • (z.1 - a1) := by
            rw [ha_eq]; change c • z.1 - c • a1 = _; rw [smul_sub]
          change -g ((c • z).1 - ac) = c • (-g (z.1 - a1))
          rw [hdiff, map_smul, smul_neg] }
    obtain ⟨f2, hf2⟩ := pB.exists_extend
    refine ⟨f2, ?_, ?_⟩
    · intro a ha
      have hmem : a ∈ A ⊔ B := Submodule.mem_sup_left ha
      have hval : f2 a = pB ⟨a, hmem⟩ := LinearMap.congr_fun hf2 ⟨a, hmem⟩
      rw [hval]
      change -g (a - Classical.choose (Submodule.mem_sup.mp hmem)) = 0
      rcases Classical.choose_spec (Submodule.mem_sup.mp hmem) with ⟨ha', b', hb', hab'⟩
      have hsub : a - Classical.choose (Submodule.mem_sup.mp hmem) = b' :=
        (eq_sub_of_add_eq' hab').symm
      have hbot : b' ∈ A ⊓ B := ⟨hsub ▸ A.sub_mem ha ha', hb'⟩
      rw [hAB, Submodule.mem_bot] at hbot
      rw [hsub, hbot, map_zero, neg_zero]
    · intro b hb
      have hmem : b ∈ A ⊔ B := Submodule.mem_sup_right hb
      have hval : f2 b = pB ⟨b, hmem⟩ := LinearMap.congr_fun hf2 ⟨b, hmem⟩
      rw [hval]
      change -g (b - Classical.choose (Submodule.mem_sup.mp hmem)) = -g b
      rcases Classical.choose_spec (Submodule.mem_sup.mp hmem) with ⟨ha', b', hb', hab'⟩
      have hbot : Classical.choose (Submodule.mem_sup.mp hmem) ∈ A ⊓ B :=
        ⟨ha', by
          have : Classical.choose (Submodule.mem_sup.mp hmem) = b - b' :=
            eq_sub_of_add_eq hab'
          rw [this]; exact B.sub_mem hb hb'⟩
      rw [hAB, Submodule.mem_bot] at hbot
      rw [hbot, sub_zero]
  obtain ⟨f2, hf2A, hf2B⟩ := hproj
  let f1 : V →ₗ[K] K := f2 + g
  let F : V →ₗ[K] V :=
    { toFun := fun z => f1 z • x + f2 z • y
      map_add' := fun u w => by simp [add_smul]; abel
      map_smul' := fun c u => by simp [mul_smul, smul_add] }
  have hFx : F x = x := by simp [F, f1, hf2A x hxA, hgx]
  have hFy : F y = y := by simp [F, f1, hf2B y hyB, hgy]
  have hFxy : F (x + y) = x + y := by rw [map_add, hFx, hFy]
  have hne : x + y ≠ 0 := by
    intro h
    have : x = -y := eq_neg_of_add_eq_zero_left h
    have hbot : x ∈ A ⊓ B := ⟨hxA, this ▸ B.neg_mem hyB⟩
    rw [hAB, Submodule.mem_bot] at hbot
    exact hxC (hbot ▸ C.zero_mem)
  have hrange : LinearMap.range F ≤ Submodule.span K ({x, y} : Set V) := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hrank : Module.finrank K (LinearMap.range F) ≤ 2 :=
    le_trans (Submodule.finrank_mono hrange) (finrank_span_pair_le' x y)
  refine ⟨F, hFxy, hne, hrank, ?_, ?_, ?_, ?_⟩
  · intro z hz; simp [F, hf2A z hz]; exact A.smul_mem _ hxA
  · intro z hz; simp [F, f1, hf2B z hz]; exact B.smul_mem _ hyB
  · intro z hz
    have : f1 z = f2 z := by simp [f1, hgC z hz]
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, this, ← smul_add]
    exact C.smul_mem _ hxyC
  · intro z hz
    have : f1 z = f2 z := by simp [f1, hgC z (hDC hz)]
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, this, ← smul_add]
    exact D.smul_mem _ hxyD

/-- For any nonzero finite-dimensional vector space `V` with subspaces `A, B, C, D` satisfying
`D ≤ C`, there is a rank <= 2 endomorphism fixing a nonzero vector and preserving all four. -/
lemma exists_small_endo_flag {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V] (A B C D : Submodule K V) (hDC : D ≤ C) :
    ∃ F : V →ₗ[K] V, (∃ v : V, v ≠ 0 ∧ F v = v) ∧
      Module.finrank K (LinearMap.range F) ≤ 2 ∧
      (∀ z ∈ A, F z ∈ A) ∧ (∀ z ∈ B, F z ∈ B) ∧
      (∀ z ∈ C, F z ∈ C) ∧ (∀ z ∈ D, F z ∈ D) := by
  -- Helper: from a rank-1 projection with v ∉ W and each S either containing v or ≤ W
  have mk_r1 : ∀ (W : Submodule K V) (v : V), v ∉ W →
      (v ∈ A ∨ A ≤ W) → (v ∈ B ∨ B ≤ W) → (v ∈ C ∨ C ≤ W) → (v ∈ D ∨ D ≤ W) →
      ∃ F : V →ₗ[K] V, (∃ u : V, u ≠ 0 ∧ F u = u) ∧
        Module.finrank K (LinearMap.range F) ≤ 2 ∧
        (∀ z ∈ A, F z ∈ A) ∧ (∀ z ∈ B, F z ∈ B) ∧
        (∀ z ∈ C, F z ∈ C) ∧ (∀ z ∈ D, F z ∈ D) := by
    intro W v hv hA hB hC hD
    obtain ⟨F, hFv, hne, hr, hsp, hW⟩ := rank_one_proj (K := K) W hv
    have pres : ∀ S : Submodule K V, (v ∈ S ∨ S ≤ W) → ∀ z ∈ S, F z ∈ S := by
      intro S hS z hz
      rcases hS with hvS | hSW
      · exact (Submodule.span_singleton_le_iff_mem v S).mpr hvS (hsp z)
      · rw [hW z (hSW hz)]; exact S.zero_mem
    exact ⟨F, ⟨v, hne, hFv⟩, le_trans hr (by omega),
      pres A hA, pres B hB, pres C hC, pres D hD⟩
  -- Case 1: A ⊓ B ⊓ C ≠ ⊥
  by_cases hABC : A ⊓ B ⊓ C ≠ ⊥
  · obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hABC
    by_cases hvD : v ∈ D
    · exact mk_r1 ⊥ v (by simpa using hne) (Or.inl hv.1.1) (Or.inl hv.1.2) (Or.inl hv.2) (Or.inl hvD)
    · exact mk_r1 D v hvD (Or.inl hv.1.1) (Or.inl hv.1.2) (Or.inl hv.2) (Or.inr le_rfl)
  push_neg at hABC
  -- Case 2: A ⊓ B ≠ ⊥ (then any nonzero v ∈ A ⊓ B has v ∉ C, hence v ∉ D)
  by_cases hAB : A ⊓ B ≠ ⊥
  · obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAB
    have hvC : v ∉ C := fun hC => hne (by
      have : v ∈ A ⊓ B ⊓ C := ⟨hv, hC⟩
      rwa [hABC, Submodule.mem_bot] at this)
    exact mk_r1 C v hvC (Or.inl hv.1) (Or.inl hv.2) (Or.inr le_rfl) (Or.inr hDC)
  push_neg at hAB
  -- Case 3: A ⊓ D ≠ ⊥ (since A ⊓ B = ⊥, v ∉ B; and v ∈ D ≤ C)
  by_cases hAD : A ⊓ D ≠ ⊥
  · obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAD
    have hvB : v ∉ B := fun hB => hne (by
      have : v ∈ A ⊓ B := ⟨hv.1, hB⟩
      rwa [hAB, Submodule.mem_bot] at this)
    exact mk_r1 B v hvB (Or.inl hv.1) (Or.inr le_rfl) (Or.inl (hDC hv.2)) (Or.inl hv.2)
  push_neg at hAD
  -- Case 4: B ⊓ D ≠ ⊥
  by_cases hBD : B ⊓ D ≠ ⊥
  · obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBD
    have hvA : v ∉ A := fun hA => hne (by
      have : v ∈ A ⊓ B := ⟨hA, hv.1⟩
      rwa [hAB, Submodule.mem_bot] at this)
    exact mk_r1 A v hvA (Or.inr le_rfl) (Or.inl hv.1) (Or.inl (hDC hv.2)) (Or.inl hv.2)
  push_neg at hBD
  -- Case 5: D ≠ ⊥
  by_cases hD : D ≠ ⊥
  · by_cases hDAB : ¬ D ≤ A ⊔ B
    · obtain ⟨v, hvD, hvAB⟩ := SetLike.not_le_iff_exists.mp hDAB
      exact mk_r1 (A ⊔ B) v hvAB (Or.inr le_sup_left) (Or.inr le_sup_right)
        (Or.inl (hDC hvD)) (Or.inl hvD)
    push_neg at hDAB
    obtain ⟨v, hvD, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
    rcases Submodule.mem_sup.mp (hDAB hvD) with ⟨x, hxA, y, hyB, rfl⟩
    by_cases hxC : x ∈ C
    · -- Here x ∈ A ⊓ C and y = (x + y) - x ∈ B ⊓ C, and D ≤ A ⊔ B with A ⊓ B = ⊥, A ⊓ D = ⊥, B ⊓ D = ⊥
      -- If A ⊓ C ≰ B ⊔ D or B ⊓ C ≰ A ⊔ D we get rank 1; otherwise use the direct sum projection!
      -- Even simpler: since x ∈ A ⊓ C and y ∈ B ⊓ C, check whether x ∈ B ⊔ D!
      -- Actually, construct f1, f2 directly using injectivity of projections from D to A and B!
      let πA : ↥(A ⊔ B) →ₗ[K] A :=
        { toFun := fun z => ⟨Classical.choose (Submodule.mem_sup.mp z.2),
            (Classical.choose_spec (Submodule.mem_sup.mp z.2)).1⟩
          map_add' := fun z1 z2 => by
            apply Subtype.ext
            set a1 := Classical.choose (Submodule.mem_sup.mp z1.2)
            set a2 := Classical.choose (Submodule.mem_sup.mp z2.2)
            set a12 := Classical.choose (Submodule.mem_sup.mp (z1 + z2).2)
            rcases Classical.choose_spec (Submodule.mem_sup.mp z1.2) with ⟨ha1, b1, hb1, hab1⟩
            rcases Classical.choose_spec (Submodule.mem_sup.mp z2.2) with ⟨ha2, b2, hb2, hab2⟩
            rcases Classical.choose_spec (Submodule.mem_sup.mp (z1 + z2).2) with ⟨ha12, b12, hb12, hab12⟩
            have hsubA : a12 - (a1 + a2) ∈ A := A.sub_mem ha12 (A.add_mem ha1 ha2)
            have hsubB : a12 - (a1 + a2) ∈ B := by
              have hsum : a12 + b12 = (a1 + a2) + (b1 + b2) := by
                have h : a12 + b12 = (a1 + b1) + (a2 + b2) := by rw [hab12, hab1, hab2]; rfl
                rw [h]; abel
              have heq : a12 - (a1 + a2) = (b1 + b2) - b12 :=
                sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum]; abel)
              rw [heq]; exact B.sub_mem (B.add_mem hb1 hb2) hb12
            have h0 : a12 - (a1 + a2) = 0 := by
              have : a12 - (a1 + a2) ∈ A ⊓ B := ⟨hsubA, hsubB⟩
              rwa [hAB, Submodule.mem_bot] at this
            exact sub_eq_zero.mp h0
          map_smul' := fun c z => by
            apply Subtype.ext
            set a1 := Classical.choose (Submodule.mem_sup.mp z.2)
            set ac := Classical.choose (Submodule.mem_sup.mp (c • z).2)
            rcases Classical.choose_spec (Submodule.mem_sup.mp z.2) with ⟨ha1, b1, hb1, hab1⟩
            rcases Classical.choose_spec (Submodule.mem_sup.mp (c • z).2) with ⟨hac, bc, hbc, habc⟩
            have hsubA : ac - c • a1 ∈ A := A.sub_mem hac (A.smul_mem c ha1)
            have hsubB : ac - c • a1 ∈ B := by
              have hsum : ac + bc = c • a1 + c • b1 := by
                have h : ac + bc = c • (a1 + b1) := by rw [habc, hab1]; rfl
                rw [h, smul_add]
              have heq : ac - c • a1 = c • b1 - bc :=
                sub_eq_sub_iff_add_eq_add.mpr (by rw [hsum]; abel)
              rw [heq]; exact B.sub_mem (B.smul_mem c hb1) hbc
            have h0 : ac - c • a1 = 0 := by
              have : ac - c • a1 ∈ A ⊓ B := ⟨hsubA, hsubB⟩
              rwa [hAB, Submodule.mem_bot] at this
            exact sub_eq_zero.mp h0 }
      have hπA_eq : ∀ (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ B),
          (πA ⟨a + b, Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)⟩ : V) = a := by
        intro a ha b hb
        set z : ↥(A ⊔ B) := ⟨a + b, Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)⟩
        rcases Classical.choose_spec (Submodule.mem_sup.mp z.2) with ⟨ha', b', hb', hab'⟩
        have hsubA : Classical.choose (Submodule.mem_sup.mp z.2) - a ∈ A := A.sub_mem ha' ha
        have hsubB : Classical.choose (Submodule.mem_sup.mp z.2) - a ∈ B := by
          have heq : Classical.choose (Submodule.mem_sup.mp z.2) - a = b - b' :=
            sub_eq_sub_iff_add_eq_add.mpr (by rw [hab']; change a + b = b + a; exact add_comm a b)
          rw [heq]; exact B.sub_mem hb hb'
        have h0 : Classical.choose (Submodule.mem_sup.mp z.2) - a = 0 := by
          have : Classical.choose (Submodule.mem_sup.mp z.2) - a ∈ A ⊓ B := ⟨hsubA, hsubB⟩
          rwa [hAB, Submodule.mem_bot] at this
        exact sub_eq_zero.mp h0
      -- Linear functional φ on D with φ(x+y) = 1
      obtain ⟨φV, hφv, _⟩ := exists_functional_separating (K := K) (⊥ : Submodule K V) (by simpa using hne)
      -- Transfer φV|_D to πA(D) ≤ A and to πB(D) ≤ B
      let iD : D →ₗ[K] ↥(A ⊔ B) := Submodule.inclusion hDAB
      let jA : D →ₗ[K] A := πA.comp iD
      have hjA_inj : Function.Injective jA := by
        intro d1 d2 hd
        apply Subtype.ext
        have hsub : (d1 : V) - (d2 : V) ∈ B := by
          have hmem : (d1 : V) - (d2 : V) ∈ A ⊔ B := hDAB (D.sub_mem d1.2 d2.2)
          rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
          have h0 : a = 0 := by
            have hsub0 : (jA (d1 - d2) : V) = 0 := by
              rw [jA.map_sub, hd, sub_self]; rfl
            have h1 : (πA ⟨a + b, hab.symm ▸ hmem⟩ : V) = a := hπA_eq a ha b hb
            have h2 : (jA (d1 - d2) : V) = (πA ⟨a + b, hab.symm ▸ hmem⟩ : V) :=
              congrArg (fun u : ↥(A ⊔ B) => (πA u : V)) (Subtype.ext hab.symm)
            rw [← h1, ← h2, hsub0]
          rw [← hab, h0, zero_add]; exact hb
        have hbot : (d1 : V) - (d2 : V) ∈ B ⊓ D := ⟨hsub, D.sub_mem d1.2 d2.2⟩
        rw [hBD, Submodule.mem_bot] at hbot
        exact sub_eq_zero.mp hbot
      let eA : D ≃ₗ[K] LinearMap.range jA :=
        LinearEquiv.ofBijective jA.rangeRestrict
          ⟨fun u w h => hjA_inj (congrArg Subtype.val h), fun ⟨y, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
      let ψA0 : LinearMap.range jA →ₗ[K] K := (φV.comp D.subtype).comp eA.symm.toLinearMap
      obtain ⟨ψA, hψA⟩ := ψA0.exists_extend
      let f1_ab : ↥(A ⊔ B) →ₗ[K] K := ψA.comp πA
      obtain ⟨f1, hf1⟩ := f1_ab.exists_extend
      -- Symmetric construction for f2 via πB
      let πB : ↥(A ⊔ B) →ₗ[K] B :=
        { toFun := fun z => ⟨z.1 - (πA z : V), by
            rcases Classical.choose_spec (Submodule.mem_sup.mp z.2) with ⟨ha, b, hb, hab⟩
            have hsub : z.1 - Classical.choose (Submodule.mem_sup.mp z.2) = b :=
              (eq_sub_of_add_eq' hab).symm
            exact hsub ▸ hb⟩
          map_add' := fun z1 z2 => by apply Subtype.ext; change (z1.1 + z2.1) - (πA (z1 + z2) : V) = _; rw [map_add]; simp [sub_add_eq_sub_sub]; abel
          map_smul' := fun c z => by apply Subtype.ext; change c • z.1 - (πA (c • z) : V) = _; rw [map_smul]; simp [smul_sub] }
      let jB : D →ₗ[K] B := πB.comp iD
      have hjB_inj : Function.Injective jB := by
        intro d1 d2 hd
        apply Subtype.ext
        have hsub : (d1 : V) - (d2 : V) ∈ A := by
          have hsub0 : (jB (d1 - d2) : V) = 0 := by
            rw [jB.map_sub, hd, sub_self]; rfl
          have h0 : ((d1 : V) - (d2 : V)) - (πA (iD (d1 - d2)) : V) = 0 := hsub0
          have heq : (d1 : V) - (d2 : V) = (πA (iD (d1 - d2)) : V) := sub_eq_zero.mp h0
          rw [heq]; exact (πA (iD (d1 - d2))).2
        have hbot : (d1 : V) - (d2 : V) ∈ A ⊓ D := ⟨hsub, D.sub_mem d1.2 d2.2⟩
        rw [hAD, Submodule.mem_bot] at hbot
        exact sub_eq_zero.mp hbot
      let eB : D ≃ₗ[K] LinearMap.range jB :=
        LinearEquiv.ofBijective jB.rangeRestrict
          ⟨fun u w h => hjB_inj (congrArg Subtype.val h), fun ⟨y, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
      let ψB0 : LinearMap.range jB →ₗ[K] K := (φV.comp D.subtype).comp eB.symm.toLinearMap
      obtain ⟨ψB, hψB⟩ := ψB0.exists_extend
      let f2_ab : ↥(A ⊔ B) →ₗ[K] K := ψB.comp πB
      obtain ⟨f2, hf2⟩ := f2_ab.exists_extend
      have hf1B : ∀ b ∈ B, f1 b = 0 := by
        intro b hb
        have hmem : b ∈ A ⊔ B := Submodule.mem_sup_right hb
        have hval : f1 b = f1_ab ⟨b, hmem⟩ := LinearMap.congr_fun hf1 ⟨b, hmem⟩
        rw [hval]
        have h0 : (πA ⟨b, hmem⟩ : V) = 0 := by
          have := hπA_eq 0 A.zero_mem b hb
          simpa using this
        have h0' : πA ⟨b, hmem⟩ = 0 := Subtype.ext h0
        simp [f1_ab, h0']
      have hf2A : ∀ a ∈ A, f2 a = 0 := by
        intro a ha
        have hmem : a ∈ A ⊔ B := Submodule.mem_sup_left ha
        have hval : f2 a = f2_ab ⟨a, hmem⟩ := LinearMap.congr_fun hf2 ⟨a, hmem⟩
        rw [hval]
        have h0 : (πA ⟨a, hmem⟩ : V) = a := by
          have := hπA_eq a ha 0 B.zero_mem
          simpa using this
        have h0' : πB ⟨a, hmem⟩ = 0 := Subtype.ext (by simp [πB, h0])
        simp [f2_ab, h0']
      have hf1D : ∀ d (hd : d ∈ D), f1 d = φV d := by
        intro d hd
        have hval : f1 d = f1_ab ⟨d, hDAB hd⟩ := LinearMap.congr_fun hf1 ⟨d, hDAB hd⟩
        rw [hval]
        change ψA (jA ⟨d, hd⟩) = φV d
        have h1 : ψA (jA ⟨d, hd⟩) = ψA0 ⟨jA ⟨d, hd⟩, LinearMap.mem_range_self jA ⟨d, hd⟩⟩ :=
          LinearMap.congr_fun hψA ⟨jA ⟨d, hd⟩, LinearMap.mem_range_self jA ⟨d, hd⟩⟩
        rw [h1]
        have hsymm : eA.symm ⟨jA ⟨d, hd⟩, LinearMap.mem_range_self jA ⟨d, hd⟩⟩ = ⟨d, hd⟩ :=
          eA.symm_apply_apply ⟨d, hd⟩
        simp [ψA0, hsymm]
      have hf2D : ∀ d (hd : d ∈ D), f2 d = φV d := by
        intro d hd
        have hval : f2 d = f2_ab ⟨d, hDAB hd⟩ := LinearMap.congr_fun hf2 ⟨d, hDAB hd⟩
        rw [hval]
        change ψB (jB ⟨d, hd⟩) = φV d
        have h1 : ψB (jB ⟨d, hd⟩) = ψB0 ⟨jB ⟨d, hd⟩, LinearMap.mem_range_self jB ⟨d, hd⟩⟩ :=
          LinearMap.congr_fun hψB ⟨jB ⟨d, hd⟩, LinearMap.mem_range_self jB ⟨d, hd⟩⟩
        rw [h1]
        have hsymm : eB.symm ⟨jB ⟨d, hd⟩, LinearMap.mem_range_self jB ⟨d, hd⟩⟩ = ⟨d, hd⟩ :=
          eB.symm_apply_apply ⟨d, hd⟩
        simp [ψB0, hsymm]
      let F : V →ₗ[K] V :=
        { toFun := fun z => f1 z • x + f2 z • y
          map_add' := fun u w => by simp [add_smul]; abel
          map_smul' := fun c u => by simp [mul_smul, smul_add] }
      have hyC : y ∈ C := by
        have : y = (x + y) - x := by abel
        rw [this]; exact C.sub_mem (hDC hvD) hxC
      have hFxy : F (x + y) = x + y := by
        simp only [F, LinearMap.coe_mk, AddHom.coe_mk, hf1D _ hvD, hf2D _ hvD, hφv, one_smul]
      have hrange : LinearMap.range F ≤ Submodule.span K ({x, y} : Set V) := by
        rintro _ ⟨z, rfl⟩
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hrank : Module.finrank K (LinearMap.range F) ≤ 2 :=
        le_trans (Submodule.finrank_mono hrange) (finrank_span_pair_le' x y)
      refine ⟨F, ⟨x + y, hne, hFxy⟩, hrank, ?_, ?_, ?_, ?_⟩
      · intro z hz; simp [F, hf2A z hz]; exact A.smul_mem _ hxA
      · intro z hz; simp [F, hf1B z hz]; exact B.smul_mem _ hyB
      · intro z _; exact C.add_mem (C.smul_mem _ hxC) (C.smul_mem _ hyC)
      · intro z hz
        simp only [F, LinearMap.coe_mk, AddHom.coe_mk, hf1D z hz, hf2D z hz, ← smul_add]
        exact D.smul_mem _ hvD
    · obtain ⟨F, hFxy, hne', hr, hA, hB, hC, hD'⟩ :=
        rank_two_of_disjoint_flag (K := K) A B C D hAB hDC hxA hyB hvD hxC
      exact ⟨F, ⟨x + y, hne', hFxy⟩, hr, hA, hB, hC, hD'⟩
  push_neg at hD
  -- Case 6: D = ⊥ (so D is automatically preserved by every linear map!)
  subst hD
  by_cases hC : C ≠ ⊥
  · by_cases hCAB : ¬ C ≤ A ⊔ B
    · obtain ⟨v, hvC, hvAB⟩ := SetLike.not_le_iff_exists.mp hCAB
      exact mk_r1 (A ⊔ B) v hvAB (Or.inr le_sup_left) (Or.inr le_sup_right) (Or.inl hvC) (Or.inr bot_le)
    push_neg at hCAB
    by_cases hAC : A ⊓ C ≠ ⊥
    · obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAC
      have hvB : v ∉ B := fun hB => hne (by
        have : v ∈ A ⊓ B := ⟨hv.1, hB⟩; rwa [hAB, Submodule.mem_bot] at this)
      exact mk_r1 B v hvB (Or.inl hv.1) (Or.inr le_rfl) (Or.inl hv.2) (Or.inr bot_le)
    push_neg at hAC
    by_cases hBC : B ⊓ C ≠ ⊥
    · obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBC
      have hvA : v ∉ A := fun hA => hne (by
        have : v ∈ A ⊓ B := ⟨hA, hv.1⟩; rwa [hAB, Submodule.mem_bot] at this)
      exact mk_r1 A v hvA (Or.inr le_rfl) (Or.inl hv.1) (Or.inl hv.2) (Or.inr bot_le)
    push_neg at hBC
    obtain ⟨v, hvC, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    rcases Submodule.mem_sup.mp (hCAB hvC) with ⟨x, hxA, y, hyB, rfl⟩
    have hxC : x ∉ C := fun h => by
      have hx0 : x = 0 := by
        have : x ∈ A ⊓ C := ⟨hxA, h⟩; rwa [hAC, Submodule.mem_bot] at this
      have hy0 : y = 0 := by
        have : y ∈ B ⊓ C := ⟨hyB, by rwa [hx0, zero_add] at hvC⟩
        rwa [hBC, Submodule.mem_bot] at this
      exact hne (by simp [hx0, hy0])
    obtain ⟨F, hFxy, hne', hr, hA, hB, hC', _⟩ :=
      rank_two_of_disjoint_flag (K := K) A B C C hAB le_rfl hxA hyB hvC hxC
    exact ⟨F, ⟨x + y, hne', hFxy⟩, hr, hA, hB, hC', fun z hz => by
      rw [Submodule.mem_bot] at hz; simp [hz]⟩
  push_neg at hC
  subst hC
  by_cases hA : A ≠ ⊥
  · obtain ⟨v, hvA, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    have hvB : v ∉ B := fun hB => hne (by
      have : v ∈ A ⊓ B := ⟨hvA, hB⟩; rwa [hAB, Submodule.mem_bot] at this)
    exact mk_r1 B v hvB (Or.inl hvA) (Or.inr le_rfl) (Or.inr bot_le) (Or.inr bot_le)
  push_neg at hA
  subst hA
  by_cases hB : B ≠ ⊥
  · obtain ⟨v, hvB, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
    exact mk_r1 ⊥ v (by simpa using hne) (Or.inr le_rfl) (Or.inl hvB) (Or.inr le_rfl) (Or.inr le_rfl)
  push_neg at hB
  subst hB
  obtain ⟨v, hne⟩ := exists_ne (0 : V)
  exact mk_r1 ⊥ v (by simpa using hne) (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)

/-- Constructing a small-rank endomorphism `F : V0 →ₗ V0` commuting with `T` and preserving
`ker a, range b, ker c, range d` when `T = b ∘ a = d ∘ c` and `c ∘ d = 0`. -/
lemma exists_small_middle_endo {V0 V1 V2 : Type*}
    [AddCommGroup V0] [Module K V0] [FiniteDimensional K V0] [Nontrivial V0]
    [AddCommGroup V1] [Module K V1]
    [AddCommGroup V2] [Module K V2]
    (a : V0 →ₗ[K] V1) (b : V1 →ₗ[K] V0) (c : V0 →ₗ[K] V2) (d : V2 →ₗ[K] V0)
    (hT : b.comp a = d.comp c) (hcd : c.comp d = 0) :
    ∃ F : V0 →ₗ[K] V0,
      (∃ v : V0, v ≠ 0 ∧ F v = v) ∧
      Module.finrank K (LinearMap.range F) ≤ 2 ∧
      F.comp (b.comp a) = (b.comp a).comp F ∧
      (∀ z ∈ LinearMap.ker a, F z ∈ LinearMap.ker a) ∧
      (∀ z ∈ LinearMap.range b, F z ∈ LinearMap.range b) ∧
      (∀ z ∈ LinearMap.ker c, F z ∈ LinearMap.ker c) ∧
      (∀ z ∈ LinearMap.range d, F z ∈ LinearMap.range d) := by
  let T : V0 →ₗ[K] V0 := b.comp a
  have hT_dc : T = d.comp c := hT
  have hTd : ∀ u : V2, T (d u) = 0 := by
    intro u
    rw [hT_dc]
    change d (c (d u)) = 0
    have : c (d u) = 0 := LinearMap.congr_fun hcd u
    simp [this]
  have hTT : ∀ z : V0, T (T z) = 0 := by
    intro z
    have : T z = d (c z) := by rw [hT_dc]; rfl
    rw [this]; exact hTd (c z)
  have hT_mem_b : ∀ z : V0, T z ∈ LinearMap.range b := fun z => ⟨a z, rfl⟩
  have hT_mem_d : ∀ z : V0, T z ∈ LinearMap.range d := fun z => ⟨c z, by rw [hT_dc]; rfl⟩
  have hT_mem_kc : ∀ z : V0, T z ∈ LinearMap.ker c := by
    intro z
    rw [LinearMap.mem_ker]
    have : T z = d (c z) := by rw [hT_dc]; rfl
    rw [this]; exact LinearMap.congr_fun hcd (c z)
  by_cases hT0 : T = 0
  · have hDC : LinearMap.range d ≤ LinearMap.ker c := by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun hcd u
    obtain ⟨F, hfix, hrank, hka, hrb, hkc, hrd⟩ :=
      exists_small_endo_flag (K := K) (LinearMap.ker a) (LinearMap.range b)
        (LinearMap.ker c) (LinearMap.range d) hDC
    exact ⟨F, hfix, hrank, by simp [T, hT0], hka, hrb, hkc, hrd⟩
  · -- T ≠ 0
    have hexT : ∃ x : V0, T x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hT0 (LinearMap.ext h)
    have hchoose : ∃ x : V0, T x ≠ 0 ∧ (x ∈ LinearMap.range b ∨ ∀ z ∈ LinearMap.range b, T z = 0) := by
      by_cases hrb : ∃ x ∈ LinearMap.range b, T x ≠ 0
      · rcases hrb with ⟨x, hxb, hTx⟩; exact ⟨x, hTx, Or.inl hxb⟩
      · push_neg at hrb; rcases hexT with ⟨x, hTx⟩; exact ⟨x, hTx, Or.inr hrb⟩
    rcases hchoose with ⟨x, hTx, hx_case⟩
    have hf_ex : ∃ f : V0 →ₗ[K] K, f (T x) = 1 ∧ (T x ∉ LinearMap.ker a → ∀ z ∈ LinearMap.ker a, f z = 0) := by
      by_cases hka : T x ∈ LinearMap.ker a
      · obtain ⟨f, hf, _⟩ := exists_functional_separating (K := K) (⊥ : Submodule K V0) (by simpa using hTx)
        exact ⟨f, hf, fun h => (h hka).elim⟩
      · obtain ⟨f, hf, hf0⟩ := exists_functional_separating (K := K) (LinearMap.ker a) hka
        exact ⟨f, hf, fun _ => hf0⟩
    rcases hf_ex with ⟨f, hfx, hfka⟩
    let F : V0 →ₗ[K] V0 :=
      { toFun := fun z => f z • T x + f (T z) • x
        map_add' := fun u w => by simp [add_smul]; abel
        map_smul' := fun r u => by simp [mul_smul, smul_add] }
    have hF_Tx : F (T x) = T x := by simp [F, hfx, hTT x]
    have hrange : LinearMap.range F ≤ Submodule.span K ({T x, x} : Set V0) := by
      rintro _ ⟨z, rfl⟩
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hrank : Module.finrank K (LinearMap.range F) ≤ 2 :=
      le_trans (Submodule.finrank_mono hrange) (finrank_span_pair_le' (T x) x)
    refine ⟨F, ⟨T x, hTx, hF_Tx⟩, hrank, ?_, ?_, ?_, ?_, ?_⟩
    · ext z
      change f (T z) • T x + f (T (T z)) • x = T (f z • T x + f (T z) • x)
      simp [hTT]
    · intro z hz
      have hTz : T z = 0 := by change b (a z) = 0; rw [LinearMap.mem_ker.mp hz, map_zero]
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, hTz, map_zero, zero_smul, add_zero]
      by_cases hka : T x ∈ LinearMap.ker a
      · exact (LinearMap.ker a).smul_mem _ hka
      · rw [hfka hka z hz, zero_smul]; exact (LinearMap.ker a).zero_mem
    · intro z hz
      rcases hx_case with hxb | hrb0
      · exact (LinearMap.range b).add_mem ((LinearMap.range b).smul_mem _ (hT_mem_b x))
          ((LinearMap.range b).smul_mem _ hxb)
      · simp only [F, LinearMap.coe_mk, AddHom.coe_mk, hrb0 z hz, map_zero, zero_smul, add_zero]
        exact (LinearMap.range b).smul_mem _ (hT_mem_b x)
    · intro z hz
      have hTz : T z = 0 := by rw [hT_dc]; change d (c z) = 0; rw [LinearMap.mem_ker.mp hz, map_zero]
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, hTz, map_zero, zero_smul, add_zero]
      exact (LinearMap.ker c).smul_mem _ (hT_mem_kc x)
    · rintro _ ⟨u, rfl⟩
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, hTd u, map_zero, zero_smul, add_zero]
      exact (LinearMap.range d).smul_mem _ (hT_mem_d x)

/-- Lifting `F : V0 →ₗ V0` across an arm `(a : V0 →ₗ V1, b : V1 →ₗ V0)`. -/
lemma lift_arm {V0 V1 : Type*} [AddCommGroup V0] [Module K V0] [FiniteDimensional K V0]
    [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1]
    (a : V0 →ₗ[K] V1) (b : V1 →ₗ[K] V0) (F : V0 →ₗ[K] V0)
    (hcomm : F.comp (b.comp a) = (b.comp a).comp F)
    (hka : ∀ z ∈ LinearMap.ker a, F z ∈ LinearMap.ker a)
    (hrb : ∀ z ∈ LinearMap.range b, F z ∈ LinearMap.range b) :
    ∃ G : V1 →ₗ[K] V1,
      G.comp a = a.comp F ∧ b.comp G = F.comp b ∧
      Module.finrank K (LinearMap.range G) ≤ 2 * Module.finrank K (LinearMap.range F) := by
  obtain ⟨s, hs⟩ := exists_generalized_inverse (K := K) b
  obtain ⟨t, ht⟩ := exists_generalized_inverse (K := K) a
  let G1 : V1 →ₗ[K] V1 := s.comp (F.comp b)
  let G2 : V1 →ₗ[K] V1 := (LinearMap.id - s.comp b).comp (a.comp (F.comp t))
  let G : V1 →ₗ[K] V1 := G1 + G2
  have hGa : G.comp a = a.comp F := by
    ext z
    have hker : t (a z) - z ∈ LinearMap.ker a := by
      rw [LinearMap.mem_ker, map_sub]
      have : a (t (a z)) = a z := LinearMap.congr_fun ht z
      exact sub_eq_zero.mpr this
    have haFt : a (F (t (a z))) = a (F z) := by
      have := hka _ hker
      rw [LinearMap.mem_ker, map_sub, map_sub] at this
      exact sub_eq_zero.mp this
    have hFT : F (b (a z)) = b (a (F z)) := LinearMap.congr_fun hcomm z
    change s (F (b (a z))) + (a (F (t (a z))) - s (b (a (F (t (a z)))))) = a (F z)
    rw [haFt, hFT]
    abel
  have hbG : b.comp G = F.comp b := by
    ext y
    have hFby : F (b y) ∈ LinearMap.range b := hrb (b y) ⟨y, rfl⟩
    rcases hFby with ⟨w, hw⟩
    have hbsF : b (s (F (b y))) = F (b y) := by
      rw [← hw]
      exact LinearMap.congr_fun hs w
    have hbG2 : b (G2 y) = 0 := by
      change b (a (F (t y)) - s (b (a (F (t y))))) = 0
      rw [map_sub]
      have : b (s (b (a (F (t y))))) = b (a (F (t y))) := LinearMap.congr_fun hs (a (F (t y)))
      rw [this, sub_self]
    change b (s (F (b y)) + G2 y) = F (b y)
    rw [map_add, hbsF, hbG2, add_zero]
  have hrank : Module.finrank K (LinearMap.range G) ≤ 2 * Module.finrank K (LinearMap.range F) := by
    have hle : LinearMap.range G ≤ LinearMap.range G1 ⊔ LinearMap.range G2 := by
      rintro _ ⟨y, rfl⟩
      exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y, rfl⟩
    have hr1 : Module.finrank K (LinearMap.range G1) ≤ Module.finrank K (LinearMap.range F) := by
      have : LinearMap.range G1 ≤ Submodule.map s (LinearMap.range F) := by
        rintro _ ⟨y, rfl⟩; exact ⟨F (b y), ⟨b y, rfl⟩, rfl⟩
      exact le_trans (Submodule.finrank_mono this) (Submodule.finrank_map_le s _)
    have hr2 : Module.finrank K (LinearMap.range G2) ≤ Module.finrank K (LinearMap.range F) := by
      let L := (LinearMap.id - s.comp b).comp a
      have : LinearMap.range G2 ≤ Submodule.map L (LinearMap.range F) := by
        rintro _ ⟨y, rfl⟩; exact ⟨F (t y), ⟨t y, rfl⟩, rfl⟩
      exact le_trans (Submodule.finrank_mono this) (Submodule.finrank_map_le L _)
    calc Module.finrank K (LinearMap.range G)
        ≤ Module.finrank K (LinearMap.range G1 ⊔ LinearMap.range G2 : Submodule K V1) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank K (LinearMap.range G1) + Module.finrank K (LinearMap.range G2) :=
          finrank_sup_le' _ _
      _ ≤ Module.finrank K (LinearMap.range F) + Module.finrank K (LinearMap.range F) :=
          add_le_add hr1 hr2
      _ = 2 * Module.finrank K (LinearMap.range F) := by omega
  exact ⟨G, hGa, hbG, hrank⟩

end SmallBlock

/-! ## Section 5: Fitting's Lemma and RepFinite for EndB -/

section RepFiniteProof

open EndBSetup

/-- Every `EndB`-module carries an `F_2`-vector space structure (since `2 • x = 0`). -/
abbrev zmod2Module (N : Type) [AddCommGroup N] [Module EndB N] : Module (ZMod 2) N where
  smul c x := if c = 1 then x else 0
  one_smul x := by change (if (1 : ZMod 2) = 1 then x else 0) = x; simp
  mul_smul c d x := by
    change (if c * d = 1 then x else 0) = if c = 1 then (if d = 1 then x else 0) else 0
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;> simp
  smul_zero c := by change (if c = 1 then (0 : N) else 0) = 0; split_ifs <;> rfl
  smul_add c x y := by
    change (if c = 1 then x + y else 0) = (if c = 1 then x else 0) + (if c = 1 then y else 0)
    split_ifs <;> simp
  add_smul c d x := by
    change (if c + d = 1 then x else 0) = (if c = 1 then x else 0) + (if d = 1 then x else 0)
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h11]
      simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
      have h2 : (1 + 1 : EndB) = 0 := two_eq_zero_endB 1
      have h2x := congrArg (fun f : EndB => f • x) h2
      simp only [add_smul, one_smul, zero_smul] at h2x
      exact h2x.symm
  zero_smul x := by change (if (0 : ZMod 2) = 1 then x else 0) = 0; simp

lemma endB_smul_comm_zmod2 {N : Type} [AddCommGroup N] [Module EndB N]
    (r : EndB) (c : ZMod 2) (x : N) :
    letI := zmod2Module N
    r • (c • x) = c • (r • x) := by
  letI := zmod2Module N
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- Any `F_2`-linear endomorphism of `N` that commutes with the 7 generators is `EndB`-linear. -/
lemma isEndBLinear_of_comm_gens {N : Type} [AddCommGroup N] [Module EndB N]
    (Ψ : N →+ N)
    (h0 : ∀ x, Ψ (p0 • x) = p0 • Ψ x) (h1 : ∀ x, Ψ (p1 • x) = p1 • Ψ x)
    (h2 : ∀ x, Ψ (p2 • x) = p2 • Ψ x) (hA : ∀ x, Ψ (arrA • x) = arrA • Ψ x)
    (hB : ∀ x, Ψ (arrB • x) = arrB • Ψ x) (hC : ∀ x, Ψ (arrC • x) = arrC • Ψ x)
    (hD : ∀ x, Ψ (arrD • x) = arrD • Ψ x) :
    ∀ r : EndB, ∀ x : N, Ψ (r • x) = r • Ψ x := by
  let T : Subring EndB :=
    { carrier := {r | ∀ x : N, Ψ (r • x) = r • Ψ x}
      mul_mem' := fun hr hs x => by rw [mul_smul, hr, hs, ← mul_smul]
      one_mem' := fun x => by simp
      add_mem' := fun hr hs x => by rw [add_smul, map_add, hr, hs, ← add_smul]
      zero_mem' := fun x => by simp
      neg_mem' := fun hr x => by rw [neg_smul, map_neg, hr, ← neg_smul] }
  have hsub : Subring.closure ({p0, p1, p2, arrA, arrB, arrC, arrD} : Set EndB) ≤ T := by
    rw [Subring.closure_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  intro r
  exact hsub (mem_subring_generators r)

/-- Fitting's Lemma: on a finite-dimensional indecomposable `EndB`-module `N`, any `EndB`-linear
endomorphism with a nonzero fixed point is surjective. -/
lemma surjective_of_fixed_point {N : Type} [AddCommGroup N] [Module EndB N]
    (hfin : letI := zmod2Module N; FiniteDimensional (ZMod 2) N)
    (hind : IsIndecomposable EndB N)
    (Ψ : N →ₗ[EndB] N) {v : N} (hv : v ≠ 0) (hfix : Ψ v = v) :
    Function.Surjective Ψ := by
  letI := zmod2Module N
  haveI : FiniteDimensional (ZMod 2) N := hfin
  let ΨZ : N →ₗ[ZMod 2] N :=
    { toFun := Ψ
      map_add' := Ψ.map_add
      map_smul' := fun c x => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  have hpowZ : ∀ k x, (ΨZ ^ k) x = (Ψ ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change ΨZ ((ΨZ ^ k) x) = Ψ ((Ψ ^ k) x)
      rw [ih]; rfl
  -- Pigeonhole on finrank of ker (ΨZ ^ k) ≤ finrank N: there exists m with ker(Ψ^{2m}) = ker(Ψ^m)
  let d := Module.finrank (ZMod 2) N
  have hker_mono : ∀ i j, i ≤ j → LinearMap.ker (ΨZ ^ i) ≤ LinearMap.ker (ΨZ ^ j) := by
    intro i j hij x hx
    rw [LinearMap.mem_ker] at hx ⊢
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [add_comm, pow_add]
    change (ΨZ ^ t) ((ΨZ ^ i) x) = 0
    rw [hx, map_zero]
  have hstab : ∃ m ≤ d, LinearMap.ker (ΨZ ^ m) = LinearMap.ker (ΨZ ^ (m + 1)) := by
    by_contra h
    push Not at h
    have hstrict : ∀ k ≤ d + 1, k ≤ Module.finrank (ZMod 2) (LinearMap.ker (ΨZ ^ k)) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : LinearMap.ker (ΨZ ^ k) < LinearMap.ker (ΨZ ^ (k + 1)) :=
          lt_of_le_of_ne (hker_mono k (k + 1) (Nat.le_succ k)) (h k (by omega))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have hbig := hstrict (d + 1) le_rfl
    have hle := Submodule.finrank_le (LinearMap.ker (ΨZ ^ (d + 1)))
    omega
  obtain ⟨m, _, hm⟩ := hstab
  have hker_all : ∀ k, LinearMap.ker (ΨZ ^ (m + k)) = LinearMap.ker (ΨZ ^ m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        have h1 : (ΨZ ^ k) x ∈ LinearMap.ker (ΨZ ^ (m + 1)) := by
          rw [LinearMap.mem_ker]
          have : (ΨZ ^ (m + 1)) ((ΨZ ^ k) x) = (ΨZ ^ (m + (k + 1))) x := by
            rw [← Module.End.mul_apply, ← pow_add]; congr 2; omega
          rw [this, hx]
        rw [← hm, LinearMap.mem_ker] at h1
        have h2 : (ΨZ ^ (m + k)) x = 0 := by
          have : (ΨZ ^ m) ((ΨZ ^ k) x) = (ΨZ ^ (m + k)) x := by
            rw [← Module.End.mul_apply, ← pow_add]
          rw [← this, h1]
        rw [← ih]; exact h2
      · exact hker_mono m (m + (k + 1)) (by omega)
  have hker2m : LinearMap.ker (ΨZ ^ (m + m)) = LinearMap.ker (ΨZ ^ m) := hker_all m
  -- Now range (Ψ^m) and ker (Ψ^m) are complementary EndB-submodules!
  have hinf : LinearMap.range (Ψ ^ m) ⊓ LinearMap.ker (Ψ ^ m) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨y, rfl⟩, hx⟩
    rw [Submodule.mem_bot]
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx
    have hy : y ∈ LinearMap.ker (ΨZ ^ (m + m)) := by
      rw [LinearMap.mem_ker, hpowZ, pow_add]
      exact hx
    rw [hker2m, LinearMap.mem_ker, hpowZ] at hy
    exact hy
  have hsup : LinearMap.range (Ψ ^ m) ⊔ LinearMap.ker (Ψ ^ m) = ⊤ := by
    -- By rank-nullity over ZMod 2, finrank(range ΨZ^m ⊔ ker ΨZ^m) = finrank N!
    have hinfZ : LinearMap.range (ΨZ ^ m) ⊓ LinearMap.ker (ΨZ ^ m) = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨h1, h2⟩
      have hx : x ∈ LinearMap.range (Ψ ^ m) ⊓ LinearMap.ker (Ψ ^ m) := by
        refine ⟨?_, ?_⟩
        · rcases h1 with ⟨y, rfl⟩; exact ⟨y, (hpowZ m y).symm⟩
        · simp only [SetLike.mem_coe, LinearMap.mem_ker, ← hpowZ]; exact h2
      rw [hinf] at hx; exact hx
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (ΨZ ^ m)) (LinearMap.ker (ΨZ ^ m))
    rw [hinfZ, finrank_bot, add_zero] at hdim
    have hrn := LinearMap.finrank_range_add_finrank_ker (ΨZ ^ m)
    have htopZ : LinearMap.range (ΨZ ^ m) ⊔ LinearMap.ker (ΨZ ^ m) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hdim.trans hrn)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ LinearMap.range (ΨZ ^ m) ⊔ LinearMap.ker (ΨZ ^ m) := by rw [htopZ]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨a, ⟨u, rfl⟩, b, hb, rfl⟩
    exact Submodule.add_mem_sup ⟨u, (hpowZ m u).symm⟩ (by rw [LinearMap.mem_ker, ← hpowZ]; exact hb)
  have hcompl : IsCompl (LinearMap.range (Ψ ^ m)) (LinearMap.ker (Ψ ^ m)) :=
    ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  have hv_mem : v ∈ LinearMap.range (Ψ ^ m) := by
    have hfix_pow : ∀ k : ℕ, (Ψ ^ k) v = v := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ']; change Ψ ((Ψ ^ k) v) = v; rw [ih, hfix]
    exact ⟨v, hfix_pow m⟩
  have hrange_ne : LinearMap.range (Ψ ^ m) ≠ ⊥ := fun h => hv (by rw [h] at hv_mem; exact hv_mem)
  rcases hind.2 _ _ hcompl with hbot | hker_bot
  · exact (hrange_ne hbot).elim
  · have hrange_top : LinearMap.range (Ψ ^ m) = ⊤ := by
      have := hcompl.sup_eq_top
      rwa [hker_bot, sup_bot_eq] at this
    by_cases hm0 : m = 0
    · rw [hm0, zero_add, pow_one] at hm
      have hinjZ : Function.Injective ΨZ := by
        rw [← LinearMap.ker_eq_bot, ← hm]
        ext x; simp [LinearMap.mem_ker]
      exact (LinearMap.injective_iff_surjective.mp hinjZ)
    · intro y
      have hy : y ∈ LinearMap.range (Ψ ^ m) := by rw [hrange_top]; trivial
      rcases hy with ⟨u, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      exact ⟨(Ψ ^ k) u, by rw [pow_succ']; rfl⟩

/-- Every finitely generated indecomposable `EndB`-module has `F_2`-dimension at most 10. -/
lemma finrank_le_ten_of_indecomposable {N : Type} [AddCommGroup N] [Module EndB N]
    (hfinB : Module.Finite EndB N) (hind : IsIndecomposable EndB N) :
    letI := zmod2Module N
    FiniteDimensional (ZMod 2) N ∧ Module.finrank (ZMod 2) N ≤ 10 := by
  letI := zmod2Module N
  -- First show N is finite-dimensional over ZMod 2 (since EndB is finite!)
  have hfinEndB : Finite EndB := by
    haveI : Fintype (Alg × ModM) := inferInstance
    exact Finite.of_injective (fun f : EndB => (f : Alg × ModM → Alg × ModM))
      (fun f g h => LinearMap.ext (congrFun h))
  have hfinN : Finite N := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := EndB) (M := N)
    let φ : (s → EndB) → N := fun f => ∑ x ∈ s.attach, f x • x.1
    have hsurj : Function.Surjective φ := by
      intro y
      have hy : y ∈ Submodule.span EndB (s : Set N) := by rw [hs]; trivial
      rw [Submodule.mem_span_finset] at hy
      rcases hy with ⟨c, _, hc⟩
      refine ⟨fun x => c x.1, ?_⟩
      dsimp [φ]
      rw [← hc]
      exact Finset.sum_attach s (fun x => c x • x)
    exact Finite.of_surjective φ hsurj
  have : Finite N := hfinN
  have : FiniteDimensional (ZMod 2) N := Module.Finite.of_finite
  refine ⟨inferInstance, ?_⟩
  -- Define ZMod 2-linear actions of the 7 generators on N
  let act (r : EndB) : N →ₗ[ZMod 2] N :=
    { toFun := fun x => r • x
      map_add' := fun x y => smul_add r x y
      map_smul' := fun c x => endB_smul_comm_zmod2 r c x }
  let V0 : Submodule (ZMod 2) N := LinearMap.range (act p0)
  let V1 : Submodule (ZMod 2) N := LinearMap.range (act p1)
  let V2 : Submodule (ZMod 2) N := LinearMap.range (act p2)
  have hdecomp : ∀ x : N, act p0 x + act p1 x + act p2 x = x := by
    intro x
    change p0 • x + p1 • x + p2 • x = x
    rw [← add_smul, ← add_smul, p0_add_p1_add_p2, one_smul]
  have hp00 : ∀ x : N, p0 • (p0 • x) = p0 • x := fun x => by rw [← mul_smul, p0_mul_p0]
  have hp11 : ∀ x : N, p1 • (p1 • x) = p1 • x := fun x => by rw [← mul_smul, p1_mul_p1]
  have hp22 : ∀ x : N, p2 • (p2 • x) = p2 • x := fun x => by rw [← mul_smul, p2_mul_p2]
  have hp01 : ∀ x : N, p0 • (p1 • x) = 0 := fun x => by rw [← mul_smul, p0_mul_p1, zero_smul]
  have hp10 : ∀ x : N, p1 • (p0 • x) = 0 := fun x => by rw [← mul_smul, p1_mul_p0, zero_smul]
  have hp02 : ∀ x : N, p0 • (p2 • x) = 0 := fun x => by rw [← mul_smul, p0_mul_p2, zero_smul]
  have hp20 : ∀ x : N, p2 • (p0 • x) = 0 := fun x => by rw [← mul_smul, p2_mul_p0, zero_smul]
  have hp12 : ∀ x : N, p1 • (p2 • x) = 0 := fun x => by rw [← mul_smul, p1_mul_p2, zero_smul]
  have hp21 : ∀ x : N, p2 • (p1 • x) = 0 := fun x => by rw [← mul_smul, p2_mul_p1, zero_smul]
  -- Case split on whether V0 is nontrivial
  by_cases hV0 : Nontrivial V0
  · haveI : Nontrivial V0 := hV0
    -- Define a : V0 -> V1, b : V1 -> V0, c : V0 -> V2, d : V2 -> V0
    let aL : V0 →ₗ[ZMod 2] V1 :=
      { toFun := fun x => ⟨arrA • x.1, ⟨arrA • x.1, by
          change p1 • (arrA • x.1) = arrA • x.1
          rw [← mul_smul, p1_mul_arrA]⟩⟩
        map_add' := fun x y => by apply Subtype.ext; exact smul_add arrA x.1 y.1
        map_smul' := fun c x => by apply Subtype.ext; exact endB_smul_comm_zmod2 arrA c x.1 }
    let bL : V1 →ₗ[ZMod 2] V0 :=
      { toFun := fun x => ⟨arrB • x.1, ⟨arrB • x.1, by
          change p0 • (arrB • x.1) = arrB • x.1
          rw [← mul_smul, p0_mul_arrB]⟩⟩
        map_add' := fun x y => by apply Subtype.ext; exact smul_add arrB x.1 y.1
        map_smul' := fun c x => by apply Subtype.ext; exact endB_smul_comm_zmod2 arrB c x.1 }
    let cL : V0 →ₗ[ZMod 2] V2 :=
      { toFun := fun x => ⟨arrC • x.1, ⟨arrC • x.1, by
          change p2 • (arrC • x.1) = arrC • x.1
          rw [← mul_smul, p2_mul_arrC]⟩⟩
        map_add' := fun x y => by apply Subtype.ext; exact smul_add arrC x.1 y.1
        map_smul' := fun c x => by apply Subtype.ext; exact endB_smul_comm_zmod2 arrC c x.1 }
    let dL : V2 →ₗ[ZMod 2] V0 :=
      { toFun := fun x => ⟨arrD • x.1, ⟨arrD • x.1, by
          change p0 • (arrD • x.1) = arrD • x.1
          rw [← mul_smul, p0_mul_arrD]⟩⟩
        map_add' := fun x y => by apply Subtype.ext; exact smul_add arrD x.1 y.1
        map_smul' := fun c x => by apply Subtype.ext; exact endB_smul_comm_zmod2 arrD c x.1 }
    have hT : bL.comp aL = dL.comp cL := by
      ext x
      change arrB • (arrA • x.1) = arrD • (arrC • x.1)
      rw [← mul_smul, ← mul_smul, ba_eq_dc]
    have hcd : cL.comp dL = 0 := by
      ext x
      change arrC • (arrD • x.1) = 0
      rw [← mul_smul, cd_eq_zero, zero_smul]
    obtain ⟨F, ⟨v0, hv0ne, hFv0⟩, hrF, hcomm, hka, hrb, hkc, hrd⟩ :=
      exists_small_middle_endo (K := ZMod 2) aL bL cL dL hT hcd
    obtain ⟨G, hGa, hbG, hrG⟩ := lift_arm (K := ZMod 2) aL bL F hcomm hka hrb
    obtain ⟨H, hHc, hdH, hrH⟩ := lift_arm (K := ZMod 2) cL dL F (by rw [← hT]; exact hcomm) hkc hrd
    -- Assemble Ψ : N →ₗ[EndB] N via x ↦ F(p0 x) + G(p1 x) + H(p2 x)
    let π0 : N →ₗ[ZMod 2] V0 := (act p0).rangeRestrict
    let π1 : N →ₗ[ZMod 2] V1 := (act p1).rangeRestrict
    let π2 : N →ₗ[ZMod 2] V2 := (act p2).rangeRestrict
    let ΨZ : N →ₗ[ZMod 2] N :=
      V0.subtype.comp (F.comp π0) + V1.subtype.comp (G.comp π1) + V2.subtype.comp (H.comp π2)
    have hV0_p0 : ∀ y : V0, p0 • y.1 = y.1 := by rintro ⟨_, u, rfl⟩; exact hp00 u
    have hV0_p1 : ∀ y : V0, p1 • y.1 = 0 := by rintro ⟨_, u, rfl⟩; exact hp10 u
    have hV0_p2 : ∀ y : V0, p2 • y.1 = 0 := by rintro ⟨_, u, rfl⟩; exact hp20 u
    have hV1_p0 : ∀ y : V1, p0 • y.1 = 0 := by rintro ⟨_, u, rfl⟩; exact hp01 u
    have hV1_p1 : ∀ y : V1, p1 • y.1 = y.1 := by rintro ⟨_, u, rfl⟩; exact hp11 u
    have hV1_p2 : ∀ y : V1, p2 • y.1 = 0 := by rintro ⟨_, u, rfl⟩; exact hp21 u
    have hV2_p0 : ∀ y : V2, p0 • y.1 = 0 := by rintro ⟨_, u, rfl⟩; exact hp02 u
    have hV2_p1 : ∀ y : V2, p1 • y.1 = 0 := by rintro ⟨_, u, rfl⟩; exact hp12 u
    have hV2_p2 : ∀ y : V2, p2 • y.1 = y.1 := by rintro ⟨_, u, rfl⟩; exact hp22 u
    have hΨ_p0 : ∀ x, ΨZ (p0 • x) = p0 • ΨZ x := by
      intro x
      have h0 : π0 (p0 • x) = π0 x := Subtype.ext (hp00 x)
      have h1 : π1 (p0 • x) = 0 := Subtype.ext (hp10 x)
      have h2 : π2 (p0 • x) = 0 := Subtype.ext (hp20 x)
      simp [ΨZ, h0, h1, h2, smul_add, hV0_p0, hV1_p0, hV2_p0]
    have hΨ_p1 : ∀ x, ΨZ (p1 • x) = p1 • ΨZ x := by
      intro x
      have h0 : π0 (p1 • x) = 0 := Subtype.ext (hp01 x)
      have h1 : π1 (p1 • x) = π1 x := Subtype.ext (hp11 x)
      have h2 : π2 (p1 • x) = 0 := Subtype.ext (hp21 x)
      simp [ΨZ, h0, h1, h2, smul_add, hV0_p1, hV1_p1, hV2_p1]
    have hΨ_p2 : ∀ x, ΨZ (p2 • x) = p2 • ΨZ x := by
      intro x
      have h0 : π0 (p2 • x) = 0 := Subtype.ext (hp02 x)
      have h1 : π1 (p2 • x) = 0 := Subtype.ext (hp12 x)
      have h2 : π2 (p2 • x) = π2 x := Subtype.ext (hp22 x)
      simp [ΨZ, h0, h1, h2, smul_add, hV0_p2, hV1_p2, hV2_p2]
    have hΨ_A : ∀ x, ΨZ (arrA • x) = arrA • ΨZ x := by
      intro x
      have hA_on : arrA • x = (aL (π0 x)).1 := by
        change arrA • x = arrA • (p0 • x)
        rw [← mul_smul, arrA_mul_p0]
      have h0 : π0 (arrA • x) = 0 := Subtype.ext (by rw [hA_on]; exact hV1_p0 _)
      have h1 : π1 (arrA • x) = aL (π0 x) := Subtype.ext (by rw [hA_on]; exact hV1_p1 _)
      have h2 : π2 (arrA • x) = 0 := Subtype.ext (by rw [hA_on]; exact hV1_p2 _)
      have hA_V1 : ∀ y : V1, arrA • y.1 = 0 := by
        rintro ⟨_, u, rfl⟩
        change arrA • (p1 • u) = 0
        rw [← mul_smul, ← arrA_mul_p0, mul_assoc, p0_mul_p1, mul_zero, zero_smul]
      have hA_V2 : ∀ y : V2, arrA • y.1 = 0 := by
        rintro ⟨_, u, rfl⟩
        change arrA • (p2 • u) = 0
        rw [← mul_smul, ← arrA_mul_p0, mul_assoc, p0_mul_p2, mul_zero, zero_smul]
      simp only [ΨZ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        h0, h1, h2, map_zero, Submodule.coe_zero, zero_add, add_zero, smul_add, hA_V1, hA_V2]
      exact congrArg Subtype.val (LinearMap.congr_fun hGa (π0 x))
    have hΨ_B : ∀ x, ΨZ (arrB • x) = arrB • ΨZ x := by
      intro x
      have hB_on : arrB • x = (bL (π1 x)).1 := by
        change arrB • x = arrB • (p1 • x)
        rw [← mul_smul, arrB_mul_p1]
      have h0 : π0 (arrB • x) = bL (π1 x) := Subtype.ext (by rw [hB_on]; exact hV0_p0 _)
      have h1 : π1 (arrB • x) = 0 := Subtype.ext (by rw [hB_on]; exact hV0_p1 _)
      have h2 : π2 (arrB • x) = 0 := Subtype.ext (by rw [hB_on]; exact hV0_p2 _)
      have hB_V0 : ∀ y : V0, arrB • y.1 = 0 := by
        rintro ⟨_, u, rfl⟩
        change arrB • (p0 • u) = 0
        rw [← mul_smul, ← arrB_mul_p1, mul_assoc, p1_mul_p0, mul_zero, zero_smul]
      have hB_V2 : ∀ y : V2, arrB • y.1 = 0 := by
        rintro ⟨_, u, rfl⟩
        change arrB • (p2 • u) = 0
        rw [← mul_smul, ← arrB_mul_p1, mul_assoc, p1_mul_p2, mul_zero, zero_smul]
      simp only [ΨZ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        h0, h1, h2, map_zero, Submodule.coe_zero, zero_add, add_zero, smul_add, hB_V0, hB_V2]
      exact (congrArg Subtype.val (LinearMap.congr_fun hbG (π1 x))).symm
    have hΨ_C : ∀ x, ΨZ (arrC • x) = arrC • ΨZ x := by
      intro x
      have hC_on : arrC • x = (cL (π0 x)).1 := by
        change arrC • x = arrC • (p0 • x)
        rw [← mul_smul, arrC_mul_p0]
      have h0 : π0 (arrC • x) = 0 := Subtype.ext (by rw [hC_on]; exact hV2_p0 _)
      have h1 : π1 (arrC • x) = 0 := Subtype.ext (by rw [hC_on]; exact hV2_p1 _)
      have h2 : π2 (arrC • x) = cL (π0 x) := Subtype.ext (by rw [hC_on]; exact hV2_p2 _)
      have hC_V1 : ∀ y : V1, arrC • y.1 = 0 := by
        rintro ⟨_, u, rfl⟩
        change arrC • (p1 • u) = 0
        rw [← mul_smul, ← arrC_mul_p0, mul_assoc, p0_mul_p1, mul_zero, zero_smul]
      have hC_V2 : ∀ y : V2, arrC • y.1 = 0 := by
        rintro ⟨_, u, rfl⟩
        change arrC • (p2 • u) = 0
        rw [← mul_smul, ← arrC_mul_p0, mul_assoc, p0_mul_p2, mul_zero, zero_smul]
      simp only [ΨZ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        h0, h1, h2, map_zero, Submodule.coe_zero, zero_add, add_zero, smul_add, hC_V1, hC_V2]
      exact congrArg Subtype.val (LinearMap.congr_fun hHc (π0 x))
    have hΨ_D : ∀ x, ΨZ (arrD • x) = arrD • ΨZ x := by
      intro x
      have hD_on : arrD • x = (dL (π2 x)).1 := by
        change arrD • x = arrD • (p2 • x)
        rw [← mul_smul, arrD_mul_p2]
      have h0 : π0 (arrD • x) = dL (π2 x) := Subtype.ext (by rw [hD_on]; exact hV0_p0 _)
      have h1 : π1 (arrD • x) = 0 := Subtype.ext (by rw [hD_on]; exact hV0_p1 _)
      have h2 : π2 (arrD • x) = 0 := Subtype.ext (by rw [hD_on]; exact hV0_p2 _)
      have hD_V0 : ∀ y : V0, arrD • y.1 = 0 := by
        rintro ⟨_, u, rfl⟩
        change arrD • (p0 • u) = 0
        rw [← mul_smul, ← arrD_mul_p2, mul_assoc, p2_mul_p0, mul_zero, zero_smul]
      have hD_V1 : ∀ y : V1, arrD • y.1 = 0 := by
        rintro ⟨_, u, rfl⟩
        change arrD • (p1 • u) = 0
        rw [← mul_smul, ← arrD_mul_p2, mul_assoc, p2_mul_p1, mul_zero, zero_smul]
      simp only [ΨZ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        h0, h1, h2, map_zero, Submodule.coe_zero, zero_add, add_zero, smul_add, hD_V0, hD_V1]
      exact (congrArg Subtype.val (LinearMap.congr_fun hdH (π2 x))).symm
    let Ψ : N →ₗ[EndB] N :=
      { toFun := ΨZ
        map_add' := ΨZ.map_add
        map_smul' := isEndBLinear_of_comm_gens ΨZ.toAddMonoidHom
          hΨ_p0 hΨ_p1 hΨ_p2 hΨ_A hΨ_B hΨ_C hΨ_D }
    have hv_ne : v0.1 ≠ 0 := fun h => hv0ne (Subtype.ext h)
    have hΨv : Ψ v0.1 = v0.1 := by
      have h0 : π0 v0.1 = v0 := Subtype.ext (hV0_p0 v0)
      have h1 : π1 v0.1 = 0 := Subtype.ext (hV0_p1 v0)
      have h2 : π2 v0.1 = 0 := Subtype.ext (hV0_p2 v0)
      change (F (π0 v0.1) : N) + (G (π1 v0.1) : N) + (H (π2 v0.1) : N) = v0.1
      rw [h0, h1, h2, hFv0, map_zero, map_zero]
      simp
    have hsurj := surjective_of_fixed_point inferInstance hind Ψ hv_ne hΨv
    have hrangeZ : LinearMap.range ΨZ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hle : LinearMap.range ΨZ ≤
        Submodule.map V0.subtype (LinearMap.range F) ⊔
        Submodule.map V1.subtype (LinearMap.range G) ⊔
        Submodule.map V2.subtype (LinearMap.range H) := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup
        (Submodule.add_mem_sup ⟨F (π0 x), ⟨π0 x, rfl⟩, rfl⟩ ⟨G (π1 x), ⟨π1 x, rfl⟩, rfl⟩)
        ⟨H (π2 x), ⟨π2 x, rfl⟩, rfl⟩
    have hdimN : Module.finrank (ZMod 2) N = Module.finrank (ZMod 2) (LinearMap.range ΨZ) := by
      rw [hrangeZ, finrank_top]
    have hM0 : Module.finrank (ZMod 2) (Submodule.map V0.subtype (LinearMap.range F)) ≤
        Module.finrank (ZMod 2) (LinearMap.range F) := Submodule.finrank_map_le _ _
    have hM1 : Module.finrank (ZMod 2) (Submodule.map V1.subtype (LinearMap.range G)) ≤
        Module.finrank (ZMod 2) (LinearMap.range G) := Submodule.finrank_map_le _ _
    have hM2 : Module.finrank (ZMod 2) (Submodule.map V2.subtype (LinearMap.range H)) ≤
        Module.finrank (ZMod 2) (LinearMap.range H) := Submodule.finrank_map_le _ _
    have hs1 := finrank_sup_le' (Submodule.map V0.subtype (LinearMap.range F))
      (Submodule.map V1.subtype (LinearMap.range G))
    have hs2 := finrank_sup_le'
      (Submodule.map V0.subtype (LinearMap.range F) ⊔ Submodule.map V1.subtype (LinearMap.range G))
      (Submodule.map V2.subtype (LinearMap.range H))
    have hmono_r := Submodule.finrank_mono hle
    omega
  · -- V0 is trivial: p0 • x = 0 for all x, so arrA, arrB, arrC, arrD all act as 0!
    have hp0_zero : ∀ x : N, p0 • x = 0 := by
      intro x
      have hsub : Subsingleton V0 := not_nontrivial_iff_subsingleton.mp hV0
      exact congrArg Subtype.val (Subsingleton.elim (⟨p0 • x, ⟨x, rfl⟩⟩ : V0) 0)
    have hA0 : ∀ x : N, arrA • x = 0 := fun x => by
      rw [← arrA_eq, mul_smul, mul_smul, hp0_zero, smul_zero, smul_zero]
    have hB0 : ∀ x : N, arrB • x = 0 := fun x => by
      rw [← arrB_eq, mul_smul, mul_smul, hp0_zero]
    have hC0 : ∀ x : N, arrC • x = 0 := fun x => by
      rw [← arrC_eq, mul_smul, mul_smul, hp0_zero, smul_zero, smul_zero]
    have hD0 : ∀ x : N, arrD • x = 0 := fun x => by
      rw [← arrD_eq, mul_smul, mul_smul, hp0_zero]
    -- Since N is nontrivial and x = p1•x + p2•x, pick nonzero v in V1 or V2 and project onto span{v}
    haveI : Nontrivial N := hind.1
    obtain ⟨w, hwne⟩ := exists_ne (0 : N)
    have hsum12 : p1 • w + p2 • w = w := by
      have := hdecomp w
      simpa [act, hp0_zero w] using this
    have hpick : ∃ v : N, v ≠ 0 ∧ ((p1 • v = v ∧ p2 • v = 0) ∨ (p1 • v = 0 ∧ p2 • v = v)) := by
      by_cases h1 : p1 • w ≠ 0
      · exact ⟨p1 • w, h1, Or.inl ⟨hp11 w, hp21 w⟩⟩
      · push_neg at h1
        have h2 : p2 • w ≠ 0 := by intro h; rw [h1, h, add_zero] at hsum12; exact hwne hsum12.symm
        exact ⟨p2 • w, h2, Or.inr ⟨hp12 w, hp22 w⟩⟩
    rcases hpick with ⟨v, hvne, hv12⟩
    classical
    -- Build rank-1 EndB-linear projection onto span{v}
    obtain ⟨f, hfv, hf0⟩ := exists_functional_separating (K := ZMod 2)
      (if p1 • v = v then V2 else V1) (by
        split_ifs with h1
        · rintro ⟨u, hu⟩
          have hu' : p2 • u = v := hu
          have : p2 • v = v := by rw [← hu']; exact hp22 u
          rcases hv12 with ⟨_, h2⟩ | ⟨h1', _⟩
          · exact hvne (this.symm.trans h2)
          · exact hvne (h1.symm.trans h1')
        · rintro ⟨u, hu⟩
          have hu' : p1 • u = v := hu
          have : p1 • v = v := by rw [← hu']; exact hp11 u
          exact h1 this)
    let ΨZ : N →ₗ[ZMod 2] N :=
      { toFun := fun x => f x • v
        map_add' := fun x y => by simp [add_smul]
        map_smul' := fun c x => by simp [mul_smul] }
    have hΨ_p0 : ∀ x, ΨZ (p0 • x) = p0 • ΨZ x := fun x => by
      simp [ΨZ, hp0_zero]
    have hΨ_p1 : ∀ x, ΨZ (p1 • x) = p1 • ΨZ x := by
      intro x
      have hxsum : x = p1 • x + p2 • x := by
        have := hdecomp x; simpa [act, hp0_zero x] using this.symm
      rcases hv12 with ⟨h1v, h2v⟩ | ⟨h1v, h2v⟩
      · have hfx2 : f (p2 • x) = 0 := hf0 (p2 • x) (by rw [if_pos h1v]; exact ⟨x, rfl⟩)
        have hfx : f x = f (p1 • x) := by
          conv_lhs => rw [hxsum]
          rw [map_add, hfx2, add_zero]
        change f (p1 • x) • v = p1 • (f x • v)
        rw [endB_smul_comm_zmod2, h1v, hfx]
      · have hne1 : ¬ p1 • v = v := fun h => hvne (h.symm.trans h1v)
        have hfx1 : f (p1 • x) = 0 := hf0 (p1 • x) (by rw [if_neg hne1]; exact ⟨x, rfl⟩)
        change f (p1 • x) • v = p1 • (f x • v)
        rw [endB_smul_comm_zmod2, h1v, hfx1, zero_smul, smul_zero]
    have hΨ_p2 : ∀ x, ΨZ (p2 • x) = p2 • ΨZ x := by
      intro x
      have hxsum : x = p1 • x + p2 • x := by
        have := hdecomp x; simpa [act, hp0_zero x] using this.symm
      rcases hv12 with ⟨h1v, h2v⟩ | ⟨h1v, h2v⟩
      · have hfx2 : f (p2 • x) = 0 := hf0 (p2 • x) (by rw [if_pos h1v]; exact ⟨x, rfl⟩)
        change f (p2 • x) • v = p2 • (f x • v)
        rw [endB_smul_comm_zmod2, h2v, hfx2, zero_smul, smul_zero]
      · have hne1 : ¬ p1 • v = v := fun h => hvne (h.symm.trans h1v)
        have hfx1 : f (p1 • x) = 0 := hf0 (p1 • x) (by rw [if_neg hne1]; exact ⟨x, rfl⟩)
        have hfx : f x = f (p2 • x) := by
          conv_lhs => rw [hxsum]
          rw [map_add, hfx1, zero_add]
        change f (p2 • x) • v = p2 • (f x • v)
        rw [endB_smul_comm_zmod2, h2v, hfx]
    let Ψ : N →ₗ[EndB] N :=
      { toFun := ΨZ
        map_add' := ΨZ.map_add
        map_smul' := isEndBLinear_of_comm_gens ΨZ.toAddMonoidHom
          hΨ_p0 hΨ_p1 hΨ_p2
          (fun x => by simp [hA0]) (fun x => by simp [hB0])
          (fun x => by simp [hC0]) (fun x => by simp [hD0]) }
    have hsurj := surjective_of_fixed_point inferInstance hind Ψ hvne
      (by change f v • v = v; rw [hfv, one_smul])
    have hrangeZ : LinearMap.range ΨZ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hle : LinearMap.range ΨZ ≤ Submodule.span (ZMod 2) ({v} : Set N) := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    have hdimN : Module.finrank (ZMod 2) N = Module.finrank (ZMod 2) (LinearMap.range ΨZ) := by
      rw [hrangeZ, finrank_top]
    calc Module.finrank (ZMod 2) N
        = Module.finrank (ZMod 2) (LinearMap.range ΨZ) := hdimN
      _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set N)) := Submodule.finrank_mono hle
      _ ≤ 1 := finrank_span_singleton_le' v
      _ ≤ 10 := by omega

/-- `EndB = End_A(A x M)` is representation-finite. -/
lemma repFinite_endB : RepFinite EndB := by
  haveI : Finite EndB := by
    haveI : Fintype (Alg × ModM) := inferInstance
    exact Finite.of_injective (fun f : EndB => (f : Alg × ModM → Alg × ModM))
      (fun f g h => LinearMap.ext (congrFun h))
  haveI : Finite (Fin 10 → EndB) := inferInstance
  haveI : Finite (Submodule EndB (Fin 10 → EndB)) :=
    Finite.of_injective (fun I : Submodule EndB (Fin 10 → EndB) => (I : Set (Fin 10 → EndB)))
      (fun _ _ h => SetLike.ext' h)
  let e : Submodule EndB (Fin 10 → EndB) ≃ Fin (Nat.card (Submodule EndB (Fin 10 → EndB))) :=
    Finite.equivFin (Submodule EndB (Fin 10 → EndB))
  refine ⟨Nat.card (Submodule EndB (Fin 10 → EndB)),
    fun i => ModuleCat.of EndB ((Fin 10 → EndB) ⧸ e.symm i), ?_⟩
  intro N hfinB hind
  obtain ⟨hfinZ, hrank⟩ := finrank_le_ten_of_indecomposable hfinB hind
  letI := zmod2Module N
  haveI : FiniteDimensional (ZMod 2) N := hfinZ
  let b := Module.finBasis (ZMod 2) N
  -- Map Fin 10 → EndB surjectively onto N using the basis of size ≤ 10
  let gen (j : Fin 10) : N := if hj : j.val < Module.finrank (ZMod 2) N then b ⟨j.val, hj⟩ else 0
  let φ : (Fin 10 → EndB) →ₗ[EndB] N :=
    { toFun := fun f => ∑ j : Fin 10, f j • gen j
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum, mul_smul] }
  have hsurj : Function.Surjective φ := by
    intro x
    have hx := b.sum_repr x
    let f : Fin 10 → EndB := fun j =>
      if hj : j.val < Module.finrank (ZMod 2) N then
        if b.repr x ⟨j.val, hj⟩ = 1 then 1 else 0
      else 0
    refine ⟨f, ?_⟩
    rw [← hx]
    dsimp [φ, f, gen]
    let S : Finset (Fin 10) :=
      Finset.univ.filter (fun j : Fin 10 => j.val < Module.finrank (ZMod 2) N)
    have hsub :
        (∑ j : Fin 10,
          (if hj : j.val < Module.finrank (ZMod 2) N then
            if b.repr x ⟨j.val, hj⟩ = 1 then (1 : EndB) else 0
          else 0) • (if hj : j.val < Module.finrank (ZMod 2) N then b ⟨j.val, hj⟩ else 0)) =
        ∑ j ∈ S,
          (if hj : j.val < Module.finrank (ZMod 2) N then
            if b.repr x ⟨j.val, hj⟩ = 1 then (1 : EndB) else 0
          else 0) • (if hj : j.val < Module.finrank (ZMod 2) N then b ⟨j.val, hj⟩ else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro j _ hjS
      have hnot : ¬ j.val < Module.finrank (ZMod 2) N := by
        simpa [S] using hjS
      simp [hnot]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun (i : Fin (Module.finrank (ZMod 2) N)) _ =>
        (⟨i.val, lt_of_lt_of_le i.isLt hrank⟩ : Fin 10)) ?_ ?_ ?_ ?_
    · intro i _
      simp [S, i.isLt]
    · intro i1 _ i2 _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      have hlt : j.val < Module.finrank (ZMod 2) N := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      have hi : i.val < Module.finrank (ZMod 2) N := i.isLt
      simp only [hi, dite_true]
      rcases zmod2_eq_zero_or_one (b.repr x i) with h0 | h1
      · simp only [h0, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, zero_smul]
      · simp only [h1, ↓reduceIte, one_smul]
  refine ⟨e (LinearMap.ker φ), ⟨(LinearMap.quotKerEquivOfSurjective φ hsurj).symm.trans
    (Submodule.quotEquivOfEq _ _ (by simp))⟩⟩

end RepFiniteProof

end MO257952Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257952.main) := by
  intro h
  exact h (ZMod 2) MO257952Disproof.Alg
    MO257952Disproof.Alg.isQuiverAlgebra
    MO257952Disproof.Alg.isConnected
    MO257952Disproof.Alg.not_isLocalRing
    MO257952Disproof.Alg.selfInjective
    (ModuleCat.of MO257952Disproof.Alg MO257952Disproof.ModM)
    inferInstance
    MO257952Disproof.ModM.isIndecomposable
    MO257952Disproof.ModE.hasSelfExtension
    MO257952Disproof.repFinite_endB
