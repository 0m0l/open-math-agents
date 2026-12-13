import OMAStatements.S_mo_314916
import Mathlib

namespace OMA.P_j5_314916

open Polynomial TrivSqZeroExt

noncomputable section

variable (k : Type) [Field k]

abbrev AR := DualNumber (Polynomial k)
abbrev BR := DualNumber k

def A0 : Submodule k (AR k) where
  carrier := {x | x.snd = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all

def A1 : Submodule k (AR k) where
  carrier := {x | x.fst = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all

def degA (i : ℤ) : Submodule k (AR k) :=
  if i = 0 then A0 k else if i = -1 then A1 k else ⊥

variable {k}

theorem mem_degA {i : ℤ} {a : AR k} :
    a ∈ degA k i ↔ (i = 0 ∧ a.snd = 0) ∨ (i = -1 ∧ a.fst = 0) ∨ a = 0 := by
  unfold degA
  split_ifs with h0 h1
  · subst h0
    constructor
    · intro h; exact Or.inl ⟨rfl, h⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩ | rfl)
      · exact h
      · omega
      · exact (A0 k).zero_mem
  · subst h1
    constructor
    · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rintro (⟨h, _⟩ | ⟨_, h⟩ | rfl)
      · omega
      · exact h
      · exact (A1 k).zero_mem
  · rw [Submodule.mem_bot]
    constructor
    · intro h; exact Or.inr (Or.inr h)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | h)
      · exact absurd h h0
      · exact absurd h h1
      · exact h

theorem inl_mem_zero (p : Polynomial k) : (inl p : AR k) ∈ degA k 0 :=
  mem_degA.mpr (Or.inl ⟨rfl, by simp⟩)

theorem inr_mem_neg (p : Polynomial k) : (inr p : AR k) ∈ degA k (-1) :=
  mem_degA.mpr (Or.inr (Or.inl ⟨rfl, by simp⟩))

variable (k)

def decA : AR k →+ DirectSum ℤ (fun i => degA k i) where
  toFun x := DirectSum.of (fun i => degA k i) 0 ⟨inl x.fst, inl_mem_zero _⟩ +
    DirectSum.of (fun i => degA k i) (-1) ⟨inr x.snd, inr_mem_neg _⟩
  map_zero' := by
    have h1 : (⟨inl (0 : AR k).fst, inl_mem_zero _⟩ : degA k 0) = 0 := Subtype.ext (by simp)
    have h2 : (⟨inr (0 : AR k).snd, inr_mem_neg _⟩ : degA k (-1)) = 0 := Subtype.ext (by simp)
    rw [h1, h2, map_zero, map_zero, add_zero]
  map_add' x y := by
    have h1 : (⟨inl (x + y).fst, inl_mem_zero _⟩ : degA k 0) =
        ⟨inl x.fst, inl_mem_zero _⟩ + ⟨inl y.fst, inl_mem_zero _⟩ :=
      Subtype.ext (by show inl (x + y).fst = inl x.fst + inl y.fst; rw [fst_add, inl_add])
    have h2 : (⟨inr (x + y).snd, inr_mem_neg _⟩ : degA k (-1)) =
        ⟨inr x.snd, inr_mem_neg _⟩ + ⟨inr y.snd, inr_mem_neg _⟩ :=
      Subtype.ext (by show inr (x + y).snd = inr x.snd + inr y.snd; rw [snd_add, inr_add])
    rw [h1, h2, map_add, map_add]
    abel

instance gradedA : GradedAlgebra (degA k) where
  one_mem := mem_degA.mpr (Or.inl ⟨rfl, by simp⟩)
  mul_mem := by
    intro i j a b ha hb
    rw [mem_degA]
    rcases mem_degA.mp ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl <;>
    rcases mem_degA.mp hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl <;>
    simp_all [TrivSqZeroExt.ext_iff]
  decompose' := decA k
  left_inv := by
    intro x
    simp only [decA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, DirectSum.coeAddMonoidHom_of]
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x
  right_inv := by
    intro f
    have : (decA k).comp (DirectSum.coeAddMonoidHom (degA k)) = AddMonoidHom.id _ := by
      apply DirectSum.addHom_ext
      intro i y
      obtain ⟨y, hy⟩ := y
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      rcases mem_degA.mp hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
      · have e1 : (⟨inl y.fst, inl_mem_zero _⟩ : degA k 0) = ⟨y, hy⟩ :=
          Subtype.ext (by ext <;> simp [h])
        have e2 : (⟨inr y.snd, inr_mem_neg _⟩ : degA k (-1)) = 0 := Subtype.ext (by simp [h])
        simp only [decA, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [e1, e2, map_zero, add_zero]
      · have e1 : (⟨inl y.fst, inl_mem_zero _⟩ : degA k 0) = 0 := Subtype.ext (by simp [h])
        have e2 : (⟨inr y.snd, inr_mem_neg _⟩ : degA k (-1)) = ⟨y, hy⟩ :=
          Subtype.ext (by ext <;> simp [h])
        simp only [decA, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [e1, e2, map_zero, zero_add]
      · have e0 : (⟨0, hy⟩ : degA k i) = 0 := rfl
        rw [e0, map_zero, map_zero]
    exact DFunLike.congr_fun this f


def degB (i : ℤ) : Submodule k (BR k) := if i = 0 then ⊤ else ⊥

variable {k}

theorem mem_degB {i : ℤ} {a : BR k} : a ∈ degB k i ↔ i = 0 ∨ a = 0 := by
  unfold degB
  split_ifs with h0
  · simp [h0]
  · simp [h0]

variable (k)

def decB : BR k →+ DirectSum ℤ (fun i => degB k i) where
  toFun x := DirectSum.of (fun i => degB k i) 0 ⟨x, mem_degB.mpr (Or.inl rfl)⟩
  map_zero' := by
    have h1 : (⟨0, mem_degB.mpr (Or.inl rfl)⟩ : degB k 0) = 0 := rfl
    rw [h1, map_zero]
  map_add' x y := by
    have h1 : (⟨x + y, mem_degB.mpr (Or.inl rfl)⟩ : degB k 0) =
        ⟨x, mem_degB.mpr (Or.inl rfl)⟩ + ⟨y, mem_degB.mpr (Or.inl rfl)⟩ := rfl
    rw [h1, map_add]

instance gradedB : GradedAlgebra (degB k) where
  one_mem := mem_degB.mpr (Or.inl rfl)
  mul_mem := by
    intro i j a b ha hb
    rw [mem_degB]
    rcases mem_degB.mp ha with rfl | rfl <;> rcases mem_degB.mp hb with rfl | rfl <;> simp
  decompose' := decB k
  left_inv := by
    intro x
    exact DirectSum.coeAddMonoidHom_of (degB k) 0 ⟨x, mem_degB.mpr (Or.inl rfl)⟩
  right_inv := by
    intro f
    have : (decB k).comp (DirectSum.coeAddMonoidHom (degB k)) = AddMonoidHom.id _ := by
      apply DirectSum.addHom_ext
      intro i y
      obtain ⟨y, hy⟩ := y
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      rcases mem_degB.mp hy with rfl | rfl
      · rfl
      · have e0 : (⟨0, hy⟩ : degB k i) = 0 := rfl
        rw [e0, map_zero, map_zero]
    exact DFunLike.congr_fun this f

def dA : AR k →ₗ[k] AR k where
  toFun x := inl (x.snd * X ^ 2)
  map_add' x y := by rw [snd_add, add_mul, inl_add]
  map_smul' c x := by
    rw [snd_smul, smul_mul_assoc, RingHom.id_apply, inl_smul]

abbrev cdgaA : OMA.S_mo_314916.CDGA k where
  carrier := AR k
  ring := inferInstance
  algebra := inferInstance
  deg := degA k
  graded := gradedA k
  d := dA k
  d_mem := by
    intro i a ha
    rcases mem_degA.mp ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · rw [mem_degA]; right; right
      show (inl (a.snd * X ^ 2) : AR k) = 0
      rw [h, zero_mul, inl_zero]
    · rw [mem_degA]; left
      exact ⟨by norm_num, by show (inl (a.snd * X ^ 2) : AR k).snd = 0; simp⟩
    · rw [map_zero]; exact zero_mem _
  d_d := by
    intro a
    show (inl ((inl (a.snd * X ^ 2) : AR k).snd * X ^ 2) : AR k) = 0
    simp
  leibniz := by
    intro i a b ha
    rcases mem_degA.mp ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · show (inl ((a * b).snd * X ^ 2) : AR k) = inl (a.snd * X ^ 2) * b +
        (((0 : ℤ).negOnePow : ℤˣ) : ℤ) • (a * inl (b.snd * X ^ 2))
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
      ext <;> simp [h] <;> ring
    · show (inl ((a * b).snd * X ^ 2) : AR k) = inl (a.snd * X ^ 2) * b +
        (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) • (a * inl (b.snd * X ^ 2))
      rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul]
      ext <;> simp [h] <;> ring
    · show (inl (((0 : AR k) * b).snd * X ^ 2) : AR k) = inl ((0 : AR k).snd * X ^ 2) * b +
        (((i : ℤ).negOnePow : ℤˣ) : ℤ) • ((0 : AR k) * inl (b.snd * X ^ 2))
      simp
  comm := by
    intro i j a b ha hb
    rcases mem_degA.mp ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl <;>
    rcases mem_degA.mp hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
    · show a * b = (((0 * 0 : ℤ).negOnePow : ℤˣ) : ℤ) • (b * a)
      simp [mul_comm]
    · show a * b = (((0 * -1 : ℤ).negOnePow : ℤˣ) : ℤ) • (b * a)
      simp [mul_comm]
    · show a * (0 : AR k) = _ • ((0 : AR k) * a)
      simp
    · show a * b = (((-1 * 0 : ℤ).negOnePow : ℤˣ) : ℤ) • (b * a)
      simp [mul_comm]
    · show a * b = (((-1 * -1 : ℤ).negOnePow : ℤˣ) : ℤ) • (b * a)
      norm_num
      ext <;> simp [ha', hb']
    · show a * (0 : AR k) = _ • ((0 : AR k) * a)
      simp
    · show (0 : AR k) * b = _ • (b * (0 : AR k))
      simp
    · show (0 : AR k) * b = _ • (b * (0 : AR k))
      simp
    · show (0 : AR k) * 0 = _ • ((0 : AR k) * 0)
      simp
  sq_zero := by
    intro i a ha hodd
    rcases mem_degA.mp ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · exact absurd hodd (by simp)
    · show a * a = 0
      ext <;> simp [h]
    · show (0 : AR k) * 0 = 0
      simp

abbrev cdgaB : OMA.S_mo_314916.CDGA k where
  carrier := BR k
  ring := inferInstance
  algebra := inferInstance
  deg := degB k
  graded := gradedB k
  d := 0
  d_mem := by intro i a _; rw [LinearMap.zero_apply]; exact zero_mem _
  d_d := by intro a; rfl
  leibniz := by
    intro i a b _
    show (0 : BR k →ₗ[k] BR k) (a * b) = (0 : BR k →ₗ[k] BR k) a * b +
      (((i : ℤ).negOnePow : ℤˣ) : ℤ) • (a * (0 : BR k →ₗ[k] BR k) b)
    simp
  comm := by
    intro i j a b ha hb
    rcases mem_degB.mp ha with rfl | rfl <;> rcases mem_degB.mp hb with rfl | rfl
    · show a * b = (((0 * 0 : ℤ).negOnePow : ℤˣ) : ℤ) • (b * a)
      simp [mul_comm]
    · show a * (0 : BR k) = _ • ((0 : BR k) * a)
      simp
    · show (0 : BR k) * b = _ • (b * (0 : BR k))
      simp
    · show (0 : BR k) * 0 = _ • ((0 : BR k) * 0)
      simp
  sq_zero := by
    intro i a ha hodd
    rcases mem_degB.mp ha with rfl | rfl
    · exact absurd hodd (by simp)
    · show (0 : BR k) * 0 = 0
      simp

def fA : AR k →+* k :=
  (Polynomial.evalRingHom 0).comp (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k)).toRingHom

def mA : Ideal (cdgaA k).carrier := RingHom.ker (fA k)

def fB : BR k →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom

def nB : Ideal (cdgaB k).carrier := RingHom.ker (fB k)

def phi : (cdgaA k).carrier →ₐ[k] (cdgaB k).carrier :=
  (Polynomial.aeval (DualNumber.eps : DualNumber k)).comp
    (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k))

def psi : AR k →ₗ[k] k where
  toFun x := x.snd.coeff 0
  map_add' x y := by simp
  map_smul' c x := by simp

variable {k}

theorem mem_mA (x : AR k) : x ∈ mA k ↔ x.fst.eval 0 = 0 := Iff.rfl

theorem mem_nB (x : BR k) : x ∈ nB k ↔ x.fst = 0 := Iff.rfl

theorem phi_apply (x : AR k) : phi k x = aeval (DualNumber.eps : DualNumber k) x.fst := rfl

theorem fst_aeval_eps (p : Polynomial k) :
    (aeval (DualNumber.eps : DualNumber k) p).fst = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [aeval_monomial]
    rcases n with _ | _ | n
    · simp [coeff_monomial, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [coeff_monomial, TrivSqZeroExt.algebraMap_eq_inl]
    · have : (DualNumber.eps : DualNumber k) ^ (n + 2) = 0 := by
        rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
      simp [this, coeff_monomial]

theorem snd_aeval_eps (p : Polynomial k) :
    (aeval (DualNumber.eps : DualNumber k) p).snd = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [aeval_monomial]
    rcases n with _ | _ | n
    · simp [coeff_monomial, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [coeff_monomial, TrivSqZeroExt.algebraMap_eq_inl]
    · have : (DualNumber.eps : DualNumber k) ^ (n + 2) = 0 := by
        rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
      simp [this, coeff_monomial]

end

end OMA.P_j5_314916

open OMA.P_j5_314916 Polynomial TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_314916.main := by
  intro k _ hall
  have hApos : ∀ i : ℤ, 0 < i → (cdgaA k).deg i = ⊥ := by
    intro i hi
    show degA k i = ⊥
    unfold degA
    rw [if_neg (by omega), if_neg (by omega)]
  have hBpos : ∀ i : ℤ, 0 < i → (cdgaB k).deg i = ⊥ := by
    intro i hi
    show degB k i = ⊥
    unfold degB
    rw [if_neg (by omega)]
  have hmax : (mA k).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (fA k) (fun c => ⟨inl (C c), by simp [fA]⟩)
  have htwo : (mA k).IsTwoSided := by
    constructor
    intro a b ha
    exact (map_mul (fA k) a b).trans (mul_eq_zero_of_left ha _)
  have hhom : Ideal.IsHomogeneous (cdgaA k).deg (mA k) := by
    intro i r hr
    change ((decA k r) i : AR k) ∈ mA k
    simp only [decA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DirectSum.add_apply]
    by_cases h0 : i = 0
    · subst h0
      rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by norm_num)]
      refine (mem_mA _).mpr ?_
      have := (mem_mA r).mp hr
      simpa using this
    · by_cases h1 : i = -1
      · subst h1
        rw [DirectSum.of_eq_of_ne _ _ _ (by norm_num), DirectSum.of_eq_same]
        refine (mem_mA _).mpr ?_
        simp
      · rw [DirectSum.of_eq_of_ne _ _ _ h0, DirectSum.of_eq_of_ne _ _ _ h1]
        simp only [add_zero, ZeroMemClass.coe_zero]
        exact zero_mem _
  have hdm : ∀ a ∈ mA k, (cdgaA k).d a ∈ mA k := by
    intro a _
    refine (mem_mA _).mpr ?_
    show ((inl (a.snd * X ^ 2) : AR k).fst).eval 0 = 0
    simp
  have hmaxn : (nB k).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (fB k) (fun c => ⟨inl c, by simp [fB]⟩)
  have htwon : (nB k).IsTwoSided := by
    constructor
    intro a b ha
    exact (map_mul (fB k) a b).trans (mul_eq_zero_of_left ha _)
  have hhomn : Ideal.IsHomogeneous (cdgaB k).deg (nB k) := by
    intro i r hr
    change ((decB k r) i : BR k) ∈ nB k
    simp only [decB, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases h0 : i = 0
    · subst h0
      rw [DirectSum.of_eq_same]
      exact hr
    · rw [DirectSum.of_eq_of_ne _ _ _ h0]
      exact zero_mem _
  have hdn : ∀ b ∈ nB k, (cdgaB k).d b ∈ nB k := by
    intro b _
    exact zero_mem (nB k)
  have hgr : ∀ (i : ℤ) (a : (cdgaA k).carrier), a ∈ (cdgaA k).deg i → phi k a ∈ (cdgaB k).deg i := by
    intro i a ha
    rcases mem_degA.mp ha with ⟨rfl, _⟩ | ⟨rfl, h⟩ | rfl
    · exact mem_degB.mpr (Or.inl rfl)
    · refine mem_degB.mpr (Or.inr ?_)
      show aeval (DualNumber.eps : DualNumber k) (a : AR k).fst = (0 : BR k)
      rw [h, map_zero]
    · exact mem_degB.mpr (Or.inr (map_zero _))
  have hcomm : ∀ a : (cdgaA k).carrier, phi k ((cdgaA k).d a) = (cdgaB k).d (phi k a) := by
    intro a
    show aeval (DualNumber.eps : DualNumber k) (a.snd * X ^ 2) = (0 : BR k)
    rw [map_mul, map_pow, aeval_X, pow_two, DualNumber.eps_mul_eps, mul_zero]
  have hqi : OMA.S_mo_314916.InducesQuasiIso (cdgaA k).d (cdgaB k).d (phi k).toLinearMap ⊥ ⊥ := by
    refine ⟨fun (y : BR k) _ => ⟨(inl (C y.fst + C y.snd * X) : AR k), ?_, 0, ?_⟩, fun (x : AR k) hx hz => ?_⟩
    · rw [Submodule.mem_bot]
      show (inl ((inl (C y.fst + C y.snd * X) : AR k).snd * X ^ 2) : AR k) = 0
      simp
    · rw [Submodule.mem_bot]
      show aeval (DualNumber.eps : DualNumber k) (C y.fst + C y.snd * X) - y -
        (0 : BR k →ₗ[k] BR k) 0 = 0
      rw [LinearMap.zero_apply, sub_zero, sub_eq_zero]
      ext
      · rw [fst_aeval_eps]; simp
      · rw [snd_aeval_eps]; simp
    · obtain ⟨z, hz⟩ := hz
      rw [Submodule.mem_bot] at hx hz
      change (inl (x.snd * X ^ 2) : AR k) = 0 at hx
      have hz' : aeval (DualNumber.eps : DualNumber k) x.fst - 0 = 0 := hz
      rw [sub_zero] at hz'
      clear hz
      have hz := hz'
      have hx' : x.snd * X ^ 2 = 0 := by
        have := congrArg TrivSqZeroExt.fst hx
        simpa using this
      have hsnd : x.snd = 0 := (mul_eq_zero.mp hx').resolve_right (pow_ne_zero _ X_ne_zero)
      have c0 : x.fst.coeff 0 = 0 := by rw [← fst_aeval_eps, hz]; rfl
      have c1 : x.fst.coeff 1 = 0 := by rw [← snd_aeval_eps, hz]; rfl
      obtain ⟨r, hr⟩ : X ^ 2 ∣ x.fst := by
        rw [X_pow_dvd_iff]
        intro d hd
        interval_cases d
        · exact c0
        · exact c1
      refine ⟨inr r, ?_⟩
      rw [Submodule.mem_bot]
      show x - (inl ((inr r : AR k).snd * X ^ 2) : AR k) = 0
      ext
      · simp [hr, mul_comm]
      · simp [hsnd]
  have hmn : ∀ a ∈ mA k, phi k a ∈ nB k := by
    intro a ha
    change (aeval (DualNumber.eps : DualNumber k) (a : AR k).fst).fst = 0
    rw [fst_aeval_eps, coeff_zero_eq_eval_zero]
    exact ha
  have h := hall (cdgaA k) (cdgaB k) (mA k) (nB k) (phi k) hApos hBpos hmax htwo hhom hdm
    hmaxn htwon hhomn hdn hgr hcomm hqi hmn
  have hXm : (inl X : AR k) ∈ mA k := by refine (mem_mA _).mpr ?_; simp
  have hd : (cdgaA k).d (inr 1) ∈ OMA.S_mo_314916.sq (k := k) (mA k) := by
    show (inl ((inr 1 : AR k).snd * X ^ 2) : AR k) ∈ OMA.S_mo_314916.sq (k := k) (mA k)
    apply Submodule.subset_span
    exact ⟨inl X, hXm, inl X, hXm, by rw [← inl_mul, ← pow_two, snd_inr, one_mul]⟩
  have h0 : (phi k).toLinearMap (inr 1) - (cdgaB k).d 0 ∈ OMA.S_mo_314916.sq (k := k) (nB k) := by
    show aeval (DualNumber.eps : DualNumber k) (inr 1 : AR k).fst - (0 : BR k →ₗ[k] BR k) 0 ∈
        OMA.S_mo_314916.sq (k := k) (nB k)
    rw [fst_inr, map_zero, LinearMap.zero_apply, sub_zero]
    exact zero_mem _
  obtain ⟨w, hw⟩ := h.2 (inr 1) hd ⟨0, h0⟩
  have key : ∀ x (hx : x ∈ OMA.S_mo_314916.sq (k := k) (mA k)), ((x : AR k).snd).coeff 0 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have ha' : a.fst.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact (mem_mA a).mp ha
      have hb' : b.fst.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact (mem_mA b).mp hb
      show ((a * b : AR k).snd).coeff 0 = 0
      simp [TrivSqZeroExt.snd_mul, mul_coeff_zero, ha', hb']
    | zero =>
      show ((0 : AR k).snd).coeff 0 = 0
      simp
    | add x y _ _ hx hy =>
      change ((x + y : AR k)).snd.coeff 0 = 0
      change ((x : AR k).snd).coeff 0 = 0 at hx
      change ((y : AR k).snd).coeff 0 = 0 at hy
      simp [hx, hy]
    | smul c x _ hx =>
      change ((c • x : AR k)).snd.coeff 0 = 0
      change ((x : AR k).snd).coeff 0 = 0 at hx
      simp [hx]
  have := key _ hw
  change ((inr 1 - inl ((w : AR k).snd * X ^ 2) : AR k).snd).coeff 0 = 0 at this
  rw [snd_sub, snd_inr, snd_inl, sub_zero, coeff_one_zero] at this
  exact one_ne_zero this
