import OMAReductions.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- First proof: merged as PR 10925 by @nijv. Shortened by removing eighteen blocks of the vendored openai/math SidorenkoCounterexample library that this step never references (Lagrangian charts and normal coordinates, symmetric-form gluing, the rank-layer model, orthogonal sums and line splittings, form-sign indicators and center projections, signed projectors, local pair and triple matching, matrix Lagrangians and the face polynomial identities); this step is the convergence of Boolean test functions of the quadratic-character signs and only uses the counting, border, Gauss-sum and moment sections, all kept unchanged below.

namespace OAI

namespace SidorenkoCounterexample

def faces : Fin 22 → Finset (Fin 13) := ![
  {0,1,3}, {0,1,9}, {0,2,3}, {0,2,9}, {1,3,10}, {1,7,10},
  {1,7,12}, {1,9,12}, {2,3,4}, {2,4,9}, {3,4,11}, {3,10,11},
  {4,8,9}, {4,8,11}, {5,6,7}, {5,6,11}, {5,7,10}, {5,10,11},
  {6,7,12}, {6,8,11}, {6,8,12}, {8,9,12}]

abbrev PatternVertex := Fin 13 ⊕ Fin 22

def incidence : PatternVertex → PatternVertex → Prop
  | .inl i, .inr j => i ∈ faces j
  | .inr j, .inl i => i ∈ faces j
  | _, _ => False

def H : SimpleGraph PatternVertex where
  Adj := incidence
  symm.symm := by intro u v; cases u <;> cases v <;> simp [incidence]
  loopless.irrefl := by intro u; cases u <;> simp [incidence]

noncomputable def homCount {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card {f : V → W // ∀ u v, F.Adj u v → G.Adj (f u) (f v)}

noncomputable def homDensity {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (homCount F G : ℝ) / (Nat.card W : ℝ) ^ Nat.card V

noncomputable def edgeDensity {W : Type*} (G : SimpleGraph W) : ℝ :=
  2 * (Nat.card G.edgeSet : ℝ) / (Nat.card W : ℝ) ^ 2

end SidorenkoCounterexample

end OAI

namespace OAI

namespace SidorenkoCounterexample
open scoped BigOperators
open Module
section SubspaceCount
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype K] [Finite V]

abbrev DimSubspace (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  {U : Submodule K V // finrank K U = k}

abbrev IndependentTuple (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  {s : Fin k → V // LinearIndependent K s}

omit [Fintype K] in
 theorem tuple_spans (k : ℕ) (U : DimSubspace K V k)
    (s : IndependentTuple K U.val k) :
    Submodule.span K (Set.range (fun i => (s.val i : V))) = U.val := by
  have hs : Submodule.span K (Set.range s.val) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card s.property, Fintype.card_fin, U.property]
  have h := congrArg (Submodule.map U.val.subtype) hs
  simpa only [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
    ← Set.range_comp, Function.comp_def, Submodule.subtype_apply] using h

noncomputable def tupleForget {k : ℕ}
    (s : Σ U : DimSubspace K V k, IndependentTuple K U.val k) :
    IndependentTuple K V k :=
  ⟨fun i => (s.2.val i : V), s.2.property.map' s.1.val.subtype
    (Submodule.ker_subtype _)⟩

omit [Fintype K] in
 theorem tupleForget_bijective (k : ℕ) :
    Function.Bijective (tupleForget (K := K) (V := V) (k := k)) := by
  constructor
  · rintro ⟨U,s⟩ ⟨W,t⟩ heq
    have hval : (fun i => (s.val i : V)) = (fun i => (t.val i : V)) :=
      congrArg Subtype.val heq
    have hUW : U = W := by
      apply Subtype.ext
      rw [← tuple_spans k U s, ← tuple_spans k W t, hval]
    subst W
    congr 1
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrFun hval i)
  · intro s
    let U : DimSubspace K V k := ⟨Submodule.span K (Set.range s.val), by
      rw [finrank_span_eq_card s.property, Fintype.card_fin]⟩
    let t : Fin k → U.val := fun i => ⟨s.val i, Submodule.subset_span ⟨i,rfl⟩⟩
    have ht : LinearIndependent K t := LinearIndependent.of_comp U.val.subtype s.property
    refine ⟨⟨U,⟨t,ht⟩⟩, ?_⟩
    rfl

 theorem subspace_count_identity (k : ℕ) (hk : k ≤ finrank K V) :
    Nat.card (DimSubspace K V k) *
      (∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val)) =
        ∏ i : Fin k, (Fintype.card K ^ finrank K V - Fintype.card K ^ i.val) := by
  classical
  let : Fintype (DimSubspace K V k) := Fintype.ofFinite _
  have h := Nat.card_congr (Equiv.ofBijective _ (tupleForget_bijective (K := K) (V := V) k))
  rw [Nat.card_sigma] at h
  have hcard (U : DimSubspace K V k) : Nat.card (IndependentTuple K U.val k) =
      ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val) := by
    rw [IndependentTuple, card_linearIndependent (by rw [U.property]), U.property]
  simp only [hcard, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id] at h
  rw [Nat.card_eq_fintype_card, h]
  exact card_linearIndependent hk

 theorem independent_tuple_count_pos (k : ℕ) :
    0 < ∏ i : Fin k, (Fintype.card K ^ k - Fintype.card K ^ i.val) := by
  apply Finset.prod_pos
  intro i _
  apply Nat.sub_pos_of_lt
  exact Nat.pow_lt_pow_right Fintype.one_lt_card i.isLt

 theorem subspace_count_real (k : ℕ) (hk : k ≤ finrank K V) :
    (Nat.card (DimSubspace K V k) : ℝ) =
      ∏ i : Fin k, ((Fintype.card K : ℝ) ^ finrank K V - (Fintype.card K : ℝ)^i.val) /
        ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i.val) := by
  have h := subspace_count_identity (K := K) (V := V) k hk
  have hp := independent_tuple_count_pos (K := K) k
  have hle (i : Fin k) : Fintype.card K ^ i.val ≤ Fintype.card K ^ k :=
    Nat.pow_le_pow_right (by exact Fintype.card_pos) i.isLt.le
  have hle' (i : Fin k) : Fintype.card K ^ i.val ≤ Fintype.card K ^ finrank K V :=
    Nat.pow_le_pow_right (by exact Fintype.card_pos) (i.isLt.le.trans hk)
  have hr : (Nat.card (DimSubspace K V k) : ℝ) *
      (∏ i : Fin k, ((Fintype.card K : ℝ)^k - (Fintype.card K : ℝ)^i.val)) =
      ∏ i : Fin k, ((Fintype.card K : ℝ)^finrank K V - (Fintype.card K : ℝ)^i.val) := by
    have hc := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_sub (hle _),
      Nat.cast_sub (hle' _), Nat.cast_pow] using hc
  have hpr : (0 : ℝ) < ∏ i : Fin k, ((Fintype.card K : ℝ)^k -
      (Fintype.card K : ℝ)^i.val) := by
    have hpc : (0 : ℝ) < ((∏ i : Fin k, (Fintype.card K ^ k -
        Fintype.card K ^ i.val)) : ℕ) := by exact_mod_cast hp
    simpa only [Nat.cast_prod, Nat.cast_sub (hle _), Nat.cast_pow] using hpc
  rw [Finset.prod_div_distrib]
  exact (eq_div_iff hpr.ne').mpr hr

 theorem subspace_count_upper (k : ℕ) (hk : k ≤ finrank K V) :
    (Nat.card (DimSubspace K V k) : ℝ) ≤
      2^k * (Fintype.card K : ℝ)^(k * (finrank K V - k)) := by
  rw [subspace_count_real k hk]
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by
    have hcard : 2 ≤ Fintype.card K := Fintype.one_lt_card
    change (2 : ℝ) ≤ (Fintype.card K : ℝ)
    exact_mod_cast hcard
  have hq0 : 0 < q := by linarith
  have hpow (i : Fin k) : 2 * q^i.val ≤ q^k := by
    calc
      2 * q^i.val ≤ q * q^i.val := mul_le_mul_of_nonneg_right hq (pow_nonneg hq0.le _)
      _ = q^(i.val+1) := by rw [pow_succ]; ring
      _ ≤ q^k := pow_le_pow_right₀ (by linarith) i.isLt
  have hfac (i : Fin k) : (q^finrank K V - q^i.val)/(q^k-q^i.val) ≤
      2 * q^(finrank K V - k) := by
    have hid : q^finrank K V = q^(finrank K V - k) * q^k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hp : 0 < q^i.val := pow_pos hq0 _
    have hd : 0 < q^k-q^i.val := by linarith [hpow i]
    apply (div_le_iff₀ hd).mpr
    have hm := mul_le_mul_of_nonneg_left (hpow i) (pow_nonneg hq0.le (finrank K V-k))
    rw [hid]
    nlinarith
  calc
    (∏ i : Fin k, (q^finrank K V - q^i.val)/(q^k-q^i.val)) ≤
        ∏ _i : Fin k, 2 * q^(finrank K V-k) := by
      apply Finset.prod_le_prod
      · intro i _
        apply div_nonneg
        · exact sub_nonneg.mpr (pow_le_pow_right₀ (by linarith) (i.isLt.le.trans hk))
        · linarith [hpow i, pow_nonneg hq0.le i.val]
      · intro i _
        exact hfac i
    _ = 2^k * q^(k * (finrank K V-k)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
        Nat.mul_comm (finrank K V-k) k]

end SubspaceCount
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module
section FormCount
variable (K : Type*) [Field K]

def symmetricSubmodule (D : ℕ) : Submodule K (Matrix (Fin D) (Fin D) K) where
  carrier := {M | M.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := fun hM hN => hM.add hN
  smul_mem' := fun a _ hM => hM.smul a

abbrev SymMatrix (D : ℕ) := symmetricSubmodule K D

def symMatrixCoordinates (D : ℕ) : SymMatrix K D ≃ (Sym2 (Fin D) → K) :=
  (Equiv.subtypeEquiv (Equiv.refl (Matrix (Fin D) (Fin D) K)) (fun M => by
    change M.IsSymm ↔ ∀ i j, M i j = M j i
    constructor
    · intro h i j
      exact (h.apply i j).symm
    · intro h
      ext i j
      exact h j i)).trans Sym2.lift

 theorem symMatrix_card [Fintype K] (D : ℕ) :
    Nat.card (SymMatrix K D) = Fintype.card K ^ ((D+1).choose 2) := by
  rw [Nat.card_congr (symMatrixCoordinates K D), Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Sym2.card, Fintype.card_fin]

variable (V : Type*) [AddCommGroup V] [Module K V]

abbrev SymForm := {B : LinearMap.BilinForm K V // B.IsSymm}

noncomputable def symFormMatrix [FiniteDimensional K V] :
    SymForm K V ≃ SymMatrix K (finrank K V) :=
  Equiv.subtypeEquiv (LinearMap.BilinForm.toMatrix (Module.finBasis K V)).toEquiv
    (fun B => (B.isSymm_toMatrix_iff_isSymm (Module.finBasis K V)).symm)

instance symForm_finite [Finite K] [FiniteDimensional K V] : Finite (SymForm K V) :=
  Finite.of_equiv (SymMatrix K (finrank K V)) (symFormMatrix K V).symm

 theorem symForm_card [Fintype K] [FiniteDimensional K V] :
    Nat.card (SymForm K V) = Fintype.card K ^ ((finrank K V + 1).choose 2) := by
  rw [Nat.card_congr (symFormMatrix K V), symMatrix_card]

variable {K V}

def formRadicalEquiv (U : Submodule K V) :
    {B : SymForm K V // U ≤ B.val.ker} ≃ SymForm K (V ⧸ U) where
  toFun B := ⟨LinearMap.IsRefl.liftQ₂ B.val.val U B.val.property.isRefl B.property, by
    constructor
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      induction y using Submodule.Quotient.induction_on with
      | H y => exact B.val.property.eq x y⟩
  invFun C := ⟨⟨C.val.compl₁₂ U.mkQ U.mkQ, by
    constructor
    intro x y
    exact C.property.eq _ _⟩, by
      intro x hx
      apply LinearMap.mem_ker.mpr
      ext y
      change C.val (U.mkQ x) (U.mkQ y) = 0
      simp [(Submodule.Quotient.mk_eq_zero U).mpr hx]⟩
  left_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    rfl
  right_inv C := by
    apply Subtype.ext
    ext x y
    rfl

 theorem radical_containment_card [Fintype K] [FiniteDimensional K V]
    (U : Submodule K V) :
    Nat.card {B : SymForm K V // U ≤ B.val.ker} =
      Fintype.card K ^ ((finrank K V - finrank K U + 1).choose 2) := by
  rw [Nat.card_congr (formRadicalEquiv U), symForm_card]
  congr 2
  have h := U.finrank_quotient_add_finrank
  omega

 theorem nullity_count_bound [Fintype K] [Finite V] (u : ℕ) :
    Nat.card {B : SymForm K V // u ≤ finrank K B.val.ker} ≤
      Nat.card (DimSubspace K V u) *
        Fintype.card K ^ ((finrank K V - u + 1).choose 2) := by
  classical
  let : Fintype (DimSubspace K V u) := Fintype.ofFinite _
  let f : (Σ U : DimSubspace K V u, {B : SymForm K V // U.val ≤ B.val.ker}) →
      {B : SymForm K V // u ≤ finrank K B.val.ker} := fun x =>
    ⟨x.2.val, by simpa only [x.1.property] using Submodule.finrank_mono x.2.property⟩
  have hf : Function.Surjective f := by
    intro B
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank B.property
    let w : Fin u → V := fun i => (v i : V)
    have hw : LinearIndependent K w := hv.map' B.val.val.ker.subtype
      (Submodule.ker_subtype _)
    let U : DimSubspace K V u := ⟨Submodule.span K (Set.range w), by
      rw [finrank_span_eq_card hw, Fintype.card_fin]⟩
    have hU : U.val ≤ B.val.val.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (v i).property
    exact ⟨⟨U,⟨B.val,hU⟩⟩, rfl⟩
  calc
    Nat.card {B : SymForm K V // u ≤ finrank K B.val.ker} ≤
        Nat.card (Σ U : DimSubspace K V u, {B : SymForm K V // U.val ≤ B.val.ker}) :=
      Nat.card_le_card_of_surjective f hf
    _ = _ := by
      rw [Nat.card_sigma]
      have hdim (U : DimSubspace K V u) : finrank K U.val = u := U.property
      simp only [radical_containment_card, hdim, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_id]

 theorem symmetric_nullity_exponent (n u : ℕ) (hu : u ≤ n) :
    u*(n-u) + (n-u+1).choose 2 + (u+1).choose 2 = (n+1).choose 2 := by
  have h : ((u*(n-u) + (n-u+1).choose 2 + (u+1).choose 2 : ℕ) : ℚ) =
      ((n+1).choose 2 : ℚ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_one,
      Nat.cast_sub hu]
    ring
  exact_mod_cast h

 theorem symmetric_nullity_probability_bound [Fintype K] [Finite V]
    (u : ℕ) (hu : u ≤ finrank K V) :
    (Nat.card {B : SymForm K V // u ≤ finrank K B.val.ker} : ℝ) /
      Nat.card (SymForm K V) ≤ 2^u / (Fintype.card K : ℝ)^((u+1).choose 2) := by
  have hcount : (Nat.card {B : SymForm K V // u ≤ finrank K B.val.ker} : ℝ) ≤
      (Nat.card (DimSubspace K V u) : ℝ) *
        (Fintype.card K : ℝ)^((finrank K V-u+1).choose 2) := by
    exact_mod_cast nullity_count_bound (K := K) (V := V) u
  have hspace := subspace_count_upper (K := K) (V := V) u hu
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [symForm_card, Nat.cast_pow]
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  calc
    (Nat.card {B : SymForm K V // u ≤ finrank K B.val.ker} : ℝ) ≤
        2^u * (Fintype.card K : ℝ)^(u*(finrank K V-u)) *
          (Fintype.card K : ℝ)^((finrank K V-u+1).choose 2) :=
      hcount.trans (mul_le_mul_of_nonneg_right hspace (pow_nonneg hq.le _))
    _ = 2^u / (Fintype.card K : ℝ)^((u+1).choose 2) *
        (Fintype.card K : ℝ)^((finrank K V+1).choose 2) := by
      rw [← symmetric_nullity_exponent (finrank K V) u hu]
      rw [pow_add, pow_add]
      field_simp

end FormCount
end SidorenkoCounterexample

end OAI

namespace OAI

namespace SidorenkoCounterexample
open Module
section LagrangianCharts
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def canonicalSymplectic : LinearMap.BilinForm K (V × Module.Dual K V) where
  toFun p := {
    toFun := fun q => q.2 p.1 - p.2 q.1
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  map_add' := by
    intro p q
    apply LinearMap.ext
    intro z
    change z.2 (p.1+q.1) - (p.2+q.2) z.1 =
      (z.2 p.1 - p.2 z.1) + (z.2 q.1 - q.2 z.1)
    simp
    ring
  map_smul' := by
    intro a p
    apply LinearMap.ext
    intro z
    change z.2 (a • p.1) - (a • p.2) z.1 = a * (z.2 p.1-p.2 z.1)
    simp
    ring

@[simp] theorem canonicalSymplectic_apply (p q : V × Module.Dual K V) :
    canonicalSymplectic p q = q.2 p.1 - p.2 q.1 := rfl

variable [FiniteDimensional K V]

end LagrangianCharts
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module
section NormalCoordinates
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable (ω : LinearMap.BilinForm K E) (L : Submodule K E)

def symplecticProjection : E →ₗ[K] Module.Dual K L := ω.flip.compl₂ L.subtype

omit [FiniteDimensional K E] in
@[simp] theorem symplecticProjection_apply (x : E) (l : L) :
    symplecticProjection ω L x l = ω l.val x := rfl

end NormalCoordinates
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module
section PairCounts
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def verticalSpace : Submodule K (V × Module.Dual K V) :=
  (LinearMap.fst K V (Module.Dual K V)).ker

omit [FiniteDimensional K V] in
@[simp] theorem mem_verticalSpace (p : V × Module.Dual K V) :
    p ∈ verticalSpace (K := K) ↔ p.1 = 0 := Iff.rfl

end PairCounts
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module
section LinearGlue
variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]
end LinearGlue

section PairLift
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (U W : Submodule K V) (B : LinearMap.BilinForm K U) (C : LinearMap.BilinForm K W)
end PairLift
end SidorenkoCounterexample

end OAI

namespace OAI

namespace SidorenkoCounterexample
open scoped BigOperators
open Module
section UniformMaps
variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [Finite U] [Finite W]

noncomputable def preimageFiberEquiv (f : U →ₗ[K] W) (P : W → Prop) :
    {x : U // P (f x)} ≃ Σ y : {y : W // P y}, {x : U // f x = y.val} where
  toFun x := ⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩
  invFun y := ⟨y.2.val, by simpa only [y.2.property] using y.1.property⟩
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨⟨y,hy⟩,⟨x,hx⟩⟩
    cases hx
    rfl

 theorem surjective_linear_preimage_card (f : U →ₗ[K] W)
    (hf : Function.Surjective f) (P : W → Prop) :
    Nat.card {x : U // P (f x)} = Nat.card {y : W // P y} * Nat.card f.ker := by
  classical
  let : Fintype U := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  have hcard (y : W) : Nat.card {x : U // f x = y} = Nat.card f.ker := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa [Fintype.card_subtype, LinearMap.mem_ker] using
      AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  rw [Nat.card_congr (preimageFiberEquiv f P), Nat.card_sigma]
  simp only [hcard, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_id]

 theorem surjective_linear_card (f : U →ₗ[K] W) (hf : Function.Surjective f) :
    Nat.card U = Nat.card W * Nat.card f.ker := by
  have h := surjective_linear_preimage_card f hf (fun _ => True)
  simpa using h

 theorem surjective_linear_probability (f : U →ₗ[K] W)
    (hf : Function.Surjective f) (P : W → Prop) :
    (Nat.card {x : U // P (f x)} : ℝ) / Nat.card U =
      (Nat.card {y : W // P y} : ℝ) / Nat.card W := by
  rw [surjective_linear_preimage_card f hf P, surjective_linear_card f hf]
  have hk : (Nat.card f.ker : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := f.ker)).ne'
  push_cast
  exact mul_div_mul_right _ _ hk

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weightedCombination (t : ι → K) : (ι → W) →ₗ[K] W :=
  ∑ i, t i • LinearMap.proj i

omit [Finite W] in
 theorem weightedCombination_surjective (t : ι → K) (ht : t ≠ 0) :
    Function.Surjective (weightedCombination (W := W) t) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by simpa [funext_iff] using ht
  intro w
  refine ⟨Pi.single i ((t i)⁻¹ • w), ?_⟩
  simp [weightedCombination, Pi.single_apply, hi]

end UniformMaps

section FiniteUnion
variable {T Ω : Type*} [Fintype T] [Finite Ω] [Nonempty Ω]

omit [Nonempty Ω] in
 theorem finite_union_card_bound (A : T → Ω → Prop) :
    Nat.card {x : Ω // ∃ t, A t x} ≤ ∑ t, Nat.card {x : Ω // A t x} := by
  let f : (Σ t : T, {x : Ω // A t x}) → {x : Ω // ∃ t, A t x} :=
    fun x => ⟨x.2.val,⟨x.1,x.2.property⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,t,ht⟩
    exact ⟨⟨t,⟨x,ht⟩⟩,rfl⟩
  exact (Nat.card_le_card_of_surjective f hf).trans_eq Nat.card_sigma

 theorem finite_union_probability_bound (A : T → Ω → Prop) (C : ℝ)
    (hA : ∀ t, (Nat.card {x : Ω // A t x} : ℝ) / Nat.card Ω ≤ C) :
    (Nat.card {x : Ω // ∃ t, A t x} : ℝ) / Nat.card Ω ≤ (Fintype.card T : ℝ)*C := by
  have hc : (0:ℝ) < Nat.card Ω := by exact_mod_cast Nat.card_pos (α := Ω)
  calc
    _ ≤ (∑ t, (Nat.card {x : Ω // A t x} : ℝ)) / Nat.card Ω := by
      apply div_le_div_of_nonneg_right _ hc.le
      exact_mod_cast finite_union_card_bound A
    _ = ∑ t, (Nat.card {x : Ω // A t x} : ℝ) / Nat.card Ω := Finset.sum_div ..
    _ ≤ ∑ _t : T, C := Finset.sum_le_sum (fun t _ => hA t)
    _ = _ := by simp

end FiniteUnion

section GoodMinors
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

def symmetricFormSubmodule : Submodule K (LinearMap.BilinForm K V) where
  carrier := {B | B.IsSymm}
  zero_mem' := ⟨fun _ _ => rfl⟩
  add_mem' := fun hB hC => hB.add hC
  smul_mem' := fun a _ hB => hB.smul a

noncomputable instance : AddCommGroup (SymForm K V) := by
  change AddCommGroup (symmetricFormSubmodule (K := K) (V := V))
  exact Submodule.addCommGroup (R := K) (M := LinearMap.BilinForm K V) (symmetricFormSubmodule (K := K) (V := V))
noncomputable instance : Module K (SymForm K V) := by
  change Module K (symmetricFormSubmodule (K := K) (V := V))
  exact Submodule.module (symmetricFormSubmodule (K := K) (V := V))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem symmetric_combination_nullity_bound (t : ι → K) (ht : t ≠ 0)
    (u : ℕ) (hu : u ≤ finrank K V) :
    (Nat.card {Q : ι → SymForm K V //
      u ≤ finrank K (weightedCombination t Q).val.ker} : ℝ) /
      Nat.card (ι → SymForm K V) ≤ 2^u / (Fintype.card K : ℝ)^((u+1).choose 2) := by
  rw [surjective_linear_probability (weightedCombination t)
    (weightedCombination_surjective t ht) (fun B : SymForm K V => u ≤ finrank K B.val.ker)]
  exact symmetric_nullity_probability_bound u hu

 theorem symmetric_bad_span_bound (u : ℕ) (hu : u ≤ finrank K V) :
    (Nat.card {Q : ι → SymForm K V // ∃ t : ι → K, t ≠ 0 ∧
      u ≤ finrank K (weightedCombination t Q).val.ker} : ℝ) /
      Nat.card (ι → SymForm K V) ≤
      (Fintype.card K : ℝ)^(Fintype.card ι) *
        (2^u / (Fintype.card K : ℝ)^((u+1).choose 2)) := by
  classical
  let T := {t : ι → K // t ≠ 0}
  have heq : {Q : ι → SymForm K V // ∃ t : ι → K, t ≠ 0 ∧
      u ≤ finrank K (weightedCombination t Q).val.ker} ≃
      {Q : ι → SymForm K V // ∃ t : T,
      u ≤ finrank K (weightedCombination t.val Q).val.ker} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun Q => by
      constructor
      · rintro ⟨t,ht,h⟩
        exact ⟨⟨t,ht⟩,h⟩
      · rintro ⟨t,h⟩
        exact ⟨t.val,t.property,h⟩)
  rw [Nat.card_congr heq]
  refine (finite_union_probability_bound
    (fun t : T => fun Q : ι → SymForm K V =>
      u ≤ finrank K (weightedCombination t.val Q).val.ker)
    _ (fun t => symmetric_combination_nullity_bound t.val t.property u hu)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hcard : Fintype.card T ≤ Fintype.card (ι → K) := Fintype.card_subtype_le _
  rw [Fintype.card_fun] at hcard
  exact_mod_cast hcard

 theorem symmetric_low_rank_span_bound (s : ℕ) (hs : s ≤ finrank K V) :
    (Nat.card {Q : ι → SymForm K V // ∃ t : ι → K, t ≠ 0 ∧
      finrank K (weightedCombination t Q).val.range ≤ s} : ℝ) /
      Nat.card (ι → SymForm K V) ≤
      (Fintype.card K : ℝ)^(Fintype.card ι) *
        (2^(finrank K V-s) / (Fintype.card K : ℝ)^((finrank K V-s+1).choose 2)) := by
  have heq : {Q : ι → SymForm K V // ∃ t : ι → K, t ≠ 0 ∧
      finrank K (weightedCombination t Q).val.range ≤ s} ≃
      {Q : ι → SymForm K V // ∃ t : ι → K, t ≠ 0 ∧
      finrank K V-s ≤ finrank K (weightedCombination t Q).val.ker} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun Q => by
      apply exists_congr
      intro t
      change (t ≠ 0 ∧ finrank K (weightedCombination t Q).val.range ≤ s) ↔
        (t ≠ 0 ∧ finrank K V-s ≤ finrank K (weightedCombination t Q).val.ker)
      have h : finrank K (weightedCombination t Q).val.range +
          finrank K (weightedCombination t Q).val.ker = finrank K V :=
        (weightedCombination t Q).val.finrank_range_add_finrank_ker
      apply and_congr_right
      intro ht
      constructor
      · intro hr
        omega
      · intro hk
        omega)
  rw [Nat.card_congr heq]
  exact symmetric_bad_span_bound (finrank K V-s) (Nat.sub_le _ _)

end GoodMinors
end SidorenkoCounterexample

namespace SidorenkoCounterexample
section FormGluing
variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V]

variable (U W : Submodule K V) (B : LinearMap.BilinForm K U) (C : LinearMap.BilinForm K W)
variable (p : U →ₗ[K] ↥(U ⊓ W)) (q : W →ₗ[K] ↥(U ⊓ W))

end FormGluing
section CyclicDifference
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end CyclicDifference
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module
section PlantedDifference
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (A₀ A₁ A₂ : Submodule K V)

end PlantedDifference
end SidorenkoCounterexample

namespace SidorenkoCounterexample
section ConstraintDensity
variable {K U W X : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
  [Finite U] [Finite W] [Finite X]

end ConstraintDensity
section ProductDensity
variable {U W X : Type*} [Finite U] [Finite W] [Finite X]

end ProductDensity
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module
section OriginalDifferences
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (A₀ A₁ A₂ : Submodule K V)

end OriginalDifferences
end SidorenkoCounterexample
namespace SidorenkoCounterexample
open Module
section ActualLiftCost
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Finite V]
variable (A₀ A₁ A₂ : Submodule K V)
end ActualLiftCost
end SidorenkoCounterexample

end OAI

namespace OAI

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section Bounds
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Finite V]

end Bounds
end SidorenkoCounterexample

end OAI

namespace OAI
namespace SidorenkoCounterexample
open Module
section CanonicalCoding
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

end CanonicalCoding
end SidorenkoCounterexample
end OAI

namespace OAI
namespace SidorenkoCounterexample
open Module
section TransverseForms
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end TransverseForms
end SidorenkoCounterexample
end OAI

namespace OAI
namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section UniformCountingBounds
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype K] [Finite V]

end UniformCountingBounds
end SidorenkoCounterexample

end OAI

namespace OAI
namespace SidorenkoCounterexample
open Module
section FullTripleOrbit
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable (ω : LinearMap.BilinForm K E)
abbrev SymplecticLagrangian := {L : Submodule K E // ω.orthogonal L = L}

end FullTripleOrbit
end SidorenkoCounterexample
end OAI

namespace OAI

namespace SidorenkoCounterexample
open Module
section GeneralIsometry
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

theorem orthogonal_map_isometry_between
    (ω : LinearMap.BilinForm K E) (η : LinearMap.BilinForm K F)
    (e : E ≃ₗ[K] F) (he : ∀ x y, η (e x) (e y) = ω x y)
    (U : Submodule K E) :
    η.orthogonal (U.map e.toLinearMap) = (ω.orthogonal U).map e.toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
    intro u hu
    rw [← he,e.apply_symm_apply]
    exact hx (e u) ⟨u,hu,rfl⟩
  · rintro ⟨y,hy,rfl⟩ _ ⟨u,hu,rfl⟩
    change η (e u) (e y) = 0
    rw [he]
    exact hy u hu

end GeneralIsometry

end SidorenkoCounterexample
end OAI

namespace OAI

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section GenericCounts
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

noncomputable def symplecticLagrangianEquiv
    (ω : LinearMap.BilinForm K E) (η : LinearMap.BilinForm K F)
    (e : E ≃ₗ[K] F) (he : ∀ x y, η (e x) (e y) = ω x y) :
    SymplecticLagrangian ω ≃ SymplecticLagrangian η :=
  (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv (by
    intro U
    change ω.orthogonal U = U ↔ η.orthogonal (U.map e.toLinearMap) = U.map e.toLinearMap
    rw [orthogonal_map_isometry_between ω η e he]
    exact (Submodule.orderIsoMapComap e).injective.eq_iff.symm)

end GenericCounts
end SidorenkoCounterexample
end OAI

namespace OAI

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section GenericReducedCount
variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]
variable (ω : LinearMap.BilinForm K E)

abbrev SymplecticCenterStratum (Y : SymplecticLagrangian ω) (r : ℕ) :=
  {L : SymplecticLagrangian ω // finrank K ↥(L.val ⊓ Y.val) = r}

end GenericReducedCount
end SidorenkoCounterexample
end OAI

namespace OAI
namespace SidorenkoCounterexample

def pairVertices : Fin 33 → Finset (Fin 13) := ![{0,2}, {0,3}, {2,3}, {0,9}, {2,9}, {0,1}, {1,3}, {2,4}, {3,4}, {1,9}, {4,9}, {1,10}, {3,10}, {3,11}, {4,11}, {1,12}, {9,12}, {4,8}, {8,9}, {1,7}, {7,10}, {10,11}, {8,11}, {7,12}, {8,12}, {5,7}, {5,10}, {5,11}, {6,8}, {6,11}, {6,7}, {6,12}, {5,6}]
def facePair : Fin 22 → Fin 3 → Fin 33 := ![![5, 1, 6], ![5, 3, 9], ![0, 1, 2], ![0, 3, 4], ![6, 11, 12], ![19, 11, 20], ![19, 15, 23], ![9, 15, 16], ![2, 7, 8], ![7, 4, 10], ![8, 13, 14], ![12, 13, 21], ![17, 10, 18], ![17, 14, 22], ![32, 25, 30], ![32, 27, 29], ![25, 26, 20], ![26, 27, 21], ![30, 31, 23], ![28, 29, 22], ![28, 31, 24], ![18, 24, 16]]
 theorem pairVertices_card : ∀ e, (pairVertices e).card = 2 := by decide
 theorem pairVertices_injective : Function.Injective pairVertices := by decide
 theorem facePair_injective : ∀ j, Function.Injective (facePair j) := by decide

end SidorenkoCounterexample
end OAI

namespace OAI
namespace SidorenkoCounterexample
def faceVertex : Fin 22 → Fin 3 → Fin 13 := ![![0, 1, 3], ![0, 1, 9], ![0, 2, 3], ![0, 2, 9], ![1, 3, 10], ![1, 7, 10], ![1, 7, 12], ![1, 9, 12], ![2, 3, 4], ![2, 4, 9], ![3, 4, 11], ![3, 10, 11], ![4, 8, 9], ![4, 8, 11], ![5, 6, 7], ![5, 6, 11], ![5, 7, 10], ![5, 10, 11], ![6, 7, 12], ![6, 8, 11], ![6, 8, 12], ![8, 9, 12]]
 theorem faceVertex_injective : ∀ j, Function.Injective (faceVertex j) := by decide

end SidorenkoCounterexample
end OAI

namespace OAI
namespace SidorenkoCounterexample
def incidentPairs (i : Fin 13) : Finset (Fin 33) := Finset.univ.filter (fun e => i∈pairVertices e)
 theorem incidentPairs_card_le : ∀ i, (incidentPairs i).card≤6 := by decide

end SidorenkoCounterexample
end OAI

namespace OAI
namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section ActiveFace
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype K] [Finite E]
variable (ω : LinearMap.BilinForm K E)
abbrev ActiveCenterSet (r : ℕ) (L : Fin 3 → SymplecticLagrangian ω) (T : Finset (Fin 3)) :=
  {Y : SymplecticLagrangian ω // ∀ i∈T,finrank K ↥((L i).val⊓Y.val)=r}
noncomputable def activeFaceDensity (r : ℕ) (A : SymplecticLagrangian ω)
    (L : Fin 3 → SymplecticLagrangian ω) (T : Finset (Fin 3)) : ℝ :=
  (Nat.card (ActiveCenterSet ω r L T):ℝ)/(Nat.card (SymplecticLagrangian ω):ℝ)*
    ((Nat.card (SymplecticLagrangian ω):ℝ)/Nat.card (SymplecticCenterStratum ω A r))^T.card
 omit [Fintype K] [Finite E] in
 theorem activeFaceDensity_nonneg (r : ℕ) (A : SymplecticLagrangian ω)
    (L : Fin 3 → SymplecticLagrangian ω) (T : Finset (Fin 3)) :
    0 ≤ activeFaceDensity ω r A L T := by unfold activeFaceDensity; positivity

end ActiveFace
end SidorenkoCounterexample
end OAI

namespace OAI
namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section ActiveFaceBound
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype K] [Finite E]
variable (ω : LinearMap.BilinForm K E)
 theorem fin3_subsets (T : Finset (Fin 3)) : T=∅ ∨ T={0} ∨ T={1} ∨ T={2} ∨
    T={0,1} ∨ T={0,2} ∨ T={1,2} ∨ T=Finset.univ := by
  revert T; decide

end ActiveFaceBound
end SidorenkoCounterexample
end OAI

namespace OAI
namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section ActualProfile
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Finite E]
variable (ω : LinearMap.BilinForm K E)
noncomputable def actualSingularTail (r : ℕ) (A : SymplecticLagrangian ω)
    (T : Fin 22 → Finset (Fin 3)) : ℝ := by
  classical
  let := Fintype.ofFinite (Fin 13 → SymplecticLagrangian ω)
  exact (∑ L : Fin 13 → SymplecticLagrangian ω,
    if ∃ e, finrank K ↥((pairVertices e).inf fun i => (L i).val : Submodule K E) ≠ 0
    then ∏ j, activeFaceDensity ω r A (fun i => L (faceVertex j i)) (T j) else 0) /
      (Nat.card (SymplecticLagrangian ω) : ℝ)^13

end ActualProfile
end SidorenkoCounterexample
end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open Module LinearMap

section Forms
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def radicalQuotientForm (B : LinearMap.BilinForm K V) (hB : B.IsSymm) :
    LinearMap.BilinForm K (V ⧸ B.ker) :=
  LinearMap.IsRefl.liftQ₂ B B.ker hB.isRefl le_rfl

@[simp] theorem radicalQuotientForm_mk (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (x y : V) : radicalQuotientForm B hB
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := rfl

theorem radicalQuotientForm_nondegenerate [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) :
    (radicalQuotientForm B hB).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  apply bot_unique
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    apply (Submodule.Quotient.mk_eq_zero B.ker).mpr
    apply LinearMap.mem_ker.mpr
    ext y
    have h := congrArg (fun f => f (Submodule.Quotient.mk y)) hx
    exact h

theorem radicalQuotientForm_isSymm (B : LinearMap.BilinForm K V) (hB : B.IsSymm) :
    (radicalQuotientForm B hB).IsSymm := by
  constructor
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y => exact hB.eq x y

theorem form_isSymm_neg (B : LinearMap.BilinForm K V) (hB : B.IsSymm) :
    (-B).IsSymm := by
  constructor
  intro x y
  change -(B x y) = -(B y x)
  rw [hB.eq x y]

def radicalNegEquiv (B : LinearMap.BilinForm K V) :
    (V ⧸ (-B).ker) ≃ₗ[K] (V ⧸ B.ker) :=
  Submodule.quotEquivOfEq _ _ (LinearMap.ker_neg B)

theorem radicalQuotientForm_neg (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (x y : V ⧸ (-B).ker) :
    radicalQuotientForm (-B) (form_isSymm_neg B hB) x y =
      -(radicalQuotientForm B hB (radicalNegEquiv B x) (radicalNegEquiv B y)) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y => rfl

variable [FiniteDimensional K V] [Fintype K] [DecidableEq K]

noncomputable def discriminantSign (B : LinearMap.BilinForm K V) (hB : B.IsSymm) : ℤ :=
  quadraticChar K ((radicalQuotientForm B hB).toMatrix
    (Module.finBasis K (V ⧸ B.ker))).det

theorem discriminantSign_ne_zero (B : LinearMap.BilinForm K V) (hB : B.IsSymm) :
    discriminantSign B hB ≠ 0 := by
  apply mt quadraticChar_eq_zero_iff.mp
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
    (radicalQuotientForm_nondegenerate B hB)

theorem discriminantSign_sq (B : LinearMap.BilinForm K V) (hB : B.IsSymm) :
    discriminantSign B hB ^ 2 = 1 := by
  apply quadraticChar_sq_one
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
    (radicalQuotientForm_nondegenerate B hB)

theorem discriminantSign_cases (B : LinearMap.BilinForm K V) (hB : B.IsSymm) :
    discriminantSign B hB = 1 ∨ discriminantSign B hB = -1 := by
  apply quadraticChar_dichotomy
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
    (radicalQuotientForm_nondegenerate B hB)

omit [FiniteDimensional K V] in

theorem determinant_character_basis_independent {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b c : Basis ι K V) (B : LinearMap.BilinForm K V) :
    quadraticChar K (B.toMatrix b).det = quadraticChar K (B.toMatrix c).det := by
  have hu : (b.toMatrix c).det ≠ 0 := (b.isUnit_det c).ne_zero
  rw [← B.toMatrix_mul_basis_toMatrix b c, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, map_mul, map_mul]
  have hsq := quadraticChar_sq_one (F := K) hu
  linear_combination -(quadraticChar K (B.toMatrix b).det) * hsq

omit [FiniteDimensional K V] in

theorem determinant_character_basis_independent_indices {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K V) (c : Basis κ K V) (B : LinearMap.BilinForm K V) :
    quadraticChar K (B.toMatrix b).det = quadraticChar K (B.toMatrix c).det := by
  classical
  let e := b.indexEquiv c
  have h : B.toMatrix (b.reindex e) = Matrix.reindex e e (B.toMatrix b) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply]
  calc
    quadraticChar K (B.toMatrix b).det =
        quadraticChar K (B.toMatrix (b.reindex e)).det := by
      rw [h, Matrix.det_reindex_self]
    _ = quadraticChar K (B.toMatrix c).det :=
      determinant_character_basis_independent _ _ _

theorem discriminantSign_eq (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K (V ⧸ B.ker)) :
    discriminantSign B hB = quadraticChar K ((radicalQuotientForm B hB).toMatrix b).det :=
  determinant_character_basis_independent_indices _ _ _

theorem discriminantSign_neg (B : LinearMap.BilinForm K V) (hB : B.IsSymm) :
    discriminantSign (-B) (form_isSymm_neg B hB) =
      quadraticChar K ((-1 : K) ^ finrank K (V ⧸ B.ker)) * discriminantSign B hB := by
  classical
  let b := Module.finBasis K (V ⧸ B.ker)
  rw [discriminantSign_eq (-B) (form_isSymm_neg B hB)
    (b.map (radicalNegEquiv B).symm)]
  have hm : (radicalQuotientForm (-B) (form_isSymm_neg B hB)).toMatrix
      (b.map (radicalNegEquiv B).symm) = -(radicalQuotientForm B hB).toMatrix b := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Basis.map_apply, Matrix.neg_apply]
    rw [radicalQuotientForm_neg B hB]
    simp only [LinearEquiv.apply_symm_apply]
  rw [hm, Matrix.det_neg, map_mul, Fintype.card_fin]
  rfl

end Forms
section Pullback
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

 theorem pullback_isSymm (B : LinearMap.BilinForm K W) (hB : B.IsSymm)
    (f : V →ₗ[K] W) : LinearMap.BilinForm.IsSymm (B.compl₁₂ f f) := by
  constructor
  intro x y
  exact hB.eq (f x) (f y)

theorem pullback_ker (B : LinearMap.BilinForm K W) (hB : B.Nondegenerate)
    (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    (B.compl₁₂ f f).ker = f.ker := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    apply hB.1
    intro y
    obtain ⟨z, rfl⟩ := hf y
    exact congrArg (fun g => g z) hx
  · intro hx
    ext y
    simp [hx]

noncomputable def pullbackQuotientEquiv (B : LinearMap.BilinForm K W)
    (hB : B.Nondegenerate) (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    (V ⧸ (B.compl₁₂ f f).ker) ≃ₗ[K] W :=
  (Submodule.quotEquivOfEq _ _ (pullback_ker B hB f hf)).trans
    (f.quotKerEquivOfSurjective hf)

@[simp] theorem pullbackQuotientEquiv_mk (B : LinearMap.BilinForm K W)
    (hB : B.Nondegenerate) (f : V →ₗ[K] W) (hf : Function.Surjective f) (x : V) :
    pullbackQuotientEquiv B hB f hf (Submodule.Quotient.mk x) = f x := rfl

theorem pullbackQuotientForm (B : LinearMap.BilinForm K W)
    (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (f : V →ₗ[K] W) (hf : Function.Surjective f)
    (x y : V ⧸ (B.compl₁₂ f f).ker) :
    radicalQuotientForm (B.compl₁₂ f f) (pullback_isSymm B hBs f) x y =
      B (pullbackQuotientEquiv B hB f hf x) (pullbackQuotientEquiv B hB f hf y) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y => rfl

variable [FiniteDimensional K V] [Fintype K] [DecidableEq K]

theorem discriminantSign_pullback (B : LinearMap.BilinForm K W)
    (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (f : V →ₗ[K] W) (hf : Function.Surjective f)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K W) :
    discriminantSign (B.compl₁₂ f f) (pullback_isSymm B hBs f) =
      quadraticChar K (B.toMatrix b).det := by
  classical
  let e := pullbackQuotientEquiv B hB f hf
  rw [discriminantSign_eq _ _ (b.map e.symm)]
  congr 2
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, Basis.map_apply]
  rw [pullbackQuotientForm B hBs hB f hf]
  simp only [e, LinearEquiv.apply_symm_apply]

end Pullback
section MatrixForms
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem matrix_bilin_eval (M : Matrix n n K) (x y : n → K) :
    M.toBilin' x y = (M.transpose.mulVec x) ⬝ᵥ y := by
  rw [Matrix.toBilin'_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem matrix_bilin_ker (M : Matrix n n K) :
    M.toBilin'.ker = M.transpose.toLin'.ker := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    matrix_bilin_eval, Matrix.toLin'_apply]
  exact dotProduct_eq_zero_iff

theorem matrix_radical_quotient_rank (M : Matrix n n K) :
    finrank K ((n → K) ⧸ M.toBilin'.ker) = M.rank := by
  have h₁ := M.toBilin'.ker.finrank_quotient_add_finrank
  have h₂ := M.transpose.toLin'.finrank_range_add_finrank_ker
  rw [matrix_bilin_ker] at h₁
  have hr : finrank K M.transpose.toLin'.range = M.transpose.rank := rfl
  rw [hr, Matrix.rank_transpose] at h₂
  rw [matrix_bilin_ker]
  omega

theorem matrix_rank_neg (M : Matrix n n K) : (-M).rank = M.rank := by
  change finrank K (Matrix.toLin' (-M)).range = finrank K (Matrix.toLin' M).range
  rw [map_neg, LinearMap.range_neg]

end MatrixForms
end SidorenkoCounterexample

namespace SidorenkoCounterexample

def MainClaim : Prop := ∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (Fin n),
    (∃ u v, G.Adj u v) ∧ homDensity H G < (edgeDensity G) ^ 66

end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module

section FiniteLayer
variable (K : Type*) [Field K] (D : ℕ)

variable [Fintype K] [DecidableEq K]
noncomputable instance : Fintype (SymMatrix K D) := Fintype.ofFinite _

noncomputable def matrixSign (Z : SymMatrix K D) : ℤ :=
  discriminantSign Z.val.toBilin' (Matrix.isSymm_toBilin'_iff_isSymm.mpr Z.property)

theorem exists_matrix_of_nonsingular {r : ℕ} (hrD : r ≤ D)
    (R : Matrix (Fin r) (Fin r) K) (hRs : R.IsSymm) (hR : R.det ≠ 0) :
    ∃ Z : SymMatrix K D, Z.val.rank = r ∧
      matrixSign K D Z = quadraticChar K R.det := by
  classical
  let f : (Fin D → K) →ₗ[K] (Fin r → K) :=
    LinearMap.funLeft K K (Fin.castLE hrD)
  have hf : Function.Surjective f :=
    LinearMap.funLeft_surjective_of_injective K K _ (Fin.castLE_injective hrD)
  have hbs : R.toBilin'.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hRs
  have hb : R.toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hR
  let B : LinearMap.BilinForm K (Fin D → K) := R.toBilin'.compl₁₂ f f
  have hB : B.IsSymm := pullback_isSymm _ hbs f
  let Z : SymMatrix K D := ⟨B.toMatrix',
    LinearMap.BilinForm.isSymm_toMatrix'_iff_isSymm.mpr hB⟩
  have hz : Z.val.toBilin' = B := Matrix.toBilin'_toMatrix' B
  refine ⟨Z, ?_, ?_⟩
  · rw [← matrix_radical_quotient_rank, hz]
    calc
      finrank K ((Fin D → K) ⧸ B.ker) = finrank K (Fin r → K) :=
        (pullbackQuotientEquiv R.toBilin' hb f hf).finrank_eq
      _ = r := by simp
  · unfold matrixSign
    simp only [hz]
    have he := discriminantSign_pullback R.toBilin' hbs hb f hf
      (Pi.basisFun K (Fin r))
    convert he using 1
    exact congrArg (fun M : Matrix (Fin r) (Fin r) K => quadraticChar K M.det)
      (LinearMap.BilinForm.toMatrix'_toBilin' R).symm

theorem exists_matrix_rank_sign {r : ℕ} (hr : 0 < r) (hrD : r ≤ D)
    (hK : ringChar K ≠ 2) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    ∃ Z : SymMatrix K D, Z.val.rank = r ∧ matrixSign K D Z = ξ := by
  classical
  have ha : ∃ a : K, a ≠ 0 ∧ quadraticChar K a = ξ := by
    rcases hξ with rfl | rfl
    · exact ⟨1, one_ne_zero, map_one _⟩
    · obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := K) hK
      refine ⟨a, ?_, ha⟩
      intro haz
      simp [haz] at ha
  obtain ⟨a, ha, hax⟩ := ha
  let i₀ : Fin r := ⟨0, hr⟩
  let R : Matrix (Fin r) (Fin r) K :=
    Matrix.diagonal fun i => if i = i₀ then a else 1
  have hdet : R.det = a := by
    simp [R, Matrix.det_diagonal]
  obtain ⟨Z, hz, hs⟩ := exists_matrix_of_nonsingular K D hrD R
    (Matrix.isSymm_diagonal _) (hdet ▸ ha)
  exact ⟨Z, hz, hs.trans (hdet ▸ hax)⟩

noncomputable def signedLayer (r : ℕ) (ξ : ℤ) : Finset (SymMatrix K D) := by
  classical
  exact Finset.univ.filter fun Z => Z.val.rank = r ∧ matrixSign K D Z = ξ

noncomputable def layerMass (r : ℕ) (ξ : ℤ) : ℝ :=
  (signedLayer K D r ξ).card / (Fintype.card (SymMatrix K D) : ℝ)

noncomputable def rankKernel (r : ℕ) (ξ : ℤ) (Z : SymMatrix K D) : ℝ := by
  classical
  exact if Z ∈ signedLayer K D r ξ then (layerMass K D r ξ)⁻¹ else 0

theorem matrixSign_neg (Z : SymMatrix K D) :
    matrixSign K D (-Z) = quadraticChar K ((-1 : K) ^ Z.val.rank) *
      matrixSign K D Z := by
  have hs := discriminantSign_neg Z.val.toBilin'
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr Z.property)
  simpa only [matrixSign, Submodule.coe_neg, map_neg, matrix_radical_quotient_rank] using hs

@[simp] theorem mem_signedLayer (r : ℕ) (ξ : ℤ) (Z : SymMatrix K D) :
    Z ∈ signedLayer K D r ξ ↔ Z.val.rank = r ∧ matrixSign K D Z = ξ := by
  classical
  simp [signedLayer]

theorem signedLayer_nonempty {r : ℕ} (hr : 0 < r) (hrD : r ≤ D)
    (hK : ringChar K ≠ 2) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    (signedLayer K D r ξ).Nonempty := by
  obtain ⟨Z, hz, hs⟩ := exists_matrix_rank_sign K D hr hrD hK hξ
  exact ⟨Z, (mem_signedLayer K D r ξ Z).mpr ⟨hz, hs⟩⟩

theorem layerMass_pos {r : ℕ} (hr : 0 < r) (hrD : r ≤ D)
    (hK : ringChar K ≠ 2) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    0 < layerMass K D r ξ := by
  apply div_pos
  · exact_mod_cast (signedLayer_nonempty K D hr hrD hK hξ).card_pos
  · exact_mod_cast Fintype.card_pos (α := SymMatrix K D)

theorem rankKernel_nonneg (r : ℕ) (ξ : ℤ) (Z : SymMatrix K D) :
    0 ≤ rankKernel K D r ξ Z := by
  classical
  unfold rankKernel layerMass
  split_ifs <;> positivity

theorem neg_mem_signedLayer (r : ℕ) (ξ : ℤ) (Z : SymMatrix K D) :
    -Z ∈ signedLayer K D r ξ ↔
      Z ∈ signedLayer K D r (quadraticChar K ((-1 : K) ^ r) * ξ) := by
  rw [mem_signedLayer, mem_signedLayer]
  have hc := quadraticChar_sq_one (F := K) (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero))
  simp only [Submodule.coe_neg, matrix_rank_neg, matrixSign_neg]
  constructor
  · rintro ⟨hz, hs⟩
    rw [hz] at hs
    refine ⟨hz, ?_⟩
    linear_combination quadraticChar K ((-1 : K) ^ r) * hs -
      matrixSign K D Z * hc
  · rintro ⟨hz, hs⟩
    refine ⟨hz, ?_⟩
    rw [hz, hs]
    linear_combination ξ * hc

theorem signedLayer_card_neg (r : ℕ) (ξ : ℤ) :
    (signedLayer K D r ξ).card =
      (signedLayer K D r (quadraticChar K ((-1 : K) ^ r) * ξ)).card := by
  classical
  apply Finset.card_bij (fun Z _ => -Z)
  · intro Z hZ
    exact (neg_mem_signedLayer K D r ξ (-Z)).mp (by simpa using hZ)
  · intro Z _ W _ h
    exact neg_injective h
  · intro Z hZ
    exact ⟨-Z, (neg_mem_signedLayer K D r ξ Z).mpr hZ, neg_neg Z⟩

theorem rankKernel_neg (r : ℕ) (ξ : ℤ) (Z : SymMatrix K D) :
    rankKernel K D r ξ (-Z) =
      rankKernel K D r (quadraticChar K ((-1 : K) ^ r) * ξ) Z := by
  classical
  unfold rankKernel
  simp only [neg_mem_signedLayer]
  congr 1
  unfold layerMass
  rw [signedLayer_card_neg]

end FiniteLayer

noncomputable def uniformMean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

theorem uniformMean_rankKernel {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (D r : ℕ) (hr : 0 < r) (hrD : r ≤ D) (hK : ringChar K ≠ 2)
    {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    uniformMean (rankKernel K D r ξ) = 1 := by
  classical
  have hs := (signedLayer_nonempty K D hr hrD hK hξ).card_pos
  have hc := Fintype.card_pos (α := SymMatrix K D)
  unfold uniformMean rankKernel
  rw [Finset.sum_ite_mem]
  simp only [Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold layerMass
  have hs' : ((signedLayer K D r ξ).card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hc' : (Fintype.card (SymMatrix K D) : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

abbrev OddPrime := {q : ℕ // q.Prime ∧ q ≠ 2}
instance (q : OddPrime) : Fact q.val.Prime := ⟨q.property.1⟩

def primeInfinity : Filter OddPrime := Filter.comap Subtype.val Filter.atTop

end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module LinearMap

end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section Border
variable {K : Type*} [Field K]
def borderIndex (n : ℕ) : Fin (n+1) ≃ Fin n ⊕ PUnit.{1} :=
  (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit (Fin n))

def borderRaw {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (z : Fin n → K) (a : K) :
    Matrix (Fin n ⊕ PUnit.{1}) (Fin n ⊕ PUnit.{1}) K :=
  Matrix.fromBlocks M (Matrix.of fun i _ => z i) (Matrix.of fun _ j => z j) (Matrix.of fun _ _ => a)

def symmetricBorder {n : ℕ} (M : SymMatrix K n) (z : Fin n → K) (a : K) : SymMatrix K (n+1) :=
  ⟨(borderRaw M.val z a).submatrix (borderIndex n) (borderIndex n), by
    ext i j
    change borderRaw M.val z a (borderIndex n j) (borderIndex n i) =
      borderRaw M.val z a (borderIndex n i) (borderIndex n j)
    cases borderIndex n i with
    | inl i => cases borderIndex n j with
      | inl j => exact M.property.apply i j
      | inr j => rfl
    | inr i => cases borderIndex n j <;> rfl⟩

def borderUnpack {n : ℕ} (M : SymMatrix K (n+1)) :
    SymMatrix K n × (Fin n → K) × K :=
  (⟨M.val.submatrix (fun i => (borderIndex n).symm (.inl i))
      (fun i => (borderIndex n).symm (.inl i)), by
      ext i j; exact M.property.apply _ _⟩,
   fun i => M.val ((borderIndex n).symm (.inl i)) ((borderIndex n).symm (.inr PUnit.unit)),
   M.val ((borderIndex n).symm (.inr PUnit.unit)) ((borderIndex n).symm (.inr PUnit.unit)))

def symmetricBorderEquiv (n : ℕ) :
    SymMatrix K (n+1) ≃ SymMatrix K n × (Fin n → K) × K where
  toFun := borderUnpack
  invFun x := symmetricBorder x.1 x.2.1 x.2.2
  left_inv M := by
    apply Subtype.ext
    ext i j
    obtain ⟨i,rfl⟩ := (borderIndex n).symm.surjective i
    obtain ⟨j,rfl⟩ := (borderIndex n).symm.surjective j
    cases i with
    | inl i => cases j with
      | inl j => simp [symmetricBorder,borderUnpack,borderRaw,Matrix.fromBlocks]
      | inr j => cases j; simp [symmetricBorder,borderUnpack,borderRaw,Matrix.fromBlocks]
    | inr i =>
      cases i
      cases j with
      | inl j =>
        simpa [symmetricBorder,borderUnpack,borderRaw,Matrix.fromBlocks] using
          (M.property.apply ((borderIndex n).symm (.inr PUnit.unit))
            ((borderIndex n).symm (.inl j)))
      | inr j => cases j; simp [symmetricBorder,borderUnpack,borderRaw,Matrix.fromBlocks]
  right_inv x := by
    rcases x with ⟨M,z,a⟩
    apply Prod.ext
    · apply Subtype.ext; ext i j; simp [symmetricBorder,borderUnpack,borderRaw,Matrix.fromBlocks]
    · apply Prod.ext
      · funext i; simp [symmetricBorder,borderUnpack,borderRaw,Matrix.fromBlocks]
      · simp [symmetricBorder,borderUnpack,borderRaw,Matrix.fromBlocks]

 theorem symmetricBorder_det {n : ℕ} (M : SymMatrix K n) (z : Fin n → K) (a : K)
    (hM : M.val.det ≠ 0) :
    (symmetricBorder M z a).val.det = M.val.det * (a - z ⬝ᵥ (M.val⁻¹.mulVec z)) := by
  classical
  let := Matrix.invertibleOfIsUnitDet M.val (isUnit_iff_ne_zero.mpr hM)
  rw [symmetricBorder,Matrix.det_submatrix_equiv_self]
  dsimp only [borderRaw]
  rw [Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.invOf_eq_nonsing_inv, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

end Border
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open scoped BigOperators
section Mean
variable {A B : Type*} [Fintype A] [Fintype B]
theorem uniformMean_congr {f g : A → ℝ} (h : ∀ a, f a = g a) :
    uniformMean f = uniformMean g := by
  unfold uniformMean
  congr 1
  exact Finset.sum_congr rfl fun a _ => h a

theorem uniformMean_equiv (e : A ≃ B) (f : B → ℝ) :
    uniformMean (f ∘ e) = uniformMean f := by
  unfold uniformMean
  dsimp only [Function.comp_def]
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

theorem uniformMean_prod (f : A × B → ℝ) :
    uniformMean f = uniformMean fun a => uniformMean fun b => f (a,b) := by
  unfold uniformMean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [← Finset.sum_div]
  ring

theorem uniformMean_const [Nonempty A] (c : ℝ) : uniformMean (fun _ : A => c) = c := by
  simp [uniformMean, (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := A)) :
    (Fintype.card A : ℝ) ≠ 0)]

theorem uniformMean_add (f g : A → ℝ) :
    uniformMean (fun a => f a + g a) = uniformMean f + uniformMean g := by
  simp [uniformMean, Finset.sum_add_distrib, add_div]

theorem uniformMean_sub (f g : A → ℝ) :
    uniformMean (fun a => f a - g a) = uniformMean f - uniformMean g := by
  simp [uniformMean, Finset.sum_sub_distrib, sub_div]

theorem uniformMean_mul (c : ℝ) (f : A → ℝ) :
    uniformMean (fun a => c * f a) = c * uniformMean f := by
  simp [uniformMean, ← Finset.mul_sum, mul_div_assoc]

theorem uniformMean_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    uniformMean f ≤ uniformMean g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun a _ => h a

theorem uniformMean_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ uniformMean f :=
  div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem abs_uniformMean_le (f : A → ℝ) :
    |uniformMean f| ≤ uniformMean fun a => |f a| := by
  unfold uniformMean
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ Fintype.card A from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)

theorem uniformMean_bound [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    uniformMean f ≤ c := by
  simpa only [uniformMean_const] using uniformMean_mono h

theorem uniformMean_indicator (p : A → Prop) [DecidablePred p] :
    uniformMean (fun a => if p a then 1 else 0) =
      (Fintype.card {a // p a} : ℝ) / Fintype.card A := by
  simp [uniformMean, Fintype.card_subtype, Finset.sum_boole]
end Mean
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open scoped BigOperators
section Scalar
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
noncomputable def characterSignIndicator (ξ : ℤ) (a : K) : ℝ :=
  if quadraticChar K a = ξ then 1 else 0

 theorem characterSignIndicator_nonneg (ξ : ℤ) (a : K) : 0 ≤ characterSignIndicator ξ a := by
  unfold characterSignIndicator; split <;> norm_num
 theorem characterSignIndicator_le_one (ξ : ℤ) (a : K) : characterSignIndicator ξ a ≤ 1 := by
  unfold characterSignIndicator; split <;> norm_num

 theorem characterSignIndicator_formula {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) (a : K) :
    2 * characterSignIndicator ξ a =
      (if a = 0 then 0 else 1) + (ξ : ℝ) * (quadraticChar K a : ℝ) := by
  by_cases ha : a = 0
  · rcases hξ with rfl | rfl <;> simp [characterSignIndicator, ha]
  · rcases quadraticChar_dichotomy ha with hc | hc <;>
      rcases hξ with rfl | rfl <;> norm_num [characterSignIndicator, hc, ha]

omit [Field K] in
 theorem uniformMean_singleton (b : K) :
    uniformMean (fun a : K => if a = b then 1 else 0) = 1 / (Fintype.card K : ℝ) := by
  simp [uniformMean]

 theorem uniformMean_nonzero :
    uniformMean (fun a : K => if a = 0 then 0 else 1) = 1 - 1 / (Fintype.card K : ℝ) := by
  have h := uniformMean_sub (fun _ : K => (1 : ℝ)) (fun a => if a = 0 then 1 else 0)
  simp only [uniformMean_const, uniformMean_singleton] at h
  rw [← h]
  apply uniformMean_congr
  intro a; split <;> simp_all

 theorem uniformMean_character (hK : ringChar K ≠ 2) :
    uniformMean (fun a : K => (quadraticChar K a : ℝ)) = 0 := by
  unfold uniformMean
  have h : (∑ a : K, (quadraticChar K a : ℝ)) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hK
  rw [h, zero_div]

 theorem uniformMean_characterSignIndicator (hK : ringChar K ≠ 2)
    {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    uniformMean (characterSignIndicator (K := K) ξ) =
      (1 - 1 / (Fintype.card K : ℝ)) / 2 := by
  have h := uniformMean_congr (characterSignIndicator_formula (K := K) hξ)
  rw [uniformMean_mul, uniformMean_add, uniformMean_nonzero,
    uniformMean_mul, uniformMean_character hK, mul_zero, add_zero] at h
  linarith

 def scalarAffineEquiv (c b : K) (hc : c ≠ 0) : K ≃ K where
  toFun a := c * (a-b)
  invFun t := t/c+b
  left_inv a := by field_simp; ring
  right_inv t := by field_simp; ring

omit [DecidableEq K] in
 theorem uniformMean_affine (c b : K) (hc : c ≠ 0) (f : K → ℝ) :
    uniformMean (fun a => f (c * (a-b))) = uniformMean f :=
  uniformMean_equiv (scalarAffineEquiv c b hc) f
end Scalar

section MatrixSign
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
noncomputable def symmetricSingularProb (n : ℕ) : ℝ :=
  uniformMean fun M : SymMatrix K n => if M.val.det = 0 then 1 else 0
noncomputable def symmetricSignProb (n : ℕ) (ξ : ℤ) : ℝ :=
  uniformMean fun M : SymMatrix K n => characterSignIndicator ξ M.val.det

 theorem border_singularMean {n : ℕ} (M : SymMatrix K n) (z : Fin n → K)
    (hM : M.val.det ≠ 0) :
    uniformMean (fun a => if (symmetricBorder M z a).val.det = 0 then 1 else 0) =
      1 / (Fintype.card K : ℝ) := by
  simp_rw [symmetricBorder_det M z _ hM, mul_eq_zero, hM, false_or, sub_eq_zero]
  exact uniformMean_singleton _

 theorem border_signMean {n : ℕ} (M : SymMatrix K n) (z : Fin n → K)
    (hM : M.val.det ≠ 0) (hK : ringChar K ≠ 2) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    uniformMean (fun a => characterSignIndicator ξ (symmetricBorder M z a).val.det) =
      (1 - 1 / (Fintype.card K : ℝ)) / 2 := by
  simp_rw [symmetricBorder_det M z _ hM]
  rw [uniformMean_affine _ _ hM, uniformMean_characterSignIndicator hK hξ]

 theorem symmetricSingularProb_nonneg (n : ℕ) : 0 ≤ symmetricSingularProb (K := K) n := by
  apply uniformMean_nonneg; intro M; split <;> norm_num

 theorem symmetricSingularProb_zero : symmetricSingularProb (K := K) 0 = 0 := by
  unfold symmetricSingularProb
  simp [Matrix.det_isEmpty, uniformMean]

 theorem symmetricSingularProb_succ (n : ℕ) :
    symmetricSingularProb (K := K) (n+1) ≤
      symmetricSingularProb (K := K) n + 1 / (Fintype.card K : ℝ) := by
  classical
  unfold symmetricSingularProb
  rw [← uniformMean_equiv (symmetricBorderEquiv (K := K) n).symm,
    uniformMean_prod]
  dsimp only [Function.comp_def, symmetricBorderEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ ≤ uniformMean (fun M : SymMatrix K n =>
        (if M.val.det = 0 then 1 else 0) + 1 / (Fintype.card K : ℝ)) := by
      apply uniformMean_mono
      intro M
      rw [uniformMean_prod]
      by_cases hM : M.val.det = 0
      · simp only [hM, ite_true]
        apply le_trans (show uniformMean (fun z => uniformMean (fun a =>
          if (symmetricBorder M z a).val.det = 0 then 1 else 0)) ≤ 1 from
          uniformMean_bound fun z => uniformMean_bound fun a => by split <;> norm_num)
        have : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
        linarith
      · simp only [hM, ite_false, zero_add]
        simp_rw [border_singularMean M _ hM]
        exact le_of_eq (uniformMean_const _)
    _ = _ := by rw [uniformMean_add, uniformMean_const]

 theorem symmetricSingularProb_bound (n : ℕ) :
    symmetricSingularProb (K := K) n ≤ n / (Fintype.card K : ℝ) := by
  induction n with
  | zero => simp [symmetricSingularProb_zero]
  | succ n ih =>
    calc
      _ ≤ symmetricSingularProb (K := K) n + 1 / (Fintype.card K : ℝ) :=
        symmetricSingularProb_succ n
      _ ≤ n / (Fintype.card K : ℝ) + 1 / (Fintype.card K : ℝ) := by linarith
      _ = _ := by push_cast; ring

 theorem symmetricSignProb_nonneg (n : ℕ) (ξ : ℤ) : 0 ≤ symmetricSignProb (K := K) n ξ :=
  uniformMean_nonneg fun _ => characterSignIndicator_nonneg ..

 theorem symmetricSignProb_le_one (n : ℕ) (ξ : ℤ) : symmetricSignProb (K := K) n ξ ≤ 1 :=
  uniformMean_bound fun _ => characterSignIndicator_le_one ..

 theorem symmetricSignProb_succ_error (n : ℕ) (hK : ringChar K ≠ 2)
    {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    |symmetricSignProb (K := K) (n+1) ξ - 1/2| ≤
      symmetricSingularProb (K := K) n + 1 / (Fintype.card K : ℝ) := by
  classical
  have hq : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
  unfold symmetricSignProb
  rw [← uniformMean_equiv (symmetricBorderEquiv (K := K) n).symm, uniformMean_prod]
  dsimp only [Function.comp_def, symmetricBorderEquiv, Equiv.coe_fn_symm_mk]
  rw [← uniformMean_const (A := SymMatrix K n) (1/2), ← uniformMean_sub]
  calc
    _ ≤ uniformMean (fun M : SymMatrix K n =>
      |uniformMean (fun za : (Fin n → K) × K =>
        characterSignIndicator ξ (symmetricBorder M za.1 za.2).val.det) - 1/2|) :=
      abs_uniformMean_le _
    _ ≤ uniformMean (fun M : SymMatrix K n =>
        (if M.val.det = 0 then 1 else 0) + 1 / (Fintype.card K : ℝ)) := by
      apply uniformMean_mono
      intro M
      rw [uniformMean_prod]
      by_cases hM : M.val.det = 0
      · simp only [hM, ite_true]
        have h0 := uniformMean_nonneg (fun z : Fin n → K =>
          uniformMean_nonneg fun a => characterSignIndicator_nonneg ξ
            (symmetricBorder M z a).val.det)
        have h1 := uniformMean_bound (fun z : Fin n → K =>
          uniformMean_bound fun a => characterSignIndicator_le_one ξ
            (symmetricBorder M z a).val.det)
        apply abs_le.mpr
        constructor <;> linarith
      · simp only [hM, ite_false, zero_add]
        simp_rw [border_signMean M _ hM hK hξ]
        rw [uniformMean_const]
        apply abs_le.mpr
        constructor <;> linarith
    _ = _ := by rw [uniformMean_add, uniformMean_const]; rfl

 theorem symmetricSignProb_error (n : ℕ) (hn : 0 < n) (hK : ringChar K ≠ 2)
    {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    |symmetricSignProb (K := K) n ξ - 1/2| ≤ n / (Fintype.card K : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  calc
    _ ≤ symmetricSingularProb (K := K) m + 1 / (Fintype.card K : ℝ) :=
      symmetricSignProb_succ_error m hK hξ
    _ ≤ m / (Fintype.card K : ℝ) + 1 / (Fintype.card K : ℝ) := by
      have := symmetricSingularProb_bound (K := K) m
      linarith
    _ = _ := by push_cast; ring

end MatrixSign
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
section NondegSign
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Fintype K] [DecidableEq K]

theorem discriminantSign_nondegenerate (B : LinearMap.BilinForm K V)
    (hBs : B.IsSymm) (hB : B.Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V) :
    discriminantSign B hBs = quadraticChar K (B.toMatrix b).det := by
  simpa only [LinearMap.compl₁₂_id_id] using
    discriminantSign_pullback B hBs hB LinearMap.id Function.surjective_id b

end NondegSign
section SumForms
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def orthogonalSumForm (A : LinearMap.BilinForm K V) (B : LinearMap.BilinForm K W) :
    LinearMap.BilinForm K (V × W) :=
  A.compl₁₂ (LinearMap.fst K V W) (LinearMap.fst K V W) +
    B.compl₁₂ (LinearMap.snd K V W) (LinearMap.snd K V W)

@[simp] theorem orthogonalSumForm_apply (A : LinearMap.BilinForm K V)
    (B : LinearMap.BilinForm K W) (x y : V × W) :
    orthogonalSumForm A B x y = A x.1 y.1 + B x.2 y.2 := rfl

variable [FiniteDimensional K V] [Fintype K] [DecidableEq K]

end SumForms
section PairSign
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
variable [Fintype K] [DecidableEq K]
end PairSign
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module LinearMap
section RadicalCount
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
 theorem symFormQuotient_nondegenerate_iff (U : Submodule K V) (C : SymForm K (V ⧸ U)) :
    (C.val.compl₁₂ U.mkQ U.mkQ).ker = U ↔ C.val.Nondegenerate := by
  constructor
  · intro h
    apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
    apply bot_unique
    intro x hx
    obtain ⟨y, rfl⟩ := U.mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    rw [← h]
    apply LinearMap.mem_ker.mpr
    ext z
    exact congrArg (fun f => f (U.mkQ z)) hx
  · intro h
    rw [pullback_ker C.val h U.mkQ U.mkQ_surjective, Submodule.ker_mkQ]

 theorem discriminantSign_pullback_nondegenerate (U : Submodule K V)
    (C : SymForm K (V ⧸ U)) (hC : C.val.Nondegenerate) :
    discriminantSign (C.val.compl₁₂ U.mkQ U.mkQ)
      (pullback_isSymm C.val C.property U.mkQ) = discriminantSign C.val C.property := by
  rw [discriminantSign_pullback C.val C.property hC U.mkQ U.mkQ_surjective
    (Module.finBasis K (V ⧸ U)),
    discriminantSign_nondegenerate C.val C.property hC (Module.finBasis K (V ⧸ U))]

noncomputable def signedRadicalFiberEquiv (U : Submodule K V) (ξ : ℤ) :
    {B : SymForm K V // B.val.ker = U ∧ discriminantSign B.val B.property = ξ} ≃
      {C : SymForm K (V ⧸ U) // C.val.Nondegenerate ∧
        discriminantSign C.val C.property = ξ} := by
  let e : {B : SymForm K V // B.val.ker = U ∧ discriminantSign B.val B.property = ξ} ≃
      {B : {B : SymForm K V // U ≤ B.val.ker} //
        B.val.val.ker = U ∧ discriminantSign B.val.val B.val.property = ξ} :=
    { toFun := fun B => ⟨⟨B.val, le_of_eq B.property.1.symm⟩, B.property⟩
      invFun := fun B => ⟨B.val.val, B.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e.trans ((formRadicalEquiv U).subtypeEquiv ?_)
  intro B
  let C := formRadicalEquiv U B
  have hback : C.val.compl₁₂ U.mkQ U.mkQ = B.val.val := rfl
  have hn : B.val.val.ker = U ↔ C.val.Nondegenerate := by
    rw [← hback]; exact symFormQuotient_nondegenerate_iff U C
  constructor
  · rintro ⟨hB,hξ⟩
    have hC := hn.mp hB
    refine ⟨hC, ?_⟩
    have hs := discriminantSign_pullback_nondegenerate U C hC
    change discriminantSign B.val.val B.val.property = discriminantSign C.val C.property at hs
    exact hs.symm.trans hξ
  · rintro ⟨hC,hξ⟩
    refine ⟨hn.mpr hC, ?_⟩
    have hs := discriminantSign_pullback_nondegenerate U C hC
    change discriminantSign B.val.val B.val.property = discriminantSign C.val C.property at hs
    exact hs.trans hξ

noncomputable def nonsingularSignedMatrixEquiv (ξ : ℤ) :
    {C : SymForm K V // C.val.Nondegenerate ∧ discriminantSign C.val C.property = ξ} ≃
      {M : SymMatrix K (finrank K V) // quadraticChar K M.val.det = ξ ∧ M.val.det ≠ 0} := by
  refine (symFormMatrix K V).subtypeEquiv ?_
  intro C
  have hn : C.val.Nondegenerate ↔ (C.val.toMatrix (Module.finBasis K V)).det ≠ 0 :=
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis K V)
  constructor
  · rintro ⟨hC,hξ⟩
    refine ⟨?_, hn.mp hC⟩
    change quadraticChar K (C.val.toMatrix (Module.finBasis K V)).det = ξ
    rw [← discriminantSign_nondegenerate C.val C.property hC (Module.finBasis K V)]
    exact hξ
  · rintro ⟨hξ,hC⟩
    refine ⟨hn.mpr hC, ?_⟩
    rw [discriminantSign_nondegenerate C.val C.property (hn.mpr hC) (Module.finBasis K V)]
    exact hξ

 theorem nonsingularSignedForm_card {r : ℕ} (hV : finrank K V = r)
    {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    Nat.card {C : SymForm K V // C.val.Nondegenerate ∧ discriminantSign C.val C.property = ξ} =
      Nat.card {M : SymMatrix K r // quadraticChar K M.val.det = ξ} := by
  rw [Nat.card_congr (nonsingularSignedMatrixEquiv (K := K) (V := V) ξ), hV]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro M
  simp only [Equiv.refl_apply, and_iff_left_iff_imp]
  intro h
  apply mt quadraticChar_eq_zero_iff.mpr
  rw [h]
  rcases hξ with rfl | rfl <;> norm_num

 theorem signedRadicalFiber_card (U : Submodule K V) {r : ℕ}
    (hU : finrank K (V ⧸ U) = r) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    Nat.card {B : SymForm K V // B.val.ker = U ∧ discriminantSign B.val B.property = ξ} =
      Nat.card {M : SymMatrix K r // quadraticChar K M.val.det = ξ} := by
  rw [Nat.card_congr (signedRadicalFiberEquiv U ξ)]
  exact nonsingularSignedForm_card hU hξ

end RadicalCount
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open Module LinearMap
open scoped BigOperators
section RankCard
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [DecidableEq K]

noncomputable def signedNullityFiberEquiv (k : ℕ) (ξ : ℤ) :
    {B : SymForm K V // finrank K B.val.ker = k ∧ discriminantSign B.val B.property = ξ} ≃
      Σ U : DimSubspace K V k,
        {B : SymForm K V // B.val.ker = U.val ∧ discriminantSign B.val B.property = ξ} where
  toFun B := ⟨⟨B.val.val.ker, B.property.1⟩, ⟨B.val, rfl, B.property.2⟩⟩
  invFun UB := ⟨UB.2.val, by rw [UB.2.property.1]; exact UB.1.property, UB.2.property.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨U,hU⟩,⟨B,hB,hξ⟩⟩
    dsimp only
    change B.val.ker = U at hB
    subst U
    rfl

 theorem signedNullityForm_card (k : ℕ) (_hk : k ≤ finrank K V)
    {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    Nat.card {B : SymForm K V // finrank K B.val.ker = k ∧ discriminantSign B.val B.property = ξ} =
      Nat.card (DimSubspace K V k) *
        Nat.card {M : SymMatrix K (finrank K V - k) // quadraticChar K M.val.det = ξ} := by
  classical
  let : Finite V := Module.finite_of_finite K
  let : Fintype (DimSubspace K V k) := Fintype.ofFinite _
  rw [Nat.card_congr (signedNullityFiberEquiv k ξ), Nat.card_sigma]
  have hf (U : DimSubspace K V k) :
      Nat.card {B : SymForm K V // B.val.ker = U.val ∧ discriminantSign B.val B.property = ξ} =
        Nat.card {M : SymMatrix K (finrank K V - k) // quadraticChar K M.val.det = ξ} := by
    apply signedRadicalFiber_card U.val _ hξ
    have := U.val.finrank_quotient_add_finrank
    rw [U.property] at this
    omega
  simp only [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_id]

end RankCard
section LayerCard
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def matrixFormEquiv (D : ℕ) : SymMatrix K D ≃ SymForm K (Fin D → K) :=
  Equiv.subtypeEquiv Matrix.toBilin'.toEquiv
    (fun _M => Matrix.isSymm_toBilin'_iff_isSymm.symm)

 theorem signedLayer_card_exact (D r : ℕ) (hrD : r ≤ D) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    (signedLayer K D r ξ).card =
      Nat.card (DimSubspace K (Fin D → K) (D-r)) *
        Nat.card {M : SymMatrix K r // quadraticChar K M.val.det = ξ} := by
  classical
  have e : {M : SymMatrix K D // M.val.rank = r ∧ matrixSign K D M = ξ} ≃
      {B : SymForm K (Fin D → K) // finrank K B.val.ker = D-r ∧
        discriminantSign B.val B.property = ξ} := by
    apply (matrixFormEquiv D).subtypeEquiv
    intro M
    change (M.val.rank = r ∧ matrixSign K D M = ξ) ↔
      (finrank K M.val.toBilin'.ker = D-r ∧ matrixSign K D M = ξ)
    have h := M.val.toBilin'.ker.finrank_quotient_add_finrank
    rw [matrix_radical_quotient_rank] at h
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    omega
  calc
    _ = Nat.card {M : SymMatrix K D // M.val.rank = r ∧ matrixSign K D M = ξ} := by
      simp only [signedLayer, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = _ := by
      rw [Nat.card_congr e, signedNullityForm_card (D-r) (by simp) hξ]
      have hd : finrank K (Fin D → K) = D := by simp
      rw [hd, Nat.sub_sub_self hrD]

 theorem symmetricSignProb_card (r : ℕ) (ξ : ℤ) :
    symmetricSignProb (K := K) r ξ =
      (Nat.card {M : SymMatrix K r // quadraticChar K M.val.det = ξ} : ℝ) /
        (Fintype.card K : ℝ)^((r+1).choose 2) := by
  unfold symmetricSignProb characterSignIndicator
  rw [uniformMean_indicator, ← Nat.card_eq_fintype_card (α := SymMatrix K r), symMatrix_card]
  simp only [Nat.card_eq_fintype_card, Nat.cast_pow]

 theorem layerMass_exact (D r : ℕ) (hrD : r ≤ D) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    layerMass K D r ξ =
      (Nat.card (DimSubspace K (Fin D → K) (D-r)) : ℝ) *
        (Fintype.card K : ℝ)^((r+1).choose 2) * symmetricSignProb (K := K) r ξ /
        (Fintype.card K : ℝ)^((D+1).choose 2) := by
  unfold layerMass
  rw [signedLayer_card_exact D r hrD hξ, ← Nat.card_eq_fintype_card, symMatrix_card,
    symmetricSignProb_card]
  push_cast
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end LayerCard
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped BigOperators
section Binary
variable {K : Type*} [Field K] [Fintype K]
end Binary
section Norms
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

variable [Fintype K]
end Norms
section Equivalences
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

def scalarBilin (a : K) : LinearMap.BilinForm K K := a • LinearMap.mul K K
@[simp] theorem scalarBilin_apply (a x y : K) : scalarBilin a x y = a*x*y := by
  simp only [scalarBilin, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
  ring

variable [FiniteDimensional K E] [FiniteDimensional K F] [Fintype K] [DecidableEq K]
end Equivalences
section Classification
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
  [Fintype K] [DecidableEq K]
end Classification
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section LinearMean
variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [Fintype U] [Fintype W]
theorem uniformMean_surjective_linear (f : U →ₗ[K] W) (hf : Function.Surjective f)
    (g : W → ℝ) : uniformMean (g ∘ f) = uniformMean g := by
  classical
  have hcard (y : W) : Fintype.card {x : U // f x = y} = Fintype.card f.ker := by
    simpa [Fintype.card_subtype, LinearMap.mem_ker] using
      AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have hc : Fintype.card U = Fintype.card W * Fintype.card f.ker := by
    simpa only [Nat.card_eq_fintype_card] using surjective_linear_card f hf
  unfold uniformMean
  simp only [Function.comp_def]
  rw [←Fintype.sum_fiberwise f (fun x => g (f x))]
  have hs (y : W) : (∑ x : {x : U // f x=y}, g (f x.val)) =
      (Fintype.card f.ker : ℝ)*g y := by
    have he (x : {x : U // f x=y}) : g (f x.val)=g y := congrArg g x.property
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
  simp only [hs]
  rw [←Finset.mul_sum, hc, Nat.cast_mul]
  have hk : (Fintype.card f.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
end LinearMean
section Forms
variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
noncomputable instance symForm_fintype : Fintype (SymForm K V) := Fintype.ofFinite _

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
end Forms
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open Module LinearMap
section Projections
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]
end Projections
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped Matrix
section MatrixProjection
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

def CenterProjection (Q : Matrix n n K) :=
  {A : Matrix n n K // A.IsSymm ∧ A*Q*A=A}
end MatrixProjection
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped Matrix
section Range
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

variable [Fintype K] [DecidableEq K]
end Range
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped Matrix
section FormSum
variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
end FormSum
section Complement
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
end Complement
section Signs
variable {K n : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype n] [DecidableEq n]
end Signs
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section Split
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def dualKerEquiv (φ : V →ₗ[K] K) (x : V) (hx : φ x=1) : (φ.ker × K) ≃ₗ[K] V where
  toFun p := p.1.val+p.2 • x
  invFun y := (⟨y-φ y • x, by simp [LinearMap.mem_ker,hx]⟩,φ y)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add,map_smul,smul_eq_mul,hx,mul_one,
        show φ p.1.val=0 from p.1.property,zero_add,add_sub_cancel_right]
    · simp [hx]
  right_inv y := by simp
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]; abel
  map_smul' a p := by simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,
    smul_add,smul_smul,smul_eq_mul,RingHom.id_apply]
@[simp] theorem dualKerEquiv_apply (φ : V →ₗ[K] K) (x : V) (hx : φ x=1)
    (p : φ.ker × K) : dualKerEquiv φ x hx p = p.1.val + p.2 • x := rfl

def rankOneForm (φ : V →ₗ[K] K) : SymForm K V :=
  ⟨(LinearMap.mul K K).compl₁₂ φ φ, by constructor; intro x y; exact mul_comm _ _⟩
@[simp] theorem rankOneForm_apply (φ : V →ₗ[K] K) (x y : V) :
    (rankOneForm φ).val x y = φ x * φ y := rfl

theorem dualKer_finrank [FiniteDimensional K V] (φ : V →ₗ[K] K) (x : V) (hx : φ x=1) :
    finrank K φ.ker+1=finrank K V := by
  have h := (dualKerEquiv φ x hx).finrank_eq
  simpa only [Module.finrank_prod,Module.finrank_self] using h
end Split
section Signs
variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def dualKerBasis (φ : V →ₗ[K] K) (x : V) (hx : φ x=1)
    {ι : Type*} (b : Basis ι K φ.ker) : Basis (ι ⊕ PUnit.{1}) K V :=
  (b.prod (Basis.singleton PUnit.{1} K)).map (dualKerEquiv φ x hx)
omit [Fintype K] [DecidableEq K] [FiniteDimensional K V] in
@[simp] theorem dualKerBasis_inl (φ : V →ₗ[K] K) (x : V) (hx : φ x=1)
    {ι : Type*} (b : Basis ι K φ.ker) (i : ι) : dualKerBasis φ x hx b (.inl i) = (b i).val := by
  simp [dualKerBasis,Basis.prod_apply]
omit [Fintype K] [DecidableEq K] [FiniteDimensional K V] in
@[simp] theorem dualKerBasis_inr (φ : V →ₗ[K] K) (x : V) (hx : φ x=1)
    {ι : Type*} (b : Basis ι K φ.ker) (i : PUnit.{1}) : dualKerBasis φ x hx b (.inr i) = x := by
  simp [dualKerBasis,Basis.prod_apply]
end Signs
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section Means
variable {A B : Type*} [Fintype A] [Fintype B]
theorem uniformMean_swap (f : A → B → ℝ) :
    uniformMean (fun a => uniformMean (f a)) =
      uniformMean (fun b => uniformMean fun a => f a b) := by
  unfold uniformMean
  simp only [←Finset.sum_div]
  rw [Finset.sum_comm]
  ring

variable [AddGroup A]
end Means
section ShiftError
variable {K U : Type*} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
end ShiftError
section Separate
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
end Separate
section Covariance
variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
end Covariance
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section Variance
variable {A I : Type*} [Fintype A] [Fintype I] [Nonempty I]
end Variance
section Restriction
variable {K V I : Type*} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I] [Nonempty I]
end Restriction
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module
section AlternatingTwo
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
abbrev AltForm := {B : LinearMap.BilinForm K V // B.IsAlt}

instance altForm_finite [Finite K] [Finite V] : Finite (AltForm (K := K) (V := V)) :=
  Finite.of_injective (fun B : AltForm (K := K) (V := V) => fun x y => B.val x y) (by
    intro B C h
    apply Subtype.ext
    ext x y
    exact congrFun (congrFun h x) y)

def altFormToMap (B : AltForm (K := K) (V := V)) : V [⋀^Fin 2]→ₗ[K] K where
  toFun v := B.val (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp
  map_update_smul' v i c x := by
    fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j <;> simp_all
    · exact B.property _
    · exact B.property _

omit [AddCommGroup V] in
private theorem update_vec_zero (x y z : V) : Function.update ![x,y] (0 : Fin 2) z = ![z,y] := by
  ext i
  fin_cases i <;> simp
omit [AddCommGroup V] in
private theorem update_vec_one (x y z : V) : Function.update ![x,y] (1 : Fin 2) z = ![x,z] := by
  ext i
  fin_cases i <;> simp

def mapToAltForm (f : V [⋀^Fin 2]→ₗ[K] K) : AltForm (K := K) (V := V) :=
  ⟨{ toFun := fun x => {
       toFun := fun y => f ![x,y]
       map_add' := fun y z => by
         simpa only [update_vec_zero, update_vec_one, smul_eq_mul, RingHom.id_apply] using f.map_update_add ![x,(0:V)] (1 : Fin 2) y z
       map_smul' := fun c y => by
         simpa only [update_vec_zero, update_vec_one, smul_eq_mul, RingHom.id_apply] using f.map_update_smul ![x,(0:V)] (1 : Fin 2) c y }
     map_add' := fun x y => by
       ext z
       change f ![x+y,z] = f ![x,z]+f ![y,z]
       simpa only [update_vec_zero, update_vec_one, smul_eq_mul, RingHom.id_apply] using f.map_update_add ![(0:V),z] (0 : Fin 2) x y
     map_smul' := fun c x => by
       ext z
       change f ![c • x,z] = c * f ![x,z]
       simpa only [update_vec_zero, update_vec_one, smul_eq_mul, RingHom.id_apply] using f.map_update_smul ![(0:V),z] (0 : Fin 2) c x },
    fun x => f.map_eq_zero_of_eq ![x,x] (by simp : (![x,x] : Fin 2 → V) 0 = ![x,x] 1) (by decide : (0 : Fin 2) ≠ 1)⟩

def altFormMapEquiv : AltForm (K := K) (V := V) ≃ (V [⋀^Fin 2]→ₗ[K] K) where
  toFun := altFormToMap
  invFun := mapToAltForm
  left_inv B := by apply Subtype.ext; ext x y; rfl
  right_inv f := by
    ext v
    change f ![v 0,v 1] = f v
    congr 1
    ext i
    fin_cases i <;> rfl

variable [FiniteDimensional K V] [Fintype K]
theorem altForm_card : Nat.card (AltForm (K := K) (V := V)) =
    Fintype.card K ^ (finrank K V).choose 2 := by
  rw [Nat.card_congr (altFormMapEquiv (K := K) (V := V)),
    Nat.card_congr (exteriorPower.alternatingMapLinearEquiv (R := K) (M := V) (N := K) (n := 2)).toEquiv]
  rw [Module.natCard_eq_pow_finrank (K := K), Subspace.dual_finrank_eq, exteriorPower.finrank_eq,
    Nat.card_eq_fintype_card]
end AlternatingTwo
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module
section OrthogonalCharts
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def canonicalOrthogonal : LinearMap.BilinForm K (V × Module.Dual K V) where
  toFun p := {
    toFun := fun q => q.2 p.1 + p.2 q.1
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  map_add' := by
    intro p q
    apply LinearMap.ext
    intro z
    change z.2 (p.1+q.1) + (p.2+q.2) z.1 =
      (z.2 p.1 + p.2 z.1) + (z.2 q.1 + q.2 z.1)
    simp
    ring
  map_smul' := by
    intro a p
    apply LinearMap.ext
    intro z
    change z.2 (a • p.1) + (a • p.2) z.1 = a * (z.2 p.1+p.2 z.1)
    simp
    ring

@[simp] theorem canonicalOrthogonal_apply (p q : V × Module.Dual K V) :
    canonicalOrthogonal p q = q.2 p.1 + p.2 q.1 := rfl

variable [FiniteDimensional K V]

end OrthogonalCharts
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module
section SplitSign
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] [Fintype K] [DecidableEq K]
end SplitSign
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open scoped BigOperators
open Module Filter

noncomputable def grassmannFactor (D k : ℕ) (q : ℝ) : ℝ :=
  ∏ i : Fin k, (1 - 1 / q^(D-i.val)) / (1 - 1 / q^(k-i.val))

theorem grassmann_single_factor (D k i : ℕ) (hik : i ≤ k) (hkD : k ≤ D)
    (q : ℝ) (hq : q ≠ 0) :
    (q^D - q^i)/(q^k-q^i) = q^(D-k) *
      ((1 - 1/q^(D-i)) / (1 - 1/q^(k-i))) := by
  have hf (n : ℕ) (hi : i ≤ n) : q^n-q^i=q^n*(1-1/q^(n-i)) := by
    rw [mul_sub, mul_one, mul_one_div, div_eq_mul_inv,
      ← pow_sub₀ q hq (Nat.sub_le n i), Nat.sub_sub_self hi]
  rw [hf D (hik.trans hkD), hf k hik, mul_div_mul_comm,
    div_eq_mul_inv (q^D), ← pow_sub₀ q hq hkD]

theorem subspace_count_normalized {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype K] [Finite V] (k : ℕ) (hk : k ≤ finrank K V) :
    (Nat.card (DimSubspace K V k) : ℝ) =
      (Fintype.card K : ℝ)^(k*(finrank K V-k)) *
        grassmannFactor (finrank K V) k (Fintype.card K) := by
  rw [subspace_count_real k hk]
  have hf (i : Fin k) := grassmann_single_factor (finrank K V) k i.val i.isLt.le hk
    (Fintype.card K : ℝ) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm (finrank K V-k) k]
  rfl

theorem inverse_power_tendsto_zero (n : ℕ) (hn : 0<n) :
    Tendsto (fun q : ℝ => 1/q^n) atTop (nhds 0) := by
  simpa only [one_div, inv_pow, zero_pow (Nat.ne_zero_of_lt hn)] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow n

theorem grassmannFactor_tendsto (D k : ℕ) (hk : k ≤ D) :
    Tendsto (grassmannFactor D k) atTop (nhds 1) := by
  unfold grassmannFactor
  have h (i : Fin k) : Tendsto (fun q : ℝ =>
      (1 - 1/q^(D-i.val))/(1-1/q^(k-i.val))) atTop (nhds 1) := by
    have hD := inverse_power_tendsto_zero (D-i.val) (by omega)
    have hk' := inverse_power_tendsto_zero (k-i.val) (by omega)
    have ha : Tendsto (fun q : ℝ => 1-1/q^(D-i.val)) atTop (nhds (1-0:ℝ)) :=
      tendsto_const_nhds.sub hD
    have hb : Tendsto (fun q : ℝ => 1-1/q^(k-i.val)) atTop (nhds (1-0:ℝ)) :=
      tendsto_const_nhds.sub hk'
    have hc : Tendsto (fun q : ℝ =>
        (1-1/q^(D-i.val))/(1-1/q^(k-i.val))) atTop (nhds ((1-0:ℝ)/(1-0))) :=
      (ha.div hb (by norm_num)).congr (fun _ => rfl)
    simpa only [sub_zero, div_self (one_ne_zero : (1:ℝ) ≠ 0)] using hc
  simpa using tendsto_finsetProd Finset.univ (fun i _ => h i)

theorem triangular_nat_add (r k : ℕ) :
    (r+k+1).choose 2 = (r+1).choose 2 + (k+1).choose 2 + r*k := by
  have h : (((r+k+1).choose 2 : ℕ) : ℚ) =
      ((r+1).choose 2 : ℚ) + ((k+1).choose 2 : ℚ) + (r:ℚ)*k := by
    simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    ring
  exact_mod_cast h

theorem layerMass_normalized {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (D r : ℕ) (hrD : r ≤ D) {ξ : ℤ} (hξ : ξ = 1 ∨ ξ = -1) :
    layerMass K D r ξ * (Fintype.card K : ℝ)^((D-r+1).choose 2) =
      grassmannFactor D (D-r) (Fintype.card K) * symmetricSignProb (K := K) r ξ := by
  rw [layerMass_exact D r hrD hξ, subspace_count_normalized _ (by simp)]
  simp only [Module.finrank_pi, Fintype.card_fin, Nat.sub_sub_self hrD]
  have he : (D+1).choose 2 = (r+1).choose 2 + (D-r+1).choose 2 + (D-r)*r := by
    simpa only [Nat.add_sub_of_le hrD, Nat.mul_comm r (D-r)] using triangular_nat_add r (D-r)
  rw [he, pow_add, pow_add]
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem primeInfinity_real_tendsto :
    Tendsto (fun q : OddPrime => (q.val : ℝ)) primeInfinity atTop :=
  tendsto_natCast_atTop_atTop.comp Filter.tendsto_comap

end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Filter Topology
open scoped BigOperators
section CountDimension
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Finite V]
end CountDimension
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped Matrix BigOperators
section PairSigns
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {D r : ℕ}
end PairSigns
section Equiv
variable {K n : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype n] [DecidableEq n]
end Equiv
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped Matrix BigOperators
section SignedProjector
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {D r : ℕ}

def SignedProjector (Q : Matrix (Fin D) (Fin D) K) (r : ℕ) (ξ : ℤ) :=
  {A : CenterProjection Q // A.val.rank=r ∧
    discriminantSign A.val.toBilin' (Matrix.isSymm_toBilin'_iff_isSymm.mpr A.property.1)=ξ}
end SignedProjector
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped Matrix BigOperators
section Isotropic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]
end Isotropic
section Triple
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {D r : ℕ}
end Triple
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped Matrix BigOperators
section Count
variable {I K V : Type*} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
end Count
section Identities
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {D r : ℕ}
end Identities
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Filter
open scoped BigOperators
section Coeff
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
end Coeff
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module
open scoped BigOperators
section Sizes
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
end Sizes
section Bounds
variable {K I : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype I] {D r : ℕ}
end Bounds
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open scoped BigOperators
section Mean
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

omit [DecidableEq I] in
theorem uniformMean_sum (f : I → A → ℝ) :
    uniformMean (fun a => ∑ i, f i a)=∑ i, uniformMean (f i) := by
  unfold uniformMean
  rw [Finset.sum_comm,Finset.sum_div]

theorem uniformMean_coordinate [Nonempty A] (i : I) (f : A → ℝ) :
    uniformMean (fun x : I → A => f (x i))=uniformMean f := by
  classical
  rw [←uniformMean_equiv (Equiv.piSplitAt i (fun _ : I => A)).symm,uniformMean_prod]
  simp only [Function.comp_def,Equiv.piSplitAt,Equiv.coe_fn_symm_mk]
  simp [uniformMean_const]

theorem uniformMean_update [Nonempty A] (i : I) (f : (I → A) → ℝ) :
    uniformMean f=uniformMean (fun x : I → A => uniformMean (fun a : A => f (Function.update x i a))) := by
  classical
  let e := Equiv.funSplitAt i A
  have he (x : A × ({j : I // j≠i} → A)) (a : A) :
      Function.update (e.symm x) i a=e.symm (a,x.2) := by
    ext j
    by_cases hj : j=i
    · subst j; simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [e,Equiv.funSplitAt,Equiv.piSplitAt,hj]
  rw [←uniformMean_equiv e.symm,uniformMean_prod]
  conv_rhs => rw [←uniformMean_equiv e.symm,uniformMean_prod]
  simp only [Function.comp_def,he]
  rw [uniformMean_const]
  exact uniformMean_swap _

theorem uniformMean_mul_right (f : A → ℝ) (c : ℝ) :
    uniformMean (fun a => f a*c)=uniformMean f*c := by
  simpa only [mul_comm] using uniformMean_mul c f

theorem uniformMean_ite_le [Nonempty A] (P : A → Prop) [DecidablePred P]
    (f : A → ℝ) (b : ℝ) (hf : ∀ a, P a → f a≤b) (hb : 0≤b) :
    uniformMean (fun a => if P a then f a else 0)≤b := by
  apply uniformMean_bound
  intro a
  split_ifs with h
  · exact hf a h
  · exact hb
end Mean
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open scoped BigOperators
open Module
section Inverting
variable {K : Type*} [Field K] [Fintype K]

noncomputable def symmetricInverse (D : ℕ) (M : SymMatrix K D) : SymMatrix K D :=
  by
  classical
  exact if M.val.det = 0 then M else ⟨M.val⁻¹, M.property.inv⟩

omit [Fintype K] in
 theorem symmetricInverse_involutive (D : ℕ) : Function.Involutive (symmetricInverse (K := K) D) := by
  classical
  intro M
  by_cases h : M.val.det = 0
  · have he : symmetricInverse D M = M := by simp only [symmetricInverse, h, ↓reduceIte]
    rw [he, he]
  · let M' : SymMatrix K D := ⟨M.val⁻¹, M.property.inv⟩
    have he : symmetricInverse D M = M' := by simp only [symmetricInverse, h, ↓reduceIte, M']
    have hn : M'.val.det ≠ 0 := (M.val.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h)).ne_zero
    have he' : symmetricInverse D M' = ⟨M'.val⁻¹, M'.property.inv⟩ := by
      simp only [symmetricInverse, hn, ↓reduceIte]
    rw [he, he']
    exact Subtype.ext (M.val.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr h))

noncomputable def symmetricInverseEquiv (D : ℕ) : SymMatrix K D ≃ SymMatrix K D :=
  (symmetricInverse_involutive D).toPerm

end Inverting
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical
open scoped Matrix BigOperators
section Center
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
end Center
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical
open scoped BigOperators
section Means
variable {A B : Type*} [Fintype A] [Fintype B]
variable [AddCommGroup A]
end Means
section Range
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {D : ℕ}
end Range
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical Filter
open scoped BigOperators
section Error
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
end Error
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical Filter
open scoped BigOperators
section Bounds
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
end Bounds
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open scoped BigOperators
open Module
section Gauss
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Fintype V]

 theorem char_conj (ψ : AddChar K ℂ) (a : K) :
    star (ψ a) = (ψ a)⁻¹ := (Complex.inv_eq_conj (ψ.norm_apply a)).symm

omit [Module K V] in
 theorem character_differencing (ψ : AddChar K ℂ) (f : V → K) :
    ‖∑ x, ψ (f x)‖ ^ 2 = ‖∑ u, ∑ z, ψ (f (z+u) - f z)‖ := by
  classical
  have h : (∑ u, ∑ z, ψ (f (z+u) - f z)) =
      (∑ x, ψ (f x)) * star (∑ x, ψ (f x)) := by
    simp only [AddChar.map_sub_eq_div, div_eq_mul_inv, ← char_conj]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have ht (z : V) : (∑ u, ψ (f (z+u))) = ∑ x, ψ (f x) :=
      Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun _ => rfl)
    simp only [ht, ← Finset.mul_sum, star_sum]
  rw [h, norm_mul, norm_star, pow_two]

omit [Fintype K] in
 theorem linear_character_sum_zero (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (f : V →ₗ[K] K) (hf : f ≠ 0) : ∑ x, ψ (f x) = 0 := by
  classical
  have hsurj : Function.Surjective f := by
    have hex : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext h)
    obtain ⟨x, hx⟩ := hex
    intro a
    refine ⟨(a / f x) • x, ?_⟩
    simp [hx]
  change ∑ x, (ψ.compAddMonoidHom f.toAddMonoidHom) x = 0
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro heq
  apply hψ
  ext a
  obtain ⟨x, rfl⟩ := hsurj a
  exact congrArg (fun χ : AddChar V ℂ => χ x) heq

omit [Fintype K] [Fintype V] in

 theorem quadratic_difference (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (l : V →ₗ[K] K) (c : K) (z u : V) :
    (B (z+u) (z+u) + l (z+u) + c) - (B z z + l z + c) =
      B u u + l u + (2 : K) * B u z := by
  simp only [map_add, LinearMap.add_apply, hB.eq z u]
  ring

 theorem quadratic_gauss_bound (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (hodd : (2 : K) ≠ 0) (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (l : V →ₗ[K] K) (c : K) :
    ‖∑ x, ψ (B x x + l x + c)‖ ^ 2 ≤
      (Fintype.card V : ℝ) * Nat.card B.ker := by
  classical
  rw [character_differencing]
  simp only [quadratic_difference B hB, AddChar.map_add_eq_mul]
  have hi (u : V) : (∑ z, ψ ((2:K) * B u z)) =
      if u ∈ B.ker then (Fintype.card V : ℂ) else 0 := by
    by_cases hu : u ∈ B.ker
    · have hz : B u = 0 := LinearMap.mem_ker.mp hu
      simp [hu, hz]
    · rw [if_neg hu]
      exact linear_character_sum_zero ψ hψ ((2:K) • B u) (by
        intro heq
        apply hu
        apply LinearMap.mem_ker.mpr
        exact (smul_eq_zero.mp heq).resolve_left hodd)
  simp only [← Finset.mul_sum, hi]
  calc
    ‖∑ u, ψ (B u u) * ψ (l u) *
        (if u ∈ B.ker then (Fintype.card V : ℂ) else 0)‖ ≤
        ∑ u, ‖ψ (B u u) * ψ (l u) *
        (if u ∈ B.ker then (Fintype.card V : ℂ) else 0)‖ := norm_sum_le _ _
    _ = (Fintype.card V : ℝ) * Nat.card B.ker := by
      simp only [norm_mul, AddChar.norm_apply, one_mul]
      simp only [apply_ite norm, Complex.norm_natCast, norm_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm]
      congr 1
      rw [Nat.card_eq_fintype_card]
      simp [Fintype.card_subtype]

 theorem normalized_quadratic_gauss_bound (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (hodd : (2 : K) ≠ 0) (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (l : V →ₗ[K] K) (c : K) :
    ‖(Fintype.card V : ℂ)⁻¹ * ∑ x, ψ (B x x + l x + c)‖ ^ 2 ≤
      1 / (Fintype.card K : ℝ) ^ finrank K B.range := by
  classical
  have h := quadratic_gauss_bound ψ hψ hodd B hB l c
  have hv : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card V : ℝ) =
      (Fintype.card K : ℝ) ^ finrank K B.range * Nat.card B.ker := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := V),
      Module.card_eq_pow_finrank (K := K) (V := B.ker)]
    push_cast
    rw [← pow_add, B.finrank_range_add_finrank_ker]
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  calc
    (Fintype.card V : ℝ)⁻¹ ^ 2 * ‖∑ x, ψ (B x x + l x + c)‖ ^ 2 ≤
      (Fintype.card V : ℝ)⁻¹ ^ 2 *
        ((Fintype.card V : ℝ) * Nat.card B.ker) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 1 / (Fintype.card K : ℝ) ^ finrank K B.range := by
      have hp := pow_pos hk (finrank K B.range)
      field_simp
      nlinarith [hc]

end Gauss
section Fourier
variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι] [DecidableEq K]

noncomputable def coordinatePairing (v : ι → K) : (ι → K) →ₗ[K] K where
  toFun t := t ⬝ᵥ v
  map_add' := fun _ _ => add_dotProduct _ _ _
  map_smul' := fun _ _ => smul_dotProduct _ _ _

 theorem coordinate_character_sum (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (v : ι → K) :
    ∑ t : ι → K, ψ (t ⬝ᵥ v) = if v = 0 then (Fintype.card (ι → K) : ℂ) else 0 := by
  classical
  split_ifs with hv
  · simp [hv]
  · apply linear_character_sum_zero ψ hψ (coordinatePairing v)
    intro h
    apply hv
    apply dotProduct_eq_zero_iff.mp
    intro t
    simpa [coordinatePairing, dotProduct_comm] using
      congrArg (fun f : (ι → K) →ₗ[K] K => f t) h

noncomputable def finiteFourier (ψ : AddChar K ℂ) (μ : (ι → K) → ℝ)
    (t : ι → K) : ℂ := ∑ x, (μ x : ℂ) * ψ (t ⬝ᵥ x)

 theorem finite_parseval (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (μ : (ι → K) → ℝ) :
    ∑ t, ‖finiteFourier ψ μ t‖ ^ 2 =
      (Fintype.card (ι → K) : ℝ) * ∑ x, (μ x)^2 := by
  classical
  apply Complex.ofReal_injective
  have hn (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
  have hs (x : ℝ) : star (x : ℂ) = x := by simp
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, hn, finiteFourier,
    star_sum, star_mul, hs,
    char_conj, Finset.sum_mul, Finset.mul_sum]
  have he (x y : ι → K) :
      (∑ t, (μ x : ℂ) * ψ (t ⬝ᵥ x) * ((ψ (t ⬝ᵥ y))⁻¹ * μ y)) =
      (μ x : ℂ) * μ y * (if x = y then (Fintype.card (ι → K) : ℂ) else 0) := by
    calc
      _ = (μ x : ℂ) * μ y * ∑ t, ψ (t ⬝ᵥ (x-y)) := by
        simp only [dotProduct_sub, AddChar.map_sub_eq_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [coordinate_character_sum ψ hψ]; simp only [sub_eq_zero]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  simp only [he]
  simp [Finset.sum_ite_eq', pow_two, mul_comm, mul_assoc]

 theorem finiteFourier_sub_uniform (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (μ : (ι → K) → ℝ) (hμ : ∑ x, μ x = 1) (t : ι → K) :
    finiteFourier ψ (fun x => μ x - (Fintype.card (ι → K) : ℝ)⁻¹) t =
      if t = 0 then 0 else finiteFourier ψ μ t := by
  classical
  have hc : (Fintype.card (ι → K) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [finiteFourier, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hs : ∑ x : ι → K, ψ (t ⬝ᵥ x) =
      if t = 0 then (Fintype.card (ι → K) : ℂ) else 0 := by
    simpa only [dotProduct_comm] using coordinate_character_sum ψ hψ t
  rw [hs]
  split_ifs with ht
  · simp [ht, ← Complex.ofReal_sum, hμ]
  · simp

 theorem finite_fourier_l1_bound (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (μ : (ι → K) → ℝ) (hμ : ∑ x, μ x = 1) :
    (∑ x, |μ x - (Fintype.card (ι → K) : ℝ)⁻¹|)^2 ≤
      ∑ t, if t = 0 then 0 else ‖finiteFourier ψ μ t‖^2 := by
  classical
  have hp := finite_parseval ψ hψ (fun x => μ x - (Fintype.card (ι → K) : ℝ)⁻¹)
  simp only [finiteFourier_sub_uniform ψ hψ μ hμ] at hp
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι → K => (1:ℝ))
    (fun x => |μ x - (Fintype.card (ι → K) : ℝ)⁻¹|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sq_abs] at hs
  rw [← hp] at hs
  simpa only [apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)] using hs

 theorem finite_fourier_l1_of_uniform_bound (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (μ : (ι → K) → ℝ) (hμ : ∑ x, μ x = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hf : ∀ t ≠ 0, ‖finiteFourier ψ μ t‖ ^ 2 ≤ ε) :
    (∑ x, |μ x - (Fintype.card (ι → K) : ℝ)⁻¹|)^2 ≤
      (Fintype.card (ι → K) : ℝ) * ε := by
  classical
  refine (finite_fourier_l1_bound ψ hψ μ hμ).trans ?_
  calc
    _ ≤ ∑ _t : ι → K, ε := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs with ht
      · exact hε
      · exact hf t ht
    _ = _ := by simp

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

noncomputable def uniformLaw (f : Ω → ι → K) (x : ι → K) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ v, if f v = x then 1 else 0

omit [Field K] in
 theorem uniformLaw_sum (f : Ω → ι → K) : ∑ x, uniformLaw f x = 1 := by
  classical
  simp only [uniformLaw, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

omit [Field K] [Nonempty Ω] in
 theorem uniformLaw_average (f : Ω → ι → K) (g : (ι → K) → ℝ) :
    ∑ x, uniformLaw f x * g x = (Fintype.card Ω : ℝ)⁻¹ * ∑ v, g (f v) := by
  classical
  simp only [uniformLaw, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp

omit [Nonempty Ω] in
 theorem finiteFourier_uniformLaw (ψ : AddChar K ℂ) (f : Ω → ι → K) (t : ι → K) :
    finiteFourier ψ (uniformLaw f) t =
      (Fintype.card Ω : ℂ)⁻¹ * ∑ v, ψ (t ⬝ᵥ f v) := by
  classical
  simp only [finiteFourier, uniformLaw, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul]
  simp

variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]

noncomputable def quadraticMap (B : ι → LinearMap.BilinForm K V)
    (l : ι → V →ₗ[K] K) (c : ι → K) (v : V) (i : ι) : K :=
  B i v v + l i v + c i

omit [Fintype K] [DecidableEq ι] [DecidableEq K] [Fintype V] in
 theorem quadraticMap_frequency (B : ι → LinearMap.BilinForm K V)
    (l : ι → V →ₗ[K] K) (c t : ι → K) (v : V) :
    t ⬝ᵥ quadraticMap B l c v =
      (∑ i, t i • B i) v v + (∑ i, t i • l i) v + ∑ i, t i * c i := by
  simp [dotProduct, quadraticMap, Finset.sum_add_distrib, mul_add]

 theorem quadraticMap_fourier_bound (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (hodd : (2:K) ≠ 0) (B : ι → LinearMap.BilinForm K V)
    (hB : ∀ i, (B i).IsSymm) (l : ι → V →ₗ[K] K) (c t : ι → K) :
    ‖finiteFourier ψ (uniformLaw (quadraticMap B l c)) t‖^2 ≤
      1 / (Fintype.card K : ℝ) ^ finrank K (∑ i, t i • B i).range := by
  rw [finiteFourier_uniformLaw]
  simp only [quadraticMap_frequency]
  apply normalized_quadratic_gauss_bound ψ hψ hodd
  constructor
  intro x y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hB i).eq]

 theorem quadraticMap_joint_l1_bound (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    (hodd : (2:K) ≠ 0) (B : ι → LinearMap.BilinForm K V)
    (hB : ∀ i, (B i).IsSymm) (l : ι → V →ₗ[K] K) (c : ι → K)
    (hrank : ∀ t : ι → K, t ≠ 0 →
      Fintype.card ι + 1 ≤ finrank K (∑ i, t i • B i).range) :
    (∑ x, |uniformLaw (quadraticMap B l c) x -
      (Fintype.card (ι → K) : ℝ)⁻¹|)^2 ≤ 1 / (Fintype.card K : ℝ) := by
  have hq : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hf (t : ι → K) (ht : t ≠ 0) :
      ‖finiteFourier ψ (uniformLaw (quadraticMap B l c)) t‖^2 ≤
        1 / (Fintype.card K : ℝ)^(Fintype.card ι+1) := by
    refine (quadraticMap_fourier_bound ψ hψ hodd B hB l c t).trans ?_
    exact one_div_le_one_div_of_le (pow_pos (by linarith) _)
      (pow_le_pow_right₀ hq (hrank t ht))
  have hh := finite_fourier_l1_of_uniform_bound ψ hψ _
    (uniformLaw_sum (quadraticMap B l c)) _ (by positivity) hf
  convert hh using 1
  rw [Fintype.card_fun, Nat.cast_pow, pow_succ]
  have hq0 : (Fintype.card K : ℝ) ≠ 0 := by linarith
  field_simp

end Fourier
end SidorenkoCounterexample

namespace SidorenkoCounterexample
open scoped BigOperators
open Module
section SignMoments
variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι]

noncomputable def characterProduct (x : ι → K) : ℝ := ∏ i, (quadraticChar K (x i) : ℝ)

omit [DecidableEq ι] in
 theorem characterProduct_abs_le (x : ι → K) : |characterProduct x| ≤ 1 := by
  rw [characterProduct, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => by
    have h := quadraticChar_dichotomy (F := K) (a := x i)
    by_cases hx : x i = 0
    · simp [hx]
    · rcases h hx with h | h <;> simp [h])

 theorem characterProduct_sum [Nonempty ι] (hodd : ringChar K ≠ 2) :
    ∑ x : ι → K, characterProduct x = 0 := by
  rw [show (∑ x : ι → K, characterProduct x) =
    ∏ _i : ι, ∑ a : K, (quadraticChar K a : ℝ) from (Fintype.prod_sum (fun (_i : ι) (a : K) => (quadraticChar K a : ℝ))).symm]
  have hz : ∑ a : K, (quadraticChar K a : ℝ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hodd
  rw [hz]
  simp

omit [Field K] [DecidableEq K] in
 theorem bounded_test_l1 (μ ν : (ι → K) → ℝ) (g : (ι → K) → ℝ)
    (hg : ∀ x, |g x| ≤ 1) :
    |(∑ x, μ x * g x) - ∑ x, ν x * g x| ≤ ∑ x, |μ x-ν x| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro x _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg x)

variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]

 theorem quadraticMap_character_moment [Nonempty ι]
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) (hodd : (2:K) ≠ 0)
    (B : ι → LinearMap.BilinForm K V) (hB : ∀ i, (B i).IsSymm)
    (l : ι → V →ₗ[K] K) (c : ι → K)
    (hrank : ∀ t : ι → K, t ≠ 0 →
      Fintype.card ι + 1 ≤ finrank K (∑ i, t i • B i).range) :
    ((Fintype.card V : ℝ)⁻¹ * ∑ v, characterProduct (quadraticMap B l c v))^2 ≤
      1 / (Fintype.card K : ℝ) := by
  have hc : ringChar K ≠ 2 := by
    intro h
    apply hodd
    simpa using (ringChar.spec K 2).mpr (by rw [h])
  have hz : ∑ x : ι → K, (Fintype.card (ι → K) : ℝ)⁻¹ * characterProduct x = 0 := by
    rw [← Finset.mul_sum, characterProduct_sum hc, mul_zero]
  have hb := bounded_test_l1 (uniformLaw (quadraticMap B l c))
    (fun _ => (Fintype.card (ι → K) : ℝ)⁻¹) characterProduct characterProduct_abs_le
  rw [uniformLaw_average, hz, sub_zero] at hb
  have hf := quadraticMap_joint_l1_bound ψ hψ hodd B hB l c hrank
  have hh := ((sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).mpr hb).trans hf
  simpa only [sq_abs] using hh

end SignMoments
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module LinearMap
open scoped Matrix BigOperators
section Mom
variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : ℕ}

omit [Fintype K] [DecidableEq K] in
theorem matrix_form_rank (M : Matrix (Fin N) (Fin N) K) :
    finrank K M.toBilin'.range=M.rank := by
  rw [←matrix_radical_quotient_rank]
  exact M.toBilin'.quotKerEquivRange.finrank_eq.symm

omit [Fintype K] [DecidableEq K] in
theorem schur_polynomial (M : SymMatrix K N) (z w : Fin N → K) (a : K) :
    a-(z-w) ⬝ᵥ M.val⁻¹.mulVec (z-w) =
      (-M.val⁻¹.toBilin') z z + (2 • (M.val⁻¹.toBilin' w)) z +
        (a-M.val⁻¹.toBilin' w w) := by
  have hs := Matrix.isSymm_toBilin'_iff_isSymm.mpr M.property.inv
  have he : (z-w) ⬝ᵥ M.val⁻¹.mulVec (z-w) = M.val⁻¹.toBilin' (z-w) (z-w) := by
    rw [matrix_bilin_eval,M.property.inv,dotProduct_comm]
  rw [he]
  simp only [map_sub,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply]
  rw [hs.eq z w]
  ring

omit [Fintype K] [DecidableEq K] [DecidableEq ι] [Nonempty ι] in
theorem inverse_form_span_rank (M : ι → SymMatrix K N) (t : ι → K) :
    finrank K (∑ i, t i • (-((M i).val⁻¹.toBilin'))).range =
      (∑ i, t i • (M i).val⁻¹).rank := by
  have he : (∑ i, t i • (-((M i).val⁻¹.toBilin'))) =
      (-(∑ i, t i • (M i).val⁻¹)).toBilin' := by
    simp only [map_neg,map_sum,map_smul]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp
  rw [he,matrix_form_rank,matrix_rank_neg]

theorem schur_sign_moment (hodd : ringChar K≠2)
    (M : ι → SymMatrix K N) (hM : ∀ i, (M i).val.det≠0)
    (w : ι → Fin N → K) (a : ι → K)
    (hrank : ∀ t : ι → K, t≠0 →
      Fintype.card ι+1≤(∑ i, t i • (M i).val⁻¹).rank) :
    (uniformMean (fun z : Fin N → K =>
      ∏ i, (quadraticChar K (symmetricBorder (M i) (z-w i) (a i)).val.det : ℝ)))^2 ≤
      1/(Fintype.card K : ℝ) := by
  obtain ⟨ψ,hψ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : K))).mpr one_ne_zero
  have hp : ψ≠0 := by intro h; apply hψ; simp [h]
  have htwo : (2 : K)≠0 := by
    exact Ring.two_ne_zero hodd
  let B : ι → LinearMap.BilinForm K (Fin N → K) := fun i => -(M i).val⁻¹.toBilin'
  let l : ι → (Fin N → K) →ₗ[K] K := fun i => 2 • ((M i).val⁻¹.toBilin' (w i))
  let c : ι → K := fun i => a i-(M i).val⁻¹.toBilin' (w i) (w i)
  have hB : ∀ i, (B i).IsSymm := fun i =>
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (M i).property.inv).neg
  have hb := quadraticMap_character_moment ψ hp htwo B hB l c (fun t ht => by
    rw [inverse_form_span_rank M t]; exact hrank t ht)
  have hb' : (uniformMean (fun z => characterProduct (quadraticMap B l c z)))^2 ≤
      1/(Fintype.card K : ℝ) := by
    simpa only [uniformMean,div_eq_mul_inv,mul_comm] using hb
  have he (z : Fin N → K) : (∏ i, (quadraticChar K
      (symmetricBorder (M i) (z-w i) (a i)).val.det : ℝ)) =
      characterProduct (fun i => (M i).val.det) * characterProduct (quadraticMap B l c z) := by
    unfold characterProduct
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [symmetricBorder_det _ _ _ (hM i),map_mul,Int.cast_mul,schur_polynomial]
    rfl
  simp_rw [he]
  rw [uniformMean_mul,mul_pow]
  have hc := characterProduct_abs_le (fun i => (M i).val.det)
  have hc2 : characterProduct (fun i => (M i).val.det)^2≤1 := by
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hc
  exact (mul_le_of_le_one_left (sq_nonneg _) hc2).trans hb'
end Mom
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical
open scoped Matrix BigOperators
section Span
variable {K I : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] {N : ℕ}

omit [Fintype K] [DecidableEq K] [DecidableEq I] in
theorem matrix_combination_form_rank (t : I → K) (Q : I → SymMatrix K N) :
    finrank K (weightedCombination t (fun i => matrixFormEquiv N (Q i))).val.range =
      (∑ i, t i • (Q i).val).rank := by
  have he : (weightedCombination t (fun i => matrixFormEquiv N (Q i))).val =
      (∑ i, t i • (Q i).val).toBilin' := by
    simp only [weightedCombination, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
    change (symmetricFormSubmodule (K := K) (V := Fin N → K)).subtype
      (∑ i, t i • matrixFormEquiv N (Q i)) = _
    calc
      _ = ∑ i, (symmetricFormSubmodule (K := K) (V := Fin N → K)).subtype
          (t i • matrixFormEquiv N (Q i)) := map_sum _ _ _
      _ = _ := by
        simp only [map_sum,map_smul]
        apply Finset.sum_congr rfl
        intro i _
        exact map_smul (symmetricFormSubmodule (K := K) (V := Fin N → K)).subtype (t i) (matrixFormEquiv N (Q i))
  rw [he,matrix_form_rank]

theorem matrix_low_rank_span_bound (s : ℕ) (hs : s ≤ N) :
    uniformMean (fun Q : I → SymMatrix K N => if ∃ t : I → K, t≠0 ∧
      (∑ i, t i • (Q i).val).rank ≤ s then 1 else 0)  ≤ 
      (Fintype.card K : ℝ)^(Fintype.card I) *
        (2^(N-s)/(Fintype.card K : ℝ)^((N-s+1).choose 2)) := by
  classical
  let e : (I → SymMatrix K N) ≃ (I → SymForm K (Fin N → K)) :=
    Equiv.piCongrRight (fun _ => matrixFormEquiv N)
  have hp (Q : I → SymMatrix K N) : (∃ t : I → K, t≠0 ∧
      (∑ i, t i • (Q i).val).rank ≤ s) ↔
      ∃ t : I → K, t≠0 ∧ finrank K (weightedCombination t (e Q)).val.range ≤ s := by
    apply exists_congr
    intro t
    rw [show finrank K (weightedCombination t (e Q)).val.range =
      (∑ i, t i • (Q i).val).rank from matrix_combination_form_rank t Q]
  simp_rw [hp]
  rw [←Function.comp_def (fun Q : I → SymForm K (Fin N → K) => if ∃ t : I → K, t≠0 ∧
    finrank K (weightedCombination t Q).val.range ≤ s then (1 : ℝ) else 0) e,
    uniformMean_equiv e,uniformMean_indicator]
  simpa only [Nat.card_eq_fintype_card,Module.finrank_fin_fun] using
    (symmetric_low_rank_span_bound (K := K) (V := Fin N → K) (ι := I) s (by simpa using hs))

noncomputable def goodMinors (M : I → SymMatrix K N) : Prop :=
  (∀ i, (M i).val.det≠0) ∧ ∀ t : I → K, t≠0 →
    Fintype.card I+1 ≤ (∑ i, t i • (M i).val⁻¹).rank

noncomputable def minorBadBound (N s : ℕ) (q : ℝ) : ℝ :=
  (s : ℝ)*N/q + q^s*(2^(N-s)/q^((N-s+1).choose 2))

theorem badMinors_bound (hN : Fintype.card I ≤ N) :
    uniformMean (fun M : I → SymMatrix K N => if goodMinors M then 0 else 1)  ≤ 
      minorBadBound N (Fintype.card I) (Fintype.card K) := by
  classical
  let P (Q : I → SymMatrix K N) : Prop := ∃ t : I → K, t≠0 ∧
    (∑ i, t i • (Q i).val).rank ≤ Fintype.card I
  let e : (I → SymMatrix K N) ≃ (I → SymMatrix K N) :=
    Equiv.piCongrRight (fun _ => symmetricInverseEquiv N)
  have he (M : I → SymMatrix K N) (hM : ∀ i, (M i).val.det≠0) (i : I) :
      (e M i).val=(M i).val⁻¹ := by simp [e,symmetricInverseEquiv,symmetricInverse,hM i]
  have hp (M : I → SymMatrix K N) :
      (if goodMinors M then (0 : ℝ) else 1)  ≤ 
        (∑ i, if (M i).val.det=0 then 1 else 0)+(if P (e M) then 1 else 0) := by
    by_cases hg : goodMinors M
    · simp only [if_pos hg]; positivity
    · simp only [if_neg hg]
      by_cases hM : ∀ i, (M i).val.det≠0
      · have hr : P (e M) := by
          simp only [goodMinors,not_and,not_forall] at hg
          obtain ⟨t,ht⟩ := hg hM
          obtain ⟨htt1,htt2⟩ := ht
          refine ⟨t,htt1,?_⟩
          simp only [he M hM]
          omega
        simp only [if_pos hr]
        have : (0 : ℝ) ≤ ∑ i, if (M i).val.det=0 then (1 : ℝ) else 0 := by positivity
        linarith
      · push Not at hM
        obtain ⟨i,hi⟩ := hM
        have hb : (1 : ℝ) ≤ ∑ j, if (M j).val.det=0 then (1 : ℝ) else 0 := by
          simpa only [hi,ite_true] using Finset.single_le_sum
            (fun j (_ : j ∈ Finset.univ) => by positivity : ∀ j ∈ Finset.univ, 0 ≤ (if (M j).val.det=0 then (1 : ℝ) else 0))
            (Finset.mem_univ i)
        exact hb.trans (le_add_of_nonneg_right (by positivity))
  apply (uniformMean_mono hp).trans
  rw [uniformMean_add,uniformMean_sum]
  have hs (i : I) : uniformMean (fun M : I → SymMatrix K N => if (M i).val.det=0 then (1 : ℝ) else 0)  ≤ 
      (N : ℝ)/(Fintype.card K : ℝ) := by
    rw [uniformMean_coordinate i (fun A : SymMatrix K N => if A.val.det = 0 then (1 : ℝ) else 0)]
    exact symmetricSingularProb_bound (K := K) N
  have hb : uniformMean (fun M => if P (e M) then (1 : ℝ) else 0)  ≤ 
      (Fintype.card K : ℝ)^(Fintype.card I) *
        (2^(N-Fintype.card I)/(Fintype.card K : ℝ)^((N-Fintype.card I+1).choose 2)) := by
    rw [←Function.comp_def (fun M => if P M then (1 : ℝ) else 0) e,uniformMean_equiv]
    exact matrix_low_rank_span_bound (Fintype.card I) hN
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hs i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  unfold minorBadBound
  rw [←mul_div_assoc] at hsum
  exact add_le_add hsum hb
end Span
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical
open scoped BigOperators
section Star
variable {K I J W : Type*} [Field K] [AddCommGroup W] [Module K W]

def starDifference (v : I) (k : J → I) : (I → W) →ₗ[K] (J → W) where
  toFun X j := X v-X (k j)
  map_add' X Y := by ext j; simp only [Pi.add_apply]; abel
  map_smul' c X := by ext j; simp only [Pi.smul_apply,RingHom.id_apply,smul_sub]

theorem starDifference_surjective (v : I) (k : J → I) (hk : Function.Injective k)
    (hv : ∀ j, k j≠v) : Function.Surjective (starDifference (K := K) (W := W) v k) := by
  intro M
  refine ⟨Function.extend k (fun j => -M j) (fun _ => 0),?_⟩
  ext j
  change Function.extend k (fun j => -M j) (fun _ => (0 : W)) v-
    Function.extend k (fun j => -M j) (fun _ => (0 : W)) (k j)=M j
  rw [hk.extend_apply,Function.extend_apply' _ _ v (by simpa using hv)]
  simp

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
include K in
theorem uniformMean_starDifference (v : I) (k : J → I) (hk : Function.Injective k)
    (hv : ∀ j, k j≠v) (f : (J → W) → ℝ) :
    uniformMean (fun X : I → W => f (fun j => X v-X (k j)))=uniformMean f :=
  uniformMean_surjective_linear (starDifference (K := K) v k)
    (starDifference_surjective v k hk hv) f
end Star
section Border
variable {K I : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

omit [Fintype K] [DecidableEq K] in
theorem symmetricBorder_sub {N : ℕ} (W V : SymMatrix K N) (z w : Fin N → K) (a b : K) :
    symmetricBorder W z a-symmetricBorder V w b=symmetricBorder (W-V) (z-w) (a-b) := by
  apply Subtype.ext
  ext i j
  change borderRaw W.val z a (borderIndex N i) (borderIndex N j)-
    borderRaw V.val w b (borderIndex N i) (borderIndex N j)=
      borderRaw (W-V).val (z-w) (a-b) (borderIndex N i) (borderIndex N j)
  cases borderIndex N i <;> cases borderIndex N j <;> rfl

theorem uniformMean_pi_prod {A B : Type*} [Fintype A] [Fintype B]
    (f : (I → A × B) → ℝ) :
    uniformMean f=uniformMean fun a : I → A => uniformMean fun b : I → B => f (fun i => (a i,b i)) := by
  rw [←uniformMean_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)).symm,
    uniformMean_prod]
  rfl

omit [DecidableEq K] in
theorem uniformMean_bordered (N : ℕ) (f : (I → SymMatrix K (N+1)) → ℝ) :
    uniformMean f=uniformMean (fun W : I → SymMatrix K N =>
      uniformMean (fun z : I → (Fin N → K) => uniformMean (fun a : I → K =>
        f (fun i => symmetricBorder (W i) (z i) (a i))))) := by
  rw [←uniformMean_equiv (Equiv.piCongrRight (fun _ : I => (symmetricBorderEquiv (K := K) N).symm))]
  rw [uniformMean_pi_prod]
  apply uniformMean_congr
  intro W
  rw [uniformMean_pi_prod]
  rfl
end Border
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open Module Classical
open scoped BigOperators
section StarMoment
variable {K I J : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J] {N : ℕ}

noncomputable def starSign (v : I) (k : J → I) (W : I → SymMatrix K N)
    (z : I → (Fin N → K)) (a : I → K) : ℝ :=
  ∏ j, (quadraticChar K (symmetricBorder (W v-W (k j)) (z v-z (k j)) (a v-a (k j))).val.det : ℝ)

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Nonempty J] in
theorem starSign_abs_le (v : I) (k : J → I) (W : I → SymMatrix K N)
    (z : I → (Fin N → K)) (a : I → K) : |starSign v k W z a| ≤ 1 :=
  characterProduct_abs_le _

omit [Fintype I] in
theorem starSign_update_bound (hK : ringChar K≠2) (v : I) (k : J → I)
    (hv : ∀ j, k j≠v) (W : I → SymMatrix K N) (z : I → (Fin N → K)) (a : I → K)
    (hW : goodMinors (fun j => W v-W (k j))) :
    |uniformMean (fun z' => starSign v k W (Function.update z v z') a)| ≤
      Real.sqrt (1/(Fintype.card K : ℝ)) := by
  have he (z' : Fin N → K) : starSign v k W (Function.update z v z') a =
      ∏ j, (quadraticChar K (symmetricBorder (W v-W (k j)) (z'-z (k j)) (a v-a (k j))).val.det : ℝ) := by
    simp only [starSign,Function.update_self,Function.update_of_ne (hv _)]
  simp_rw [he]
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
  rw [sq_abs]
  exact schur_sign_moment hK (fun j => W v-W (k j)) hW.1 (fun j => z (k j))
    (fun j => a v-a (k j)) hW.2

omit [Fintype I] in
theorem testedStar_update_bound (hK : ringChar K≠2) (v : I) (k : J → I)
    (hv : ∀ j, k j≠v) (W : I → SymMatrix K N) (z : I → (Fin N → K)) (a : I → K)
    (R : (I → (Fin N → K)) → ℝ) (hR : ∀ z, |R z| ≤ 1)
    (hRi : ∀ z', R (Function.update z v z')=R z) :
    |uniformMean (fun z' => R (Function.update z v z') * starSign v k W (Function.update z v z') a)| ≤
      Real.sqrt (1/(Fintype.card K : ℝ)) +
        (if goodMinors (fun j => W v-W (k j)) then 0 else 1) := by
  simp_rw [hRi]
  rw [uniformMean_mul,abs_mul]
  by_cases hW : goodMinors (fun j => W v-W (k j))
  · rw [if_pos hW,add_zero]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hR z)).trans (starSign_update_bound hK v k hv W z a hW)
  · rw [if_neg hW]
    apply le_trans _ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    apply (mul_le_of_le_one_left (abs_nonneg _) (hR z)).trans
    exact (abs_uniformMean_le _).trans (uniformMean_bound fun z' => starSign_abs_le v k W _ a)

theorem testedStar_mean_bound (hK : ringChar K≠2) (v : I) (k : J → I)
    (hk : Function.Injective k) (hv : ∀ j, k j≠v) (hN : Fintype.card J ≤ N)
    (R : (I → SymMatrix K N) → (I → (Fin N → K)) → (I → K) → ℝ)
    (hR : ∀ W z a, |R W z a| ≤ 1)
    (hRi : ∀ W z a z', R W (Function.update z v z') a=R W z a) :
    |uniformMean (fun W => uniformMean fun a => uniformMean fun z => R W z a * starSign v k W z a)| ≤
       Real.sqrt (1/(Fintype.card K : ℝ)) + minorBadBound N (Fintype.card J) (Fintype.card K) := by
  have hpoint (W : I → SymMatrix K N) (a : I → K) :
      |uniformMean (fun z => R W z a * starSign v k W z a)| ≤
        Real.sqrt (1/(Fintype.card K : ℝ)) +
          (if goodMinors (fun j => W v-W (k j)) then 0 else 1) := by
    rw [uniformMean_update v]
    apply (abs_uniformMean_le _).trans
    exact uniformMean_bound (fun z => testedStar_update_bound hK v k hv W z a (fun z => R W z a)
      (fun z => hR W z a) (hRi W z a))
  apply (abs_uniformMean_le _).trans
  calc
    _ ≤ uniformMean (fun W : I → SymMatrix K N => Real.sqrt (1/(Fintype.card K : ℝ)) +
        (if goodMinors (fun j => W v-W (k j)) then 0 else 1)) := by
      apply uniformMean_mono
      intro W
      exact (abs_uniformMean_le _).trans (uniformMean_bound (hpoint W))
    _ = Real.sqrt (1/(Fintype.card K : ℝ)) +
        uniformMean (fun M : J → SymMatrix K N => if goodMinors M then 0 else 1) := by
      rw [uniformMean_add,uniformMean_const]
      congr 1
      exact uniformMean_starDifference (K := K) v k hk hv
        (fun M : J → SymMatrix K N => if goodMinors M then 0 else 1)
    _ ≤ _ := add_le_add le_rfl (badMinors_bound (K := K) hN)
end StarMoment
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical
open scoped BigOperators

def pairLeft : Fin 33 → Fin 13 := ![0,0,2,0,2,0,1,2,3,1,4,1,3,3,4,1,9,4,8,1,7,10,8,7,8,5,5,5,6,6,6,6,5]
def pairRight : Fin 33 → Fin 13 := ![2,3,3,9,9,1,3,4,4,9,9,10,10,11,11,12,12,8,9,7,10,11,11,12,12,7,10,11,8,11,7,12,6]
theorem pair_endpoints : ∀ e, pairVertices e={pairLeft e,pairRight e} := by decide
theorem pair_endpoints_ne : ∀ e, pairLeft e≠pairRight e := by decide

def pairOther (v : Fin 13) (e : Fin 33) : Fin 13 := if pairLeft e=v then pairRight e else pairLeft e

theorem pairOther_ne (v : Fin 13) (e : Fin 33) (_hv : v∈pairVertices e) : pairOther v e≠v := by
  unfold pairOther
  split_ifs with h
  · simpa only [h] using (pair_endpoints_ne e).symm
  · exact h

theorem pair_vertices_other (v : Fin 13) (e : Fin 33) (hv : v∈pairVertices e) :
    pairVertices e={v,pairOther v e} := by
  rw [pair_endpoints] at hv ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  unfold pairOther
  split_ifs with h
  · rw [h]
  · rcases hv with h' | h'
    · exact (h h'.symm).elim
    · rw [h']; exact Finset.pair_comm _ _

def selectedIncident (F : Finset (Fin 33)) (v : Fin 13) : Finset (Fin 33) :=
  F.filter (fun e => v∈pairVertices e)

theorem selectedIncident_card (F : Finset (Fin 33)) (v : Fin 13) : (selectedIncident F v).card ≤ 6 := by
  apply le_trans (Finset.card_le_card ?_) (incidentPairs_card_le v)
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩

theorem pairOther_injective (F : Finset (Fin 33)) (v : Fin 13) :
    Function.Injective (fun e : selectedIncident F v => pairOther v e.val) := by
  intro e f h
  dsimp only at h
  apply Subtype.ext
  apply pairVertices_injective
  rw [pair_vertices_other v e.val (Finset.mem_filter.mp e.property).2,
    pair_vertices_other v f.val (Finset.mem_filter.mp f.property).2,h]

section Signs
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {D : ℕ}
noncomputable def pairSign (X : Fin 13 → SymMatrix K D) (e : Fin 33) : ℝ :=
  quadraticChar K (X (pairLeft e)-X (pairRight e)).val.det

theorem pairSign_abs_le (X : Fin 13 → SymMatrix K D) (e : Fin 33) : |pairSign X e| ≤ 1 := by
  unfold pairSign
  by_cases h : (X (pairLeft e)-X (pairRight e)).val.det=0
  · rw [h]; norm_num
  · rcases quadraticChar_dichotomy (F := K) h with h | h <;> rw [h] <;> norm_num

omit [Fintype K] [DecidableEq K] in
theorem determinant_difference_even (hD : Even D) (A B : SymMatrix K D) :
    (A-B).val.det=(B-A).val.det := by
  have he : A-B= -(B-A) := by abel
  rw [he,Submodule.coe_neg,Matrix.det_neg,Fintype.card_fin,hD.neg_pow,one_pow,one_mul]

theorem pairSign_other (hD : Even D) (X : Fin 13 → SymMatrix K D)
    (v : Fin 13) (e : Fin 33) (hv : v∈pairVertices e) :
    pairSign X e=quadraticChar K (X v-X (pairOther v e)).val.det := by
  rw [pair_endpoints] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  unfold pairSign pairOther
  split_ifs with h
  · rw [h]
  · rcases hv with h' | h'
    · exact (h h'.symm).elim
    · rw [h',determinant_difference_even hD]

theorem pairSign_product_abs_le (F : Finset (Fin 33)) (X : Fin 13 → SymMatrix K D) :
    |∏ e∈F, pairSign X e| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun e _ => abs_nonneg _) (fun e _ => pairSign_abs_le X e)
end Signs
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical Filter
open scoped BigOperators
section Moment
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {N : ℕ}

noncomputable def nonincidentProduct (F : Finset (Fin 33)) (v : Fin 13)
    (W : Fin 13 → SymMatrix K N) (z : Fin 13 → (Fin N → K)) (a : Fin 13 → K) : ℝ :=
  ∏ e∈F\selectedIncident F v, pairSign (fun i => symmetricBorder (W i) (z i) (a i)) e

theorem nonincidentProduct_abs_le (F : Finset (Fin 33)) (v : Fin 13)
    (W : Fin 13 → SymMatrix K N) (z : Fin 13 → (Fin N → K)) (a : Fin 13 → K) :
    |nonincidentProduct F v W z a| ≤ 1 := pairSign_product_abs_le _ _

theorem nonincidentProduct_update (F : Finset (Fin 33)) (v : Fin 13)
    (W : Fin 13 → SymMatrix K N) (z : Fin 13 → (Fin N → K)) (a : Fin 13 → K)
    (z' : Fin N → K) : nonincidentProduct F v W (Function.update z v z') a=
      nonincidentProduct F v W z a := by
  apply Finset.prod_congr rfl
  intro e he
  obtain ⟨heF,heN⟩ := Finset.mem_sdiff.mp he
  have hv : v∉pairVertices e := by
    intro h
    exact heN (Finset.mem_filter.mpr ⟨heF,h⟩)
  have hl : pairLeft e≠v := by
    intro h; apply hv; rw [pair_endpoints, h]; simp
  have hr : pairRight e≠v := by
    intro h; apply hv; rw [pair_endpoints, h]; simp
  simp only [pairSign,Function.update_of_ne hl,Function.update_of_ne hr]

theorem pairSign_product_split (hN : Even (N+1)) (F : Finset (Fin 33)) (v : Fin 13)
    (W : Fin 13 → SymMatrix K N) (z : Fin 13 → (Fin N → K)) (a : Fin 13 → K) :
    (∏ e∈F, pairSign (fun i => symmetricBorder (W i) (z i) (a i)) e)=
      nonincidentProduct F v W z a * starSign v
        (fun e : selectedIncident F v => pairOther v e.val) W z a := by
  have he : starSign v (fun e : selectedIncident F v => pairOther v e.val) W z a=
      ∏ e∈selectedIncident F v, pairSign (fun i => symmetricBorder (W i) (z i) (a i)) e := by
    rw [←Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro e _
    rw [pairSign_other hN _ v e.val (Finset.mem_filter.mp e.property).2]
    rw [symmetricBorder_sub]
  rw [he]
  exact (Finset.prod_sdiff (Finset.filter_subset _ _)).symm

theorem pairSign_moment_bound (hK : ringChar K≠2) (hN : Even (N+1))
    (F : Finset (Fin 33)) (v : Fin 13) (hne : (selectedIncident F v).Nonempty)
    (hc : (selectedIncident F v).card ≤ N) :
    |uniformMean (fun X : Fin 13 → SymMatrix K (N+1) => ∏ e∈F, pairSign X e)| ≤
      Real.sqrt (1/(Fintype.card K : ℝ)) +
        minorBadBound N (selectedIncident F v).card (Fintype.card K) := by
  let : Nonempty (selectedIncident F v) := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  rw [uniformMean_bordered]
  simp_rw [pairSign_product_split hN F v]
  have he (W : Fin 13 → SymMatrix K N) := uniformMean_swap
    (fun z a => nonincidentProduct F v W z a * starSign v
      (fun e : selectedIncident F v => pairOther v e.val) W z a)
  simp_rw [he]
  simpa only [Fintype.card_coe] using testedStar_mean_bound hK v _ (pairOther_injective F v)
    (fun e => pairOther_ne v e.val (Finset.mem_filter.mp e.property).2)
    (by simpa using hc) (nonincidentProduct F v)
    (nonincidentProduct_abs_le F v) (nonincidentProduct_update F v)
end Moment

 theorem minorBadBound_tendsto (N s : ℕ) (h : s<(N-s+1).choose 2) :
    Tendsto (minorBadBound N s) atTop (nhds 0) := by
  have ha : Tendsto (fun q : ℝ => (s : ℝ)*N/q) atTop (nhds 0) := by
    simpa only [mul_zero,div_eq_mul_inv] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((s : ℝ)*N)
  have hb : Tendsto (fun q : ℝ => q^s*(2^(N-s)/q^((N-s+1).choose 2))) atTop (nhds 0) := by
    have ht := (inverse_power_tendsto_zero ((N-s+1).choose 2-s) (by omega)).const_mul ((2 : ℝ)^(N-s))
    simp only [mul_zero] at ht
    apply ht.congr' (eventually_atTop.mpr ⟨1,fun q hq => ?_⟩)
    have hq0 : q≠0 := by linarith
    have hn : (N-s+1).choose 2=s+((N-s+1).choose 2-s) := by omega
    rw [hn,pow_add]
    field_simp
    congr 1; omega
  change Tendsto (fun q : ℝ => (s : ℝ)*N/q + q^s*(2^(N-s)/q^((N-s+1).choose 2))) atTop (nhds 0)
  simpa only [add_zero] using ha.add hb

 theorem sign_moment_dimension (N s : ℕ) (hN : 11≤N) (hs : s≤6) :
    s≤N ∧ s<(N-s+1).choose 2 := by
  have hd : 6≤N-s+1 := by omega
  have hc := Nat.choose_le_choose 2 hd
  rw [show (6:ℕ).choose 2=15 by decide] at hc
  omega

theorem pairSign_moment_tendsto (D : ℕ) (hD : Even D) (hbig : 12≤D)
    (F : Finset (Fin 33)) (hF : F.Nonempty) :
    Tendsto (fun q : OddPrime => uniformMean (fun X : Fin 13 → SymMatrix (ZMod q.val) D =>
      ∏ e∈F, pairSign X e)) primeInfinity (nhds 0) := by
  obtain ⟨e,he⟩ := hF
  let v := pairLeft e
  have hi : (selectedIncident F v).Nonempty := by
    refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩⟩
    rw [pair_endpoints]; exact Finset.mem_insert_self _ _
  have hn : D=D-1+1 := by omega
  have hn' : Even (D-1+1) := hn ▸ hD
  have hc := sign_moment_dimension (D-1) (selectedIncident F v).card (by omega) (selectedIncident_card F v)
  have ht : Tendsto (fun q : OddPrime => Real.sqrt (1/(q.val : ℝ)) +
      minorBadBound (D-1) (selectedIncident F v).card q.val) primeInfinity (nhds 0) := by
    have ha := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((inverse_power_tendsto_zero 1 (by omega)).comp primeInfinity_real_tendsto)
    simpa only [pow_one,Real.sqrt_zero,add_zero,Function.comp_def] using ha.add
      ((minorBadBound_tendsto (D-1) _ hc.2).comp primeInfinity_real_tendsto)
  apply squeeze_zero_norm (fun q => ?_) ht
  rw [Real.norm_eq_abs]
  conv_lhs => rw [hn]
  simpa only [ZMod.card] using pairSign_moment_bound
    (K := ZMod q.val) (by simpa only [ZMod.ringChar_zmod_n] using q.property.2) hn' F v hi hc.1
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Classical Filter
open scoped BigOperators
section Product
variable {I : Type*} [DecidableEq I]
omit [DecidableEq I] in
theorem abs_prod_le_pow (s : Finset I) (f : I → ℝ) {C : ℝ} (_hC : 0≤C)
    (hf : ∀ i∈s, |f i|≤C) : |∏ i∈s, f i|≤C^s.card := by
  rw [Finset.abs_prod,←Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) hf

theorem product_difference_bound (s : Finset I) (f g : I → ℝ) {C : ℝ} (hC : 1≤C)
    (hf : ∀ i∈s, |f i|≤C) (hg : ∀ i∈s, |g i|≤C) :
    |(∏ i∈s, f i)-(∏ i∈s, g i)| ≤ C^s.card * ∑ i∈s, |f i-g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hC0 : 0≤C := le_trans (by norm_num) hC
    have hf' := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    specialize ih hf' hg'
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha,pow_succ]
    calc
      _ = |f a*((∏ i∈s, f i)-(∏ i∈s, g i)) + (f a-g a)*(∏ i∈s, g i)| := by congr 1; ring
      _ ≤ |f a*((∏ i∈s, f i)-(∏ i∈s, g i))| + |(f a-g a)*(∏ i∈s, g i)| := abs_add_le _ _
      _ = |f a| * |(∏ i∈s, f i)-(∏ i∈s, g i)| + |f a-g a| * |∏ i∈s, g i| := by simp only [abs_mul]
      _ ≤ C*(C^s.card*∑ i∈s, |f i-g i|) + |f a-g a| * C^s.card :=
        add_le_add (mul_le_mul (hf a (Finset.mem_insert_self ..)) ih (abs_nonneg _) hC0)
          (mul_le_mul_of_nonneg_left (abs_prod_le_pow s g hC0 hg') (abs_nonneg _))
      _ ≤ _ := by
        have h : |f a-g a| * C^s.card ≤ C*(|f a-g a| * C^s.card) :=
          le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (pow_nonneg hC0 _)) hC
        nlinarith

theorem product_difference_unit (s : Finset I) (f g : I → ℝ)
    (hf : ∀ i∈s, |f i|≤1) (hg : ∀ i∈s, |g i|≤1) :
    |(∏ i∈s, f i)-(∏ i∈s, g i)| ≤ ∑ i∈s, |f i-g i| := by
  simpa only [one_pow,one_mul] using product_difference_bound s f g (le_refl 1) hf hg
end Product
section Mean
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
omit [Fintype I] [DecidableEq I] in
theorem uniformMean_finset_sum (s : Finset I) (f : I → A → ℝ) :
    uniformMean (fun a => ∑ i∈s, f i a)=∑ i∈s, uniformMean (f i) := by
  unfold uniformMean
  rw [Finset.sum_comm,Finset.sum_div]

theorem uniformMean_pi_product (f : I → A → ℝ) :
    uniformMean (fun x : I → A => ∏ i, f i (x i))=∏ i, uniformMean (f i) := by
  unfold uniformMean
  rw [←Fintype.prod_sum,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fun,Nat.cast_pow]
end Mean
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical Filter
open scoped BigOperators
section Difference
variable {K I W : Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup W] [Module K W] [Fintype W]
include K in
theorem uniformMean_point_difference (i k : I) (hik : i≠k) (f : W → ℝ) :
    uniformMean (fun X : I → W => f (X i-X k))=uniformMean f := by
  let L : (I → W) →ₗ[K] W :=
    { toFun := fun X => X i-X k
      map_add' := by intros; simp only [Pi.add_apply]; abel
      map_smul' := by intros; simp only [Pi.smul_apply,smul_sub,RingHom.id_apply] }
  have hL : Function.Surjective L := by
    intro w
    refine ⟨Function.update 0 i w,?_⟩
    change (Function.update (0 : I → W) i w) i-(Function.update (0 : I → W) i w) k=w
    simp [Function.update_of_ne hik.symm]
  exact uniformMean_surjective_linear L hL f
end Difference
section Pair
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {D : ℕ}
noncomputable def pairSingular (X : Fin 13 → SymMatrix K D) (e : Fin 33) : ℝ :=
  if (X (pairLeft e)-X (pairRight e)).val.det=0 then 1 else 0

omit [Fintype K] in
theorem pairSingular_nonneg (X : Fin 13 → SymMatrix K D) (e : Fin 33) : 0≤pairSingular X e := by
  unfold pairSingular; split <;> norm_num

theorem pairSingular_mean (e : Fin 33) :
    uniformMean (fun X : Fin 13 → SymMatrix K D => pairSingular X e)≤(D : ℝ)/Fintype.card K := by
  unfold pairSingular
  rw [uniformMean_point_difference (K := K) _ _ (pair_endpoints_ne e)
    (fun B : SymMatrix K D => if B.val.det=0 then 1 else 0)]
  exact symmetricSingularProb_bound D

def fullTransverse (X : Fin 13 → SymMatrix K D) : Prop :=
  ∀ e : Fin 33, (X (pairLeft e)-X (pairRight e)).val.det≠0

omit [Fintype K] in
theorem nonTransverse_pointwise (X : Fin 13 → SymMatrix K D) :
    (if fullTransverse X then 0 else 1 : ℝ) ≤ ∑ e, pairSingular X e := by
  by_cases h : fullTransverse X
  · rw [if_pos h]; exact Finset.sum_nonneg fun e _ => pairSingular_nonneg X e
  · rw [if_neg h]
    obtain ⟨e,he⟩ := not_forall.mp h
    have he := not_not.mp he
    calc
      (1 : ℝ) = pairSingular X e := by rw [pairSingular,if_pos he]
      _ ≤ _ := Finset.single_le_sum (fun e _ => pairSingular_nonneg X e) (Finset.mem_univ e)

theorem nonTransverse_mean :
    uniformMean (fun X : Fin 13 → SymMatrix K D => if fullTransverse X then 0 else 1) ≤
      33*((D : ℝ)/Fintype.card K) := by
  apply (uniformMean_mono nonTransverse_pointwise).trans
  rw [uniformMean_sum]
  calc
    _ ≤ ∑ _e : Fin 33, (D : ℝ)/Fintype.card K := Finset.sum_le_sum fun e _ => pairSingular_mean e
    _ = _ := by simp

noncomputable def pairBool (X : Fin 13 → SymMatrix K D) (e : Fin 33) : Bool :=
  decide (pairSign X e=1)

def boolSign (b : Bool) : ℝ := if b then 1 else -1
@[simp] theorem boolSign_abs (b : Bool) : |boolSign b|=1 := by cases b <;> norm_num [boolSign]
@[simp] theorem boolSign_sq (b : Bool) : boolSign b^2=1 := by cases b <;> norm_num [boolSign]

theorem pairBool_error (X : Fin 13 → SymMatrix K D) (e : Fin 33) :
    |boolSign (pairBool X e)-pairSign X e| ≤ pairSingular X e := by
  by_cases hz : (X (pairLeft e)-X (pairRight e)).val.det=0
  · have he : pairSign X e=0 := by unfold pairSign; rw [hz]; norm_num
    rw [pairSingular,if_pos hz,he]
    simp
  · have he : pairSign X e=1 ∨ pairSign X e= -1 := by
      unfold pairSign
      rcases quadraticChar_dichotomy (F := K) hz with h | h <;> rw [h] <;> norm_num
    rw [pairSingular,if_neg hz]
    rcases he with he | he <;> norm_num [pairBool,he,boolSign]

theorem pairBool_moment_error (F : Finset (Fin 33)) :
    |uniformMean (fun X : Fin 13 → SymMatrix K D => ∏ e∈F, boolSign (pairBool X e))-
      uniformMean (fun X : Fin 13 → SymMatrix K D => ∏ e∈F, pairSign X e)| ≤
        (F.card : ℝ)*((D : ℝ)/Fintype.card K) := by
  rw [←uniformMean_sub]
  apply (abs_uniformMean_le _).trans
  calc
    _ ≤ uniformMean (fun X : Fin 13 → SymMatrix K D => ∑ e∈F, pairSingular X e) := by
      apply uniformMean_mono
      intro X
      exact (product_difference_unit F _ _ (by simp) (fun e _ => pairSign_abs_le X e)).trans
        (Finset.sum_le_sum fun e _ => pairBool_error X e)
    _ = ∑ e∈F, uniformMean (fun X : Fin 13 → SymMatrix K D => pairSingular X e) := uniformMean_finset_sum _ _
    _ ≤ ∑ _e∈F, (D : ℝ)/Fintype.card K := Finset.sum_le_sum fun e _ => pairSingular_mean e
    _ = _ := by simp
end Pair

theorem pairBool_moment_tendsto (D : ℕ) (hD : Even D) (hbig : 12≤D)
    (F : Finset (Fin 33)) (hF : F.Nonempty) :
    Tendsto (fun q : OddPrime => uniformMean (fun X : Fin 13 → SymMatrix (ZMod q.val) D =>
      ∏ e∈F, boolSign (pairBool X e))) primeInfinity (nhds 0) := by
  have hm := pairSign_moment_tendsto D hD hbig F hF
  have hb : Tendsto (fun q : OddPrime => (F.card : ℝ)*((D : ℝ)/(q.val : ℝ))) primeInfinity (nhds 0) := by
    simpa only [mul_zero,Function.comp_def,div_eq_mul_inv] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp primeInfinity_real_tendsto).const_mul (D : ℝ)).const_mul (F.card : ℝ)
  have he : Tendsto (fun q : OddPrime =>
      uniformMean (fun X : Fin 13 → SymMatrix (ZMod q.val) D => ∏ e∈F, boolSign (pairBool X e))-
      uniformMean (fun X : Fin 13 → SymMatrix (ZMod q.val) D => ∏ e∈F, pairSign X e)) primeInfinity (nhds 0) := by
    apply squeeze_zero_norm (fun q => ?_) hb
    simpa only [Real.norm_eq_abs,ZMod.card] using pairBool_moment_error (K := ZMod q.val) (D := D) F
  simpa only [sub_add_cancel,add_zero] using he.add hm
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical
open scoped BigOperators
section Graph
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end Graph
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open Module Classical Filter
open scoped BigOperators
section Mean
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
end Mean
section Norm
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
end Norm
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Module Classical Filter
open scoped BigOperators
section Face
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
noncomputable def faceLocal (r : ℕ) (T : Finset (Fin 3)) (ξ : Fin 3 → ℤ)
    (X : Fin 3 → SymMatrix K (2*r)) : ℝ :=
  uniformMean (fun Y => ∏ k∈T, rankKernel K (2*r) r (ξ k) (X k-Y))

@[simp] theorem faceLocal_empty (r : ℕ) (ξ : Fin 3 → ℤ) (X : Fin 3 → SymMatrix K (2*r)) :
    faceLocal r ∅ ξ X=1 := by simp [faceLocal,uniformMean_const]
end Face
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Classical Filter
open scoped BigOperators
section Boolean
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable def boolMonomial (F : Finset I) (η : I → Bool) : ℝ := ∏ i∈F, boolSign (η i)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem boolMonomial_empty (η : I → Bool) : boolMonomial ∅ η=1 := by simp [boolMonomial]
theorem bool_factor (a b : Bool) : 1+boolSign a*boolSign b=if a=b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [boolSign]

omit [DecidableEq I] in
theorem bool_indicator_product (η ε : I → Bool) :
    (if η=ε then 1 else 0 : ℝ) = (2^Fintype.card I : ℝ)⁻¹ *
      ∏ i, (1+boolSign (η i)*boolSign (ε i)) := by
  simp_rw [bool_factor]
  by_cases h : η=ε
  · subst ε
    simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hp : (∏ i, (if η i=ε i then 2 else 0 : ℝ))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hp,mul_zero]

omit [DecidableEq I] in
theorem bool_indicator_expansion (η ε : I → Bool) :
    (if η=ε then 1 else 0 : ℝ) = (2^Fintype.card I : ℝ)⁻¹ *
      ∑ F : Finset I, boolMonomial F η * boolMonomial F ε := by
  rw [bool_indicator_product,Finset.prod_one_add]
  simp only [Finset.powerset_univ,Finset.prod_mul_distrib,boolMonomial]

variable {A : Type*} [Fintype A]
omit [DecidableEq I] in
theorem bool_law_expansion (T : A → I → Bool) (ε : I → Bool) :
    uniformMean (fun a => if T a=ε then 1 else 0)=
      (2^Fintype.card I : ℝ)⁻¹ * ∑ F : Finset I,
        (uniformMean fun a => boolMonomial F (T a))*boolMonomial F ε := by
  simp_rw [bool_indicator_expansion]
  rw [uniformMean_mul,uniformMean_sum]
  simp_rw [uniformMean_mul_right]

theorem uniformMean_test_fibers (T : A → I → Bool) (g : (I → Bool) → ℝ) :
    uniformMean (fun a => g (T a))=
      ∑ ε : I → Bool, g ε * uniformMean (fun a => if T a=ε then 1 else 0) := by
  have he (a : A) : g (T a)=∑ ε : I → Bool, g ε*(if T a=ε then 1 else 0) := by simp
  simp_rw [he]
  rw [uniformMean_sum]
  apply Finset.sum_congr rfl
  intro ε _
  rw [uniformMean_mul]
end Boolean
section Convergence
variable {I Q : Type*} [Fintype I] [DecidableEq I] {l : Filter Q}
  {A : Q → Type*} [∀ q, Fintype (A q)] [∀ q, Nonempty (A q)]

theorem boolean_law_tendsto (T : (q : Q) → A q → I → Bool)
    (h : ∀ F : Finset I, F.Nonempty → Tendsto
      (fun q => uniformMean (fun a => boolMonomial F (T q a))) l (nhds 0))
    (ε : I → Bool) : Tendsto
      (fun q => uniformMean (fun a => if T q a=ε then 1 else 0)) l
        (nhds ((Fintype.card (I → Bool) : ℝ)⁻¹)) := by
  have hm (F : Finset I) : Tendsto
      (fun q => (uniformMean fun a => boolMonomial F (T q a))*boolMonomial F ε) l
        (nhds (if F=∅ then (1:ℝ) else 0)) := by
    by_cases hF : F=∅
    · subst F; simp only [boolMonomial_empty,uniformMean_const,mul_one,↓reduceIte]; exact tendsto_const_nhds
    · simpa only [hF,ite_false,zero_mul] using (h F (Finset.nonempty_iff_ne_empty.mpr hF)).mul_const (boolMonomial F ε)
  have hs := (tendsto_finsetSum Finset.univ (fun F _ => hm F)).const_mul ((2^Fintype.card I : ℝ)⁻¹)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one] at hs
  simp only [bool_law_expansion,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact hs

theorem boolean_test_tendsto (T : (q : Q) → A q → I → Bool)
    (h : ∀ F : Finset I, F.Nonempty → Tendsto
      (fun q => uniformMean (fun a => boolMonomial F (T q a))) l (nhds 0))
    (g : (I → Bool) → ℝ) : Tendsto
      (fun q => uniformMean (fun a => g (T q a))) l (nhds (uniformMean g)) := by
  have hm (ε : I → Bool) := (boolean_law_tendsto T h ε).const_mul (g ε)
  have hs := tendsto_finsetSum Finset.univ (fun ε _ => hm ε)
  have he (q : Q) : uniformMean (fun a => g (T q a)) =
      ∑ ε : I → Bool, g ε * uniformMean (fun a => if T q a=ε then 1 else 0) :=
    uniformMean_test_fibers (T q) g
  simp only [he]
  convert hs using 1
  simp only [uniformMean,div_eq_mul_inv,Finset.sum_mul]
end Convergence

theorem pairBool_test_tendsto (D : ℕ) (hD : Even D) (hbig : 12≤D) (g : (Fin 33 → Bool) → ℝ) :
    Tendsto (fun q : OddPrime => uniformMean (fun X : Fin 13 → SymMatrix (ZMod q.val) D =>
      g (pairBool X))) primeInfinity (nhds (uniformMean g)) := by
  have hm (F : Finset (Fin 33)) (hF : F.Nonempty) :
      Tendsto (fun q : OddPrime => uniformMean (fun X : Fin 13 → SymMatrix (ZMod q.val) D =>
        boolMonomial F (pairBool X))) primeInfinity (nhds 0) := by
    simpa only [boolMonomial] using pairBool_moment_tendsto D hD hbig F hF
  exact boolean_test_tendsto (I := Fin 33) (Q := OddPrime) (l := primeInfinity)
    (A := fun q : OddPrime => Fin 13 → SymMatrix (ZMod q.val) D)
    (fun (q : OddPrime) (X : Fin 13 → SymMatrix (ZMod q.val) D) => pairBool X) hm g
end SidorenkoCounterexample

end

end OAI

section R1H2Bridge
open OAI.SidorenkoCounterexample

private lemma r1h2_facePair_endpoints :
    ∀ (j : Fin 22) (k : Fin 3),
      pairLeft (facePair j k) = faceVertex j ((![0,0,1] : Fin 3 → Fin 3) k) ∧
      pairRight (facePair j k) = faceVertex j ((![1,2,2] : Fin 3 → Fin 3) k) := by
  decide

theorem OMA.solution : OMA.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1_H1_R1_H1_R1_H1_R1.H2
  dsimp only
  intro d he hd f
  let sL : Fin 3 → Fin 3 := ![0,0,1]
  let sR : Fin 3 → Fin 3 := ![1,2,2]
  let t : Fin 22 → Fin 3 → Fin 13 := ![![0,1,3],![0,1,9],![0,2,3],![0,2,9],![1,3,10],![1,7,10],![1,7,12],![1,9,12],![2,3,4],![2,4,9],![3,4,11],![3,10,11],![4,8,9],![4,8,11],![5,6,7],![5,6,11],![5,7,10],![5,10,11],![6,7,12],![6,8,11],![6,8,12],![8,9,12]]
  let p : Fin 22 → Fin 3 → Fin 33 := ![![5,1,6],![5,3,9],![0,1,2],![0,3,4],![6,11,12],![19,11,20],![19,15,23],![9,15,16],![2,7,8],![7,4,10],![8,13,14],![12,13,21],![17,10,18],![17,14,22],![32,25,30],![32,27,29],![25,26,20],![26,27,21],![30,31,23],![28,29,22],![28,31,24],![18,24,16]]
  let g : (Fin 33 → Bool) → ℝ := fun η => f (fun j k => η (p j k))
  have ht := pairBool_test_tendsto d he hd g
  have hlim : uniformMean g =
      (∑ η : Fin 33 → Bool, f (fun j k => η (p j k))) / (Fintype.card (Fin 33 → Bool) : ℝ) := by
    unfold uniformMean g
    congr 1
  rw [hlim] at ht
  refine ht.congr (fun q => ?_)
  haveI : Fact q.val.Prime := ⟨q.2.1⟩
  haveI : NeZero q.val := ⟨q.2.1.ne_zero⟩
  let S := {A : Matrix (Fin d) (Fin d) (ZMod q.val) // A.IsSymm}
  let eMat : S ≃ SymMatrix (ZMod q.val) d := Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  let eFn : (Fin 13 → S) ≃ (Fin 13 → SymMatrix (ZMod q.val) d) := Equiv.piCongrRight (fun _ => eMat)
  change uniformMean (fun X : Fin 13 → SymMatrix (ZMod q.val) d => g (pairBool X)) =
    uniformMean (fun X : Fin 13 → S => f (fun j k =>
      decide (quadraticChar (ZMod q.val) ((X (t j (sL k))).val - (X (t j (sR k))).val).det = 1)))
  rw [← uniformMean_equiv eFn (fun X => g (pairBool X))]
  apply uniformMean_congr
  intro X
  dsimp only [Function.comp_def, g]
  congr 1
  funext j k
  have hep := r1h2_facePair_endpoints j k
  have hdet :
      (((eFn X) (pairLeft (facePair j k)) - (eFn X) (pairRight (facePair j k))).val.det) =
      ((X (t j (sL k))).val - (X (t j (sR k))).val).det := by
    have hl : ((eFn X) (pairLeft (facePair j k))).val = (X (t j (sL k))).val := by
      change (X (pairLeft (facePair j k))).val = (X (t j (sL k))).val
      rw [hep.1]; rfl
    have hr : ((eFn X) (pairRight (facePair j k))).val = (X (t j (sR k))).val := by
      change (X (pairRight (facePair j k))).val = (X (t j (sR k))).val
      rw [hep.2]; rfl
    rw [Submodule.coe_sub, hl, hr]
  have hiff :
      (pairSign (eFn X) (facePair j k) = 1) ↔
      (quadraticChar (ZMod q.val) ((X (t j (sL k))).val - (X (t j (sR k))).val).det = 1) := by
    unfold pairSign
    rw [hdet]
    convert Int.cast_eq_one
    infer_instance
  rw [show p j k = facePair j k from rfl]
  unfold pairBool
  by_cases hp1 : pairSign (eFn X) (facePair j k) = 1
  · have hp2 := hiff.mp hp1
    rw [decide_eq_true hp1, decide_eq_true hp2]
  · have hp2 := mt hiff.mpr hp1
    rw [decide_eq_false hp1, decide_eq_false hp2]
end R1H2Bridge
