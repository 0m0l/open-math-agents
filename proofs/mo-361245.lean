import OMAStatements.S_mo_361245
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open CategoryTheory OMA.S_mo_361245 HomologicalComplex
universe u
namespace Cut
noncomputable section
variable {k : Type u} [Field k] (N : ℕ) (A : CDGA k)

def V (i : ℕ) : Submodule k (A.toComplex.X i) :=
  if i < N then ⊤ else if i = N then LinearMap.ker (A.toComplex.d i (i+1)).hom else ⊥

def p (i : ℕ) := (V N A i).subtype.leftInverse

lemma ret (i : ℕ) (x : V N A i) : p N A i x = x :=
  LinearMap.congr_fun (LinearMap.leftInverse_comp_of_inj (V N A i).ker_subtype) x

lemma fix (i : ℕ) (x : A.toComplex.X i) (hx : x ∈ V N A i) :
    (p N A i x).val = x :=
  congrArg Subtype.val (ret N A i ⟨x,hx⟩)

lemma low {i : ℕ} (h : i < N) (x : A.toComplex.X i) : (p N A i x).val = x :=
  fix N A i x (by simp [V,h])

lemma high {i : ℕ} (h : N < i) : Subsingleton (V N A i) := by
  simp only [V, if_neg (not_lt.mpr h.le), if_neg h.ne']
  infer_instance

lemma closed {i : ℕ} (h : N ≤ i) (x : V N A i) :
    A.toComplex.d i (i+1) x = 0 := by
  rcases h.eq_or_lt with rfl | h
  · have hx := x.property
    simp only [V, lt_self_iff_false, ↓reduceIte, LinearMap.mem_ker] at hx
    exact hx
  · have := high N A h
    rw [Subsingleton.elim x 0]
    exact map_zero _

lemma bd {i j : ℕ} (h : j ≤ N) (x : A.toComplex.X i) :
    (p N A j (A.toComplex.d i j x)).val = A.toComplex.d i j x := by
  apply fix
  rcases h.eq_or_lt with rfl | hj
  · simp only [V, lt_self_iff_false, ↓reduceIte, LinearMap.mem_ker]
    exact CategoryTheory.congr_fun (A.toComplex.d_comp_d i j (j+1)) x
  · simp [V,hj]

def D (i j : ℕ) : V N A i →ₗ[k] V N A j :=
  (p N A j).comp ((A.toComplex.d i j).hom.comp (V N A i).subtype)

lemma incD (i j : ℕ) (x : V N A i) :
    (D N A i j x).val = A.toComplex.d i j x := by
  by_cases h : i + 1 = j
  · subst j
    by_cases hi : i < N
    · exact bd N A hi x.val
    change (p N A _ (A.toComplex.d _ _ x.val)).val = _
    rw [closed N A (le_of_not_gt hi), map_zero]
    rfl
  · simp [D, A.toComplex.shape i j h]

def C : CochainComplex (ModuleCat.{u} k) ℕ where
  X i := ModuleCat.of k (V N A i)
  d i j := ModuleCat.ofHom (D N A i j)
  shape i j h := by simp [D, A.toComplex.shape i j h]
  d_comp_d' i j l _ _ := by
    ext x
    change (D N A j l (D N A i j x)).val = 0
    rw [incD, incD]
    exact CategoryTheory.congr_fun (A.toComplex.d_comp_d i j l) x

def proj : A.toComplex ⟶ C N A where
  f i := ModuleCat.ofHom (p N A i)
  comm' i j h := by
    change i + 1 = j at h
    subst j
    by_cases hi : i < N
    · ext x
      apply Subtype.ext
      change (D N A i _ (p N A i x)).val = (p N A _ (A.toComplex.d i (i+1) x)).val
      rw [incD, low N A hi, bd N A hi]
    · have : Subsingleton ((C N A).X (i+1)) := high N A (by omega : N < i+1)
      ext : 1
      exact Subsingleton.elim _ _

def inc : C N A ⟶ A.toComplex where
  f i := ModuleCat.ofHom (V N A i).subtype
  comm' i j _ := by
    ext x
    exact (incD N A i j x).symm

lemma hid {K : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ K) (i : ℕ)
    (h : K.iCycles i ≫ f.f i = K.iCycles i) :
    homologyMap f i = 𝟙 _ := by
  have hc : cyclesMap f i = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles i), cyclesMap_i, h, Category.id_comp]
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, hc, Category.id_comp, Category.comp_id]

lemma qi (hv : ∀ i, N < i → Subsingleton (A.toComplex.homology i)) :
    QuasiIso (proj N A) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨homologyMap (inc N A) i, ?_, ?_⟩
  · rw [← homologyMap_comp]
    by_cases hi : N < i
    · have := hv i hi
      ext x
      exact Subsingleton.elim _ _
    apply hid
    ext x
    apply fix
    rcases (le_of_not_gt hi).eq_or_lt with rfl | hl
    · simp only [V, lt_self_iff_false, ↓reduceIte, LinearMap.mem_ker]
      exact CategoryTheory.congr_fun (A.toComplex.iCycles_d i (i+1)) x
    · simp [V,hl]
  · rw [← homologyMap_comp]
    apply hid
    ext x : 2
    exact ret N A i _

def total := DirectSum.lmap (p N A)

lemma unitL (j : ℕ) (y : A.toComplex.X j) :
    DirectSum.of (fun n => ↥(V N A n)) (0+j) (p N A _ (A.mul 0 j A.one y)) =
    DirectSum.of (fun n => ↥(V N A n)) j (p N A j y) := by
  simpa only [total, DirectSum.lmap_of] using congrArg (total N A) (A.one_mul j y)

def M (i j : ℕ) : V N A i →ₗ[k] V N A j →ₗ[k] V N A (i+j) :=
  ((A.mul i j).compl₁₂ (V N A i).subtype (V N A j).subtype).compr₂ (p N A _)

variable (conn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
include conn in
lemma mult (i j : ℕ) (x : A.toComplex.X i) (y : A.toComplex.X j) :
    p N A _ (A.mul i j x y) = M N A i j (p N A i x) (p N A j y) := by
  change _ = p N A _ (A.mul i j (p N A i x).val (p N A j y).val)
  by_cases h : N < i+j
  · have := high N A h
    exact Subsingleton.elim _ _
  trans p N A _ (A.mul i j (p N A i x).val y)
  · by_cases hi : i < N
    · rw [low N A hi]
    have hj : j = 0 := by omega
    subst j
    obtain ⟨c,rfl⟩ := conn y
    simp only [map_smul, A.mul_one, Nat.add_zero, ret]
  · by_cases hj : j < N
    · rw [low N A hj]
    have hi : i = 0 := by omega
    subst i
    obtain ⟨c,hc⟩ := conn (p N A 0 x).val
    rw [hc, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul]
    congr 1
    apply DirectSum.of_injective (β := fun n => ↥(V N A n)) (0+j)
    rw [unitL, unitL, ret]

lemma diff (i : ℕ) (x : A.toComplex.X i) :
    p N A (i+1) (A.toComplex.d i (i+1) x) = D N A i (i+1) (p N A i x) :=
  (CategoryTheory.congr_fun ((proj N A).comm i (i+1)) x).symm

def B (conn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one) : CDGA k where
  toComplex := C N A
  mul := M N A
  one := p N A 0 A.one
  one_mul j y := by
    change V N A j at y
    have h := unitL N A j y
    rw [mult N A conn, ret] at h
    exact h
  mul_one i x := by
    change V N A i at x
    have h := mult N A conn i 0 x.val A.one
    simp only [A.mul_one, Nat.add_zero, ret] at h
    exact h.symm
  mul_assoc i j l x y z := by
    change V N A l at z
    change V N A i at x
    change V N A j at y
    simpa only [total, DirectSum.lmap_of, mult N A conn, ret] using!
      congrArg (total N A) (A.mul_assoc i j l x.val y.val z.val)
  mul_comm i j x y := by
    change V N A i at x
    change V N A j at y
    simpa only [total, map_smul, DirectSum.lmap_of, mult N A conn, ret] using!
      congrArg (total N A) (A.mul_comm i j x.val y.val)
  d_mul i j x y := by
    change V N A i at x
    change V N A j at y
    simpa only [total, diff, map_add, map_smul, DirectSum.lmap_of, mult N A conn, ret] using!
      congrArg (total N A) (A.d_mul i j x.val y.val)

lemma fin (hf : ∀ i, Module.Finite k (A.toComplex.X i)) :
    Module.Finite k (DirectSum ℕ (fun i => ↥(V N A i))) := by
  let R := fun i => LinearMap.range (DirectSum.lof k ℕ (fun n => ↥(V N A n)) i)
  have he : (⨆ i ∈ Finset.range (N+1), R i) = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | of i x =>
      by_cases hi : N < i
      · have := high N A hi
        rw [Subsingleton.elim x 0, map_zero]
        exact Submodule.zero_mem _
      · exact (le_iSup₂_of_le i (Finset.mem_range.mpr (by omega)) (le_refl (R i)) :
          R i ≤ ⨆ j ∈ Finset.range (N+1), R j) ⟨x,rfl⟩
  constructor
  rw [← he]
  apply Submodule.fg_biSup
  intro i _
  have := hf i
  simpa only [Submodule.map_top] using Module.Finite.fg_top.map (DirectSum.lof k ℕ (fun n => ↥(V N A n)) i)

end
end Cut

open Cut in
theorem OMA.solution : type_of% @OMA.S_mo_361245.main := by
  intro k inst N A conn hf hv
  let φ : CDGAHom A (B N A conn) :=
    { toHom := proj N A
      map_one := rfl
      map_mul := mult N A conn }
  refine ⟨B N A conn, φ, fun i h => high N A h, fin N A hf, ?_, qi N A hv⟩
  intro i x
  exact ⟨x.val, ret N A i x⟩
