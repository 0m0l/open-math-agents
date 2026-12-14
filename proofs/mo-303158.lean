import OMAStatements.S_mo_303158
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Ring

open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_303158

/-!
For the upper triangular matrix algebra, the second-column module is
projective-injective and the quotient by its trace is projective.
A nonsplit extension of the dual of the regular module is obtained
from three copies of the second-column module.
-/

namespace OMA.Mo303158

noncomputable section

private abbrev A := ↥(Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2))

private def tri (a b c : ℚ) : A :=
  ⟨!![a, b; 0, c], by
    change Matrix.BlockTriangular _ _
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def entry (a : A) (i j : Fin 2) : ℚ := a.val i j

@[simp] private lemma entry_lower (a : A) : entry a 1 0 = 0 :=
  a.property (by decide : (0 : Fin 2) < 1)

@[simp] private lemma entry_tri00 (a b c : ℚ) : entry (tri a b c) 0 0 = a := rfl
@[simp] private lemma entry_tri01 (a b c : ℚ) : entry (tri a b c) 0 1 = b := rfl
@[simp] private lemma entry_tri11 (a b c : ℚ) : entry (tri a b c) 1 1 = c := rfl

@[simp] private lemma entry_zero (i j : Fin 2) : entry 0 i j = 0 := rfl

@[simp] private lemma entry_add (a b : A) (i j : Fin 2) :
    entry (a + b) i j = entry a i j + entry b i j := rfl

@[simp] private lemma entry_smul (q : ℚ) (a : A) (i j : Fin 2) :
    entry (q • a) i j = q * entry a i j := rfl

@[simp] private lemma entry_one00 : entry 1 0 0 = 1 := by simp [entry]
@[simp] private lemma entry_one01 : entry 1 0 1 = 0 := by simp [entry]
@[simp] private lemma entry_one11 : entry 1 1 1 = 1 := by simp [entry]

private lemma entry_mul (a b : A) (i j : Fin 2) :
    entry (a * b) i j = entry a i 0 * entry b 0 j + entry a i 1 * entry b 1 j := by
  change (a.val * b.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rfl

@[simp] private lemma entry_mul00 (a b : A) :
    entry (a * b) 0 0 = entry a 0 0 * entry b 0 0 := by simp [entry_mul]

@[simp] private lemma entry_mul01 (a b : A) :
    entry (a * b) 0 1 = entry a 0 0 * entry b 0 1 + entry a 0 1 * entry b 1 1 :=
  entry_mul a b 0 1

@[simp] private lemma entry_mul11 (a b : A) :
    entry (a * b) 1 1 = entry a 1 1 * entry b 1 1 := by simp [entry_mul]

private lemma A_ext {a b : A} (h00 : entry a 0 0 = entry b 0 0)
    (h01 : entry a 0 1 = entry b 0 1) (h11 : entry a 1 1 = entry b 1 1) :
    a = b := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change entry a i j = entry b i j
  fin_cases i <;> fin_cases j <;> simp_all

private abbrev e₁ : A := tri 1 0 0
private abbrev e₂ : A := tri 0 0 1
private abbrev u : A := tri 0 1 0

private abbrev colSpace : Submodule A A := leftIdealAf A e₂
private abbrev P := ↥colSpace

private lemma mem_colSpace (a : A) : a ∈ colSpace ↔ entry a 0 0 = 0 := by
  change a ∈ Submodule.span A {e₂} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    change entry (b * e₂) 0 0 = 0
    simp
  · intro h
    refine ⟨a, ?_⟩
    change a * e₂ = a
    apply A_ext <;> simp [h]

private def col (b c : ℚ) : P :=
  ⟨tri 0 b c, (mem_colSpace _).2 rfl⟩

@[simp] private lemma col_val (b c : ℚ) : (col b c : A) = tri 0 b c := rfl

@[simp] private lemma colSpace_entry00 (p : P) : entry p.val 0 0 = 0 :=
  (mem_colSpace _).1 p.property

@[simp] private lemma col_zero : col 0 0 = 0 := by
  apply Subtype.ext
  apply A_ext <;> simp

private lemma P_ext {p q : P} (h01 : entry p.val 0 1 = entry q.val 0 1)
    (h11 : entry p.val 1 1 = entry q.val 1 1) : p = q := by
  apply Subtype.ext
  exact A_ext (by simp) h01 h11

@[simp] private lemma col_add (b c d e : ℚ) :
    col (b + d) (c + e) = col b c + col d e := by
  apply P_ext <;> rfl

@[simp] private lemma P_smul_val (a : A) (p : P) : (a • p).val = a * p.val := rfl

private def coord (i j : Fin 2) : A →ₗ[ℚ] ℚ where
  toFun a := entry a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coord_apply (i j : Fin 2) (a : A) :
    coord i j a = entry a i j := rfl

private def rightCol (b : A) (hb : entry b 0 0 = 0) : A →ₗ[A] P :=
  (LinearMap.mulRight A b).codRestrict colSpace fun a => (mem_colSpace _).2 (by simp [hb])

@[simp] private lemma rightCol_val (b : A) (hb : entry b 0 0 = 0) (a : A) :
    (rightCol b hb a).val = a * b := rfl

private lemma rightCol_retract (p : P) : rightCol e₂ rfl p.val = p := by
  apply P_ext
  · change entry (p.val * e₂) 0 1 = _
    simp
  · change entry (p.val * e₂) 1 1 = _
    simp

private instance : Module.Projective A P :=
  Module.Projective.of_split colSpace.subtype (rightCol e₂ rfl)
    (LinearMap.ext rightCol_retract)

private instance : Module.Finite A P :=
  Module.Finite.of_surjective (rightCol e₂ rfl) fun p => ⟨p.val, rightCol_retract p⟩

private lemma A_decompose (a : A) :
    a = entry a 0 0 • e₁ + entry a 0 1 • u + entry a 1 1 • e₂ := by
  apply A_ext <;> simp

private lemma e₁_mul (a : A) : e₁ * a = entry a 0 0 • e₁ + entry a 0 1 • u := by
  apply A_ext <;> simp

private lemma u_mul (a : A) : u * a = entry a 1 1 • u := by
  apply A_ext <;> simp

/-- The second-column module is dual to the first-row right ideal. -/
private instance : Module.Injective A P := by
  constructor
  intro M N _ _ _ _ f hf g
  let : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  let : Module ℚ N := Module.compHom N (algebraMap ℚ A)
  let : IsScalarTower ℚ A M := IsScalarTower.of_compHom ℚ A M
  let : IsScalarTower ℚ A N := IsScalarTower.of_compHom ℚ A N
  let θ : M →ₗ[ℚ] ℚ :=
    { toFun := fun m => entry (g m).val 0 1
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun q x => by
        change entry (g ((algebraMap ℚ A q) • x)).val 0 1 = q * entry (g x).val 0 1
        rw [g.map_smul, P_smul_val, entry_mul01, Algebra.algebraMap_eq_smul_one]
        simp }
  obtain ⟨δ, hδ⟩ := LinearMap.dualMap_surjective_of_injective (f := f.restrictScalars ℚ) hf θ
  have hδ_apply (x : M) : δ (f x) = entry (g x).val 0 1 := LinearMap.congr_fun hδ x
  refine ⟨{
    toFun := fun n => col (δ (e₁ • n)) (δ (u • n))
    map_add' := fun x y => by simp [smul_add]
    map_smul' := fun a n => ?_ }, ?_⟩
  · apply P_ext
    · change entry (tri 0 (δ (e₁ • a • n)) (δ (u • a • n))) 0 1 =
        entry (a * tri 0 (δ (e₁ • n)) (δ (u • n))) 0 1
      simp [← mul_smul, e₁_mul, add_smul, smul_assoc]
    · change entry (tri 0 (δ (e₁ • a • n)) (δ (u • a • n))) 1 1 =
        entry (a * tri 0 (δ (e₁ • n)) (δ (u • n))) 1 1
      simp [← mul_smul, u_mul, smul_assoc]
  · intro x
    apply P_ext
    · change δ (e₁ • f x) = entry (g x).val 0 1
      rw [← f.map_smul, hδ_apply, g.map_smul]
      simp
    · change δ (u • f x) = entry (g x).val 1 1
      rw [← f.map_smul, hδ_apply, g.map_smul]
      simp

private lemma minFaithful : IsMinFaithfulProjInj A e₂ := by
  refine ⟨by apply A_ext <;> simp, inferInstance, ?_, ?_⟩
  · intro a ha
    have hu := congrArg (fun p : P => entry p.val 0 1) (ha (col 1 0))
    have hf := congrArg (fun p : P => entry p.val 0 1) (ha (col 0 1))
    have hd := congrArg (fun p : P => entry p.val 1 1) (ha (col 0 1))
    exact A_ext (by simpa using hu) (by simpa using hf) (by simpa using hd)
  · intro S T hST hS
    have hex : ∃ p : S, entry p.val.val 1 1 ≠ 0 := by
      by_contra! h
      have hu := hS u (fun p => by
        apply Subtype.ext
        apply P_ext <;> simp [h p])
      simpa using congrArg (fun a => entry a 0 1) hu
    obtain ⟨p, hp⟩ := hex
    have htop : S = ⊤ := by
      refine top_unique fun x _ => ?_
      let y := entry p.val.val 1 1
      let a := tri 0 (entry x.val 0 1 / y) (entry x.val 1 1 / y)
      have ha : a • p.val = x := by
        apply P_ext <;> simp [a, y, div_mul_cancel₀ _ hp]
      exact ha ▸ S.smul_mem a p.property
    simpa [htop] using hST.disjoint

private lemma ideal_eq_colSpace : idealAfA A e₂ = colSpace := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    exact (mem_colSpace _).2 (by simp)
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = e₂)
    apply Submodule.subset_span
    exact ⟨1, 1, by simp⟩

private lemma quotient_projective : Module.Projective A (A ⧸ idealAfA A e₂) := by
  let J := idealAfA A e₂
  have hJ : J ≤ LinearMap.ker (LinearMap.mulRight A e₁) := by
    intro a ha
    have ha00 := (mem_colSpace a).1 (ideal_eq_colSpace ▸ ha)
    apply LinearMap.mem_ker.mpr
    change a * e₁ = 0
    apply A_ext <;> simp [ha00]
  refine Module.Projective.of_split (J.liftQ (LinearMap.mulRight A e₁) hJ) J.mkQ ?_
  apply LinearMap.ext
  intro q
  obtain ⟨a, rfl⟩ := J.mkQ_surjective q
  change J.mkQ (a * e₁) = J.mkQ a
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero J).2
  rw [show J = colSpace from ideal_eq_colSpace]
  apply (mem_colSpace _).2
  change entry (a * e₁) 0 0 - entry a 0 0 = 0
  simp

private instance {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y]
    [Module.Injective A X] [Module.Injective A Y] : Module.Injective A (X × Y) where
  out M N _ _ _ _ f hf g := by
    obtain ⟨rx, hx⟩ := Module.Injective.out (Q := X) f hf ((LinearMap.fst A X Y).comp g)
    obtain ⟨ry, hy⟩ := Module.Injective.out (Q := Y) f hf ((LinearMap.snd A X Y).comp g)
    exact ⟨rx.prod ry, fun x => Prod.ext (hx x) (hy x)⟩

private abbrev E := P × (P × P)

private def emb : A →ₗ[A] E :=
  (rightCol u rfl).prod ((rightCol e₂ rfl).prod 0)

@[simp] private lemma emb_first (a : A) : (emb a).1.val = a * u := rfl
@[simp] private lemma emb_second (a : A) : (emb a).2.1.val = a * e₂ := rfl
@[simp] private lemma emb_third (a : A) : (emb a).2.2 = 0 := rfl

private lemma emb_injective : Function.Injective emb := by
  intro a b h
  have h00 := congrArg (fun p : E => entry p.1.val 0 1) h
  have h01 := congrArg (fun p : E => entry p.2.1.val 0 1) h
  have h11 := congrArg (fun p : E => entry p.2.1.val 1 1) h
  exact A_ext (by simpa using h00) (by simpa using h01) (by simpa using h11)

set_option synthInstance.maxHeartbeats 100000 in
private lemma no_retraction (r : E →ₗ[A] A) (hr : ∀ a, r (emb a) = a) : False := by
  let p : E := (col 0 1, (0, 0))
  have he : emb e₁ = u • p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply P_ext <;> simp [p]
    · apply P_ext <;> simp [p]
    · change (emb e₁).2.2 = u • (0 : P)
      simp
  have h := hr e₁
  rw [he, map_smul] at h
  have hh := congrArg (fun a : A => entry a 0 0) h
  change entry (u * r p) 0 0 = entry e₁ 0 0 at hh
  simp at hh

private lemma A_not_injective : ¬ Module.Injective A A := by
  intro h
  obtain ⟨r, hr⟩ := h.out (X := A) (Y := E) emb emb_injective LinearMap.id
  exact no_retraction r hr

private lemma domDim : HasDomDimGeOne A :=
  ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, emb, emb_injective⟩

private def dualValue (p : E) : DualAlg ℚ A :=
  entry p.2.2.val 0 1 • coord 0 0 +
    entry p.2.2.val 1 1 • coord 0 1 + entry p.1.val 1 1 • coord 1 1

@[simp] private lemma dualValue_apply (p : E) (x : A) :
    dualValue p x =
      entry p.2.2.val 0 1 * entry x 0 0 +
        entry p.2.2.val 1 1 * entry x 0 1 + entry p.1.val 1 1 * entry x 1 1 := rfl

private def dualQuot : E →ₗ[A] DualAlg ℚ A where
  toFun := dualValue
  map_add' p q := by
    apply LinearMap.ext
    intro x
    change dualValue (p + q) x = dualValue p x + dualValue q x
    simp only [dualValue_apply, Prod.snd_add, Prod.fst_add, Submodule.coe_add, entry_add]
    ring
  map_smul' a p := by
    apply LinearMap.ext
    intro x
    change
      entry (a • p.2.2).val 0 1 * entry x 0 0 +
        entry (a • p.2.2).val 1 1 * entry x 0 1 +
        entry (a • p.1).val 1 1 * entry x 1 1 = dualValue p (x * a)
    simp only [dualValue_apply, P_smul_val, entry_mul00, entry_mul01, entry_mul11]
    ring

@[simp] private lemma dualQuot_apply (p : E) (x : A) :
    dualQuot p x = dualValue p x := rfl

private lemma dualQuot_surjective : Function.Surjective dualQuot := by
  intro φ
  refine ⟨(col 0 (φ e₂), (0, col (φ e₁) (φ u))), ?_⟩
  apply LinearMap.ext
  intro a
  change dualValue (col 0 (φ e₂), (0, col (φ e₁) (φ u))) a = φ a
  have h := congrArg (fun x : A => φ x) (A_decompose a)
  simp at h
  simpa [mul_comm] using h.symm

private lemma dualQuot_emb_zero (a : A) : dualQuot (emb a) = 0 := by
  apply LinearMap.ext
  intro x
  simp

private def sequence : ShortComplex (ModuleCat.{0} A) :=
  ShortComplex.moduleCatMk (R := A) (X₁ := A) (X₂ := E) (X₃ := DualAlg ℚ A) emb dualQuot (by
    apply LinearMap.ext
    intro a
    exact dualQuot_emb_zero a)

private lemma sequence_shortExact : sequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    change ∀ p : E, dualQuot p = 0 → ∃ a : A, emb a = p
    intro p hp
    have hu := congrArg (fun φ : DualAlg ℚ A => φ e₁) hp
    have hv := congrArg (fun φ : DualAlg ℚ A => φ u) hp
    have hw := congrArg (fun φ : DualAlg ℚ A => φ e₂) hp
    simp at hu hv hw
    refine ⟨tri (entry p.1.val 0 1) (entry p.2.1.val 0 1) (entry p.2.1.val 1 1),
      Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · apply P_ext <;> simp [hw]
    · apply P_ext <;> simp
    · apply P_ext <;> simp [hu, hv]
  · exact (ModuleCat.mono_iff_injective _).2 emb_injective
  · exact (ModuleCat.epi_iff_surjective _).2 dualQuot_surjective

private lemma ext_nontrivial [HasExt.{0} (ModuleCat.{0} A)] :
    Nontrivial (Ext.{0} (ModuleCat.of A (DualAlg ℚ A)) (ModuleCat.of A A) 1) := by
  change Nontrivial (Ext.{0} sequence.X₃ sequence.X₁ 1)
  refine ⟨⟨sequence_shortExact.extClass, 0, ?_⟩⟩
  intro hz
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ sequence_shortExact sequence.X₁
    (Ext.mk₀ (𝟙 sequence.X₁)) (rfl : 1 + 0 = 1) (by simp [hz])
  rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
  have h := Ext.addEquiv₀.symm.injective hx
  exact no_retraction (Ext.addEquiv₀ x).hom (fun a => by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a)

end

end OMA.Mo303158

open OMA.Mo303158 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303158.main) := by
  intro h
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  obtain ⟨j, hj, hj'⟩ :=
    h ℚ A A_not_injective domDim e₂ minFaithful ⟨1, le_rfl, ext_nontrivial⟩
  let : CategoryTheory.Projective (ModuleCat.of A (A ⧸ idealAfA A e₂)) :=
    (IsProjective.iff_projective _).mp quotient_projective
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  exact (not_nontrivial_iff_subsingleton.mpr (Ext.subsingleton_of_projective _ _ n)) hj'
