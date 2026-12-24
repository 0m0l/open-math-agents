import OMAStatements.S_mo_482901
import Mathlib

-- Credit: @pankajarm
-- Proof: orbit spans are finite-dimensional by compactness of the Galois group;
-- coefficient spaces of the comultiplication give finite-dimensional subcoalgebras
-- (fundamental theorem of coalgebras); the antipode is handled via the convolution group.

open TensorProduct

namespace X281

section Coalg
variable {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A] [Coalgebra K A]

noncomputable def Rt (φ : Module.Dual K A) : A →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ Coalgebra.comul

noncomputable def Lt (ψ : Module.Dual K A) : A →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ Coalgebra.comul

lemma comul_Rt (φ : Module.Dual K A) (x : A) :
    Coalgebra.comul (R := K) (Rt φ x) = TensorProduct.map (Rt φ) LinearMap.id (Coalgebra.comul x) := by
  have h1 : (Coalgebra.comul (R := K) (A := A)) ∘ₗ (TensorProduct.lid K A).toLinearMap ∘ₗ φ.rTensor A
      = (TensorProduct.lid K (A ⊗[K] A)).toLinearMap ∘ₗ φ.rTensor (A ⊗[K] A) ∘ₗ
          (Coalgebra.comul (R := K) (A := A)).lTensor A := by
    ext x y; simp
  have h2 : TensorProduct.map ((TensorProduct.lid K A).toLinearMap ∘ₗ φ.rTensor A)
        (LinearMap.id : A →ₗ[K] A)
      = (TensorProduct.lid K (A ⊗[K] A)).toLinearMap ∘ₗ φ.rTensor (A ⊗[K] A) ∘ₗ
          (TensorProduct.assoc K A A A).toLinearMap := by
    ext x y z; simp [TensorProduct.smul_tmul']
  have e1 := LinearMap.congr_fun h1 (Coalgebra.comul x)
  have e2 := LinearMap.congr_fun h2 ((Coalgebra.comul (R := K) (A := A)).rTensor A (Coalgebra.comul x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 e2
  rw [Coalgebra.coassoc_apply] at e2
  have e3 : TensorProduct.map (Rt φ) LinearMap.id (Coalgebra.comul x) =
      TensorProduct.map ((TensorProduct.lid K A).toLinearMap ∘ₗ φ.rTensor A)
        (LinearMap.id : A →ₗ[K] A) ((Coalgebra.comul (R := K) (A := A)).rTensor A (Coalgebra.comul x)) := by
    rw [show ∀ y, (Coalgebra.comul (R := K) (A := A)).rTensor A y =
        TensorProduct.map Coalgebra.comul LinearMap.id y from fun _ => rfl, TensorProduct.map_map]
    rfl
  rw [e3, e2]
  exact e1

lemma comul_Lt (ψ : Module.Dual K A) (x : A) :
    Coalgebra.comul (R := K) (Lt ψ x) = TensorProduct.map LinearMap.id (Lt ψ) (Coalgebra.comul x) := by
  have h1 : (Coalgebra.comul (R := K) (A := A)) ∘ₗ (TensorProduct.rid K A).toLinearMap ∘ₗ ψ.lTensor A
      = (TensorProduct.rid K (A ⊗[K] A)).toLinearMap ∘ₗ ψ.lTensor (A ⊗[K] A) ∘ₗ
          (Coalgebra.comul (R := K) (A := A)).rTensor A := by
    ext x y; simp
  have h2 : TensorProduct.map (LinearMap.id : A →ₗ[K] A)
        ((TensorProduct.rid K A).toLinearMap ∘ₗ ψ.lTensor A) ∘ₗ
          (TensorProduct.assoc K A A A).toLinearMap
      = (TensorProduct.rid K (A ⊗[K] A)).toLinearMap ∘ₗ ψ.lTensor (A ⊗[K] A) := by
    ext x y z; simp [TensorProduct.tmul_smul]
  have e1 := LinearMap.congr_fun h1 (Coalgebra.comul x)
  have e2 := LinearMap.congr_fun h2 ((Coalgebra.comul (R := K) (A := A)).rTensor A (Coalgebra.comul x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 e2
  rw [Coalgebra.coassoc_apply] at e2
  have e3 : TensorProduct.map LinearMap.id (Lt ψ) (Coalgebra.comul x) =
      TensorProduct.map (LinearMap.id : A →ₗ[K] A) ((TensorProduct.rid K A).toLinearMap ∘ₗ ψ.lTensor A)
        ((Coalgebra.comul (R := K) (A := A)).lTensor A (Coalgebra.comul x)) := by
    rw [show ∀ y, (Coalgebra.comul (R := K) (A := A)).lTensor A y =
        TensorProduct.map LinearMap.id Coalgebra.comul y from fun _ => rfl, TensorProduct.map_map]
    rfl
  rw [e3, e2]
  exact e1

lemma Rt_counit (x : A) : Rt (Coalgebra.counit (R := K) (A := A)) x = x := by
  simp [Rt]

lemma Lt_counit (x : A) : Lt (Coalgebra.counit (R := K) (A := A)) x = x := by
  simp [Lt]

lemma Rt_Lt (φ ψ : Module.Dual K A) (x : A) : Rt φ (Lt ψ x) = Lt ψ (Rt φ x) := by
  have h : (TensorProduct.lid K A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ
        TensorProduct.map (LinearMap.id : A →ₗ[K] A) ((TensorProduct.rid K A).toLinearMap ∘ₗ ψ.lTensor A)
        ∘ₗ (TensorProduct.assoc K A A A).toLinearMap
      = (TensorProduct.rid K A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ
        TensorProduct.map ((TensorProduct.lid K A).toLinearMap ∘ₗ φ.rTensor A) (LinearMap.id : A →ₗ[K] A) := by
    ext x y z; simp [smul_smul, mul_comm]
  have e := LinearMap.congr_fun h ((Coalgebra.comul (R := K) (A := A)).rTensor A (Coalgebra.comul x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
  rw [Coalgebra.coassoc_apply] at e
  have l1 : Rt φ (Lt ψ x) = (TensorProduct.lid K A) (φ.rTensor A
      (TensorProduct.map (LinearMap.id : A →ₗ[K] A) ((TensorProduct.rid K A).toLinearMap ∘ₗ ψ.lTensor A)
        ((Coalgebra.comul (R := K) (A := A)).lTensor A (Coalgebra.comul x)))) := by
    conv_lhs => rw [Rt, LinearMap.comp_apply, LinearMap.comp_apply, comul_Lt]
    rw [show ∀ y, (Coalgebra.comul (R := K) (A := A)).lTensor A y =
        TensorProduct.map LinearMap.id Coalgebra.comul y from fun _ => rfl, TensorProduct.map_map]
    rfl
  have l2 : Lt ψ (Rt φ x) = (TensorProduct.rid K A) (ψ.lTensor A
      (TensorProduct.map ((TensorProduct.lid K A).toLinearMap ∘ₗ φ.rTensor A) (LinearMap.id : A →ₗ[K] A)
        ((Coalgebra.comul (R := K) (A := A)).rTensor A (Coalgebra.comul x)))) := by
    conv_lhs => rw [Lt, LinearMap.comp_apply, LinearMap.comp_apply, comul_Rt]
    rw [show ∀ y, (Coalgebra.comul (R := K) (A := A)).rTensor A y =
        TensorProduct.map Coalgebra.comul LinearMap.id y from fun _ => rfl, TensorProduct.map_map]
    rfl
  rw [l1, l2, e]

end Coalg

section Lin
variable {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A]

def TT (U V : Submodule K A) : Submodule K (A ⊗[K] A) :=
  LinearMap.range (TensorProduct.map U.subtype V.subtype)

lemma tmul_mem_TT {U V : Submodule K A} {x y : A} (hx : x ∈ U) (hy : y ∈ V) :
    x ⊗ₜ[K] y ∈ TT U V :=
  ⟨(⟨x, hx⟩ : U) ⊗ₜ (⟨y, hy⟩ : V), by simp⟩

lemma TT_mono {U V U' V' : Submodule K A} (hU : U ≤ U') (hV : V ≤ V') : TT U V ≤ TT U' V' := by
  rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simpa using tmul_mem_TT (hU x.2) (hV y.2)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

lemma TT_induction {U V : Submodule K A} (P : A ⊗[K] A → Prop) (h0 : P 0)
    (ht : ∀ x ∈ U, ∀ y ∈ V, P (x ⊗ₜ y)) (ha : ∀ u v, P u → P v → P (u + v))
    {u : A ⊗[K] A} (hu : u ∈ TT U V) : P u := by
  obtain ⟨w, rfl⟩ := hu
  induction w using TensorProduct.induction_on with
  | zero => simpa using h0
  | tmul x y => simpa using ht x x.2 y y.2
  | add a b ha' hb' => rw [map_add]; exact ha _ _ ha' hb'

lemma map_mem_TT {U V : Submodule K A} (f g : A →ₗ[K] A) {u : A ⊗[K] A} (hu : u ∈ TT U V) :
    TensorProduct.map f g u ∈ TT (U.map f) (V.map g) := by
  refine TT_induction (fun u => TensorProduct.map f g u ∈ TT (U.map f) (V.map g)) (by simp)
    (fun x hx y hy => ?_) (fun u v hu hv => by rw [map_add]; exact add_mem hu hv) hu
  rw [TensorProduct.map_tmul]
  exact tmul_mem_TT (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)

lemma mem_TT_top (u : A ⊗[K] A) : u ∈ TT (⊤ : Submodule K A) ⊤ := by
  induction u using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul x y => exact tmul_mem_TT trivial trivial
  | add a b ha hb => exact add_mem ha hb

lemma exists_fin_right (u : A ⊗[K] A) :
    ∃ F : Finset A, u ∈ TT (⊤ : Submodule K A) (Submodule.span K (F : Set A)) := by
  classical
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨∅, zero_mem _⟩
  | tmul x y => exact ⟨{y}, tmul_mem_TT trivial (Submodule.subset_span (by simp))⟩
  | add a b ha hb =>
    obtain ⟨F, hF⟩ := ha
    obtain ⟨G, hG⟩ := hb
    refine ⟨F ∪ G, add_mem (TT_mono le_rfl (Submodule.span_mono ?_) hF)
      (TT_mono le_rfl (Submodule.span_mono ?_) hG)⟩ <;> simp

lemma exists_fin_left (u : A ⊗[K] A) :
    ∃ F : Finset A, u ∈ TT (Submodule.span K (F : Set A)) (⊤ : Submodule K A) := by
  classical
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨∅, zero_mem _⟩
  | tmul x y => exact ⟨{x}, tmul_mem_TT (Submodule.subset_span (by simp)) trivial⟩
  | add a b ha hb =>
    obtain ⟨F, hF⟩ := ha
    obtain ⟨G, hG⟩ := hb
    refine ⟨F ∪ G, add_mem (TT_mono (Submodule.span_mono ?_) le_rfl hF)
      (TT_mono (Submodule.span_mono ?_) le_rfl hG)⟩ <;> simp

lemma dual_basis (Y : Submodule K A) [FiniteDimensional K Y] :
    ∃ (n : ℕ) (f : Fin n → A) (g : Fin n → Module.Dual K A),
      (∀ l, f l ∈ Y) ∧ ∀ y ∈ Y, ∑ l, g l y • f l = y := by
  classical
  let b := Module.finBasis K Y
  refine ⟨Module.finrank K Y, fun l => (b l : A),
    fun l => (LinearMap.exists_extend (b.coord l)).choose, fun l => (b l).2, ?_⟩
  intro y hy
  have hg : ∀ l, (LinearMap.exists_extend (b.coord l)).choose y = b.coord l ⟨y, hy⟩ := fun l => by
    have := LinearMap.congr_fun (LinearMap.exists_extend (b.coord l)).choose_spec ⟨y, hy⟩
    simpa using this
  simp only [hg]
  have := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
  rw [Submodule.coe_sum] at this
  simpa using this

noncomputable def lev (u : A ⊗[K] A) (ψ : Module.Dual K A) : A :=
  TensorProduct.rid K A (ψ.lTensor A u)

noncomputable def rev (u : A ⊗[K] A) (φ : Module.Dual K A) : A :=
  TensorProduct.lid K A (φ.rTensor A u)

lemma expand_right {Y : Submodule K A} {n : ℕ} (f : Fin n → A) (g : Fin n → Module.Dual K A)
    (hfg : ∀ y ∈ Y, ∑ l, g l y • f l = y) {u : A ⊗[K] A} (hu : u ∈ TT ⊤ Y) :
    u = ∑ l, lev u (g l) ⊗ₜ f l := by
  refine TT_induction (fun u => u = ∑ l, lev u (g l) ⊗ₜ f l) (by simp [lev])
    (fun x _ y hy => ?_) (fun u v hu hv => ?_) hu
  · simp only [lev, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hfg y hy]
  · simp only [lev, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib] at hu hv ⊢
    rw [← hu, ← hv]

lemma expand_left {X : Submodule K A} {n : ℕ} (f : Fin n → A) (g : Fin n → Module.Dual K A)
    (hfg : ∀ y ∈ X, ∑ l, g l y • f l = y) {u : A ⊗[K] A} (hu : u ∈ TT X ⊤) :
    u = ∑ l, f l ⊗ₜ rev u (g l) := by
  refine TT_induction (fun u => u = ∑ l, f l ⊗ₜ rev u (g l)) (by simp [rev])
    (fun x hx y _ => ?_) (fun u v hu hv => ?_) hu
  · simp only [rev, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, hfg x hx]
  · simp only [rev, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib] at hu hv ⊢
    rw [← hu, ← hv]

def Lsp (u : A ⊗[K] A) : Submodule K A := Submodule.span K (Set.range (lev u))
def Rsp (u : A ⊗[K] A) : Submodule K A := Submodule.span K (Set.range (rev u))

lemma mem_TT_Lsp_Rsp (u : A ⊗[K] A) : u ∈ TT (Lsp u) (Rsp u) := by
  classical
  obtain ⟨F, hF⟩ := exists_fin_right u
  obtain ⟨n, f, g, -, hfg⟩ := dual_basis (Submodule.span K (F : Set A))
  have e1 := expand_right f g hfg hF
  let X := Submodule.span K (Set.range fun l => lev u (g l))
  have hX : u ∈ TT X ⊤ := by
    rw [e1]
    exact sum_mem fun l _ => tmul_mem_TT (Submodule.subset_span ⟨l, rfl⟩) trivial
  have : FiniteDimensional K X := FiniteDimensional.span_of_finite K (Set.finite_range _)
  obtain ⟨m, f', g', hf', hfg'⟩ := dual_basis X
  have e2 := expand_left f' g' hfg' hX
  suffices (∑ l, f' l ⊗ₜ rev u (g' l)) ∈ TT (Lsp u) (Rsp u) by rwa [← e2] at this
  refine sum_mem fun l _ => tmul_mem_TT ?_ (Submodule.subset_span ⟨g' l, rfl⟩)
  refine Submodule.span_mono ?_ (hf' l)
  rintro _ ⟨k, rfl⟩
  exact ⟨g k, rfl⟩

end Lin

section Coef
variable {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A] [Coalgebra K A]

def Tsp (a : A) : Submodule K A :=
  Submodule.span K (Set.range fun p : Module.Dual K A × Module.Dual K A => Rt p.1 (Lt p.2 a))

lemma self_mem_Tsp (a : A) : a ∈ Tsp (K := K) a :=
  Submodule.subset_span ⟨(Coalgebra.counit, Coalgebra.counit), by simp [Rt_counit, Lt_counit]⟩

lemma comul_gen_mem (a : A) (φ ψ : Module.Dual K A) :
    Coalgebra.comul (R := K) (Rt φ (Lt ψ a)) ∈ TT (Tsp a) (Tsp a) := by
  rw [comul_Rt, comul_Lt, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
  refine TT_mono ?_ ?_ (map_mem_TT (Rt φ) (Lt ψ) (mem_TT_Lsp_Rsp (Coalgebra.comul (R := K) a)))
  · rw [Lsp, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨ψ', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(φ, ψ'), rfl⟩
  · rw [Rsp, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨φ', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(φ', ψ), Rt_Lt φ' ψ a⟩

lemma comul_mem_Tsp {a c : A} (hc : c ∈ Tsp (K := K) a) :
    Coalgebra.comul (R := K) c ∈ TT (Tsp a) (Tsp a) := by
  have h : Submodule.span K (Set.range fun p : Module.Dual K A × Module.Dual K A =>
      Rt p.1 (Lt p.2 a)) ≤ (TT (Tsp a) (Tsp a)).comap (Coalgebra.comul (R := K) (A := A)) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact comul_gen_mem a p.1 p.2
  exact h hc

lemma lev_mem {U : Submodule K A} {u : A ⊗[K] A} (hu : u ∈ TT U ⊤) (ψ : Module.Dual K A) :
    lev u ψ ∈ U :=
  TT_induction (fun u => lev u ψ ∈ U) (by simp [lev])
    (fun x hx y _ => by simpa [lev] using U.smul_mem (ψ y) hx)
    (fun u v hu hv => by simpa [lev] using add_mem hu hv) hu

lemma rev_mem {V : Submodule K A} {u : A ⊗[K] A} (hu : u ∈ TT ⊤ V) (φ : Module.Dual K A) :
    rev u φ ∈ V :=
  TT_induction (fun u => rev u φ ∈ V) (by simp [rev])
    (fun x _ y hy => by simpa [rev] using V.smul_mem (φ x) hy)
    (fun u v hu hv => by simpa [rev] using add_mem hu hv) hu

lemma Tsp_fd (a : A) : FiniteDimensional K (Tsp (K := K) a) := by
  classical
  obtain ⟨F, hF⟩ := exists_fin_left (Coalgebra.comul (R := K) a)
  have hG := fun x : A => exists_fin_right (Coalgebra.comul (R := K) x)
  choose G hG using hG
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span K ((F.biUnion G : Finset A) : Set A)) ?_
  rw [Tsp, Submodule.span_le]
  rintro _ ⟨⟨φ, ψ⟩, rfl⟩
  have h1 : Lt ψ a ∈ Submodule.span K (F : Set A) := lev_mem hF ψ
  have h2 : (Submodule.span K (F : Set A)).map (Rt φ) ≤
      Submodule.span K ((F.biUnion G : Finset A) : Set A) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have := rev_mem (hG x) φ
    exact Submodule.span_mono (Finset.coe_subset.mpr
      (Finset.subset_biUnion_of_mem G (Finset.mem_coe.mp hx))) this
  exact h2 (Submodule.mem_map_of_mem h1)

end Coef


lemma orbit_fd {p : ℕ} [Fact p.Prime] {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    {A : Type*} [AddCommGroup A] [Module ℚ_[p] A] (f : Γ → A)
    (hf : ∀ φ : Module.Dual ℚ_[p] A, Continuous fun σ => φ (f σ)) :
    FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range f)) := by
  classical
  by_contra hfin
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℚ_[p] (Set.range f)
  have hbinf : b.Infinite := by
    intro hb
    apply hfin
    rw [← hspan]
    exact FiniteDimensional.span_of_finite _ hb
  let e := hbinf.natEmbedding
  let B := Module.Basis.extend (K := ℚ_[p]) (s := b) hli
  let c : A → ℚ_[p] := fun x =>
    if h : ∃ n, ((e n : b) : A) = x then ((p : ℚ_[p])⁻¹) ^ h.choose else 0
  have hc : ∀ n, c (e n : A) = ((p : ℚ_[p])⁻¹) ^ n := by
    intro n
    have h : ∃ m, ((e m : b) : A) = (e n : A) := ⟨n, rfl⟩
    simp only [c, dif_pos h]
    congr 1
    exact e.injective (Subtype.val_injective h.choose_spec)
  let φ : Module.Dual ℚ_[p] A := B.constr ℚ_[p] (fun t => c (t : A))
  have hφ : ∀ n, φ (e n : A) = ((p : ℚ_[p])⁻¹) ^ n := by
    intro n
    have hmem := Module.Basis.subset_extend (K := ℚ_[p]) hli (e n).2
    have : B ⟨_, hmem⟩ = (e n : A) := Module.Basis.extend_apply_self _ _
    rw [← this, Module.Basis.constr_basis]
    exact hc n
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hf φ).continuousOn
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hp
  obtain ⟨σ, hσ⟩ := hbs (e n).2
  have := hC σ (Set.mem_univ _)
  rw [hσ, hφ n, norm_pow, norm_inv, Padic.norm_p, inv_inv] at this
  linarith

section Equiv
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]

lemma map_Rt (σ : A ≃ₐ[k] A)
    (hσ : ∀ a : A, Coalgebra.comul (R := k) (σ a) =
      TensorProduct.map σ.toLinearMap σ.toLinearMap (Coalgebra.comul (R := k) a))
    (φ : Module.Dual k A) (x : A) :
    σ (Rt φ x) = Rt (φ ∘ₗ σ.symm.toLinearMap) (σ x) := by
  have h : σ.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A =
      (TensorProduct.lid k A).toLinearMap ∘ₗ (φ ∘ₗ σ.symm.toLinearMap).rTensor A ∘ₗ
        TensorProduct.map σ.toLinearMap σ.toLinearMap := by
    ext a b; simp
  have := LinearMap.congr_fun h (Coalgebra.comul (R := k) x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply] at this
  rw [Rt, Rt, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hσ]
  exact this

lemma map_Lt (σ : A ≃ₐ[k] A)
    (hσ : ∀ a : A, Coalgebra.comul (R := k) (σ a) =
      TensorProduct.map σ.toLinearMap σ.toLinearMap (Coalgebra.comul (R := k) a))
    (ψ : Module.Dual k A) (x : A) :
    σ (Lt ψ x) = Lt (ψ ∘ₗ σ.symm.toLinearMap) (σ x) := by
  have h : σ.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A =
      (TensorProduct.rid k A).toLinearMap ∘ₗ (ψ ∘ₗ σ.symm.toLinearMap).lTensor A ∘ₗ
        TensorProduct.map σ.toLinearMap σ.toLinearMap := by
    ext a b; simp
  have := LinearMap.congr_fun h (Coalgebra.comul (R := k) x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply] at this
  rw [Lt, Lt, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hσ]
  exact this

end Equiv
section Hopf
variable {K : Type*} [Field K] {A : Type*} [CommRing A] [HopfAlgebra K A]

lemma antipode_antipode (x : A) :
    HopfAlgebra.antipode K (HopfAlgebra.antipode K x) = x := by
  have h1 : WithConv.toConv (HopfAlgebra.antipodeAlgHom K A) =
      (WithConv.toConv (AlgHom.id K A))⁻¹ :=
    eq_inv_of_mul_eq_one_left AlgHom.antipode_id_cancel
  have h2 : (WithConv.toConv (HopfAlgebra.antipodeAlgHom K A))⁻¹ =
      WithConv.toConv ((HopfAlgebra.antipodeAlgHom K A).comp (HopfAlgebra.antipodeAlgHom K A)) := rfl
  rw [h1, inv_inv] at h2
  have := congrArg (fun f => (WithConv.ofConv f) x) h2
  simpa using this.symm

lemma comul_antipode (x : A) :
    Coalgebra.comul (R := K) (HopfAlgebra.antipode K x) =
      TensorProduct.map (HopfAlgebra.antipode K) (HopfAlgebra.antipode K)
        (TensorProduct.comm K A A (Coalgebra.comul x)) := by
  let i1 : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeLeft
  let i2 : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeRight
  have hmul : WithConv.toConv i1 * WithConv.toConv i2 = WithConv.toConv (Bialgebra.comulAlgHom K A) := by
    rw [AlgHom.convMul_def]
    congr 1
    have : (Algebra.TensorProduct.lmul' K).comp (Algebra.TensorProduct.map i1 i2) =
        AlgHom.id K (A ⊗[K] A) := by
      ext a <;> simp [i1, i2]
    rw [← AlgHom.comp_assoc, this, AlgHom.id_comp]
  have hinv : (WithConv.toConv i1 * WithConv.toConv i2)⁻¹ =
      (WithConv.toConv (Bialgebra.comulAlgHom K A))⁻¹ := by rw [hmul]
  rw [mul_inv_rev (G := WithConv (A →ₐ[K] A ⊗[K] A))] at hinv
  have h3 : (WithConv.toConv (Bialgebra.comulAlgHom K A))⁻¹ =
      WithConv.toConv ((Bialgebra.comulAlgHom K A).comp (HopfAlgebra.antipodeAlgHom K A)) := rfl
  rw [h3, AlgHom.convMul_def] at hinv
  have h4 := congrArg (fun f => (WithConv.ofConv f) x) hinv
  simp only [WithConv.ofConv_toConv, AlgHom.comp_apply] at h4
  have h6 : Coalgebra.comul (R := K) (HopfAlgebra.antipode K x) =
      (Bialgebra.comulAlgHom K A) ((HopfAlgebra.antipodeAlgHom K A) x) := rfl
  rw [h6, ← h4]
  have h5 : (Algebra.TensorProduct.lmul' K).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map (WithConv.ofConv (WithConv.toConv i2)⁻¹)
        (WithConv.ofConv (WithConv.toConv i1)⁻¹)).toLinearMap =
      TensorProduct.map (HopfAlgebra.antipode K) (HopfAlgebra.antipode K) ∘ₗ
        (TensorProduct.comm K A A).toLinearMap := by
    have hi : ∀ f : A →ₐ[K] A ⊗[K] A, WithConv.ofConv (WithConv.toConv f)⁻¹ =
        f.comp (HopfAlgebra.antipodeAlgHom K A) := fun _ => rfl
    ext a b
    simp [i1, i2, hi]
  exact LinearMap.congr_fun h5 (Coalgebra.comul x)

end Hopf

section Assembly
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  {Γ : Type*} [Group Γ]

theorem assemble (ρ : Γ →* (A ≃ₐ[k] A))
    (hcomul : ∀ σ a, Coalgebra.comul (R := k) (ρ σ a) =
      TensorProduct.map (ρ σ).toLinearMap (ρ σ).toLinearMap (Coalgebra.comul (R := k) a))
    (hanti : ∀ σ a, HopfAlgebra.antipode k (ρ σ a) = ρ σ (HopfAlgebra.antipode k a))
    (horb : ∀ a : A, FiniteDimensional k (Submodule.span k (Set.range fun σ => ρ σ a)))
    (s : Finset A) :
    ∃ B : Subalgebra k A, B.FG ∧ (↑s : Set A) ⊆ (B : Set A) ∧
      (∀ b ∈ B, Coalgebra.comul (R := k) b ∈
        LinearMap.range (TensorProduct.map B.val.toLinearMap B.val.toLinearMap)) ∧
      (∀ b ∈ B, HopfAlgebra.antipode k b ∈ B) ∧ (∀ σ : Γ, ∀ b ∈ B, ρ σ b ∈ B) := by
  classical
  let O : Submodule k A := ⨆ t : s, Submodule.span k (Set.range fun σ => ρ σ (t : A))
  have hOfd : FiniteDimensional k O := by
    have := fun t : s => horb (t : A)
    infer_instance
  have hsO : (↑s : Set A) ⊆ O := by
    intro t ht
    exact Submodule.mem_iSup_of_mem (⟨t, ht⟩ : s) (Submodule.subset_span ⟨1, by simp⟩)
  have hOst : ∀ σ, ∀ y ∈ O, ρ σ y ∈ O := by
    intro σ y hy
    have : O ≤ O.comap (ρ σ).toLinearMap := by
      refine iSup_le fun t => ?_
      rw [Submodule.span_le]
      rintro _ ⟨τ, rfl⟩
      show ρ σ (ρ τ t) ∈ O
      exact Submodule.mem_iSup_of_mem t (Submodule.subset_span ⟨σ * τ, by simp [map_mul]⟩)
    exact this hy
  let W : Submodule k A := Submodule.span k (Set.range fun q : Module.Dual k A × Module.Dual k A × O =>
    Rt q.1 (Lt q.2.1 (q.2.2 : A)))
  have hTW : ∀ y ∈ O, Tsp (K := k) y ≤ W := by
    intro y hy
    rw [Tsp, Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact Submodule.subset_span ⟨(q.1, q.2, ⟨y, hy⟩), rfl⟩
  have hOW : O ≤ W := fun y hy => hTW y hy (self_mem_Tsp y)
  have hWfd : FiniteDimensional k W := by
    let b := Module.finBasis k O
    have := fun i => Tsp_fd (K := k) (b i : A)
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ i, Tsp (K := k) (b i : A)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨⟨φ, ψ, y⟩, rfl⟩
    have hy : (y : A) = ∑ i, b.repr y i • (b i : A) := by
      have := congrArg Subtype.val (b.sum_repr y)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    show Rt φ (Lt ψ (y : A)) ∈ _
    rw [hy, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨(φ, ψ), rfl⟩))
  have hWco : ∀ w ∈ W, Coalgebra.comul (R := k) w ∈ TT W W := by
    have : W ≤ (TT W W).comap (Coalgebra.comul (R := k) (A := A)) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨φ, ψ, y⟩, rfl⟩
      exact TT_mono (hTW y y.2) (hTW y y.2) (comul_gen_mem (y : A) φ ψ)
    exact fun w hw => this hw
  have hWst : ∀ σ, ∀ w ∈ W, ρ σ w ∈ W := by
    intro σ
    have : W ≤ W.comap (ρ σ).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨φ, ψ, y⟩, rfl⟩
      show ρ σ (Rt φ (Lt ψ (y : A))) ∈ W
      rw [map_Rt (ρ σ) (hcomul σ), map_Lt (ρ σ) (hcomul σ)]
      exact Submodule.subset_span ⟨(_, _, ⟨ρ σ y, hOst σ y y.2⟩), rfl⟩
    exact fun w hw => this hw
  let V : Submodule k A := W ⊔ W.map (HopfAlgebra.antipode k)
  have hVfd : FiniteDimensional k V := inferInstance
  have hVcases : ∀ v ∈ V, ∃ w1 ∈ W, ∃ w2 ∈ W, v = w1 + HopfAlgebra.antipode k w2 := by
    intro v hv
    obtain ⟨w1, hw1, y, ⟨w2, hw2, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨w1, hw1, w2, hw2, rfl⟩
  have hWV : W ≤ V := le_sup_left
  have hSWV : ∀ w ∈ W, HopfAlgebra.antipode k w ∈ V :=
    fun w hw => (le_sup_right : W.map (HopfAlgebra.antipode k) ≤ V) (Submodule.mem_map_of_mem hw)
  have hVco : ∀ v ∈ V, Coalgebra.comul (R := k) v ∈ TT V V := by
    intro v hv
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hVcases v hv
    rw [map_add]
    refine add_mem (TT_mono hWV hWV (hWco w1 hw1)) ?_
    rw [comul_antipode]
    have h1 : TensorProduct.comm k A A (Coalgebra.comul (R := k) w2) ∈ TT W W :=
      TT_induction (fun u => TensorProduct.comm k A A u ∈ TT W W) (by simp)
        (fun x hx y hy => by simpa using tmul_mem_TT hy hx)
        (fun u v hu hv => by simpa using add_mem hu hv) (hWco w2 hw2)
    refine TT_mono ?_ ?_ (map_mem_TT _ _ h1) <;>
    · rintro _ ⟨w, hw, rfl⟩
      exact hSWV w hw
  have hVS : ∀ v ∈ V, HopfAlgebra.antipode k v ∈ V := by
    intro v hv
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hVcases v hv
    rw [map_add, antipode_antipode]
    exact add_mem (hSWV w1 hw1) (hWV hw2)
  have hVst : ∀ σ, ∀ v ∈ V, ρ σ v ∈ V := by
    intro σ v hv
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hVcases v hv
    rw [map_add]
    refine add_mem (hWV (hWst σ w1 hw1)) ?_
    rw [← hanti]
    exact hSWV _ (hWst σ w2 hw2)
  have hsV : (↑s : Set A) ⊆ V := fun t ht => hWV (hOW (hsO ht))
  let B := Algebra.adjoin k (V : Set A)
  have hVB : ∀ v ∈ V, v ∈ B := fun v hv => Algebra.subset_adjoin hv
  refine ⟨B, ?_, fun t ht => hVB t (hsV ht), ?_, ?_, ?_⟩
  · let bV := Module.finBasis k V
    refine ⟨Finset.univ.image (fun i => (bV i : A)), le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin (bV i).2
    · rw [Algebra.adjoin_le_iff]
      intro v hv
      have hv' : v = ∑ i, bV.repr ⟨v, hv⟩ i • (bV i : A) := by
        have := congrArg Subtype.val (bV.sum_repr ⟨v, hv⟩)
        rw [Submodule.coe_sum] at this
        simpa using this.symm
      rw [hv']
      exact sum_mem fun i _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _
  · intro b hb
    have : B ≤ (Algebra.TensorProduct.map B.val B.val).range.comap (Bialgebra.comulAlgHom k A) := by
      rw [Algebra.adjoin_le_iff]
      intro v hv
      show Coalgebra.comul (R := k) v ∈ (Algebra.TensorProduct.map B.val B.val).range
      exact TT_induction (fun u => u ∈ (Algebra.TensorProduct.map B.val B.val).range) (zero_mem _)
        (fun x hx y hy => ⟨⟨x, hVB x hx⟩ ⊗ₜ ⟨y, hVB y hy⟩, by simp⟩)
        (fun u v hu hv => add_mem hu hv) (hVco v hv)
    obtain ⟨w, hw⟩ := this hb
    exact ⟨w, hw⟩
  · intro b hb
    have : B ≤ B.comap (HopfAlgebra.antipodeAlgHom k A) := by
      rw [Algebra.adjoin_le_iff]
      intro v hv
      exact hVB _ (hVS v hv)
    exact this hb
  · intro σ b hb
    have : B ≤ B.comap (ρ σ).toAlgHom := by
      rw [Algebra.adjoin_le_iff]
      intro v hv
      exact hVB _ (hVst σ v hv)
    exact this hb

end Assembly

end X281

theorem OMA.solution : type_of% @OMA.S_mo_482901.main := by
  intro p _ K _ A _ _ ρ hρ hcont F
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := X281.assemble ρ (fun σ => (hρ σ).1) (fun σ => (hρ σ).2.2)
    (fun a => X281.orbit_fd (fun σ => ρ σ a) (fun φ => hcont a φ)) F
  exact ⟨B, h1, h2, h3, fun b hb => h4 b hb, fun σ b hb => h5 σ b hb⟩
