import OMAStatements.S_arxiv_2204_13202
import Mathlib

namespace OMA.P_arxiv_2204_13202

open scoped TensorProduct

section
variable {k K A : Type*} [Field k] [Field K] [Algebra k K]
    [Ring A] [Algebra K A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the subalgebra of elements with coordinates in K₀ -/
def subalg (K₀ : IntermediateField k K) (b : Module.Basis ι K A)
    (h1 : ∀ l, b.repr 1 l ∈ K₀) (hm : ∀ i j l, b.repr (b i * b j) l ∈ K₀) :
    Subalgebra K₀ A where
  carrier := {x | ∀ l, b.repr x l ∈ K₀}
  mul_mem' := by
    intro x y hx hy l
    have hx' : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    have hy' : y = ∑ i, b.repr y i • b i := (b.sum_repr y).symm
    rw [hx', hy', Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine K₀.sum_mem fun i _ => K₀.sum_mem fun j _ => K₀.mul_mem (K₀.mul_mem (hx i) (hy j)) (hm i j l)
  add_mem' := by
    intro x y hx hy l
    simp only [map_add, Finsupp.add_apply]
    exact K₀.add_mem (hx l) (hy l)
  algebraMap_mem' := by
    intro r l
    have : algebraMap K₀ A r = (r : K) • (1 : A) := by
      rw [Algebra.smul_def, mul_one]; rfl
    simp only [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact K₀.mul_mem r.2 (h1 l)

/-- coordinates in K₀ -/
noncomputable def coordEquiv (K₀ : IntermediateField k K) (b : Module.Basis ι K A)
    (h1 : ∀ l, b.repr 1 l ∈ K₀) (hm : ∀ i j l, b.repr (b i * b j) l ∈ K₀) :
    subalg K₀ b h1 hm ≃ₗ[K₀] (ι → K₀) where
  toFun x := fun l => ⟨b.repr x l, x.2 l⟩
  invFun c := ⟨b.equivFun.symm (fun l => (c l : K)), fun l => by
    have := congrFun (b.equivFun.apply_symm_apply (fun l => (c l : K))) l
    rw [Module.Basis.equivFun_apply] at this
    rw [this]; exact (c l).2⟩
  map_add' x y := by
    funext l; apply Subtype.ext; simp
  map_smul' r x := by
    funext l; apply Subtype.ext
    simp only [RingHom.id_apply, Pi.smul_apply]
    change b.repr ((r : K) • (x : A)) l = (r : K) * b.repr x l
    simp
  left_inv x := by
    apply Subtype.ext
    apply b.equivFun.injective
    simp
  right_inv c := by
    funext l; apply Subtype.ext
    simp [Finsupp.single_apply]

theorem coordEquiv_symm_single (K₀ : IntermediateField k K) (b : Module.Basis ι K A)
    (h1 : ∀ l, b.repr 1 l ∈ K₀) (hm : ∀ i j l, b.repr (b i * b j) l ∈ K₀) (i : ι) :
    (((Module.Basis.ofEquivFun (coordEquiv K₀ b h1 hm)) i : subalg K₀ b h1 hm) : A) = b i := by
  rw [Module.Basis.coe_ofEquivFun]
  change b.equivFun.symm (fun l => ((Function.update (0 : ι → K₀) i 1 l : K₀) : K)) = b i
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext l
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self]
  by_cases h : l = i
  · subst h; simp
  · simp [h]

theorem descent (K₀ : IntermediateField k K) (b : Module.Basis ι K A)
    (h1 : ∀ l, b.repr 1 l ∈ K₀) (hm : ∀ i j l, b.repr (b i * b j) l ∈ K₀) :
    ∃ e : (K ⊗[K₀] subalg K₀ b h1 hm) ≃ₐ[K] A,
      ∀ (x : K) (a : subalg K₀ b h1 hm), e (x ⊗ₜ a) = x • (a : A) := by
  classical
  let b' := Module.Basis.ofEquivFun (coordEquiv K₀ b h1 hm)
  let B := Algebra.TensorProduct.basis K b'
  let f : (K ⊗[K₀] subalg K₀ b h1 hm) →ₐ[K] A :=
    Algebra.TensorProduct.lift (Algebra.ofId K A) (subalg K₀ b h1 hm).val
      (fun x y => by
        rw [Algebra.ofId_apply, Subalgebra.coe_val]
        exact Algebra.commute_algebraMap_left x (y : A))
  have hf : ∀ (x : K) (a : subalg K₀ b h1 hm), f (x ⊗ₜ a) = x • (a : A) := by
    intro x a
    simp only [f]
    rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
    rfl
  have hlin : f.toLinearMap = (B.equiv b (Equiv.refl ι)).toLinearMap := by
    refine B.ext (fun i => ?_)
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, AlgHom.toLinearMap_apply]
    show f (Algebra.TensorProduct.basis K b' i) = b i
    rw [Algebra.TensorProduct.basis_apply, hf, one_smul]
    exact coordEquiv_symm_single K₀ b h1 hm i
  have hbij : Function.Bijective f := by
    have : (f : _ → A) = B.equiv b (Equiv.refl ι) := by
      funext x; exact LinearMap.congr_fun hlin x
    rw [this]; exact (B.equiv b _).bijective
  exact ⟨AlgEquiv.ofBijective f hbij, fun x a => hf x a⟩

end

theorem solution_main : type_of% @OMA.S_arxiv_2204_13202.main := by
  intro k K A _ _ _ _ _ _ S
  classical
  let b := Module.finBasis K A
  let T : Finset K :=
    Finset.univ.image (fun l => b.repr 1 l) ∪
      ((Finset.univ : Finset (_ × _ × _)).image
        (fun p => b.repr (b p.1 * b p.2.1) p.2.2) ∪
      S.biUnion (fun s => Finset.univ.image (fun l => b.repr s l)))
  let K₀ := IntermediateField.adjoin k (T : Set K)
  have hT : ∀ t ∈ T, t ∈ K₀ := fun t ht => IntermediateField.subset_adjoin k _ ht
  have h1 : ∀ l, b.repr 1 l ∈ K₀ := fun l => hT _ (by simp [T])
  have hm : ∀ i j l, b.repr (b i * b j) l ∈ K₀ := fun i j l => hT _ (by
    refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_image.2 ⟨(i, j, l), Finset.mem_univ _, rfl⟩)
  refine ⟨K₀, IntermediateField.fg_adjoin_finset T, subalg K₀ b h1 hm, ?_, descent K₀ b h1 hm⟩
  intro s hs l
  apply hT
  refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩

end OMA.P_arxiv_2204_13202

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main :=
  OMA.P_arxiv_2204_13202.solution_main
