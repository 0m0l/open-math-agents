import OMAStatements.S_mo_257042
import Mathlib.Algebra.DirectSum.Module

open OMA.S_mo_257042

namespace CornerCharacterization

theorem mem_fixed {B : Type} [Ring B] {p x : B} (hp : p*p=p) :
    x ∈ Ideal.span {p} ↔ x*p=x := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a,rfl⟩
    rw [mul_assoc,hp]
  · intro h
    exact ⟨x,h⟩

theorem chain_iff_factor {B : Type} [Ring B] {p : B} (hp : p*p=p) :
    idealChain p ↔ ∀ x y : B, x*p=x → y*p=y →
      (∃ a : B, a*x=y) ∨ (∃ a : B, a*y=x) := by
  constructor
  · intro h x y hx hy
    rcases h (Ideal.span {x}) (Ideal.span {y})
        (by simpa only [Ideal.span_singleton_le_iff_mem] using (mem_fixed hp).mpr hx)
        (by simpa only [Ideal.span_singleton_le_iff_mem] using (mem_fixed hp).mpr hy) with hxy | hyx
    · exact Or.inr (Ideal.mem_span_singleton'.mp (hxy (Ideal.mem_span_singleton_self x)))
    · exact Or.inl (Ideal.mem_span_singleton'.mp (hyx (Ideal.mem_span_singleton_self y)))
  · intro h I J hI hJ
    classical
    by_cases hij : I ≤ J
    · exact Or.inl hij
    obtain ⟨x,hxi,hxj⟩ := SetLike.not_le_iff_exists.mp hij
    right
    intro y hy
    rcases h x y ((mem_fixed hp).mp (hI hxi)) ((mem_fixed hp).mp (hJ hy)) with ⟨a,rfl⟩ | ⟨a,hax⟩
    · exact I.mul_mem_left a hxi
    · exact False.elim (hxj (hax ▸ J.mul_mem_left a hy))

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

theorem leftFactor [Module.Injective R M] (f g : Module.End R M) :
    (∃ h : Module.End R M, h*f=g) ↔ LinearMap.ker f ≤ LinearMap.ker g := by
  constructor
  · rintro ⟨h,rfl⟩
    exact LinearMap.ker_le_ker_comp f h
  · intro hker
    let onRange := ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
    obtain ⟨h, hh⟩ := Module.Injective.out (LinearMap.range f).subtype
      (LinearMap.range f).subtype_injective onRange
    refine ⟨h, LinearMap.ext fun x ↦ ?_⟩
    simpa [onRange] using hh ⟨f x, f.mem_range_self x⟩

theorem rightFactor [Module.Projective R M] (f g : Module.End R M) :
    (∃ h : (Module.End R M)ᵐᵒᵖ, h * MulOpposite.op f = MulOpposite.op g) ↔
      LinearMap.range g ≤ LinearMap.range f := by
  constructor
  · rintro ⟨h,hh⟩
    have heq : f.comp h.unop = g := congrArg MulOpposite.unop hh
    rw [← heq]
    exact LinearMap.range_comp_le_range ..
  · intro hgf
    let toRange := (Submodule.inclusion hgf).comp g.rangeRestrict
    obtain ⟨h, hh⟩ := Module.projective_lifting_property f.rangeRestrict toRange
      f.surjective_rangeRestrict
    refine ⟨MulOpposite.op h, congrArg MulOpposite.op (LinearMap.ext fun x ↦ ?_)⟩
    exact congrArg Subtype.val (DFunLike.congr_fun hh x)

theorem criterion [Module.Projective R M] [Module.Injective R M] :
    nakayama (Module.End R M) ↔ imageKernelTest R M := by
  constructor
  · intro hn p hp
    obtain ⟨hl,hr⟩ := hn p hp
    constructor
    · intro f g hf hg
      have h := (chain_iff_factor (p := MulOpposite.op p) (congrArg MulOpposite.op hp.2.1)).mp hr
        (MulOpposite.op f) (MulOpposite.op g) (congrArg MulOpposite.op hf) (congrArg MulOpposite.op hg)
      exact (h.imp (rightFactor f g).mp (rightFactor g f).mp).symm
    · intro f g hf hg
      exact ((chain_iff_factor hp.2.1).mp hl f g hf hg).imp (leftFactor f g).mp (leftFactor g f).mp
  · intro ht p hp
    obtain ⟨hr,hl⟩ := ht p hp
    constructor
    · apply (chain_iff_factor hp.2.1).mpr
      intro f g hf hg
      exact (hl f g hf hg).imp (leftFactor f g).mpr (leftFactor g f).mpr
    · apply (chain_iff_factor (p := MulOpposite.op p) (congrArg MulOpposite.op hp.2.1)).mpr
      intro f g hf hg
      have h := hr f.unop g.unop (congrArg MulOpposite.unop hf) (congrArg MulOpposite.unop hg)
      exact h.symm.imp (rightFactor f.unop g.unop).mpr (rightFactor g.unop f.unop).mpr

theorem vertex_projective {A : Type} [Ring A] {a : A} (ha : a*a=a) :
    Module.Projective Aᵐᵒᵖ (vertexModule a) := by
  let t := LinearMap.mulRight Aᵐᵒᵖ (MulOpposite.op a)
  apply Module.Projective.of_split (LinearMap.range t).subtype t.rangeRestrict
  apply LinearMap.ext
  rintro ⟨_,x,rfl⟩
  apply Subtype.ext
  change (x * MulOpposite.op a) * MulOpposite.op a = x * MulOpposite.op a
  rw [mul_assoc, show MulOpposite.op a * MulOpposite.op a = MulOpposite.op a from congrArg MulOpposite.op ha]

end CornerCharacterization

theorem OMA.solution : type_of% @OMA.S_mo_257042.main := by
  intro K A _ _ _ _ n e q h
  classical
  let := Fintype.ofFinite (chosen e)
  let (i : chosen e) : Module.Projective Aᵐᵒᵖ (vertexModule (e i.val)) :=
    CornerCharacterization.vertex_projective (h.1.idem i.val)
  let (i : chosen e) : Module.Injective Aᵐᵒᵖ (vertexModule (e i.val)) := i.property
  let : Module.Injective Aᵐᵒᵖ (basicSum e) :=
    Module.Injective.pi Aᵐᵒᵖ (fun i : chosen e ↦ vertexModule (e i.val))
  let : Module.Projective Aᵐᵒᵖ (basicSum e) :=
    Module.Projective.of_equiv' (DirectSum.linearEquivFunOnFintype
      Aᵐᵒᵖ (chosen e) (fun i ↦ vertexModule (e i.val)))
  exact CornerCharacterization.criterion
