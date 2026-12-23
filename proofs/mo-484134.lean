import OMAStatements.S_mo_484134
import Mathlib.Data.Matrix.Basis

/- Crux: singleton projections have zero common annihilator. At each
output coordinate one survives. Multiplying by this projection forces
the whole character to be evaluation there. Naturality recovers the
map on compact probes, including all nonconstant families. -/

open OMA.S_mo_484134 CategoryTheory Opposite
open scoped ENNReal Matrix.Norms.L2Operator Classical
noncomputable section
namespace Atomic
universe w
variable {I J : Type*} {A : Type*} [CStarAlgebra A]

def spike (i : I) (a : A) : B I A := lp.single ∞ i a

lemma here (i : I) (a : A) : spike i a i = a := lp.single_apply_self _ _ _
lemma away (a : A) {i j : I} (h : j ≠ i) : spike i a j = 0 := lp.single_apply_ne _ _ _ h

lemma applyAt {x y : B I A} (h : x = y) (i : I) : x i = y i :=
  congrArg (fun z : B I A => z i) h

lemma detects {U : Set (B I A)} (h : Detect U) (i : I) (x : A)
    (hx : ∀ a ∈ U, x * a i = 0) : x = 0 := by
  have E : spike i x = 0 := by
    apply h
    intro a ha
    apply lp.ext
    funext j
    change spike i x j * a j = 0
    by_cases he : j = i
    · subst j
      rw [here,hx a ha]
    · rw [away x he,zero_mul]
  exact (here i x).symm.trans (applyAt E i)

lemma pulls [NormOneClass A] (f : I → J) : Normal (pb (A := A) f) := by
  intro U h x hx
  apply lp.ext
  funext i
  exact detects h (f i) (x i) fun a ha => applyAt (hx _ ⟨a,ha,rfl⟩) i

lemma separates {x y : J} (h : ∀ b : Z J, b x = b y) : x = y := by
  by_contra hn
  have hh := h (spike x (1:ℂ))
  rw [here,away _ (Ne.symm hn)] at hh
  exact one_ne_zero hh

lemma faithful {f g : I → J} (e : pb (A := ℂ) f = pb g) : f = g := by
  funext i
  exact separates fun b => applyAt (DFunLike.congr_fun e b) i

lemma classify (F : Z J →⋆ₐ[ℂ] Z I) : Normal F ↔ ∃! f : I → J, F = pb f := by
  constructor
  · intro hn
    let δ : J → Z J := fun j => spike j 1
    have H : Detect (Set.range δ) := by
      intro x hx
      apply lp.ext
      funext j
      have e : x j * spike j (1:ℂ) j = 0 := applyAt (hx _ ⟨j,rfl⟩) j
      rwa [here,mul_one] at e
    have alive (i : I) : ∃ j, F (δ j) i ≠ 0 := by
      by_contra! h
      apply (one_ne_zero : (1:ℂ) ≠ 0)
      apply detects (hn _ H) i (1:ℂ)
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      rw [h,one_mul]
    choose f hf using alive
    have he : F = pb f := by
      apply StarAlgHom.ext
      intro b
      apply lp.ext
      funext i
      have h : b * δ (f i) = b (f i) • δ (f i) := by
        apply lp.ext
        funext j
        change b j * spike (f i) (1:ℂ) j = b (f i) * spike (f i) (1:ℂ) j
        by_cases e : j = f i
        · rw [e]
        · rw [away _ e,mul_zero,mul_zero]
      have m := congrArg F h
      rw [map_mul,map_smul] at m
      exact mul_right_cancel₀ (hf i) (applyAt m i)
    exact ⟨f,he,fun _ e => faithful (e.symm.trans he)⟩
  · rintro ⟨f,rfl,_⟩
    exact pulls f

lemma dual (X Y : CondensedSet.{w}) (F : Maps X Y) : Compatible X Y F ↔
    ∃! f : X ⟶ Y, ∀ S, F S = pb (f.hom.app (op S)) := by
  constructor
  · rintro ⟨hn,hc⟩
    choose g hg using fun S => ((classify (F S)).mp (hn S)).exists
    have h (S T : CompHaus.{w}) (i : S ⟶ T) (x : Sec X T) :
        g S (X.obj.map i.op x) = Y.obj.map i.op (g T x) := by
      apply separates
      intro b
      have H := hc S T i b
      rw [hg S,hg T] at H
      exact applyAt H.symm x
    let f : X ⟶ Y :=
      ⟨{ app := fun S => TypeCat.ofHom (g S.unop)
         naturality := by
           intro S T i
           ext x
           exact h T.unop S.unop i.unop x }⟩
    refine ⟨f,hg,?_⟩
    intro k hk
    apply Condensed.hom_ext
    intro S
    ext x
    exact congrFun (faithful ((hk S.unop).symm.trans (hg S.unop))) x
  · rintro ⟨f,hf,_⟩
    refine ⟨fun S => by rw [hf S]; exact pulls _,?_⟩
    intro S T i b
    rw [hf S,hf T]
    apply lp.ext
    funext x
    have h : f.hom.app (op S) (X.obj.map i.op x) =
        Y.obj.map i.op (f.hom.app (op T) x) :=
      ConcreteCategory.congr_hom (f.hom.naturality i.op) x
    exact congrArg b h.symm

lemma noncomm (i : I) : ∃ a b : B I Mat, a*b ≠ b*a := by
  let a : Mat := Matrix.single 0 1 1
  let b : Mat := Matrix.single 1 0 1
  refine ⟨spike i a,spike i b,?_⟩
  intro h
  have H : spike i a i * spike i b i = spike i b i * spike i a i := applyAt h i
  rw [here,here] at H
  have v := congrArg (fun m : Mat => m 0 0) H
  simp [a,b] at v

end Atomic

theorem OMA.solution : type_of% @OMA.S_mo_484134.main := by
  refine ⟨?_,fun _ _ _ _ _ => Atomic.pulls,fun _ _ => Atomic.classify,Atomic.dual,?_⟩
  · intro A D E _ _ _ _ _ _ f g hf hg U h
    rw [Set.image_comp]
    exact hg _ (hf _ h)
  · rintro I ⟨i⟩
    exact Atomic.noncomm i
