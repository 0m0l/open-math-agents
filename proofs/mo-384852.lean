import OMAStatements.S_mo_384852

open OMA.S_mo_384852
open CategoryTheory

namespace OMA.P_mo_384852

universe w u v
variable {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C]
variable {act : Γ → C ⥤ C} {μ : ∀ s t : Γ, act t ⋙ act s ≅ act (s * t)}
variable {x : C} {φ : ∀ s : Γ, (act s).obj x ⟶ x}

noncomputable def fromCocycle (hφ : IsDescentDatum act μ x φ) (a : Cocycle act x φ) :
    Fibre act μ x := by
  refine ⟨⟨⟨x, fun s => φ s ≫ a.1 s⟩, ?_⟩, ⟨𝟙 x⟩⟩
  intro s t
  dsimp
  rw [← Category.assoc, hφ s t, a.2 s t]
  simp [twist, Category.assoc, Functor.map_comp]

lemma compatible (hφ : IsDescentDatum act μ x φ) (a b : Cocycle act x φ) :
    Cohomologous act x φ a b ↔
      DescentIso act μ (fromCocycle hφ a).1 (fromCocycle hφ b).1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun s => ?_⟩
    change (φ s ≫ a.1 s) ≫ c = (act s).map c ≫ φ s ≫ b.1 s
    rw [hc s]
    simp [twist, Category.assoc]
  · rintro ⟨c, hc⟩
    change x ⟶ x at c
    refine ⟨c, fun s => ?_⟩
    change ∀ s, (φ s ≫ a.1 s) ≫ c = (act s).map c ≫ φ s ≫ b.1 s at hc
    apply (cancel_epi ((act s).map c ≫ φ s)).1
    calc
      _ = (φ s ≫ a.1 s) ≫ c := by rw [Category.assoc]; exact (hc s).symm
      _ = _ := by simp [twist, Category.assoc]

lemma fibreEquivalence : Equivalence
    (fun d d' : Fibre act μ x => DescentIso act μ d.1 d'.1) := by
  constructor
  · intro d
    exact ⟨𝟙 _, fun s => by simp⟩
  · intro d e
    rintro ⟨g, hg⟩
    refine ⟨inv g, fun s => ?_⟩
    rw [Functor.map_inv]
    calc
      _ = inv ((act s).map g) ≫ ((act s).map g ≫ e.1.1.2 s) ≫ inv g := by simp
      _ = _ := by rw [← hg s]; simp
  · intro d e f
    rintro ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g ≫ h, fun s => ?_⟩
    rw [← Category.assoc, hg s, Category.assoc, hh s, Functor.map_comp, Category.assoc]

lemma transportDatum {y : C} {ψ : ∀ s : Γ, (act s).obj y ⟶ y}
    (hψ : IsDescentDatum act μ y ψ) (g : y ⟶ x) :
    IsDescentDatum act μ x (fun s => inv ((act s).map g) ≫ ψ s ≫ g) := by
  intro s t
  dsimp
  have hn := (μ s t).hom.naturality g
  change (act s).map ((act t).map g) ≫ (μ s t).hom.app x =
      (μ s t).hom.app y ≫ (act (s * t)).map g at hn
  apply (cancel_epi ((act s).map ((act t).map g))).1
  calc
    _ = (μ s t).hom.app y ≫ ψ (s * t) ≫ g := by
      rw [← Category.assoc, hn]
      simp
    _ = ((act s).map (ψ t) ≫ ψ s) ≫ g := by
      rw [← Category.assoc, hψ s t]
    _ = _ := by simp [Functor.map_comp, Functor.map_inv, Category.assoc]

noncomputable def toCocycle (hφ : IsDescentDatum act μ x φ)
    {ψ : ∀ s : Γ, (act s).obj x ⟶ x} (hψ : IsDescentDatum act μ x ψ) :
    Cocycle act x φ := by
  refine ⟨fun s => inv (φ s) ≫ ψ s, fun s t => ?_⟩
  apply (cancel_epi ((μ s t).hom.app x ≫ φ (s * t))).1
  calc
    _ = (μ s t).hom.app x ≫ ψ (s * t) := by simp
    _ = (act s).map (ψ t) ≫ ψ s := hψ s t
    _ = _ := by rw [hφ s t]; simp [twist, Functor.map_comp, Functor.map_inv, Category.assoc]

end OMA.P_mo_384852

open OMA.P_mo_384852

theorem OMA.solution : type_of% @OMA.S_mo_384852.main := by
  intro Γ _ C _ act μ x φ hφ
  classical
  let F : Quot (Cohomologous act x φ) →
      Quot (fun d d' : Fibre act μ x => DescentIso act μ d.1 d'.1) :=
    Quot.lift (fun a => Quot.mk _ (fromCocycle hφ a))
      (fun a b h => Quot.sound ((compatible hφ a b).1 h))
  have hf : Function.Bijective F := by
    constructor
    · intro a b h
      induction a using Quot.inductionOn with
      | _ a =>
        induction b using Quot.inductionOn with
        | _ b =>
          apply Quot.sound
          apply (compatible hφ a b).2
          exact (fibreEquivalence.eqvGen_iff).1 (Quot.eqvGen_exact h)
    · intro d
      induction d using Quot.inductionOn with
      | _ d =>
        obtain ⟨g⟩ := d.2
        let a := toCocycle hφ (transportDatum d.1.2 g)
        refine ⟨Quot.mk _ a, ?_⟩
        apply Eq.symm
        apply Quot.sound
        refine ⟨g, fun s => ?_⟩
        change d.1.1.2 s ≫ g = (act s).map g ≫ φ s ≫
          inv (φ s) ≫ inv ((act s).map g) ≫ d.1.1.2 s ≫ g
        simp
  refine ⟨(Equiv.ofBijective F hf).symm, fun a ha => ?_⟩
  apply (Equiv.ofBijective F hf).injective
  rw [Equiv.apply_symm_apply]
  change Quot.mk _ _ = Quot.mk _ (fromCocycle hφ a)
  apply Quot.sound
  refine ⟨𝟙 x, fun s => ?_⟩
  change φ s ≫ 𝟙 x = (act s).map (𝟙 x) ≫ φ s ≫ a.1 s
  simp [ha]
