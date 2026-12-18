import OMAStatements.S_mo_488846

open CategoryTheory OMA.MO488846Exit OMA.Orbit488846
open scoped unitInterval

namespace OMA.P_mo_488846

universe u v
variable {X : Type u} {P : Type v} [TopologicalSpace X] [PartialOrder P]
variable {label : X → P}

abbrev Q (label : X → P) := CategoryTheory.Quotient.functor (ExitRel label)

lemma reduceWord {a b : Vertex label} (f : pointAsWord a ⟶ pointAsWord b) :
    ∃ p : a ⟶ b, (Q label).map f = (Q label).map (edge p) := by
  apply Paths.induction (P := fun {a b} f =>
    ∃ p : @Quiver.Hom (Vertex label) _ a b,
      (Q label).map f = (Q label).map (edge p))
  · intro a
    exact ⟨constantPath a, (CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.constant a)).symm⟩
  · intro a b c f q hf
    obtain ⟨p, hp⟩ := hf
    refine ⟨joinPath p q, ?_⟩
    change (Q label).map (f ≫ edge q) = _
    rw [Functor.map_comp, hp]
    exact ((Q label).map_comp (edge p) (edge q)).symm.trans
      (CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.join p q))

lemma cancelEdge {a b : Vertex label} (p : a ⟶ b) (q : b ⟶ a)
    (hq : q.val = p.val.symm) (h : ∀ t, label (p.val t) = label a.point) :
    (Q label).map (edge p) ≫ (Q label).map (edge q) = 𝟙 _ := by
  let H : (constantPath a).val.Homotopy (joinPath p q).val :=
    (Path.Homotopy.reflTransSymm p.val).cast rfl (by change _ = p.val.trans q.val; rw [hq])
  have hm : ∀ t, Monotone (label ∘ H.eval t) := by
    intro t s r _
    change label (p.val _) ≤ label (p.val _)
    rw [h, h]
  rw [← Functor.map_comp, CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.join p q),
    ← CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.homotopy (constantPath a) (joinPath p q) H hm),
    CategoryTheory.Quotient.sound (ExitRel label) (ExitRel.constant a)]
  exact (Q label).map_id (pointAsWord a)

lemma loopIso (a : Vertex label) (p : a ⟶ a) : IsIso ((Q label).map (edge p)) := by
  have h : ∀ t, label (p.val t) = label a.point := by
    intro t
    have h₁ := p.property (unitInterval.nonneg' (t := t))
    have h₂ := p.property (unitInterval.le_one' (t := t))
    simp only [Function.comp_apply, Path.source, Path.target] at h₁ h₂
    exact le_antisymm h₂ h₁
  let q : a ⟶ a := ⟨p.val.symm, by
    intro s t _
    change label (p.val _) ≤ label (p.val _)
    rw [h, h]⟩
  refine ⟨(Q label).map (edge q), cancelEdge p q rfl h, ?_⟩
  exact cancelEdge q p (Path.symm_symm p.val).symm (fun t => h _)

lemma exitEndIso (a : Exit label) (f : a ⟶ a) : IsIso f := by
  obtain ⟨a⟩ := a
  obtain ⟨g, rfl⟩ := (Q label).map_surjective f
  obtain ⟨p, hp⟩ := reduceWord (a := a) (b := a) g
  exact Eq.mpr (congrArg (fun z => IsIso z) hp) (loopIso a p)

abbrev G := Equiv.Perm ℤ
def H : Subgroup G := fixingSubgroup G (Set.Ici (0 : ℤ))

lemma memH (g : G) : g ∈ H ↔ ∀ n : ℤ, 0 ≤ n → g n = n :=
  mem_fixingSubgroup_iff G

def shift : G where
  toFun n := n + 1
  invFun n := n - 1
  left_inv n := by change n + 1 - 1 = n; omega
  right_inv n := by change n - 1 + 1 = n; omega

lemma conjMem (g : G) (hg : g ∈ H) : shift⁻¹ * g * shift ∈ H := by
  apply (memH _).2
  intro n hn
  change g (n + 1) - 1 = n
  rw [(memH g).1 hg (n + 1) (by omega)]
  omega

def step : G ⧸ H → G ⧸ H :=
  Quotient.lift (fun g : G => (QuotientGroup.mk (g * shift) : G ⧸ H)) (by
    intro a b hab
    apply QuotientGroup.eq.mpr
    have hab' : a⁻¹ * b ∈ H := (QuotientGroup.eq.mp (Quotient.sound hab))
    have hh := conjMem _ hab'
    simpa only [mul_inv_rev, mul_assoc] using hh)

def orbitEnd : @Quiver.Hom (OrbitCategory G) _ H H :=
  InducedCategory.homMk (F := @cosetAction G _) {
    hom := ↾step
    comm := by
      intro g
      ext x
      induction x using QuotientGroup.induction_on with
      | _ a =>
        change (QuotientGroup.mk ((g * a) * shift) : G ⧸ H) = QuotientGroup.mk (g * (a * shift))
        rw [mul_assoc] }

lemma stepNotInj : ¬ Function.Injective step := by
  intro hi
  let k : G := Equiv.swap (-1 : ℤ) 0
  have hk : k ∉ H := by
    intro hh
    have he := (memH k).mp hh 0 le_rfl
    simp [k] at he
  have hc : shift⁻¹ * k * shift ∈ H := by
    apply (memH _).2
    intro n hn
    change k (n + 1) - 1 = n
    rw [show k (n + 1) = n + 1 from Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    omega
  apply hk
  have he : step (QuotientGroup.mk (1 : G)) = step (QuotientGroup.mk k) := by
    change (QuotientGroup.mk (1 * shift) : G ⧸ H) = QuotientGroup.mk (k * shift)
    apply QuotientGroup.eq.mpr
    simpa only [one_mul, mul_assoc] using hc
  simpa using QuotientGroup.eq.mp (hi he)

lemma orbitEndNotIso : ¬ IsIso orbitEnd := by
  intro h
  let F := inducedFunctor (@cosetAction G _) ⋙ Action.forget (Type) G
  have hi : IsIso (F.map orbitEnd) := inferInstance
  exact stepNotInj ((isIso_iff_bijective (F.map orbitEnd)).mp hi).1

end OMA.P_mo_488846

open OMA.P_mo_488846

theorem OMA.solution : type_of% @OMA.S_mo_488846.main := by
  intro X P _ _ label _
  constructor
  intro E
  have : IsIso (E.functor.map orbitEnd) := exitEndIso _ _
  exact orbitEndNotIso (isIso_of_reflects_iso orbitEnd E.functor)
