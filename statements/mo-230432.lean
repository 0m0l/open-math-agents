import Mathlib

/-!
# extending local systems on a neighbourhood

Source: https://mathoverflow.net/questions/230432
Credit: @qadmium
Conventions: finite locally free ℤ_ℓ systems, with ℓ invertible as in the same author's companion question https://mathoverflow.net/questions/230400. Rank may vary across components. Level i represents reduction modulo ℓ^(i+1). Finite locally constant sheaves of sets are represented by finite étale schemes (Stacks 03RV); the module and transition maps are natural operations on their points, with geometric fibers in compatible bases (03UL). The affine pair has the universal henselization (0EM7). The pullback square identifies the entire closed fiber over S, and one neighborhood must work for the tower. The remark about regular immersions is not an assumption.
-/

namespace OMA.S_mo_230432

open CategoryTheory AlgebraicGeometry

universe u

noncomputable abbrev Base (A : Type u) [CommRing A] := Spec (CommRingCat.of A)

def IsHenselization {A H : Type u} [CommRing A] [CommRing H]
    (I : Ideal A) (u₀ : A →+* H) : Prop :=
  HenselianRing H (I.map u₀) ∧
  ∀ (B : Type u) [CommRing B] (J : Ideal B), HenselianRing B J →
    ∀ f : A →+* B, I.map f ≤ J →
      ∃! g : H →+* B, g.comp u₀ = f ∧ (I.map u₀).map g ≤ J

abbrev Sections {X : Scheme.{u}} (V : Over X) {T : Scheme.{u}} (t : T ⟶ X) :=
  {s : T ⟶ V.left // s ≫ V.hom = t}

def restrict {X Y T : Scheme.{u}} {V : Over X} {t : T ⟶ X}
    (a : Y ⟶ T) (s : Sections V t) : Sections V (a ≫ t) :=
  ⟨a ≫ s.val, by rw [Category.assoc, s.property]⟩

structure Tower (X : Scheme.{u}) where
  cover : ℕ → Over X
  sum : ∀ i {T : Scheme.{u}} (t : T ⟶ X), Sections (cover i) t →
    Sections (cover i) t → Sections (cover i) t
  down : ∀ i {T : Scheme.{u}} (t : T ⟶ X), Sections (cover (i+1)) t → Sections (cover i) t

def LocalSystem {X : Scheme.{u}} (ℓ : ℕ) (F : Tower X) : Prop :=
  (∀ i, IsFinite (F.cover i).hom ∧ Etale (F.cover i).hom) ∧
  (∀ i {T T' : Scheme.{u}} (t : T ⟶ X) (a : T' ⟶ T),
    (∀ x y, restrict a (F.sum i t x y) =
      F.sum i (a ≫ t) (restrict a x) (restrict a y)) ∧
    (∀ x, restrict a (F.down i t x) = F.down i (a ≫ t) (restrict a x))) ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Base K ⟶ X),
    ∃ r : ℕ, ∃ b : ∀ i, Sections (F.cover i) t ≃ (Fin r → ZMod (ℓ^(i+1))),
      ∀ i, (∀ x y, b i (F.sum i t x y) = b i x + b i y) ∧
        ∀ x j, b i (F.down i t x) j = ((b (i+1) x j).val : ZMod (ℓ^(i+1)))

def ComesFrom {X U : Scheme.{u}} (a : X ⟶ U) (F : Tower X) (G : Tower U) : Prop :=
  ∃ e : ∀ i {T : Scheme.{u}} (t : T ⟶ X),
      Sections (F.cover i) t ≃ Sections (G.cover i) (t ≫ a),
    ∀ i {T : Scheme.{u}} (t : T ⟶ X),
      (∀ x y, e i t (F.sum i t x y) = G.sum i (t ≫ a) (e i t x) (e i t y)) ∧
      (∀ x, e i t (F.down i t x) = G.down i (t ≫ a) (e (i+1) t x)) ∧
      ∀ {T' : Scheme.{u}} (b : T' ⟶ T) x,
        (e i (b ≫ t) (restrict b x)).val = b ≫ (e i t x).val

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ), ℓ.Prime → ℓ ≠ ringChar k →
      ∀ (A : Type u) [CommRing A] (f : k →+* A), f.FiniteType →
        ∀ (I : Ideal A) (H : Type u) [CommRing H] (u₀ : A →+* H),
          IsHenselization I u₀ →
          ∀ r : H →+* A ⧸ I, r.comp u₀ = Ideal.Quotient.mk I →
            ∀ F : Tower (Base H), LocalSystem ℓ F →
              ∃ (U : Scheme.{u}) (p : U ⟶ Base A) (a : Base H ⟶ U),
                Etale p ∧ a ≫ p = Spec.map (CommRingCat.ofHom u₀) ∧
                IsPullback (Spec.map (CommRingCat.ofHom r) ≫ a) (𝟙 (Base (A ⧸ I)))
                  p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ∧
                ∃ G : Tower U, LocalSystem ℓ G ∧ ComesFrom a F G := by
  sorry

end OMA.S_mo_230432
