import Mathlib

/-!
# A generalization of Siegel property

Golden Wave, https://mathoverflow.net/questions/278597

Question 2 fixes a reductive group over the rationals, an arithmetic subgroup,
and an ambient Siegel set. It asks whether every reductive rational subgroup has
a Siegel set whose left translates by arithmetic elements meet the ambient set
for only finitely many such elements.

For the reductive groups over the rationals in Question 2, we use a common faithful
matrix realization. Algebraicity and connectedness are tested on complex points,
and rational and real points use entrywise scalar extension. Arithmetic means
commensurable with the integral points in this realization.

For the Siegel sets in Question 2, we use the normal Siegel triples in Section 2.B
of Orr, https://arxiv.org/abs/1609.01315, the paper discussed in the comments.
The Cartan involution is realized by inverse adjoint for a positive definite form,
as in Section A of Orr and Schnell. The Levi factor in the triple is the centralizer
of the split torus in the parabolic. For the anisotropic factor we take the real
identity component of the common kernel of the rational characters of the parabolic
restricted to this Levi factor.
The chamber inequalities use the simple positive weights on the Lie algebra of
the unipotent radical. The compact factor is nonempty, as in the convention of
Orr and Schnell, Section B, https://www.math.stonybrook.edu/~cschnell/pdf/papers/correction.pdf.
In particular, the split torus in that example has its full real point group as its
Siegel set. The maximal compact subgroups in the two triples are chosen independently,
as Question 2 fixes the ambient Siegel set before asking for a subgroup Siegel set.

For a control, exact rational matrix arithmetic checked the torus from Section B
in SL₂ with the standard ambient Siegel set, unipotent parameter in [-1, 1],
chamber threshold 1, and arithmetic subgroup SL₂(ℤ). For k from 2 to 10 the translation with upper-right entry k² − 1
took the torus element with diagonal k, 1/k to the diagonal matrix itself.
The check compared the full matrix products, verified determinant one, and
confirmed chamber membership and distinct translations.

Not stated here: Proposition 1 is background and Question 2 is the claim to be tested.
-/

namespace OMA.S_mo_278597

open Filter Matrix Pointwise
open scoped Matrix.Norms.Elementwise Topology

abbrev Mat (n : ℕ) (k : Type*) := Matrix (Fin n) (Fin n) k

abbrev LinGroup (n : ℕ) (k : Type*) [CommRing k] :=
  Matrix.GeneralLinearGroup (Fin n) k

abbrev Equation (n : ℕ) (k : Type*) [CommRing k] :=
  MvPolynomial (Option (Fin n × Fin n)) k

def coordinates {n : ℕ} (g : LinGroup n ℂ) :
    Option (Fin n × Fin n) → ℂ
  | none => (g⁻¹ : LinGroup n ℂ).val.det
  | some (i, j) => g.val i j

def DefinedOver {n : ℕ} (k : Type*) [Field k] [Algebra k ℂ]
    (s : Set (LinGroup n ℂ)) : Prop :=
  ∃ equations : Set (Equation n k),
    s = {g | ∀ f ∈ equations, f.eval₂ (algebraMap k ℂ) (coordinates g) = 0}

def ZariskiConnected {n : ℕ} (s : Set (LinGroup n ℂ)) : Prop :=
  ∀ a b : Set (LinGroup n ℂ),
    DefinedOver ℂ a → DefinedOver ℂ b → s ⊆ a ∪ b →
      Disjoint (s ∩ a) (s ∩ b) → s ⊆ a ∨ s ⊆ b

def points {n : ℕ} (k : Type*) [Field k] [Algebra k ℂ]
    (G : Subgroup (LinGroup n ℂ)) : Subgroup (LinGroup n k) :=
  G.comap (Matrix.GeneralLinearGroup.map (algebraMap k ℂ))

def IsUnipotent {n : ℕ} (g : LinGroup n ℂ) : Prop :=
  (g.val - 1) ^ n = 0

def IsNormalIn {n : ℕ} (U G : Subgroup (LinGroup n ℂ)) : Prop :=
  U ≤ G ∧ ∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U

def IsUnipotentRadical {n : ℕ} (U G : Subgroup (LinGroup n ℂ)) : Prop :=
  IsGreatest {V : Subgroup (LinGroup n ℂ) | DefinedOver ℂ (V : Set (LinGroup n ℂ)) ∧
    ZariskiConnected (V : Set (LinGroup n ℂ)) ∧
    IsNormalIn V G ∧ ∀ v ∈ V, IsUnipotent v} U

def IsReductive {n : ℕ} (G : Subgroup (LinGroup n ℂ)) : Prop :=
  DefinedOver ℚ (G : Set (LinGroup n ℂ)) ∧
    ZariskiConnected (G : Set (LinGroup n ℂ)) ∧ IsUnipotentRadical ⊥ G

def IsBorel {n : ℕ} (B G : Subgroup (LinGroup n ℂ)) : Prop :=
  Maximal (fun V : Subgroup (LinGroup n ℂ) =>
    V ≤ G ∧ DefinedOver ℂ (V : Set (LinGroup n ℂ)) ∧
    ZariskiConnected (V : Set (LinGroup n ℂ)) ∧ Group.IsSolvable V) B

def IsMinimalParabolic {n : ℕ} (P G : Subgroup (LinGroup n ℂ)) : Prop :=
  Minimal (fun Q : Subgroup (LinGroup n ℂ) =>
    Q ≤ G ∧ DefinedOver ℚ (Q : Set (LinGroup n ℂ)) ∧ ∃ B ≤ Q, IsBorel B G) P

def IsRationalSplitTorus {n : ℕ} (T : Subgroup (LinGroup n ℂ)) : Prop :=
  DefinedOver ℚ (T : Set (LinGroup n ℂ)) ∧
    ZariskiConnected (T : Set (LinGroup n ℂ)) ∧
    ∃ b : LinGroup n ℚ, ∀ a ∈ T, ∀ i j : Fin n, i ≠ j →
      let g := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℂ) b
      (g⁻¹ * a * g).val i j = 0

def IsSplitTorusOfTriple {n : ℕ} (S P : Subgroup (LinGroup n ℂ)) : Prop :=
  ∃ T : Subgroup (LinGroup n ℂ),
    Maximal (fun V => V ≤ P ∧ IsRationalSplitTorus V) T ∧
    ∃ p ∈ points ℝ P,
      let g := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) p
      (S : Set (LinGroup n ℂ)) = (fun a => g * a * g⁻¹) '' (T : Set (LinGroup n ℂ))

def matrices {n : ℕ} (A : Set (LinGroup n ℝ)) : Set (Mat n ℝ) :=
  Units.val '' A

def realIdentityComponent {n : ℕ} (A : Set (LinGroup n ℝ)) :
    Set (LinGroup n ℝ) :=
  {a | a.val ∈ connectedComponentIn (matrices A) 1}

def IsCompactSubgroup {n : ℕ} (K : Subgroup (LinGroup n ℝ)) : Prop :=
  IsCompact (matrices (K : Set (LinGroup n ℝ)))

def inverseAdjoint {n : ℕ} (J g : LinGroup n ℝ) : Mat n ℝ :=
  (J⁻¹ : LinGroup n ℝ).val * (g⁻¹ : LinGroup n ℝ).val.transpose * J.val

def IsCartanData {n : ℕ} (J : LinGroup n ℝ) (K : Subgroup (LinGroup n ℝ))
    (G S : Subgroup (LinGroup n ℂ)) : Prop :=
  J.val.PosDef ∧
    Maximal (fun L => L ≤ points ℝ G ∧ IsCompactSubgroup L) K ∧
    (∀ k : LinGroup n ℝ, k ∈ K ↔ k ∈ points ℝ G ∧ inverseAdjoint J k = k.val) ∧
    (∀ g ∈ points ℝ G, inverseAdjoint J g ∈ matrices (points ℝ G : Set _)) ∧
    (∀ s ∈ points ℝ S, inverseAdjoint J s ∈ matrices (points ℝ S : Set _))

def IsRationalCharacter {n : ℕ} {P : Subgroup (LinGroup n ℂ)}
    (χ : P →* ℂˣ) : Prop :=
  ∃ f : Equation n ℚ, ∀ p : P,
    (χ p).val = f.eval₂ (algebraMap ℚ ℂ) (coordinates p.val)

def anisotropicFactor {n : ℕ} (P S : Subgroup (LinGroup n ℂ)) :
    Set (LinGroup n ℝ) :=
  {m | ∃ p : P, p.val = Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) m ∧
    (∀ s ∈ S, Commute p.val s) ∧
    ∀ χ : P →* ℂˣ, IsRationalCharacter χ → χ p = 1}

def lieRadical {n : ℕ} (U : Subgroup (LinGroup n ℂ)) : Set (Mat n ℝ) :=
  {X | ∃ f : ℝ → Mat n ℝ, f 0 = 1 ∧ HasDerivAt f X 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ matrices (points ℝ U : Set _)}

def positiveWeights {n : ℕ} (S U : Subgroup (LinGroup n ℂ)) :
    Set (points ℝ S →* ℝˣ) :=
  {χ | χ ≠ 1 ∧ ∃ X ∈ lieRadical U, X ≠ 0 ∧
    ∀ s : points ℝ S, s.val.val * X * (s.val⁻¹).val = (χ s).val • X}

def simpleWeights {n : ℕ} (S U : Subgroup (LinGroup n ℂ)) :
    Set (points ℝ S →* ℝˣ) :=
  {χ ∈ positiveWeights S U | ∀ α ∈ positiveWeights S U, ∀ β ∈ positiveWeights S U,
    α * β ≠ χ}

def chamber {n : ℕ} (S U : Subgroup (LinGroup n ℂ)) (t : ℝ) :
    Set (LinGroup n ℝ) :=
  {a | ∃ s : points ℝ S, s.val = a ∧
    a ∈ realIdentityComponent (points ℝ S : Set _) ∧
    ∀ χ ∈ simpleWeights S U, t ≤ (χ s).val}

def IsSiegelSet {n : ℕ} (G : Subgroup (LinGroup n ℂ))
    (sG : Set (LinGroup n ℝ)) : Prop :=
  ∃ (P S U : Subgroup (LinGroup n ℂ)) (J : LinGroup n ℝ)
    (K : Subgroup (LinGroup n ℝ)) (Ω : Set (LinGroup n ℝ)) (t : ℝ),
    IsMinimalParabolic P G ∧ IsSplitTorusOfTriple S P ∧ IsUnipotentRadical U P ∧
    IsCartanData J K G S ∧ 0 < t ∧ Ω.Nonempty ∧ IsCompact (matrices Ω) ∧
    Ω ⊆ (points ℝ U : Set _) * realIdentityComponent (anisotropicFactor P S) ∧
    sG = Ω * chamber S U t * (K : Set _)

def IsArithmetic {n : ℕ} (G : Subgroup (LinGroup n ℂ))
    (Γ : Subgroup (LinGroup n ℚ)) : Prop :=
  Γ ≤ points ℚ G ∧ Γ.Commensurable
    (points ℚ G ⊓ (⊤ : Subgroup (LinGroup n ℤ)).map
      (Matrix.GeneralLinearGroup.map (algebraMap ℤ ℚ)))

theorem main :
    ∀ (n : ℕ) (G : Subgroup (LinGroup n ℂ)), IsReductive G →
      ∀ (Γ : Subgroup (LinGroup n ℚ)), IsArithmetic G Γ →
        ∀ (sG : Set (LinGroup n ℝ)), IsSiegelSet G sG →
          ∀ (H : Subgroup (LinGroup n ℂ)), H ≤ G → IsReductive H →
            ∃ sH : Set (LinGroup n ℝ), IsSiegelSet H sH ∧
              {γ : Γ | ∃ h ∈ sH,
                Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ.val * h ∈ sG}.Finite := by
  sorry

end OMA.S_mo_278597
