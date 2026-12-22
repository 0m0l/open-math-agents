import Mathlib

/-!
# Order of separating Dehn twists in the image of Johnson homomorphisms

Source: https://mathoverflow.net/questions/332037 (Renaud Detcherry, 20 May 2019)
Credit: @sobrien032

Question: “Is $\phi_3(\tau_{\gamma})$ of infinite order ?”

`main` states the affirmative answer.

Conventions:
* A surface in the Johnson-filtration setting is connected and oriented. A non-trivial
  separating curve is an essential embedded circle. Cutting the closed surface along it gives two
  compact connected oriented surfaces, each with one boundary circle and positive genus.
  The parameters in `main` give the two genera as `l + 1` and `r + 1`. The classification of
  compact oriented surfaces with boundary gives exactly these possibilities, including the
  genus-two split. Gluing the two sides gives the closed surface of genus `l + r + 2`.
* The group used here is the standard van Kampen presentation of the fundamental group of this
  marked surface. There are two generators for each handle. The sole relator is the ordered
  product of the left and right boundary words. Each boundary word is a product of handle
  commutators, in the convention `[a,b] = a * b * a⁻¹ * b⁻¹`. The boundary words are inverses
  after gluing. With the basepoint on the fixed side of a collar of the curve, loops into the
  other side are based along a crossing arc. The twist adds one circuit of the boundary to
  this arc, so it conjugates those generators by the left boundary word and fixes the right
  generators. The opposite sign for the twist gives its inverse, of the same order.
* `lower` uses Mathlib's zero-based lower central series. Mathlib takes the commutator
  subgroups in the reversed order, which gives the same subgroup. `Stage l r 3` is the
  specified quotient, of nilpotency class at most three.
* For an unmarked closed surface the action on the quotient is canonical in the outer
  automorphism group. We read the source's automorphism notation in this standard sense.
  The displayed based automorphism is a representative. Infinite order in the outer group
  also gives infinite order for any based representative. Mathlib's `orderOf` is zero
  for an element of infinite order.
* The ambient mapping class group and the assertion at stage two are background to the
  question. The claim needs only the action of the indicated twist at stage three.
  The topological identifications above explain the presentation used for this action.
-/

namespace OMA.S_mo_332037

open scoped commutatorElement

/-- Two generators for each handle of each side of the separating curve. -/
abbrev Generator (l r : ℕ) := (Fin l × Bool) ⊕ (Fin r × Bool)

/-- The oriented boundary word for a surface with one boundary circle. -/
def boundaryWord {G : Type*} [Group G] {n : ℕ} (f : Fin n → Bool → G) : G :=
  (List.ofFn fun i => ⁅f i false, f i true⁆).prod

def leftWord (l r : ℕ) : FreeGroup (Generator l r) :=
  boundaryWord fun i b => FreeGroup.of (Sum.inl (i, b))

def rightWord (l r : ℕ) : FreeGroup (Generator l r) :=
  boundaryWord fun i b => FreeGroup.of (Sum.inr (i, b))

def surfaceRelators (l r : ℕ) : Set (FreeGroup (Generator l r)) :=
  {leftWord l r * rightWord l r}

/-- Fundamental group of the closed surface, in a presentation adapted to the curve. -/
abbrev SurfaceGroup (l r : ℕ) := PresentedGroup (surfaceRelators l r)

def generator {l r : ℕ} (i : Generator l r) : SurfaceGroup l r :=
  PresentedGroup.of i

def seam (l r : ℕ) : SurfaceGroup l r :=
  boundaryWord fun i b => generator (Sum.inl (i, b))

def twistGenerator {l r : ℕ} (u : SurfaceGroup l r) : Generator l r → SurfaceGroup l r
  | .inl i => MulAut.conj u (generator (.inl i))
  | .inr i => generator (.inr i)

/-- Partial conjugation by an element commuting with the boundary word. -/
def twistHom {l r : ℕ} (u : SurfaceGroup l r) (hu : MulAut.conj u (seam l r) = seam l r) :
    SurfaceGroup l r →* SurfaceGroup l r :=
  PresentedGroup.toGroup (f := twistGenerator u) (by
    intro w hw
    rw [surfaceRelators, Set.mem_singleton_iff] at hw
    subst w
    have hr : PresentedGroup.mk (surfaceRelators l r) (leftWord l r * rightWord l r) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    have hmk : ∀ w, PresentedGroup.mk (surfaceRelators l r) w =
        FreeGroup.lift (generator (l := l) (r := r)) w :=
      fun _ => FreeGroup.lift_unique (PresentedGroup.mk (surfaceRelators l r)) (fun _ => rfl)
    rw [hmk] at hr
    have hleft :
        FreeGroup.lift (twistGenerator u) (leftWord l r) = MulAut.conj u (seam l r) := by
      simp only [leftWord, seam, boundaryWord, map_list_prod, List.map_ofFn,
        Function.comp_def, map_commutatorElement, FreeGroup.lift_apply_of, twistGenerator]
    have hright :
        FreeGroup.lift (twistGenerator u) (rightWord l r) =
          FreeGroup.lift generator (rightWord l r) := by
      simp only [rightWord, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
        map_commutatorElement, FreeGroup.lift_apply_of, twistGenerator]
    have hseam : FreeGroup.lift generator (leftWord l r) = seam l r := by
      simp only [leftWord, seam, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
        map_commutatorElement, FreeGroup.lift_apply_of]
    rw [map_mul, hleft, hu, hright]
    rwa [map_mul, hseam] at hr)

/-- The based automorphism induced by the separating twist. -/
def separatingTwist (l r : ℕ) : MulAut (SurfaceGroup l r) := by
  let s := seam l r
  let f := twistHom s (by simp [s])
  let g := twistHom s⁻¹ (by simp [s])
  have fixed (u : SurfaceGroup l r) (hu : MulAut.conj u s = s) : twistHom u hu s = s := by
    calc
      twistHom u hu s = MulAut.conj u s := by
        simp only [s, seam, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
          map_commutatorElement, twistHom, generator, PresentedGroup.toGroup.of, twistGenerator]
      _ = s := hu
  have onLeft (u : SurfaceGroup l r) (hu : MulAut.conj u s = s) (i : Fin l × Bool) :
      twistHom u hu (generator (.inl i)) = u * generator (.inl i) * u⁻¹ := by
    simp only [twistHom, generator, PresentedGroup.toGroup.of, twistGenerator, MulAut.conj_apply]
  have hf : f s = s := fixed _ _
  have hg : g s = s := fixed _ _
  have left : g.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    cases i with
    | inl i =>
      change g (f (generator (.inl i))) = generator (.inl i)
      have hfi : f (generator (.inl i)) = _ := onLeft s _ i
      have hgi : g (generator (.inl i)) = _ := onLeft s⁻¹ _ i
      rw [hfi, map_mul, map_mul, map_inv, hg, hgi]
      simp [mul_assoc]
    | inr i =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, g, twistHom,
        PresentedGroup.toGroup.of, twistGenerator, generator]
  have right : f.comp g = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    cases i with
    | inl i =>
      change f (g (generator (.inl i))) = generator (.inl i)
      have hfi : f (generator (.inl i)) = _ := onLeft s _ i
      have hgi : g (generator (.inl i)) = _ := onLeft s⁻¹ _ i
      rw [hgi]
      simp [map_mul, map_inv, hf, hfi, mul_assoc]
    | inr i =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, g, twistHom,
        PresentedGroup.toGroup.of, twistGenerator, generator]
  exact
    { f with
      invFun := g
      left_inv := fun x => DFunLike.congr_fun left x
      right_inv := fun x => DFunLike.congr_fun right x }

abbrev lower (l r n : ℕ) : Subgroup (SurfaceGroup l r) := (⊤ : Subgroup _).lowerCentralSeries n

abbrev Stage (l r n : ℕ) := SurfaceGroup l r ⧸ lower l r n

/-- The automorphism of the lower-central quotient induced by the based twist. -/
def stageTwist (l r n : ℕ) : MulAut (Stage l r n) :=
  QuotientGroup.congr (lower l r n) (lower l r n) (separatingTwist l r)
    (Subgroup.characteristic_iff_map_eq.mp
      (inferInstanceAs ((⊤ : Subgroup (SurfaceGroup l r)).lowerCentralSeries n).Characteristic)
      (separatingTwist l r))

/-- Inner automorphisms form the normal subgroup cut out by the range of conjugation. -/
abbrev innerNormal (G : Type*) [Group G] : (MulAut.conj (G := G)).range.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ e
    refine ⟨e x, ?_⟩
    ext y
    change e x * y * (e x)⁻¹ = e (x * e⁻¹ y * x⁻¹)
    simp

/-- Infinite order of the twist image in the outer automorphism group at stage three. -/
theorem main : ∀ l r : ℕ,
    let G := Stage (l + 1) (r + 1) 3
    letI := innerNormal G
    orderOf (QuotientGroup.mk' (MulAut.conj (G := G)).range
      (stageTwist (l + 1) (r + 1) 3)) = 0 := by
  sorry

end OMA.S_mo_332037
