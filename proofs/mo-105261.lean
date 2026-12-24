import OMAStatements.S_mo_105261
import Mathlib.GroupTheory.QuotientGroup.Basic

open CategoryTheory Opposite SimplexCategory MonoidalCategory OMA.S_mo_105261
open scoped MonoidalCategory
namespace Help105
universe u

section
variable (G : Type u) [CommGroup G]
abbrev mon : MonoidalCategory (SingleObj G) where
  tensorObj _ _ := SingleObj.star G
  whiskerLeft _ {_ _} f := f
  whiskerRight f _ := f
  tensorHom f g := f * g
  tensorUnit := SingleObj.star G
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := mul_comm _ _
  id_tensorHom_id _ _ := one_mul (1 : G)
  tensorHom_comp_tensorHom f g h i := mul_mul_mul_comm _ _ _ _
  associator_naturality f g h := by
    change 1 * (f * g * h) = (f * (g * h)) * 1
    rw [one_mul, mul_one, mul_assoc]

abbrev sym : @SymmetricCategory (SingleObj G) _ (mon G) := by
  letI := mon G
  exact { braiding := fun _ _ => Iso.refl _ }
end

lemma comm (G : Type u) [Group G] [MonoidalCategory (SingleObj G)] (g h : G) :
    g * h = h * g := by
  let X := 𝟙_ (SingleObj G)
  let a := (ρ_ X).hom
  let b := (λ_ X).hom
  let f : X ⟶ X := a * g * a⁻¹
  let k : X ⟶ X := b * h * b⁻¹
  have r : f ▷ X = g := by
    apply mul_left_cancel (a := a)
    exact (rightUnitor_naturality f).trans (by
      change a * g * a⁻¹ * a = a * g
      rw [mul_assoc, inv_mul_cancel, mul_one])
  have l : X ◁ k = h := by
    apply mul_left_cancel (a := b)
    exact (leftUnitor_naturality k).trans (by
      change b * h * b⁻¹ * b = b * h
      rw [mul_assoc, inv_mul_cancel, mul_one])
  have e := whisker_exchange f k
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, r, l] at e
  exact e

lemma uniqueMon (G : Type u) [CommGroup G] [M : MonoidalCategory (SingleObj G)]
    [S : SymmetricCategory (SingleObj G)] (p : IsPermutativeSingleObj (G := G)) :
    (∀ f g : SingleObj.star G ⟶ SingleObj.star G, f ⊗ₘ g = f * g) ∧
    (∀ X Y : SingleObj G, (β_ X Y).hom = 𝟙 _) := by
  constructor
  · intro f g
    have r := rightUnitor_naturality f
    have l := leftUnitor_naturality g
    rw [p.2.2, Category.comp_id, Category.id_comp] at r
    rw [p.2.1, Category.comp_id, Category.id_comp] at l
    change f ⊗ₘ g = f * g
    rw [tensorHom_def', SingleObj.comp_as_mul]
    exact congrArg₂ (· * ·) r l
  · intro X Y
    change (β_ (𝟙_ (SingleObj G)) Y).hom = 𝟙 _
    rw [braiding_tensorUnit_left, p.2.1]
    have e := (ρ_ Y).hom_inv_id
    rw [p.2.2] at e
    exact e

section
variable {G : Type u} [CommGroup G] {n : ℕ}
abbrev N (G : Type u) [CommGroup G] (n : ℕ) :=
  (nerve (SingleObj G)).obj (op (SimplexCategory.mk n))

def valAt (x : N G n) (i : Fin (n+1)) : G :=
  x.map (homOfLE (Fin.zero_le i))

lemma det {x y : N G n} (e : ∀ i, valAt x i = valAt y i) : x = y := by
  apply CategoryTheory.Functor.ext
  · intro i j f
    suffices h : x.map f = y.map f by exact h.trans (by simp)
    apply mul_right_cancel (b := valAt x i)
    have aux (z : N G n) : z.map f * valAt z i = valAt z j := by
      unfold valAt
      rw [← SingleObj.comp_as_mul, ← z.map_comp]
      congr 1
    rw [aux, e i, aux, e j]
  · intro; rfl

lemma atZero (x : N G n) : valAt x 0 = 1 := x.map_id 0

lemma trivialZero (x : N G 0) : x = 1 := by
  apply det
  intro i
  rw [show i = 0 by omega, atZero, atZero]

lemma faceVal (x : mooreSubgroup G (n+1)) (i j : Fin (n+1)) :
    valAt x.val (i.succ.succAbove j) = 1 := by
  have e := congrArg (fun z : N G n => valAt z j) (x.property i)
  change x.val.map ((SimplexCategory.δ i.succ).toOrderHom.monotone.functor.map
    (homOfLE (Fin.zero_le j))) = (1 : G) at e
  exact e

lemma high (G : Type u) [CommGroup G] (n : ℕ) (h : 2 ≤ n) :
    Subsingleton (mooreSubgroup G n) := by
  obtain _ | n := n
  · omega
  suffices H : ∀ x : mooreSubgroup G (n+1), x.val = 1 from
    ⟨fun x y => Subtype.ext ((H x).trans (H y).symm)⟩
  intro x
  apply det
  intro i
  change valAt x.val i = 1
  by_cases hi : i.val < n+1
  · let j : Fin (n+1) := ⟨i.val, hi⟩
    have e := faceVal x (Fin.last n) j
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < n+1; exact hi),
      show j.castSucc = i from Fin.ext rfl] at e
    exact e
  · have e := faceVal x 0 (Fin.last n)
    rw [Fin.succAbove_of_le_castSucc _ _ (by change 1 ≤ n; omega),
      show (Fin.last n).succ = i by ext; simp; omega] at e
    exact e

def edge (g : G) : N G 1 where
  obj _ := SingleObj.star G
  map {i j} _ := (if j = 0 then 1 else g) * (if i = 0 then 1 else g)⁻¹
  map_id _ := mul_inv_cancel _
  map_comp _ _ := by
    rw [SingleObj.comp_as_mul, mul_assoc, inv_mul_cancel_left]

def degreeOne (G : Type u) [CommGroup G] : mooreSubgroup G 1 ≃* G where
  toFun x := valAt x.val 1
  invFun g := ⟨edge g, fun _ => trivialZero _⟩
  left_inv x := by
    apply Subtype.ext
    apply det
    intro i
    rcases (show i = 0 ∨ i = 1 by apply or_iff_not_imp_left.mpr; intro h; apply Fin.ext; change i.val = 1; have : i.val ≠ 0 := fun e => h (Fin.ext e); omega) with rfl | rfl
    · rw [atZero, atZero]
    · change valAt x.val 1 * (1 : G)⁻¹ = _
      rw [inv_one, mul_one]
  right_inv g := by
    change g * (1 : G)⁻¹ = g
    rw [inv_one, mul_one]
  map_mul' _ _ := rfl
end

variable (G : Type u) [CommGroup G] (C : NonnegChainComplex.{u})

lemma low : Subsingleton (mooreSubgroup G 0) :=
  ⟨fun x y => Subtype.ext ((trivialZero x.val).trans (trivialZero y.val).symm)⟩

lemma vanish (i : ℤ) (h : i ≠ 1) : Subsingleton (mooreZ G i) := by
  cases i with
  | negSucc m => exact inferInstanceAs (Subsingleton PUnit)
  | ofNat m =>
    change Subsingleton (mooreSubgroup G m)
    cases m with
    | zero => exact low G
    | succ m => exact high G _ (by change ((m+1 : ℕ) : ℤ) ≠ 1 at h; omega)

lemma sparse (n : ℤ) (h : n+1 < 0) : Subsingleton (homCochains C G n) := by
  constructor
  intro x y
  funext k
  ext a
  exact (vanish G _ (by omega : (k : ℤ) - n ≠ 1)).elim _ _

def coeff {i : ℤ} (h : i = 1) : mooreZ G i ≃+ Additive G := by
  subst i
  exact MulEquiv.toAdditive (degreeOne G)

lemma coeff_cast {i j : ℤ} (h : i = j) (e : j = 1) (x : mooreZ G i) :
    coeff G e (mooreZCast h x) = coeff G (h.trans e) x := by
  subst j
  rfl

variable {G C} {n : ℤ} {k : ℕ}

def proj (h : n+1 = (k : ℤ)) :
    homCochains C G n →+ (C.obj k →+ Additive G) where
  toFun x := (coeff G (by omega : (k : ℤ) - n = 1)).toAddMonoidHom.comp (x k)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma projBij (h : n+1 = (k : ℤ)) :
    Function.Bijective (proj (C := C) (G := G) h) := by
  constructor
  · intro x y e
    funext j
    ext a
    by_cases hj : j = k
    · subst j
      exact (coeff G (by omega : (k : ℤ) - n = 1)).injective
        (DFunLike.congr_fun e a)
    · exact (vanish G _ (by omega : (j : ℤ) - n ≠ 1)).elim _ _
  · intro y
    let x : homCochains C G n := fun j =>
      if e : j = k then e.symm ▸
        ((coeff G (by omega : (k : ℤ) - n = 1)).symm.toAddMonoidHom.comp y) else 0
    refine ⟨x, ?_⟩
    ext a
    simp [proj, x]

lemma projDiff (h : n+1 = (k : ℤ)) (x : homCochains C G n) :
    proj (by omega : n+1+1 = ((k+1 : ℕ) : ℤ)) (homCoboundary C G n x) =
      -(cochainSign n • ordinaryCoboundary C G k (proj h x)) := by
  ext a
  have z : x (k+1) a = 0 := (vanish G _ (by omega :
    ((k+1 : ℕ) : ℤ) - n ≠ 1)).elim _ _
  simp [proj, homCoboundary, ordinaryCoboundary, z, coeff_cast]

lemma projCast {m : ℤ} (e : m = n) (h : n+1 = (k : ℤ)) (x : homCochains C G m) :
    proj h (homCochainsCast e x) = proj (by omega : m+1 = (k : ℤ)) x := by
  subst m
  rfl

lemma cycles (h : n+1 = (k : ℤ)) (x : homCochains C G n) :
    x ∈ homCocycles C G n ↔ proj h x ∈ ordinaryCocycles C G k := by
  change homCoboundary C G n x = 0 ↔ ordinaryCoboundary C G k (proj h x) = 0
  rw [← (projBij (G := G) (C := C)
    (by omega : n+1+1 = ((k+1 : ℕ) : ℤ))).1.eq_iff, projDiff h, map_zero]
  unfold cochainSign
  split <;> simp

lemma boundaries (h : n+1 = (k : ℤ)) (x : homCocycles C G n)
    (y : ordinaryCocycles C G k) (e : proj h x.val = y.val) :
    x ∈ homCoboundaries C G n ↔ y ∈ ordinaryCoboundaries C G k := by
  change (∃ z : homCochains C G (n-1),
    homCochainsCast (by omega : n-1+1 = n) (homCoboundary C G (n-1) z) = x.val) ↔ _
  cases k with
  | zero =>
    have hs := sparse G C (n-1) (by omega)
    change _ ↔ y = 0
    constructor
    · rintro ⟨z, hz⟩
      apply Subtype.ext
      rw [← e, ← hz, Subsingleton.elim z 0, map_zero, map_zero, map_zero]
      rfl
    · intro hy
      refine ⟨0, ?_⟩
      apply (projBij h).1
      rw [map_zero, map_zero, map_zero, e, hy]
      rfl
  | succ k =>
    have a : n-1+1 = (k : ℤ) := by omega
    change _ ↔ ∃ w, ordinaryCoboundary C G k w = y.val
    have aux (z : homCochains C G (n-1)) :
        homCochainsCast (by omega : n-1+1 = n) (homCoboundary C G (n-1) z) = x.val ↔
        ordinaryCoboundary C G k (-(cochainSign (n-1) • proj a z)) = y.val := by
      rw [← (projBij (G := G) (C := C) h).1.eq_iff, projCast, projDiff a, e,
        map_neg, map_zsmul]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨_, (aux z).mp hz⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, hz⟩ := (projBij (G := G) (C := C) a).2 (-(cochainSign (n-1) • w))
      refine ⟨z, (aux z).mpr ?_⟩
      rw [hz]
      unfold cochainSign
      split <;> simpa using hw

lemma shift (G : Type u) [CommGroup G] (C : NonnegChainComplex.{u}) (n : ℤ) :
    Nonempty (spectrumCohomology C G n ≃+ ordinaryCohomology C G (n+1)) := by
  generalize h : n+1 = m
  cases m with
  | negSucc j =>
    have hs := sparse G C n (by omega)
    have ht : Subsingleton (spectrumCohomology C G n) := by
      unfold spectrumCohomology
      constructor
      intro x y
      induction x, y using Quotient.inductionOn₂ with
      | _ a b => rw [Subsingleton.elim a b]
    refine ⟨{ toFun := fun _ => 0
              invFun := fun _ => 0
              left_inv := fun _ => ht.elim _ _
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl }⟩
  | ofNat k =>
    change n+1 = (k : ℤ) at h
    let f : homCocycles C G n →+ ordinaryCocycles C G k :=
      { toFun := fun x => ⟨proj h x.val, (cycles h x.val).mp x.property⟩
        map_zero' := Subtype.ext (map_zero (proj (G := G) (C := C) h))
        map_add' := fun x y => Subtype.ext (map_add (proj h) x.val y.val) }
    have bij : Function.Bijective f := by
      constructor
      · intro x y he
        exact Subtype.ext ((projBij h).1 (congrArg Subtype.val he))
      · intro y
        obtain ⟨x, hx⟩ := (projBij (G := G) (C := C) h).2 y.val
        exact ⟨⟨x, (cycles h x).mpr (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩
    refine ⟨QuotientAddGroup.congr (homCoboundaries C G n) (ordinaryCoboundaries C G k)
      (AddEquiv.ofBijective f bij) ?_⟩
    ext y
    change (∃ x, x ∈ homCoboundaries C G n ∧ f x = y) ↔ _
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (boundaries h x (f x) rfl).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := bij.2 y
      exact ⟨x, (boundaries h x (f x) rfl).mpr hy, rfl⟩

end Help105
open Help105

theorem OMA.solution : type_of% @OMA.S_mo_105261.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G inst
    constructor
    · rintro ⟨M⟩
      exact Help105.comm G
    · intro h
      letI : CommGroup G := { inst with mul_comm := h }
      exact ⟨mon G⟩
  · intro G inst
    exact ⟨⟨mon G, sym G, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      fun M S p => uniqueMon G p⟩
  · constructor
    intro M
    have e := Help105.comm (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) (Equiv.swap 1 2)
    have h := DFunLike.congr_fun e 0
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h
  · intro G inst
    refine ⟨?_, low G, ⟨degreeOne G⟩, high G⟩
    intro m n φ x y
    rfl
  · intro G inst C n
    exact ⟨shift G C n, by rw [show 1 - n = -n + 1 by omega]; exact shift G C (-n)⟩
