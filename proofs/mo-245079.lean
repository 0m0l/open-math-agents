import OMAStatements.S_mo_245079

open AlgebraicGeometry
open scoped Matrix

namespace OMA.S_mo_245079

namespace Heis

variable {R : Type*} [CommRing R]

lemma ext_coordinates {a b : Heis R} (hx : a.x = b.x) (hy : a.y = b.y)
    (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

@[simp] lemma one_x : (1 : Heis R).x = 0 := rfl
@[simp] lemma one_y : (1 : Heis R).y = 0 := rfl
@[simp] lemma one_z : (1 : Heis R).z = 0 := rfl

@[simp] lemma mul_x (a b : Heis R) : (a * b).x = a.x + b.x := rfl
@[simp] lemma mul_y (a b : Heis R) : (a * b).y = a.y + b.y := rfl
@[simp] lemma mul_z (a b : Heis R) : (a * b).z = a.z + b.z + a.x * b.y := rfl

@[simp] lemma map_x {S : Type*} [CommRing S] (f : R →+* S) (a : Heis R) :
    (map f a).x = f a.x := rfl

@[simp] lemma map_y {S : Type*} [CommRing S] (f : R →+* S) (a : Heis R) :
    (map f a).y = f a.y := rfl

@[simp] lemma map_z {S : Type*} [CommRing S] (f : R →+* S) (a : Heis R) :
    (map f a).z = f a.z := rfl

def horizontal : Heis R := ⟨1, 0, 0⟩
def vertical : Heis R := ⟨0, 1, 0⟩

@[simp] lemma map_horizontal {S : Type*} [CommRing S] (f : R →+* S) :
    map f horizontal = horizontal := by apply ext_coordinates <;> simp [horizontal]

@[simp] lemma map_vertical {S : Type*} [CommRing S] (f : R →+* S) :
    map f vertical = vertical := by apply ext_coordinates <;> simp [vertical]

lemma commute_iff (a b : Heis R) : Commute a b ↔ a.x * b.y = b.x * a.y := by
  constructor
  · intro h
    have hz := congrArg Heis.z h.eq
    simp only [mul_z] at hz
    linear_combination hz
  · intro h
    show a * b = b * a
    apply ext_coordinates
    · simp [add_comm]
    · simp [add_comm]
    · simp only [mul_z]
      linear_combination h

lemma horizontal_not_commute_vertical [Nontrivial R] :
    ¬ Commute (horizontal : Heis R) vertical := by
  rw [commute_iff]
  simp [horizontal, vertical]

lemma centralizer_commutes [IsDomain R] {a b c : Heis R}
    (ha : a.x ≠ 0 ∨ a.y ≠ 0) (hb : Commute a b) (hc : Commute a c) :
    Commute b c := by
  rw [commute_iff] at hb hc ⊢
  rcases ha with h | h
  · apply mul_left_cancel₀ h
    linear_combination b.x * hc - c.x * hb
  · apply mul_left_cancel₀ h
    linear_combination b.y * hc - c.y * hb

end Heis

def point {R : Type*} [CommRing R] : U R := (Heis.horizontal, 1)
def pointSwap {R : Type*} [CommRing R] : U R := (1, Heis.horizontal)

lemma image_centralizer_not_commute {R : Type*} [CommRing R] [IsDomain R]
    (F : U R ≃* U R) :
    ((F point).1.x = 0 ∧ (F point).1.y = 0) ∨
      ((F point).2.x = 0 ∧ (F point).2.y = 0) := by
  let b : U R := (1, Heis.horizontal)
  let c : U R := (1, Heis.vertical)
  have hb : Commute (point : U R) b := by
    show (point : U R) * b = b * point
    apply Prod.ext <;> apply Heis.ext_coordinates <;> simp [point, b, Heis.horizontal]
  have hc : Commute (point : U R) c := by
    show (point : U R) * c = c * point
    apply Prod.ext <;> apply Heis.ext_coordinates <;> simp [point, c, Heis.vertical]
  have hbc : ¬ Commute b c := by
    intro h
    apply Heis.horizontal_not_commute_vertical (R := R)
    exact congrArg Prod.snd h.eq
  have hb' : Commute (F point) (F b) := hb.map F.toMonoidHom
  have hc' : Commute (F point) (F c) := hc.map F.toMonoidHom
  by_contra h
  have h' : ((F point).1.x ≠ 0 ∨ (F point).1.y ≠ 0) ∧
      ((F point).2.x ≠ 0 ∨ (F point).2.y ≠ 0) := by
    simpa only [not_or, not_and_or] using h
  apply hbc
  apply F.injective
  simp only [map_mul]
  apply Prod.ext
  · apply Heis.centralizer_commutes h'.1
    · exact congrArg Prod.fst hb'.eq
    · exact congrArg Prod.fst hc'.eq
  · apply Heis.centralizer_commutes h'.2
    · exact congrArg Prod.snd hb'.eq
    · exact congrArg Prod.snd hc'.eq

theorem cannot_specialize_both {R K : Type*} [CommRing R] [IsDomain R]
    [CommRing K] [Nontrivial K] (f g : R →+* K) (F : U R ≃* U R)
    (hf : mapU f (F point) = point) (hg : mapU g (F point) = pointSwap) : False := by
  rcases image_centralizer_not_commute F with h | h
  · have hh := congrArg (fun z : U K => z.1.x) hf
    change f (F point).1.x = 1 at hh
    simp [h.1] at hh
  · have hh := congrArg (fun z : U K => z.2.x) hg
    change g (F point).2.x = 1 at hh
    simp [h.1] at hh

abbrev Laurent := LaurentPolynomial ℂ

noncomputable def universalUnit : Laurentˣ := (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit

noncomputable def evaluation (u : ℂˣ) : Laurent →ₐ[ℂ] ℂ where
  toRingHom := LaurentPolynomial.eval₂ (RingHom.id ℂ) u
  commutes' a := by
    change LaurentPolynomial.eval₂ (RingHom.id ℂ) u (LaurentPolynomial.C a) = a
    simp

lemma evaluation_unit (u : ℂˣ) :
    Units.map ((evaluation u).toRingHom : Laurent →* ℂ) universalUnit = u := by
  apply Units.ext
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) u (universalUnit : Laurent) = ↑u
  unfold universalUnit
  rw [IsUnit.unit_spec]
  simp

def minusOne : ℂˣ := -1

lemma square_one_dichotomy (z : ℂˣ) (hz : z * z = 1) : z = 1 ∨ z = minusOne := by
  have hval := congrArg (fun u : ℂˣ => (u : ℂ)) hz
  change (z : ℂ) * z = 1 at hval
  have hf : ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0 := by
    linear_combination hval
  rcases mul_eq_zero.mp hf with h | h
  · left
    apply Units.ext
    exact sub_eq_zero.mp h
  · right
    apply Units.ext
    change (z : ℂ) = -1
    linear_combination h

@[simp] lemma mapU_point {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    mapU f (point : U R) = point := by
  change (Heis.map f Heis.horizontal, Heis.map f 1) = (Heis.horizontal, 1)
  simp

theorem torus_cannot_swap (n : ℕ) (A : SplitTorusAction n) (z : Fin n → ℂˣ)
    (hz : z * z = 1) (hswap : A.action ℂ z point = pointSwap) : False := by
  classical
  let t : Fin n → Laurentˣ := fun i => if z i = 1 then 1 else universalUnit
  have e₁ : (fun i => Units.map ((evaluation 1).toRingHom : Laurent →* ℂ) (t i)) = 1 := by
    funext i
    by_cases hi : z i = 1
    · simp [t, hi]
    · rw [show t i = universalUnit from if_neg hi]
      exact evaluation_unit 1
  have e₂ : (fun i => Units.map ((evaluation minusOne).toRingHom : Laurent →* ℂ) (t i)) = z := by
    funext i
    by_cases hi : z i = 1
    · simp [t, hi]
    · have hz' : z i * z i = 1 := congrFun hz i
      have hm := (square_one_dichotomy (z i) hz').resolve_left hi
      rw [show t i = universalUnit from if_neg hi, hm]
      exact evaluation_unit minusOne
  let F := A.action Laurent t
  apply cannot_specialize_both (evaluation 1).toRingHom (evaluation minusOne).toRingHom F
  · have h := A.naturality (evaluation 1) t point
    rw [e₁, mapU_point, map_one] at h
    exact h
  · have h := A.naturality (evaluation minusOne) t point
    rw [e₂, mapU_point, hswap] at h
    exact h

variable {R : Type*} [CommRing R]

def Idem (R : Type*) [CommRing R] := {e : R // e * e = e}

namespace Idem

variable {R : Type*} [CommRing R]

instance : Group (Idem R) where
  one := ⟨1, by simp⟩
  mul e f := ⟨e.1 * f.1 + (1 - e.1) * (1 - f.1), by
    let a := e.1 * f.1
    let b := (1 - e.1) * (1 - f.1)
    have hce : (1 - e.1) * (1 - e.1) = 1 - e.1 := by linear_combination e.2
    have hcf : (1 - f.1) * (1 - f.1) = 1 - f.1 := by linear_combination f.2
    have ha : a * a = a := by
      dsimp [a]
      calc
        _ = (e.1 * e.1) * (f.1 * f.1) := by ring
        _ = _ := by rw [e.2, f.2]
    have hb : b * b = b := by
      dsimp [b]
      calc
        _ = ((1 - e.1) * (1 - e.1)) * ((1 - f.1) * (1 - f.1)) := by ring
        _ = _ := by rw [hce, hcf]
    have hab : a * b = 0 := by
      dsimp [a, b]
      linear_combination - (f.1 * (1 - f.1)) * e.2
    change (a + b) * (a + b) = a + b
    linear_combination ha + hb + 2 * hab⟩
  inv e := e
  mul_assoc e f g := by
    apply Subtype.ext
    change (e.1 * f.1 + (1 - e.1) * (1 - f.1)) * g.1 +
        (1 - (e.1 * f.1 + (1 - e.1) * (1 - f.1))) * (1 - g.1) =
      e.1 * (f.1 * g.1 + (1 - f.1) * (1 - g.1)) +
        (1 - e.1) * (1 - (f.1 * g.1 + (1 - f.1) * (1 - g.1)))
    ring
  one_mul e := by
    apply Subtype.ext
    change 1 * e.1 + (1 - 1) * (1 - e.1) = e.1
    ring
  mul_one e := by
    apply Subtype.ext
    change e.1 * 1 + (1 - e.1) * (1 - 1) = e.1
    ring
  inv_mul_cancel e := by
    apply Subtype.ext
    change e.1 * e.1 + (1 - e.1) * (1 - e.1) = 1
    linear_combination 2 * e.2

@[simp] lemma one_val : (1 : Idem R).1 = 1 := rfl
@[simp] lemma mul_val (e f : Idem R) : (e * f).1 = e.1 * f.1 + (1 - e.1) * (1 - f.1) := rfl

def swapElement : Idem R := ⟨0, by simp⟩

lemma swapElement_square : (swapElement : Idem R) * swapElement = 1 := by
  apply Subtype.ext
  change 0 * 0 + (1 - 0) * (1 - 0) = 1
  ring

def map {S : Type*} [CommRing S] (f : R →+* S) : Idem R →* Idem S where
  toFun e := ⟨f e.1, by rw [← map_mul, e.2]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' e g := by
    apply Subtype.ext
    change f (e.1 * g.1 + (1 - e.1) * (1 - g.1)) =
      f e.1 * f g.1 + (1 - f e.1) * (1 - f g.1)
    simp

end Idem

variable {R : Type*} [CommRing R]

def blend (e : R) (a b : Heis R) : Heis R :=
  ⟨e * a.x + (1 - e) * b.x, e * a.y + (1 - e) * b.y, e * a.z + (1 - e) * b.z⟩

lemma blend_mul (e : Idem R) (a b c d : Heis R) :
    blend e.1 (a * c) (b * d) = blend e.1 a b * blend e.1 c d := by
  apply Heis.ext_coordinates
  · simp [blend]
    ring
  · simp [blend]
    ring
  · simp [blend]
    linear_combination - (a.x - b.x) * (c.y - d.y) * e.2

lemma blend_comp (e f : Idem R) (a b : Heis R) :
    blend e.1 (blend f.1 a b) (blend f.1 b a) = blend (e * f).1 a b := by
  apply Heis.ext_coordinates <;> simp [blend] <;> ring

def switch (e : Idem R) : U R ≃* U R where
  toFun q := (blend e.1 q.1 q.2, blend e.1 q.2 q.1)
  invFun q := (blend e.1 q.1 q.2, blend e.1 q.2 q.1)
  left_inv q := by
    have he : e * e = 1 := by
      apply Subtype.ext
      simp only [Idem.mul_val, Idem.one_val]
      linear_combination 2 * e.2
    change (blend e.1 (blend e.1 q.1 q.2) (blend e.1 q.2 q.1),
      blend e.1 (blend e.1 q.2 q.1) (blend e.1 q.1 q.2)) = q
    rw [blend_comp, blend_comp, he]
    apply Prod.ext <;> apply Heis.ext_coordinates <;> simp [blend]
  right_inv q := by
    have he : e * e = 1 := by
      apply Subtype.ext
      simp only [Idem.mul_val, Idem.one_val]
      linear_combination 2 * e.2
    change (blend e.1 (blend e.1 q.1 q.2) (blend e.1 q.2 q.1),
      blend e.1 (blend e.1 q.2 q.1) (blend e.1 q.1 q.2)) = q
    rw [blend_comp, blend_comp, he]
    apply Prod.ext <;> apply Heis.ext_coordinates <;> simp [blend]
  map_mul' a b := by
    apply Prod.ext
    · exact blend_mul e a.1 a.2 b.1 b.2
    · exact blend_mul e a.2 a.1 b.2 b.1

def switchAction : Idem R →* (U R ≃* U R) where
  toFun := switch
  map_one' := by
    apply MulEquiv.ext
    intro q
    apply Prod.ext <;> apply Heis.ext_coordinates <;> simp [switch, blend]
  map_mul' e f := by
    apply MulEquiv.ext
    intro q
    change (blend (e * f).1 q.1 q.2, blend (e * f).1 q.2 q.1) =
      (blend e.1 (blend f.1 q.1 q.2) (blend f.1 q.2 q.1),
        blend e.1 (blend f.1 q.2 q.1) (blend f.1 q.1 q.2))
    rw [blend_comp, blend_comp]

lemma switch_natural {S : Type*} [CommRing S] (f : R →+* S) (e : Idem R) (q : U R) :
    mapU f (switchAction e q) = switchAction (Idem.map f e) (mapU f q) := by
  apply Prod.ext <;> apply Heis.ext_coordinates <;>
    simp [mapU, switchAction, switch, Idem.map, blend] <;> rfl

@[simp] lemma switch_swap_point :
    switchAction (Idem.swapElement : Idem R) point = pointSwap := by
  apply Prod.ext <;> apply Heis.ext_coordinates <;>
    simp [switchAction, switch, Idem.swapElement, blend, point, pointSwap, Heis.horizontal]

theorem noFactorization (n : ℕ) (T : SplitTorusAction n) (f : Idem ℂ →* (Fin n → ℂˣ))
    (h : ∀ e : Idem ℂ, T.action ℂ (f e) = switchAction e) : False := by
  have hsq : f Idem.swapElement * f Idem.swapElement = 1 := by
    rw [← map_mul, Idem.swapElement_square, map_one]
  apply torus_cannot_swap n T (f Idem.swapElement) hsq
  rw [h]
  exact switch_swap_point

def Idem.root (e : Idem R) : rootsTwo R :=
  let u : R := 2 * e.1 - 1
  let hu : u * u = 1 := by
    dsimp [u]
    linear_combination 4 * e.2
  ⟨⟨u, u, hu, hu⟩, by
    change (⟨u, u, hu, hu⟩ : Rˣ) ^ 2 = 1
    apply Units.ext
    simpa [pow_two] using hu⟩

@[simp] lemma Idem.root_val (e : Idem R) : ((e.root : Rˣ) : R) = 2 * e.1 - 1 := rfl

section
variable [Algebra ℂ R]

noncomputable def halfScalar : R := algebraMap ℂ R (1 / 2)

lemma two_mul_halfScalar : 2 * (halfScalar : R) = 1 := by
  unfold halfScalar
  rw [← map_ofNat (algebraMap ℂ R) 2, ← map_mul, show (2 : ℂ) * (1 / 2) = 1 by norm_num,
    map_one]

noncomputable def idemOfRoot (q : rootsTwo R) : Idem R :=
  ⟨(((q : Rˣ) : R) + 1) * halfScalar, by
    have hq := congrArg (fun u : Rˣ => (u : R)) q.2
    change ((q : Rˣ) : R) ^ 2 = 1 at hq
    linear_combination (halfScalar : R)^2 * hq +
      (((q : Rˣ) : R) + 1) * (halfScalar : R) * (two_mul_halfScalar (R := R))⟩

noncomputable def idemRootsIso : Idem R ≃* rootsTwo R where
  toFun := Idem.root
  invFun := idemOfRoot
  left_inv e := by
    apply Subtype.ext
    change (((e.root : Rˣ) : R) + 1) * halfScalar = e.1
    rw [Idem.root_val]
    linear_combination e.1 * (two_mul_halfScalar (R := R))
  right_inv q := by
    apply Subtype.ext
    apply Units.ext
    rw [Idem.root_val]
    change 2 * ((((q : Rˣ) : R) + 1) * halfScalar) - 1 = ((q : Rˣ) : R)
    linear_combination (((q : Rˣ) : R) + 1) * (two_mul_halfScalar (R := R))
  map_mul' e f := by
    apply Subtype.ext
    apply Units.ext
    change (((e * f).root : Rˣ) : R) = ((e.root : Rˣ) : R) * ((f.root : Rˣ) : R)
    simp only [Idem.root_val, Idem.mul_val]
    ring

theorem idemRoots_natural {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (e : Idem R) :
    Units.map (f.toRingHom : R →* S) ((idemRootsIso e : rootsTwo R) : Rˣ) =
      (idemRootsIso (Idem.map f.toRingHom e) : rootsTwo S).1 := by
  apply Units.ext
  change f (2 * e.1 - 1) = 2 * f e.1 - 1
  rw [map_sub, map_mul, map_ofNat, map_one]

end

namespace AffineModel

universe u v

noncomputable def coordYoneda (K : Type u) [CommRing K]
    (A : Type v) [CommRing A] [Algebra K A] :
    (Coord K →ₐ[K] A) ≃ (Fin 6 → A) where
  toFun f i := f (MvPolynomial.X i)
  invFun a := MvPolynomial.aeval a
  left_inv f := (MvPolynomial.aeval_unique f).symm
  right_inv a := funext fun i => MvPolynomial.aeval_X a i

theorem coordYoneda_natural (K : Type u) [CommRing K]
    {A B : Type v} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (a : Coord K →ₐ[K] A) :
    coordYoneda K B (f.comp a) = f ∘ coordYoneda K A a := rfl

theorem affine_connected (K : Type u) [Field K] :
    ConnectedSpace (Spec (CommRingCat.of (Coord K))) := by
  infer_instance

theorem affine_smooth (K : Type u) [Field K] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (Coord K)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap K (Coord K)).Smooth
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

/-- Polynomial coordinate product for the two Heisenberg factors. -/
def coordMul {A : Type v} [CommRing A] (a b : Fin 6 → A) : Fin 6 → A :=
  ![a 0 + b 0, a 1 + b 1, a 2 + b 2 + a 0 * b 1,
    a 3 + b 3, a 4 + b 4, a 5 + b 5 + a 3 * b 4]

def matrixCoords {A : Type v} (M : Matrix (Fin 6) (Fin 6) A) : Fin 6 → A :=
  ![M 0 1, M 1 2, M 0 2, M 3 4, M 4 5, M 3 5]

theorem matrixCoords_blockMatrix {A : Type v} [CommRing A] (a : Fin 6 → A) :
    matrixCoords (blockMatrix a) = a := by
  funext i
  fin_cases i <;> rfl

theorem blockMatrix_injective {A : Type v} [CommRing A] :
    Function.Injective (blockMatrix (A := A)) :=
  Function.LeftInverse.injective matrixCoords_blockMatrix

theorem range_blockMatrix_iff {A : Type v} [CommRing A]
    (M : Matrix (Fin 6) (Fin 6) A) :
    M ∈ Set.range blockMatrix ↔ blockMatrix (matrixCoords M) = M := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [matrixCoords_blockMatrix]
  · exact fun h => ⟨matrixCoords M, h⟩

theorem blockMatrix_mul {A : Type v} [CommRing A] (a b : Fin 6 → A) :
    blockMatrix (coordMul a b) = blockMatrix a * blockMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockMatrix, coordMul, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem blockMatrix_one {A : Type v} [CommRing A] :
    blockMatrix (0 : Fin 6 → A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMatrix]

theorem blockMatrix_below {A : Type v} [CommRing A] (a : Fin 6 → A)
    (i j : Fin 6) (h : j < i) : blockMatrix a i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h

theorem blockMatrix_diag {A : Type v} [CommRing A] (a : Fin 6 → A) (i : Fin 6) :
    blockMatrix a i i = 1 := by
  fin_cases i <;> rfl

theorem blockMatrix_natural {A B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) (a : Fin 6 → A) :
    (blockMatrix a).map f = blockMatrix (f ∘ a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockMatrix]

end AffineModel

open AffineModel

def coords : U R ≃ (Fin 6 → R) where
  toFun q := ![q.1.x, q.1.y, q.1.z, q.2.x, q.2.y, q.2.z]
  invFun a := (⟨a 0, a 1, a 2⟩, ⟨a 3, a 4, a 5⟩)
  left_inv _ := rfl
  right_inv a := by
    funext i
    fin_cases i <;> rfl

lemma coords_mul (q r : U R) : coords (q * r) = coordMul (coords q) (coords r) := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma coords_one : coords (1 : U R) = 0 := by
  funext i
  fin_cases i <;> rfl

noncomputable def affinePoints (R : Type*) [CommRing R] [Algebra ℂ R] :
    (Coord ℂ →ₐ[ℂ] R) ≃ U R :=
  (coordYoneda ℂ R).trans coords.symm

theorem affinePoints_natural {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (q : Coord ℂ →ₐ[ℂ] R) :
    affinePoints S (f.comp q) = mapU f.toRingHom (affinePoints R q) := rfl

def embedding (R : Type*) [CommRing R] : U R →* Matrix (Fin 6) (Fin 6) R where
  toFun q := blockMatrix (coords q)
  map_one' := by rw [coords_one, blockMatrix_one]
  map_mul' q r := by
    change blockMatrix (coords (q * r)) = blockMatrix (coords q) * blockMatrix (coords r)
    rw [coords_mul, blockMatrix_mul]

theorem embedding_injective : Function.Injective (embedding R) :=
  blockMatrix_injective.comp coords.injective

theorem embedding_upper (q : U R) (i j : Fin 6) (h : j < i) :
    embedding R q i j = 0 := blockMatrix_below _ _ _ h

theorem embedding_diag (q : U R) (i : Fin 6) : embedding R q i i = 1 :=
  blockMatrix_diag _ _

noncomputable def idempotentAlg [Algebra ℂ R] (e : Idem R) : ℂ × ℂ →ₐ[ℂ] R where
  toFun a := e.1 * algebraMap ℂ R a.1 + (1 - e.1) * algebraMap ℂ R a.2
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    linear_combination -
      (algebraMap ℂ R a.1 - algebraMap ℂ R a.2) *
      (algebraMap ℂ R b.1 - algebraMap ℂ R b.2) * e.2
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  commutes' a := by
    change e.1 * algebraMap ℂ R a + (1 - e.1) * algebraMap ℂ R a = algebraMap ℂ R a
    ring

noncomputable def algIdempotent [Algebra ℂ R] (f : ℂ × ℂ →ₐ[ℂ] R) : Idem R :=
  ⟨f (1, 0), by rw [← map_mul]; simp⟩

noncomputable def idempotentPoints (R : Type*) [CommRing R] [Algebra ℂ R] :
    Idem R ≃ (ℂ × ℂ →ₐ[ℂ] R) where
  toFun := idempotentAlg
  invFun := algIdempotent
  left_inv e := by
    apply Subtype.ext
    change e.1 * algebraMap ℂ R 1 + (1 - e.1) * algebraMap ℂ R 0 = e.1
    simp
  right_inv f := by
    ext a
    change f (1, 0) * algebraMap ℂ R a.1 + (1 - f (1, 0)) * algebraMap ℂ R a.2 = f a
    have hsum : f (1, 0) + f (0, 1) = 1 := by
      rw [← map_add, show ((1, 0) : ℂ × ℂ) + (0, 1) = 1 by ext <;> simp, map_one]
    have ha : ((1, 0) : ℂ × ℂ) * algebraMap ℂ (ℂ × ℂ) a.1 +
        (0, 1) * algebraMap ℂ (ℂ × ℂ) a.2 = a := by
      apply Prod.ext <;> simp
    rw [show 1 - f (1, 0) = f (0, 1) by linear_combination -hsum]
    calc
      _ = f ((1, 0) * algebraMap ℂ (ℂ × ℂ) a.1 + (0, 1) * algebraMap ℂ (ℂ × ℂ) a.2) := by
        rw [map_add, map_mul, map_mul, f.commutes, f.commutes]
      _ = f a := congrArg f ha

theorem idempotentPoints_natural {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (e : Idem R) :
    idempotentPoints S (Idem.map f.toRingHom e) = f.comp (idempotentPoints R e) := by
  ext a
  change f e.1 * algebraMap ℂ S a.1 + (1 - f e.1) * algebraMap ℂ S a.2 =
    f (e.1 * algebraMap ℂ R a.1 + (1 - e.1) * algebraMap ℂ R a.2)
  simp

noncomputable def diagonalAction (R : Type*) [CommRing R] [Algebra ℂ R] :
    rootsTwo R →* (U R ≃* U R) :=
  switchAction.comp (idemRootsIso (R := R)).symm.toMonoidHom

theorem noRootFactorization (n : ℕ) (T : SplitTorusAction n)
    (f : rootsTwo ℂ →* (Fin n → ℂˣ))
    (h : ∀ e : rootsTwo ℂ, T.action ℂ (f e) = diagonalAction ℂ e) : False := by
  apply noFactorization n T (f.comp idemRootsIso.toMonoidHom)
  intro e
  have he := h (idemRootsIso e)
  simpa [diagonalAction] using he

theorem diagonalAction_natural {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (e : rootsTwo R) (q : U R) :
    mapU f.toRingHom (diagonalAction R e q) =
      diagonalAction S (rootsMap f.toRingHom e) (mapU f.toRingHom q) := by
  obtain ⟨i, rfl⟩ := (idemRootsIso (R := R)).surjective e
  have h : rootsMap f.toRingHom (idemRootsIso i) = idemRootsIso (Idem.map f.toRingHom i) := by
    apply Subtype.ext
    exact idemRoots_natural f i
  rw [h]
  simpa [diagonalAction] using switch_natural f.toRingHom i q

theorem matrixPullback_surjective : Function.Surjective matrixPullback := by
  let sectionMap : Coord ℂ →ₐ[ℂ] MvPolynomial (Fin 6 × Fin 6) ℂ :=
    MvPolynomial.aeval (fun i => MvPolynomial.X (coordPositions i))
  have h : matrixPullback.comp sectionMap = AlgHom.id ℂ (Coord ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    change matrixPullback (sectionMap (MvPolynomial.X i)) = MvPolynomial.X i
    rw [show sectionMap (MvPolynomial.X i) = MvPolynomial.X (coordPositions i) from
      MvPolynomial.aeval_X _ _, matrixPullback, MvPolynomial.aeval_X]
    fin_cases i <;> rfl
  exact fun p => ⟨sectionMap p, DFunLike.congr_fun h p⟩

/-- The polynomial matrix map evaluated on an affine point is the block representation. -/
theorem embedding_matches_ring_map [Algebra ℂ R] (p : Coord ℂ →ₐ[ℂ] R) (i j : Fin 6) :
    embedding R (affinePoints R p) i j = p (matrixPullback (MvPolynomial.X (i, j))) := by
  change blockMatrix (coords (coords.symm (coordYoneda ℂ R p))) i j = _
  rw [Equiv.apply_symm_apply]
  change blockMatrix (fun k => p (MvPolynomial.X k)) i j = _
  rw [matrixPullback, MvPolynomial.aeval_X]
  fin_cases i <;> fin_cases j <;> simp [blockMatrix]

theorem matrixClosedImmersion :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom matrixPullback.toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ matrixPullback_surjective

noncomputable def factorSwitch : DiagonalAction where
  points := diagonalAction
  naturality := diagonalAction_natural

theorem noTorusExtension : ¬ExtendsToTorus factorSwitch := by
  rintro ⟨n, A, f, h⟩
  exact noRootFactorization n A (f.points ℂ) (fun u => h ℂ u)

end OMA.S_mo_245079

open OMA.S_mo_245079 OMA.S_mo_245079.AffineModel

theorem OMA.solution : type_of% @OMA.S_mo_245079.main := by
  refine ⟨affine_connected ℂ, affine_smooth ℂ, matrixClosedImmersion, ?_, ⟨factorSwitch, noTorusExtension⟩⟩
  intro R _ _ p
  constructor
  · intro i j h
    rw [← embedding_matches_ring_map]
    exact embedding_upper (affinePoints R p) i j h
  · intro i
    rw [← embedding_matches_ring_map]
    exact embedding_diag (affinePoints R p) i
