import Mathlib

/-! # Correct notion of chain homotopy for linearized homology of augmented DGAs?
https://mathoverflow.net/questions/299047

Use augmented twisted-derivation homotopies. Linearized homology is presented
on total modules by cycles lifted from I/I², modulo I² + d(I).
-/
namespace OMA.S_mo_299047

variable {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

structure Data (k A : Type*) [CommRing k] [Ring A] [Algebra k A] where
  grade : ℤ → Submodule k A
  internal : DirectSum.IsInternal grade
  graded : SetLike.GradedMonoid grade
  d : A →ₗ[k] A
  lowers : ∀ i x, x ∈ grade i → d x ∈ grade (i-1)
  sq : ∀ x, d (d x) = 0
  parity : A →ₗ[k] A
  sign : ∀ i x, x ∈ grade i → parity x = if Even i then x else -x
  leibniz : ∀ x y, d (x*y) = d x * y + parity x * d y
  aug : A →ₐ[k] k
  concentrated : ∀ i, i ≠ 0 → ∀ x ∈ grade i, aug x = 0
  closed : ∀ x, aug (d x) = 0
  evenAug : ∀ x, aug (parity x) = aug x

variable (P : Data k A) (Q : Data k B)

def ideal := P.aug.toLinearMap.ker

def square := ideal P * ideal P

def cycles := ideal P ⊓ (square P).comap P.d

def bounds := square P ⊔ (ideal P).map P.d

def rel : Setoid (cycles P) where
  r x y := x.val - y.val ∈ bounds P
  iseqv := by
    constructor
    · intro x; simp
    · intro x y h; simpa only [neg_sub] using (bounds P).neg_mem h
    · intro x y z h h'; simpa using (bounds P).add_mem h h'

def LH := Quotient (rel P)

structure MapData where
  f : A →ₐ[k] B
  degree : ∀ i x, x ∈ P.grade i → f x ∈ Q.grade i
  commutes : ∀ x, Q.d (f x) = f (P.d x)
  augmented : ∀ x, Q.aug (f x) = P.aug x

def induced (F : MapData P Q) : LH P → LH Q := by
  have hi : ideal P ≤ (ideal Q).comap F.f.toLinearMap := fun x hx => (F.augmented x).trans hx
  have hs : square P ≤ (square Q).comap F.f.toLinearMap := by
    apply Submodule.mul_le.mpr
    intro m hm n hn
    change F.f (m*n) ∈ square Q
    rw [map_mul]; exact Submodule.mul_mem_mul (hi hm) (hi hn)
  refine Quotient.map (fun x => ⟨F.f x.val, hi x.property.1, ?_⟩) ?_
  · change Q.d (F.f x.val) ∈ square Q
    rw [F.commutes]; exact hs x.property.2
  · intro x y h
    change x.val - y.val ∈ square P ⊔ (ideal P).map P.d at h
    change F.f x.val - F.f y.val ∈ bounds Q
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, huv⟩ := Submodule.mem_sup.mp h
    rw [← map_sub, ← huv, map_add, ← F.commutes]
    exact Submodule.add_mem_sup (hs hu) ⟨F.f v, hi hv, rfl⟩

theorem main : ∀ (P : Data k A) (Q : Data k B) (F G : MapData P Q) (H : A →ₗ[k] B),
    (∀ i x, x ∈ P.grade i → H x ∈ Q.grade (i+1)) →
    (∀ x, Q.aug (H x) = 0) →
    (∀ x y, H (x*y) = H x * G.f y + F.f (P.parity x) * H y) →
    (∀ x, F.f x - G.f x = Q.d (H x) + H (P.d x)) →
    induced P Q F = induced P Q G := by sorry

end OMA.S_mo_299047