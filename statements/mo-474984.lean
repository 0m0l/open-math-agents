import Mathlib

/-!
# Kac-Paljutkin Hopf algebra `H_8` and comparison with `D_4` and `Q_8`

Source: https://mathoverflow.net/q/474984
- Question body (remarks): the 8-dimensional Kac-Paljutkin `ℂ^*`-Hopf algebra `H_8`
  is non-commutative and non-cocommutative, hence not isomorphic to any group algebra.
- Answer: `H_8`, `D_4`, and `Q_8` share the same 5-object fusion/Grothendieck ring
  (four 1-dimensional characters and one 2-dimensional irreducible representation with
  the Tambara-Yamagami `ℤ/2 × ℤ/2` fusion rules), while `Rep(H_8)`, `Rep(D_4)`, and
  `Rep(Q_8)` are not tensor equivalent.

Formalization conventions (`ℂ` basis `0=1, 1=x, 2=y, 3=xy, 4=z, 5=xz, 6=yz, 7=xyz`):
- `H8 := Fin 8 → ℂ` with multiplication determined by
  `x^2 = y^2 = 1`, `xy = yx`, `zx = yz`, `zy = xz`, `z^2 = (1 + x + y - xy) / 2`.
- Counit `ε(x) = ε(y) = ε(z) = 1`; comultiplication `Δ(x) = x ⊗ x`, `Δ(y) = y ⊗ y`,
  `Δ(z) = ((1⊗1 + 1⊗x + y⊗1 - y⊗x)/2) * (z ⊗ z)` encoded on `Fin 8 × Fin 8 → ℂ`.
- Antipode `S` fixes `x, y, z` and swaps `xz ↔ yz` (`S^2 = id`); `^*`-involution fixes
  `x, y` and sends `z ↦ z^{-1} = (z + xz + yz - xyz) / 2` (so `Δ(u^*) = Δ(u)^{*⊗*}`
  and `S ∘ * ∘ S ∘ * = id`).
- Faithful Haar state `φ(u) = u_0` satisfies `(φ ⊗ id)Δ(u) = (id ⊗ φ)Δ(u) = φ(u)·1`
  and `φ(u^* u) = ∑_i ‖u_i‖^2 > 0` for `u ≠ 0`.
- Explicit `ℂ^*`-algebra isomorphism `H_8 ≃ₐ[ℂ] (Fin 4 → ℂ) × M_2(ℂ)` (hence semisimple,
  with four 1-dim irreps and one 2-dim irrep).
- Identical Tambara-Yamagami `ℤ/2 × ℤ/2` fusion ring table `kleinMul` for the 5 irreps
  of `H_8`, `D_4 = DihedralGroup 4`, and `Q_8 = QuaternionGroup 2`.
- Second Frobenius-Schur indicators `ν_2(ρ_{H_8}) = 1`, `ν_2(ρ_{D_4}) = 1`, and
  `ν_2(ρ_{Q_8}) = -1` (distinguishing `Rep(Q_8)` from `Rep(H_8)` and `Rep(D_4)`).
- Honestly NOT formalized here: the open question of the smallest
  non-strongly-group-theoretical `ℂ^*`-Hopf algebra, the Drinfeld double `D(H_8)`,
  the non-existence of a Drinfeld twist between `ℂ[D_4]` and `H_8`, and the
  associator/3-cocycle distinction between `Rep(H_8)` and `Rep(D_4)`.

Credit: @yhay81
-/

namespace OMA.S_mo_474984

/-- Underlying vector space of the 8-dimensional Kac-Paljutkin Hopf algebra `H_8`.
Basis order: `0=1, 1=x, 2=y, 3=xy, 4=z, 5=xz, 6=yz, 7=xyz`. -/
abbrev H8 := Fin 8 → ℂ

/-- Tensor square `H_8 ⊗_ℂ H_8` in the product basis. -/
abbrev H8T := Fin 8 × Fin 8 → ℂ

/-- Tensor cube `H_8 ⊗_ℂ H_8 ⊗_ℂ H_8` in the product basis. -/
abbrev H8T3 := Fin 8 × Fin 8 × Fin 8 → ℂ

/-- Standard basis element `e_i` of `H_8`. -/
def e (i : Fin 8) : H8 := fun j => if j = i then 1 else 0

/-- Standard basis element `e_i ⊗ e_j` of `H_8 ⊗ H_8`. -/
def eT (i j : Fin 8) : H8T := fun p => if p = (i, j) then 1 else 0

/-- Unit `1 = e_0` of `H_8`. -/
def h8One : H8 := e 0

/-- Multiplication of basis elements `e_i * e_j` in `H_8`. -/
noncomputable def bmul (i j : Fin 8) : H8 :=
  let a1 := i.val % 2
  let b1 := (i.val / 2) % 2
  let c1 := i.val / 4
  let a2r := j.val % 2
  let b2r := (j.val / 2) % 2
  let c2 := j.val / 4
  let a2 := if c1 = 1 then b2r else a2r
  let b2 := if c1 = 1 then a2r else b2r
  let a := (a1 + a2) % 2
  let b := (b1 + b2) % 2
  if c1 = 1 ∧ c2 = 1 then
    fun k =>
      if k.val = a + 2 * b then (1 / 2 : ℂ)
      else if k.val = ((a + 1) % 2) + 2 * b then (1 / 2 : ℂ)
      else if k.val = a + 2 * ((b + 1) % 2) then (1 / 2 : ℂ)
      else if k.val = ((a + 1) % 2) + 2 * ((b + 1) % 2) then -(1 / 2 : ℂ)
      else 0
  else
    fun k => if k.val = a + 2 * b + 4 * ((c1 + c2) % 2) then 1 else 0

/-- Bilinear multiplication on `H_8`. -/
noncomputable def h8Mul (u v : H8) : H8 :=
  fun k => ∑ i : Fin 8, ∑ j : Fin 8, u i * v j * bmul i j k

/-- Multiplication on `H_8 ⊗ H_8`. -/
noncomputable def h8TMul (U V : H8T) : H8T :=
  fun p => ∑ i1 : Fin 8, ∑ j1 : Fin 8, ∑ i2 : Fin 8, ∑ j2 : Fin 8,
    U (i1, j1) * V (i2, j2) * bmul i1 i2 p.1 * bmul j1 j2 p.2

/-- Counit `ε : H_8 → ℂ`, sending all generators `x, y, z` to `1`. -/
def h8Eps (u : H8) : ℂ := ∑ i : Fin 8, u i

/-- Comultiplication on basis elements of `H_8`. -/
noncomputable def h8DeltaB (i : Fin 8) : H8T :=
  let Dx : H8T := eT 1 1
  let Dy : H8T := eT 2 2
  let J : H8T := fun p => (1 / 2 : ℂ) * (eT 0 0 p + eT 0 1 p + eT 2 0 p - eT 2 1 p)
  let Dz : H8T := h8TMul J (eT 4 4)
  match i with
  | 0 => eT 0 0
  | 1 => Dx
  | 2 => Dy
  | 3 => h8TMul Dx Dy
  | 4 => Dz
  | 5 => h8TMul Dx Dz
  | 6 => h8TMul Dy Dz
  | 7 => h8TMul (h8TMul Dx Dy) Dz

/-- Linear comultiplication `Δ : H_8 → H_8 ⊗ H_8`. -/
noncomputable def h8Delta (u : H8) : H8T :=
  fun p => ∑ i : Fin 8, u i * h8DeltaB i p

/-- Opposite comultiplication `τ ∘ Δ`. -/
noncomputable def h8DeltaOp (u : H8) : H8T := fun p => h8Delta u (p.2, p.1)

/-- Antipode `S : H_8 → H_8` (`S(x)=x, S(y)=y, S(z)=z`, swapping `xz ↔ yz`). -/
def h8S (u : H8) : H8 :=
  fun k => match k with
    | 5 => u 6
    | 6 => u 5
    | _ => u k

/-- Action of the `^*`-involution on basis elements (`x^*=x, y^*=y, z^*=z^{-1}`). -/
noncomputable def h8StarB (i : Fin 8) : H8 :=
  let zinv : H8 := fun k => match k with
    | 4 => (1 / 2 : ℂ) | 5 => (1 / 2 : ℂ) | 6 => (1 / 2 : ℂ) | 7 => -(1 / 2 : ℂ) | _ => 0
  match i with
  | 0 => e 0
  | 1 => e 1
  | 2 => e 2
  | 3 => e 3
  | 4 => zinv
  | 5 => h8Mul zinv (e 1)
  | 6 => h8Mul zinv (e 2)
  | 7 => h8Mul zinv (e 3)

/-- Conjugate-linear `^*`-involution on `H_8`. -/
noncomputable def h8Star (u : H8) : H8 :=
  fun k => ∑ i : Fin 8, star (u i) * h8StarB i k

/-- Conjugate-linear `^*`-involution `* ⊗ *` on `H_8 ⊗ H_8`. -/
noncomputable def h8TStar (U : H8T) : H8T :=
  fun p => ∑ i : Fin 8, ∑ j : Fin 8, star (U (i, j)) * h8StarB i p.1 * h8StarB j p.2

/-- Normalized two-sided integral `Λ = (1/8) ∑_{i=0}^7 e_i ∈ H_8`. -/
noncomputable def h8Lam : H8 := fun _ => (1 / 8 : ℂ)

/-- Faithful Haar state `φ(u) = u_0` on `H_8`. -/
def h8Haar (u : H8) : ℂ := u 0

/-- Coassociativity maps `(Δ ⊗ id) ∘ Δ` and `(id ⊗ Δ) ∘ Δ`. -/
noncomputable def h8DeltaL (u : H8) : H8T3 :=
  fun t => ∑ a : Fin 8, h8Delta u (a, t.2.2) * h8DeltaB a (t.1, t.2.1)

noncomputable def h8DeltaR (u : H8) : H8T3 :=
  fun t => ∑ b : Fin 8, h8Delta u (t.1, b) * h8DeltaB b (t.2.1, t.2.2)

/-- Multiplication map `m : H_8 ⊗ H_8 → H_8`. -/
noncomputable def h8MulVec (U : H8T) : H8 :=
  fun k => ∑ a : Fin 8, ∑ b : Fin 8, U (a, b) * bmul a b k

/-- Explicit 1-dimensional characters `χ_0, χ_1, χ_2, χ_3` of `H_8`:
`(x,y,z) ↦ (1,1,1), (1,1,-1), (-1,-1,i), (-1,-1,-i)`. -/
def h8Chi (r : Fin 4) (u : H8) : ℂ :=
  let (cx, cy, cz) : ℂ × ℂ × ℂ := match r with
    | 0 => (1, 1, 1)
    | 1 => (1, 1, -1)
    | 2 => (-1, -1, Complex.I)
    | 3 => (-1, -1, -Complex.I)
  u 0 + cx * u 1 + cy * u 2 + cx * cy * u 3 +
    cz * (u 4 + cx * u 5 + cy * u 6 + cx * cy * u 7)

/-- Explicit 2-dimensional irreducible representation `ρ : H_8 → M_2(ℂ)`:
`x ↦ diag(1,-1)`, `y ↦ diag(-1,1)`, `z ↦ [[0,1],[1,0]]`. -/
def h8Rho (u : H8) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u 0 + u 1 - u 2 - u 3, u 4 + u 5 - u 6 - u 7;
     u 4 - u 5 + u 6 - u 7, u 0 - u 1 + u 2 - u 3]

/-- Character `χ_ρ = tr ∘ ρ` of the 2-dim irrep of `H_8`. -/
def h8RhoTr (u : H8) : ℂ := (h8Rho u).trace

/-- Artin-Wedderburn `^*`-algebra map `H_8 → (Fin 4 → ℂ) × M_2(ℂ)`. -/
def h8AW (u : H8) : (Fin 4 → ℂ) × Matrix (Fin 2) (Fin 2) ℂ :=
  (fun r => h8Chi r u, h8Rho u)

/-- Irrep characters of `H_8` (`0..3` = `χ_r`, `4` = `ρ`). -/
def h8IrrepTr (a : Fin 5) (u : H8) : ℂ :=
  match a with
  | ⟨0, _⟩ => h8Chi 0 u
  | ⟨1, _⟩ => h8Chi 1 u
  | ⟨2, _⟩ => h8Chi 2 u
  | ⟨3, _⟩ => h8Chi 3 u
  | ⟨4, _⟩ => h8RhoTr u

/-- Tensor-product character `(χ_a ⊗ χ_b) ∘ Δ` on `H_8`. -/
noncomputable def h8TensorTr (a b : Fin 5) (u : H8) : ℂ :=
  ∑ i : Fin 8, ∑ j : Fin 8, h8Delta u (i, j) * h8IrrepTr a (e i) * h8IrrepTr b (e j)

/-- Four 1-dim characters and one 2-dim character of `D_4 = DihedralGroup 4`. -/
def d4RhoTr (g : DihedralGroup 4) : ℂ :=
  match g with
  | .r i => if i.val = 0 then 2 else if i.val = 2 then -2 else 0
  | .sr _ => 0

def d4Chi (r : Fin 4) (g : DihedralGroup 4) : ℂ :=
  match r, g with
  | 0, _ => 1
  | 1, .r _ => 1
  | 1, .sr _ => -1
  | 2, .r i => if i.val % 2 = 0 then 1 else -1
  | 2, .sr i => if i.val % 2 = 0 then 1 else -1
  | 3, .r i => if i.val % 2 = 0 then 1 else -1
  | 3, .sr i => if i.val % 2 = 0 then -1 else 1

def d4IrrepTr (a : Fin 5) (g : DihedralGroup 4) : ℂ :=
  match a with
  | ⟨0, _⟩ => d4Chi 0 g
  | ⟨1, _⟩ => d4Chi 1 g
  | ⟨2, _⟩ => d4Chi 2 g
  | ⟨3, _⟩ => d4Chi 3 g
  | ⟨4, _⟩ => d4RhoTr g

/-- Four 1-dim characters and one 2-dim character of `Q_8 = QuaternionGroup 2`. -/
def q8RhoTr (g : QuaternionGroup 2) : ℂ :=
  match g with
  | .a i => if i.val = 0 then 2 else if i.val = 2 then -2 else 0
  | .xa _ => 0

def q8Chi (r : Fin 4) (g : QuaternionGroup 2) : ℂ :=
  match r, g with
  | 0, _ => 1
  | 1, .a _ => 1
  | 1, .xa _ => -1
  | 2, .a i => if i.val % 2 = 0 then 1 else -1
  | 2, .xa i => if i.val % 2 = 0 then 1 else -1
  | 3, .a i => if i.val % 2 = 0 then 1 else -1
  | 3, .xa i => if i.val % 2 = 0 then -1 else 1

def q8IrrepTr (a : Fin 5) (g : QuaternionGroup 2) : ℂ :=
  match a with
  | ⟨0, _⟩ => q8Chi 0 g
  | ⟨1, _⟩ => q8Chi 1 g
  | ⟨2, _⟩ => q8Chi 2 g
  | ⟨3, _⟩ => q8Chi 3 g
  | ⟨4, _⟩ => q8RhoTr g

/-- Tambara-Yamagami `ℤ/2 × ℤ/2` fusion rule shared by `H_8`, `D_4`, and `Q_8`
(`0..3` = Klein-4 invertible objects, `4` = unique 2-dim non-invertible object). -/
def kleinMul (a b : Fin 5) : Fin 5 → ℂ :=
  if a.val < 4 ∧ b.val < 4 then
    let c := match a.val, b.val with
      | 0, y => y | y, 0 => y
      | 1, 1 => 0 | 2, 2 => 0 | 3, 3 => 0
      | 1, 2 => 3 | 2, 1 => 3 | 1, 3 => 2 | 3, 1 => 2
      | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0
    fun d => if d.val = c then 1 else 0
  else if a.val = 4 ∧ b.val = 4 then
    fun d => if d.val < 4 then 1 else 0
  else
    fun d => if d.val = 4 then 1 else 0

theorem main : (∀ u v w : H8, h8Mul (h8Mul u v) w = h8Mul u (h8Mul v w)) ∧ (∀ u : H8, h8Mul h8One u = u ∧ h8Mul u h8One = u) ∧ (h8Mul (e 4) (e 1) ≠ h8Mul (e 1) (e 4)) ∧ (∀ u v : H8, h8Delta (h8Mul u v) = h8TMul (h8Delta u) (h8Delta v)) ∧ (h8Delta h8One = eT 0 0) ∧ (∀ u : H8, h8DeltaL u = h8DeltaR u) ∧ (∀ u v : H8, h8Eps (h8Mul u v) = h8Eps u * h8Eps v) ∧ (h8Eps h8One = 1) ∧ (∀ u : H8, (fun k => ∑ a : Fin 8, h8Delta u (a, k) * h8Eps (e a)) = u ∧ (fun k => ∑ a : Fin 8, h8Delta u (k, a) * h8Eps (e a)) = u) ∧ (h8Delta (e 4) ≠ h8DeltaOp (e 4)) ∧ (∀ u v : H8, h8S (h8Mul u v) = h8Mul (h8S v) (h8S u)) ∧ (∀ u : H8, h8S (h8S u) = u) ∧ (∀ u : H8, h8MulVec (fun p => ∑ a : Fin 8, h8Delta u (a, p.2) * h8S (e a) p.1) = h8Eps u • h8One ∧ h8MulVec (fun p => ∑ b : Fin 8, h8Delta u (p.1, b) * h8S (e b) p.2) = h8Eps u • h8One) ∧ (∀ u v : H8, h8Star (h8Mul u v) = h8Mul (h8Star v) (h8Star u)) ∧ (∀ u : H8, h8Star (h8Star u) = u) ∧ (∀ u : H8, h8Delta (h8Star u) = h8TStar (h8Delta u)) ∧ (∀ u : H8, h8Eps (h8Star u) = star (h8Eps u)) ∧ (∀ u : H8, h8S (h8Star (h8S (h8Star u))) = u) ∧ (∀ u : H8, (fun k => ∑ a : Fin 8, h8Haar (e a) * h8Delta u (a, k)) = h8Haar u • h8One ∧ (fun k => ∑ b : Fin 8, h8Haar (e b) * h8Delta u (k, b)) = h8Haar u • h8One) ∧ (∀ u : H8, u ≠ 0 → 0 < (h8Haar (h8Mul (h8Star u) u)).re ∧ (h8Haar (h8Mul (h8Star u) u)).im = 0) ∧ (∀ u : H8, h8Mul u h8Lam = h8Eps u • h8Lam ∧ h8Mul h8Lam u = h8Eps u • h8Lam) ∧ (Function.Bijective h8AW ∧ h8AW h8One = (fun _ => 1, 1) ∧ (∀ u v : H8, h8AW (h8Mul u v) = (fun r => (h8AW u).1 r * (h8AW v).1 r, (h8AW u).2 * (h8AW v).2)) ∧ (∀ u : H8, h8AW (h8Star u) = (fun r => star ((h8AW u).1 r), (h8AW u).2.conjTranspose))) ∧ (∀ a b : Fin 5, ∀ u : H8, h8TensorTr a b u = ∑ d : Fin 5, kleinMul a b d * h8IrrepTr d u) ∧ (∀ a b : Fin 5, ∀ g : DihedralGroup 4, d4IrrepTr a g * d4IrrepTr b g = ∑ d : Fin 5, kleinMul a b d * d4IrrepTr d g) ∧ (∀ a b : Fin 5, ∀ g : QuaternionGroup 2, q8IrrepTr a g * q8IrrepTr b g = ∑ d : Fin 5, kleinMul a b d * q8IrrepTr d g) ∧ (h8RhoTr (h8MulVec (h8Delta h8Lam)) = 1 ∧ (∑ g : DihedralGroup 4, d4RhoTr (g * g)) / 8 = 1 ∧ (∑ g : QuaternionGroup 2, q8RhoTr (g * g)) / 8 = -1) := by sorry

end OMA.S_mo_474984
