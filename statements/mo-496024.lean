import Mathlib.Logic.Basic

/-!
# MathOverflow 496024: Cohomology Algebra of a Finite-Dimensional Hopf Algebra in Characteristic `p`

For an odd prime `p` and `k = 𝔽_p`, consider the truncated polynomial Hopf algebras
* `H* = k[x, y, z] / (x^p, y^p, z^p)` and
* `B* = k[x, y, z] / (x^(p²), y^(p²), z^(p²))`

with `x, y` primitive (`Δ(x) = x ⊗ 1 + 1 ⊗ x`, `Δ(y) = y ⊗ 1 + 1 ⊗ y`) and
`Δ(z) = z ⊗ 1 + 1 ⊗ z + x ⊗ y`.

We formalize from first principles:
1. Finite-dimensional augmented coalgebras over `𝔽_p`, coalgebra isomorphisms, tensor products,
   and the reduced cobar complex `Ω¹(C) —d¹→ Ω²(C) —d²→ Ω³(C)` computing `Ext¹_C(k, k)` and
   `Ext²_C(k, k)`.
2. For every odd prime `p`, both `H*(p)` and `B*(p)` are genuine augmented coalgebras, with
   `dim Ext¹_{H*}(k, k) = 2`, `dim Ext¹_{H* ⊗ H*}(k, k) = 4`, and `dim Ext¹_{B*}(k, k) = 4`.
3. For every odd prime `p`, `dim Ext²_{H*}(k, k) ≥ 5` and `dim Ext²_{H* ⊗ H*}(k, k) ≥ 14`,
   while the Bockstein-power cochain `Ω_z = β P⁰[z]` is a non-trivial cobar 2-cocycle in `H*(p)`
   but supports the non-zero Kudo transgression differential
   `d²(Ω_z) = x^p ⊗ Ω_y - Ω_x ⊗ y^p ≠ 0` in `Ω³(B*(p))`.
4. For `p = 3`, `dim Ext²_{B*(3)}(𝔽₃, 𝔽₃) ≤ 13 < 14 ≤ dim Ext²_{H*(3) ⊗ H*(3)}(𝔽₃, 𝔽₃)`,
   proving that `B*(3)` is not isomorphic to `H*(3) ⊗ H*(3)` as a coalgebra.
-/

namespace OMA.S_mo_496024

/-- First-principles predicate for an odd prime `p`. -/
def IsOddPrime (p : Nat) : Prop :=
  3 ≤ p ∧ p % 2 = 1 ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

/-- Standard binomial coefficient. -/
def natBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natBinom n k + natBinom n (k + 1)

/-- Arithmetic in `𝔽_p` represented on `Fin p`. -/
def fpZero {p : Nat} (hp : 0 < p) : Fin p := ⟨0, hp⟩

def fpOne {p : Nat} (hp : 1 < p) : Fin p := ⟨1, hp⟩

def fpOfNat {p : Nat} (hp : 0 < p) (n : Nat) : Fin p := ⟨n % p, Nat.mod_lt n hp⟩

def fpAdd {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpNeg {p : Nat} (a : Fin p) : Fin p :=
  ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpSub {p : Nat} (a b : Fin p) : Fin p := fpAdd a (fpNeg b)

def fpMul {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Finite sum over `Fin n` in `𝔽_p`. -/
def fpSum {p : Nat} (hp : 0 < p) : ∀ {n : Nat}, (Fin n → Fin p) → Fin p
  | 0, _ => fpZero hp
  | _ + 1, f => fpAdd (f ⟨0, Nat.zero_lt_succ _⟩) (fpSum hp (fun i => f i.succ))

/-- Raw data of a finite-dimensional augmented coalgebra over `𝔽_p`. -/
structure RawCoalg (p : Nat) where
  dim : Nat
  delta : Fin dim → Fin dim → Fin dim → Fin p
  eps : Fin dim → Fin p
  unitIdx : Fin dim

/-- Coassociativity and counit axioms for a finite-dimensional augmented coalgebra over `𝔽_p`. -/
def IsCoalg {p : Nat} (hp : 1 < p) (C : RawCoalg p) : Prop :=
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  C.eps C.unitIdx = fpOne hp ∧
  (∀ a b, C.delta C.unitIdx a b =
    if a = C.unitIdx ∧ b = C.unitIdx then fpOne hp else fpZero hp0) ∧
  (∀ m a b c,
    fpSum hp0 (fun x => fpMul (C.delta m x c) (C.delta x a b)) =
    fpSum hp0 (fun y => fpMul (C.delta m a y) (C.delta y b c))) ∧
  (∀ m b,
    fpSum hp0 (fun a => fpMul (C.eps a) (C.delta m a b)) =
    if m = b then fpOne hp else fpZero hp0) ∧
  (∀ m a,
    fpSum hp0 (fun b => fpMul (C.delta m a b) (C.eps b)) =
    if m = a then fpOne hp else fpZero hp0)

/-- An isomorphism of coalgebras over `𝔽_p` (invertible linear map preserving `Δ` and `ε`). -/
structure CoalgIso {p : Nat} (hp : 1 < p) (C D : RawCoalg p) where
  toMat : Fin C.dim → Fin D.dim → Fin p
  invMat : Fin D.dim → Fin C.dim → Fin p
  left_inv : ∀ i j,
    fpSum (Nat.lt_trans Nat.zero_lt_one hp) (fun k => fpMul (toMat i k) (invMat k j)) =
    if i = j then fpOne hp else fpZero (Nat.lt_trans Nat.zero_lt_one hp)
  right_inv : ∀ i j,
    fpSum (Nat.lt_trans Nat.zero_lt_one hp) (fun k => fpMul (invMat i k) (toMat k j)) =
    if i = j then fpOne hp else fpZero (Nat.lt_trans Nat.zero_lt_one hp)
  map_eps : ∀ m,
    fpSum (Nat.lt_trans Nat.zero_lt_one hp) (fun n => fpMul (toMat m n) (D.eps n)) = C.eps m
  map_delta : ∀ m a' b',
    fpSum (Nat.lt_trans Nat.zero_lt_one hp) (fun n => fpMul (toMat m n) (D.delta n a' b')) =
    fpSum (Nat.lt_trans Nat.zero_lt_one hp) (fun a =>
      fpSum (Nat.lt_trans Nat.zero_lt_one hp) (fun b =>
        fpMul (C.delta m a b) (fpMul (toMat a a') (toMat b b'))))

/-- Pair encoding `Fin m × Fin n → Fin (m * n)` and its projections. -/
def pairIdx {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val * n + b.val, by
    have h1 : a.val * n + b.val < (a.val + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left b.isLt _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right n a.isLt)⟩

def pairFst {m n : Nat} (idx : Fin (m * n)) : Fin m :=
  ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm m n))⟩

def pairSnd {m n : Nat} (hn : 0 < n) (idx : Fin (m * n)) : Fin n :=
  ⟨idx.val % n, Nat.mod_lt _ hn⟩

/-- Tensor product of two augmented coalgebras over `𝔽_p`. -/
def coalgTensor {p : Nat} (C D : RawCoalg p) (hD : 0 < D.dim) : RawCoalg p where
  dim := C.dim * D.dim
  delta m a b :=
    fpMul (C.delta (pairFst m) (pairFst a) (pairFst b))
          (D.delta (pairSnd hD m) (pairSnd hD a) (pairSnd hD b))
  eps m := fpMul (C.eps (pairFst m)) (D.eps (pairSnd hD m))
  unitIdx := pairIdx C.unitIdx D.unitIdx

/-- Triple encoding `Fin N × Fin N × Fin N → Fin (N * N * N)` for monomials `x^i y^j z^k`. -/
def monIdx {N : Nat} (i j k : Fin N) : Fin (N * N * N) :=
  pairIdx (pairIdx i j) k

def monI {N : Nat} (idx : Fin (N * N * N)) : Fin N :=
  pairFst (pairFst idx)

def monJ {N : Nat} (hN : 0 < N) (idx : Fin (N * N * N)) : Fin N :=
  pairSnd hN (pairFst idx)

def monK {N : Nat} (hN : 0 < N) (idx : Fin (N * N * N)) : Fin N :=
  pairSnd hN idx

/-- Exact closed-form comultiplication structure constant of `k[x,y,z]/(x^N, y^N, z^N)`
with `Δ(x) = x ⊗ 1 + 1 ⊗ x`, `Δ(y) = y ⊗ 1 + 1 ⊗ y`, `Δ(z) = z ⊗ 1 + 1 ⊗ z + x ⊗ y`. -/
def heisDeltaCoeff (p N : Nat) (hp : 0 < p) (hN : 0 < N)
    (m a b : Fin (N * N * N)) : Fin p :=
  let i := (monI m).val
  let j := (monJ hN m).val
  let k := (monK hN m).val
  let la := (monI a).val
  let lb := (monJ hN a).val
  let lc := (monK hN a).val
  let ra := (monI b).val
  let rb := (monJ hN b).val
  let rc := (monK hN b).val
  if lc + rc ≤ k then
    let k3 := k - lc - rc
    if k3 ≤ la ∧ k3 ≤ rb ∧ (la - k3) + ra = i ∧ lb + (rb - k3) = j then
      fpOfNat hp (natBinom i (la - k3) * natBinom j lb * natBinom k lc * natBinom (k - lc) rc)
    else fpZero hp
  else fpZero hp

/-- The truncated Heisenberg Hopf coalgebra `𝔽_p[x, y, z] / (x^N, y^N, z^N)`. -/
def heisenbergCoalg (p N : Nat) (hp : 1 < p) (hN : 0 < N) : RawCoalg p where
  dim := N * N * N
  delta := heisDeltaCoeff p N (Nat.lt_trans Nat.zero_lt_one hp) hN
  eps m := if m = monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ then fpOne hp else fpZero (Nat.lt_trans Nat.zero_lt_one hp)
  unitIdx := monIdx ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩

/-- `H*(p) = 𝔽_p[x, y, z] / (x^p, y^p, z^p)`. -/
def HStar (p : Nat) (hp : IsOddPrime p) : RawCoalg p :=
  heisenbergCoalg p p (Nat.lt_of_lt_of_le (by decide) hp.1) (Nat.lt_of_lt_of_le (by decide) hp.1)

/-- `B*(p) = 𝔽_p[x, y, z] / (x^(p²), y^(p²), z^(p²))`. -/
def BStar (p : Nat) (hp : IsOddPrime p) : RawCoalg p :=
  heisenbergCoalg p (p * p) (Nat.lt_of_lt_of_le (by decide) hp.1) (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hp.1) (Nat.lt_of_lt_of_le (by decide) hp.1))

/-- Augmentation ideal `ker(ε)` of `C`. -/
def InAug {p : Nat} (hp : 0 < p) (C : RawCoalg p) (v : Fin C.dim → Fin p) : Prop :=
  fpSum hp (fun m => fpMul (v m) (C.eps m)) = fpZero hp

/-- Tensor square `ker(ε) ⊗ ker(ε)` inside `C ⊗ C`. -/
def InAug2 {p : Nat} (hp : 0 < p) (C : RawCoalg p) (w : Fin C.dim → Fin C.dim → Fin p) : Prop :=
  (∀ b, fpSum hp (fun a => fpMul (w a b) (C.eps a)) = fpZero hp) ∧
  (∀ a, fpSum hp (fun b => fpMul (w a b) (C.eps b)) = fpZero hp)

/-- Reduced comultiplication `Δ̄(e_m) = Δ(e_m) - e_m ⊗ 1 - 1 ⊗ e_m + ε(e_m) (1 ⊗ 1)`. -/
def redDelta {p : Nat} (hp : 1 < p) (C : RawCoalg p) (m a b : Fin C.dim) : Fin p :=
  let hp0 := Nat.lt_trans Nat.zero_lt_one hp
  let t1 := if a = m ∧ b = C.unitIdx then fpOne hp else fpZero hp0
  let t2 := if a = C.unitIdx ∧ b = m then fpOne hp else fpZero hp0
  let t3 := if a = C.unitIdx ∧ b = C.unitIdx then C.eps m else fpZero hp0
  fpAdd (fpSub (fpSub (C.delta m a b) t1) t2) t3

/-- Cobar differential `d¹ : Ω¹(C) → Ω²(C)`. -/
def cobarD1 {p : Nat} (hp : 1 < p) (C : RawCoalg p) (v : Fin C.dim → Fin p)
    (a b : Fin C.dim) : Fin p :=
  fpSum (Nat.lt_trans Nat.zero_lt_one hp) (fun m => fpMul (v m) (redDelta hp C m a b))

/-- Cobar differential `d² : Ω²(C) → Ω³(C)`. -/
def cobarD2 {p : Nat} (hp : 1 < p) (C : RawCoalg p) (w : Fin C.dim → Fin C.dim → Fin p)
    (a b c : Fin C.dim) : Fin p :=
  let hp0 := Nat.lt_trans Nat.zero_lt_one hp
  fpSub
    (fpSum hp0 (fun x => fpMul (w x c) (redDelta hp C x a b)))
    (fpSum hp0 (fun y => fpMul (w a y) (redDelta hp C y b c)))

/-- Primitive elements `Ext¹_C(𝔽_p, 𝔽_p) = ker(d¹ : Ω¹(C) → Ω²(C))`. -/
def IsPrim {p : Nat} (hp : 1 < p) (C : RawCoalg p) (v : Fin C.dim → Fin p) : Prop :=
  InAug (Nat.lt_trans Nat.zero_lt_one hp) C v ∧
  ∀ a b, cobarD1 hp C v a b = fpZero (Nat.lt_trans Nat.zero_lt_one hp)

/-- Cobar 2-cocycles `ker(d² : Ω²(C) → Ω³(C))`. -/
def IsCobar2Cocycle {p : Nat} (hp : 1 < p) (C : RawCoalg p)
    (w : Fin C.dim → Fin C.dim → Fin p) : Prop :=
  InAug2 (Nat.lt_trans Nat.zero_lt_one hp) C w ∧
  ∀ a b c, cobarD2 hp C w a b c = fpZero (Nat.lt_trans Nat.zero_lt_one hp)

/-- Cobar 2-coboundaries `im(d¹ : Ω¹(C) → Ω²(C))`. -/
def IsCobar2Coboundary {p : Nat} (hp : 1 < p) (C : RawCoalg p)
    (w : Fin C.dim → Fin C.dim → Fin p) : Prop :=
  ∃ v : Fin C.dim → Fin p,
    InAug (Nat.lt_trans Nat.zero_lt_one hp) C v ∧
    ∀ a b, cobarD1 hp C v a b = w a b

/-- `dim Ext¹_C(𝔽_p, 𝔽_p) = d`. -/
def Ext1Dim {p : Nat} (hp : 1 < p) (C : RawCoalg p) (d : Nat) : Prop :=
  let hp0 := Nat.lt_trans Nat.zero_lt_one hp
  ∃ basis : Fin d → (Fin C.dim → Fin p),
    (∀ i, IsPrim hp C (basis i)) ∧
    (∀ c : Fin d → Fin p,
      (∀ m, fpSum hp0 (fun i => fpMul (c i) (basis i m)) = fpZero hp0) →
      ∀ i, c i = fpZero hp0) ∧
    (∀ v, IsPrim hp C v →
      ∃ c : Fin d → Fin p, ∀ m, v m = fpSum hp0 (fun i => fpMul (c i) (basis i m)))

/-- `dim Ext²_C(𝔽_p, 𝔽_p) ≥ d`. -/
def Ext2DimAtLeast {p : Nat} (hp : 1 < p) (C : RawCoalg p) (d : Nat) : Prop :=
  let hp0 := Nat.lt_trans Nat.zero_lt_one hp
  ∃ cocycles : Fin d → (Fin C.dim → Fin C.dim → Fin p),
    (∀ i, IsCobar2Cocycle hp C (cocycles i)) ∧
    (∀ c : Fin d → Fin p,
      IsCobar2Coboundary hp C (fun a b => fpSum hp0 (fun i => fpMul (c i) (cocycles i a b))) →
      ∀ i, c i = fpZero hp0)

/-- `dim Ext²_C(𝔽_p, 𝔽_p) ≤ d` (existence of a linear map `ker(d²) → 𝔽_p^d` with kernel `⊆ im(d¹)`). -/
def Ext2DimAtMost {p : Nat} (hp : 1 < p) (C : RawCoalg p) (d : Nat) : Prop :=
  let hp0 := Nat.lt_trans Nat.zero_lt_one hp
  ∃ Φ : (Fin C.dim → Fin C.dim → Fin p) → (Fin d → Fin p),
    (∀ w₁ w₂ i, Φ (fun a b => fpAdd (w₁ a b) (w₂ a b)) i = fpAdd (Φ w₁ i) (Φ w₂ i)) ∧
    (∀ c w i, Φ (fun a b => fpMul c (w a b)) i = fpMul c (Φ w i)) ∧
    (∀ w, IsCobar2Cocycle hp C w → (∀ i, Φ w i = fpZero hp0) → IsCobar2Coboundary hp C w)

/-- Explicit Bockstein-power cobar 2-cochain `Ω_z = β P⁰[z]` in `Ω²(heisenbergCoalg p N)`:
`((Δ_ℤ(z)^p - z^p ⊗ 1 - 1 ⊗ z^p - x^p ⊗ y^p) / p) mod p`. -/
def omegaZ (p N : Nat) (hp : 0 < p) (hN : 0 < N)
    (a b : Fin (N * N * N)) : Fin p :=
  let la := (monI a).val
  let lb := (monJ hN a).val
  let lc := (monK hN a).val
  let ra := (monI b).val
  let rb := (monJ hN b).val
  let rc := (monK hN b).val
  if lb = 0 ∧ ra = 0 ∧ la = rb ∧ lc + rc + la = p ∧ lc < p ∧ rc < p ∧ la < p then
    fpOfNat hp ((natBinom p lc * natBinom (p - lc) rc) / p)
  else fpZero hp

/-- Explicit Bockstein-power cobar 2-cocycle `Ω_x = β P⁰[x]`. -/
def omegaX (p N : Nat) (hp : 0 < p) (hN : 0 < N)
    (a b : Fin (N * N * N)) : Fin p :=
  let la := (monI a).val
  let lb := (monJ hN a).val
  let lc := (monK hN a).val
  let ra := (monI b).val
  let rb := (monJ hN b).val
  let rc := (monK hN b).val
  if lb = 0 ∧ lc = 0 ∧ rb = 0 ∧ rc = 0 ∧ 0 < la ∧ la < p ∧ la + ra = p then
    fpOfNat hp (natBinom p la / p)
  else fpZero hp

/-- Explicit Bockstein-power cobar 2-cocycle `Ω_y = β P⁰[y]`. -/
def omegaY (p N : Nat) (hp : 0 < p) (hN : 0 < N)
    (a b : Fin (N * N * N)) : Fin p :=
  let la := (monI a).val
  let lb := (monJ hN a).val
  let lc := (monK hN a).val
  let ra := (monI b).val
  let rb := (monJ hN b).val
  let rc := (monK hN b).val
  if la = 0 ∧ lc = 0 ∧ ra = 0 ∧ rc = 0 ∧ 0 < lb ∧ lb < p ∧ lb + rb = p then
    fpOfNat hp (natBinom p lb / p)
  else fpZero hp

/-- Kudo transgression target `x^p ⊗ Ω_y - Ω_x ⊗ y^p` in `Ω³(B*(p))`. -/
def kudoTarget (p : Nat) (hp : IsOddPrime p)
    (a b c : Fin ((p * p) * (p * p) * (p * p))) : Fin p :=
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hN : 0 < p * p := Nat.mul_pos hp0 hp0
  have hlt : p < p * p := by
    have h3 := hp.1
    calc p = p * 1 := (Nat.mul_one p).symm
      _ < p * p := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide) hp.1) hp0
  let xp := monIdx ⟨p, hlt⟩ ⟨0, hN⟩ ⟨0, hN⟩
  let yp := monIdx ⟨0, hN⟩ ⟨p, hlt⟩ ⟨0, hN⟩
  fpSub
    (if a = xp then omegaY p (p * p) hp0 hN b c else fpZero hp0)
    (if c = yp then omegaX p (p * p) hp0 hN a b else fpZero hp0)

/--
Main theorem for MathOverflow 496024:
1. For every odd prime `p`, `H*(p)` and `B*(p)` are genuine augmented coalgebras over `𝔽_p`
   with `dim Ext¹(H*(p)) = 2`, `dim Ext¹(H*(p) ⊗ H*(p)) = 4`, and `dim Ext¹(B*(p)) = 4`.
2. For every odd prime `p`, `dim Ext²(H*(p)) ≥ 5` and `dim Ext²(H*(p) ⊗ H*(p)) ≥ 14`,
   while `Ω_z = β P⁰[z]` is a non-trivial cobar 2-cocycle in `H*(p)` whose cobar differential
   in `B*(p)` satisfies the exact Kudo transgression identity
   `d²_{B*(p)}(Ω_z) = x^p ⊗ Ω_y - Ω_x ⊗ y^p ≠ 0`.
3. For `p = 3`, `dim Ext²(B*(3)) ≤ 13`.
4. Consequently, `B*(3)` is not isomorphic to `H*(3) ⊗ H*(3)` as a coalgebra over `𝔽₃`.
-/
theorem main :
    (∀ p (hp : IsOddPrime p),
      have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
      have hHpos : 0 < (HStar p hp).dim := Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hp.1) (Nat.lt_of_lt_of_le (by decide) hp.1)) (Nat.lt_of_lt_of_le (by decide) hp.1)
      IsCoalg hp1 (HStar p hp) ∧
      IsCoalg hp1 (BStar p hp) ∧
      Ext1Dim hp1 (HStar p hp) 2 ∧
      Ext1Dim hp1 (coalgTensor (HStar p hp) (HStar p hp) hHpos) 4 ∧
      Ext1Dim hp1 (BStar p hp) 4) ∧
    (∀ p (hp : IsOddPrime p),
      have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
      have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
      have hHpos : 0 < (HStar p hp).dim := Nat.mul_pos (Nat.mul_pos hp0 hp0) hp0
      have hN : 0 < p * p := Nat.mul_pos hp0 hp0
      Ext2DimAtLeast hp1 (HStar p hp) 5 ∧
      Ext2DimAtLeast hp1 (coalgTensor (HStar p hp) (HStar p hp) hHpos) 14 ∧
      IsCobar2Cocycle hp1 (HStar p hp) (omegaZ p p hp0 hp0) ∧
      ¬ IsCobar2Coboundary hp1 (HStar p hp) (omegaZ p p hp0 hp0) ∧
      (∀ a b c, cobarD2 hp1 (BStar p hp) (omegaZ p (p * p) hp0 hN) a b c = kudoTarget p hp a b c) ∧
      ¬ IsCobar2Cocycle hp1 (BStar p hp) (omegaZ p (p * p) hp0 hN)) ∧
    (∃ hp3 : IsOddPrime 3,
      Ext2DimAtMost (by decide : 1 < 3) (BStar 3 hp3) 13 ∧
      ¬ Nonempty (CoalgIso (by decide : 1 < 3) (BStar 3 hp3)
          (coalgTensor (HStar 3 hp3) (HStar 3 hp3) (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (by decide))))) := by
  sorry

end OMA.S_mo_496024
