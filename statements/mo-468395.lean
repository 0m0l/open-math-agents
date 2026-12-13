import Mathlib.Logic.Equiv.Defs

/-!
# `mo-468395` — Ribbon fusion categories for quantum $\mathfrak{sl}_2$ at odd roots of unity

Formalization of MathOverflow 468395
(<https://mathoverflow.net/questions/468395>):
For Lusztig's quantum group $U_q(\mathfrak{sl}_2)$ at a primitive $N$-th root of unity $q$,
the semisimplification of tilting modules yields the Verlinde ribbon fusion category
$\mathrm{Ver}_N$ of rank $r(N) - 1$ (where $r(N) = N$ for odd $N \ge 3$ and $r(N) = N/2$
for even $N \ge 4$), with simple objects $V_j$ ($0 \le j \le r(N) - 2$), quantum
dimensions $d_j = [j+1]_q$, and unnormalized $S$-matrix $\tilde{S}_{j,k} = [(j+1)(k+1)]_q$:

1. **Odd $N \ge 3$: Müger Center is $\mathrm{sVec}$ and $\mathrm{Ver}_N$ Is Non-Modular**:
   A simple object $V_j$ is transparent ($\forall k,\, \tilde{S}_{j,k} = d_j d_k$) if and
   only if $j = 0$ or $j = N - 2$. The non-trivial transparent object $f = V_{N-2}$ is
   a fermion ($d_{N-2} = -1$, ribbon twist $\theta_{N-2} = -1$ vs $\theta_0 = 1$), its
   $S$-matrix row satisfies $\tilde{S}_{N-2,k} = -\tilde{S}_{0,k}$, and $\tilde{S}$ has
   a non-trivial kernel (non-modularity).
2. **Even $N = 2\ell \ge 6$: Trivial Müger Center $\mathrm{Vec}$**:
   A simple object $V_j$ ($0 \le j \le \ell - 2$) is transparent if and only if $j = 0$.
3. **Modular Data Symmetry & Fermion Fusion Reflection for Odd $N \ge 3$**:
   $\tilde{S}_{j,k} = \tilde{S}_{k,j}$, $d_j \ne 0$ for all $j + 1 < N$, and
   $d_{N-2-j} = -d_j$.
4. **Odd Witness ($N = 3$ in $\mathbb{Z}[\omega]$)**:
   $\omega$ is a primitive 3rd root of unity, $V_1$ is a transparent fermion ($\theta_1 = -1$),
   and $\tilde{S}$ is singular.
5. **Even Contrast Witness ($N = 6$ in $\mathbb{Z}[\omega]$)**:
   $-\omega$ is a primitive 6th root of unity, $V_1$ is not transparent, and $\tilde{S}$
   is non-degenerate (modular).
-/

namespace OMA.S_mo_468395

/-- Lightweight integral domain (zero external imports). -/
structure CommDomain where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ {a b}, mul a b = zero → a = zero ∨ b = zero

/-- Natural-number power in a `CommDomain`. -/
def domPow (R : CommDomain) (x : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul (domPow R x n) x

/-- Finite sum `∑_{i < n} f i` in a `CommDomain`. -/
def finSum (R : CommDomain) : (n : Nat) → (Nat → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R n f) (f n)

/-- `q` is a primitive `N`-th root of unity in `R`. -/
def PrimRoot (R : CommDomain) (N : Nat) (q : R.Carrier) : Prop :=
  1 ≤ N ∧ domPow R q N = R.one ∧ ∀ m : Nat, 0 < m → m < N → domPow R q m ≠ R.one

/-- Multiplicative inverse `q⁻¹ = q^(N - 1)` for an `N`-th root of unity `q`. -/
def rootInv (R : CommDomain) (N : Nat) (q : R.Carrier) : R.Carrier :=
  domPow R q (N - 1)

/-- Quantum integer `[n]_q` defined via the division-free recurrence
`[0]_q = 0`, `[1]_q = 1`, `[n + 2]_q = (q + q⁻¹) [n + 1]_q - [n]_q`. -/
def qInt (R : CommDomain) (N : Nat) (q : R.Carrier) : Nat → R.Carrier
  | 0 => R.zero
  | 1 => R.one
  | n + 2 =>
      R.add
        (R.mul (R.add q (rootInv R N q)) (qInt R N q (n + 1)))
        (R.neg (qInt R N q n))

/-- Order `r(N)` of `q²`: `N / 2` for even `N`, and `N` for odd `N`.
Simple objects of `Ver_N` are indexed by `0 ≤ j < r(N) - 1`. -/
def verlindeRank (N : Nat) : Nat :=
  if N % 2 = 0 then N / 2 else N

/-- Quantum dimension `d_j = [j + 1]_q` of the simple object `V_j` in `Ver_N`. -/
def qDim (R : CommDomain) (N : Nat) (q : R.Carrier) (j : Nat) : R.Carrier :=
  qInt R N q (j + 1)

/-- Unnormalized `S`-matrix entry `S̃_{j,k} = [(j + 1)(k + 1)]_q` of `Ver_N`. -/
def sMat (R : CommDomain) (N : Nat) (q : R.Carrier) (j k : Nat) : R.Carrier :=
  qInt R N q ((j + 1) * (k + 1))

/-- Ribbon twist `θ_j = (-1)^j · (q^{1/2})^{j(j + 2)}` for odd `N`, where
`q^{1/2} = q^{(N + 1) / 2}`. -/
def oddTwist (R : CommDomain) (N : Nat) (q : R.Carrier) (j : Nat) : R.Carrier :=
  let t := domPow R q (j * (j + 2) * ((N + 1) / 2))
  if j % 2 = 0 then t else R.neg t

/-- Transparency (membership in the Müger center `Z₂(Ver_N)`):
`S̃_{j,k} = d_j · d_k` for all simple objects `k` of `Ver_N`. -/
def IsTransparent (R : CommDomain) (N : Nat) (q : R.Carrier) (j : Nat) : Prop :=
  ∀ k : Nat, k + 1 < verlindeRank N →
    sMat R N q j k = R.mul (qDim R N q j) (qDim R N q k)

/-- Non-modularity witness: the `S`-matrix of `Ver_N` has a non-zero left kernel vector. -/
def HasNonzeroSKernel (R : CommDomain) (N : Nat) (q : R.Carrier) : Prop :=
  ∃ c : Nat → R.Carrier,
    (∃ j : Nat, j + 1 < verlindeRank N ∧ c j ≠ R.zero) ∧
    (∀ k : Nat, k + 1 < verlindeRank N →
      finSum R (verlindeRank N - 1) (fun j => R.mul (c j) (sMat R N q j k)) = R.zero)

/-- Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`), represented as pairs `(a, b) = a + bω`. -/
abbrev eisMul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

abbrev eisensteinDomain : CommDomain where
  Carrier := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  mul := eisMul
  add_assoc := fun x y z => Prod.ext (Int.add_assoc x.1 y.1 z.1) (Int.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (Int.zero_add x.1) (Int.zero_add x.2)
  add_zero := fun x => Prod.ext (Int.add_zero x.1) (Int.add_zero x.2)
  add_left_neg := fun x => Prod.ext (Int.add_left_neg x.1) (Int.add_left_neg x.2)
  add_comm := fun x y => Prod.ext (Int.add_comm x.1 y.1) (Int.add_comm x.2 y.2)
  mul_assoc := fun x y z => by
    apply Prod.ext
    · dsimp only [eisMul]
      have h1 : (x.1 * y.1 - x.2 * y.2) * z.1 - (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) * z.2 =
          x.1 * (y.1 * z.1 - y.2 * z.2) - x.2 * (y.1 * z.2 + y.2 * z.1 - y.2 * z.2) := by
        simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
        omega
      exact h1
    · dsimp only [eisMul]
      have h2 : (x.1 * y.1 - x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) * z.1 -
          (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) * z.2 =
          x.1 * (y.1 * z.2 + y.2 * z.1 - y.2 * z.2) + x.2 * (y.1 * z.1 - y.2 * z.2) -
          x.2 * (y.1 * z.2 + y.2 * z.1 - y.2 * z.2) := by
        simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
        omega
      exact h2
  one_mul := fun x => by
    apply Prod.ext <;> dsimp only [eisMul] <;> omega
  mul_one := fun x => by
    apply Prod.ext <;> dsimp only [eisMul] <;> omega
  mul_comm := fun x y => by
    apply Prod.ext
    · dsimp only [eisMul]
      rw [Int.mul_comm x.1 y.1, Int.mul_comm x.2 y.2]
    · dsimp only [eisMul]
      rw [Int.mul_comm x.1 y.2, Int.mul_comm x.2 y.1, Int.mul_comm x.2 y.2, Int.add_comm]
  left_distrib := fun x y z => by
    apply Prod.ext <;> dsimp only [eisMul] <;> simp only [Int.mul_add] <;> omega
  one_ne_zero := by decide
  mul_eq_zero := fun {x y} hxy => by
    have h1 : x.1 * y.1 - x.2 * y.2 = 0 := congrArg Prod.fst hxy
    have h2 : x.1 * y.2 + x.2 * y.1 - x.2 * y.2 = 0 := congrArg Prod.snd hxy
    have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
      by_cases hz : 0 ≤ z
      · exact Int.mul_nonneg hz hz
      · have hz' : 0 ≤ -z := by omega
        have h := Int.mul_nonneg hz' hz'
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
        exact h
    have hnorm : (x.1 * x.1 - x.1 * x.2 + x.2 * x.2) * (y.1 * y.1 - y.1 * y.2 + y.2 * y.2) =
        (x.1 * y.1 - x.2 * y.2) * (x.1 * y.1 - x.2 * y.2) -
        (x.1 * y.1 - x.2 * y.2) * (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) +
        (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) * (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) := by
      have hcomm1 : x.1 * y.1 * (x.2 * y.2) = x.1 * x.2 * (y.1 * y.2) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.1 y.1 x.2, Int.mul_comm y.1 x.2, ← Int.mul_assoc, Int.mul_assoc]
      have hcomm2 : x.2 * y.2 * (x.1 * y.1) = x.1 * x.2 * (y.1 * y.2) := by
        rw [Int.mul_comm (x.2 * y.2) (x.1 * y.1), hcomm1]
      have hcomm3 : x.1 * y.1 * (x.1 * y.2) = x.1 * x.1 * (y.1 * y.2) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.1 y.1 x.1, Int.mul_comm y.1 x.1, ← Int.mul_assoc, Int.mul_assoc]
      have hcomm5 : x.1 * y.1 * (x.2 * y.1) = x.1 * x.2 * (y.1 * y.1) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.1 y.1 x.2, Int.mul_comm y.1 x.2, ← Int.mul_assoc, Int.mul_assoc]
      have hcomm7 : x.2 * y.2 * (x.1 * y.2) = x.1 * x.2 * (y.2 * y.2) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.2 y.2 x.1, Int.mul_comm y.2 x.1, ← Int.mul_assoc, Int.mul_comm x.2 x.1, Int.mul_assoc]
      have hcomm8 : x.1 * y.2 * (x.2 * y.2) = x.1 * x.2 * (y.2 * y.2) := by
        rw [Int.mul_comm (x.1 * y.2) (x.2 * y.2), hcomm7]
      have hcomm9 : x.2 * y.2 * (x.2 * y.1) = x.2 * x.2 * (y.1 * y.2) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.2 y.2 x.2, Int.mul_comm y.2 x.2, ← Int.mul_assoc, Int.mul_assoc, Int.mul_comm y.2 y.1]
      have hcomm10 : x.2 * y.1 * (x.2 * y.2) = x.2 * x.2 * (y.1 * y.2) := by
        rw [Int.mul_comm (x.2 * y.1) (x.2 * y.2), hcomm9]
      have hcomm11 : x.1 * y.2 * (x.2 * y.1) = x.1 * x.2 * (y.1 * y.2) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.1 y.2 x.2, Int.mul_comm y.2 x.2, ← Int.mul_assoc, Int.mul_assoc, Int.mul_comm y.2 y.1]
      have hcomm12 : x.2 * y.1 * (x.1 * y.2) = x.1 * x.2 * (y.1 * y.2) := by
        rw [Int.mul_comm (x.2 * y.1) (x.1 * y.2), hcomm11]
      have hcomm13 : x.1 * y.1 * (x.1 * y.1) = x.1 * x.1 * (y.1 * y.1) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.1 y.1 x.1, Int.mul_comm y.1 x.1, ← Int.mul_assoc, Int.mul_assoc]
      have hcomm14 : x.2 * y.2 * (x.2 * y.2) = x.2 * x.2 * (y.2 * y.2) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.2 y.2 x.2, Int.mul_comm y.2 x.2, ← Int.mul_assoc, Int.mul_assoc]
      have hcomm15 : x.1 * y.2 * (x.1 * y.2) = x.1 * x.1 * (y.2 * y.2) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.1 y.2 x.1, Int.mul_comm y.2 x.1, ← Int.mul_assoc, Int.mul_assoc]
      have hcomm16 : x.2 * y.1 * (x.2 * y.1) = x.2 * x.2 * (y.1 * y.1) := by
        rw [← Int.mul_assoc, Int.mul_assoc x.2 y.1 x.2, Int.mul_comm y.1 x.2, ← Int.mul_assoc, Int.mul_assoc]
      simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
      rw [hcomm1, hcomm2, hcomm3, hcomm5, hcomm7, hcomm8, hcomm9, hcomm10,
        hcomm11, hcomm12, hcomm13, hcomm14, hcomm15, hcomm16]
      omega
    rw [h1, h2] at hnorm
    have hprod0 : (x.1 * x.1 - x.1 * x.2 + x.2 * x.2) * (y.1 * y.1 - y.1 * y.2 + y.2 * y.2) = 0 := by
      omega
    have hpos : ∀ u v : Int, u * u - u * v + v * v = 0 → u = 0 ∧ v = 0 := by
      intro u v huv
      have h4 : (2 * u - v) * (2 * u - v) + 3 * (v * v) = 0 := by
        have h1' : (2 * u - v) * (2 * u - v) = 4 * (u * u) - 4 * (u * v) + v * v := by
          simp only [Int.sub_mul, Int.mul_sub]
          have ha1 : 2 * u * (2 * u) = 4 * (u * u) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u 2 u, Int.mul_comm u 2, Int.mul_assoc, ← Int.mul_assoc]
            rfl
          have ha2 : 2 * u * v = 2 * (u * v) := Int.mul_assoc 2 u v
          have ha3 : v * (2 * u) = 2 * (u * v) := by
            rw [Int.mul_comm v (2 * u), Int.mul_assoc]
          rw [ha1, ha2, ha3]
          omega
        omega
      have hs1 : 0 ≤ (2 * u - v) * (2 * u - v) := hsq (2 * u - v)
      have hs2 : 0 ≤ v * v := hsq v
      have hv2 : v * v = 0 := by omega
      have hv0 : v = 0 := by
        rcases Int.mul_eq_zero.mp hv2 with h | h <;> exact h
      have hu2 : (2 * u - v) * (2 * u - v) = 0 := by omega
      have hu0 : 2 * u - v = 0 := by
        rcases Int.mul_eq_zero.mp hu2 with h | h <;> exact h
      exact ⟨by omega, hv0⟩
    rcases Int.mul_eq_zero.mp hprod0 with hx | hy
    · rcases hpos x.1 x.2 hx with ⟨hx1, hx2⟩
      exact Or.inl (Prod.ext hx1 hx2)
    · rcases hpos y.1 y.2 hy with ⟨hy1, hy2⟩
      exact Or.inr (Prod.ext hy1 hy2)

/-- Primitive 3rd root of unity `ω = (0, 1)` in `eisensteinDomain`. -/
abbrev omegaRoot : eisensteinDomain.Carrier := (0, 1)

/-- Primitive 6th root of unity `-ω = (0, -1)` in `eisensteinDomain`. -/
abbrev sixthRoot : eisensteinDomain.Carrier := (0, -1)

/-- Main theorem for `mo-468395`: exact Müger center classification `Z₂(Ver_N) = sVec`
for odd `N ≥ 3` (with fermionic transparent object `V_{N-2}` and singular `S`-matrix)
versus trivial Müger center `Z₂(Ver_{2ℓ}) = Vec` for even `N = 2ℓ ≥ 6`, together with
modular data symmetry, fermion reflection, and concrete odd (`N = 3`) vs even (`N = 6`)
witnesses in `ℤ[ω]`. -/
theorem main :
    /- 1. Odd `N ≥ 3`: exact Müger center `{0, N - 2}` (`sVec`), fermionic invariants, non-modularity -/
    (∀ (R : CommDomain) (N : Nat) (q : R.Carrier),
      3 ≤ N → N % 2 = 1 → PrimRoot R N q →
      (∀ j : Nat, j + 1 < N → (IsTransparent R N q j ↔ j = 0 ∨ j = N - 2)) ∧
      qDim R N q (N - 2) = R.neg R.one ∧
      oddTwist R N q 0 = R.one ∧
      oddTwist R N q (N - 2) = R.neg R.one ∧
      (∀ k : Nat, sMat R N q (N - 2) k = R.neg (sMat R N q 0 k)) ∧
      HasNonzeroSKernel R N q) ∧
    /- 2. Even `N = 2ℓ ≥ 6`: trivial Müger center `{0}` (`Vec`) -/
    (∀ (R : CommDomain) (ℓ : Nat) (q : R.Carrier),
      3 ≤ ℓ → PrimRoot R (2 * ℓ) q →
      ∀ j : Nat, j + 1 < ℓ → (IsTransparent R (2 * ℓ) q j ↔ j = 0)) ∧
    /- 3. Modular data symmetry, non-vanishing quantum dimensions, and fermion reflection for odd `N ≥ 3` -/
    (∀ (R : CommDomain) (N : Nat) (q : R.Carrier),
      3 ≤ N → N % 2 = 1 → PrimRoot R N q →
      (∀ j k : Nat, sMat R N q j k = sMat R N q k j) ∧
      (∀ j : Nat, j + 1 < N → qDim R N q j ≠ R.zero) ∧
      (∀ j : Nat, j + 1 < N → qDim R N q (N - 2 - j) = R.neg (qDim R N q j))) ∧
    /- 4. Odd witness (`N = 3` in `ℤ[ω]`): transparent fermion `V_1` and degenerate `S`-matrix -/
    (PrimRoot eisensteinDomain 3 omegaRoot ∧
      IsTransparent eisensteinDomain 3 omegaRoot 1 ∧
      oddTwist eisensteinDomain 3 omegaRoot 1 = eisensteinDomain.neg eisensteinDomain.one ∧
      HasNonzeroSKernel eisensteinDomain 3 omegaRoot) ∧
    /- 5. Even contrast witness (`N = 6` in `ℤ[ω]`): `V_1` non-transparent and `S`-matrix non-degenerate -/
    (PrimRoot eisensteinDomain 6 sixthRoot ∧
      ¬ IsTransparent eisensteinDomain 6 sixthRoot 1 ∧
      ¬ HasNonzeroSKernel eisensteinDomain 6 sixthRoot) := by
  sorry

end OMA.S_mo_468395
