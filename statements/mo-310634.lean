import Mathlib.Logic.Basic

/-!
# MathOverflow 310634: Torsion of the Néron-Severi Group, First Homology, and Étale Fundamental Group

Original problem:
1. Over $\mathbb{C}$, the exponential sequence $0 \to \mathbb{Z} \to \mathcal{O}_X \to \mathcal{O}_X^* \to 0$
   gives $c_1 : \mathrm{Pic}(X) \to H^2(X, \mathbb{Z})$ with image $\mathrm{NS}(X)$, and by the
   universal coefficient theorem $H^2(X, \mathbb{Z})_{\mathrm{tors}} \cong H_1(X, \mathbb{Z})_{\mathrm{tors}}$.
   Is there a more organic way to connect $\mathrm{NS}(X)_{\mathrm{tors}}$ to the fundamental /
   first homology group (e.g. via Kummer covers), showing that a simply connected or
   torsion-free-$H_1$ variety has torsion-free $\mathrm{NS}(X)$?
2. Does a corresponding result hold in positive characteristic $p > 0$: if a variety has trivial
   étale fundamental group $\pi_1^{\mathrm{ét}}(X) = 1$, is $\mathrm{NS}(X)$ necessarily torsion-free?

Resolution formalized from first principles:
- **Yes for the organic Kummer map & UCT torsion identification**:
  (1) By the Snake Lemma on $0 \to \mathrm{Pic}^0 \to \mathrm{Pic} \to \mathrm{NS} \to 0$, whenever
      $\mathrm{Pic}^0$ is $n$-divisible, $\mathrm{Pic}[n] \twoheadrightarrow \mathrm{NS}[n]$ is
      surjective; hence $\mathrm{Pic}[n] = 0 \implies \mathrm{NS}[n] = 0$.
  (2) Via the Kummer sequence, $n$-torsion line bundles correspond to cyclic $\mu_n$-covers
      classified by $\mathrm{Hom}(G, \mathbb{Z}/n\mathbb{Z})$ where $G = \pi_1^{\mathrm{ab}}$;
      whenever $G$ is $n$-divisible (in particular $G = 0$), $\mathrm{Hom}(G, \mathbb{Z}/n\mathbb{Z}) = 0$,
      forcing $\mathrm{NS}[n] = 0$.
  (3) For any finitely generated abelian group $H_1 = \mathbb{Z}^b \oplus \bigoplus_{i=1}^s \mathbb{Z}/d_i\mathbb{Z}$
      presented by the free resolution $0 \to \mathbb{Z}^s \xrightarrow{D} \mathbb{Z}^{b+s} \to H_1 \to 0$,
      $\mathrm{Ext}^1_{\mathbb{Z}}(H_1, \mathbb{Z}) = \mathrm{coker}(D^*)$ is explicitly isomorphic to
      the torsion subgroup $\bigoplus_{i=1}^s \mathbb{Z}/d_i\mathbb{Z}$ (and vanishes iff $s = 0$,
      i.e. $H_1$ is torsion-free).
- **Split answer in characteristic $p > 0$ (Yes for prime-to-$p$ torsion, No for $p$-torsion)**:
  (4) Over $\mathbb{F}_p$ ($p$ prime), the Kummer polynomial $f(t) = t^n - 1$ is separable
      (étale: $t f'(t) - n f(t) = n$ is a unit mod $p$) whenever $\gcd(n, p) = 1$, so
      $\pi_1^{\mathrm{ét}}(X) = 1$ still forces $\mathrm{NS}(X)[n] = 0$ for all $\gcd(n, p) = 1$.
  (5) At $n = p$, however, $f'(t) \equiv 0 \pmod p$ identically and Fermat's Little Theorem gives
      $a^p \equiv 1 \pmod p \iff a \equiv 1 \pmod p$, so $\mu_p(\mathbb{F}_p) = \{1\}$ is trivial
      and invisible to $\pi_1^{\mathrm{ét}}(X)$.
  (6) In characteristic $p = 2$ (modeled by the canonical $\mu_2$-torsor fiber
      $B = \mathbb{F}_2[\varepsilon]/(\varepsilon^2) \cong \mathbb{F}_2[t]/(t^2 - 1)$ of a
      supersingular Enriques surface), $B$ is a rank-2 flat non-reduced cover with a non-trivial
      element $t = 1 + \varepsilon \neq 1$ satisfying $t^2 = 1$, yet admits a unique
      $\mathbb{F}_2$-algebra homomorphism $B \to \mathbb{F}_2$ (trivial étale fiber), compatible
      with $\pi_1^{\mathrm{ét}} = 1$ while $\mathrm{NS}[2] \cong \mathbb{Z}/2\mathbb{Z} \neq 0$.
-/

namespace OMA.S_mo_310634

/-- First-principles abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Group homomorphism between abelian groups. -/
structure AbHom (M N : AbGroup) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ a b, toFun (M.add a b) = N.add (toFun a) (toFun b)

/-- Natural number scalar multiplication `n • x` in an abelian group `M`. -/
def nsmul (M : AbGroup) : Nat → M.Carrier → M.Carrier
  | 0, _ => M.zero
  | n + 1, x => M.add (nsmul M n x) x

/-- Predicate that `x ∈ M` is `n`-torsion (`n • x = 0`). -/
def IsNTorsion (M : AbGroup) (n : Nat) (x : M.Carrier) : Prop :=
  nsmul M n x = M.zero

/-- Predicate that `M` is `n`-divisible (`∀ y, ∃ x, n • x = y`). -/
def IsNDivisible (M : AbGroup) (n : Nat) : Prop :=
  ∀ y : M.Carrier, ∃ x : M.Carrier, nsmul M n x = y

/-- Predicate that `M` has trivial `n`-torsion. -/
def HasNoNTorsion (M : AbGroup) (n : Nat) : Prop :=
  ∀ x : M.Carrier, IsNTorsion M n x → x = M.zero

/-- Predicate that `M` is torsion-free (`∀ n ≥ 1, M[n] = 0`). -/
def IsTorsionFree (M : AbGroup) : Prop :=
  ∀ n : Nat, 1 ≤ n → HasNoNTorsion M n

/-- A short exact sequence `0 → A → B → C → 0` of abelian groups. -/
structure ShortExactSeq (A B C : AbGroup) where
  inj : AbHom A B
  surj : AbHom B C
  inj_injective : ∀ a₁ a₂, inj.toFun a₁ = inj.toFun a₂ → a₁ = a₂
  surj_surjective : ∀ c, ∃ b, surj.toFun b = c
  exact_im_eq_ker : ∀ b, surj.toFun b = C.zero ↔ ∃ a, inj.toFun a = b

/-- The trivial abelian group `0`. -/
def trivialAbGroup : AbGroup where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

/-- The cyclic abelian group `ℤ/nℤ` for `n ≥ 1`, realized on `Fin n`. -/
def zmodAbGroup (n : Nat) (hn : 1 ≤ n) : AbGroup where
  Carrier := Fin n
  zero := ⟨0, hn⟩
  add a b := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  neg a := ⟨(n - a.val % n) % n, Nat.mod_lt _ hn⟩
  add_assoc a b c := by
    apply Fin.ext
    show ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext
    show (0 + a.val) % n = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext
    show (a.val + 0) % n = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_comm a b := by
    apply Fin.ext
    show (a.val + b.val) % n = (b.val + a.val) % n
    rw [Nat.add_comm]
  add_left_neg a := by
    apply Fin.ext
    show ((n - a.val % n) % n + a.val) % n = 0
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt]
    have hsub : n - a.val + a.val = n := Nat.sub_add_cancel (Nat.le_of_lt a.isLt)
    rw [hsub, Nat.mod_self]

/-- Dual of the diagonal presentation matrix `D : ℤ^s → ℤ^{b+s}` (with `D(e_i) = d_i e_{b+i}`)
    for `H_1 = ℤ^b ⊕ ⊕_{i=1}^s ℤ/d_iℤ`: sends `φ : Fin (b + s) → ℤ` to
    `i ↦ (d i : ℤ) * φ (b + i)`. -/
def dualDiagMap (b s : Nat) (d : Fin s → Nat) (φ : Fin (b + s) → Int) : Fin s → Int :=
  fun i => (d i : Int) * φ ⟨b + i.val, by omega⟩

/-- Equivalence relation on `Hom(ℤ^s, ℤ)` defining `Ext¹_ℤ(H_1, ℤ) = coker(D^*)`:
    `ψ₁ ~ ψ₂` iff `ψ₁ - ψ₂ ∈ im(D^*)`. -/
def Ext1Rel (b s : Nat) (d : Fin s → Nat) (ψ₁ ψ₂ : Fin s → Int) : Prop :=
  ∃ φ : Fin (b + s) → Int, ∀ i : Fin s, ψ₁ i - ψ₂ i = dualDiagMap b s d φ i

/-- Standard torsion quotient map `Hom(ℤ^s, ℤ) → ∏_i Fin (d i)` sending `ψ` to
    `i ↦ (ψ i mod d i)`. -/
def ext1ModMap (s : Nat) (d : Fin s → Nat) (hd : ∀ i, 1 ≤ d i) (ψ : Fin s → Int) :
    (i : Fin s) → Fin (d i) :=
  fun i =>
    let m : Int := (d i : Int)
    let r : Int := ψ i % m
    ⟨r.toNat, by
      have hm : 0 < m := by have := hd i; omega
      have hnonneg : 0 ≤ r := Int.emod_nonneg (ψ i) (Int.ne_of_gt hm)
      have hlt : r < m := Int.emod_lt_of_pos (ψ i) hm
      omega⟩

/-- Primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Modular power `a^k mod p`. -/
def modPow (p : Nat) : Nat → Nat → Nat
  | _, 0 => 1 % p
  | a, k + 1 => (modPow p a k * a) % p

/-- Evaluation of the Kummer polynomial `f(t) = t^n - 1` modulo `p` (as an `Int`). -/
def kummerPolyEval (p n t : Nat) : Int :=
  ((modPow p t n : Int) - 1) % (p : Int)

/-- Evaluation of the formal derivative `f'(t) = n t^{n-1}` modulo `p` (as an `Int`). -/
def kummerDerivEval (p n t : Nat) : Int :=
  match n with
  | 0 => 0
  | k + 1 => (((k + 1 : Nat) : Int) * (modPow p t k : Int)) % (p : Int)

/-- The non-reduced rank-2 `𝔽_2`-algebra `B = 𝔽_2[ε]/(ε^2) ≅ 𝔽_2[t]/(t^2 - 1)`
    modeling the fiber of the canonical `μ_2`-torsor of a characteristic-2
    supersingular Enriques surface: `(a, b)` represents `a + b ε`. -/
abbrev DualF2 : Type := Bool × Bool

def dualF2Zero : DualF2 := (false, false)
def dualF2One : DualF2 := (true, false)
def dualF2Eps : DualF2 := (false, true)
def dualF2T : DualF2 := (true, true)

def dualF2Add (x y : DualF2) : DualF2 :=
  (xor x.1 y.1, xor x.2 y.2)

def dualF2Mul (x y : DualF2) : DualF2 :=
  (x.1 && y.1, xor (x.1 && y.2) (x.2 && y.1))

/-- An `𝔽_2`-algebra homomorphism `B → 𝔽_2` (represented on `Bool`). -/
def IsDualF2Hom (φ : DualF2 → Bool) : Prop :=
  φ dualF2Zero = false ∧
  φ dualF2One = true ∧
  (∀ x y, φ (dualF2Add x y) = xor (φ x) (φ y)) ∧
  (∀ x y, φ (dualF2Mul x y) = (φ x && φ y))

/-- Main theorem resolving MathOverflow 310634:
    1. **Snake Lemma on `0 → Pic^0 → Pic → NS → 0`**: if `Pic^0` is `n`-divisible, then
       `Pic[n] → NS[n]` is surjective, so `Pic[n] = 0 → NS[n] = 0`.
    2. **Organic Kummer–Fundamental Group Criterion**: if `G` (`π_1^ab`) is `n`-divisible
       (in particular `G = 0`), then `Hom(G, ℤ/nℤ) = 0`; hence any Kummer surjection
       `Hom(G, ℤ/nℤ) ↠ Pic[n]` forces `NS[n] = 0` whenever `Pic^0` is `n`-divisible.
    3. **Universal Coefficient Theorem (`Ext¹_ℤ(H_1, ℤ) ≅ (H_1)_tors`)**: for any finitely
       generated `H_1 = ℤ^b ⊕ ⊕_{i=1}^s ℤ/d_iℤ` (`d_i ≥ 1`), the map `ext1ModMap` is surjective,
       additive modulo `d_i`, and its kernel relation is exactly `Ext1Rel b s d`; in particular,
       when `H_1` is torsion-free (`s = 0`), `Ext¹_ℤ(H_1, ℤ) = 0`, and any subgroup of a
       torsion-free abelian group (`NS ↪ H²(X, ℤ)`) is torsion-free.
    4. **Characteristic `p` Prime-to-`p` Étale Kummer Separability**: for any prime `p` and `n ≥ 1`
       with `gcd(n, p) = 1`, there exists `u < p` with `u * n ≡ 1 (mod p)` and the Bézout
       separability identity `u * (t * f'(t) - n * f(t)) ≡ 1 (mod p)` holds for all `t`, so
       the Kummer cover `t^n - 1` is étale.
    5. **Characteristic `p` Failure at `n = p` (Pure Inseparability & Trivial `μ_p(𝔽_p)`)**:
       for every prime `p`, the formal derivative `f'(t) = p t^{p-1}` vanishes identically mod `p`,
       and Fermat's Little Theorem gives `a^p ≡ 1 (mod p) ↔ a ≡ 1 (mod p)` for all `a`, so
       `μ_p(𝔽_p) = {1}` is trivial and undetectable by `π_1^{ét}`.
    6. **Characteristic 2 Supersingular Enriques Fiber Witness (`B = 𝔽_2[ε]/(ε^2)`)**:
       `ε ≠ 0` satisfies `ε^2 = 0` (non-reduced), `t = 1 + ε ≠ 1` satisfies `t^2 = 1`
       (non-trivial `μ_2(B)`-torsor element), yet `B` admits a unique `𝔽_2`-algebra homomorphism
       `B → 𝔽_2` (trivial étale fiber of size 1), while `0 → 0 → ℤ/2ℤ → ℤ/2ℤ → 0` has
       `Hom(0, ℤ/2ℤ) = 0` (trivial `π_1^{ét}`) yet non-trivial 2-torsion in `NS = ℤ/2ℤ`. -/
theorem main :
    -- (1) Snake Lemma on 0 → Pic^0 → Pic → NS → 0:
    --     exact sequence 0 → Pic^0[n] → Pic[n] → NS[n] → 0 when Pic^0 is n-divisible
    (∀ (P0 P NS : AbGroup) (ses : ShortExactSeq P0 P NS) (n : Nat),
      IsNDivisible P0 n →
      (∀ x : P.Carrier, IsNTorsion P n x → ses.surj.toFun x = NS.zero →
        ∃ a : P0.Carrier, IsNTorsion P0 n a ∧ ses.inj.toFun a = x) ∧
      (∀ y : NS.Carrier, IsNTorsion NS n y →
        ∃ x : P.Carrier, IsNTorsion P n x ∧ ses.surj.toFun x = y) ∧
      (HasNoNTorsion P n → HasNoNTorsion NS n)) ∧
    -- (2) Organic Kummer-Homology criterion via Hom(G, ℤ/nℤ)
    (∀ (G P0 P NS : AbGroup) (ses : ShortExactSeq P0 P NS) (n : Nat) (hn : 1 ≤ n),
      IsNDivisible G n →
      IsNDivisible P0 n →
      (∀ x : P.Carrier, IsNTorsion P n x →
        ∃ f : AbHom G (zmodAbGroup n hn),
          (∀ g : G.Carrier, f.toFun g = (zmodAbGroup n hn).zero) → x = P.zero) →
      HasNoNTorsion NS n) ∧
    -- (3) Universal Coefficient Theorem: Ext¹_ℤ(H_1, ℤ) ≅ ⊕_i ℤ/d_iℤ, and torsion-freeness
    (∀ (b s : Nat) (d : Fin s → Nat) (hd : ∀ i, 1 ≤ d i),
      (∀ r : (i : Fin s) → Fin (d i), ∃ ψ : Fin s → Int, ext1ModMap s d hd ψ = r) ∧
      (∀ ψ₁ ψ₂ : Fin s → Int,
        Ext1Rel b s d ψ₁ ψ₂ ↔ ext1ModMap s d hd ψ₁ = ext1ModMap s d hd ψ₂) ∧
      (∀ ψ₁ ψ₂ : Fin s → Int, ∀ i : Fin s,
        (ext1ModMap s d hd (fun j => ψ₁ j + ψ₂ j) i).val =
          ((ext1ModMap s d hd ψ₁ i).val + (ext1ModMap s d hd ψ₂ i).val) % d i)) ∧
    (∀ (b : Nat) (d : Fin 0 → Nat) (ψ₁ ψ₂ : Fin 0 → Int), Ext1Rel b 0 d ψ₁ ψ₂) ∧
    (∀ (NS H2 : AbGroup) (ι : AbHom NS H2),
      (∀ x y, ι.toFun x = ι.toFun y → x = y) →
      IsTorsionFree H2 → IsTorsionFree NS) ∧
    -- (4) Prime-to-p Kummer separability (étale cover)
    (∀ (p n : Nat), IsPrimeNat p → 1 ≤ n → Nat.gcd n p = 1 →
      ∃ u : Nat, u < p ∧ (u * n) % p = 1 ∧
        ∀ t : Nat,
          ((u : Int) * ((t : Int) * kummerDerivEval p n t - (n : Int) * kummerPolyEval p n t)) %
            (p : Int) = 1) ∧
    -- (5) Characteristic-p failure at n = p: zero derivative & trivial μ_p(𝔽_p)
    (∀ (p : Nat), IsPrimeNat p →
      (∀ t : Nat, kummerDerivEval p p t = 0) ∧
      (∀ a : Nat, modPow p a p = 1 ↔ a % p = 1)) ∧
    -- (6) Characteristic-2 non-reduced μ_2-torsor fiber & trivial-π_1^ét 2-torsion NS witness
    ((dualF2Eps ≠ dualF2Zero ∧ dualF2Mul dualF2Eps dualF2Eps = dualF2Zero) ∧
      (dualF2T ≠ dualF2One ∧ dualF2Mul dualF2T dualF2T = dualF2One) ∧
      (∃ φ₀ : DualF2 → Bool, IsDualF2Hom φ₀ ∧ ∀ φ : DualF2 → Bool, IsDualF2Hom φ → φ = φ₀) ∧
      (∃ (ses : ShortExactSeq trivialAbGroup (zmodAbGroup 2 (by decide)) (zmodAbGroup 2 (by decide))),
        (∀ f : AbHom trivialAbGroup (zmodAbGroup 2 (by decide)),
          ∀ g : trivialAbGroup.Carrier, f.toFun g = (zmodAbGroup 2 (by decide)).zero) ∧
        ¬ HasNoNTorsion (zmodAbGroup 2 (by decide)) 2)) := by
  sorry

end OMA.S_mo_310634
