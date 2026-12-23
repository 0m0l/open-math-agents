import Mathlib.Algebra.Group.Hom.Defs

/-!
# Castelnuovo-Mumford regularity of a general hyperplane section

Source: https://mathoverflow.net/questions/277892 (CC BY-SA 4.0).

For a projective variety `X ⊂ ℙⁿ` and a general hyperplane `H`, the short exact
sequence `0 → I_X(-1) —(· h)→ I_X → I_{X ∩ H / H} → 0` induces a long exact
sequence in sheaf cohomology:
  `⋯ → Hⁱ(I_X, k - 1) —(h_{i,k})→ Hⁱ(I_X, k) —(r_{i,k})→ Hⁱ(I_{X∩H}, k) —(δ_{i,k})→ H^{i+1}(I_X, k - 1) → ⋯`.

An ideal sheaf (or graded cohomology table `H`) is `m`-regular in the sense of
Castelnuovo-Mumford if `Hⁱ(m - i) = 0` for all `i ≥ 1`. We formalize:
1. Monotonicity: if `X` is `m`-regular, then `X ∩ H` is `m`-regular
   (`reg(X ∩ H) ≤ reg(X)`).
2. Exact criterion for strict drop: `X ∩ H` is `(m - 1)`-regular if and only if
   for every `i ≥ 1`, multiplication by `h` is surjective on
   `Hⁱ(I_X, m - 2 - i) → Hⁱ(I_X, m - 1 - i)` and injective on
   `H^{i+1}(I_X, m - 2 - i) → H^{i+1}(I_X, m - 1 - i)`.
3. Strict-inequality family: for every integer `m`, there exists an exact
   hyperplane-section cohomology system in which `X` is `m`-regular and not
   `(m - 1)`-regular, while `X ∩ H` is `(m - 1)`-regular.
-/

namespace OMA.S_mo_277892

/-- The long exact sequence in sheaf cohomology associated to a hyperplane
section `0 → I_X(-1) → I_X → I_{X ∩ H / H} → 0`, indexed by cohomological
degree `i : ℕ` and twist `k : ℤ`. -/
structure HyperplaneCohomSeq where
  HX : ℕ → ℤ → Type
  HXH : ℕ → ℤ → Type
  addX : ∀ i k, AddCommGroup (HX i k)
  addXH : ∀ i k, AddCommGroup (HXH i k)
  mulH : ∀ i k, @AddMonoidHom (HX i (k - 1)) (HX i k)
    (addX i (k - 1)).toAddZeroClass.toAddZero (addX i k).toAddZeroClass.toAddZero
  res : ∀ i k, @AddMonoidHom (HX i k) (HXH i k)
    (addX i k).toAddZeroClass.toAddZero (addXH i k).toAddZeroClass.toAddZero
  conn : ∀ i k, @AddMonoidHom (HXH i k) (HX (i + 1) (k - 1))
    (addXH i k).toAddZeroClass.toAddZero (addX (i + 1) (k - 1)).toAddZeroClass.toAddZero
  exact_X : ∀ i k (x : HX i k),
    res i k x = (addXH i k).zero ↔ ∃ y : HX i (k - 1), mulH i k y = x
  exact_XH : ∀ i k (y : HXH i k),
    conn i k y = (addX (i + 1) (k - 1)).zero ↔ ∃ x : HX i k, res i k x = y
  exact_conn : ∀ i k (z : HX (i + 1) (k - 1)),
    mulH (i + 1) k z = (addX (i + 1) k).zero ↔ ∃ y : HXH i k, conn i k y = z

/-- Castelnuovo-Mumford `m`-regularity of a graded cohomology table `H`:
`H i (m - i) = 0` for all `i ≥ 1`. -/
def IsCMRegular (H : ℕ → ℤ → Type) (add : ∀ i k, AddCommGroup (H i k)) (m : ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ x : H i (m - i), x = (add i (m - i)).zero

theorem main :
    (∀ (S : HyperplaneCohomSeq) (m : ℤ),
      IsCMRegular S.HX S.addX m → IsCMRegular S.HXH S.addXH m) ∧
    (∀ (S : HyperplaneCohomSeq) (m : ℤ),
      IsCMRegular S.HXH S.addXH (m - 1) ↔
        (∀ i : ℕ, 1 ≤ i →
          Function.Surjective (S.mulH i (m - 1 - i)) ∧
          Function.Injective (S.mulH (i + 1) (m - 1 - i)))) ∧
    (∀ m : ℤ,
      ∃ S : HyperplaneCohomSeq,
        IsCMRegular S.HX S.addX m ∧
        ¬ IsCMRegular S.HX S.addX (m - 1) ∧
        IsCMRegular S.HXH S.addXH (m - 1)) := by
  sorry

end OMA.S_mo_277892
