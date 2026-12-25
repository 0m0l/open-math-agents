/-
Deformation-obstruction theory of stable sheaves with fixed determinant on a CY3

Source: https://mathoverflow.net/questions/111979
Let E be a stable sheaf of rank r >= 1 on a strict Calabi-Yau threefold X
(K_X = 0, H^1(X, O_X) = 0, H^2(X, O_X) = 0, H^0(X, O_X) = H^3(X, O_X) = C).
The traceless Ext groups are Ext^k_0(E, E) = ker(tr_k : Ext^k(E, E) -> H^k(X, O_X)).
The question notes that H^1(X, O_X) = 0 forbids continuous determinant
deformations, and asks why fixing the determinant still matters when
Ext^0_0 = 0 != C = Ext^0 and Ext^1_0 = Ext^1, Ext^2_0 = Ext^2. The comment
(score 0) explains that Ext^0_0 = 0 (while scalar automorphisms survive —
indeed the finite subgroup mu_r acts trivially on det E) and that the key
difference between Ext and Ext_0 is Ext^0_0 = 0 and Ext^3_0 = 0.

We formalize the exact linear-algebraic and Serre-duality structure over any
field K with (r : K) != 0 (in particular char K = 0):
1. Trace splitting of endomorphisms (Matrix (Fin r) (Fin r) K):
   - tr(lam * I_r) = r * lam, so the scalar trace map is bijective and
     ker(tr_0|_{K * I_r}) = 0 (Ext^0_0(E, E) = 0 for a simple/stable sheaf E!).
   - Matrix (Fin r) (Fin r) K splits as K * I_r oplus ker(Matrix.trace), with
     finrank ker(Matrix.trace) = r^2 - 1 (and r^2 - 1 = 0 for a line bundle r = 1).
2. Finite stabilizer of det E (answering the comment's automorphism remark!):
   A scalar automorphism lam * I_r (lam in K^*) acts on det E = Lambda^r E by
   det(lam * I_r) = lam^r, so the scalar automorphisms preserving det E are
   precisely the r-th roots of unity mu_r = {u in K^* | u^r = 1}, which is a
   finite subgroup of cardinality <= r (while its Lie algebra Ext^0_0 is 0!).
3. Vanishing of H^1(O_X) and H^2(O_X) makes tr_1 = 0 and tr_2 = 0:
   For any linear maps tr_1 : E1 -> H1 and tr_2 : E2 -> H2 with H1 = 0, H2 = 0,
   we have ker tr_1 = top (Ext^1_0 = Ext^1) and ker tr_2 = top (Ext^2_0 = Ext^2).
4. Serre duality killing Ext^3_0 and symmetric virtual dimension vdim = 0:
   - Given the dual pairing between Ext^0(E, E) = K * id and Ext^3(E, E) (with
     tr_3 dual to the injective scalar map iota : H^0(O_X) -> Ext^0(E, E)),
     tr_3 is surjective onto 1-dim H^3(O_X) and ker tr_3 = 0 (Ext^3_0 = 0).
   - Full Euler characteristic chi(E, E) = h^0 - h^1 + h^2 - h^3 = 0 when
     h^0 = h^3 = 1 and h^1 = h^2 (Serre duality on CY3), AND the fixed-det
     virtual dimension ext^1_0 - ext^2_0 = h^1 - h^2 = 0!
   - Non-CY contrast: if h^1(O_X) > 0 (e.g. an abelian threefold with h^1 = 3,
     h^2 = 3, where tr_1 and tr_2 are surjective), fixing the determinant drops
     dim Ext^1_0 by 3 and dim Ext^2_0 by 3 (still leaving ext^1_0 - ext^2_0 = 0,
     though Ext^1_0 != Ext^1!).

Not formalized: scheme-theoretic construction of the symmetric perfect
obstruction theory of R. Thomas on moduli of stable sheaves on CY3.

Conventions: fields live in Type; endomorphisms use Matrix (Fin r) (Fin r) K.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_111979

/-- Trace map on scalar endomorphisms K -> K sending lam |-> r * lam. -/
def scalarTrace (K : Type) [Field K] (r : ℕ) : K →ₗ[K] K where
  toFun lam := (r : K) * lam
  map_add' a b := by ring
  map_smul' c a := by simp only [smul_eq_mul, RingHom.id_apply]; ring

/-- Traceless matrix subspace sl_r(K) = ker(Matrix.trace). -/
def tracelessMats (K : Type) [Field K] (r : ℕ) : Submodule K (Matrix (Fin r) (Fin r) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin r) K K)

/-- Subgroup mu_r of r-th roots of unity in K^*. -/
def muSubgroup (K : Type) [Field K] (r : ℕ) : Subgroup Kˣ where
  carrier := {u | (u : K) ^ r = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change (a : K) ^ r = 1 at ha; change (b : K) ^ r = 1 at hb
    change ((a * b : Kˣ) : K) ^ r = 1
    rw [Units.val_mul, mul_pow, ha, hb, one_mul]
  inv_mem' := fun {a} ha => by
    change (a : K) ^ r = 1 at ha
    change ((a⁻¹ : Kˣ) : K) ^ r = 1
    rw [Units.val_inv_eq_inv_val, inv_pow, ha, inv_one]

theorem main : (∀ (K : Type) [Field K] (r : ℕ), 1 ≤ r → (r : K) ≠ 0 → (∀ lam : K, Matrix.trace (Matrix.scalar (Fin r) lam) = (r : K) * lam) ∧ Function.Bijective (scalarTrace K r) ∧ LinearMap.ker (scalarTrace K r) = ⊥ ∧ Module.finrank K (tracelessMats K r) = r ^ 2 - 1 ∧ (∀ A : Matrix (Fin r) (Fin r) K, ∃ (lam : K) (B : tracelessMats K r), A = Matrix.scalar (Fin r) lam + B.1)) ∧ (∀ (K : Type) [Field K] (r : ℕ), 1 ≤ r → (∀ u : Kˣ, Matrix.det (Matrix.scalar (Fin r) (u : K)) = 1 ↔ u ∈ muSubgroup K r) ∧ Finite (muSubgroup K r)) ∧ (∀ (K : Type) [Field K] (E1 H1 E2 H2 : Type) [AddCommGroup E1] [Module K E1] [AddCommGroup H1] [Module K H1] [Subsingleton H1] [AddCommGroup E2] [Module K E2] [AddCommGroup H2] [Module K H2] [Subsingleton H2] (tr1 : E1 →ₗ[K] H1) (tr2 : E2 →ₗ[K] H2), LinearMap.ker tr1 = ⊤ ∧ LinearMap.ker tr2 = ⊤) ∧ (∀ (K : Type) [Field K] (E0 E3 H0 H3 : Type) [AddCommGroup E0] [Module K E0] [FiniteDimensional K E0] [AddCommGroup E3] [Module K E3] [FiniteDimensional K E3] [AddCommGroup H0] [Module K H0] [FiniteDimensional K H0] [AddCommGroup H3] [Module K H3] [FiniteDimensional K H3] (tr3 : E3 →ₗ[K] H3), Module.finrank K E0 = 1 → Module.finrank K H0 = 1 → Module.finrank K E3 = Module.finrank K E0 → Module.finrank K H3 = Module.finrank K H0 → Function.Surjective tr3 → LinearMap.ker tr3 = ⊥ ∧ Module.finrank K (LinearMap.ker tr3) = 0) ∧ (∀ h0 h1 h2 h3 : ℤ, h0 = 1 → h3 = 1 → h1 = h2 → (h0 - h1 + h2 - h3 = 0) ∧ (h1 - h2 = 0)) ∧ (∀ e1 e2 h1 h2 : ℕ, h1 ≤ e1 → h2 ≤ e2 → e1 = e2 → h1 = h2 → (e1 : ℤ) - h1 - ((e2 : ℤ) - h2) = 0 ∧ (0 < h1 → e1 - h1 < e1)) := by sorry

end OMA.S_mo_111979
