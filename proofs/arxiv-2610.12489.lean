import OMAStatements.S_arxiv_2610_12489

/-!
Proof for arXiv:2610.12489: osp(1|2) admits no compatible left-symmetric superalgebra
structure over a field of characteristic different from 2.

Evaluating the axioms on the basis E, F, H, T₊, T₋ gives polynomial equations in the
structure constants of the product: parity kills the constants of wrong degree, the
supercommutator condition fixes the remaining ones up to 33 free values (dividing by 2 for
the squares of odd basis vectors), and the graded left-symmetric identity gives 270
quadratic equations. These equations have no common solution in any field; `grind` finds
the Gröbner-basis refutation.
-/

namespace OMA.P_arxiv_2610_12489

open OMA.S_arxiv_2610_12489

universe u

variable {K : Type*} [Field K]

def bv (i : Fin 5) : Fin 5 → K := fun j => if i = j then 1 else 0

def q1 : Fin 5 → Fin 5 → Fin 5 → K :=
![![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![-2, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -1, 0]],
  ![![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0]],
  ![![2, 0, 0, 0, 0], ![0, -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, -1]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, -1, 0], ![2, 0, 0, 0, 0], ![0, 0, 1, 0, 0]],
  ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 1, 0, 0], ![0, -2, 0, 0, 0]]]

lemma q2 (v : Fin 5 → K) :
    embed K v = !![v 2, v 0, v 3; v 1, -v 2, -v 4; v 4, v 3, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embed, matE, matF, matH, matTp, matTm]

lemma q3 {v w : Fin 5 → K} (h : embed K v = embed K w) : v = w := by
  rw [q2, q2] at h
  have h0 := congrArg (fun M => M 0 1) h
  have h1 := congrArg (fun M => M 1 0) h
  have h2 := congrArg (fun M => M 0 0) h
  have h3 := congrArg (fun M => M 0 2) h
  have h4 := congrArg (fun M => M 2 0) h
  simp at h0 h1 h2 h3 h4
  funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

lemma q4 (i : Fin 5) : IsHomogeneous K (parity i) (bv i) := by
  intro j hj; simp only [bv]; rw [if_neg]; rintro rfl; exact hj rfl

lemma q5 (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (x y : Fin 5 → K) : mul x y = ∑ m, x m • mul (bv m) y := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]; rfl

lemma q6 (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (x y : Fin 5 → K) : mul x y = ∑ m, y m • mul x (bv m) := by
  conv_lhs => rw [pi_eq_sum_univ y]
  simp only [map_sum, map_smul]; rfl

set_option maxHeartbeats 4000000 in
lemma q7 (i j : Fin 5) :
    embed K (fun k => q1 i j k) = embed K (bv i) * embed K (bv j) -
      superSign K (parity i) (parity j) • (embed K (bv j) * embed K (bv i)) := by
  simp only [q2]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    fin_cases i <;> fin_cases j <;> simp [bv, q1, superSign, parity] <;> ring

theorem q8 (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (h : IsCompatibleLSSA K mul) :
    (∀ i j k, parity k ≠ parity i + parity j → mul (bv i) (bv j) k = 0) ∧
    (∀ i j k, mul (bv i) (bv j) k - superSign K (parity i) (parity j) * mul (bv j) (bv i) k
        = q1 i j k) ∧
    (∀ a b d k, (∑ m, mul (bv a) (bv b) m * mul (bv m) (bv d) k) -
        (∑ m, mul (bv b) (bv d) m * mul (bv a) (bv m) k) =
        superSign K (parity a) (parity b) * ((∑ m, mul (bv b) (bv a) m * mul (bv m) (bv d) k) -
        ∑ m, mul (bv a) (bv d) m * mul (bv b) (bv m) k)) := by
  obtain ⟨z385, hcomp, hls⟩ := h
  refine ⟨fun i j k hk => z385 _ _ _ _ (q4 i) (q4 j) k hk, fun i j k => ?_, fun a b d k => ?_⟩
  · have := q3 ((hcomp _ _ _ _ (q4 i) (q4 j)).trans (q7 i j).symm)
    have := congrFun this k
    simpa using this
  · have := congrFun (hls _ _ _ _ _ _ (q4 a) (q4 b) (q4 d)) k
    rw [q5 mul (mul (bv a) (bv b)), q6 mul (bv a) (mul (bv b) (bv d)),
      q5 mul (mul (bv b) (bv a)), q6 mul (bv b) (mul (bv a) (bv d))]
      at this
    simpa [Finset.sum_apply, smul_eq_mul] using this

set_option maxHeartbeats 8000000 in
theorem main_proof : ∀ (K : Type u) [Field K], ringChar K ≠ 2 →
    ¬ ∃ mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K), IsCompatibleLSSA K mul := by
  intro K _ hK
  rintro ⟨mul, z386⟩
  have h2 : (2:K) ≠ 0 := by
    intro h
    have hd : ringChar K ∣ 2 := ringChar.dvd (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · exact hK h1
  obtain ⟨z0, hcm, hls⟩ := q8 mul z386
  have z387 : superSign K (parity 0) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have z1 : superSign K (parity 0) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have z2 : superSign K (parity 0) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have z5 : superSign K (parity 0) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have z6 : superSign K (parity 0) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have z13 : superSign K (parity 1) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have z388 : superSign K (parity 1) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have z3 : superSign K (parity 1) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have z7 : superSign K (parity 1) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have z8 : superSign K (parity 1) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have z14 : superSign K (parity 2) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have z15 : superSign K (parity 2) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have z389 : superSign K (parity 2) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have z9 : superSign K (parity 2) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have z10 : superSign K (parity 2) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have z17 : superSign K (parity 3) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have z18 : superSign K (parity 3) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have z19 : superSign K (parity 3) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have z11 : superSign K (parity 3) (parity 3) = -1 := by rw [superSign, if_pos (by decide)]
  have z4 : superSign K (parity 3) (parity 4) = -1 := by rw [superSign, if_pos (by decide)]
  have z20 : superSign K (parity 4) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have z21 : superSign K (parity 4) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have z22 : superSign K (parity 4) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have z16 : superSign K (parity 4) (parity 3) = -1 := by rw [superSign, if_pos (by decide)]
  have z12 : superSign K (parity 4) (parity 4) = -1 := by rw [superSign, if_pos (by decide)]
  have z223 : mul (bv 0) (bv 0) 3 = 0 := z0 0 0 3 (by decide)
  have z224 : mul (bv 0) (bv 0) 4 = 0 := z0 0 0 4 (by decide)
  have z225 : mul (bv 0) (bv 1) 3 = 0 := z0 0 1 3 (by decide)
  have z226 : mul (bv 0) (bv 1) 4 = 0 := z0 0 1 4 (by decide)
  have z227 : mul (bv 0) (bv 2) 3 = 0 := z0 0 2 3 (by decide)
  have z228 : mul (bv 0) (bv 2) 4 = 0 := z0 0 2 4 (by decide)
  have z229 : mul (bv 0) (bv 3) 0 = 0 := z0 0 3 0 (by decide)
  have z230 : mul (bv 0) (bv 3) 1 = 0 := z0 0 3 1 (by decide)
  have z231 : mul (bv 0) (bv 3) 2 = 0 := z0 0 3 2 (by decide)
  have z232 : mul (bv 0) (bv 4) 0 = 0 := z0 0 4 0 (by decide)
  have z233 : mul (bv 0) (bv 4) 1 = 0 := z0 0 4 1 (by decide)
  have z234 : mul (bv 0) (bv 4) 2 = 0 := z0 0 4 2 (by decide)
  have z193 : mul (bv 1) (bv 0) 0 = (1) * (mul (bv 0) (bv 1) 0 - (0)) := by
    have h := hcm 0 1 0; rw [z1, show q1 0 1 0 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z194 : mul (bv 1) (bv 0) 1 = (1) * (mul (bv 0) (bv 1) 1 - (0)) := by
    have h := hcm 0 1 1; rw [z1, show q1 0 1 1 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z195 : mul (bv 1) (bv 0) 2 = (1) * (mul (bv 0) (bv 1) 2 - (1)) := by
    have h := hcm 0 1 2; rw [z1, show q1 0 1 2 = (1 : K) from rfl] at h
    linear_combination (-1) * h
  have z235 : mul (bv 1) (bv 0) 3 = 0 := z0 1 0 3 (by decide)
  have z236 : mul (bv 1) (bv 0) 4 = 0 := z0 1 0 4 (by decide)
  have z237 : mul (bv 1) (bv 1) 3 = 0 := z0 1 1 3 (by decide)
  have z238 : mul (bv 1) (bv 1) 4 = 0 := z0 1 1 4 (by decide)
  have z239 : mul (bv 1) (bv 2) 3 = 0 := z0 1 2 3 (by decide)
  have z240 : mul (bv 1) (bv 2) 4 = 0 := z0 1 2 4 (by decide)
  have z241 : mul (bv 1) (bv 3) 0 = 0 := z0 1 3 0 (by decide)
  have z242 : mul (bv 1) (bv 3) 1 = 0 := z0 1 3 1 (by decide)
  have z243 : mul (bv 1) (bv 3) 2 = 0 := z0 1 3 2 (by decide)
  have z244 : mul (bv 1) (bv 4) 0 = 0 := z0 1 4 0 (by decide)
  have z245 : mul (bv 1) (bv 4) 1 = 0 := z0 1 4 1 (by decide)
  have z246 : mul (bv 1) (bv 4) 2 = 0 := z0 1 4 2 (by decide)
  have z196 : mul (bv 2) (bv 0) 0 = (1) * (mul (bv 0) (bv 2) 0 - (-2)) := by
    have h := hcm 0 2 0; rw [z2, show q1 0 2 0 = (-2 : K) from rfl] at h
    linear_combination (-1) * h
  have z197 : mul (bv 2) (bv 0) 1 = (1) * (mul (bv 0) (bv 2) 1 - (0)) := by
    have h := hcm 0 2 1; rw [z2, show q1 0 2 1 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z198 : mul (bv 2) (bv 0) 2 = (1) * (mul (bv 0) (bv 2) 2 - (0)) := by
    have h := hcm 0 2 2; rw [z2, show q1 0 2 2 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z247 : mul (bv 2) (bv 0) 3 = 0 := z0 2 0 3 (by decide)
  have z248 : mul (bv 2) (bv 0) 4 = 0 := z0 2 0 4 (by decide)
  have z199 : mul (bv 2) (bv 1) 0 = (1) * (mul (bv 1) (bv 2) 0 - (0)) := by
    have h := hcm 1 2 0; rw [z3, show q1 1 2 0 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z200 : mul (bv 2) (bv 1) 1 = (1) * (mul (bv 1) (bv 2) 1 - (2)) := by
    have h := hcm 1 2 1; rw [z3, show q1 1 2 1 = (2 : K) from rfl] at h
    linear_combination (-1) * h
  have z201 : mul (bv 2) (bv 1) 2 = (1) * (mul (bv 1) (bv 2) 2 - (0)) := by
    have h := hcm 1 2 2; rw [z3, show q1 1 2 2 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z249 : mul (bv 2) (bv 1) 3 = 0 := z0 2 1 3 (by decide)
  have z250 : mul (bv 2) (bv 1) 4 = 0 := z0 2 1 4 (by decide)
  have z251 : mul (bv 2) (bv 2) 3 = 0 := z0 2 2 3 (by decide)
  have z252 : mul (bv 2) (bv 2) 4 = 0 := z0 2 2 4 (by decide)
  have z253 : mul (bv 2) (bv 3) 0 = 0 := z0 2 3 0 (by decide)
  have z254 : mul (bv 2) (bv 3) 1 = 0 := z0 2 3 1 (by decide)
  have z255 : mul (bv 2) (bv 3) 2 = 0 := z0 2 3 2 (by decide)
  have z256 : mul (bv 2) (bv 4) 0 = 0 := z0 2 4 0 (by decide)
  have z257 : mul (bv 2) (bv 4) 1 = 0 := z0 2 4 1 (by decide)
  have z258 : mul (bv 2) (bv 4) 2 = 0 := z0 2 4 2 (by decide)
  have z259 : mul (bv 3) (bv 0) 0 = 0 := z0 3 0 0 (by decide)
  have z260 : mul (bv 3) (bv 0) 1 = 0 := z0 3 0 1 (by decide)
  have z261 : mul (bv 3) (bv 0) 2 = 0 := z0 3 0 2 (by decide)
  have z202 : mul (bv 3) (bv 0) 3 = (1) * (mul (bv 0) (bv 3) 3 - (0)) := by
    have h := hcm 0 3 3; rw [z5, show q1 0 3 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z203 : mul (bv 3) (bv 0) 4 = (1) * (mul (bv 0) (bv 3) 4 - (0)) := by
    have h := hcm 0 3 4; rw [z5, show q1 0 3 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z262 : mul (bv 3) (bv 1) 0 = 0 := z0 3 1 0 (by decide)
  have z263 : mul (bv 3) (bv 1) 1 = 0 := z0 3 1 1 (by decide)
  have z264 : mul (bv 3) (bv 1) 2 = 0 := z0 3 1 2 (by decide)
  have z204 : mul (bv 3) (bv 1) 3 = (1) * (mul (bv 1) (bv 3) 3 - (0)) := by
    have h := hcm 1 3 3; rw [z7, show q1 1 3 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z205 : mul (bv 3) (bv 1) 4 = (1) * (mul (bv 1) (bv 3) 4 - (-1)) := by
    have h := hcm 1 3 4; rw [z7, show q1 1 3 4 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have z265 : mul (bv 3) (bv 2) 0 = 0 := z0 3 2 0 (by decide)
  have z266 : mul (bv 3) (bv 2) 1 = 0 := z0 3 2 1 (by decide)
  have z267 : mul (bv 3) (bv 2) 2 = 0 := z0 3 2 2 (by decide)
  have z206 : mul (bv 3) (bv 2) 3 = (1) * (mul (bv 2) (bv 3) 3 - (1)) := by
    have h := hcm 2 3 3; rw [z9, show q1 2 3 3 = (1 : K) from rfl] at h
    linear_combination (-1) * h
  have z207 : mul (bv 3) (bv 2) 4 = (1) * (mul (bv 2) (bv 3) 4 - (0)) := by
    have h := hcm 2 3 4; rw [z9, show q1 2 3 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z208 : mul (bv 3) (bv 3) 0 = (1) := by
    have h := hcm 3 3 0; rw [z11, show q1 3 3 0 = (2 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z209 : mul (bv 3) (bv 3) 1 = (0) := by
    have h := hcm 3 3 1; rw [z11, show q1 3 3 1 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z210 : mul (bv 3) (bv 3) 2 = (0) := by
    have h := hcm 3 3 2; rw [z11, show q1 3 3 2 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z268 : mul (bv 3) (bv 3) 3 = 0 := z0 3 3 3 (by decide)
  have z269 : mul (bv 3) (bv 3) 4 = 0 := z0 3 3 4 (by decide)
  have z270 : mul (bv 3) (bv 4) 3 = 0 := z0 3 4 3 (by decide)
  have z271 : mul (bv 3) (bv 4) 4 = 0 := z0 3 4 4 (by decide)
  have z272 : mul (bv 4) (bv 0) 0 = 0 := z0 4 0 0 (by decide)
  have z273 : mul (bv 4) (bv 0) 1 = 0 := z0 4 0 1 (by decide)
  have z274 : mul (bv 4) (bv 0) 2 = 0 := z0 4 0 2 (by decide)
  have z211 : mul (bv 4) (bv 0) 3 = (1) * (mul (bv 0) (bv 4) 3 - (-1)) := by
    have h := hcm 0 4 3; rw [z6, show q1 0 4 3 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have z212 : mul (bv 4) (bv 0) 4 = (1) * (mul (bv 0) (bv 4) 4 - (0)) := by
    have h := hcm 0 4 4; rw [z6, show q1 0 4 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z275 : mul (bv 4) (bv 1) 0 = 0 := z0 4 1 0 (by decide)
  have z276 : mul (bv 4) (bv 1) 1 = 0 := z0 4 1 1 (by decide)
  have z277 : mul (bv 4) (bv 1) 2 = 0 := z0 4 1 2 (by decide)
  have z213 : mul (bv 4) (bv 1) 3 = (1) * (mul (bv 1) (bv 4) 3 - (0)) := by
    have h := hcm 1 4 3; rw [z8, show q1 1 4 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z214 : mul (bv 4) (bv 1) 4 = (1) * (mul (bv 1) (bv 4) 4 - (0)) := by
    have h := hcm 1 4 4; rw [z8, show q1 1 4 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z278 : mul (bv 4) (bv 2) 0 = 0 := z0 4 2 0 (by decide)
  have z279 : mul (bv 4) (bv 2) 1 = 0 := z0 4 2 1 (by decide)
  have z280 : mul (bv 4) (bv 2) 2 = 0 := z0 4 2 2 (by decide)
  have z215 : mul (bv 4) (bv 2) 3 = (1) * (mul (bv 2) (bv 4) 3 - (0)) := by
    have h := hcm 2 4 3; rw [z10, show q1 2 4 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z216 : mul (bv 4) (bv 2) 4 = (1) * (mul (bv 2) (bv 4) 4 - (-1)) := by
    have h := hcm 2 4 4; rw [z10, show q1 2 4 4 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have z217 : mul (bv 4) (bv 3) 0 = (-1) * (mul (bv 3) (bv 4) 0 - (0)) := by
    have h := hcm 3 4 0; rw [z4, show q1 3 4 0 = (0 : K) from rfl] at h
    linear_combination (1) * h
  have z218 : mul (bv 4) (bv 3) 1 = (-1) * (mul (bv 3) (bv 4) 1 - (0)) := by
    have h := hcm 3 4 1; rw [z4, show q1 3 4 1 = (0 : K) from rfl] at h
    linear_combination (1) * h
  have z219 : mul (bv 4) (bv 3) 2 = (-1) * (mul (bv 3) (bv 4) 2 - (1)) := by
    have h := hcm 3 4 2; rw [z4, show q1 3 4 2 = (1 : K) from rfl] at h
    linear_combination (1) * h
  have z281 : mul (bv 4) (bv 3) 3 = 0 := z0 4 3 3 (by decide)
  have z282 : mul (bv 4) (bv 3) 4 = 0 := z0 4 3 4 (by decide)
  have z220 : mul (bv 4) (bv 4) 0 = (0) := by
    have h := hcm 4 4 0; rw [z12, show q1 4 4 0 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z221 : mul (bv 4) (bv 4) 1 = (-1) := by
    have h := hcm 4 4 1; rw [z12, show q1 4 4 1 = (-2 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z222 : mul (bv 4) (bv 4) 2 = (0) := by
    have h := hcm 4 4 2; rw [z12, show q1 4 4 2 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z283 : mul (bv 4) (bv 4) 3 = 0 := z0 4 4 3 (by decide)
  have z284 : mul (bv 4) (bv 4) 4 = 0 := z0 4 4 4 (by decide)
  have z375 := hls 0 1 0 0; rw [z1] at z375
  have z376 := hls 0 1 0 1; rw [z1] at z376
  have z377 := hls 0 1 0 2; rw [z1] at z377
  have z378 := hls 0 1 1 0; rw [z1] at z378
  have z379 := hls 0 1 1 1; rw [z1] at z379
  have z380 := hls 0 1 1 2; rw [z1] at z380
  have z381 := hls 0 1 2 0; rw [z1] at z381
  have z382 := hls 0 1 2 1; rw [z1] at z382
  have z383 := hls 0 1 2 2; rw [z1] at z383
  have z384 := hls 0 1 3 3; rw [z1] at z384
  have z285 := hls 0 1 3 4; rw [z1] at z285
  have z286 := hls 0 1 4 3; rw [z1] at z286
  have z287 := hls 0 1 4 4; rw [z1] at z287
  have z288 := hls 0 2 0 0; rw [z2] at z288
  have z289 := hls 0 2 0 1; rw [z2] at z289
  have z290 := hls 0 2 0 2; rw [z2] at z290
  have z291 := hls 0 2 1 0; rw [z2] at z291
  have z292 := hls 0 2 1 1; rw [z2] at z292
  have z293 := hls 0 2 1 2; rw [z2] at z293
  have z294 := hls 0 2 2 0; rw [z2] at z294
  have z295 := hls 0 2 2 1; rw [z2] at z295
  have z296 := hls 0 2 2 2; rw [z2] at z296
  have z297 := hls 0 2 3 3; rw [z2] at z297
  have z298 := hls 0 2 3 4; rw [z2] at z298
  have z299 := hls 0 2 4 3; rw [z2] at z299
  have z300 := hls 0 2 4 4; rw [z2] at z300
  have z301 := hls 0 3 0 3; rw [z5] at z301
  have z302 := hls 0 3 0 4; rw [z5] at z302
  have z303 := hls 0 3 1 3; rw [z5] at z303
  have z304 := hls 0 3 1 4; rw [z5] at z304
  have z305 := hls 0 3 2 3; rw [z5] at z305
  have z306 := hls 0 3 2 4; rw [z5] at z306
  have z307 := hls 0 3 3 0; rw [z5] at z307
  have z308 := hls 0 3 3 1; rw [z5] at z308
  have z309 := hls 0 3 3 2; rw [z5] at z309
  have z310 := hls 0 3 4 0; rw [z5] at z310
  have z311 := hls 0 3 4 1; rw [z5] at z311
  have z312 := hls 0 3 4 2; rw [z5] at z312
  have z313 := hls 0 4 0 3; rw [z6] at z313
  have z314 := hls 0 4 0 4; rw [z6] at z314
  have z315 := hls 0 4 1 3; rw [z6] at z315
  have z316 := hls 0 4 1 4; rw [z6] at z316
  have z317 := hls 0 4 2 3; rw [z6] at z317
  have z318 := hls 0 4 2 4; rw [z6] at z318
  have z319 := hls 0 4 3 0; rw [z6] at z319
  have z320 := hls 0 4 3 1; rw [z6] at z320
  have z321 := hls 0 4 3 2; rw [z6] at z321
  have z322 := hls 0 4 4 0; rw [z6] at z322
  have z323 := hls 0 4 4 1; rw [z6] at z323
  have z324 := hls 0 4 4 2; rw [z6] at z324
  have z325 := hls 1 0 0 0; rw [z13] at z325
  have z326 := hls 1 0 0 1; rw [z13] at z326
  have z327 := hls 1 0 0 2; rw [z13] at z327
  have z328 := hls 1 0 1 0; rw [z13] at z328
  have z329 := hls 1 0 1 1; rw [z13] at z329
  have z330 := hls 1 0 1 2; rw [z13] at z330
  have z331 := hls 1 0 2 0; rw [z13] at z331
  have z332 := hls 1 0 2 1; rw [z13] at z332
  have z333 := hls 1 0 2 2; rw [z13] at z333
  have z334 := hls 1 0 3 3; rw [z13] at z334
  have z335 := hls 1 0 3 4; rw [z13] at z335
  have z336 := hls 1 0 4 3; rw [z13] at z336
  have z337 := hls 1 0 4 4; rw [z13] at z337
  have z338 := hls 1 2 0 0; rw [z3] at z338
  have z339 := hls 1 2 0 1; rw [z3] at z339
  have z340 := hls 1 2 0 2; rw [z3] at z340
  have z341 := hls 1 2 1 0; rw [z3] at z341
  have z342 := hls 1 2 1 1; rw [z3] at z342
  have z343 := hls 1 2 1 2; rw [z3] at z343
  have z344 := hls 1 2 2 0; rw [z3] at z344
  have z345 := hls 1 2 2 1; rw [z3] at z345
  have z346 := hls 1 2 2 2; rw [z3] at z346
  have z347 := hls 1 2 3 3; rw [z3] at z347
  have z348 := hls 1 2 3 4; rw [z3] at z348
  have z349 := hls 1 2 4 3; rw [z3] at z349
  have z350 := hls 1 2 4 4; rw [z3] at z350
  have z351 := hls 1 3 0 3; rw [z7] at z351
  have z352 := hls 1 3 0 4; rw [z7] at z352
  have z353 := hls 1 3 1 3; rw [z7] at z353
  have z354 := hls 1 3 1 4; rw [z7] at z354
  have z355 := hls 1 3 2 3; rw [z7] at z355
  have z356 := hls 1 3 2 4; rw [z7] at z356
  have z357 := hls 1 3 3 0; rw [z7] at z357
  have z358 := hls 1 3 3 1; rw [z7] at z358
  have z359 := hls 1 3 3 2; rw [z7] at z359
  have z360 := hls 1 3 4 0; rw [z7] at z360
  have z361 := hls 1 3 4 1; rw [z7] at z361
  have z362 := hls 1 3 4 2; rw [z7] at z362
  have z363 := hls 1 4 0 3; rw [z8] at z363
  have z364 := hls 1 4 0 4; rw [z8] at z364
  have z365 := hls 1 4 1 3; rw [z8] at z365
  have z366 := hls 1 4 1 4; rw [z8] at z366
  have z367 := hls 1 4 2 3; rw [z8] at z367
  have z368 := hls 1 4 2 4; rw [z8] at z368
  have z369 := hls 1 4 3 0; rw [z8] at z369
  have z370 := hls 1 4 3 1; rw [z8] at z370
  have z371 := hls 1 4 3 2; rw [z8] at z371
  have z372 := hls 1 4 4 0; rw [z8] at z372
  have z373 := hls 1 4 4 1; rw [z8] at z373
  have z374 := hls 1 4 4 2; rw [z8] at z374
  have z23 := hls 2 0 0 0; rw [z14] at z23
  have z24 := hls 2 0 0 1; rw [z14] at z24
  have z25 := hls 2 0 0 2; rw [z14] at z25
  have z26 := hls 2 0 1 0; rw [z14] at z26
  have z27 := hls 2 0 1 1; rw [z14] at z27
  have z28 := hls 2 0 1 2; rw [z14] at z28
  have z29 := hls 2 0 2 0; rw [z14] at z29
  have z30 := hls 2 0 2 1; rw [z14] at z30
  have z31 := hls 2 0 2 2; rw [z14] at z31
  have z32 := hls 2 0 3 3; rw [z14] at z32
  have z33 := hls 2 0 3 4; rw [z14] at z33
  have z34 := hls 2 0 4 3; rw [z14] at z34
  have z35 := hls 2 0 4 4; rw [z14] at z35
  have z36 := hls 2 1 0 0; rw [z15] at z36
  have z37 := hls 2 1 0 1; rw [z15] at z37
  have z38 := hls 2 1 0 2; rw [z15] at z38
  have z39 := hls 2 1 1 0; rw [z15] at z39
  have z40 := hls 2 1 1 1; rw [z15] at z40
  have z41 := hls 2 1 1 2; rw [z15] at z41
  have z42 := hls 2 1 2 0; rw [z15] at z42
  have z43 := hls 2 1 2 1; rw [z15] at z43
  have z44 := hls 2 1 2 2; rw [z15] at z44
  have z45 := hls 2 1 3 3; rw [z15] at z45
  have z46 := hls 2 1 3 4; rw [z15] at z46
  have z47 := hls 2 1 4 3; rw [z15] at z47
  have z48 := hls 2 1 4 4; rw [z15] at z48
  have z49 := hls 2 3 0 3; rw [z9] at z49
  have z50 := hls 2 3 0 4; rw [z9] at z50
  have z51 := hls 2 3 1 3; rw [z9] at z51
  have z52 := hls 2 3 1 4; rw [z9] at z52
  have z53 := hls 2 3 2 3; rw [z9] at z53
  have z54 := hls 2 3 2 4; rw [z9] at z54
  have z55 := hls 2 3 3 0; rw [z9] at z55
  have z56 := hls 2 3 3 1; rw [z9] at z56
  have z57 := hls 2 3 3 2; rw [z9] at z57
  have z58 := hls 2 3 4 0; rw [z9] at z58
  have z59 := hls 2 3 4 1; rw [z9] at z59
  have z60 := hls 2 3 4 2; rw [z9] at z60
  have z61 := hls 2 4 0 3; rw [z10] at z61
  have z62 := hls 2 4 0 4; rw [z10] at z62
  have z63 := hls 2 4 1 3; rw [z10] at z63
  have z64 := hls 2 4 1 4; rw [z10] at z64
  have z65 := hls 2 4 2 3; rw [z10] at z65
  have z66 := hls 2 4 2 4; rw [z10] at z66
  have z67 := hls 2 4 3 0; rw [z10] at z67
  have z68 := hls 2 4 3 1; rw [z10] at z68
  have z69 := hls 2 4 3 2; rw [z10] at z69
  have z70 := hls 2 4 4 0; rw [z10] at z70
  have z71 := hls 2 4 4 1; rw [z10] at z71
  have z72 := hls 2 4 4 2; rw [z10] at z72
  have z73 := hls 3 0 0 3; rw [z17] at z73
  have z74 := hls 3 0 0 4; rw [z17] at z74
  have z75 := hls 3 0 1 3; rw [z17] at z75
  have z76 := hls 3 0 1 4; rw [z17] at z76
  have z77 := hls 3 0 2 3; rw [z17] at z77
  have z78 := hls 3 0 2 4; rw [z17] at z78
  have z79 := hls 3 0 3 0; rw [z17] at z79
  have z80 := hls 3 0 3 1; rw [z17] at z80
  have z81 := hls 3 0 3 2; rw [z17] at z81
  have z82 := hls 3 0 4 0; rw [z17] at z82
  have z83 := hls 3 0 4 1; rw [z17] at z83
  have z84 := hls 3 0 4 2; rw [z17] at z84
  have z85 := hls 3 1 0 3; rw [z18] at z85
  have z86 := hls 3 1 0 4; rw [z18] at z86
  have z87 := hls 3 1 1 3; rw [z18] at z87
  have z88 := hls 3 1 1 4; rw [z18] at z88
  have z89 := hls 3 1 2 3; rw [z18] at z89
  have z90 := hls 3 1 2 4; rw [z18] at z90
  have z91 := hls 3 1 3 0; rw [z18] at z91
  have z92 := hls 3 1 3 1; rw [z18] at z92
  have z93 := hls 3 1 3 2; rw [z18] at z93
  have z94 := hls 3 1 4 0; rw [z18] at z94
  have z95 := hls 3 1 4 1; rw [z18] at z95
  have z96 := hls 3 1 4 2; rw [z18] at z96
  have z97 := hls 3 2 0 3; rw [z19] at z97
  have z98 := hls 3 2 0 4; rw [z19] at z98
  have z99 := hls 3 2 1 3; rw [z19] at z99
  have z100 := hls 3 2 1 4; rw [z19] at z100
  have z101 := hls 3 2 2 3; rw [z19] at z101
  have z102 := hls 3 2 2 4; rw [z19] at z102
  have z103 := hls 3 2 3 0; rw [z19] at z103
  have z104 := hls 3 2 3 1; rw [z19] at z104
  have z105 := hls 3 2 3 2; rw [z19] at z105
  have z106 := hls 3 2 4 0; rw [z19] at z106
  have z107 := hls 3 2 4 1; rw [z19] at z107
  have z108 := hls 3 2 4 2; rw [z19] at z108
  have z109 := hls 3 3 0 0; rw [z11] at z109
  have z110 := hls 3 3 0 1; rw [z11] at z110
  have z111 := hls 3 3 0 2; rw [z11] at z111
  have z112 := hls 3 3 1 0; rw [z11] at z112
  have z113 := hls 3 3 1 1; rw [z11] at z113
  have z114 := hls 3 3 1 2; rw [z11] at z114
  have z115 := hls 3 3 2 0; rw [z11] at z115
  have z116 := hls 3 3 2 1; rw [z11] at z116
  have z117 := hls 3 3 2 2; rw [z11] at z117
  have z118 := hls 3 3 4 3; rw [z11] at z118
  have z119 := hls 3 3 4 4; rw [z11] at z119
  have z120 := hls 3 4 0 0; rw [z4] at z120
  have z121 := hls 3 4 0 1; rw [z4] at z121
  have z122 := hls 3 4 0 2; rw [z4] at z122
  have z123 := hls 3 4 1 0; rw [z4] at z123
  have z124 := hls 3 4 1 1; rw [z4] at z124
  have z125 := hls 3 4 1 2; rw [z4] at z125
  have z126 := hls 3 4 2 0; rw [z4] at z126
  have z127 := hls 3 4 2 1; rw [z4] at z127
  have z128 := hls 3 4 2 2; rw [z4] at z128
  have z129 := hls 3 4 3 3; rw [z4] at z129
  have z130 := hls 3 4 3 4; rw [z4] at z130
  have z131 := hls 3 4 4 3; rw [z4] at z131
  have z132 := hls 3 4 4 4; rw [z4] at z132
  have z133 := hls 4 0 0 3; rw [z20] at z133
  have z134 := hls 4 0 0 4; rw [z20] at z134
  have z135 := hls 4 0 1 3; rw [z20] at z135
  have z136 := hls 4 0 1 4; rw [z20] at z136
  have z137 := hls 4 0 2 3; rw [z20] at z137
  have z138 := hls 4 0 2 4; rw [z20] at z138
  have z139 := hls 4 0 3 0; rw [z20] at z139
  have z140 := hls 4 0 3 1; rw [z20] at z140
  have z141 := hls 4 0 3 2; rw [z20] at z141
  have z142 := hls 4 0 4 0; rw [z20] at z142
  have z143 := hls 4 0 4 1; rw [z20] at z143
  have z144 := hls 4 0 4 2; rw [z20] at z144
  have z145 := hls 4 1 0 3; rw [z21] at z145
  have z146 := hls 4 1 0 4; rw [z21] at z146
  have z147 := hls 4 1 1 3; rw [z21] at z147
  have z148 := hls 4 1 1 4; rw [z21] at z148
  have z149 := hls 4 1 2 3; rw [z21] at z149
  have z150 := hls 4 1 2 4; rw [z21] at z150
  have z151 := hls 4 1 3 0; rw [z21] at z151
  have z152 := hls 4 1 3 1; rw [z21] at z152
  have z153 := hls 4 1 3 2; rw [z21] at z153
  have z154 := hls 4 1 4 0; rw [z21] at z154
  have z155 := hls 4 1 4 1; rw [z21] at z155
  have z156 := hls 4 1 4 2; rw [z21] at z156
  have z157 := hls 4 2 0 3; rw [z22] at z157
  have z158 := hls 4 2 0 4; rw [z22] at z158
  have z159 := hls 4 2 1 3; rw [z22] at z159
  have z160 := hls 4 2 1 4; rw [z22] at z160
  have z161 := hls 4 2 2 3; rw [z22] at z161
  have z162 := hls 4 2 2 4; rw [z22] at z162
  have z163 := hls 4 2 3 0; rw [z22] at z163
  have z164 := hls 4 2 3 1; rw [z22] at z164
  have z165 := hls 4 2 3 2; rw [z22] at z165
  have z166 := hls 4 2 4 0; rw [z22] at z166
  have z167 := hls 4 2 4 1; rw [z22] at z167
  have z168 := hls 4 2 4 2; rw [z22] at z168
  have z169 := hls 4 3 0 0; rw [z16] at z169
  have z170 := hls 4 3 0 1; rw [z16] at z170
  have z171 := hls 4 3 0 2; rw [z16] at z171
  have z172 := hls 4 3 1 0; rw [z16] at z172
  have z173 := hls 4 3 1 1; rw [z16] at z173
  have z174 := hls 4 3 1 2; rw [z16] at z174
  have z175 := hls 4 3 2 0; rw [z16] at z175
  have z176 := hls 4 3 2 1; rw [z16] at z176
  have z177 := hls 4 3 2 2; rw [z16] at z177
  have z178 := hls 4 3 3 3; rw [z16] at z178
  have z179 := hls 4 3 3 4; rw [z16] at z179
  have z180 := hls 4 3 4 3; rw [z16] at z180
  have z181 := hls 4 3 4 4; rw [z16] at z181
  have z182 := hls 4 4 0 0; rw [z12] at z182
  have z183 := hls 4 4 0 1; rw [z12] at z183
  have z184 := hls 4 4 0 2; rw [z12] at z184
  have z185 := hls 4 4 1 0; rw [z12] at z185
  have z186 := hls 4 4 1 1; rw [z12] at z186
  have z187 := hls 4 4 1 2; rw [z12] at z187
  have z188 := hls 4 4 2 0; rw [z12] at z188
  have z189 := hls 4 4 2 1; rw [z12] at z189
  have z190 := hls 4 4 2 2; rw [z12] at z190
  have z191 := hls 4 4 3 3; rw [z12] at z191
  have z192 := hls 4 4 3 4; rw [z12] at z192
  simp only [Fin.sum_univ_five, z223, z224, z225, z226, z227, z228, z229, z230, z231, z232, z233, z234, z193, z194, z195, z235, z236, z237, z238, z239, z240, z241, z242, z243, z244, z245, z246, z196, z197, z198, z247, z248, z199, z200, z201, z249, z250, z251, z252, z253, z254, z255, z256, z257, z258, z259, z260, z261, z202, z203, z262, z263, z264, z204, z205, z265, z266, z267, z206, z207, z208, z209, z210, z268, z269, z270, z271, z272, z273, z274, z211, z212, z275, z276, z277, z213, z214, z278, z279, z280, z215, z216, z217, z218, z219, z281, z282, z220, z221, z222, z283, z284] at z375 z376 z377 z378 z379 z380 z381 z382 z383 z384 z285 z286 z287 z288 z289 z290 z291 z292 z293 z294 z295 z296 z297 z298 z299 z300 z301 z302 z303 z304 z305 z306 z307 z308 z309 z310 z311 z312 z313 z314 z315 z316 z317 z318 z319 z320 z321 z322 z323 z324 z325 z326 z327 z328 z329 z330 z331 z332 z333 z334 z335 z336 z337 z338 z339 z340 z341 z342 z343 z344 z345 z346 z347 z348 z349 z350 z351 z352 z353 z354 z355 z356 z357 z358 z359 z360 z361 z362 z363 z364 z365 z366 z367 z368 z369 z370 z371 z372 z373 z374 z23 z24 z25 z26 z27 z28 z29 z30 z31 z32 z33 z34 z35 z36 z37 z38 z39 z40 z41 z42 z43 z44 z45 z46 z47 z48 z49 z50 z51 z52 z53 z54 z55 z56 z57 z58 z59 z60 z61 z62 z63 z64 z65 z66 z67 z68 z69 z70 z71 z72 z73 z74 z75 z76 z77 z78 z79 z80 z81 z82 z83 z84 z85 z86 z87 z88 z89 z90 z91 z92 z93 z94 z95 z96 z97 z98 z99 z100 z101 z102 z103 z104 z105 z106 z107 z108 z109 z110 z111 z112 z113 z114 z115 z116 z117 z118 z119 z120 z121 z122 z123 z124 z125 z126 z127 z128 z129 z130 z131 z132 z133 z134 z135 z136 z137 z138 z139 z140 z141 z142 z143 z144 z145 z146 z147 z148 z149 z150 z151 z152 z153 z154 z155 z156 z157 z158 z159 z160 z161 z162 z163 z164 z165 z166 z167 z168 z169 z170 z171 z172 z173 z174 z175 z176 z177 z178 z179 z180 z181 z182 z183 z184 z185 z186 z187 z188 z189 z190 z191 z192
  grind

end OMA.P_arxiv_2610_12489

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12489.main :=
  OMA.P_arxiv_2610_12489.main_proof
