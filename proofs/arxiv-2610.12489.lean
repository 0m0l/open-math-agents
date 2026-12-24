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

def brk : Fin 5 → Fin 5 → Fin 5 → K :=
![![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![-2, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -1, 0]],
  ![![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0]],
  ![![2, 0, 0, 0, 0], ![0, -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, -1]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, -1, 0], ![2, 0, 0, 0, 0], ![0, 0, 1, 0, 0]],
  ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 1, 0, 0], ![0, -2, 0, 0, 0]]]

lemma embed_eq (v : Fin 5 → K) :
    embed K v = !![v 2, v 0, v 3; v 1, -v 2, -v 4; v 4, v 3, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embed, matE, matF, matH, matTp, matTm]

lemma embed_inj {v w : Fin 5 → K} (h : embed K v = embed K w) : v = w := by
  rw [embed_eq, embed_eq] at h
  have h0 := congrArg (fun M => M 0 1) h
  have h1 := congrArg (fun M => M 1 0) h
  have h2 := congrArg (fun M => M 0 0) h
  have h3 := congrArg (fun M => M 0 2) h
  have h4 := congrArg (fun M => M 2 0) h
  simp at h0 h1 h2 h3 h4
  funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

lemma hom_bv (i : Fin 5) : IsHomogeneous K (parity i) (bv i) := by
  intro j hj; simp only [bv]; rw [if_neg]; rintro rfl; exact hj rfl

lemma mul_left_expand (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (x y : Fin 5 → K) : mul x y = ∑ m, x m • mul (bv m) y := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]; rfl

lemma mul_right_expand (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (x y : Fin 5 → K) : mul x y = ∑ m, y m • mul x (bv m) := by
  conv_lhs => rw [pi_eq_sum_univ y]
  simp only [map_sum, map_smul]; rfl

set_option maxHeartbeats 4000000 in
lemma brk_spec (i j : Fin 5) :
    embed K (fun k => brk i j k) = embed K (bv i) * embed K (bv j) -
      superSign K (parity i) (parity j) • (embed K (bv j) * embed K (bv i)) := by
  simp only [embed_eq]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    fin_cases i <;> fin_cases j <;> simp [bv, brk, superSign, parity] <;> ring

theorem bridge (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (h : IsCompatibleLSSA K mul) :
    (∀ i j k, parity k ≠ parity i + parity j → mul (bv i) (bv j) k = 0) ∧
    (∀ i j k, mul (bv i) (bv j) k - superSign K (parity i) (parity j) * mul (bv j) (bv i) k
        = brk i j k) ∧
    (∀ a b d k, (∑ m, mul (bv a) (bv b) m * mul (bv m) (bv d) k) -
        (∑ m, mul (bv b) (bv d) m * mul (bv a) (bv m) k) =
        superSign K (parity a) (parity b) * ((∑ m, mul (bv b) (bv a) m * mul (bv m) (bv d) k) -
        ∑ m, mul (bv a) (bv d) m * mul (bv b) (bv m) k)) := by
  obtain ⟨hhom, hcomp, hls⟩ := h
  refine ⟨fun i j k hk => hhom _ _ _ _ (hom_bv i) (hom_bv j) k hk, fun i j k => ?_, fun a b d k => ?_⟩
  · have := embed_inj ((hcomp _ _ _ _ (hom_bv i) (hom_bv j)).trans (brk_spec i j).symm)
    have := congrFun this k
    simpa using this
  · have := congrFun (hls _ _ _ _ _ _ (hom_bv a) (hom_bv b) (hom_bv d)) k
    rw [mul_left_expand mul (mul (bv a) (bv b)), mul_right_expand mul (bv a) (mul (bv b) (bv d)),
      mul_left_expand mul (mul (bv b) (bv a)), mul_right_expand mul (bv b) (mul (bv a) (bv d))]
      at this
    simpa [Finset.sum_apply, smul_eq_mul] using this

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem main_proof : ∀ (K : Type u) [Field K], ringChar K ≠ 2 →
    ¬ ∃ mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K), IsCompatibleLSSA K mul := by
  intro K _ hK
  rintro ⟨mul, hmul⟩
  have h2 : (2:K) ≠ 0 := by
    intro h
    have hd : ringChar K ∣ 2 := ringChar.dvd (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · exact hK h1
  obtain ⟨hpz, hcm, hls⟩ := bridge mul hmul
  simp [Fin.forall_fin_succ, Fin.sum_univ_five, parity, superSign, brk] at hpz hcm hls
  grind

end OMA.P_arxiv_2610_12489

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12489.main :=
  OMA.P_arxiv_2610_12489.main_proof
