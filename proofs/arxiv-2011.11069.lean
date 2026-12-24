import OMAStatements.S_arxiv_2011_11069
import Mathlib

namespace OMA_H_S
open MvPolynomial OMA.S_arxiv_2011_11069

variable {K : Type*} [Field K]

theorem fd (n d k : ℕ) (pts : Fin k → Fin (n+1) → K) :
    FiniteDimensional K (singSubmodule K n d k pts) := by
  have h : singSubmodule K n d k pts ≤ restrictTotalDegree (Fin (n+1)) K d := by
    intro F hF
    rw [mem_restrictTotalDegree]
    exact hF.1.totalDegree_le
  exact Submodule.finiteDimensional_of_le h

theorem indep (r : ℕ) : LinearIndependent K (fun z : Sym2 (Fin r) =>
    Sym2.lift ⟨fun a b => (X a * X b : MvPolynomial (Fin r) K), fun a b => mul_comm _ _⟩ z) := by
  have hinj : Function.Injective (fun z : Sym2 (Fin r) =>
      Sym2.lift ⟨fun a b => (Finsupp.single a 1 + Finsupp.single b 1 : Fin r →₀ ℕ), fun a b => add_comm _ _⟩ z) := by
    intro z w h
    induction z using Sym2.ind with
    | h a b =>
      induction w using Sym2.ind with
      | h c d =>
        simp only [Sym2.lift_mk] at h
        have h' := congrArg Finsupp.toMultiset h
        simp only [map_add, Finsupp.toMultiset_single, one_smul] at h'
        rw [Multiset.singleton_add, Multiset.singleton_add] at h'
        rcases Multiset.cons_eq_cons.mp h' with ⟨h1, h2⟩ | ⟨_, t, h1, h2⟩
        · rw [Multiset.singleton_inj] at h2; rw [h1, h2]
        · have e1 := congrArg Multiset.card h1
          simp at e1
          subst e1
          simp at h1 h2
          subst h1 h2
          exact Sym2.eq_swap
  have := (basisMonomials (Fin r) K).linearIndependent.comp _ hinj
  have e : (fun z : Sym2 (Fin r) =>
      Sym2.lift ⟨fun a b => (X a * X b : MvPolynomial (Fin r) K), fun a b => mul_comm _ _⟩ z) =
      (basisMonomials (Fin r) K) ∘ (fun z : Sym2 (Fin r) =>
      Sym2.lift ⟨fun a b => (Finsupp.single a 1 + Finsupp.single b 1 : Fin r →₀ ℕ), fun a b => add_comm _ _⟩ z) := by
    funext z
    induction z using Sym2.ind with
    | h a b =>
      simp only [Sym2.lift_mk, Function.comp_apply, coe_basisMonomials, X, monomial_mul, one_mul]
  rw [e]
  exact this

theorem chain (g : Fin 5 → MvPolynomial (Fin 5) K) (i : Fin 5) (p : MvPolynomial (Fin 5) K) :
    pderiv i (aeval g p) = ∑ m, aeval g (pderiv m p) * pderiv i (g m) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n h =>
    simp only [map_mul, aeval_X, pderiv_mul, h, map_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun m _ => by ring)
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hm
        rw [pderiv_X_of_ne (Ne.symm hm)]; simp
      · simp

theorem p1 (n k : ℕ) (h2 : 2 ≤ k) (hk : k ≤ n) (pts : Fin k → Fin (n + 1) → K) :
    (n+2-k).choose 2 ≤ Module.finrank K (singSubmodule K n 2 k pts) := by
  obtain ⟨r, hr⟩ : ∃ r, r = n+1-k := ⟨_, rfl⟩
  let P : Matrix (Fin k) (Fin (n+1)) K := Matrix.of pts
  have hker : r ≤ Module.finrank K (LinearMap.ker P.mulVecLin) := by
    have h := P.mulVecLin.finrank_range_add_finrank_ker
    have h' := Submodule.finrank_le (LinearMap.range P.mulVecLin)
    simp at h h'
    omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hker
  let c : Fin r → Fin (n+1) → K := fun a => (f a).1
  have hc : LinearIndependent K c := hf.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hg : LinearMap.ker (Fintype.linearCombination K c) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    funext a
    exact Fintype.linearIndependent_iff.mp hc m (by simpa [Fintype.linearCombination_apply] using hm) a
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ hg
  let l : Fin r → MvPolynomial (Fin (n+1)) K := fun a => ∑ i, C (c a i) * X i
  let σ : MvPolynomial (Fin (n+1)) K →ₐ[K] MvPolynomial (Fin r) K :=
    aeval (fun i => ∑ b, C (h (Pi.single i 1) b) * X b)
  have hσ : ∀ a, σ (l a) = X a := by
    intro a
    have key : ∀ b, ∑ i, c a i * h (Pi.single i 1) b = if a = b then 1 else 0 := by
      intro b
      have e : c a = ∑ i, c a i • (Pi.single i 1 : Fin (n+1) → K) := by
        exact pi_eq_sum_univ' (c a)
      have e2 : h (c a) = Pi.single a 1 := by
        have := LinearMap.congr_fun hh (Pi.single a 1)
        simpa [Fintype.linearCombination_apply_single] using this
      have := congrFun (congrArg h e) b
      rw [e2, map_sum] at this
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, Pi.single_apply]
      simp [eq_comm]
    simp only [σ, l, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, key]
    simp
  have hmem : ∀ a b, l a * l b ∈ singSubmodule K n 2 k pts := by
    intro a b
    have hl : ∀ a, (l a).IsHomogeneous 1 := fun a =>
      IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X _ _).C_mul _)
    have hz : ∀ a j, eval (pts j) (l a) = 0 := by
      intro a j
      have := congrFun (LinearMap.mem_ker.mp (f a).2) j
      change (∑ i, pts j i * c a i) = 0 at this
      simp only [l, map_sum, map_mul, eval_C, eval_X]
      rw [← this]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    refine ⟨(hl a).mul (hl b), fun j i => ?_⟩
    rw [pderiv_mul, map_add, map_mul, map_mul, hz, hz, mul_zero, zero_mul, add_zero]
  let v : Sym2 (Fin r) → singSubmodule K n 2 k pts := Sym2.lift ⟨fun a b => ⟨l a * l b, hmem a b⟩,
    fun a b => Subtype.ext (mul_comm _ _)⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp (σ.toLinearMap ∘ₗ (singSubmodule K n 2 k pts).subtype)
    have e : (σ.toLinearMap ∘ₗ (singSubmodule K n 2 k pts).subtype) ∘ v = (fun z : Sym2 (Fin r) =>
        Sym2.lift ⟨fun a b => (X a * X b : MvPolynomial (Fin r) K), fun a b => mul_comm _ _⟩ z) := by
      funext z
      induction z using Sym2.ind with
      | h a b => simp [v, hσ]
    rw [e]
    exact indep r
  have := fd n 2 k pts
  have h3 := hv.fintype_card_le_finrank
  rw [Sym2.card, Fintype.card_fin] at h3
  rwa [show n+2-k = r+1 by omega]

theorem p2 (n k : ℕ) (hk : k < (n+2).choose 2) (pts : Fin k → Fin (n + 1) → K) :
    ∃ F ∈ singSubmodule K n 4 k pts, F ≠ 0 ∧ 0 < Module.finrank K (singSubmodule K n 4 k pts) := by
  let q : Sym2 (Fin (n+1)) → MvPolynomial (Fin (n+1)) K := fun z =>
    Sym2.lift ⟨fun a b => (X a * X b : MvPolynomial (Fin (n+1)) K), fun a b => mul_comm _ _⟩ z
  let T : (Sym2 (Fin (n+1)) → K) →ₗ[K] (Fin k → K) :=
    LinearMap.pi (fun j => Fintype.linearCombination K (fun z => eval (pts j) (q z)))
  have hT : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Sym2.card,
      Fintype.card_fin, Fintype.card_fin]
    exact hk
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hT
  let Q := ∑ z, c z • q z
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hc0
    funext z
    exact Fintype.linearIndependent_iff.mp (indep (K := K) (n+1)) c h z
  have hQz : ∀ j, eval (pts j) Q = 0 := by
    intro j
    have := congrFun (LinearMap.mem_ker.mp hc) j
    simpa [T, Q, Fintype.linearCombination_apply, smul_eval] using this
  have hQh : Q.IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro z _
    rw [smul_eq_C_mul]
    apply IsHomogeneous.C_mul
    induction z using Sym2.ind with
    | h a b => exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  have hmem : Q * Q ∈ singSubmodule K n 4 k pts := by
    refine ⟨hQh.mul hQh, fun j i => ?_⟩
    rw [pderiv_mul, map_add, map_mul, map_mul, hQz, mul_zero, zero_mul, add_zero]
  refine ⟨Q*Q, hmem, mul_ne_zero hQ0 hQ0, ?_⟩
  have := fd n 4 k pts
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨Q*Q, hmem⟩, fun h => mul_ne_zero hQ0 hQ0 (congrArg Subtype.val h)⟩

end OMA_H_S

open MvPolynomial OMA.S_arxiv_2011_11069 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11069.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro n k h2 hk
    have key : expectedDim n 2 k < ((n+2-k).choose 2 : ℤ) := by
      have hpos : 0 < (n+2-k).choose 2 := Nat.choose_pos (by omega)
      unfold expectedDim
      apply max_lt (by exact_mod_cast hpos)
      have e : ∀ m : ℕ, ((m.choose 2 : ℕ) : ℚ) = m * (m-1) / 2 := fun m => Nat.cast_choose_two ℚ m
      have : (((n+2).choose 2 : ℕ) : ℚ) - k * (n+1) < (((n+2-k).choose 2 : ℕ) : ℚ) := by
        rw [e, e, Nat.cast_sub (by omega)]
        push_cast
        have : (2:ℚ) ≤ k := by exact_mod_cast h2
        nlinarith
      exact_mod_cast this
    refine ⟨key, fun pts => lt_of_lt_of_le key ?_⟩
    exact_mod_cast OMA_H_S.p1 n k h2 hk pts
  · intro n k h
    have h0 : expectedDim n 4 k = 0 ∧ k < (n+2).choose 2 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by unfold expectedDim; decide, by decide⟩
    refine ⟨h0.1, fun pts => ?_⟩
    obtain ⟨F, hF, hF0, hr⟩ := OMA_H_S.p2 n k h0.2 pts
    exact ⟨F, hF, hF0, by rw [h0.1]; exact_mod_cast hr⟩
  · have h0 : expectedDim 4 3 7 = 0 := by unfold expectedDim; decide
    refine ⟨h0, fun M hM s t => ?_⟩
    intro pts
    let g : Matrix (Fin 5) (Fin 5) K → Fin 5 → MvPolynomial (Fin 5) K :=
      fun N i => ∑ j, C (N i j) * X j
    have hev : ∀ (N : Matrix (Fin 5) (Fin 5) K) (x : Fin 5 → K) (p : MvPolynomial (Fin 5) K),
        eval x (aeval (g N) p) = eval (N.mulVec x) p := by
      intro N x p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p n h =>
        simp only [map_mul, aeval_X, eval_X, h]
        congr 1
        simp [g, Matrix.mulVec, dotProduct]
    let F := aeval (g M⁻¹) (hankelCubic K)
    have hh : (hankelCubic K).IsHomogeneous 3 := by
      unfold hankelCubic
      rw [Matrix.det_fin_three]
      have x := fun i : Fin 5 => isHomogeneous_X K i
      simp
      refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_) ?_ <;>
        exact ((x _).mul (x _)).mul (x _)
    have hFh : F.IsHomogeneous 3 := by
      have := hh.aeval (g M⁻¹) (n := 1) (fun i =>
        IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X _ _).C_mul _))
      exact this
    have hmem : F ∈ singSubmodule K 4 3 7 pts := by
      refine ⟨hFh, fun j i => ?_⟩
      show eval (pts j) (pderiv i (aeval (g M⁻¹) (hankelCubic K))) = 0
      rw [OMA_H_S.chain, map_sum]
      apply Finset.sum_eq_zero
      intro m _
      rw [map_mul, hev]
      have : M⁻¹.mulVec (pts j) = ![s j ^ 4, s j ^ 3 * t j, s j ^ 2 * t j ^ 2, s j * t j ^ 3, t j ^ 4] := by
        simp only [pts]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
      rw [this]
      have : eval ![s j ^ 4, s j ^ 3 * t j, s j ^ 2 * t j ^ 2, s j * t j ^ 3, t j ^ 4]
          (pderiv m (hankelCubic K)) = 0 := by
        unfold hankelCubic
        rw [Matrix.det_fin_three]
        fin_cases m <;> simp [pderiv_mul, pderiv_X, Pi.single_apply] <;> ring
      rw [this, zero_mul]
    have hF0 : F ≠ 0 := by
      intro h
      have := congrArg (eval (M.mulVec ![0,0,1,0,0])) h
      simp only [F, hev, map_zero] at this
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec] at this
      unfold hankelCubic at this
      rw [Matrix.det_fin_three] at this
      simp at this
    refine ⟨F, hmem, hF0, ?_⟩
    rw [h0]
    have := OMA_H_S.fd 4 3 7 pts
    have : 0 < Module.finrank K (singSubmodule K 4 3 7 pts) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨F, hmem⟩, fun h => hF0 (congrArg Subtype.val h)⟩
    exact_mod_cast this
