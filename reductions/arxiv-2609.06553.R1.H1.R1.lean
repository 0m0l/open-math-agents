import OMAReductions.R_arxiv_2609_06553_R1
import Mathlib.Tactic

open Matrix
open OMA.S_arxiv_2609_06553

namespace OMA.R_arxiv_2609_06553_R1_H1_R1

private lemma reindex_transpose (K : FaceMatrix) (hs : Kᵀ = K) (σ : Equiv.Perm (Fin 4)) :
    (fun i j => K (σ i) (σ j) : FaceMatrix)ᵀ = fun i j => K (σ i) (σ j) := by
  ext i j
  exact congrFun (congrFun hs (σ i)) (σ j)

private lemma reindex_normalGram (K : FaceMatrix) (σ : Equiv.Perm (Fin 4)) :
    normalGram (fun i j => K (σ i) (σ j)) = fun i j => normalGram K (σ i) (σ j) := by
  ext i j
  rfl

private lemma reindex_posSemidef (K : FaceMatrix) (hp : (normalGram K).PosSemidef)
    (σ : Equiv.Perm (Fin 4)) :
    (normalGram (fun i j => K (σ i) (σ j))).PosSemidef := by
  rw [reindex_normalGram]
  exact hp.submatrix σ

private lemma reindex_rank (K : FaceMatrix) (σ : Equiv.Perm (Fin 4)) :
    (normalGram (fun i j => K (σ i) (σ j))).rank = (normalGram K).rank := by
  rw [reindex_normalGram]
  exact Matrix.rank_submatrix (normalGram K) σ σ

private lemma reindex_mulVec (K : FaceMatrix) (S : Fin 4 → ℝ)
    (hker : (normalGram K).mulVec S = 0) (σ : Equiv.Perm (Fin 4)) :
    (normalGram (fun i j => K (σ i) (σ j))).mulVec (fun i => S (σ i)) = 0 := by
  ext i
  rw [reindex_normalGram]
  simp only [mulVec, dotProduct, Pi.zero_apply]
  have h := congrFun hker (σ i)
  simp only [mulVec, dotProduct, Pi.zero_apply] at h
  calc
    ∑ j : Fin 4, normalGram K (σ i) (σ j) * S (σ j) =
        ∑ j : Fin 4, normalGram K (σ i) j * S j :=
      Equiv.sum_comp σ (fun j => normalGram K (σ i) j * S j)
    _ = 0 := h

private lemma submatrix_mul_submatrix (A B : FaceMatrix) (σ : Equiv.Perm (Fin 4)) :
    A.submatrix σ σ * B.submatrix σ σ = (A * B).submatrix σ σ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp σ (fun k => A (σ i) k * B k (σ j))

private lemma submatrix_middle (d : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    ((4 : ℝ) • diagonal (fun i => d (σ i) ^ 2) -
      vecMulVec (fun i => d (σ i)) (fun i => d (σ i))) =
    ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d).submatrix σ σ := by
  ext i j
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, diagonal_apply,
    vecMulVec_apply, σ.injective.eq_iff]

private lemma reindex_regular (K : FaceMatrix) (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (σ : Equiv.Perm (Fin 4)) :
    normalGram (K.submatrix σ σ) =
      K.submatrix σ σ *
        ((4 : ℝ) • diagonal (fun i => (d (σ i)) ^ 2) -
          vecMulVec (fun i => d (σ i)) (fun i => d (σ i))) *
        K.submatrix σ σ := by
  calc
    normalGram (K.submatrix σ σ) = (normalGram K).submatrix σ σ := rfl
    _ = (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K).submatrix σ σ := by
        rw [hreg]
    _ = (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d)).submatrix σ σ *
          K.submatrix σ σ := (submatrix_mul_submatrix _ K σ).symm
    _ = K.submatrix σ σ *
          ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d).submatrix σ σ *
          K.submatrix σ σ := by rw [← submatrix_mul_submatrix K _ σ]
    _ = K.submatrix σ σ *
          ((4 : ℝ) • diagonal (fun i => (d (σ i)) ^ 2) -
            vecMulVec (fun i => d (σ i)) (fun i => d (σ i))) *
          K.submatrix σ σ := by rw [← submatrix_middle d σ]

private lemma perm_send_two (a b : Fin 4) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
  let τ₁ := Equiv.swap (0 : Fin 4) a
  let b' := τ₁.symm b
  have hb'0 : b' ≠ 0 := by
    intro h0
    apply hab
    calc
      a = τ₁ 0 := (Equiv.swap_apply_left 0 a).symm
      _ = τ₁ b' := by rw [h0]
      _ = b := τ₁.apply_symm_apply b
  refine ⟨τ₁ * Equiv.swap (1 : Fin 4) b', ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne zero_ne_one hb'0.symm, τ₁]
  · simp [Equiv.Perm.mul_apply, τ₁, b']

private lemma perm_send_three (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  obtain ⟨σ₁, h0, h1⟩ := perm_send_two a b hab
  let c' := σ₁.symm c
  have hc'0 : c' ≠ 0 := by
    intro h
    apply hac
    calc
      a = σ₁ 0 := h0.symm
      _ = σ₁ c' := by rw [h]
      _ = c := σ₁.apply_symm_apply c
  have hc'1 : c' ≠ 1 := by
    intro h
    apply hbc
    calc
      b = σ₁ 1 := h1.symm
      _ = σ₁ c' := by rw [h]
      _ = c := σ₁.apply_symm_apply c
  refine ⟨σ₁ * Equiv.swap (2 : Fin 4) c', ?_, ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) hc'0.symm, h0]
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) hc'1.symm, h1]
  · simp [Equiv.Perm.mul_apply, c']

private lemma canon_perm (K : FaceMatrix) (hs : Kᵀ = K) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ i j : Fin 4, i ≠ j → K (σ i) (σ j) ≤ K (σ 0) (σ 1)) ∧
      K (σ 0) (σ 3) ≤ K (σ 0) (σ 2) ∧
      K (σ 1) (σ 2) ≤ K (σ 0) (σ 2) ∧
      K (σ 1) (σ 3) ≤ K (σ 0) (σ 2) := by
  have hsym : ∀ a b : Fin 4, K a b = K b a := fun a b => congrFun (congrFun hs b) a
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)
  have hSne : S.Nonempty := ⟨((0 : Fin 4), (1 : Fin 4)), by simp [S]⟩
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image S (fun p => K p.1 p.2) hSne
  have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpS).2
  obtain ⟨σ₁, h0, h1⟩ := perm_send_two p.1 p.2 hpne
  let K₁ : Fin 4 → Fin 4 → ℝ := fun i j => K (σ₁ i) (σ₁ j)
  have hK₁_sym : ∀ i j, K₁ i j = K₁ j i := fun i j => hsym (σ₁ i) (σ₁ j)
  have hK₁_max : ∀ i j, i ≠ j → K₁ i j ≤ K₁ 0 1 := by
    intro i j hij
    have hmem : (σ₁ i, σ₁ j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ₁.injective.ne hij⟩
    simpa [K₁, h0, h1] using hpmax (σ₁ i, σ₁ j) hmem
  let T : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3), (1, 2), (1, 3)}
  have hTne : T.Nonempty := ⟨(0, 2), by simp [T]⟩
  obtain ⟨q, hqT, hqmax⟩ := Finset.exists_max_image T (fun r => K₁ r.1 r.2) hTne
  have hq02 : K₁ 0 2 ≤ K₁ q.1 q.2 := hqmax (0, 2) (by simp [T])
  have hq03 : K₁ 0 3 ≤ K₁ q.1 q.2 := hqmax (0, 3) (by simp [T])
  have hq12 : K₁ 1 2 ≤ K₁ q.1 q.2 := hqmax (1, 2) (by simp [T])
  have hq13 : K₁ 1 3 ≤ K₁ q.1 q.2 := hqmax (1, 3) (by simp [T])
  have hq_cases : q = (0, 2) ∨ q = (0, 3) ∨ q = (1, 2) ∨ q = (1, 3) := by
    simpa [T] using hqT
  rcases hq_cases with hq | hq | hq | hq
  · refine ⟨σ₁, hK₁_max, ?_, ?_, ?_⟩
    · simpa [K₁, hq] using hq03
    · simpa [K₁, hq] using hq12
    · simpa [K₁, hq] using hq13
  · let τ := Equiv.swap (2 : Fin 4) 3
    have ht0 : τ 0 = 0 := by decide
    have ht1 : τ 1 = 1 := by decide
    have ht2 : τ 2 = 3 := by decide
    have ht3 : τ 3 = 2 := by decide
    refine ⟨σ₁ * τ, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      simpa only [Equiv.Perm.mul_apply, ht0, ht1] using hK₁_max (τ i) (τ j) (τ.injective.ne hij)
    · simpa only [Equiv.Perm.mul_apply, ht0, ht2, ht3, K₁, hq] using hq02
    · simpa only [Equiv.Perm.mul_apply, ht0, ht1, ht2, K₁, hq] using hq13
    · simpa only [Equiv.Perm.mul_apply, ht0, ht1, ht2, ht3, K₁, hq] using hq12
  · let τ := Equiv.swap (0 : Fin 4) 1
    have ht0 : τ 0 = 1 := by decide
    have ht1 : τ 1 = 0 := by decide
    have ht2 : τ 2 = 2 := by decide
    have ht3 : τ 3 = 3 := by decide
    refine ⟨σ₁ * τ, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hperm := hK₁_max (τ i) (τ j) (τ.injective.ne hij)
      simpa only [Equiv.Perm.mul_apply, ht0, ht1, K₁, hK₁_sym 1 0] using hperm
    · simpa only [Equiv.Perm.mul_apply, ht0, ht2, ht3, K₁, hq] using hq13
    · simpa only [Equiv.Perm.mul_apply, ht0, ht1, ht2, K₁, hq] using hq02
    · simpa only [Equiv.Perm.mul_apply, ht0, ht1, ht2, ht3, K₁, hq] using hq03
  · let τ := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3
    have ht0 : τ 0 = 1 := by decide
    have ht1 : τ 1 = 0 := by decide
    have ht2 : τ 2 = 3 := by decide
    have ht3 : τ 3 = 2 := by decide
    refine ⟨σ₁ * τ, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hperm := hK₁_max (τ i) (τ j) (τ.injective.ne hij)
      simpa only [Equiv.Perm.mul_apply, ht0, ht1, K₁, hK₁_sym 1 0] using hperm
    · simpa only [Equiv.Perm.mul_apply, ht0, ht2, ht3, K₁, hq] using hq12
    · simpa only [Equiv.Perm.mul_apply, ht0, ht1, ht2, ht3, K₁, hq] using hq03
    · simpa only [Equiv.Perm.mul_apply, ht0, ht1, ht2, ht3, K₁, hq] using hq02

private lemma univ_edge_bound_01 (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K) :
    2 * (d 0 + d 1) ^ 2 ≤ K 0 1 + 2 := by
  let v : Fin 4 → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
  have hsym : ∀ a b : Fin 4, K a b = K b a := fun a b => congrFun (congrFun hs b) a
  have hk10 : K 1 0 = K 0 1 := hsym 1 0
  have h10 : (normalGram K) 1 0 = (normalGram K) 0 1 := by simp [normalGram, hk10]
  have hdiag0 : (normalGram K) 0 0 = 1 := by norm_num [normalGram, hd 0]
  have hdiag1 : (normalGram K) 1 1 = 1 := by norm_num [normalGram, hd 1]
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = -1 := by simp [v]
  have hv2 : v 2 = 0 := by simp [v]
  have hv3 : v 3 = 0 := by simp [v]
  have hL : v ⬝ᵥ (normalGram K).mulVec v = (K 0 1 - 1) ^ 2 * (K 0 1 + 2) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    rw [hdiag0, hdiag1, h10]
    have h01 : (normalGram K) 0 1 = (3 * K 0 1 - K 0 1 ^ 3) / 2 := rfl
    rw [h01]
    ring
  have hR : v ⬝ᵥ (normalGram K).mulVec v =
      4 * ∑ r : Fin 4, (d r * (K.mulVec v) r) ^ 2 - (∑ r : Fin 4, d r * (K.mulVec v) r) ^ 2 := by
    rw [hreg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hKv : v ᵥ* K = K.mulVec v := by
      ext r
      simp only [vecMul, mulVec, dotProduct, Fin.sum_univ_four]
      have hrs : ∀ s, K s r = K r s := fun s => hsym s r
      simp only [hrs]
      ring
    rw [hKv]
    simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mulVec_diagonal, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Fin.sum_univ_four]
    ring
  let x := fun r : Fin 4 => d r * (K.mulVec v) r
  have hkv0 : (K.mulVec v) 0 = 1 - K 0 1 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hd 0]
    ring
  have hkv1 : (K.mulVec v) 1 = K 0 1 - 1 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hd 1, hk10]
    ring
  have hx01 : x 0 - x 1 = -(K 0 1 - 1) * (d 0 + d 1) := by
    simp only [x, hkv0, hkv1]
    ring
  have hsos :
      4 * ∑ r : Fin 4, x r ^ 2 - (∑ r : Fin 4, x r) ^ 2 =
        2 * (x 0 - x 1) ^ 2 + 2 * (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 := by
    simp only [Fin.sum_univ_four]
    ring
  have hineq : (K 0 1 - 1) ^ 2 * (2 * (d 0 + d 1) ^ 2) ≤ (K 0 1 - 1) ^ 2 * (K 0 1 + 2) := by
    rw [← hL, hR]
    change (K 0 1 - 1) ^ 2 * (2 * (d 0 + d 1) ^ 2) ≤
      4 * ∑ r : Fin 4, x r ^ 2 - (∑ r : Fin 4, x r) ^ 2
    rw [hsos]
    have hsq1 : (K 0 1 - 1) ^ 2 * (2 * (d 0 + d 1) ^ 2) = 2 * (x 0 - x 1) ^ 2 := by
      rw [hx01]; ring
    linarith [sq_nonneg (x 2 - x 3), sq_nonneg (x 0 + x 1 - x 2 - x 3)]
  have hkpos : 0 < (K 0 1 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (ho 0 1 (by decide)).1)
  exact le_of_mul_le_mul_left hineq hkpos

private lemma univ_edge_bound (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K) :
    ∀ i j : Fin 4, i ≠ j → 2 * (d i + d j) ^ 2 ≤ K i j + 2 := by
  intro i j hij
  obtain ⟨σ, h0, h1⟩ := perm_send_two i j hij
  have h := univ_edge_bound_01 (fun a b => K (σ a) (σ b))
    (reindex_transpose K hs σ) (fun a => hd (σ a))
    (fun a b hab => ho (σ a) (σ b) (σ.injective.ne hab))
    (fun a => d (σ a)) (reindex_regular K d hreg σ)
  simpa only [h0, h1] using h

private lemma trace_Q_eq_four (K : FaceMatrix) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K) :
    4 * (∑ r : Fin 4, (∑ t : Fin 4, K r t ^ 2) * d r ^ 2) -
      ∑ r : Fin 4, ∑ s : Fin 4, (∑ t : Fin 4, K r t * K t s) * d r * d s = 4 := by
  have hsym : ∀ a b : Fin 4, K a b = K b a := fun a b => congrFun (congrFun hs b) a
  have hdiag : ∀ t : Fin 4, (normalGram K) t t = 1 := fun t => by norm_num [normalGram, hd t]
  have hsum : ∑ t : Fin 4, (normalGram K) t t = 4 := by
    simp only [hdiag, Fin.sum_univ_four]
    norm_num
  have hterm : ∀ t : Fin 4,
      (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K) t t =
        ∑ r : Fin 4, 4 * K r t ^ 2 * d r ^ 2 -
          ∑ r : Fin 4, ∑ s : Fin 4, K r t * K t s * d r * d s := by
    intro t
    have hmid :
        ∑ k : Fin 4, (∑ r : Fin 4, K t r *
            ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) r k) * K k t =
          (∑ r : Fin 4, K t r * (4 * d r ^ 2) * K r t) -
            ∑ r : Fin 4, ∑ s : Fin 4, K t r * (d r * d s) * K s t := by
      have hsplit : ∀ k : Fin 4,
          (∑ r : Fin 4, K t r *
              ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) r k) * K k t =
            (∑ r : Fin 4, K t r * (if r = k then 4 * d r ^ 2 else 0) * K k t) -
              (∑ r : Fin 4, K t r * (d r * d k) * K k t) := by
        intro k
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply, vecMulVec_apply]
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · calc
          ∑ k : Fin 4, ∑ r : Fin 4, K t r * (if r = k then 4 * d r ^ 2 else 0) * K k t
            = ∑ r : Fin 4, ∑ k : Fin 4, K t r * (if r = k then 4 * d r ^ 2 else 0) * K k t :=
                Finset.sum_comm
          _ = ∑ r : Fin 4, K t r * (4 * d r ^ 2) * K r t := by
                refine Finset.sum_congr rfl fun r _ => ?_
                simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
                  Finset.mem_univ, ↓reduceIte]
      · exact Finset.sum_comm
    have hKt : (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K) t t =
        ∑ k : Fin 4, (∑ r : Fin 4, K t r *
          ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) r k) * K k t := by
      simp only [Matrix.mul_apply]
    rw [hKt, hmid]
    have ht1 : ∀ r : Fin 4, K t r * (4 * d r ^ 2) * K r t = 4 * K r t ^ 2 * d r ^ 2 := by
      intro r
      rw [hsym t r]
      ring
    have ht2 : ∀ r s : Fin 4, K t r * (d r * d s) * K s t = K r t * K t s * d r * d s := by
      intro r s
      rw [hsym t r, hsym s t]
      ring
    simp only [ht1, ht2]
  calc
    4 * (∑ r : Fin 4, (∑ t : Fin 4, K r t ^ 2) * d r ^ 2) -
        ∑ r : Fin 4, ∑ s : Fin 4, (∑ t : Fin 4, K r t * K t s) * d r * d s
      = ∑ t : Fin 4, (∑ r : Fin 4, 4 * K r t ^ 2 * d r ^ 2 -
          ∑ r : Fin 4, ∑ s : Fin 4, K r t * K t s * d r * d s) := by
          simp only [Fin.sum_univ_four]
          ring
    _ = ∑ t : Fin 4, (normalGram K) t t := by
          refine Finset.sum_congr rfl ?_
          intro t _
          rw [← hterm t, ← hreg]
    _ = 4 := hsum

private lemma row_pos_bound (K : FaceMatrix) (hd : ∀ i, K i i = 1)
    (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0) :
    ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ (989 : ℝ) / 571 < K i j := by
  intro i
  by_contra hno
  push Not at hno
  have hpos : ∀ j : Fin 4, 0 < (normalGram K) i j := by
    intro j
    by_cases hji : j = i
    · subst j
      norm_num [normalGram, hd i]
    · have h1 : 1 < K i j := (ho i j (Ne.symm hji)).1
      have h2 : K i j ≤ (989 : ℝ) / 571 := hno j hji
      have hcub : 0 < 3 * K i j - K i j ^ 3 := by
        have hsq : K i j ^ 2 < 3 := by nlinarith
        have : 3 * K i j - K i j ^ 3 = K i j * (3 - K i j ^ 2) := by ring
        rw [this]
        exact mul_pos (zero_lt_one.trans h1) (sub_pos.mpr hsq)
      change 0 < (3 * K i j - K i j ^ 3) / 2
      linarith
  have hsum_pos : 0 < (normalGram K).mulVec S i := by
    unfold mulVec dotProduct
    exact Finset.sum_pos (fun j _ => mul_pos (hpos j) (hS j)) Finset.univ_nonempty
  have hzero := congrFun hker i
  simp only [Pi.zero_apply] at hzero
  linarith

private lemma phi_cs_alg (k01 k02 k12 : ℝ)
    (hk01 : 1 < k01 ∧ k01 < 2) (hk02 : 1 < k02 ∧ k02 < 2) (hk12 : 1 < k12 ∧ k12 < 2)
    (hminor : let a := (3 * k01 - k01 ^ 3) / 2
      let b := (3 * k02 - k02 ^ 3) / 2
      let c := (3 * k12 - k12 ^ 3) / 2
      0 ≤ 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) :
    let m := min k02 k12
    (3 * m ^ 2 - 3) ^ 2 * (k02 - k12) ^ 2 ≤
      18 * ((2 - k02) + (2 - k12)) * (k01 + 2) * (k01 - 1) ^ 2 := by
  let a := (3 * k01 - k01 ^ 3) / 2
  let b := (3 * k02 - k02 ^ 3) / 2
  let c := (3 * k12 - k12 ^ 3) / 2
  have hbound : ∀ x : ℝ, 1 < x → x < 2 →
      1 - (3 * x - x ^ 3) / 2 = (x - 1) ^ 2 * (x + 2) / 2 ∧
      1 + (3 * x - x ^ 3) / 2 = (2 - x) * (x + 1) ^ 2 / 2 ∧
      0 < 1 - (3 * x - x ^ 3) / 2 ∧
      0 < 1 + (3 * x - x ^ 3) / 2 := by
    intro x hx1 hx2
    refine ⟨by ring, by ring, ?_, ?_⟩
    · have h1 : 0 < (x - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx1)
      have h2 : 0 < x + 2 := by linarith
      nlinarith
    · have h1 : 0 < 2 - x := sub_pos.mpr hx2
      have h2 : 0 < (x + 1) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
  obtain ⟨ha_sub, _, ha_sub_pos, ha_add_pos⟩ := hbound k01 hk01.1 hk01.2
  obtain ⟨hb_sub, hb_add, hb_sub_pos, hb_add_pos⟩ := hbound k02 hk02.1 hk02.2
  obtain ⟨hc_sub, hc_add, hc_sub_pos, hc_add_pos⟩ := hbound k12 hk12.1 hk12.2
  have ha1 : 0 < 1 - a := ha_sub_pos
  have ha2 : 0 < 1 + a := ha_add_pos
  have hb1 : 0 < 1 - b := hb_sub_pos
  have hb2 : 0 < 1 + b := hb_add_pos
  have hc1 : 0 < 1 - c := hc_sub_pos
  have hc2 : 0 < 1 + c := hc_add_pos
  have hid :
      (1 - a ^ 2) * (4 - (b + c) ^ 2) - 2 * (1 + a) * (b - c) ^ 2 =
        4 * (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) + (1 - a) ^ 2 * (b + c) ^ 2 := by
    ring
  have hbc1 : 2 * (b - c) ^ 2 ≤ (1 - a) * (4 - (b + c) ^ 2) := by
    have hnonneg : 0 ≤ (1 + a) * ((1 - a) * (4 - (b + c) ^ 2) - 2 * (b - c) ^ 2) := by
      have : (1 + a) * ((1 - a) * (4 - (b + c) ^ 2) - 2 * (b - c) ^ 2) =
          (1 - a ^ 2) * (4 - (b + c) ^ 2) - 2 * (1 + a) * (b - c) ^ 2 := by ring
      rw [this, hid]
      exact add_nonneg (mul_nonneg (by norm_num) hminor) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hdiff : 0 ≤ (1 - a) * (4 - (b + c) ^ 2) - 2 * (b - c) ^ 2 :=
      nonneg_of_mul_nonneg_right hnonneg ha2
    linarith only [hdiff]
  have h2m_le : 2 - b - c ≤ 4 := by linarith only [hb2, hc2]
  have h2p_le : 2 + b + c ≤ (9 / 2) * ((2 - k02) + (2 - k12)) := by
    have hb9 : (k02 + 1) ^ 2 ≤ 9 := by nlinarith only [hk02.1, hk02.2]
    have hc9 : (k12 + 1) ^ 2 ≤ 9 := by nlinarith only [hk12.1, hk12.2]
    have hb_up : 1 + b ≤ (9 / 2) * (2 - k02) := by
      have hmul : (2 - k02) * (k02 + 1) ^ 2 ≤ (2 - k02) * 9 :=
        mul_le_mul_of_nonneg_left hb9 (by linarith only [hk02.2])
      change 1 + (3 * k02 - k02 ^ 3) / 2 ≤ (9 / 2) * (2 - k02)
      rw [hb_add]; linarith only [hmul]
    have hc_up : 1 + c ≤ (9 / 2) * (2 - k12) := by
      have hmul : (2 - k12) * (k12 + 1) ^ 2 ≤ (2 - k12) * 9 :=
        mul_le_mul_of_nonneg_left hc9 (by linarith only [hk12.2])
      change 1 + (3 * k12 - k12 ^ 3) / 2 ≤ (9 / 2) * (2 - k12)
      rw [hc_add]; linarith only [hmul]
    linarith only [hb_up, hc_up]
  have hprod_le : (2 + b + c) * (2 - b - c) ≤ 18 * ((2 - k02) + (2 - k12)) := by
    have h2p_nn : 0 ≤ 2 + b + c := by linarith only [hb2, hc2]
    have h2m_nn : 0 ≤ 2 - b - c := by linarith only [hb1, hc1]
    calc
      (2 + b + c) * (2 - b - c) ≤ (2 + b + c) * 4 := mul_le_mul_of_nonneg_left h2m_le h2p_nn
      _ ≤ ((9 / 2) * ((2 - k02) + (2 - k12))) * 4 := by linarith only [h2p_le]
      _ = 18 * ((2 - k02) + (2 - k12)) := by ring
  have hm_ge1 : 1 < min k02 k12 := lt_min hk02.1 hk12.1
  have hm0 : min k02 k12 ≤ k02 := min_le_left _ _
  have hm1 : min k02 k12 ≤ k12 := min_le_right _ _
  have hfac : b - c = -(k02 - k12) * (k02 ^ 2 + k02 * k12 + k12 ^ 2 - 3) / 2 := by
    change (3 * k02 - k02 ^ 3) / 2 - (3 * k12 - k12 ^ 3) / 2 =
      -(k02 - k12) * (k02 ^ 2 + k02 * k12 + k12 ^ 2 - 3) / 2
    ring
  have hpoly_ge : 3 * (min k02 k12) ^ 2 - 3 ≤ k02 ^ 2 + k02 * k12 + k12 ^ 2 - 3 := by
    have hm_nn : 0 ≤ min k02 k12 := by linarith only [hm_ge1]
    nlinarith only [hm0, hm1, hm_nn]
  have hpoly_pos : 0 < 3 * (min k02 k12) ^ 2 - 3 := by nlinarith only [hm_ge1]
  have hsq_lb : (3 * (min k02 k12) ^ 2 - 3) ^ 2 * (k02 - k12) ^ 2 ≤ 4 * (b - c) ^ 2 := by
    rw [hfac]
    have : 4 * (-(k02 - k12) * (k02 ^ 2 + k02 * k12 + k12 ^ 2 - 3) / 2) ^ 2 =
        (k02 ^ 2 + k02 * k12 + k12 ^ 2 - 3) ^ 2 * (k02 - k12) ^ 2 := by ring
    rw [this]
    have hpow : (3 * (min k02 k12) ^ 2 - 3) ^ 2 ≤ (k02 ^ 2 + k02 * k12 + k12 ^ 2 - 3) ^ 2 := by
      nlinarith only [hpoly_ge, hpoly_pos]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have h4bc : 4 - (b + c) ^ 2 = (2 + b + c) * (2 - b - c) := by ring
  have hstep : 2 * (1 - a) * (4 - (b + c) ^ 2) ≤
      18 * ((2 - k02) + (2 - k12)) * (k01 + 2) * (k01 - 1) ^ 2 := by
    rw [h4bc]
    have hmul : 2 * (1 - a) * ((2 + b + c) * (2 - b - c)) ≤
        2 * (1 - a) * (18 * ((2 - k02) + (2 - k12))) :=
      mul_le_mul_of_nonneg_left hprod_le (by linarith only [ha1])
    have heq : 2 * (1 - a) * (18 * ((2 - k02) + (2 - k12))) =
        18 * ((2 - k02) + (2 - k12)) * (k01 + 2) * (k01 - 1) ^ 2 := by
      have : 1 - a = (k01 - 1) ^ 2 * (k01 + 2) / 2 := ha_sub
      rw [this]; ring
    linarith only [hmul, heq]
  linarith only [hsq_lb, hbc1, hstep]

private lemma edge_cs_bound_012 (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) :
    let m := min (K 0 2) (K 1 2)
    (3 * m ^ 2 - 3) ^ 2 * (K 0 2 - K 1 2) ^ 2 ≤
      18 * ((2 - K 0 2) + (2 - K 1 2)) * (K 0 1 + 2) * (K 0 1 - 1) ^ 2 := by
  have hsym : ∀ a b : Fin 4, K a b = K b a := fun a b => congrFun (congrFun hs b) a
  let H := normalGram K
  let a := (3 * K 0 1 - K 0 1 ^ 3) / 2
  let b := (3 * K 0 2 - K 0 2 ^ 3) / 2
  let c := (3 * K 1 2 - K 1 2 ^ 3) / 2
  have h01 : H 0 1 = a := rfl
  have h02 : H 0 2 = b := rfl
  have h12 : H 1 2 = c := rfl
  have h10 : H 1 0 = a := by change (3 * K 1 0 - K 1 0 ^ 3) / 2 = a; rw [hsym 1 0]
  have h20 : H 2 0 = b := by change (3 * K 2 0 - K 2 0 ^ 3) / 2 = b; rw [hsym 2 0]
  have h21 : H 2 1 = c := by change (3 * K 2 1 - K 2 1 ^ 3) / 2 = c; rw [hsym 2 1]
  have hd0 : H 0 0 = 1 := by norm_num [H, normalGram, hd 0]
  have hd1 : H 1 1 = 1 := by norm_num [H, normalGram, hd 1]
  have hd2 : H 2 2 = 1 := by norm_num [H, normalGram, hd 2]
  have hk01 := ho 0 1 (by decide)
  have h1a2 : 0 < 1 - a ^ 2 := by
    have h1 : 1 - a = (K 0 1 - 1) ^ 2 * (K 0 1 + 2) / 2 := by simp [a]; ring
    have h2 : 1 + a = (2 - K 0 1) * (K 0 1 + 1) ^ 2 / 2 := by simp [a]; ring
    have hp1 : 0 < 1 - a := by rw [h1]; nlinarith [hk01.1, hk01.2]
    have hp2 : 0 < 1 + a := by rw [h2]; nlinarith [hk01.1, hk01.2]
    nlinarith
  let v : Fin 4 → ℝ := fun i =>
    if i = 0 then b - a * c else if i = 1 then c - a * b else if i = 2 then -(1 - a ^ 2) else 0
  have hv0 : v 0 = b - a * c := rfl
  have hv1 : v 1 = c - a * b := by simp [v]
  have hv2 : v 2 = -(1 - a ^ 2) := by simp [v]
  have hv3 : v 3 = 0 := by simp [v]
  have hv_nonneg : 0 ≤ v ⬝ᵥ H.mulVec v := hp.dotProduct_mulVec_nonneg v
  have hv_eq : v ⬝ᵥ H.mulVec v = (1 - a ^ 2) * (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_four, hv0, hv1, hv2, hv3,
      hd0, hd1, hd2, h01, h02, h12, h10, h20, h21]
    ring
  have hminor : 0 ≤ 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := by
    rw [hv_eq] at hv_nonneg
    exact nonneg_of_mul_nonneg_right hv_nonneg h1a2
  exact phi_cs_alg (K 0 1) (K 0 2) (K 1 2) hk01 (ho 0 2 (by decide)) (ho 1 2 (by decide)) hminor

private lemma edge_cs_bound (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let m := min (K i k) (K j k)
    (3 * m ^ 2 - 3) ^ 2 * (K i k - K j k) ^ 2 ≤
      18 * ((2 - K i k) + (2 - K j k)) * (K i j + 2) * (K i j - 1) ^ 2 := by
  obtain ⟨σ, h0, h1, h2⟩ := perm_send_three i j k hij hik hjk
  have h := edge_cs_bound_012 (fun a b => K (σ a) (σ b))
    (reindex_transpose K hs σ) (fun a => hd (σ a))
    (fun a b hab => ho (σ a) (σ b) (σ.injective.ne hab))
    (reindex_posSemidef K hp σ)
  simpa only [h0, h1, h2] using h

private lemma edge_d_cs_bound_01 (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (C : ℝ)
    (hc2 : (K 0 2 - K 1 2) ^ 2 ≤ C * (K 0 1 - 1) ^ 2)
    (hc3 : (K 0 3 - K 1 3) ^ 2 ≤ C * (K 0 1 - 1) ^ 2) :
    K 0 1 + 2 ≤ 4 * (d 0 ^ 2 + d 1 ^ 2 + C * (d 2 ^ 2 + d 3 ^ 2)) := by
  let v : Fin 4 → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
  have hsym : ∀ a b : Fin 4, K a b = K b a := fun a b => congrFun (congrFun hs b) a
  have hk10 : K 1 0 = K 0 1 := hsym 1 0
  have h10 : (normalGram K) 1 0 = (normalGram K) 0 1 := by simp [normalGram, hk10]
  have hdiag0 : (normalGram K) 0 0 = 1 := by norm_num [normalGram, hd 0]
  have hdiag1 : (normalGram K) 1 1 = 1 := by norm_num [normalGram, hd 1]
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = -1 := by simp [v]
  have hv2 : v 2 = 0 := by simp [v]
  have hv3 : v 3 = 0 := by simp [v]
  have hL : v ⬝ᵥ (normalGram K).mulVec v = (K 0 1 - 1) ^ 2 * (K 0 1 + 2) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    rw [hdiag0, hdiag1, h10]
    have h01 : (normalGram K) 0 1 = (3 * K 0 1 - K 0 1 ^ 3) / 2 := rfl
    rw [h01]
    ring
  have hR : v ⬝ᵥ (normalGram K).mulVec v =
      4 * ∑ r : Fin 4, (d r * (K.mulVec v) r) ^ 2 - (∑ r : Fin 4, d r * (K.mulVec v) r) ^ 2 := by
    rw [hreg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hKv : v ᵥ* K = K.mulVec v := by
      ext r
      simp only [vecMul, mulVec, dotProduct, Fin.sum_univ_four]
      have hrs : ∀ s, K s r = K r s := fun s => hsym s r
      simp only [hrs]
      ring
    rw [hKv]
    simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mulVec_diagonal, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Fin.sum_univ_four]
    ring
  have hkv0 : (K.mulVec v) 0 ^ 2 = (K 0 1 - 1) ^ 2 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hd 0]; ring
  have hkv1 : (K.mulVec v) 1 ^ 2 = (K 0 1 - 1) ^ 2 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hd 1, hk10]; ring
  have hkv2 : (K.mulVec v) 2 ^ 2 = (K 0 2 - K 1 2) ^ 2 := by
    have hk20 : K 2 0 = K 0 2 := hsym 2 0
    have hk21 : K 2 1 = K 1 2 := hsym 2 1
    simp only [mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hk20, hk21]; ring
  have hkv3 : (K.mulVec v) 3 ^ 2 = (K 0 3 - K 1 3) ^ 2 := by
    have hk30 : K 3 0 = K 0 3 := hsym 3 0
    have hk31 : K 3 1 = K 1 3 := hsym 3 1
    simp only [mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hk30, hk31]; ring
  have hle : (K 0 1 - 1) ^ 2 * (K 0 1 + 2) ≤
      (K 0 1 - 1) ^ 2 * (4 * (d 0 ^ 2 + d 1 ^ 2 + C * (d 2 ^ 2 + d 3 ^ 2))) := by
    rw [← hL, hR]
    have h4 : 4 * ∑ r : Fin 4, (d r * (K.mulVec v) r) ^ 2 =
        4 * (d 0 ^ 2 * (K 0 1 - 1) ^ 2 + d 1 ^ 2 * (K 0 1 - 1) ^ 2 +
          d 2 ^ 2 * (K 0 2 - K 1 2) ^ 2 + d 3 ^ 2 * (K 0 3 - K 1 3) ^ 2) := by
      simp only [Fin.sum_univ_four, mul_pow, hkv0, hkv1, hkv2, hkv3]
    have hsub :
        4 * ∑ r : Fin 4, (d r * (K.mulVec v) r) ^ 2 - (∑ r : Fin 4, d r * (K.mulVec v) r) ^ 2 ≤
        4 * ∑ r : Fin 4, (d r * (K.mulVec v) r) ^ 2 := sub_le_self _ (sq_nonneg _)
    have hc2d : d 2 ^ 2 * (K 0 2 - K 1 2) ^ 2 ≤ d 2 ^ 2 * (C * (K 0 1 - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
    have hc3d : d 3 ^ 2 * (K 0 3 - K 1 3) ^ 2 ≤ d 3 ^ 2 * (C * (K 0 1 - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hc3 (sq_nonneg _)
    linarith
  have hkpos : 0 < (K 0 1 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (ho 0 1 (by decide)).1)
  exact le_of_mul_le_mul_left hle hkpos

private lemma edge_d_cs_bound (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (i j p q : Fin 4) (hij : i ≠ j) (hip : i ≠ p) (hjp : j ≠ p)
    (hiq : i ≠ q) (hjq : j ≠ q) (hpq : p ≠ q) (C : ℝ)
    (hcp : (K i p - K j p) ^ 2 ≤ C * (K i j - 1) ^ 2)
    (hcq : (K i q - K j q) ^ 2 ≤ C * (K i j - 1) ^ 2) :
    K i j + 2 ≤ 4 * (d i ^ 2 + d j ^ 2 + C * (d p ^ 2 + d q ^ 2)) := by
  obtain ⟨σ₁, h0, h1, h2⟩ := perm_send_three i j p hij hip hjp
  let q' := σ₁.symm q
  have hq'0 : q' ≠ 0 := fun h => hiq (calc
    i = σ₁ 0 := h0.symm
    _ = σ₁ q' := by rw [h]
    _ = q := σ₁.apply_symm_apply q)
  have hq'1 : q' ≠ 1 := fun h => hjq (calc
    j = σ₁ 1 := h1.symm
    _ = σ₁ q' := by rw [h]
    _ = q := σ₁.apply_symm_apply q)
  have hq'2 : q' ≠ 2 := fun h => hpq (calc
    p = σ₁ 2 := h2.symm
    _ = σ₁ q' := by rw [h]
    _ = q := σ₁.apply_symm_apply q)
  have hq'3 : q' = 3 := by
    apply Fin.ext
    have hlt := q'.isLt
    have h0v : q'.val ≠ 0 := fun h => hq'0 (Fin.ext h)
    have h1v : q'.val ≠ 1 := fun h => hq'1 (Fin.ext h)
    have h2v : q'.val ≠ 2 := fun h => hq'2 (Fin.ext h)
    omega
  have h3 : σ₁ 3 = q := calc
    σ₁ 3 = σ₁ q' := by rw [hq'3]
    _ = q := σ₁.apply_symm_apply q
  have h := edge_d_cs_bound_01 (fun a b => K (σ₁ a) (σ₁ b))
    (reindex_transpose K hs σ₁) (fun a => hd (σ₁ a))
    (fun a b hab => ho (σ₁ a) (σ₁ b) (σ₁.injective.ne hab))
    (fun a => d (σ₁ a)) (reindex_regular K d hreg σ₁) C
    (by simpa only [h0, h1, h2] using hcp) (by simpa only [h0, h1, h3] using hcq)
  simpa only [h0, h1, h2, h3] using h

private lemma corner_22_excl (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (h01 : (127 : ℝ) / 64 ≤ K 0 1) (h02 : (127 : ℝ) / 64 ≤ K 0 2)
    (h13 : (127 : ℝ) / 64 ≤ K 1 3) (h23 : (127 : ℝ) / 64 ≤ K 2 3)
    (h03 : K 0 3 ≤ (65 : ℝ) / 64) (h12 : K 1 2 ≤ (65 : ℝ) / 64) : False := by
  have hsym : ∀ a b : Fin 4, K a b = K b a := fun a b => congrFun (congrFun hs b) a
  have hk10 : K 1 0 = K 0 1 := hsym 1 0
  have hk20 : K 2 0 = K 0 2 := hsym 2 0
  have hk30 : K 3 0 = K 0 3 := hsym 3 0
  have hk21 : K 2 1 = K 1 2 := hsym 2 1
  have hk31 : K 3 1 = K 1 3 := hsym 3 1
  have hk32 : K 3 2 = K 2 3 := hsym 3 2
  have h01u : K 0 1 < 2 := (ho 0 1 (by decide)).2
  have h02u : K 0 2 < 2 := (ho 0 2 (by decide)).2
  have h13u : K 1 3 < 2 := (ho 1 3 (by decide)).2
  have h23u : K 2 3 < 2 := (ho 2 3 (by decide)).2
  have h03l : 1 < K 0 3 := (ho 0 3 (by decide)).1
  have h12l : 1 < K 1 2 := (ho 1 2 (by decide)).1
  have htr := trace_Q_eq_four K hs hd d hreg
  have pair_abs_bound : ∀ x y B c : ℝ, 0 ≤ B → -B ≤ c → c ≤ B →
      -B * (x ^ 2 + y ^ 2) ≤ c * (2 * x * y) := by
    intro x y B c _ hcm hcp
    have hp1 : 0 ≤ (B + c) * (x + y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hp2 : 0 ≤ (B - c) * (x - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hq00 : (30 : ℝ) - 1530 / 4096 ≤ 3 * ∑ t : Fin 4, K 0 t ^ 2 := by
    simp only [Fin.sum_univ_four, hd 0]; nlinarith only [h01, h02, h03l]
  have hq11 : (30 : ℝ) - 1530 / 4096 ≤ 3 * ∑ t : Fin 4, K 1 t ^ 2 := by
    simp only [Fin.sum_univ_four, hd 1, hk10]; nlinarith only [h01, h12l, h13]
  have hq22 : (30 : ℝ) - 1530 / 4096 ≤ 3 * ∑ t : Fin 4, K 2 t ^ 2 := by
    simp only [Fin.sum_univ_four, hd 2, hk20, hk21]; nlinarith only [h02, h12l, h23]
  have hq33 : (30 : ℝ) - 1530 / 4096 ≤ 3 * ∑ t : Fin 4, K 3 t ^ 2 := by
    simp only [Fin.sum_univ_four, hd 3, hk30, hk31, hk32]; nlinarith only [h03l, h13, h23]
  have hs01 : ∑ t : Fin 4, K 0 t * K t 1 = 2 * K 0 1 + K 0 2 * K 1 2 + K 0 3 * K 1 3 := by
    simp only [Fin.sum_univ_four, hd 0, hd 1, hk21, hk31]; ring
  have hs02 : ∑ t : Fin 4, K 0 t * K t 2 = 2 * K 0 2 + K 0 1 * K 1 2 + K 0 3 * K 2 3 := by
    simp only [Fin.sum_univ_four, hd 0, hd 2, hk32]; ring
  have hs13 : ∑ t : Fin 4, K 1 t * K t 3 = 2 * K 1 3 + K 0 1 * K 0 3 + K 1 2 * K 2 3 := by
    simp only [Fin.sum_univ_four, hd 1, hd 3, hk10]; ring
  have hs23 : ∑ t : Fin 4, K 2 t * K t 3 = 2 * K 2 3 + K 0 2 * K 0 3 + K 1 2 * K 1 3 := by
    simp only [Fin.sum_univ_four, hd 2, hd 3, hk20, hk21]; ring
  have hs03 : ∑ t : Fin 4, K 0 t * K t 3 = 2 * K 0 3 + K 0 1 * K 1 3 + K 0 2 * K 2 3 := by
    simp only [Fin.sum_univ_four, hd 0, hd 3]; ring
  have hs12 : ∑ t : Fin 4, K 1 t * K t 2 = 2 * K 1 2 + K 0 1 * K 0 2 + K 1 3 * K 2 3 := by
    simp only [Fin.sum_univ_four, hd 1, hd 2, hk10, hk32]; ring
  have hd01 : |(8 : ℝ) - ∑ t : Fin 4, K 0 t * K t 1| ≤ 256 / 4096 := by
    rw [hs01, abs_le]; constructor <;> nlinarith only [h01, h01u, h02, h02u, h12l, h12, h03l, h03, h13, h13u]
  have hd02 : |(8 : ℝ) - ∑ t : Fin 4, K 0 t * K t 2| ≤ 256 / 4096 := by
    rw [hs02, abs_le]; constructor <;> nlinarith only [h02, h02u, h01, h01u, h12l, h12, h03l, h03, h23, h23u]
  have hd13 : |(8 : ℝ) - ∑ t : Fin 4, K 1 t * K t 3| ≤ 256 / 4096 := by
    rw [hs13, abs_le]; constructor <;> nlinarith only [h13, h13u, h01, h01u, h03l, h03, h12l, h12, h23, h23u]
  have hd23 : |(8 : ℝ) - ∑ t : Fin 4, K 2 t * K t 3| ≤ 256 / 4096 := by
    rw [hs23, abs_le]; constructor <;> nlinarith only [h23, h23u, h02, h02u, h03l, h03, h12l, h12, h13, h13u]
  have hd03 : |(10 : ℝ) - ∑ t : Fin 4, K 0 t * K t 3| ≤ 510 / 4096 := by
    rw [hs03, abs_le]; constructor <;> nlinarith only [h03l, h03, h01, h01u, h13, h13u, h02, h02u, h23, h23u]
  have hd12 : |(10 : ℝ) - ∑ t : Fin 4, K 1 t * K t 2| ≤ 510 / 4096 := by
    rw [hs12, abs_le]; constructor <;> nlinarith only [h12l, h12, h01, h01u, h02, h02u, h13, h13u, h23, h23u]
  have htr_exp :
      (3 * ∑ t : Fin 4, K 0 t ^ 2) * d 0 ^ 2 + (3 * ∑ t : Fin 4, K 1 t ^ 2) * d 1 ^ 2 +
      (3 * ∑ t : Fin 4, K 2 t ^ 2) * d 2 ^ 2 + (3 * ∑ t : Fin 4, K 3 t ^ 2) * d 3 ^ 2 -
      (∑ t : Fin 4, K 0 t * K t 1) * (2 * d 0 * d 1) -
      (∑ t : Fin 4, K 0 t * K t 2) * (2 * d 0 * d 2) -
      (∑ t : Fin 4, K 0 t * K t 3) * (2 * d 0 * d 3) -
      (∑ t : Fin 4, K 1 t * K t 2) * (2 * d 1 * d 2) -
      (∑ t : Fin 4, K 1 t * K t 3) * (2 * d 1 * d 3) -
      (∑ t : Fin 4, K 2 t * K t 3) * (2 * d 2 * d 3) = 4 := by
    rw [← htr]
    simp only [Fin.sum_univ_four, hk10, hk20, hk30, hk21, hk31, hk32]
    ring
  have hpb01 := pair_abs_bound (d 0) (d 1) (256 / 4096) (8 - ∑ t : Fin 4, K 0 t * K t 1)
    (by norm_num) (abs_le.mp hd01).1 (abs_le.mp hd01).2
  have hpb02 := pair_abs_bound (d 0) (d 2) (256 / 4096) (8 - ∑ t : Fin 4, K 0 t * K t 2)
    (by norm_num) (abs_le.mp hd02).1 (abs_le.mp hd02).2
  have hpb13 := pair_abs_bound (d 1) (d 3) (256 / 4096) (8 - ∑ t : Fin 4, K 1 t * K t 3)
    (by norm_num) (abs_le.mp hd13).1 (abs_le.mp hd13).2
  have hpb23 := pair_abs_bound (d 2) (d 3) (256 / 4096) (8 - ∑ t : Fin 4, K 2 t * K t 3)
    (by norm_num) (abs_le.mp hd23).1 (abs_le.mp hd23).2
  have hpb03 := pair_abs_bound (d 0) (d 3) (510 / 4096) (10 - ∑ t : Fin 4, K 0 t * K t 3)
    (by norm_num) (abs_le.mp hd03).1 (abs_le.mp hd03).2
  have hpb12 := pair_abs_bound (d 1) (d 2) (510 / 4096) (10 - ∑ t : Fin 4, K 1 t * K t 2)
    (by norm_num) (abs_le.mp hd12).1 (abs_le.mp hd12).2
  have hsos22 :
      30 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) -
        8 * (2 * d 0 * d 1) - 8 * (2 * d 0 * d 2) - 10 * (2 * d 0 * d 3) -
        10 * (2 * d 1 * d 2) - 8 * (2 * d 1 * d 3) - 8 * (2 * d 2 * d 3) =
      4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) +
        8 * (d 0 - d 1 - d 2 + d 3) ^ 2 +
        9 * (d 0 + d 1 - d 2 - d 3) ^ 2 +
        9 * (d 0 - d 1 + d 2 - d 3) ^ 2 := by ring
  have hnorm_ub : ((13832 : ℝ) / 4096) * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) ≤ 4 := by
    have hq0d : (30 - 1530 / 4096) * d 0 ^ 2 ≤ (3 * ∑ t : Fin 4, K 0 t ^ 2) * d 0 ^ 2 :=
      mul_le_mul_of_nonneg_right hq00 (sq_nonneg _)
    have hq1d : (30 - 1530 / 4096) * d 1 ^ 2 ≤ (3 * ∑ t : Fin 4, K 1 t ^ 2) * d 1 ^ 2 :=
      mul_le_mul_of_nonneg_right hq11 (sq_nonneg _)
    have hq2d : (30 - 1530 / 4096) * d 2 ^ 2 ≤ (3 * ∑ t : Fin 4, K 2 t ^ 2) * d 2 ^ 2 :=
      mul_le_mul_of_nonneg_right hq22 (sq_nonneg _)
    have hq3d : (30 - 1530 / 4096) * d 3 ^ 2 ≤ (3 * ∑ t : Fin 4, K 3 t ^ 2) * d 3 ^ 2 :=
      mul_le_mul_of_nonneg_right hq33 (sq_nonneg _)
    linarith only [htr_exp, hsos22, hq0d, hq1d, hq2d, hq3d, hpb01, hpb02, hpb13, hpb23, hpb03, hpb12,
      sq_nonneg (d 0 - d 1 - d 2 + d 3), sq_nonneg (d 0 + d 1 - d 2 - d 3),
      sq_nonneg (d 0 - d 1 + d 2 - d 3)]
  have cs_ratio : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      (127 : ℝ) / 64 ≤ K i k → (127 : ℝ) / 64 ≤ K j k → K i j ≤ (65 : ℝ) / 64 →
      (K i k - K j k) ^ 2 ≤ (1 / 40 : ℝ) * (K i j - 1) ^ 2 := by
    intro i j k hij hik hjk hlik hljk huij
    have hraw := edge_cs_bound K hs hd ho hp i j k hij hik hjk
    have hm : (127 : ℝ) / 64 ≤ min (K i k) (K j k) := le_min hlik hljk
    have hcoef_lb : (3 * ((127 : ℝ) / 64) ^ 2 - 3) ^ 2 ≤
        (3 * (min (K i k) (K j k)) ^ 2 - 3) ^ 2 := by
      have h1 : 3 * ((127 : ℝ) / 64) ^ 2 - 3 ≤ 3 * (min (K i k) (K j k)) ^ 2 - 3 := by
        nlinarith only [hm]
      have h2 : (0 : ℝ) ≤ 3 * ((127 : ℝ) / 64) ^ 2 - 3 := by norm_num
      nlinarith only [h1, h2]
    have hub : 18 * ((2 - K i k) + (2 - K j k)) * (K i j + 2) ≤ (1737 : ℝ) / 1024 := by
      have hk1 : (2 - K i k) + (2 - K j k) ≤ 2 / 64 := by linarith only [hlik, hljk]
      have hk2 : 0 ≤ (2 - K i k) + (2 - K j k) := by
        linarith only [(ho i k hik).2, (ho j k hjk).2]
      have hk3 : K i j + 2 ≤ 193 / 64 := by linarith only [huij]
      nlinarith only [hk1, hk2, hk3]
    have hnum_le : (3 * ((127 : ℝ) / 64) ^ 2 - 3) ^ 2 * (K i k - K j k) ^ 2 ≤
        ((1737 : ℝ) / 1024) * (K i j - 1) ^ 2 := by
      have hsq1 : 0 ≤ (K i k - K j k) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (K i j - 1) ^ 2 := sq_nonneg _
      have h1 : (3 * ((127 : ℝ) / 64) ^ 2 - 3) ^ 2 * (K i k - K j k) ^ 2 ≤
          (3 * (min (K i k) (K j k)) ^ 2 - 3) ^ 2 * (K i k - K j k) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef_lb hsq1
      have h2 : 18 * ((2 - K i k) + (2 - K j k)) * (K i j + 2) * (K i j - 1) ^ 2 ≤
          ((1737 : ℝ) / 1024) * (K i j - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hub hsq2
      linarith only [hraw, h1, h2]
    norm_num at hnum_le
    linarith only [hnum_le, sq_nonneg (K i k - K j k), sq_nonneg (K i j - 1)]
  have hcs03_1 : (K 0 1 - K 3 1) ^ 2 ≤ (1 / 40 : ℝ) * (K 0 3 - 1) ^ 2 :=
    cs_ratio 0 3 1 (by decide) (by decide) (by decide) h01 (by rw [hk31]; exact h13) h03
  have hcs03_2 : (K 0 2 - K 3 2) ^ 2 ≤ (1 / 40 : ℝ) * (K 0 3 - 1) ^ 2 :=
    cs_ratio 0 3 2 (by decide) (by decide) (by decide) h02 (by rw [hk32]; exact h23) h03
  have hcs12_0 : (K 1 0 - K 2 0) ^ 2 ≤ (1 / 40 : ℝ) * (K 1 2 - 1) ^ 2 :=
    cs_ratio 1 2 0 (by decide) (by decide) (by decide)
      (by rw [hk10]; exact h01) (by rw [hk20]; exact h02) h12
  have hcs12_3 : (K 1 3 - K 2 3) ^ 2 ≤ (1 / 40 : ℝ) * (K 1 2 - 1) ^ 2 :=
    cs_ratio 1 2 3 (by decide) (by decide) (by decide) h13 h23 h12
  have hd03_lb := edge_d_cs_bound K hs hd ho d hreg 0 3 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 40) hcs03_1 hcs03_2
  have hd12_lb := edge_d_cs_bound K hs hd ho d hreg 1 2 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 40) hcs12_0 hcs12_3
  linarith only [hnorm_ub, hd03_lb, hd12_lb, h03l, h12l]

def H1 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S d : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
      (∀ i, 0 < d i) →
      normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
      ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 0 3 ∧
        K 1 2 ≤ (65 : ℝ) / 64 ∧ K 1 3 ≤ (65 : ℝ) / 64 ∧ K 2 3 ≤ (65 : ℝ) / 64)

def H2 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S d : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
      (∀ i, 0 < d i) →
      normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
      (let rk : ℝ := 1 / 4096
       let rd : ℝ := 1 / 8192
       let c1 : ℝ := 7737937 / 4194304
       let a2 : ℝ := 31859589 / 16777216
       let b2 : ℝ := 7043619 / 4194304
       let d1a : ℝ := 11702751 / 16777216
       let d1b : ℝ := 11330409 / 16777216
       (|K 0 1 - 15875251 / 8388608| ≤ rk ∧ |K 0 2 - c1| ≤ rk ∧ |K 0 3 - c1| ≤ rk ∧
         |K 1 2 - c1| ≤ rk ∧ |K 1 3 - c1| ≤ rk ∧ |K 2 3 - 27661047 / 16777216| ≤ rk ∧
         |d 0 - d1a| ≤ rd ∧ |d 1 - d1a| ≤ rd ∧ |d 2 - d1b| ≤ rd ∧ |d 3 - d1b| ≤ rd) ∨
       (|K 0 1 - a2| ≤ rk ∧ |K 0 2 - a2| ≤ rk ∧ |K 0 3 - b2| ≤ rk ∧
         |K 1 2 - b2| ≤ rk ∧ |K 1 3 - a2| ≤ rk ∧ |K 2 3 - a2| ≤ rk ∧
         (∀ i, |d i - 11377825 / 16777216| ≤ rd)) ∨
       ((∀ i j, i ≠ j → |K i j - 30769189 / 16777216| ≤ rk) ∧
         (∀ i, |d i - 11614491 / 16777216| ≤ rd))) →
      ∃ τ : Equiv.Perm (Fin 4), τ ≠ 1 ∧ ∀ i j, K (τ i) (τ j) = K i j

def H3 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S d : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
      (∀ i, 0 < d i) →
      normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
      (∀ i j, i ≠ j → K i j ≤ K 0 1) →
      (K 0 3 ≤ K 0 2 ∧ K 1 2 ≤ K 0 2 ∧ K 1 3 ≤ K 0 2) →
      (∀ i j, i ≠ j → 2 * (d i + d j) ^ 2 ≤ K i j + 2) →
      (4 * (∑ r : Fin 4, (∑ t : Fin 4, K r t ^ 2) * d r ^ 2) -
        ∑ r : Fin 4, ∑ s : Fin 4, (∑ t : Fin 4, K r t * K t s) * d r * d s = 4) →
      (∀ i, ∃ j, j ≠ i ∧ (989 : ℝ) / 571 < K i j) →
      ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 1 3 ∧
        (127 : ℝ) / 64 ≤ K 2 3 ∧ K 0 3 ≤ (65 : ℝ) / 64 ∧ K 1 2 ≤ (65 : ℝ) / 64) →
      ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 0 3 ∧
        K 1 2 ≤ (65 : ℝ) / 64 ∧ K 1 3 ≤ (65 : ℝ) / 64 ∧ K 2 3 ≤ (65 : ℝ) / 64) →
      (let rk : ℝ := 1 / 4096
       let rd : ℝ := 1 / 8192
       let c1 : ℝ := 7737937 / 4194304
       let a2 : ℝ := 31859589 / 16777216
       let b2 : ℝ := 7043619 / 4194304
       let d1a : ℝ := 11702751 / 16777216
       let d1b : ℝ := 11330409 / 16777216
       (|K 0 1 - 15875251 / 8388608| ≤ rk ∧ |K 0 2 - c1| ≤ rk ∧ |K 0 3 - c1| ≤ rk ∧
         |K 1 2 - c1| ≤ rk ∧ |K 1 3 - c1| ≤ rk ∧ |K 2 3 - 27661047 / 16777216| ≤ rk ∧
         |d 0 - d1a| ≤ rd ∧ |d 1 - d1a| ≤ rd ∧ |d 2 - d1b| ≤ rd ∧ |d 3 - d1b| ≤ rd) ∨
       (|K 0 1 - a2| ≤ rk ∧ |K 0 2 - a2| ≤ rk ∧ |K 0 3 - b2| ≤ rk ∧
         |K 1 2 - b2| ≤ rk ∧ |K 1 3 - a2| ≤ rk ∧ |K 2 3 - a2| ≤ rk ∧
         (∀ i, |d i - 11377825 / 16777216| ≤ rd)) ∨
       ((∀ i j, i ≠ j → |K i j - 30769189 / 16777216| ≤ rk) ∧
         (∀ i, |d i - 11614491 / 16777216| ≤ rd)))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2609_06553_R1.H1 := by
  intro hH1 hH2 hH3 K hs hd ho hp hr S hS hker
  dsimp only
  intro hT
  have hm : RegularMorley K (normalGram K) :=
    (OMA.R_arxiv_2609_06553_R1.regularMorley_iff_normalized K hs hd ho S hS hker).mpr hT
  obtain ⟨d, hd_pos, hreg⟩ := hm
  obtain ⟨σ, hmax, h02, h12, h13⟩ := canon_perm K hs
  let K' : FaceMatrix := fun i j => K (σ i) (σ j)
  let S' : Fin 4 → ℝ := fun i => S (σ i)
  let d' : Fin 4 → ℝ := fun i => d (σ i)
  have hs' : K'ᵀ = K' := reindex_transpose K hs σ
  have hd' : ∀ i, K' i i = 1 := fun i => hd (σ i)
  have ho' : ∀ i j, i ≠ j → 1 < K' i j ∧ K' i j < 2 := fun i j hij =>
    ho (σ i) (σ j) (σ.injective.ne hij)
  have hp' : (normalGram K').PosSemidef := reindex_posSemidef K hp σ
  have hr' : (normalGram K').rank = 3 := by rw [reindex_rank K σ, hr]
  have hS' : ∀ i, 0 < S' i := fun i => hS (σ i)
  have hker' : (normalGram K').mulVec S' = 0 := reindex_mulVec K S hker σ
  have hd_pos' : ∀ i, 0 < d' i := fun i => hd_pos (σ i)
  have hreg' : normalGram K' =
      K' * ((4 : ℝ) • diagonal (fun i => d' i ^ 2) - vecMulVec d' d') * K' :=
    reindex_regular K d hreg σ
  have huniv' := univ_edge_bound K' hs' hd' ho' d' hreg'
  have htr' := trace_Q_eq_four K' hs' hd' d' hreg'
  have hrow' := row_pos_bound K' hd' ho' S' hS' hker'
  have hc22' : ¬ ((127 : ℝ) / 64 ≤ K' 0 1 ∧ (127 : ℝ) / 64 ≤ K' 0 2 ∧
      (127 : ℝ) / 64 ≤ K' 1 3 ∧ (127 : ℝ) / 64 ≤ K' 2 3 ∧
      K' 0 3 ≤ (65 : ℝ) / 64 ∧ K' 1 2 ≤ (65 : ℝ) / 64) := by
    rintro ⟨a1, a2, a3, a4, a5, a6⟩
    exact corner_22_excl K' hs' hd' ho' hp' d' hreg' a1 a2 a3 a4 a5 a6
  have hc13' := hH1 K' hs' hd' ho' hp' hr' S' d' hS' hker' hd_pos' hreg'
  have hbox' := hH3 K' hs' hd' ho' hp' hr' S' d' hS' hker' hd_pos' hreg'
    hmax ⟨h02, h12, h13⟩ huniv' htr' hrow' hc22' hc13'
  obtain ⟨τ', hτ'_ne, hτ'_sym⟩ :=
    hH2 K' hs' hd' ho' hp' hr' S' d' hS' hker' hd_pos' hreg' hbox'
  refine ⟨σ * τ' * σ⁻¹, ?_, ?_⟩
  · intro heq
    apply hτ'_ne
    have h1 : σ * τ' = σ := by
      calc
        σ * τ' = (σ * τ' * σ⁻¹) * σ := by simp [mul_assoc]
        _ = 1 * σ := by rw [heq]
        _ = σ := one_mul σ
    exact mul_left_cancel h1
  · intro i j
    have h := hτ'_sym (σ⁻¹ i) (σ⁻¹ j)
    change K (σ (τ' (σ⁻¹ i))) (σ (τ' (σ⁻¹ j))) = K (σ (σ⁻¹ i)) (σ (σ⁻¹ j)) at h
    have hi : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
    have hj : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
    rw [hi, hj] at h
    exact h

end OMA.R_arxiv_2609_06553_R1_H1_R1
