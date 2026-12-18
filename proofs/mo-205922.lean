import OMAStatements.S_mo_205922
import Mathlib

namespace OMA.S_mo_205922

open Finset Matrix
open scoped Kronecker

theorem W16_unpair_pair (a b : ℕ) : sqUnpair (sqPair a b) = (a, b) := by
  unfold sqPair sqUnpair
  by_cases hab : a < b
  · rw [if_pos hab]
    have hsq : Nat.sqrt (b * b + a) = b := Nat.sqrt_add_eq b (by omega)
    dsimp only
    rw [hsq]
    have h1 : b * b + a - b * b = a := by omega
    rw [h1, if_pos hab]
  · rw [if_neg hab]
    have hsq : Nat.sqrt (a * a + a + b) = a := by
      rw [show a * a + a + b = a * a + (a + b) by ring]; exact Nat.sqrt_add_eq a (by omega)
    dsimp only
    rw [hsq]
    have h1 : a * a + a + b - a * a = a + b := by omega
    rw [h1, if_neg (by omega)]
    congr 1; omega

theorem W16_pair_unpair (n : ℕ) : sqPair (sqUnpair n).1 (sqUnpair n).2 = n := by
  have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  unfold sqUnpair sqPair
  dsimp only
  generalize Nat.sqrt n = s at h1 h2
  have h3 : (s+1)*(s+1) = s*s + 2*s + 1 := by ring
  by_cases h : n - s * s < s
  · rw [if_pos h]; dsimp only; rw [if_pos h]; omega
  · rw [if_neg h]; dsimp only; rw [if_neg (by omega)]; omega

theorem W16_pair_lt (K a b : ℕ) : sqPair a b < K * K ↔ a < K ∧ b < K := by
  unfold sqPair
  split_ifs with hab
  · constructor
    · intro h
      have hb : b < K := by
        by_contra hc
        have := Nat.mul_le_mul (Nat.le_of_not_lt hc) (Nat.le_of_not_lt hc)
        omega
      exact ⟨by omega, hb⟩
    · rintro ⟨-, hb⟩
      have h4 : (b+1)*(b+1) ≤ K*K := Nat.mul_le_mul hb hb
      have e : (b+1)*(b+1) = b*b + 2*b + 1 := by ring
      omega
  · constructor
    · intro h
      have ha : a < K := by
        by_contra hc
        have := Nat.mul_le_mul (Nat.le_of_not_lt hc) (Nat.le_of_not_lt hc)
        omega
      exact ⟨ha, by omega⟩
    · rintro ⟨ha, -⟩
      have h4 : (a+1)*(a+1) ≤ K*K := Nat.mul_le_mul ha ha
      have e : (a+1)*(a+1) = a*a + 2*a + 1 := by ring
      omega

theorem W16_unpair_lt (K k : ℕ) (hk : k < K * K) : (sqUnpair k).1 < K ∧ (sqUnpair k).2 < K := by
  rw [← W16_pair_unpair k] at hk; exact (W16_pair_lt K _ _).1 hk

theorem W16_pair_inj {a b c d : ℕ} (h : sqPair a b = sqPair c d) : a = c ∧ b = d := by
  have := congrArg sqUnpair h
  rw [W16_unpair_pair, W16_unpair_pair] at this
  exact Prod.mk.inj this

theorem W16_kron_pair (a b c d : ℕ) :
    kronecker (sqPair a b) (sqPair c d) = kronecker a c * kronecker b d := by
  unfold kronecker
  by_cases h1 : a = c
  · by_cases h2 : b = d
    · subst h1; subst h2; simp
    · rw [if_neg (fun h => h2 (W16_pair_inj h).2)]; simp [h2]
  · rw [if_neg (fun h => h1 (W16_pair_inj h).1)]; simp [h1]

theorem W16_sumC (n : ℕ) (f : ℕ → ℂ) : sumC n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumC, ih, Finset.sum_range_succ]

theorem W16_reidx {R : Type*} [AddCommMonoid R] (K : ℕ) (g : ℕ → R) :
    ∑ k ∈ range (K*K), g k = ∑ a ∈ range K, ∑ b ∈ range K, g (sqPair a b) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ => sqPair p.1 p.2) (fun k _ => sqUnpair k) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    exact (W16_pair_lt K _ _).2 hp
  · intro k hk; simp only [Finset.mem_product, Finset.mem_range] at hk ⊢
    exact W16_unpair_lt K k hk
  · intro p _; simp [W16_unpair_pair]
  · intro k _; exact W16_pair_unpair k
  · intro p _; rfl

theorem W16_reidxF (K : ℕ) (g : ℕ → ℂ) :
    ∑ p : Fin K × Fin K, g (sqPair p.1 p.2) = ∑ k ∈ range (K*K), g k := by
  refine Finset.sum_bij' (fun p _ => sqPair p.1 p.2)
    (fun k hk => (⟨(sqUnpair k).1, (W16_unpair_lt K k (Finset.mem_range.mp hk)).1⟩,
      ⟨(sqUnpair k).2, (W16_unpair_lt K k (Finset.mem_range.mp hk)).2⟩)) ?_ ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_range.mpr ((W16_pair_lt K _ _).2 ⟨p.1.2, p.2.2⟩)
  · intro k _; exact Finset.mem_univ _
  · intro p _; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [W16_unpair_pair]
  · intro k _; exact W16_pair_unpair k
  · intro p _; rfl

theorem W16_trunc {R : Type*} [AddCommMonoid R] {f : ℕ → R} {M K : ℕ} (hf : ∀ k, M ≤ k → f k = 0) (hMK : M ≤ K) :
    ∑ k ∈ range K, f k = ∑ k ∈ range M, f k := by
  symm; apply Finset.sum_subset (Finset.range_subset_range.mpr hMK)
  intro x _ hx; simp only [Finset.mem_range, not_lt] at hx; exact hf x hx

theorem W16_finsum (K : ℕ) (f : ℕ → ℂ) : ∑ k : Fin K, f k = ∑ k ∈ range K, f k :=
  Fin.sum_univ_eq_sum_range f K

def W16blk (K : ℕ) (A : ℕ → ℕ → ℂ) : Matrix (Fin K) (Fin K) ℂ := fun i j => A i j

def W16ext (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) : ℕ → ℕ → ℂ :=
  fun i j => if h : i < K ∧ j < K then A ⟨i, h.1⟩ ⟨j, h.2⟩ else kronecker i j

theorem W16_blk_ext (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) : W16blk K (W16ext K A) = A := by
  ext i j; simp [W16blk, W16ext]

theorem W16_ext_supp (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) :
    ∀ i j, K ≤ i ∨ K ≤ j → W16ext K A i j = kronecker i j := by
  intro i j h; unfold W16ext; rw [dif_neg (by omega)]

theorem W16_mm (K : ℕ) (A B : ℕ → ℕ → ℂ) (i j : ℕ) (hi : i < K) (hj : j < K) :
    matMulN K A B i j = (W16blk K A * W16blk K B) ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [matMulN, W16_sumC, Matrix.mul_apply, W16blk]
  exact (Fin.sum_univ_eq_sum_range (fun k => A i k * B k j) K).symm

theorem W16_blk_adj (K : ℕ) (A : ℕ → ℕ → ℂ) : W16blk K (adjoint A) = (W16blk K A)ᴴ := by
  ext i j; simp [W16blk, adjoint, Matrix.conjTranspose_apply]

theorem W16_one_kron (K i j : ℕ) (hi : i < K) (hj : j < K) :
    (1 : Matrix (Fin K) (Fin K) ℂ) ⟨i, hi⟩ ⟨j, hj⟩ = kronecker i j := by
  simp [Matrix.one_apply, kronecker]

theorem W16_unit_ext (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin K) ℂ) : IsUnitaryMat (W16ext K A) := by
  refine ⟨K, W16_ext_supp K A, ?_, ?_⟩
  · intro i j hi hj
    rw [W16_mm K _ _ i j hi hj, W16_blk_adj, W16_blk_ext, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hA, W16_one_kron]
  · intro i j hi hj
    rw [W16_mm K _ _ i j hi hj, W16_blk_adj, W16_blk_ext, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp hA, W16_one_kron]

theorem W16_prod_of (K : ℕ) (U V W : UInf)
    (hs : ∀ i j, K ≤ i ∨ K ≤ j →
      U.1 i j = kronecker i j ∧ V.1 i j = kronecker i j ∧ W.1 i j = kronecker i j)
    (h : W16blk K U.1 * W16blk K V.1 = W16blk K W.1) : IsMatProd U V W :=
  ⟨K, hs, fun i j hi hj => by rw [W16_mm K _ _ i j hi hj, h]; rfl⟩

theorem W16_blk_prod (B C D : ℕ → ℕ → ℂ) (N N₀ K : ℕ) (hNK : N ≤ K)
    (hB : ∀ i j, N ≤ i ∨ N ≤ j → B i j = kronecker i j)
    (hB₀ : ∀ i j, N₀ ≤ i ∨ N₀ ≤ j → B i j = kronecker i j)
    (hC : ∀ i j, N ≤ i ∨ N ≤ j → C i j = kronecker i j)
    (hC₀ : ∀ i j, N₀ ≤ i ∨ N₀ ≤ j → C i j = kronecker i j)
    (hD : ∀ i j, N ≤ i ∨ N ≤ j → D i j = kronecker i j)
    (hD₀ : ∀ i j, N₀ ≤ i ∨ N₀ ≤ j → D i j = kronecker i j)
    (hBC : ∀ i j, i < N₀ → j < N₀ → matMulN N₀ B C i j = D i j) :
    W16blk K B * W16blk K C = W16blk K D := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [← W16_mm K B C i j hi hj]
  show _ = D i j
  unfold matMulN
  rw [W16_sumC]
  by_cases hi0 : N₀ ≤ i ∨ N ≤ i
  · have hrow : ∀ k, B i k = kronecker i k := fun k => by
      rcases hi0 with h | h
      · exact hB₀ i k (Or.inl h)
      · exact hB i k (Or.inl h)
    simp only [hrow, kronecker, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range,
      if_pos hi]
    rcases hi0 with h | h
    · rw [hC₀ i j (Or.inl h), hD₀ i j (Or.inl h)]
    · rw [hC i j (Or.inl h), hD i j (Or.inl h)]
  by_cases hj0 : N₀ ≤ j ∨ N ≤ j
  · have hcol : ∀ k, C k j = kronecker k j := fun k => by
      rcases hj0 with h | h
      · exact hC₀ k j (Or.inr h)
      · exact hC k j (Or.inr h)
    simp only [hcol, kronecker, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      if_pos hj]
    rcases hj0 with h | h
    · rw [hB₀ i j (Or.inr h), hD₀ i j (Or.inr h)]
    · rw [hB i j (Or.inr h), hD i j (Or.inr h)]
  push_neg at hi0 hj0
  have hz : ∀ k, min N N₀ ≤ k → B i k * C k j = 0 := by
    intro k hk
    by_cases hkN : N ≤ k
    · rw [hB i k (Or.inr hkN)]; unfold kronecker; rw [if_neg (by omega)]; ring
    · rw [hB₀ i k (Or.inr (by omega))]; unfold kronecker; rw [if_neg (by omega)]; ring
  have e1 := W16_trunc (f := fun k => B i k * C k j) (M := min N N₀) (K := K) hz (by omega)
  have e2 := W16_trunc (f := fun k => B i k * C k j) (M := min N N₀) (K := N₀) hz (by omega)
  rw [e1, ← e2, ← W16_sumC]
  exact hBC i j hi0.1 hj0.1

theorem W16_blk_kron (K : ℕ) : W16blk K kronecker = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩; exact (W16_one_kron K i j hi hj).symm

theorem W16_adj_supp (A : ℕ → ℕ → ℂ) (N : ℕ) (hs : ∀ i j, N ≤ i ∨ N ≤ j → A i j = kronecker i j) :
    ∀ i j, N ≤ i ∨ N ≤ j → adjoint A i j = kronecker i j := by
  intro i j h; unfold adjoint; rw [hs j i h.symm]; unfold kronecker
  by_cases e : j = i
  · subst e; simp
  · rw [if_neg e, if_neg (Ne.symm e)]; simp

theorem W16_unit_blk (A : ℕ → ℕ → ℂ) (hA : IsUnitaryMat A) (N K : ℕ)
    (hs : ∀ i j, N ≤ i ∨ N ≤ j → A i j = kronecker i j) (hNK : N ≤ K) :
    W16blk K A ∈ Matrix.unitaryGroup (Fin K) ℂ := by
  obtain ⟨N₀, hs₀, hL, hR⟩ := hA
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← W16_blk_adj, ← W16_blk_kron K]
  exact W16_blk_prod _ _ _ N N₀ K hNK (W16_adj_supp A N hs) (W16_adj_supp A N₀ hs₀) hs hs₀
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hL

noncomputable def W16nv (v : NonzeroFinVec) : ℝ := ∑ a ∈ range v.bound, Complex.normSq (v.val a)

noncomputable def W16P (v : NonzeroFinVec) (a c : ℕ) : ℂ :=
  v.val a * starRingEnd ℂ (v.val c) / (W16nv v : ℂ)

noncomputable def W16M (v : NonzeroFinVec) (U : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  kronecker i j + W16P v (sqUnpair i).1 (sqUnpair j).1 *
    (U (sqUnpair i).2 (sqUnpair j).2 - kronecker (sqUnpair i).2 (sqUnpair j).2)

def W16PB (K : ℕ) (A : ℕ → ℕ → ℂ) : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ :=
  fun p q => A (sqPair p.1 p.2) (sqPair q.1 q.2)

noncomputable def W16Pm (K : ℕ) (v : NonzeroFinVec) : Matrix (Fin K) (Fin K) ℂ :=
  fun a c => W16P v a c

theorem W16_nv_ext (v : NonzeroFinVec) (K : ℕ) (hK : v.bound ≤ K) :
    ∑ a ∈ range K, Complex.normSq (v.val a) = W16nv v :=
  W16_trunc (fun k hk => by rw [v.support k hk, map_zero]) hK

theorem W16_nv_pos (v : NonzeroFinVec) : 0 < W16nv v := by
  obtain ⟨k, hk⟩ := v.nonzero
  have hkb : k < v.bound := by
    by_contra h; exact hk (v.support k (Nat.le_of_not_lt h))
  unfold W16nv
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk)
    (Finset.single_le_sum (f := fun a => Complex.normSq (v.val a))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_range.mpr hkb))

theorem W16_nv_ne (v : NonzeroFinVec) : (W16nv v : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (W16_nv_pos v))

theorem W16_P_zero_left (v : NonzeroFinVec) (a c : ℕ) (h : v.bound ≤ a) : W16P v a c = 0 := by
  unfold W16P; rw [v.support a h]; ring

theorem W16_P_zero_right (v : NonzeroFinVec) (a c : ℕ) (h : v.bound ≤ c) : W16P v a c = 0 := by
  unfold W16P; rw [v.support c h]; simp

theorem W16_P_conj (v : NonzeroFinVec) (a c : ℕ) : starRingEnd ℂ (W16P v c a) = W16P v a c := by
  unfold W16P; rw [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring

theorem W16_kron_conj (i j : ℕ) : starRingEnd ℂ (kronecker i j) = kronecker j i := by
  unfold kronecker
  by_cases e : i = j
  · subst e; simp
  · rw [if_neg e, if_neg (Ne.symm e)]; simp

theorem W16_M_supp (v : NonzeroFinVec) (U : ℕ → ℕ → ℂ) (K : ℕ) (hK : v.bound ≤ K)
    (hU : ∀ i j, K ≤ i ∨ K ≤ j → U i j = kronecker i j) :
    ∀ i j, K * K ≤ i ∨ K * K ≤ j → W16M v U i j = kronecker i j := by
  intro i j h
  unfold W16M
  have key : ∀ x, K * K ≤ x → K ≤ (sqUnpair x).1 ∨ K ≤ (sqUnpair x).2 := by
    intro x hx
    by_contra hc
    push_neg at hc
    have := (W16_pair_lt K _ _).2 hc
    rw [W16_pair_unpair] at this
    omega
  rcases h with h | h
  · rcases key i h with h' | h'
    · rw [W16_P_zero_left v _ _ (by omega)]; ring
    · rw [hU _ _ (Or.inl h')]; ring
  · rcases key j h with h' | h'
    · rw [W16_P_zero_right v _ _ (by omega)]; ring
    · rw [hU _ _ (Or.inr h')]; ring

theorem W16_one_PB (K : ℕ) (a b c d : Fin K) :
    (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) (a, b) (c, d) =
      kronecker (sqPair a b) (sqPair c d) := by
  rw [W16_kron_pair, Matrix.one_apply]
  unfold kronecker
  by_cases h1 : a = c
  · by_cases h2 : b = d
    · subst h1; subst h2; simp
    · rw [if_neg (fun h => h2 (Prod.mk.inj h).2), if_neg (fun h => h2 (Fin.ext h))]; ring
  · rw [if_neg (fun h => h1 (Prod.mk.inj h).1), if_neg (fun h => h1 (Fin.ext h))]; ring

theorem W16_PB_M (K : ℕ) (v : NonzeroFinVec) (U : ℕ → ℕ → ℂ) :
    W16PB K (W16M v U) = 1 + W16Pm K v ⊗ₖ (W16blk K U - 1) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.add_apply, W16_one_PB, Matrix.kroneckerMap_apply, Matrix.sub_apply,
    W16_one_kron K b d b.2 d.2]
  simp only [W16PB, W16M, W16_unpair_pair, W16Pm, W16blk]

theorem W16_PB_adj (K : ℕ) (A : ℕ → ℕ → ℂ) : W16PB K (adjoint A) = (W16PB K A)ᴴ := by
  ext i j; simp [W16PB, adjoint, Matrix.conjTranspose_apply]

theorem W16_mmPB (K : ℕ) (A B : ℕ → ℕ → ℂ) (a b c d : Fin K) :
    matMulN (K*K) A B (sqPair a b) (sqPair c d) = (W16PB K A * W16PB K B) (a, b) (c, d) := by
  simp only [matMulN, W16_sumC, Matrix.mul_apply, W16PB]
  exact (W16_reidxF K _).symm

theorem W16_unit_PB (K : ℕ) (A : ℕ → ℕ → ℂ)
    (hs : ∀ i j, K * K ≤ i ∨ K * K ≤ j → A i j = kronecker i j)
    (hU : W16PB K A ∈ Matrix.unitaryGroup (Fin K × Fin K) ℂ) : IsUnitaryMat A := by
  refine ⟨K * K, hs, ?_, ?_⟩ <;> intro i j hi hj <;>
  · obtain ⟨ha, hb⟩ := W16_unpair_lt K i hi
    obtain ⟨hc, hd⟩ := W16_unpair_lt K j hj
    have e := W16_mmPB K (adjoint A) A ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ⟨_, hd⟩
    have e' := W16_mmPB K A (adjoint A) ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ⟨_, hd⟩
    have o := W16_one_PB K ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ⟨_, hd⟩
    simp only [W16_pair_unpair] at e e' o
    first
    | rw [e, W16_PB_adj, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, o]
    | rw [e', W16_PB_adj, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU, o]

theorem W16_prod_PB (K : ℕ) (U V W : UInf)
    (hs : ∀ i j, K * K ≤ i ∨ K * K ≤ j →
      U.1 i j = kronecker i j ∧ V.1 i j = kronecker i j ∧ W.1 i j = kronecker i j)
    (h : W16PB K U.1 * W16PB K V.1 = W16PB K W.1) : IsMatProd U V W := by
  refine ⟨K * K, hs, fun i j hi hj => ?_⟩
  obtain ⟨ha, hb⟩ := W16_unpair_lt K i hi
  obtain ⟨hc, hd⟩ := W16_unpair_lt K j hj
  have e := W16_mmPB K U.1 V.1 ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ⟨_, hd⟩
  simp only [W16_pair_unpair] at e
  rw [e, h]
  simp only [W16PB, W16_pair_unpair]

theorem W16_Pm_herm (K : ℕ) (v : NonzeroFinVec) : (W16Pm K v)ᴴ = W16Pm K v := by
  ext a c
  simp only [Matrix.conjTranspose_apply, W16Pm]
  rw [Complex.star_def, W16_P_conj]

theorem W16_Pm_idem (K : ℕ) (v : NonzeroFinVec) (hK : v.bound ≤ K) :
    W16Pm K v * W16Pm K v = W16Pm K v := by
  ext a e
  simp only [Matrix.mul_apply, W16Pm]
  have hs : ∑ c : Fin K, starRingEnd ℂ (v.val c) * v.val c = (W16nv v : ℂ) := by
    have h1 := W16_finsum K (fun c => starRingEnd ℂ (v.val c) * v.val c)
    try simp only at h1
    rw [h1, ← W16_nv_ext v K hK, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self]
  have : ∀ c : Fin K, W16P v a c * W16P v c e =
      (v.val a * starRingEnd ℂ (v.val e) / ((W16nv v : ℂ) * (W16nv v : ℂ))) *
        (starRingEnd ℂ (v.val c) * v.val c) := by
    intro c; unfold W16P; ring
  rw [Finset.sum_congr rfl (fun c _ => this c), ← Finset.mul_sum, hs]
  unfold W16P
  have := W16_nv_ne v
  field_simp

theorem W16_M_PBunit (K : ℕ) (v : NonzeroFinVec) (hK : v.bound ≤ K) (U : ℕ → ℕ → ℂ)
    (hU : W16blk K U ∈ Matrix.unitaryGroup (Fin K) ℂ) :
    W16PB K (W16M v U) ∈ Matrix.unitaryGroup (Fin K × Fin K) ℂ := by
  rw [W16_PB_M]
  have hP : (W16Pm K v)ᴴ = W16Pm K v := W16_Pm_herm K v
  have hPP : W16Pm K v * W16Pm K v = W16Pm K v := W16_Pm_idem K v hK
  have hV2 : W16blk K U * (W16blk K U)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  generalize W16Pm K v = P at hP hPP
  generalize W16blk K U = V at hV2
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hX : (V - 1) * (V - 1)ᴴ + (V - 1) + (V - 1)ᴴ = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    have : (V - 1) * (Vᴴ - 1) + (V - 1) + (Vᴴ - 1) = V * Vᴴ - 1 := by noncomm_ring
    rw [this, hV2, sub_self]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_kronecker, hP]
  simp only [add_mul, mul_add, one_mul, mul_one, ← Matrix.mul_kronecker_mul, hPP]
  have : P ⊗ₖ (V - 1) + (P ⊗ₖ (V - 1)ᴴ + P ⊗ₖ ((V - 1) * (V - 1)ᴴ)) =
      P ⊗ₖ ((V - 1) * (V - 1)ᴴ + (V - 1) + (V - 1)ᴴ) := by
    rw [Matrix.kronecker_add, Matrix.kronecker_add]; abel
  rw [add_assoc, this, hX, Matrix.kronecker_zero, add_zero]

theorem W16_M_isU (v : NonzeroFinVec) (U : UInf) : IsUnitaryMat (W16M v U.1) := by
  obtain ⟨N, hs, -, -⟩ := U.2
  have hK1 : v.bound ≤ max v.bound N := le_max_left _ _
  have hK2 : N ≤ max v.bound N := le_max_right _ _
  exact W16_unit_PB _ _ (W16_M_supp v U.1 _ hK1 (fun i j h => hs i j (by omega)))
    (W16_M_PBunit _ v hK1 _ (W16_unit_blk U.1 U.2 N _ hs hK2))

theorem W16_P_inv (u v : NonzeroFinVec) (h : LineEquiv u v) (a c : ℕ) : W16P u a c = W16P v a c := by
  obtain ⟨c0, hc0, hv⟩ := h
  have hu0 : ∀ k, v.bound ≤ k → u.val k = 0 := by
    intro k hk
    have := v.support k hk
    rw [hv k] at this
    exact (mul_eq_zero.mp this).resolve_left hc0
  have hnv : W16nv v = Complex.normSq c0 * W16nv u := by
    unfold W16nv
    simp only [hv, Complex.normSq_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [← W16_trunc (f := fun k => Complex.normSq (u.val k)) (M := v.bound)
      (K := max u.bound v.bound) (fun k hk => by rw [hu0 k hk, map_zero]) (le_max_right _ _),
      W16_trunc (f := fun k => Complex.normSq (u.val k)) (M := u.bound)
      (K := max u.bound v.bound) (fun k hk => by rw [u.support k hk, map_zero]) (le_max_left _ _)]
  unfold W16P
  rw [hnv, hv a, hv c, map_mul]
  have h1 := W16_nv_ne u
  have h2 : (starRingEnd ℂ) c0 ≠ 0 := (map_ne_zero _).mpr hc0
  push_cast
  rw [← Complex.mul_conj]
  field_simp

theorem W16_M_inv (U : ℕ → ℕ → ℂ) (u v : NonzeroFinVec) (h : LineEquiv u v) :
    W16M u U = W16M v U := by
  funext i j; unfold W16M; rw [W16_P_inv u v h]

noncomputable def W16uM (v : NonzeroFinVec) (U : UInf) : UInf := ⟨W16M v U.1, W16_M_isU v U⟩

noncomputable def W16act : CPInf → UInf → UInf := fun x U =>
  Quotient.lift (fun v => W16uM v U) (fun a b h => Subtype.ext (W16_M_inv U.1 a b h)) x

theorem W16_c4 : ∀ (x : CPInf), W16act x uId = uId := by
  intro x
  induction x using Quotient.inductionOn with
  | h v =>
    apply Subtype.ext
    funext i j
    show W16M v kronecker i j = kronecker i j
    unfold W16M; rw [sub_self, mul_zero, add_zero]

theorem W16_c6 : ∀ (x : CPInf) (U : UInf), W16act x (uAdj U) = uAdj (W16act x U) := by
  intro x U
  induction x using Quotient.inductionOn with
  | h v =>
    apply Subtype.ext
    funext i j
    show W16M v (adjoint U.1) i j = adjoint (W16M v U.1) i j
    unfold W16M adjoint
    simp only [map_add, map_mul, map_sub, W16_kron_conj, W16_P_conj]

theorem W16_c5 : ∀ (x : CPInf) (U₁ U₂ U₃ : UInf),
    IsMatProd U₁ U₂ U₃ → IsMatProd (W16act x U₁) (W16act x U₂) (W16act x U₃) := by
  intro x
  induction x using Quotient.inductionOn with
  | h v =>
    intro U₁ U₂ U₃ h
    obtain ⟨N, hs, hp⟩ := h
    have hK1 : v.bound ≤ max v.bound N := le_max_left _ _
    have hK2 : N ≤ max v.bound N := le_max_right _ _
    generalize max v.bound N = K at hK1 hK2
    have hb := W16_blk_prod U₁.1 U₂.1 U₃.1 N N K hK2 (fun i j h => (hs i j h).1)
      (fun i j h => (hs i j h).1) (fun i j h => (hs i j h).2.1) (fun i j h => (hs i j h).2.1)
      (fun i j h => (hs i j h).2.2) (fun i j h => (hs i j h).2.2) hp
    refine W16_prod_PB K _ _ _ ?_ ?_
    · intro i j h
      exact ⟨W16_M_supp v U₁.1 K hK1 (fun i j h' => (hs i j (by omega)).1) i j h,
        W16_M_supp v U₂.1 K hK1 (fun i j h' => (hs i j (by omega)).2.1) i j h,
        W16_M_supp v U₃.1 K hK1 (fun i j h' => (hs i j (by omega)).2.2) i j h⟩
    · show W16PB K (W16M v U₁.1) * W16PB K (W16M v U₂.1) = W16PB K (W16M v U₃.1)
      rw [W16_PB_M, W16_PB_M, W16_PB_M, ← hb]
      have hPP : W16Pm K v * W16Pm K v = W16Pm K v := W16_Pm_idem K v hK1
      generalize W16Pm K v = P at hPP
      generalize W16blk K U₁.1 = V₁
      generalize W16blk K U₂.1 = V₂
      simp only [add_mul, mul_add, one_mul, mul_one, ← Matrix.mul_kronecker_mul, hPP]
      rw [add_assoc, ← Matrix.kronecker_add, ← Matrix.kronecker_add]
      congr 2
      noncomm_ring

theorem W16_op_mono (M : UInf) (z y : ℕ → ℂ) (h : OpApply M z y) : ∃ N₀ : ℕ, ∀ K, N₀ ≤ K →
    ∀ i, y i = if i < K then ∑ j ∈ range K, M.1 i j * z j else z i := by
  obtain ⟨N, hs, hf⟩ := h
  refine ⟨N, fun K hK i => ?_⟩
  rw [hf i, W16_sumC]
  by_cases hiN : i < N
  · rw [if_pos hiN, if_pos (by omega)]
    refine (W16_trunc (f := fun j => M.1 i j * z j) (fun j hj => ?_) hK).symm
    rw [hs i j (Or.inr hj)]; unfold kronecker; rw [if_neg (by omega)]; ring
  · rw [if_neg hiN]
    by_cases hiK : i < K
    · rw [if_pos hiK]
      have hrow : ∀ j, M.1 i j = kronecker i j := fun j => hs i j (Or.inl (by omega))
      simp only [hrow, kronecker, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range,
        if_pos hiK]
    · rw [if_neg hiK]

theorem W16_op_col (M : UInf) (j : ℕ) (y : ℕ → ℂ) (h : OpApply M (fun k => kronecker k j) y)
    (i : ℕ) : y i = M.1 i j := by
  obtain ⟨N₀, hN⟩ := W16_op_mono M _ y h
  rw [hN (max N₀ (max i j + 1)) (le_max_left _ _) i, if_pos (by omega)]
  simp only [kronecker, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  rw [if_pos (by omega)]

theorem W16_op_lin (M : UInf) (α : ℂ) (z₁ y₁ z₂ y₂ : ℕ → ℂ) (h₁ : OpApply M z₁ y₁)
    (h₂ : OpApply M z₂ y₂) :
    OpApply M (fun k => α * z₁ k + z₂ k) (fun k => α * y₁ k + y₂ k) := by
  obtain ⟨N₁, hN₁⟩ := W16_op_mono M _ _ h₁
  obtain ⟨N₂, hN₂⟩ := W16_op_mono M _ _ h₂
  obtain ⟨N, hs, -⟩ := h₁
  refine ⟨max N (max N₁ N₂), fun i j h => hs i j (by omega), fun i => ?_⟩
  dsimp only
  rw [hN₁ (max N (max N₁ N₂)) (by omega) i, hN₂ (max N (max N₁ N₂)) (by omega) i, W16_sumC]
  split_ifs
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  · rfl

theorem W16_M_tensor (v : NonzeroFinVec) (U : ℕ → ℕ → ℂ) (K : ℕ) (x w : ℕ → ℂ)
    (a b : ℕ) (ha : a < K) (hb : b < K) :
    ∑ j ∈ range (K*K), W16M v U (sqPair a b) j * vecTensor x w j =
      x a * w b + (∑ c ∈ range K, W16P v a c * x c) *
        (∑ d ∈ range K, (U b d - kronecker b d) * w d) := by
  rw [W16_reidx]
  simp only [W16M, W16_unpair_pair, W16_kron_pair, vecTensor]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · have e : ∀ c d, kronecker a c * kronecker b d * (x c * w d) =
        if b = d then (if a = c then x c * w d else 0) else 0 := by
      intro c d; unfold kronecker; split_ifs <;> ring
    simp [e, Finset.sum_ite_eq, ha, hb]
  · rw [Finset.sum_mul_sum]; apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _; ring

theorem W16_Pv (v : NonzeroFinVec) (K : ℕ) (hK : v.bound ≤ K) (a : ℕ) (x : ℕ → ℂ) :
    ∑ c ∈ range K, W16P v a c * x c =
      v.val a / (W16nv v : ℂ) * innerProd v.bound v.val x := by
  unfold innerProd
  rw [W16_sumC, Finset.mul_sum]
  rw [W16_trunc (f := fun c => W16P v a c * x c) (M := v.bound)
    (fun c hc => by rw [W16_P_zero_right v a c hc, zero_mul]) hK]
  apply Finset.sum_congr rfl; intro c _; unfold W16P; ring

theorem W16_inner_self (v : NonzeroFinVec) : innerProd v.bound v.val v.val = (W16nv v : ℂ) := by
  unfold innerProd W16nv
  rw [W16_sumC, Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro c _; rw [Complex.normSq_eq_conj_mul_self]

theorem W16_c1 : ∀ (v : NonzeroFinVec) (U : UInf) (w y : ℕ → ℂ), OpApply U w y →
    OpApply (W16act (cpMk v) U) (vecTensor v.val w) (vecTensor v.val y) := by
  intro v U w y h
  obtain ⟨N₀, hN⟩ := W16_op_mono U w y h
  obtain ⟨NU, hsU, -, -⟩ := U.2
  have hK1 : v.bound ≤ max v.bound (max N₀ NU) := le_max_left _ _
  have hK2 : N₀ ≤ max v.bound (max N₀ NU) := by omega
  have hK3 : NU ≤ max v.bound (max N₀ NU) := by omega
  generalize max v.bound (max N₀ NU) = K at hK1 hK2 hK3
  refine ⟨K * K, W16_M_supp v U.1 K hK1 (fun i j h => hsU i j (by omega)), fun i => ?_⟩
  show vecTensor v.val y i = if i < K * K then sumC (K * K)
    (fun j => W16M v U.1 i j * vecTensor v.val w j) else vecTensor v.val w i
  rw [W16_sumC]
  obtain ⟨a, b, rfl⟩ : ∃ a b, i = sqPair a b := ⟨_, _, (W16_pair_unpair i).symm⟩
  split_ifs with hi
  · obtain ⟨ha, hb⟩ := (W16_pair_lt K a b).1 hi
    rw [W16_M_tensor v U.1 K v.val w a b ha hb, W16_Pv v K hK1, W16_inner_self]
    simp only [vecTensor, W16_unpair_pair]
    rw [hN K hK2 b, if_pos hb]
    have e : ∑ d ∈ range K, (U.1 b d - kronecker b d) * w d =
        ∑ d ∈ range K, U.1 b d * w d - w b := by
      simp only [sub_mul, Finset.sum_sub_distrib]; congr 1
      simp [kronecker, Finset.sum_ite_eq, hb]
    rw [e]
    have := W16_nv_ne v
    field_simp
    ring
  · simp only [vecTensor, W16_unpair_pair]
    have : ¬ (a < K ∧ b < K) := fun h' => hi ((W16_pair_lt K a b).2 h')
    by_cases ha : a < K
    · rw [hN K hK2 b, if_neg (by omega)]
    · rw [v.support a (by omega)]; ring

theorem W16_c2 : ∀ (v : NonzeroFinVec) (U : UInf) (u w : ℕ → ℂ),
    innerProd v.bound v.val u = 0 →
    OpApply (W16act (cpMk v) U) (vecTensor u w) (vecTensor u w) := by
  intro v U u w hu
  obtain ⟨NU, hsU, -, -⟩ := U.2
  have hK1 : v.bound ≤ max v.bound NU := le_max_left _ _
  have hK3 : NU ≤ max v.bound NU := le_max_right _ _
  generalize max v.bound NU = K at hK1 hK3
  refine ⟨K * K, W16_M_supp v U.1 K hK1 (fun i j h => hsU i j (by omega)), fun i => ?_⟩
  show vecTensor u w i = if i < K * K then sumC (K * K)
    (fun j => W16M v U.1 i j * vecTensor u w j) else vecTensor u w i
  rw [W16_sumC]
  obtain ⟨a, b, rfl⟩ : ∃ a b, i = sqPair a b := ⟨_, _, (W16_pair_unpair i).symm⟩
  split_ifs with hi
  · obtain ⟨ha, hb⟩ := (W16_pair_lt K a b).1 hi
    rw [W16_M_tensor v U.1 K u w a b ha hb, W16_Pv v K hK1, hu]
    simp only [vecTensor, W16_unpair_pair]
    ring
  · rfl

theorem W16_det (v : NonzeroFinVec) (U : UInf) (M₁ M₂ : UInf)
    (h1 : ∀ (w y : ℕ → ℂ), OpApply U w y → OpApply M₁ (vecTensor v.val w) (vecTensor v.val y))
    (h2 : ∀ (u w : ℕ → ℂ), innerProd v.bound v.val u = 0 → OpApply M₁ (vecTensor u w) (vecTensor u w))
    (h1' : ∀ (w y : ℕ → ℂ), OpApply U w y → OpApply M₂ (vecTensor v.val w) (vecTensor v.val y))
    (h2' : ∀ (u w : ℕ → ℂ), innerProd v.bound v.val u = 0 → OpApply M₂ (vecTensor u w) (vecTensor u w)) :
    M₁ = M₂ := by
  apply Subtype.ext; funext i j
  obtain ⟨c, d, rfl⟩ : ∃ c d, j = sqPair c d := ⟨_, _, (W16_pair_unpair j).symm⟩
  obtain ⟨ed, hed⟩ : ∃ ed : ℕ → ℂ, ∀ k, ed k = kronecker k d := ⟨_, fun k => rfl⟩
  obtain ⟨NU, hsU, -, -⟩ := U.2
  obtain ⟨y, hyd⟩ : ∃ y : ℕ → ℂ, ∀ i, y i = if i < NU then sumC NU (fun j => U.1 i j * ed j) else ed i :=
    ⟨_, fun i => rfl⟩
  have hy : OpApply U ed y := ⟨NU, hsU, hyd⟩
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = starRingEnd ℂ (v.val c) / (W16nv v : ℂ) := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u : ℕ → ℂ, ∀ k, u k = kronecker k c - α * v.val k := ⟨_, fun k => rfl⟩
  have hu : innerProd v.bound v.val u = 0 := by
    have e0 : innerProd v.bound v.val u = innerProd v.bound v.val (fun k => kronecker k c) -
        α * innerProd v.bound v.val v.val := by
      unfold innerProd; simp only [W16_sumC, hud, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    rw [e0, W16_inner_self, hα]
    have e1 : innerProd v.bound v.val (fun k => kronecker k c) = starRingEnd ℂ (v.val c) := by
      unfold innerProd
      simp only [W16_sumC, kronecker, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_range]
      split_ifs with hc
      · rfl
      · rw [v.support c (by omega), map_zero]
    rw [e1]
    have := W16_nv_ne v
    field_simp
    ring
  have hej : vecTensor (fun k => kronecker k c) ed = fun k => kronecker k (sqPair c d) := by
    funext k
    obtain ⟨a, b, rfl⟩ : ∃ a b, k = sqPair a b := ⟨_, _, (W16_pair_unpair k).symm⟩
    simp only [vecTensor, W16_unpair_pair, hed, W16_kron_pair]
  have hdec : (fun k => α * vecTensor v.val ed k + vecTensor u ed k) =
      vecTensor (fun k => kronecker k c) ed := by
    funext k; simp only [vecTensor, hud]; ring
  have hM : ∀ M : UInf,
      (∀ (w y : ℕ → ℂ), OpApply U w y → OpApply M (vecTensor v.val w) (vecTensor v.val y)) →
      (∀ (u w : ℕ → ℂ), innerProd v.bound v.val u = 0 → OpApply M (vecTensor u w) (vecTensor u w)) →
      M.1 i (sqPair c d) = α * vecTensor v.val y i + vecTensor u ed i := by
    intro M hA hB
    have := W16_op_lin M α _ _ _ _ (hA ed y hy) (hB u ed hu)
    rw [hdec, hej] at this
    exact (W16_op_col M _ _ this i).symm
  rw [hM M₁ h1 h2, hM M₂ h1' h2']

def W16Pσ (L : ℕ) (σ : ℕ → ℕ) : Matrix (Fin L) (Fin L) ℂ :=
  fun i j => if (i : ℕ) = σ j then 1 else 0

theorem W16_conj_perm (L : ℕ) (σ : ℕ → ℕ) (hσ : ∀ x, σ (σ x) = x) (hL : ∀ x, x < L → σ x < L)
    (A : Matrix (Fin L) (Fin L) ℂ) (i j : Fin L) :
    (W16Pσ L σ * A * W16Pσ L σ) i j = A ⟨σ i, hL i i.2⟩ ⟨σ j, hL j j.2⟩ := by
  have hA : ∀ k, (W16Pσ L σ * A) i k = A ⟨σ i, hL i i.2⟩ k := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨σ i, hL i i.2⟩]
    · simp [W16Pσ, hσ]
    · intro m _ hm
      simp only [W16Pσ]
      rw [if_neg, zero_mul]
      intro h; apply hm; apply Fin.ext; show (m : ℕ) = σ i; rw [h, hσ]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply]
  simp only [hA]
  rw [Finset.sum_eq_single ⟨σ j, hL j j.2⟩]
  · simp [W16Pσ]
  · intro m _ hm
    simp only [W16Pσ]
    rw [if_neg, mul_zero]
    intro h; exact hm (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem W16_Pσ_herm (L : ℕ) (σ : ℕ → ℕ) (hσ : ∀ x, σ (σ x) = x) :
    (W16Pσ L σ)ᴴ = W16Pσ L σ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, W16Pσ]
  by_cases h : (j : ℕ) = σ i
  · rw [if_pos h, if_pos (by rw [h, hσ])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', hσ]))]; simp

theorem W16_Pσ_sq (L : ℕ) (σ : ℕ → ℕ) (hσ : ∀ x, σ (σ x) = x) (hL : ∀ x, x < L → σ x < L) :
    W16Pσ L σ * W16Pσ L σ = 1 := by
  ext i j
  have := W16_conj_perm L σ hσ hL 1 i j
  rw [Matrix.mul_one] at this
  rw [this, Matrix.one_apply, Matrix.one_apply]
  by_cases e : i = j
  · subst e; simp
  · rw [if_neg, if_neg e]
    intro h
    apply e; apply Fin.ext
    have h' := congrArg (fun x : Fin L => σ (x : ℕ)) h
    simp only [hσ] at h'
    exact h'

noncomputable def W16z (t : ℝ) : ℂ := Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)
noncomputable def W16α (t : ℝ) : ℂ := (1 + W16z t) / 2
noncomputable def W16β (t : ℝ) : ℂ := (1 - W16z t) / 2

theorem W16_z_norm (t : ℝ) : W16z t * starRingEnd ℂ (W16z t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, W16z, Complex.norm_exp_ofReal_mul_I]; norm_num

theorem W16_ab1 (t : ℝ) : W16α t * star (W16α t) + W16β t * star (W16β t) = 1 := by
  have h := W16_z_norm t
  simp only [← starRingEnd_apply, W16α, W16β, map_div₀, map_add, map_sub, map_one, map_ofNat]
  linear_combination (1/2 : ℂ) * h

theorem W16_ab2 (t : ℝ) : W16α t * star (W16β t) + W16β t * star (W16α t) = 0 := by
  have h := W16_z_norm t
  simp only [← starRingEnd_apply, W16α, W16β, map_div₀, map_add, map_sub, map_one, map_ofNat]
  linear_combination (-1/2 : ℂ) * h

noncomputable def W16Q (L : ℕ) (σ : ℕ → ℕ) (t : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  W16α t • (1 : Matrix (Fin L) (Fin L) ℂ) + W16β t • W16Pσ L σ

theorem W16_Q_unit (L : ℕ) (σ : ℕ → ℕ) (hσ : ∀ x, σ (σ x) = x) (hL : ∀ x, x < L → σ x < L)
    (t : ℝ) : W16Q L σ t ∈ Matrix.unitaryGroup (Fin L) ℂ := by
  have hP := W16_Pσ_herm L σ hσ
  have hPP := W16_Pσ_sq L σ hσ hL
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold W16Q
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hP]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hPP,
    smul_add, smul_smul]
  have e1 := W16_ab1 t
  have e2 := W16_ab2 t
  calc _ = (star (W16α t) * W16α t + star (W16β t) * W16β t) • (1 : Matrix (Fin L) (Fin L) ℂ) +
        (star (W16α t) * W16β t + star (W16β t) * W16α t) • W16Pσ L σ := by
          rw [add_smul, add_smul]; abel
    _ = 1 := by
      rw [show star (W16α t) * W16α t + star (W16β t) * W16β t = 1 by linear_combination e1,
        show star (W16α t) * W16β t + star (W16β t) * W16α t = 0 by linear_combination e2,
        one_smul, zero_smul, add_zero]

theorem W16_Q0 (L : ℕ) (σ : ℕ → ℕ) : W16Q L σ 0 = 1 := by
  have hz : W16z 0 = 1 := by simp [W16z]
  simp only [W16Q, W16α, W16β, hz]
  norm_num

theorem W16_Q1 (L : ℕ) (σ : ℕ → ℕ) : W16Q L σ 1 = W16Pσ L σ := by
  have hz : W16z 1 = -1 := by simp [W16z, Complex.exp_pi_mul_I]
  simp only [W16Q, W16α, W16β, hz]
  norm_num

theorem W16_Q_cont (L : ℕ) (σ : ℕ → ℕ) : Continuous (W16Q L σ) := by
  unfold W16Q W16α W16β W16z
  fun_prop

theorem W16_LC (f : ℝ → ℂ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |s - t| < δ →
      Complex.normSq (f s - f t) < ε := by
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨δ, hδ, fun s t hs0 hs1 ht0 ht1 hst => ?_⟩
  have h2 := h s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩ (by rw [Real.dist_eq]; exact hst)
  rw [Complex.dist_eq] at h2
  rw [Complex.normSq_eq_norm_sq]
  have h3 : ‖f s - f t‖ ^ 2 < Real.sqrt ε ^ 2 := by
    have := norm_nonneg (f s - f t); nlinarith
  rwa [Real.sq_sqrt hε.le] at h3

theorem W16_gen (T : ℕ) (pD pE : ℕ → Prop) [DecidablePred pD] [DecidablePred pE] (f g : ℕ → ℕ)
    (h1 : ∀ x, pD x → x < T) (h2 : ∀ y, pE y → y < T)
    (h3 : ∀ x, pD x → pE (f x) ∧ g (f x) = x) (h4 : ∀ y, pE y → pD (g y) ∧ f (g y) = y) :
    ∃ (W : UInf) (γ : ℝ → UInf), IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧
      ∀ V V' : UInf,
        (∀ i j, ¬ pE i ∨ ¬ pE j → V'.1 i j = kronecker i j) →
        (∀ x y, ¬ pD x ∨ ¬ pD y → V.1 x y = kronecker x y) →
        (∀ i j, pE i → pE j → V'.1 i j = V.1 (g i) (g j)) →
        IsConjBy W V' V := by
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ : ℕ → ℕ, ∀ x,
      σ x = if x < T then x + T else if x < T + T then x - T else x := ⟨_, fun x => rfl⟩
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ : ℕ → ℕ, ∀ x, σ x =
      if T ≤ x ∧ x < T + T ∧ pD (x - T) then f (x - T) else if pE x then g x + T else x :=
    ⟨_, fun x => rfl⟩
  have s1 : ∀ x, σ₁ (σ₁ x) = x := by
    intro x; rw [hσ₁ x]; split_ifs <;> rw [hσ₁] <;> split_ifs <;> omega
  have s1L : ∀ x, x < T + T → σ₁ x < T + T := by
    intro x hx; rw [hσ₁ x]; split_ifs <;> omega
  have s2 : ∀ x, σ₂ (σ₂ x) = x := by
    intro x
    by_cases hA : T ≤ x ∧ x < T + T ∧ pD (x - T)
    · have hy := h3 _ hA.2.2
      have hyT := h2 _ hy.1
      rw [hσ₂ x, if_pos hA, hσ₂, if_neg (fun h => absurd h.1 (by omega)), if_pos hy.1, hy.2]
      omega
    · by_cases hE : pE x
      · have hy := h4 _ hE
        have hyT := h1 _ hy.1
        have hB : T ≤ g x + T ∧ g x + T < T + T ∧ pD (g x + T - T) := by
          refine ⟨by omega, by omega, ?_⟩; rw [Nat.add_sub_cancel]; exact hy.1
        rw [hσ₂ x, if_neg hA, if_pos hE, hσ₂, if_pos hB, Nat.add_sub_cancel, hy.2]
      · rw [hσ₂ x, if_neg hA, if_neg hE, hσ₂ x, if_neg hA, if_neg hE]
  have s2L : ∀ x, x < T + T → σ₂ x < T + T := by
    intro x hx
    rw [hσ₂ x]
    split_ifs with hA hE
    · have := h2 _ (h3 _ hA.2.2).1; omega
    · have := h1 _ (h4 _ hE).1; omega
    · exact hx
  have ρE : ∀ y, pE y → σ₁ (σ₂ y) = g y := by
    intro y hy
    have hyT := h2 _ hy
    have hg := h1 _ (h4 _ hy).1
    rw [hσ₂ y, if_neg (fun h => absurd h.1 (by omega)), if_pos hy, hσ₁, if_neg (by omega),
      if_pos (by omega)]
    omega
  have ρD : ∀ y, ¬ pE y → ¬ pD (σ₁ (σ₂ y)) := by
    intro y hy
    by_cases hA : T ≤ y ∧ y < T + T ∧ pD (y - T)
    · have hz := h2 _ (h3 _ hA.2.2).1
      rw [hσ₂ y, if_pos hA, hσ₁, if_pos hz]
      intro h; have := h1 _ h; omega
    · rw [hσ₂ y, if_neg hA, if_neg hy, hσ₁]
      split_ifs with h5 h6
      · intro h; have := h1 _ h; omega
      · intro h; exact hA ⟨by omega, h6, h⟩
      · intro h; have := h1 _ h; omega
  have ρinj : ∀ i j, σ₁ (σ₂ i) = σ₁ (σ₂ j) → i = j := by
    intro i j h
    have h' := congrArg σ₁ h; rw [s1, s1] at h'
    have h'' := congrArg σ₂ h'; rwa [s2, s2] at h''
  let γ : ℝ → UInf := fun t => ⟨W16ext (T + T) (W16Q (T + T) σ₂ t * W16Q (T + T) σ₁ t),
    W16_unit_ext _ _ (mul_mem (W16_Q_unit _ σ₂ s2 s2L t) (W16_Q_unit _ σ₁ s1 s1L t))⟩
  have hγ : ∀ t, (γ t).1 = W16ext (T + T) (W16Q (T + T) σ₂ t * W16Q (T + T) σ₁ t) := fun t => rfl
  refine ⟨γ 1, γ, ⟨⟨T + T, fun t i j h => by rw [hγ]; exact W16_ext_supp _ _ i j h⟩, ?_⟩, ?_, rfl, ?_⟩
  · intro i j ε hε
    by_cases hij : i < T + T ∧ j < T + T
    · have hc : Continuous (fun t => (W16Q (T + T) σ₂ t * W16Q (T + T) σ₁ t)
          ⟨i, hij.1⟩ ⟨j, hij.2⟩) :=
        ((W16_Q_cont _ σ₂).matrix_mul (W16_Q_cont _ σ₁)).matrix_elem _ _
      obtain ⟨δ, hδ, h⟩ := W16_LC _ hc ε hε
      refine ⟨δ, hδ, fun s t hs0 hs1 ht0 ht1 hst => ?_⟩
      have e : ∀ t, (γ t).1 i j = (W16Q (T + T) σ₂ t * W16Q (T + T) σ₁ t) ⟨i, hij.1⟩ ⟨j, hij.2⟩ :=
        fun t => by rw [hγ]; unfold W16ext; rw [dif_pos hij]
      rw [e, e]; exact h s t hs0 hs1 ht0 ht1 hst
    · refine ⟨1, one_pos, fun s t _ _ _ _ _ => ?_⟩
      have e : ∀ t, (γ t).1 i j = kronecker i j := fun t => by
        rw [hγ]; unfold W16ext; rw [dif_neg hij]
      rw [e, e, sub_self, map_zero]; exact hε
  · apply Subtype.ext
    funext i j
    rw [hγ, W16_Q0, W16_Q0, Matrix.mul_one]
    unfold W16ext
    split_ifs with h
    · exact W16_one_kron _ i j h.1 h.2
    · rfl
  · intro V V' hV' hV hVV'
    have hVs : ∀ i j, T + T ≤ i ∨ T + T ≤ j → V.1 i j = kronecker i j := by
      intro i j h
      apply hV
      rcases h with h | h
      · left; intro hd; have := h1 _ hd; omega
      · right; intro hd; have := h1 _ hd; omega
    have hV's : ∀ i j, T + T ≤ i ∨ T + T ≤ j → V'.1 i j = kronecker i j := by
      intro i j h
      apply hV'
      rcases h with h | h
      · left; intro hd; have := h2 _ hd; omega
      · right; intro hd; have := h2 _ hd; omega
    have hVu := W16_unit_blk V.1 V.2 (T + T) (T + T) hVs le_rfl
    have hW : W16blk (T + T) (γ 1).1 = W16Pσ (T + T) σ₂ * W16Pσ (T + T) σ₁ := by
      rw [hγ, W16_blk_ext, W16_Q1, W16_Q1]
    have hWu : W16blk (T + T) (γ 1).1 ∈ Matrix.unitaryGroup (Fin (T + T)) ℂ := by
      rw [hγ, W16_blk_ext]; exact mul_mem (W16_Q_unit _ σ₂ s2 s2L 1) (W16_Q_unit _ σ₁ s1 s1L 1)
    let M : UInf := ⟨W16ext (T + T) (W16blk (T + T) (γ 1).1 * W16blk (T + T) V.1),
      W16_unit_ext _ _ (mul_mem hWu hVu)⟩
    have hM : M.1 = W16ext (T + T) (W16blk (T + T) (γ 1).1 * W16blk (T + T) V.1) := rfl
    refine ⟨M, W16_prod_of (T + T) _ _ _ ?_ ?_, W16_prod_of (T + T) _ _ _ ?_ ?_⟩
    · intro i j h
      exact ⟨by rw [hγ]; exact W16_ext_supp _ _ i j h, hVs i j h,
        by rw [hM]; exact W16_ext_supp _ _ i j h⟩
    · rw [hM]; exact (W16_blk_ext _ _).symm
    · intro i j h
      refine ⟨by rw [hM]; exact W16_ext_supp _ _ i j h, ?_, hV's i j h⟩
      show adjoint (γ 1).1 i j = kronecker i j
      exact W16_adj_supp _ _ (fun a b h' => by rw [hγ]; exact W16_ext_supp _ _ a b h') i j h
    · show W16blk (T + T) M.1 * W16blk (T + T) (adjoint (γ 1).1) = W16blk (T + T) V'.1
      rw [hM, W16_blk_ext, W16_blk_adj, hW, Matrix.conjTranspose_mul, W16_Pσ_herm _ σ₁ s1,
        W16_Pσ_herm _ σ₂ s2]
      have e : W16Pσ (T + T) σ₂ * W16Pσ (T + T) σ₁ * W16blk (T + T) V.1 *
          (W16Pσ (T + T) σ₁ * W16Pσ (T + T) σ₂) =
          W16Pσ (T + T) σ₂ * (W16Pσ (T + T) σ₁ * W16blk (T + T) V.1 * W16Pσ (T + T) σ₁) *
            W16Pσ (T + T) σ₂ := by
        simp only [Matrix.mul_assoc]
      rw [e]
      ext i j
      rw [W16_conj_perm _ σ₂ s2 s2L, W16_conj_perm _ σ₁ s1 s1L]
      simp only [W16blk]
      by_cases hij : pE i ∧ pE j
      · rw [ρE _ hij.1, ρE _ hij.2, hVV' _ _ hij.1 hij.2]
      · have hn : ¬ pE i ∨ ¬ pE j := by tauto
        rw [hV' _ _ hn]
        rw [hV _ _ (by rcases hn with h | h; exact Or.inl (ρD _ h); exact Or.inr (ρD _ h))]
        unfold kronecker
        by_cases e : (i : ℕ) = j
        · rw [if_pos e, if_pos (by rw [e])]
        · rw [if_neg e, if_neg (fun h => e (ρinj _ _ h))]

theorem W16_kron_symm (a b : ℕ) : kronecker a b = kronecker b a := by
  unfold kronecker
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem W16_c7 : ∀ N : Nat, ∃ (W : UInf) (γ : ℝ → UInf),
    IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧
    ∀ U : UInf, (∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j) →
      IsConjBy W (W16act cpBase U) U := by
  intro N
  have hNN : N ≤ N * N := Nat.le_mul_self N
  obtain ⟨W, γ, hγ, h0, h1, hc⟩ := W16_gen (N * N) (fun x => x < N)
    (fun y => (sqUnpair y).1 = 0 ∧ (sqUnpair y).2 < N) (fun x => sqPair 0 x)
    (fun y => (sqUnpair y).2)
    (fun x hx => by omega)
    (fun y hy => by
      try simp only at hy ⊢
      have e := W16_pair_unpair y
      rw [hy.1] at e
      rw [← e]
      exact (W16_pair_lt N 0 _).2 ⟨by omega, hy.2⟩)
    (fun x hx => by
      try simp only at hx ⊢
      rw [W16_unpair_pair]
      exact ⟨⟨rfl, hx⟩, rfl⟩)
    (fun y hy => by
      try simp only at hy ⊢
      refine ⟨hy.2, ?_⟩
      have e := W16_pair_unpair y
      rw [hy.1] at e
      exact e)
  obtain ⟨e₀, he₀, hv₀, hb₀⟩ : ∃ e : NonzeroFinVec, cpBase = cpMk e ∧
      e.val = (fun k => kronecker k 0) ∧ e.bound = 1 := ⟨_, rfl, rfl, rfl⟩
  have hnv : W16nv e₀ = 1 := by
    unfold W16nv; rw [hb₀, hv₀]; simp [kronecker]
  have hP : ∀ a c, W16P e₀ a c = kronecker a 0 * kronecker c 0 := by
    intro a c
    unfold W16P
    rw [hnv, hv₀]
    simp only [W16_kron_conj, Complex.ofReal_one, div_one]
    rw [W16_kron_symm 0 c]
  refine ⟨W, γ, hγ, h0, h1, fun U hU => ?_⟩
  rw [he₀]
  refine hc U _ ?_ (fun x y h => hU x y (by omega)) ?_
  · intro i j h
    show W16M e₀ U.1 i j = kronecker i j
    unfold W16M
    rw [hP]
    rcases h with h | h
    · by_cases ha : (sqUnpair i).1 = 0
      · have hb : N ≤ (sqUnpair i).2 := by
          by_contra hc'; exact h ⟨ha, by omega⟩
        rw [hU _ _ (Or.inl hb)]; ring
      · unfold kronecker; rw [if_neg ha]; ring
    · by_cases ha : (sqUnpair j).1 = 0
      · have hb : N ≤ (sqUnpair j).2 := by
          by_contra hc'; exact h ⟨ha, by omega⟩
        rw [hU _ _ (Or.inr hb)]; ring
      · unfold kronecker; rw [if_neg ha]; ring
  · intro i j hi hj
    show W16M e₀ U.1 i j = U.1 (sqUnpair i).2 (sqUnpair j).2
    have ei := W16_pair_unpair i
    have ej := W16_pair_unpair j
    rw [hi.1] at ei
    rw [hj.1] at ej
    obtain ⟨b, hb⟩ : ∃ b, (sqUnpair i).2 = b := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, (sqUnpair j).2 = d := ⟨_, rfl⟩
    rw [hb] at ei
    rw [hd] at ej
    rw [hb, hd, ← ei, ← ej]
    simp only [W16M, W16_unpair_pair, W16_kron_pair, hP]
    simp only [kronecker, if_true]
    ring

theorem W16_nv_tensor (u v : NonzeroFinVec) : W16nv (tensorFinVec u v) = W16nv u * W16nv v := by
  show ∑ k ∈ range (max u.bound v.bound * max u.bound v.bound),
    Complex.normSq (vecTensor u.val v.val k) = W16nv u * W16nv v
  rw [W16_reidx]
  simp only [vecTensor, W16_unpair_pair, Complex.normSq_mul]
  rw [← W16_nv_ext u _ (le_max_left _ _), ← W16_nv_ext v _ (le_max_right _ _), Finset.sum_mul_sum]

theorem W16_P_tensor (u v : NonzeroFinVec) (a b a' b' : ℕ) :
    W16P (tensorFinVec u v) (sqPair a b) (sqPair a' b') = W16P u a a' * W16P v b b' := by
  unfold W16P
  rw [W16_nv_tensor]
  show vecTensor u.val v.val (sqPair a b) * starRingEnd ℂ (vecTensor u.val v.val (sqPair a' b')) /
    ((W16nv u * W16nv v : ℝ) : ℂ) = _
  simp only [vecTensor, W16_unpair_pair, map_mul, Complex.ofReal_mul]
  ring

theorem W16_E1 (u v : NonzeroFinVec) (U : ℕ → ℕ → ℂ) (a b c a' b' c' : ℕ) :
    W16M u (W16M v U) (sqPair a (sqPair b c)) (sqPair a' (sqPair b' c')) =
      kronecker a a' * (kronecker b b' * kronecker c c') +
        W16P u a a' * W16P v b b' * (U c c' - kronecker c c') := by
  simp only [W16M, W16_unpair_pair, W16_kron_pair]; ring

theorem W16_E2 (u v : NonzeroFinVec) (U : ℕ → ℕ → ℂ) (a b c a' b' c' : ℕ) :
    W16M (tensorFinVec u v) U (sqPair (sqPair a b) c) (sqPair (sqPair a' b') c') =
      kronecker a a' * (kronecker b b' * kronecker c c') +
        W16P u a a' * W16P v b b' * (U c c' - kronecker c c') := by
  simp only [W16M, W16_unpair_pair, W16_kron_pair, W16_P_tensor]; ring

theorem W16_Z (u v : NonzeroFinVec) (U : ℕ → ℕ → ℂ) (N : ℕ) (hu : u.bound ≤ N) (hv : v.bound ≤ N)
    (hU : ∀ i j, N ≤ i ∨ N ≤ j → U i j = kronecker i j) (a b c a' b' c' : ℕ)
    (h : ¬ (a < N ∧ b < N ∧ c < N) ∨ ¬ (a' < N ∧ b' < N ∧ c' < N)) :
    W16P u a a' * W16P v b b' * (U c c' - kronecker c c') = 0 := by
  rcases h with h | h
  · by_cases ha : a < N
    · by_cases hb : b < N
      · have hc : N ≤ c := by by_contra hc; exact h ⟨ha, hb, by omega⟩
        rw [hU c c' (Or.inl hc), sub_self, mul_zero]
      · rw [W16_P_zero_left v b b' (by omega)]; ring
    · rw [W16_P_zero_left u a a' (by omega)]; ring
  · by_cases ha : a' < N
    · by_cases hb : b' < N
      · have hc : N ≤ c' := by by_contra hc; exact h ⟨ha, hb, by omega⟩
        rw [hU c c' (Or.inr hc), sub_self, mul_zero]
      · rw [W16_P_zero_right v b b' (by omega)]; ring
    · rw [W16_P_zero_right u a a' (by omega)]; ring

theorem W16_c8 : ∀ N : Nat, ∃ (W : UInf) (γ : ℝ → UInf),
    IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧
    ∀ (u v : NonzeroFinVec) (U : UInf),
      u.bound ≤ N → v.bound ≤ N →
      (∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j) →
      IsConjBy W (W16act (cpMk u) (W16act (cpMk v) U)) (W16act (cpMul (cpMk u) (cpMk v)) U) := by
  intro N
  have hNN : N ≤ N * N := Nat.le_mul_self N
  obtain ⟨W, γ, hγ, h0, h1, hc⟩ := W16_gen ((N * N) * (N * N))
    (fun x => (sqUnpair (sqUnpair x).1).1 < N ∧ (sqUnpair (sqUnpair x).1).2 < N ∧
      (sqUnpair x).2 < N)
    (fun y => (sqUnpair y).1 < N ∧ (sqUnpair (sqUnpair y).2).1 < N ∧
      (sqUnpair (sqUnpair y).2).2 < N)
    (fun x => sqPair (sqUnpair (sqUnpair x).1).1 (sqPair (sqUnpair (sqUnpair x).1).2 (sqUnpair x).2))
    (fun y => sqPair (sqPair (sqUnpair y).1 (sqUnpair (sqUnpair y).2).1) (sqUnpair (sqUnpair y).2).2)
    (fun x hx => by
      try simp only at hx ⊢
      obtain ⟨p, c, rfl⟩ : ∃ p c, x = sqPair p c := ⟨_, _, (W16_pair_unpair x).symm⟩
      obtain ⟨a, b, rfl⟩ : ∃ a b, p = sqPair a b := ⟨_, _, (W16_pair_unpair p).symm⟩
      simp only [W16_unpair_pair] at hx
      exact (W16_pair_lt (N * N) _ _).2 ⟨(W16_pair_lt N _ _).2 ⟨hx.1, hx.2.1⟩, by omega⟩)
    (fun y hy => by
      try simp only at hy ⊢
      obtain ⟨a, q, rfl⟩ : ∃ a q, y = sqPair a q := ⟨_, _, (W16_pair_unpair y).symm⟩
      obtain ⟨b, c, rfl⟩ : ∃ b c, q = sqPair b c := ⟨_, _, (W16_pair_unpair q).symm⟩
      simp only [W16_unpair_pair] at hy
      exact (W16_pair_lt (N * N) _ _).2 ⟨by omega, (W16_pair_lt N _ _).2 ⟨hy.2.1, hy.2.2⟩⟩)
    (fun x hx => by
      try simp only at hx ⊢
      obtain ⟨p, c, rfl⟩ : ∃ p c, x = sqPair p c := ⟨_, _, (W16_pair_unpair x).symm⟩
      obtain ⟨a, b, rfl⟩ : ∃ a b, p = sqPair a b := ⟨_, _, (W16_pair_unpair p).symm⟩
      simp only [W16_unpair_pair] at hx ⊢
      exact ⟨hx, trivial⟩)
    (fun y hy => by
      try simp only at hy ⊢
      obtain ⟨a, q, rfl⟩ : ∃ a q, y = sqPair a q := ⟨_, _, (W16_pair_unpair y).symm⟩
      obtain ⟨b, c, rfl⟩ : ∃ b c, q = sqPair b c := ⟨_, _, (W16_pair_unpair q).symm⟩
      simp only [W16_unpair_pair] at hy ⊢
      exact ⟨hy, trivial⟩)
  refine ⟨W, γ, hγ, h0, h1, fun u v U hu hv hU => hc _ _ ?_ ?_ ?_⟩
  · intro i j h
    show W16M u (W16M v U.1) i j = kronecker i j
    obtain ⟨a, q, rfl⟩ : ∃ a q, i = sqPair a q := ⟨_, _, (W16_pair_unpair i).symm⟩
    obtain ⟨b, c, rfl⟩ : ∃ b c, q = sqPair b c := ⟨_, _, (W16_pair_unpair q).symm⟩
    obtain ⟨a', q', rfl⟩ : ∃ a q, j = sqPair a q := ⟨_, _, (W16_pair_unpair j).symm⟩
    obtain ⟨b', c', rfl⟩ : ∃ b c, q' = sqPair b c := ⟨_, _, (W16_pair_unpair q').symm⟩
    simp only [W16_unpair_pair] at h
    rw [W16_E1, W16_Z u v U.1 N hu hv hU _ _ _ _ _ _ h, add_zero, W16_kron_pair, W16_kron_pair]
  · intro x y h
    show W16M (tensorFinVec u v) U.1 x y = kronecker x y
    obtain ⟨p, c, rfl⟩ : ∃ p c, x = sqPair p c := ⟨_, _, (W16_pair_unpair x).symm⟩
    obtain ⟨a, b, rfl⟩ : ∃ a b, p = sqPair a b := ⟨_, _, (W16_pair_unpair p).symm⟩
    obtain ⟨p', c', rfl⟩ : ∃ p c, y = sqPair p c := ⟨_, _, (W16_pair_unpair y).symm⟩
    obtain ⟨a', b', rfl⟩ : ∃ a b, p' = sqPair a b := ⟨_, _, (W16_pair_unpair p').symm⟩
    simp only [W16_unpair_pair] at h
    rw [W16_E2, W16_Z u v U.1 N hu hv hU _ _ _ _ _ _ h, add_zero, W16_kron_pair, W16_kron_pair]
    ring
  · intro i j hi hj
    show W16M u (W16M v U.1) i j = W16M (tensorFinVec u v) U.1 _ _
    obtain ⟨a, q, rfl⟩ : ∃ a q, i = sqPair a q := ⟨_, _, (W16_pair_unpair i).symm⟩
    obtain ⟨b, c, rfl⟩ : ∃ b c, q = sqPair b c := ⟨_, _, (W16_pair_unpair q).symm⟩
    obtain ⟨a', q', rfl⟩ : ∃ a q, j = sqPair a q := ⟨_, _, (W16_pair_unpair j).symm⟩
    obtain ⟨b', c', rfl⟩ : ∃ b c, q' = sqPair b c := ⟨_, _, (W16_pair_unpair q').symm⟩
    simp only [W16_unpair_pair]
    rw [W16_E1, W16_E2]

end OMA.S_mo_205922

open OMA.S_mo_205922

theorem OMA.solution : type_of% @OMA.S_mo_205922.main := by
  refine ⟨W16act, W16_c1, W16_c2, ?_, W16_c4, W16_c5, W16_c6, W16_c7, W16_c8⟩
  intro act' h1 h2
  funext x U
  induction x using Quotient.inductionOn with
  | h v => exact W16_det v U _ _ (h1 v U) (h2 v U) (W16_c1 v U) (W16_c2 v U)
