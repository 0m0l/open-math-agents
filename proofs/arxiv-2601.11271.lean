import OMAStatements.S_arxiv_2601_11271
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2601_11271

def F (N M : ℤ) (A B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range A ×ˢ Finset.range B).filter
    (fun xy => (xy.1 : ℤ) + 2 * (xy.2 : ℤ) ≤ N ∧ (xy.1 : ℤ) + (xy.2 : ℤ) ≤ M)

lemma w_eq (N M : ℤ) (A B : ℕ) (hA : M < A) (hB : N < B) : wGSp4 N M = (F N M A B).card := by
  unfold wGSp4
  split_ifs with h
  · symm
    rw [Finset.card_eq_zero, F, Finset.filter_eq_empty_iff]
    intro x _
    omega
  · congr 1
    ext ⟨x, y⟩
    change (x, y) ∈ Finset.filter _ (Finset.range _ ×ˢ Finset.range _) ↔ _
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega

lemma diff (N M : ℤ) (hN : 0 ≤ N) (hM : 0 ≤ M) :
    (wGSp4 N M : ℤ) - (wGSp4 (N-1) M : ℤ) = ((N/2 + 1 - max 0 (N - M)).toNat : ℤ) := by
  set A := M.toNat + 1 with hA
  set B := N.toNat + 1 with hB
  rw [w_eq N M A B (by omega) (by omega), w_eq (N-1) M A B (by omega) (by omega)]
  let I := Finset.Ico (max 0 (N - M)).toNat (N/2+1).toNat
  let f : ℕ → ℕ × ℕ := fun y => ((N - 2 * (y:ℤ)).toNat, y)
  have h : F N M A B = F (N-1) M A B ∪ I.image f := by
    ext ⟨x, y⟩
    simp only [F, I, f, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hc : (x:ℤ) + 2 * y = N
      · right
        exact ⟨y, by omega, by omega, rfl⟩
      · left; omega
    · rintro (h | ⟨z, hz, h1, rfl⟩) <;> omega
  have hd : Disjoint (F (N-1) M A B) (I.image f) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [F, I, f, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at h1 h2
    obtain ⟨z, hz, h3, rfl⟩ := h2
    omega
  rw [h, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective]
  · simp only [I, Nat.card_Ico]
    omega
  · intro a b hab
    exact (Prod.mk.inj hab).2

lemma sumf (N M : ℤ) (hN : 0 ≤ N) (hM : 0 ≤ M) :
    (wGSp4 N M : ℤ) = ∑ x ∈ Finset.range (M.toNat+1), ((min ((N - x) / 2) (M - x) + 1).toNat : ℤ) := by
  rw [w_eq N M (M.toNat+1) (N.toNat+1) (by omega) (by omega), F, Finset.card_filter,
    Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  rw [Finset.sum_boole]
  have : (Finset.range (N.toNat+1)).filter (fun y : ℕ => (x:ℤ) + 2 * (y:ℤ) ≤ N ∧ (x:ℤ) + (y:ℤ) ≤ M)
      = Finset.range (min ((N - x) / 2) (M - x) + 1).toNat := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]


end OMA_H_S

open OMA.S_arxiv_2601_11271 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_11271.main := by
  have d1 : ∀ (N M : ℤ), 0 ≤ M → M < N → N ≤ 2 * M + 2 →
      (wGSp4 N M : ℤ) - (wGSp4 (N - 1) M : ℤ) = N / 2 - (N - M - 1) := by
    intro N M h1 h2 h3
    rw [OMA_H_S.diff N M (by omega) h1]
    omega
  have d2 : ∀ (N M : ℤ), 0 ≤ N → N ≤ M →
      (wGSp4 N M : ℤ) - (wGSp4 (N - 1) M : ℤ) = N / 2 + 1 := by
    intro N M h1 h2
    rw [OMA_H_S.diff N M h1 (by omega)]
    omega
  have hC : ∀ (p a b : ℤ), inC0 p (a, b) ↔ 0 ≤ b ∧ b ≤ a ∧ a + b ≤ p - 4 := by
    intro p a b
    simp only [inC0, rho, pairAlpha, pairBeta, pairAlphaBeta, pairTwoAlphaBeta, Prod.mk_add_mk]
    omega
  have hL : ∀ (p a b : ℤ),
      lam1 p (a, b) = (p - b - 3, p - a - 3) ∧
      lam2 p (a, b) = (p + b - 1, p - a - 3) ∧
      lam1' p (a, b) = (p - a - 4, p - b - 2) ∧
      lam2' p (a, b) = (p - a - 4, p + b) ∧
      mu2 p (a, b) = (p + b - 1, a - p + 1) ∧
      mu2 p (a, b) = affRefl alpha pairAlpha 1 p (a, b) := by
    intro p a b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [lam1, lam2, lam1', lam2', mu2, affRefl, alpha, beta, rho, pairAlpha, pairBeta,
        pairAlphaBeta, pairTwoAlphaBeta, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring
  refine ⟨hC, hL, ?_, ?_, d1, d2, ?_⟩
  · intro N M h1 h2
    rw [OMA_H_S.sumf N M (by omega) h1]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    omega
  · intro N M h1 h2
    rw [OMA_H_S.sumf N M h1 (by omega)]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.range (N.toNat+1)) (s₂ := Finset.range (M.toNat+1))]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      omega
    · exact Finset.range_mono (by omega)
    · intro x _ hx
      rw [Finset.mem_range] at hx
      omega
  · intro p a b h
    rw [hC] at h
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := hL p a b
    have ha : ((a, b) : Wt) + alpha = (a+1, b-1) := by
      simp only [alpha, Prod.mk_add_mk, Prod.mk.injEq, true_and]
      ring
    have W : ∀ (x y u v N M : ℤ), x - u = N → y - v = 2 * M - N →
        wVer (x, y) (u, v) = (wGSp4 N M : ℤ) := by
      intro x y u v N M h1 h2
      unfold wVer coeffN coeffM
      dsimp only
      rw [if_pos (by omega), h1, show (N + (y - v)) / 2 = M by omega]
    have D : ∀ (x y N M : ℤ), x - a = N → y - b = 2 * M - N →
        wVer (x, y) (a, b) - wVer (x, y) ((a, b) + alpha) =
          (wGSp4 N M : ℤ) - (wGSp4 (N-1) M : ℤ) := by
      intro x y N M h1 h2
      rw [ha, W x y a b N M h1 h2, W x y (a+1) (b-1) (N-1) M (by omega) (by omega)]
    have c2 : wVer (lam2 p (a, b)) (a, b) - wVer (lam2 p (a, b)) ((a, b) + alpha) =
        (p + b - a - 1) / 2 - b := by
      rw [e2, D _ _ (p+b-1-a) (p-a-2) (by ring) (by ring), d1 _ _ (by omega) (by omega) (by omega)]
      omega
    have c1 : wVer (lam1 p (a, b)) (a, b) - wVer (lam1 p (a, b)) ((a, b) + alpha) =
        (p - a - b - 3) / 2 + 1 := by
      rw [e1, D _ _ (p-a-b-3) (p-a-b-3) (by ring) (by ring), d2 _ _ (by omega) (by omega)]
    have key : ∀ M : ℤ, p - 2*a - 4 ≤ M → (wGSp4 (p-2*a-4) M : ℤ) - (wGSp4 (p-2*a-4-1) M : ℤ) =
        if 2 * a ≤ p - 4 then (p - 2 * a - 4) / 2 + 1 else 0 := by
      intro M hM
      split_ifs with hc
      · rw [d2 _ _ (by omega) hM]
      · unfold wGSp4
        rw [if_pos (by omega), if_pos (by omega)]
        simp
    have c3 : wVer (lam1' p (a, b)) (a, b) - wVer (lam1' p (a, b)) ((a, b) + alpha) =
        if 2 * a ≤ p - 4 then (p - 2 * a - 4) / 2 + 1 else 0 := by
      rw [e3, D _ _ (p-2*a-4) (p-a-b-3) (by ring) (by ring), key _ (by omega)]
    have c4 : wVer (lam2' p (a, b)) (a, b) - wVer (lam2' p (a, b)) ((a, b) + alpha) =
        if 2 * a ≤ p - 4 then (p - 2 * a - 4) / 2 + 1 else 0 := by
      rw [e4, D _ _ (p-2*a-4) (p-a-2) (by ring) (by ring), key _ (by omega)]
    have z : ∀ N : ℤ, 0 ≤ N → (wGSp4 N 0 : ℤ) = 1 := by
      intro N hN
      rw [OMA_H_S.sumf N 0 hN le_rfl]
      simp
      omega
    refine ⟨c2, c1, c3, c4, c4.trans c3.symm, ⟨?_, ?_⟩, ?_⟩
    · rw [e5, W _ _ _ _ (p+b-1-a) 0 (by ring) (by ring), z _ (by omega)]
    · rw [e5, ha, W _ _ _ _ (p+b-1-a-1) 0 (by ring) (by ring), z _ (by omega)]
    · unfold wL2Lam0 wL2Lam0Alpha
      omega
