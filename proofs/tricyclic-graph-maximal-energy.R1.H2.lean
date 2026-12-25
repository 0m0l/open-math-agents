import OMAReductions.R_tricyclic_graph_maximal_energy_R1
import Mathlib

/-!
Step H2 of the reduction R1 of `tricyclic-graph-maximal-energy`.

The 2-connected cores with three independent cycles: the Sachs sum over all their cycles and pairs of disjoint
cycles, with trees attached, compared with the value at P_n^{6,6,6}.
-/

section

namespace Bic
open Finset
def rel (n : ℕ) (i j : Fin n) : Prop :=
  (i.val < 6 ∧ j.val = (i.val + 1) % 6) ∨
  (6 ≤ i.val ∧ i.val < 12 ∧ j.val = (i.val - 6 + 1) % 6 + 6) ∨
  (12 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 0 ∧ j.val = 12) ∨ (i.val = 6 ∧ j.val = n - 1)
def P (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (rel n)
def S (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (j + 2) => x * S x (j + 1) + S x j
noncomputable def W {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (x : ℝ) : ℂ := by
  classical
  exact Matrix.det (Matrix.of fun i j : K => if i = j then (x : ℂ) else if G.Adj i j then Complex.I else 0)
inductive Peel {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) : Finset V → Prop
  | base : Peel G K K
  | add {T : Finset V} (w : V) : Peel G K T → w ∉ T → (∀ a ∈ T, ∀ b ∈ T, G.Adj w a → G.Adj w b → a = b) →
      Peel G K (insert w T)
def chainRel {B ι : Type} (k : ι → ℕ) (s t : ι → B) : (B ⊕ Σ i, Fin (k i)) → (B ⊕ Σ i, Fin (k i)) → Prop
  | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
  | .inl a, .inr p => (s p.1 = a ∧ p.2.val = 0) ∨ (t p.1 = a ∧ p.2.val + 1 = k p.1)
  | .inr p, .inr q => p.1 = q.1 ∧ q.2.val = p.2.val + 1
  | .inr _, .inl _ => False
def Chain {B ι : Type} (k : ι → ℕ) (s t : ι → B) : SimpleGraph (B ⊕ Σ i, Fin (k i)) := SimpleGraph.fromRel (chainRel k s t)
abbrev rng {U V : Type} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} (φ : H ↪g G) : Finset V := univ.map φ.toEmbedding
noncomputable def om (r : ℕ) : ℂ := -(-Complex.I) ^ r
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
end
def f2 (r : ℕ) : ℝ := if r % 4 = 2 then 2 else 0
def g2 (r : ℕ) : ℝ := if r % 2 = 1 then 2 else 0
def F (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * (S x 6 + 2) * S x (n - 4) + (S x 6 + 2) ^ 2 * S x (n - 10)
def wn : Fin 4 → ℝ → ℝ
  | 0, x => (40000 * x ^ 2 + 48 ^ 2) * (40000 * x ^ 2 + 62 ^ 2) * (40000 * x ^ 2 + 356 ^ 2) * (40000 * x ^ 2 + 356 ^ 2)
  | 1, x => (40000 * x ^ 2 + 36 ^ 2) * (40000 * x ^ 2 + 53 ^ 2) * (40000 * x ^ 2 + 163 ^ 2) * (40000 * x ^ 2 + 319 ^ 2)
  | 2, x => (40000 * x ^ 2 + 23 ^ 2) * (40000 * x ^ 2 + 49 ^ 2) * (40000 * x ^ 2 + 246 ^ 2) * (40000 * x ^ 2 + 246 ^ 2)
  | 3, x => (1000000 * x ^ 2 + 191 ^ 2) * (1000000 * x ^ 2 + 361 ^ 2) * (1000000 * x ^ 2 + 1803 ^ 2) * (1000000 * x ^ 2 + 1792 ^ 2)
def wd : Fin 4 → ℝ → ℝ
  | 0, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 149 ^ 2) * (40000 * x ^ 2 + 273 ^ 2) * (40000 * x ^ 2 + 401 ^ 2)
  | 1, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 125 ^ 2) * (40000 * x ^ 2 + 135 ^ 2) * (40000 * x ^ 2 + 312 ^ 2)
  | 2, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 142 ^ 2) * (40000 * x ^ 2 + 142 ^ 2) * (40000 * x ^ 2 + 286 ^ 2)
  | 3, x => 1000000 * x ^ 2 * (1000000 * x ^ 2 + 678 ^ 2) * (1000000 * x ^ 2 + 1469 ^ 2) * (1000000 * x ^ 2 + 2001 ^ 2)
def WLeaf : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V) (w z : V) (x : ℝ),
  w ∉ T → z ∈ T → G.Adj w z → (∀ a ∈ T, G.Adj w a → a = z) → W G (insert w T) x = x * W G T x + W G (T.erase z) x
def WIsol : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V) (w : V) (x : ℝ),
  w ∉ T → (∀ a ∈ T, ¬ G.Adj w a) → W G (insert w T) x = x * W G T x
def WEmb : Prop := ∀ (U V : Type) [DecidableEq U] [DecidableEq V] [Fintype U] (H : SimpleGraph U) (G : SimpleGraph V)
  (φ : H ↪g G) (T : Finset U) (x : ℝ), W G (T.map φ.toEmbedding) x = W H T x
def PeelSub : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T U : Finset V),
  Peel G K T → U ⊆ T → Peel G (K ∩ U) U
def Beat (n : ℕ) (A B : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → A x ^ 2 + B x ^ 2 < F n x ^ 2) ∨
  ∃ k : Fin 4, ∀ x : ℝ, 0 < x → wd k x * (A x ^ 2 + B x ^ 2) ≤ wn k x * F n x ^ 2
end Bic

end

section

namespace Tri
open Finset Bic
def rel (n : ℕ) (i j : Fin n) : Prop :=
  (i.val < 6 ∧ j.val = (i.val + 1) % 6) ∨
  (6 ≤ i.val ∧ i.val < 12 ∧ j.val = (i.val - 6 + 1) % 6 + 6) ∨
  (12 ≤ i.val ∧ i.val < 18 ∧ j.val = (i.val - 12 + 1) % 6 + 12) ∨
  (18 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 0 ∧ j.val = 18) ∨ (i.val = 6 ∧ j.val = 18) ∨
  (i.val = 12 ∧ j.val = n - 1)
def P (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (rel n)
abbrev th4 (a b c d : ℕ) := Chain (B := Fin 2) (ι := Fin 4) ![a - 1, b - 1, c - 1, d - 1] (fun _ => 0) (fun _ => 1)
abbrev k9 (a b c d p : ℕ) := Chain (B := Fin 3) (ι := Fin 5) ![a - 1, b - 1, c - 1, d - 1, p - 1] ![0, 0, 0, 0, 1] ![1, 1, 2, 2, 2]
abbrev k13 (a b c d p q : ℕ) :=
  Chain (B := Fin 4) (ι := Fin 6) ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3]
abbrev k14 (l0 l1 l2 l3 l4 l5 : ℕ) :=
  Chain (B := Fin 4) (ι := Fin 6) ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] ![0, 0, 0, 1, 1, 2] ![1, 2, 3, 2, 3, 3]
inductive Con {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) : List ℕ → List (ℕ × ℕ) → Prop
  | th4 (a b c d : ℕ) : 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → 2 ≤ b → (φ : th4 a b c d ↪g G) → rng φ = K →
      Con G K [a + b, a + c, a + d, b + c, b + d, c + d] []
  | k9 (a b c d p : ℕ) : 1 ≤ a → a ≤ b → 2 ≤ b → 1 ≤ c → c ≤ d → 2 ≤ d → 1 ≤ p → (φ : k9 a b c d p ↪g G) → rng φ = K →
      Con G K [a + b, c + d, a + c + p, a + d + p, b + c + p, b + d + p] []
  | k13 (a b c d p q : ℕ) : 1 ≤ a → a ≤ b → 2 ≤ b → 1 ≤ c → c ≤ d → 2 ≤ d → 1 ≤ p → 1 ≤ q → (φ : k13 a b c d p q ↪g G) →
      rng φ = K → Con G K [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q] [(a + b, c + d)]
  | k14 (l0 l1 l2 l3 l4 l5 : ℕ) : 1 ≤ l0 → 1 ≤ l1 → 1 ≤ l2 → 1 ≤ l3 → 1 ≤ l4 → 1 ≤ l5 → (φ : k14 l0 l1 l2 l3 l4 l5 ↪g G) →
      rng φ = K → Con G K [l0 + l1 + l3, l0 + l2 + l4, l1 + l2 + l5, l3 + l4 + l5, l0 + l3 + l5 + l2, l0 + l4 + l5 + l1,
        l1 + l3 + l4 + l2] []
def F (n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + 3 * (S x 6 + 2) * S x (n - 4) + 3 * (S x 6 + 2) ^ 2 * S x (n - 10) + (S x 6 + 2) ^ 3 * S x (n - 16)
    - S x 7 ^ 2 * (S x (n - 12) + (S x 6 + 2) * S x (n - 18))
def conA (l : ℕ) (cyc : List ℕ) (dis : List (ℕ × ℕ)) (n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + S x l * S x (n + 2 - l) + 2 * S x n + S x 4 * S x (n - 4) + (cyc.map fun c => f2 c * S x (n + 2 - c)).sum
    + (dis.map fun p => (f2 p.1 * S x p.2 + f2 p.2 * S x p.1 + f2 p.1 * f2 p.2
      + if (p.1 + p.2) % 4 = 2 then 0 else g2 p.1 * g2 p.2) * S x (n + 2 - p.1 - p.2)).sum
def conB (cyc : List ℕ) (dis : List (ℕ × ℕ)) (n : ℕ) (x : ℝ) : ℝ :=
  (cyc.map fun c => g2 c * S x (n + 2 - c)).sum
    + (dis.map fun p => (g2 p.1 * S x p.2 + g2 p.2 * S x p.1 + f2 p.1 * g2 p.2 + g2 p.1 * f2 p.2) * S x (n + 2 - p.1 - p.2)).sum
def Beat (n : ℕ) (A B : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → A x ^ 2 + B x ^ 2 < F n x ^ 2) ∨
  ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
    ∀ x : ℝ, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * (A x ^ 2 + B x ^ 2) ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F n x ^ 2
def Rg (n : ℕ) : Prop := n = 20 ∨ 22 ≤ n
def LCon : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V) (cyc : List ℕ) (dis : List (ℕ × ℕ)),
  Con G K cyc dis → Peel G K T → ∀ l ∈ cyc, (∀ c ∈ cyc, l ≤ c) → ∀ x : ℝ, 0 < x →
    |(W G T x).re| ≤ conA l cyc dis T.card x ∧ |(W G T x).im| ≤ conB cyc dis T.card x
def NCon : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) (cyc : List ℕ) (dis : List (ℕ × ℕ)), Rg n → Con G K cyc dis →
  ∃ l ∈ cyc, (∀ c ∈ cyc, l ≤ c) ∧ Beat n (conA l cyc dis n) (conB cyc dis n)
end Tri

end

section

namespace Bic.Ana
open Filter Topology Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem det_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    Complex.normSq (Matrix.det ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)))
      = ∏ i, (x ^ 2 + hA.eigenvalues i ^ 2) := by
  have hc : (A.map (algebraMap ℝ ℂ)).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    simp
  have h1 : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)
      = (-Complex.I) • (Matrix.scalar (Fin n) (Complex.I * x) - A.map (algebraMap ℝ ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      linear_combination (x : ℂ) * Complex.I_mul_I
    · simp [h, Matrix.diagonal]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, hc, Polynomial.eval_prod, map_mul, map_pow, map_prod]
  simp only [Complex.normSq_neg, Complex.normSq_I, one_pow, one_mul]
  refine prod_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply]; ring
end Bic.Ana

end

section

namespace Tri
open Finset Bic
theorem sq_le_of_abs {a A : ℝ} (h : |a| ≤ A) : a ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
theorem nsq (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
section
variable (A : All)
include A
end
end Tri

end

section

namespace Bic
theorem S_two (x : ℝ) : S x 2 = 1 := by simp [S]
theorem S_three (x : ℝ) : S x 3 = x := by simp [S]
theorem S_rec (x : ℝ) (j : ℕ) : S x (j + 2) = x * S x (j + 1) + S x j := rfl
theorem S_nn {x : ℝ} (hx : 0 < x) : ∀ j, 0 ≤ S x j
  | 0 => by simp [S]
  | 1 => by simp [S]
  | (j + 2) => by have := S_nn hx j; have := S_nn hx (j + 1); rw [S_rec]; positivity
theorem S_add (x : ℝ) (a b : ℕ) : S x (a + b + 2) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    match b with
    | 0 => simp [S]
    | 1 => simp [S]; ring
    | (c + 2) =>
      have h1 := ih (c + 1) (by omega)
      have h2 := ih c (by omega)
      rw [show a + (c + 2) + 2 = (a + c + 2) + 2 by ring, S_rec, show a + c + 2 + 1 = a + (c + 1) + 2 by ring, h1, h2,
        S_rec x (c + 2), show c + 2 + 1 = (c + 1) + 2 by ring, S_rec x (c + 1), S_rec x c]
      ring
def Rec (x : ℝ) (m : ℕ) (f : ℕ → ℝ) : Prop := ∀ j, m ≤ j → f (j + 2) = x * f (j + 1) + f j
theorem Rec_S (x : ℝ) {m k : ℕ} (h : k ≤ m) : Rec x m (fun n => S x (n - k)) := by
  intro j hj
  simp only
  rw [show j + 2 - k = (j - k) + 2 by omega, show j + 1 - k = (j - k) + 1 by omega, S_rec]
theorem Rec_S' (x : ℝ) (m i : ℕ) : Rec x m (fun n => S x (n + i)) := by
  intro j _
  simp only
  rw [show j + 2 + i = (j + i) + 2 by ring, show j + 1 + i = (j + i) + 1 by ring, S_rec]
theorem Rec.add {x : ℝ} {m : ℕ} {f g : ℕ → ℝ} (hf : Rec x m f) (hg : Rec x m g) : Rec x m (fun n => f n + g n) :=
  fun j hj => by simp only [hf j hj, hg j hj]; ring
theorem Rec.mul {x : ℝ} {m : ℕ} {f : ℕ → ℝ} (c : ℝ) (hf : Rec x m f) : Rec x m (fun n => c * f n) :=
  fun j hj => by simp only [hf j hj]; ring
end Bic

end

section

namespace Bic.BicW
open Bic Finset
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
noncomputable def M (x : ℝ) (a b : V) : ℂ := by
  classical
  exact if a = b then (x : ℂ) else if G.Adj a b then Complex.I else 0
theorem M_self (x : ℝ) (a : V) : M G x a a = x := by simp [M]
theorem M_adj {x : ℝ} {a b : V} (h : G.Adj a b) : M G x a b = Complex.I := by
  simp [M, h.ne, h]
theorem M_zero {x : ℝ} {a b : V} (h : a ≠ b) (h' : ¬ G.Adj a b) : M G x a b = 0 := by
  simp [M, h, h']
theorem W_eq {α : Type} [Fintype α] [DecidableEq α] (K : Finset V) (x : ℝ) (f : α → V)
    (hf : Function.Injective f) (hK : ∀ v, v ∈ K ↔ ∃ a, f a = v) :
    W G K x = Matrix.det (Matrix.of fun a b : α => M G x (f a) (f b)) := by
  classical
  have hmem : ∀ a, f a ∈ K := fun a => (hK _).2 ⟨a, rfl⟩
  let g : α → K := fun a => ⟨f a, hmem a⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact hf (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨a, ha⟩ := (hK v).1 hv
      exact ⟨a, Subtype.ext ha⟩
  unfold W
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.ofBijective_apply, M, g, Subtype.mk.injEq]
theorem W_sub (K : Finset V) (x : ℝ) :
    W G K x = Matrix.det (Matrix.of fun a b : K => M G x a.1 b.1) :=
  W_eq G K x (fun a : K => a.1) Subtype.val_injective (fun v => by simp)
theorem disj (C D : Finset V) (x : ℝ) (hd : Disjoint C D) (h : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) :
    W G (C ∪ D) x = W G C x * W G D x := by
  have hne : ∀ a ∈ C, ∀ b ∈ D, a ≠ b := by
    intro a ha b hb e
    subst e
    exact Finset.disjoint_left.1 hd ha hb
  have hf : Function.Injective (Sum.elim (fun a : C => a.1) (fun b : D => b.1)) := by
    rintro (a | a) (b | b) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact absurd e (hne _ a.2 _ b.2)
    · exact absurd e.symm (hne _ b.2 _ a.2)
    · exact congrArg Sum.inr (Subtype.ext e)
  rw [W_eq G (C ∪ D) x _ hf (fun v => by simp), W_sub G C, W_sub G D,
    ← Matrix.det_fromBlocks_zero₂₁ _ (0 : Matrix C D ℂ)]
  congr 1
  ext (a | a) (b | b)
  · rfl
  · exact M_zero G (hne _ a.2 _ b.2) (h _ a.2 _ b.2)
  · exact M_zero G (hne _ b.2 _ a.2).symm (fun e => h _ b.2 _ a.2 e.symm)
  · rfl
theorem peel_le {K T : Finset V} (h : Peel G K T) : K ⊆ T := by
  induction h with
  | base => exact Finset.Subset.refl _
  | add w _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)
theorem peelSub {K T : Finset V} (h : Peel G K T) : ∀ U ⊆ T, Peel G (K ∩ U) U := by
  induction h with
  | base =>
    intro U hU
    rw [Finset.inter_eq_right.2 hU]
    exact Peel.base
  | @add T w hP hw hn ih =>
    intro U hU
    have hsub : U.erase w ⊆ T := Finset.subset_insert_iff.1 hU
    by_cases hwU : w ∈ U
    · have hwK : w ∉ K := fun hk => hw (peel_le G hP hk)
      have e : K ∩ U.erase w = K ∩ U := by
        rw [Finset.inter_erase, Finset.erase_eq_of_notMem]
        exact fun h => hwK (Finset.mem_inter.1 h).1
      have := Peel.add (G := G) w (ih _ hsub) (Finset.notMem_erase w U)
        (fun a ha b hb => hn a (hsub ha) b (hsub hb))
      rwa [Finset.insert_erase hwU, e] at this
    · rw [Finset.erase_eq_of_notMem hwU] at hsub
      exact ih U hsub
theorem peelTrans {J K T : Finset V} (h1 : Peel G J K) (h2 : Peel G K T) : Peel G J T := by
  induction h2 with
  | base => exact h1
  | add w _ hw hn ih => exact Peel.add w ih hw hn
theorem peelCore (T : Finset V) :
    ∃ K ⊆ T, Peel G K T ∧ ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    by_cases h : ∀ v ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
    · exact ⟨T, Finset.Subset.refl _, Peel.base, h⟩
    · push Not at h
      obtain ⟨v, hv, hn⟩ := h
      obtain ⟨K, hK, hP, hdeg⟩ := ih _ (Finset.erase_ssubset hv)
      refine ⟨K, hK.trans (Finset.erase_subset _ _), ?_, hdeg⟩
      have := Peel.add (G := G) v hP (Finset.notMem_erase v T) (fun a ha b hb h1 h2 => by
        by_contra hab
        exact hn a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab h1 h2)
      rwa [Finset.insert_erase hv] at this
end
theorem wEmb : WEmb := by
  intro U V _ _ _ H G φ T x
  rw [W_sub H T x]
  rw [W_eq G (T.map φ.toEmbedding) x (fun a : T => φ a.1)
    (fun a b h => Subtype.ext (φ.injective h))
    (fun v => by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a.1, a.2, rfl⟩)]
  congr 1
  ext a b
  simp only [Matrix.of_apply, M, φ.injective.eq_iff]
  split_ifs with h1 h2 h3 h3
  · rfl
  · rfl
  · exact absurd (φ.map_adj_iff.1 h2) h3
  · exact absurd (φ.map_adj_iff.2 h3) h2
  · rfl
end Bic.BicW

end

section

namespace Bic.BicLeaf
open Bic Finset
theorem xS {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 1 ≤ j) : x * S x j ≤ S x (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [S_rec]
  linarith [S_nn hx i]
def Good (x : ℝ) (c : ℕ) (A : ℕ → ℝ) : Prop :=
  (∀ n, c ≤ n + 1 → A (n + 2) = x * A (n + 1) + A n) ∧ (∀ n, c ≤ n → x * A n ≤ A (n + 1))
theorem good_S {x : ℝ} (hx : 0 < x) {c : ℕ} (i k : ℕ) (h : k + 1 ≤ c + i) : Good x c (fun n => S x (n + i - k)) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only
    rw [show n + 2 + i - k = (n + i - k) + 2 by omega, show n + 1 + i - k = (n + i - k) + 1 by omega, S_rec]
  · simp only
    rw [show n + 1 + i - k = (n + i - k) + 1 by omega]
    exact xS hx (by omega)
theorem Good.add {x : ℝ} {c : ℕ} {A B : ℕ → ℝ} (hA : Good x c A) (hB : Good x c B) : Good x c (fun n => A n + B n) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [hA.1 n hn, hB.1 n hn]; ring
  · simp only [mul_add]; exact add_le_add (hA.2 n hn) (hB.2 n hn)
theorem good_zero (x : ℝ) (c : ℕ) : Good x c (fun _ => 0) := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
theorem peel_sub {K T : Finset V} (h : Peel G K T) : K ⊆ T := by
  induction h with
  | base => exact subset_rfl
  | add w _ _ _ ih => exact ih.trans (subset_insert _ _)
theorem lin (f : ℂ →ₗ[ℝ] ℝ) (x : ℝ) (a b : ℂ) : f ((x : ℂ) * a + b) = x * f a + f b := by
  rw [← Complex.real_smul, map_add, map_smul, smul_eq_mul]
theorem inter_erase {K T : Finset V} (h : K ⊆ T) (z : V) : K ∩ T.erase z = K.erase z := by
  ext a
  simp only [mem_inter, mem_erase]
  exact ⟨fun ha => ⟨ha.2.1, ha.1⟩, fun ha => ⟨ha.2, ha.1, h ha.2⟩⟩
theorem core (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (K : Finset V) (x : ℝ) (hx : 0 < x) (f : ℂ →ₗ[ℝ] ℝ)
    (A : ℕ → ℝ) (hA : Good x K.card A) (hK : f (W G K x) ≤ A K.card)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → f (W G U x) ≤ A U.card) :
    ∀ T, Peel G K T → f (W G T x) ≤ A T.card := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro h
    cases h with
    | base => exact hK
    | @add T' w h' hw huniq =>
      have hT' : T' ⊂ insert w T' := ssubset_insert hw
      have hKT := peel_sub h'
      have hcard := card_le_card hKT
      rw [card_insert_of_notMem hw]
      by_cases hz : ∃ z ∈ T', G.Adj w z
      · obtain ⟨z, hz, hadj⟩ := hz
        rw [hL V G T' w z x hw hz hadj (fun a ha haw => huniq a ha z hz haw hadj), lin]
        have hU : T'.erase z ⊂ insert w T' := (erase_subset _ _).trans_ssubset hT'
        have hP := hS V G K T' (T'.erase z) h' (erase_subset _ _)
        rw [inter_erase hKT] at hP
        have h2 : f (W G (T'.erase z) x) ≤ A (T'.erase z).card := by
          by_cases hzK : z ∈ K
          · exact hdel z hzK _ hP
          · rw [erase_eq_of_notMem hzK] at hP
            exact ih _ hU hP
        have h1 := ih _ hT' h'
        have hm : (T'.erase z).card + 1 = T'.card := card_erase_add_one hz
        rw [← hm] at h1 hcard ⊢
        rw [hA.1 _ hcard]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hx.le) h2
      · rw [hI V G T' w x hw (fun a ha haw => hz ⟨a, ha, haw⟩), ← add_zero ((x : ℂ) * W G T' x), lin,
          map_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left (ih _ hT' h') hx.le).trans (hA.2 _ hcard)
theorem W_empty (x : ℝ) : W G ∅ x = 1 := by
  unfold W
  exact Matrix.det_isEmpty
theorem forest (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (x : ℝ) (hx : 0 < x) (U : Finset V) (h : Peel G ∅ U) :
    0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) ∧ (W G U x).im = 0 := by
  have key : ∀ (f : ℂ →ₗ[ℝ] ℝ) (A : ℕ → ℝ), Good x 0 A → f 1 ≤ A 0 → f (W G U x) ≤ A U.card := by
    intro f A hA h1
    refine core hL hI hS ∅ x hx f A (by simpa using hA) (by simpa [W_empty] using h1) ?_ U h
    intro z hz
    simp at hz
  have a := key Complex.reLm (fun n => S x (n + 2 - 0)) (good_S hx 2 0 (by omega)) (by simp [S])
  have b := key (-Complex.reLm) (fun _ => 0) (good_zero x 0) (by simp)
  have c := key Complex.imLm (fun _ => 0) (good_zero x 0) (by simp)
  have d := key (-Complex.imLm) (fun _ => 0) (good_zero x 0) (by simp)
  simp only [LinearMap.neg_apply, Complex.reLm_coe, Complex.imLm_coe, Nat.sub_zero] at a b c d
  exact ⟨by linarith, a, by linarith⟩
end
theorem om_cases (r : ℕ) : om r = if r % 4 = 0 then -1 else if r % 4 = 1 then Complex.I
    else if r % 4 = 2 then 1 else -Complex.I := by
  have h4 : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  have e : (-Complex.I) ^ r = (-Complex.I) ^ (r % 4) := by
    conv_lhs => rw [← Nat.div_add_mod r 4, pow_add, pow_mul, h4, one_pow, one_mul]
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold om
  rw [e]
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp [pow_succ]
def h0 (r : ℕ) : ℝ := if r % 4 = 0 then 2 else 0
theorem om_re (r : ℕ) : (om r).re = (f2 r - h0 r) / 2 := by
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [om_cases]
  unfold f2 h0
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp
theorem om_im (r : ℕ) : |(om r).im| = g2 r / 2 := by
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : r % 2 = r % 4 % 2 := by omega
  rw [om_cases]
  unfold g2
  rw [e]
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp
theorem f2_nn (r : ℕ) : 0 ≤ f2 r := by unfold f2; split_ifs <;> norm_num
theorem g2_nn (r : ℕ) : 0 ≤ g2 r := by unfold g2; split_ifs <;> norm_num
theorem h0_nn (r : ℕ) : 0 ≤ h0 r := by unfold h0; split_ifs <;> norm_num
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
end
theorem s4 (x : ℝ) : S x 4 = x ^ 2 + 1 := by rw [S_rec x 2, S_three, S_two]; ring
theorem s5 (x : ℝ) : S x 5 = x ^ 3 + 2 * x := by rw [S_rec x 3, s4, S_three]; ring
theorem s6 (x : ℝ) : S x 6 = x ^ 4 + 3 * x ^ 2 + 1 := by rw [S_rec x 4, s5, s4]; ring
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
end
end Bic.BicLeaf

end

section

namespace Bic.Core
open Bic Finset
section
variable {B ι : Type} {k : ι → ℕ} {s t : ι → B}
def node (k : ι → ℕ) (s t : ι → B) (i : ι) (m : ℕ) : B ⊕ Σ i, Fin (k i) :=
  if m = 0 then .inl (s i) else if h : m - 1 < k i then .inr ⟨i, ⟨m - 1, h⟩⟩ else .inl (t i)
theorem node_zero (i : ι) : node k s t i 0 = .inl (s i) := by simp [node]
theorem node_last (i : ι) : node k s t i (k i + 1) = .inl (t i) := by simp [node]
theorem node_int (i : ι) (j : Fin (k i)) : node k s t i (j.val + 1) = .inr ⟨i, j⟩ := by simp [node]
theorem adj_int {i : ι} {j : Fin (k i)} {u : B ⊕ Σ i, Fin (k i)} (h : (Chain k s t).Adj (.inr ⟨i, j⟩) u) :
    u = node k s t i j.val ∨ u = node k s t i (j.val + 2) := by
  obtain ⟨-, h | h⟩ := h
  · rcases u with b | ⟨i', j'⟩
    · exact h.elim
    · obtain ⟨h1, h2⟩ := h
      dsimp at h1 h2
      subst h1
      right
      rw [show j.val + 2 = j'.val + 1 by omega, node_int]
  · rcases u with b | ⟨i', j'⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp at h1 h2
        left; rw [h2, node_zero, h1]
      · dsimp at h1 h2
        right; rw [show j.val + 2 = k i + 1 by omega, node_last, h1]
    · obtain ⟨h1, h2⟩ := h
      dsimp at h1 h2
      subst h1
      left
      rw [h2, node_int]
noncomputable def vset [Fintype B] [Fintype ι] (k : ι → ℕ) (s t : ι → B) (L : Finset ι) : Finset (B ⊕ Σ i, Fin (k i)) := by
  classical
  exact univ.filter (Sum.elim (fun b => ∃ i ∈ L, s i = b ∨ t i = b) (fun p => p.1 ∈ L))
theorem mem_inl [Fintype B] [Fintype ι] {L : Finset ι} {b : B} :
    (Sum.inl b : B ⊕ Σ i, Fin (k i)) ∈ vset k s t L ↔ ∃ i ∈ L, s i = b ∨ t i = b := by
  classical
  simp [vset]
theorem mem_inr [Fintype B] [Fintype ι] {L : Finset ι} {p : Σ i, Fin (k i)} :
    (Sum.inr p : B ⊕ Σ i, Fin (k i)) ∈ vset k s t L ↔ p.1 ∈ L := by
  classical
  simp [vset]
end
theorem sub {B ι B' ι' : Type} [Fintype B] [Fintype ι] [Fintype B'] [Fintype ι']
    (k : ι → ℕ) (s t : ι → B) (k' : ι' → ℕ) (s' t' : ι' → B') (f : B' → B) (e : ι' → ι)
    (hf : Function.Injective f) (he : Function.Injective e) (hk : ∀ i, k' i = k (e i))
    (hs : ∀ i, s (e i) = f (s' i)) (ht : ∀ i, t (e i) = f (t' i))
    (h0 : ∀ i a b, a ≠ b → k i = 0 → s i = f a → t i = f b → ∃ i', e i' = i)
    (hB : ∀ b, ∃ i, s' i = b ∨ t' i = b) (L : Finset ι) (hL : ∀ i, i ∈ L ↔ ∃ i', e i' = i) :
    ∃ ψ : Chain k' s' t' ↪g Chain k s t, rng ψ = vset k s t L := by
  classical
  let g : (B' ⊕ Σ i, Fin (k' i)) → (B ⊕ Σ i, Fin (k i)) :=
    Sum.map f (fun p => ⟨e p.1, Fin.cast (hk p.1) p.2⟩)
  have ginj : Function.Injective g := by
    refine Function.Injective.sumMap hf ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := he h1
    have h3 := congrArg Fin.val (eq_of_heq h2)
    simp only [Fin.val_cast] at h3
    rw [Fin.ext h3]
  have grel : ∀ u v, u ≠ v → (chainRel k s t (g u) (g v) ↔ chainRel k' s' t' u v) := by
    intro u v huv
    rcases u with a | ⟨i, x⟩ <;> rcases v with b | ⟨j, y⟩ <;> simp only [g, Sum.map_inl, Sum.map_inr, chainRel]
    · constructor
      · rintro ⟨i, hi, hsi, hti⟩
        obtain ⟨i', rfl⟩ := h0 i a b (fun h => huv (congrArg _ h)) hi hsi hti
        exact ⟨i', by rw [hk, hi], hf (by rw [← hs, hsi]), hf (by rw [← ht, hti])⟩
      · rintro ⟨i, hi, hsi, hti⟩
        exact ⟨e i, by rw [← hk, hi], by rw [hs, hsi], by rw [ht, hti]⟩
    · rw [hs, ht, hf.eq_iff, hf.eq_iff, Fin.val_cast, ← hk]
    · simp only [Fin.val_cast, he.eq_iff]
  let ψ : Chain k' s' t' ↪g Chain k s t :=
    { toFun := g
      inj' := ginj
      map_rel_iff' := by
        intro u v
        simp only [Chain, SimpleGraph.fromRel_adj, Function.Embedding.coeFn_mk]
        rw [ginj.ne_iff]
        exact and_congr_right fun h => or_congr (grel u v h) (grel v u h.symm) }
  refine ⟨ψ, ?_⟩
  ext u
  simp only [rng, mem_map, mem_univ, true_and]
  change (∃ v, g v = u) ↔ _
  constructor
  · rintro ⟨v, rfl⟩
    rcases v with b | ⟨i, x⟩
    · simp only [g, Sum.map_inl]
      obtain ⟨i, hi⟩ := hB b
      refine mem_inl.2 ⟨e i, (hL _).2 ⟨i, rfl⟩, ?_⟩
      rw [hs, ht]
      exact hi.imp (congrArg f) (congrArg f)
    · exact mem_inr.2 ((hL _).2 ⟨i, rfl⟩)
  · intro hu
    rcases u with b | ⟨i, x⟩
    · obtain ⟨i, hi, h⟩ := mem_inl.1 hu
      obtain ⟨i', rfl⟩ := (hL i).1 hi
      rw [hs, ht] at h
      rcases h with h | h
      · exact ⟨.inl (s' i'), by simp only [g, Sum.map_inl, h]⟩
      · exact ⟨.inl (t' i'), by simp only [g, Sum.map_inl, h]⟩
    · obtain ⟨i', rfl⟩ := (hL i).1 (mem_inr.1 hu)
      exact ⟨.inr ⟨i', Fin.cast (hk i').symm x⟩, by simp [g]⟩
section
variable {V : Type} (G : SimpleGraph V)
variable [DecidableEq V]
theorem vset_empty {B ι : Type} [Fintype B] [Fintype ι] (k : ι → ℕ) (s t : ι → B) : vset k s t ∅ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro (b | p) h
  · obtain ⟨i, hi, -⟩ := mem_inl.1 h
    simp at hi
  · exact notMem_empty _ (mem_inr.1 h)
end
end Bic.Core

end

section

namespace Tri.TriCon
open Bic Finset Equiv
section
variable {V : Type} [DecidableEq V] [Fintype V]
noncomputable def invs (G : SimpleGraph V) (S : Finset V) : Finset (Perm V) := by
  classical
  exact univ.filter (fun μ => ∀ a, μ (μ a) = a ∧ (μ a ≠ a → a ∈ S ∧ G.Adj a (μ a)))
theorem mem_invs {G : SimpleGraph V} {S : Finset V} {μ : Perm V} :
    μ ∈ invs G S ↔ ∀ a, μ (μ a) = a ∧ (μ a ≠ a → a ∈ S ∧ G.Adj a (μ a)) := by
  classical
  simp [invs]
noncomputable def m (G : SimpleGraph V) (x : ℝ) (S : Finset V) : ℝ := ∑ μ ∈ invs G S, x ^ (S \ μ.support).card
theorem m_nn (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (S : Finset V) : 0 ≤ m G x S :=
  sum_nonneg (fun _ _ => pow_nonneg hx.le _)
theorem m_empty (G : SimpleGraph V) (x : ℝ) : m G x ∅ = 1 := by
  have : invs G ∅ = {1} := by
    ext μ
    rw [mem_invs, mem_singleton]
    constructor
    · intro h
      ext a
      by_contra hc
      exact (notMem_empty a) ((h a).2 hc).1
    · rintro rfl a
      simp
  simp [m, this]
theorem m_congr {G H : SimpleGraph V} (x : ℝ) (S : Finset V) (h : ∀ a ∈ S, ∀ b ∈ S, (G.Adj a b ↔ H.Adj a b)) :
    m G x S = m H x S := by
  have : invs G S = invs H S := by
    ext μ
    rw [mem_invs, mem_invs]
    have key : ∀ (G H : SimpleGraph V), (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj a b) →
        (∀ a, μ (μ a) = a ∧ (μ a ≠ a → a ∈ S ∧ G.Adj a (μ a))) →
        ∀ a, μ (μ a) = a ∧ (μ a ≠ a → a ∈ S ∧ H.Adj a (μ a)) := by
      intro G H hGH hμ a
      refine ⟨(hμ a).1, fun hne => ?_⟩
      have h1 := (hμ a).2 hne
      have h2 := (hμ (μ a)).2 (by rw [(hμ a).1]; exact Ne.symm hne)
      exact ⟨h1.1, hGH a h1.1 _ h2.1 h1.2⟩
    exact ⟨key G H (fun a ha b hb => (h a ha b hb).1), key H G (fun a ha b hb => (h a ha b hb).2)⟩
  simp only [m, this]
theorem m_split (G : SimpleGraph V) (x : ℝ) (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    m G x S = m (G.deleteEdges {s(u, v)}) x S + m G x ((S.erase u).erase v) := by
  classical
  have hne : u ≠ v := huv.ne
  unfold m
  rw [← sum_filter_add_sum_filter_not (invs G S) (fun μ => μ u ≠ v)]
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext μ
    rw [mem_filter, mem_invs, mem_invs]
    constructor
    · rintro ⟨h, huv'⟩ a
      refine ⟨(h a).1, fun hμ => ⟨((h a).2 hμ).1, ?_⟩⟩
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨((h a).2 hμ).2, fun e => ?_⟩
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact huv' (h1 ▸ h2)
      · apply huv'
        have := (h a).1
        rw [h2, h1] at this
        exact this
    · intro h
      refine ⟨fun a => ⟨(h a).1, fun hμ => ⟨((h a).2 hμ).1, (SimpleGraph.deleteEdges_adj.1 ((h a).2 hμ).2).1⟩⟩, fun e => ?_⟩
      have := (h u).2 (by rw [e]; exact hne.symm)
      rw [e, SimpleGraph.deleteEdges_adj] at this
      exact this.2.2 rfl
  · have hsw : ∀ μ : Perm V, (∀ a, μ (μ a) = a) → μ u = v → μ v = u := by
      intro μ h e
      rw [← e, h]
    refine sum_bij' (fun μ _ => swap u v * μ) (fun μ _ => swap u v * μ) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_filter, mem_invs, not_not] at hμ
      obtain ⟨h, e⟩ := hμ
      have ev := hsw μ (fun a => (h a).1) e
      have val : ∀ a, (swap u v * μ) a = if a = u ∨ a = v then a else μ a := by
        intro a
        rw [Perm.mul_apply]
        by_cases hau : a = u
        · subst hau; rw [e]; simp
        by_cases hav : a = v
        · subst hav; rw [ev]; simp
        rw [if_neg (by tauto), swap_apply_of_ne_of_ne]
        · intro k
          apply hav
          have := (h a).1
          rw [k, e] at this
          exact this.symm
        · intro k
          apply hau
          have := (h a).1
          rw [k, ev] at this
          exact this.symm
      rw [mem_invs]
      intro a
      by_cases ha : a = u ∨ a = v
      · have : (swap u v * μ) a = a := by rw [val, if_pos ha]
        rw [this, this]
        exact ⟨rfl, fun k => absurd rfl k⟩
      have h1 : (swap u v * μ) a = μ a := by rw [val, if_neg ha]
      have h2 : ¬(μ a = u ∨ μ a = v) := by
        rintro (k | k)
        · apply ha; right
          have := (h a).1
          rw [k, e] at this; exact this.symm
        · apply ha; left
          have := (h a).1
          rw [k, ev] at this; exact this.symm
      rw [h1]
      refine ⟨by rw [val, if_neg h2, (h a).1], fun hne' => ⟨?_, ((h a).2 hne').2⟩⟩
      rw [mem_erase, mem_erase]
      exact ⟨fun k => ha (Or.inr k), fun k => ha (Or.inl k), ((h a).2 hne').1⟩
    · intro μ hμ
      rw [mem_invs] at hμ
      have fu : μ u = u := by
        by_contra k
        have := ((hμ u).2 k).1
        rw [mem_erase, mem_erase] at this
        exact this.2.1 rfl
      have fv : μ v = v := by
        by_contra k
        have := ((hμ v).2 k).1
        rw [mem_erase] at this
        exact this.1 rfl
      have val : ∀ a, (swap u v * μ) a = if a = u then v else if a = v then u else μ a := by
        intro a
        rw [Perm.mul_apply]
        by_cases hau : a = u
        · subst hau; rw [fu]; simp
        by_cases hav : a = v
        · subst hav; rw [fv, if_neg hau]; simp
        rw [if_neg hau, if_neg hav, swap_apply_of_ne_of_ne]
        · intro k
          exact hau (μ.injective (k.trans fu.symm))
        · intro k
          exact hav (μ.injective (k.trans fv.symm))
      rw [mem_filter, mem_invs, not_not]
      refine ⟨fun a => ?_, by rw [val, if_pos rfl]⟩
      by_cases hau : a = u
      · subst hau
        have h1 : (swap a v * μ) a = v := by rw [val, if_pos rfl]
        rw [h1]
        exact ⟨by rw [val, if_neg hne.symm, if_pos rfl], fun _ => ⟨hu, huv⟩⟩
      by_cases hav : a = v
      · subst hav
        have h1 : (swap u a * μ) a = u := by rw [val, if_neg hau, if_pos rfl]
        rw [h1]
        exact ⟨by rw [val, if_pos rfl], fun _ => ⟨hv, huv.symm⟩⟩
      have h1 : (swap u v * μ) a = μ a := by rw [val, if_neg hau, if_neg hav]
      have h2 : μ a ≠ u := fun k => hau (μ.injective (k.trans fu.symm))
      have h3 : μ a ≠ v := fun k => hav (μ.injective (k.trans fv.symm))
      rw [h1]
      refine ⟨by rw [val, if_neg h2, if_neg h3, (hμ a).1], fun hne' => ?_⟩
      have := (hμ a).2 hne'
      exact ⟨mem_of_mem_erase (mem_of_mem_erase this.1), this.2⟩
    · intro μ _
      rw [← mul_assoc, swap_mul_self, one_mul]
    · intro μ _
      rw [← mul_assoc, swap_mul_self, one_mul]
    · intro μ hμ
      rw [mem_filter, mem_invs, not_not] at hμ
      obtain ⟨h, e⟩ := hμ
      have ev := hsw μ (fun a => (h a).1) e
      congr 2
      ext a
      simp only [mem_sdiff, mem_erase, Perm.mem_support, not_not, Perm.mul_apply]
      constructor
      · rintro ⟨ha, hfix⟩
        have hau : a ≠ u := by
          rintro rfl
          exact hne (hfix.symm.trans e)
        have hav : a ≠ v := by
          rintro rfl
          exact hne (ev.symm.trans hfix)
        exact ⟨⟨hav, hau, ha⟩, by rw [hfix, swap_apply_of_ne_of_ne hau hav]⟩
      · rintro ⟨⟨hav, hau, ha⟩, hfix⟩
        refine ⟨ha, ?_⟩
        have := congrArg (swap u v) hfix
        rwa [swap_apply_self, swap_apply_of_ne_of_ne hau hav] at this
theorem m_isol (G : SimpleGraph V) (x : ℝ) (S : Finset V) (w : V) (hw : w ∈ S) (h : ∀ a ∈ S, ¬ G.Adj w a) :
    m G x S = x * m G x (S.erase w) := by
  have fix : ∀ μ ∈ invs G S, μ w = w := by
    intro μ hμ
    rw [mem_invs] at hμ
    by_contra k
    have h1 := (hμ w).2 k
    have h2 := (hμ (μ w)).2 (by rw [(hμ w).1]; exact Ne.symm k)
    exact h _ h2.1 h1.2
  have : invs G (S.erase w) = invs G S := by
    ext μ
    constructor
    · intro hμ
      rw [mem_invs] at hμ ⊢
      exact fun a => ⟨(hμ a).1, fun k => ⟨mem_of_mem_erase ((hμ a).2 k).1, ((hμ a).2 k).2⟩⟩
    · intro hμ
      have hw' := fix μ hμ
      rw [mem_invs] at hμ ⊢
      refine fun a => ⟨(hμ a).1, fun k => ⟨mem_erase.2 ⟨fun e => k ?_, ((hμ a).2 k).1⟩, ((hμ a).2 k).2⟩⟩
      rw [e, hw']
  unfold m
  rw [this, mul_sum]
  refine sum_congr rfl (fun μ hμ => ?_)
  have hw' : w ∈ S \ μ.support := mem_sdiff.2 ⟨hw, by rw [Perm.mem_support, not_not]; exact fix μ hμ⟩
  rw [erase_sdiff_comm, ← card_erase_add_one hw', pow_succ, mul_comm]
theorem m_mono2 (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S)
    (huv : G.Adj u v) : m G x ((S.erase u).erase v) ≤ m G x S := by
  rw [m_split G x S u v hu hv huv]
  have := m_nn (G.deleteEdges {s(u, v)}) hx S
  linarith
theorem m_leaf (G : SimpleGraph V) (x : ℝ) (S : Finset V) (w z : V) (hw : w ∉ S) (hz : z ∈ S) (hwz : G.Adj w z)
    (hu : ∀ a ∈ S, G.Adj w a → a = z) : m G x (insert w S) = x * m G x S + m G x (S.erase z) := by
  have hne : w ≠ z := hwz.ne
  rw [m_split G x (insert w S) w z (mem_insert_self _ _) (mem_insert_of_mem hz) hwz, erase_insert hw,
    m_isol _ x (insert w S) w (mem_insert_self _ _), erase_insert hw]
  · congr 2
    refine m_congr x S (fun a ha b hb => ?_)
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨fun k => k.1, fun k => ⟨k, fun e => ?_⟩⟩
    rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hw (h1 ▸ ha)
    · exact hw (h2 ▸ hb)
  · intro a ha k
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at k
    rcases mem_insert.1 ha with rfl | ha
    · exact G.irrefl k.1
    · exact k.2 (by rw [hu a ha k.1])
theorem m_peel (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (C : Finset V) (A : ℕ → ℝ)
    (hA : ∀ n, C.card ≤ n + 1 → A (n + 2) = x * A (n + 1) + A n) (hmono : ∀ n, C.card ≤ n → x * A n ≤ A (n + 1))
    (hC : m G x C ≤ A C.card) (hdel : ∀ z ∈ C, ∀ U, Peel G (C.erase z) U → m G x U ≤ A U.card) :
    ∀ T, Peel G C T → m G x T ≤ A T.card := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro h
    cases h with
    | base => exact hC
    | @add T' w h' hw huniq =>
      have hT' : T' ⊂ insert w T' := ssubset_insert hw
      have hKT := BicW.peel_le G h'
      have hcard := card_le_card hKT
      rw [card_insert_of_notMem hw]
      by_cases hz : ∃ z ∈ T', G.Adj w z
      · obtain ⟨z, hz, hadj⟩ := hz
        rw [m_leaf G x T' w z hw hz hadj (fun a ha haw => huniq a ha z hz haw hadj)]
        have hU : T'.erase z ⊂ insert w T' := (erase_subset _ _).trans_ssubset hT'
        have hP := BicW.peelSub G h' (T'.erase z) (erase_subset _ _)
        rw [BicLeaf.inter_erase hKT] at hP
        have h2 : m G x (T'.erase z) ≤ A (T'.erase z).card := by
          by_cases hzK : z ∈ C
          · exact hdel z hzK _ hP
          · rw [erase_eq_of_notMem hzK] at hP
            exact ih _ hU hP
        have h1 := ih _ hT' h'
        have hm : (T'.erase z).card + 1 = T'.card := card_erase_add_one hz
        rw [← hm] at h1 hcard ⊢
        rw [hA _ hcard]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hx.le) h2
      · rw [m_isol G x (insert w T') w (mem_insert_self _ _) (fun a ha haw => ?_), erase_insert hw]
        · exact (mul_le_mul_of_nonneg_left (ih _ hT' h') hx.le).trans (hmono _ hcard)
        · rcases mem_insert.1 ha with rfl | ha
          · exact G.irrefl haw
          · exact hz ⟨a, ha, haw⟩
theorem m_forest (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (U : Finset V) (h : Peel G ∅ U) :
    m G x U ≤ S x (U.card + 2) := by
  refine m_peel G hx ∅ (fun n => S x (n + 2)) (fun n _ => rfl) (fun n _ => ?_) (by simp [m_empty, S])
    (fun z hz => absurd hz (notMem_empty z)) U h
  show x * S x (n + 2) ≤ S x (n + 1 + 2)
  exact BicLeaf.xS hx (by omega)
theorem m_cyc (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (C U : Finset V) (u v : V) (hu : u ∈ C) (hv : v ∈ C)
    (huv : G.Adj u v) (hdel : ∀ z ∈ C, Peel G ∅ (C.erase z))
    (hcut : Peel (G.deleteEdges {s(u, v)}) ∅ C) (h : Peel G C U) :
    m G x U ≤ S x (U.card + 2) + S x C.card * S x (U.card + 2 - C.card) := by
  have h2 : 2 ≤ C.card := one_lt_card.2 ⟨u, hu, v, hv, huv.ne⟩
  have hn : 0 ≤ S x C.card := S_nn hx _
  refine m_peel G hx C (fun n => S x (n + 2) + S x C.card * S x (n + 2 - C.card)) ?_ ?_ ?_ ?_ U h
  · intro n hn'
    try simp only
    rw [S_rec x (n + 2), show n + 2 + 2 - C.card = (n + 2 - C.card) + 2 by omega,
      show n + 1 + 2 - C.card = (n + 2 - C.card) + 1 by omega, S_rec x (n + 2 - C.card),
      show n + 1 + 2 = n + 2 + 1 by omega]
    ring
  · intro n hn'
    try simp only
    have a := BicLeaf.xS hx (show 1 ≤ n + 2 by omega)
    have b := mul_le_mul_of_nonneg_left (BicLeaf.xS hx (show 1 ≤ n + 2 - C.card by omega)) hn
    rw [show n + 1 + 2 = n + 2 + 1 by omega, show n + 1 + 2 - C.card = n + 2 - C.card + 1 by omega]
    linarith
  · try simp only
    rw [m_split G x C u v hu hv huv, show C.card + 2 - C.card = 2 by omega, S_two, mul_one]
    refine add_le_add (m_forest _ hx C hcut) ?_
    have hv' : v ∈ C.erase u := mem_erase.2 ⟨huv.ne', hv⟩
    have hP := BicW.peelSub G (hdel u hu) ((C.erase u).erase v) (erase_subset _ _)
    rw [empty_inter] at hP
    have := m_forest G hx _ hP
    have e1 := card_erase_add_one hv'
    have e2 := card_erase_add_one hu
    rwa [show ((C.erase u).erase v).card + 2 = C.card by omega] at this
  · intro z hz W hW
    have h1 : Peel G ∅ W := BicW.peelTrans G (hdel z hz) hW
    have := m_forest G hx W h1
    have := mul_nonneg hn (S_nn hx (W.card + 2 - C.card))
    try simp only
    linarith
noncomputable def longs (G : SimpleGraph V) : Finset (Perm V) := by
  classical
  exact univ.filter (fun τ => ∀ a, τ a ≠ a → G.Adj a (τ a) ∧ τ (τ a) ≠ a)
theorem mem_longs {G : SimpleGraph V} {τ : Perm V} : τ ∈ longs G ↔ ∀ a, τ a ≠ a → G.Adj a (τ a) ∧ τ (τ a) ≠ a := by
  classical
  simp [longs]
theorem sign_inv : ∀ (n : ℕ) (μ : Perm V), μ.support.card = n → (∀ a, μ (μ a) = a) →
    ((Perm.sign μ : ℤ) : ℂ) * Complex.I ^ μ.support.card = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro μ hn h
    by_cases h1 : μ = 1
    · subst h1; simp
    obtain ⟨a, ha⟩ : ∃ a, μ a ≠ a := by
      by_contra k
      exact h1 (Equiv.ext fun a => by simpa using not_not.1 (not_exists.1 k a))
    set b := μ a with hb
    have hbb : μ b = a := h a
    set ν := swap a b * μ with hν
    have val : ∀ c, ν c = if c = a ∨ c = b then c else μ c := by
      intro c
      rw [hν, Perm.mul_apply]
      by_cases hca : c = a
      · subst hca; rw [← hb]; simp
      by_cases hcb : c = b
      · subst hcb; rw [hbb]; simp
      rw [if_neg (by tauto), swap_apply_of_ne_of_ne]
      · intro k
        exact hcb (by rw [← h c, k])
      · intro k
        exact hca (by rw [← h c, k, hbb])
    have hsupp : μ.support = insert a (insert b ν.support) := by
      ext c
      simp only [mem_insert, Perm.mem_support, val]
      by_cases hca : c = a
      · subst hca; exact ⟨fun _ => Or.inl rfl, fun _ => hb ▸ ha⟩
      by_cases hcb : c = b
      · subst hcb
        refine ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ?_⟩
        rw [hbb]; exact Ne.symm ha
      simp [hca, hcb]
    have na : a ∉ ν.support := by simp [val]
    have nb : b ∉ ν.support := by simp [val]
    have hcard : μ.support.card = ν.support.card + 2 := by
      rw [hsupp, card_insert_of_notMem, card_insert_of_notMem nb]
      rw [mem_insert]
      exact fun k => k.elim (fun k => ha k.symm) na
    have hν2 : ∀ c, ν (ν c) = c := by
      intro c
      by_cases hc : c = a ∨ c = b
      · have : ν c = c := by rw [val, if_pos hc]
        rw [this, this]
      have e : ν c = μ c := by rw [val, if_neg hc]
      have h2 : ¬(μ c = a ∨ μ c = b) := by
        rintro (k | k)
        · exact hc (Or.inr (by rw [← h c, k]))
        · exact hc (Or.inl (by rw [← h c, k, hbb]))
      rw [e, val, if_neg h2, h]
    have hs : Perm.sign μ = -Perm.sign ν := by
      have : μ = swap a b * ν := by rw [hν, ← mul_assoc, swap_mul_self, one_mul]
      conv_lhs => rw [this]
      rw [Perm.sign_mul, Perm.sign_swap (Ne.symm ha), neg_one_mul]
    have := ih _ (by omega) ν rfl hν2
    rw [hs, hcard, pow_add, Complex.I_sq]
    push_cast
    linear_combination this
theorem sachs (G : SimpleGraph V) (x : ℝ) :
    W G univ x = ∑ τ ∈ longs G, ((Perm.sign τ : ℤ) : ℂ) * Complex.I ^ τ.support.card * (m G x (univ \ τ.support) : ℂ) := by
  classical
  have h0 : W G univ x = ∑ σ : Perm V, ((Perm.sign σ : ℤ) : ℂ) * ∏ i, BicW.M G x (σ i) i := by
    rw [BicW.W_eq G univ x (id : V → V) Function.injective_id (fun v => by simp), Matrix.det_apply']
    rfl
  set good : Finset (Perm V) := univ.filter (fun σ => ∀ a, σ a ≠ a → G.Adj a (σ a)) with hgood
  have h1 : W G univ x = ∑ σ ∈ good, ((Perm.sign σ : ℤ) : ℂ) * ((x : ℂ) ^ (univ \ σ.support).card * Complex.I ^ σ.support.card) := by
    rw [h0, ← sum_subset (subset_univ good)]
    · refine sum_congr rfl (fun σ hσ => ?_)
      rw [hgood, mem_filter] at hσ
      congr 1
      rw [← prod_sdiff (subset_univ σ.support)]
      congr 1
      · rw [← prod_const]
        refine prod_congr rfl (fun i hi => ?_)
        have : σ i = i := by simpa using (mem_sdiff.1 hi).2
        rw [this, BicW.M_self]
      · rw [← prod_const]
        refine prod_congr rfl (fun i hi => ?_)
        have hne := Perm.mem_support.1 hi
        exact BicW.M_adj G (hσ.2 i hne).symm
    · intro σ _ hσ
      rw [hgood, mem_filter, not_and] at hσ
      obtain ⟨a, ha⟩ := not_forall.1 (hσ (mem_univ _))
      obtain ⟨hne, hn⟩ := Classical.not_imp.1 ha
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ a) (BicW.M_zero G hne (fun k => hn k.symm)))
  have inv : ∀ σ : Perm V, ∀ a, (σ (σ (σ a)) ≠ σ a) ↔ (σ (σ a) ≠ a) := by
    intro σ a
    exact not_congr ⟨fun k => σ.injective k, fun k => by rw [k]⟩
  let lp : Perm V → Perm V := fun σ =>
    Perm.ofSubtype (σ.subtypePerm (p := fun a => σ (σ a) ≠ a) (fun a => inv σ a))
  have lp_val : ∀ σ a, lp σ a = if σ (σ a) ≠ a then σ a else a := by
    intro σ a
    by_cases h : σ (σ a) ≠ a
    · rw [if_pos h]
      exact (Perm.ofSubtype_apply_of_mem (σ.subtypePerm (p := fun a => σ (σ a) ≠ a) (fun a => inv σ a)) h).trans rfl
    · rw [if_neg h]
      exact Perm.ofSubtype_apply_of_not_mem _ h
  have maps : ∀ σ ∈ good, lp σ ∈ longs G := by
    intro σ hσ
    rw [hgood, mem_filter] at hσ
    rw [mem_longs]
    intro a ha
    rw [lp_val] at ha
    split_ifs at ha with h
    swap
    · exact absurd rfl ha
    have e1 : lp σ a = σ a := by rw [lp_val, if_pos h]
    have e2 : lp σ (σ a) = σ (σ a) := by rw [lp_val, if_pos ((inv σ a).2 h)]
    rw [e1, e2]
    exact ⟨hσ.2 a ha, h⟩
  rw [h1, ← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl (fun τ hτ => ?_)
  rw [mem_longs] at hτ
  have disj : ∀ μ ∈ invs G (univ \ τ.support), Perm.Disjoint τ μ := by
    intro μ hμ a
    rw [mem_invs] at hμ
    by_cases h : μ a = a
    · exact Or.inr h
    · left
      have := ((hμ a).2 h).1
      rw [mem_sdiff, Perm.mem_support, not_not] at this
      exact this.2
  have facts : ∀ μ ∈ invs G (univ \ τ.support), τ * μ ∈ good ∧ lp (τ * μ) = τ := by
    intro μ hμ
    have d := disj μ hμ
    rw [mem_invs] at hμ
    have onT : ∀ a, τ a ≠ a → (τ * μ) a = τ a := by
      intro a ha
      have : μ a = a := (d a).resolve_left ha
      rw [Perm.mul_apply, this]
    have offT : ∀ a, τ a = a → (τ * μ) a = μ a := by
      intro a ha
      have h2 : τ (μ a) = μ a := by
        by_cases h : μ a = a
        · rw [h, ha]
        refine (d (μ a)).resolve_right (fun k => ?_)
        rw [(hμ a).1] at k
        exact h k.symm
      rw [Perm.mul_apply, h2]
    constructor
    · rw [hgood, mem_filter]
      refine ⟨mem_univ _, fun a ha => ?_⟩
      by_cases h : τ a = a
      · rw [offT a h] at ha ⊢
        exact ((hμ a).2 ha).2
      · rw [onT a h]
        exact (hτ a h).1
    · ext a
      rw [lp_val]
      by_cases h : τ a = a
      · have h2 : (τ * μ) ((τ * μ) a) = a := by
          rw [offT a h]
          have : τ (μ a) = μ a := by
            by_cases k : μ a = a
            · rw [k, h]
            refine (d (μ a)).resolve_right (fun k' => ?_)
            rw [(hμ a).1] at k'
            exact k k'.symm
          rw [offT _ this, (hμ a).1]
        rw [if_neg (not_not.2 h2), h]
      · have h3 : τ (τ a) ≠ τ a := fun k => h (τ.injective k)
        rw [onT a h, onT _ h3, if_pos (hτ a h).2]
  have back : ∀ σ ∈ good.filter (fun σ => lp σ = τ), τ⁻¹ * σ ∈ invs G (univ \ τ.support) := by
    intro σ hσ
    rw [mem_filter, hgood, mem_filter] at hσ
    obtain ⟨⟨-, hg⟩, rfl⟩ := hσ
    have val : ∀ a, ((lp σ)⁻¹ * σ) a = if σ (σ a) ≠ a then a else σ a := by
      intro a
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
      split_ifs with h
      · rw [lp_val, if_pos h]
      · rw [lp_val, if_neg]
        rw [not_not] at h ⊢
        rw [h]
    rw [mem_invs]
    intro a
    by_cases h : σ (σ a) ≠ a
    · have e : ((lp σ)⁻¹ * σ) a = a := by rw [val, if_pos h]
      rw [e, e]
      exact ⟨rfl, fun k => absurd rfl k⟩
    have e : ((lp σ)⁻¹ * σ) a = σ a := by rw [val, if_neg h]
    rw [not_not] at h
    have h' : ¬(σ (σ (σ a)) ≠ σ a) := by rw [not_not, h]
    rw [e]
    refine ⟨by rw [val, if_neg h', h], fun k => ⟨?_, hg a k⟩⟩
    rw [mem_sdiff, Perm.mem_support, not_not, lp_val, if_neg (not_not.2 h)]
    exact ⟨mem_univ _, rfl⟩
  rw [m]
  push_cast
  rw [mul_sum]
  refine sum_bij' (fun σ _ => τ⁻¹ * σ) (fun μ _ => τ * μ) back ?_ ?_ ?_ ?_
  · intro μ hμ
    rw [mem_filter]
    exact facts μ hμ
  · intro σ _
    rw [mul_inv_cancel_left]
  · intro μ _
    rw [inv_mul_cancel_left]
  · intro σ hσ
    have hμ := back σ hσ
    set μ := τ⁻¹ * σ with hμd
    have e : σ = τ * μ := by rw [hμd, mul_inv_cancel_left]
    have d := disj μ hμ
    have sg := sign_inv _ μ rfl (fun a => ((mem_invs.1 hμ) a).1)
    have c : σ.support.card = τ.support.card + μ.support.card := by
      rw [e, d.card_support_mul]
    have u : univ \ σ.support = (univ \ τ.support) \ μ.support := by
      rw [e, d.support_mul]
      exact sdiff_sdiff_left.symm
    have s : Perm.sign σ = Perm.sign τ * Perm.sign μ := by rw [e, Perm.sign_mul]
    rw [c, u, s, pow_add]
    push_cast
    linear_combination (((Perm.sign τ : ℤ) : ℂ) * (x : ℂ) ^ ((univ \ τ.support) \ μ.support).card
      * Complex.I ^ τ.support.card) * sg
end
section
open Bic.Core
variable {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]
variable {k : ι → ℕ} {s t : ι → B}
def Simp (k : ι → ℕ) (s t : ι → B) : Prop :=
  (∀ i, s i ≠ t i) ∧ ∀ i j, k i = 0 → k j = 0 → (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j
theorem node_mid {i : ι} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ k i) :
    node k s t i j = .inr ⟨i, ⟨j - 1, by omega⟩⟩ := by
  unfold node
  rw [if_neg (by omega), dif_pos (show j - 1 < k i by omega)]
theorem node_cases {i : ι} {j : ℕ} (h : j ≤ k i + 1) :
    (j = 0 ∧ node k s t i j = .inl (s i)) ∨ (j = k i + 1 ∧ node k s t i j = .inl (t i)) ∨
      (∃ h : 1 ≤ j ∧ j ≤ k i, node k s t i j = .inr ⟨i, ⟨j - 1, by omega⟩⟩) := by
  by_cases h0 : j = 0
  · exact Or.inl ⟨h0, h0 ▸ node_zero (k := k) (s := s) (t := t) i⟩
  by_cases h1 : j = k i + 1
  · exact Or.inr (Or.inl ⟨h1, h1 ▸ node_last (k := k) (s := s) (t := t) i⟩)
  exact Or.inr (Or.inr ⟨by omega, node_mid (by omega) (by omega)⟩)
theorem node_inr {i i' : ι} {j j' : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ k i) (h3 : j' ≤ k i' + 1)
    (e : node k s t i j = node k s t i' j') : i = i' ∧ j = j' := by
  rw [node_mid h1 h2] at e
  rcases node_cases (s := s) (t := t) h3 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hh, h⟩
  · rw [h] at e; exact absurd e Sum.inr_ne_inl
  · rw [h] at e; exact absurd e Sum.inr_ne_inl
  · rw [h] at e
    have e' := Sum.inr.inj e
    have a : i = i' := congrArg Sigma.fst e'
    subst a
    have b : j - 1 = j' - 1 := by
      have := eq_of_heq (Sigma.mk.inj e').2
      exact congrArg Fin.val this
    exact ⟨rfl, by omega⟩
theorem node_inj (hS : Simp k s t) {i : ι} {j j' : ℕ} (h : j ≤ k i + 1) (h' : j' ≤ k i + 1)
    (e : node k s t i j = node k s t i j') : j = j' := by
  by_cases a : 1 ≤ j ∧ j ≤ k i
  · exact (node_inr a.1 a.2 h' e).2
  by_cases b : 1 ≤ j' ∧ j' ≤ k i
  · exact (node_inr b.1 b.2 h e.symm).2.symm
  have c : j = 0 ∨ j = k i + 1 := by omega
  have d : j' = 0 ∨ j' = k i + 1 := by omega
  rcases c with c | c <;> rcases d with d | d
  · omega
  · rw [c, d, node_zero, node_last] at e
    exact absurd (Sum.inl.inj e) (hS.1 i)
  · rw [c, d, node_zero, node_last] at e
    exact absurd (Sum.inl.inj e).symm (hS.1 i)
  · omega
theorem node_adj (hS : Simp k s t) {i : ι} {j : ℕ} (h : j ≤ k i) :
    (Chain k s t).Adj (node k s t i j) (node k s t i (j + 1)) := by
  have hne : node k s t i j ≠ node k s t i (j + 1) := fun e => by
    have := node_inj hS (by omega) (by omega) e
    omega
  refine ⟨hne, ?_⟩
  by_cases h0 : j = 0
  · subst h0
    rw [node_zero]
    by_cases hk : k i = 0
    · rw [show (0 : ℕ) + 1 = k i + 1 by omega, node_last]
      exact Or.inl ⟨i, hk, rfl, rfl⟩
    · rw [node_mid (by omega) (by omega)]
      exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  · rw [node_mid (show 1 ≤ j by omega) h]
    by_cases hk : j = k i
    · rw [show j + 1 = k i + 1 by omega, node_last]
      exact Or.inr (Or.inr ⟨rfl, show j - 1 + 1 = k i by omega⟩)
    · rw [node_mid (show 1 ≤ j + 1 by omega) (by omega)]
      exact Or.inl ⟨rfl, show j + 1 - 1 = j - 1 + 1 by omega⟩
theorem chain_edge {a c : B ⊕ Σ i, Fin (k i)} (h : (Chain k s t).Adj a c) :
    ∃ i j, j ≤ k i ∧ ((a = node k s t i j ∧ c = node k s t i (j + 1)) ∨
      (c = node k s t i j ∧ a = node k s t i (j + 1))) := by
  have key : ∀ (p : Σ i, Fin (k i)) (u : B ⊕ Σ i, Fin (k i)), (Chain k s t).Adj (.inr p) u →
      ∃ i j, j ≤ k i ∧ ((Sum.inr p = node k s t i j ∧ u = node k s t i (j + 1)) ∨
        (u = node k s t i j ∧ Sum.inr p = node k s t i (j + 1))) := by
    rintro ⟨i, j⟩ u hu
    have hj := j.isLt
    rcases adj_int hu with e | e
    · exact ⟨i, j.val, by omega, Or.inr ⟨e, (node_int (k := k) (s := s) (t := t) i j).symm⟩⟩
    · exact ⟨i, j.val + 1, by omega, Or.inl ⟨(node_int (k := k) (s := s) (t := t) i j).symm, e⟩⟩
  rcases a with b | p
  swap
  · exact key p c h
  rcases c with b' | p
  swap
  · obtain ⟨i, j, hj, e⟩ := key p (.inl b) h.symm
    refine ⟨i, j, hj, ?_⟩
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · exact Or.inl ⟨e1, e2⟩
  have h' : (Sum.inl b : B ⊕ Σ i, Fin (k i)) ≠ .inl b' ∧
      (chainRel k s t (.inl b) (.inl b') ∨ chainRel k s t (.inl b') (.inl b)) := h
  obtain ⟨-, ⟨i, hk, h1, h2⟩ | ⟨i, hk, h1, h2⟩⟩ := h'
  · refine ⟨i, 0, by omega, Or.inl ?_⟩
    rw [node_zero, show (0 : ℕ) + 1 = k i + 1 by omega, node_last, h1, h2]
    exact ⟨rfl, rfl⟩
  · refine ⟨i, 0, by omega, Or.inr ?_⟩
    rw [node_zero, show (0 : ℕ) + 1 = k i + 1 by omega, node_last, h1, h2]
    exact ⟨rfl, rfl⟩
theorem edge_ear (hS : Simp k s t) {i i' : ι} {j j' : ℕ} (hj : j ≤ k i) (hj' : j' ≤ k i')
    (h : (node k s t i j = node k s t i' j' ∧ node k s t i (j + 1) = node k s t i' (j' + 1)) ∨
      (node k s t i j = node k s t i' (j' + 1) ∧ node k s t i (j + 1) = node k s t i' j')) : i = i' := by
  by_cases hk : k i = 0
  swap
  · have : (1 ≤ j ∧ j ≤ k i) ∨ (1 ≤ j + 1 ∧ j + 1 ≤ k i) := by omega
    rcases this with a | a
    · rcases h with ⟨e, _⟩ | ⟨e, _⟩
      · exact (node_inr a.1 a.2 (by omega) e).1
      · exact (node_inr a.1 a.2 (by omega) e).1
    · rcases h with ⟨_, e⟩ | ⟨_, e⟩
      · exact (node_inr a.1 a.2 (by omega) e).1
      · exact (node_inr a.1 a.2 (by omega) e).1
  by_cases hk' : k i' = 0
  swap
  · have : (1 ≤ j' ∧ j' ≤ k i') ∨ (1 ≤ j' + 1 ∧ j' + 1 ≤ k i') := by omega
    rcases this with a | a
    · rcases h with ⟨e, _⟩ | ⟨_, e⟩
      · exact (node_inr a.1 a.2 (by omega) e.symm).1.symm
      · exact (node_inr a.1 a.2 (by omega) e.symm).1.symm
    · rcases h with ⟨_, e⟩ | ⟨e, _⟩
      · exact (node_inr a.1 a.2 (by omega) e.symm).1.symm
      · exact (node_inr a.1 a.2 (by omega) e.symm).1.symm
  have hj0 : j = 0 := by omega
  have hj0' : j' = 0 := by omega
  subst hj0 hj0'
  have a : node k s t i (0 + 1) = .inl (t i) := by
    rw [show (0 : ℕ) + 1 = k i + 1 by omega, node_last]
  have b : node k s t i' (0 + 1) = .inl (t i') := by
    rw [show (0 : ℕ) + 1 = k i' + 1 by omega, node_last]
  rw [node_zero, node_zero, a, b] at h
  refine hS.2 i i' hk hk' ?_
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨Sum.inl.inj e1, Sum.inl.inj e2⟩
  · exact Or.inr ⟨Sum.inl.inj e1, Sum.inl.inj e2⟩
def flp (f : ι → Fin 3) : ι → Fin 3 := fun i => if f i = 1 then 2 else if f i = 2 then 1 else 0
def outs (s t : ι → B) (f : ι → Fin 3) (b : B) : Finset ι :=
  univ.filter (fun i => (f i = 1 ∧ s i = b) ∨ (f i = 2 ∧ t i = b))
def ins (s t : ι → B) (f : ι → Fin 3) (b : B) : Finset ι :=
  univ.filter (fun i => (f i = 1 ∧ t i = b) ∨ (f i = 2 ∧ s i = b))
def Valid (s t : ι → B) (f : ι → Fin 3) : Prop := ∀ b, (outs s t f b).card ≤ 1 ∧ (outs s t f b).card = (ins s t f b).card
instance (s t : ι → B) : DecidablePred (Valid s t) := fun f => by
  unfold Valid; infer_instance
def used (f : ι → Fin 3) : Finset ι := univ.filter (fun i => f i ≠ 0)
theorem fin3 (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega
theorem flp_flp (f : ι → Fin 3) : flp (flp f) = f := by
  funext i
  unfold flp
  rcases fin3 (f i) with h | h | h <;> simp [h]
theorem flp_one (f : ι → Fin 3) (i : ι) : flp f i = 1 ↔ f i = 2 := by
  unfold flp
  rcases fin3 (f i) with h | h | h <;> simp [h]
theorem flp_two (f : ι → Fin 3) (i : ι) : flp f i = 2 ↔ f i = 1 := by
  unfold flp
  rcases fin3 (f i) with h | h | h <;> simp [h]
theorem outs_flp (f : ι → Fin 3) (b : B) : outs s t (flp f) b = ins s t f b := by
  ext i
  simp only [outs, ins, mem_filter, mem_univ, true_and, flp_one, flp_two]
  exact or_comm
theorem ins_flp (f : ι → Fin 3) (b : B) : ins s t (flp f) b = outs s t f b := by
  have := outs_flp (s := s) (t := t) (flp f) b
  rw [flp_flp] at this
  exact this.symm
theorem valid_flp {f : ι → Fin 3} (h : Valid s t f) : Valid s t (flp f) := fun b => by
  rw [outs_flp, ins_flp]
  exact ⟨(h b).2 ▸ (h b).1, (h b).2.symm⟩
noncomputable def nxt (k : ι → ℕ) (s t : ι → B) (f : ι → Fin 3) : (B ⊕ Σ i, Fin (k i)) → (B ⊕ Σ i, Fin (k i))
  | .inl b => if h : (outs s t f b).Nonempty then
      (if f h.choose = 1 then node k s t h.choose 1 else node k s t h.choose (k h.choose)) else .inl b
  | .inr p => if f p.1 = 1 then node k s t p.1 (p.2.val + 2)
      else if f p.1 = 2 then node k s t p.1 p.2.val else .inr p
theorem nxt_branch {f : ι → Fin 3} (hf : Valid s t f) {b : B} {i : ι} (hi : i ∈ outs s t f b) :
    nxt k s t f (.inl b) = if f i = 1 then node k s t i 1 else node k s t i (k i) := by
  have hne : (outs s t f b).Nonempty := ⟨i, hi⟩
  have : hne.choose = i := card_le_one.1 (hf b).1 _ hne.choose_spec _ hi
  simp only [nxt, dif_pos hne, this]
theorem nxt_fwd {f : ι → Fin 3} (hf : Valid s t f) {i : ι} (hi : f i = 1) {j : ℕ} (hj : j ≤ k i) :
    nxt k s t f (node k s t i j) = node k s t i (j + 1) := by
  by_cases h0 : j = 0
  · subst h0
    have m : i ∈ outs s t f (s i) := mem_filter.2 ⟨mem_univ _, Or.inl ⟨hi, rfl⟩⟩
    rw [node_zero, nxt_branch hf m, if_pos hi]
  · rw [node_mid (by omega) hj]
    simp only [nxt, if_pos hi]
    congr 1
    omega
theorem nxt_bwd {f : ι → Fin 3} (hf : Valid s t f) {i : ι} (hi : f i = 2) {j : ℕ} (hj : j ≤ k i) :
    nxt k s t f (node k s t i (j + 1)) = node k s t i j := by
  have h1 : f i ≠ 1 := by rw [hi]; decide
  by_cases h0 : j = k i
  · have m : i ∈ outs s t f (t i) := mem_filter.2 ⟨mem_univ _, Or.inr ⟨hi, rfl⟩⟩
    rw [h0, node_last, nxt_branch hf m, if_neg h1]
  · rw [node_mid (by omega) (by omega)]
    simp only [nxt, if_neg h1, if_pos hi]
    congr 1
theorem nxt_moved (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) {a : B ⊕ Σ i, Fin (k i)}
    (ha : nxt k s t f a ≠ a) :
    ∃ i j, j ≤ k i ∧ ((f i = 1 ∧ a = node k s t i j) ∨ (f i = 2 ∧ a = node k s t i (j + 1))) := by
  rcases a with b | ⟨i, j⟩
  · by_cases h : (outs s t f b).Nonempty
    · obtain ⟨i, hi⟩ := h
      rcases (mem_filter.1 hi).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, 0, by omega, Or.inl ⟨h1, by rw [node_zero, h2]⟩⟩
      · exact ⟨i, k i, le_rfl, Or.inr ⟨h1, by rw [node_last, h2]⟩⟩
    · exact absurd (by simp only [nxt, dif_neg h]) ha
  · have hj := j.isLt
    rcases fin3 (f i) with h | h | h
    · have h1 : f i ≠ 1 := by rw [h]; decide
      have h2 : f i ≠ 2 := by rw [h]; decide
      exact absurd (by simp only [nxt, if_neg h1, if_neg h2]) ha
    · exact ⟨i, j.val + 1, by omega, Or.inl ⟨h, (node_int (k := k) (s := s) (t := t) i j).symm⟩⟩
    · exact ⟨i, j.val, by omega, Or.inr ⟨h, (node_int (k := k) (s := s) (t := t) i j).symm⟩⟩
theorem nxt_inv (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) (a : B ⊕ Σ i, Fin (k i)) :
    nxt k s t (flp f) (nxt k s t f a) = a := by
  have hf' := valid_flp hf
  by_cases ha : nxt k s t f a = a
  swap
  · obtain ⟨i, j, hj, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := nxt_moved hS hf ha
    · rw [nxt_fwd hf h hj, nxt_bwd hf' ((flp_two f i).2 h) hj]
    · rw [nxt_bwd hf h hj, nxt_fwd hf' ((flp_one f i).2 h) hj]
  rw [ha]
  rcases a with b | ⟨i, j⟩
  · have h0 : ¬ (outs s t f b).Nonempty := by
      intro hne
      obtain ⟨i, hi⟩ := hne
      rw [nxt_branch hf hi] at ha
      rcases (mem_filter.1 hi).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, ← h2, ← node_zero (k := k) (s := s) (t := t) i] at ha
        have := node_inj hS (by omega) (by omega) ha
        omega
      · have h3 : f i ≠ 1 := by rw [h1]; decide
        rw [if_neg h3, ← h2, ← node_last (k := k) (s := s) (t := t) i] at ha
        have := node_inj hS (by omega) (by omega) ha
        omega
    have h1 : ¬ (outs s t (flp f) b).Nonempty := by
      rw [outs_flp, ← card_pos, ← (hf b).2, card_pos]
      exact h0
    simp only [nxt, dif_neg h1]
  · have hj := j.isLt
    rcases fin3 (f i) with h | h | h
    · have h1 : flp f i ≠ 1 := by rw [Ne, flp_one, h]; decide
      have h2 : flp f i ≠ 2 := by rw [Ne, flp_two, h]; decide
      simp only [nxt, if_neg h1, if_neg h2]
    · rw [← node_int (k := k) (s := s) (t := t) i j, nxt_fwd hf h (by omega)] at ha
      have := node_inj hS (by omega) (by omega) ha
      omega
    · rw [← node_int (k := k) (s := s) (t := t) i j, nxt_bwd hf h (by omega)] at ha
      have := node_inj hS (by omega) (by omega) ha
      omega
noncomputable def rho (hS : Simp k s t) (f : ι → Fin 3) : Perm (B ⊕ Σ i, Fin (k i)) := by
  classical
  exact if h : Valid s t f then
    ⟨nxt k s t f, nxt k s t (flp f), nxt_inv hS h, fun a => by
      have := nxt_inv hS (valid_flp h) a
      rwa [flp_flp] at this⟩
    else 1
theorem rho_apply (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) (a : B ⊕ Σ i, Fin (k i)) :
    rho hS f a = nxt k s t f a := by
  unfold rho
  rw [dif_pos hf]
  rfl
theorem rho_fwd (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) {i : ι} (hi : f i = 1) {j : ℕ} (hj : j ≤ k i) :
    rho hS f (node k s t i j) = node k s t i (j + 1) := by
  rw [rho_apply hS hf, nxt_fwd hf hi hj]
theorem rho_bwd (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) {i : ι} (hi : f i = 2) {j : ℕ} (hj : j ≤ k i) :
    rho hS f (node k s t i (j + 1)) = node k s t i j := by
  rw [rho_apply hS hf, nxt_bwd hf hi hj]
theorem rho_moved (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) {a : B ⊕ Σ i, Fin (k i)}
    (ha : rho hS f a ≠ a) :
    ∃ i j, j ≤ k i ∧ ((f i = 1 ∧ a = node k s t i j) ∨ (f i = 2 ∧ a = node k s t i (j + 1))) :=
  nxt_moved hS hf (by rwa [rho_apply hS hf] at ha)
theorem rho_inv (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) : (rho hS f)⁻¹ = rho hS (flp f) := by
  refine inv_eq_of_mul_eq_one_left (Equiv.ext fun a => ?_)
  rw [Perm.mul_apply, rho_apply hS (valid_flp hf), rho_apply hS hf, nxt_inv hS hf]
  rfl
theorem rho_node_ne (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) {i : ι} (hi : f i ≠ 0) {j : ℕ}
    (hj : j ≤ k i + 1) : rho hS f (node k s t i j) ≠ node k s t i j := by
  have ne : ∀ a b, a ≤ k i + 1 → b ≤ k i + 1 → a ≠ b → node k s t i a ≠ node k s t i b :=
    fun a b ha hb h e => h (node_inj hS ha hb e)
  rcases fin3 (f i) with h | h | h
  · exact absurd h hi
  · by_cases hj' : j ≤ k i
    · rw [rho_fwd hS hf h hj']
      exact ne _ _ (by omega) hj (by omega)
    · intro e
      have : rho hS f (node k s t i (k i)) = node k s t i j := by
        rw [rho_fwd hS hf h le_rfl, show j = k i + 1 by omega]
      have := (rho hS f).injective (this.trans e.symm)
      exact ne _ _ (by omega) hj (by omega) this
  · by_cases hj' : 1 ≤ j
    · obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
      rw [rho_bwd hS hf h (by omega)]
      exact ne _ _ (by omega) hj (by omega)
    · have j0 : j = 0 := by omega
      subst j0
      intro e
      have : rho hS f (node k s t i 1) = node k s t i 0 := rho_bwd hS hf h (Nat.zero_le _)
      have := (rho hS f).injective (this.trans e.symm)
      exact ne _ _ (by omega) (by omega) (by omega) this
theorem rho_long (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) : rho hS f ∈ longs (Chain k s t) := by
  have fwd : ∀ g : ι → Fin 3, Valid s t g → ∀ i j, j ≤ k i → g i = 1 →
      (Chain k s t).Adj (node k s t i j) (rho hS g (node k s t i j)) ∧
        rho hS g (rho hS g (node k s t i j)) ≠ node k s t i j := by
    intro g hg i j hj h
    rw [rho_fwd hS hg h hj]
    refine ⟨node_adj hS hj, fun e => ?_⟩
    by_cases hj' : j + 1 ≤ k i
    · rw [rho_fwd hS hg h hj'] at e
      have := node_inj hS (by omega) (by omega) e
      omega
    have jk : j = k i := by omega
    have hne : rho hS g (node k s t i (j + 1)) ≠ node k s t i (j + 1) :=
      rho_node_ne hS hg (by rw [h]; decide) (by omega)
    obtain ⟨i', j', hj2, ⟨h', e'⟩ | ⟨h', e'⟩⟩ := rho_moved hS hg hne
    · rw [e', rho_fwd hS hg h' hj2] at e
      have := edge_ear hS hj hj2 (Or.inr ⟨e.symm, e'⟩)
      subst this
      rw [jk, node_last] at e'
      rw [jk] at e
      have a := node_inj hS (by omega) (by omega) e
      have b : node k s t i (k i + 1) = node k s t i j' := by rw [node_last]; exact e'
      have := node_inj hS (by omega) (by omega) b
      omega
    · rw [e', rho_bwd hS hg h' hj2] at e
      have := edge_ear hS hj hj2 (Or.inl ⟨e.symm, e'⟩)
      subst this
      rw [h] at h'
      exact absurd h' (by decide)
  rw [mem_longs]
  intro a ha
  obtain ⟨i, j, hj, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := rho_moved hS hf ha
  · exact fwd f hf i j hj h
  have h' : flp f i = 1 := (flp_one f i).2 h
  have e1 : rho hS f (node k s t i (j + 1)) = node k s t i j := rho_bwd hS hf h hj
  refine ⟨by rw [e1]; exact (node_adj hS hj).symm, fun e => ?_⟩
  rw [e1] at e
  refine (fwd (flp f) (valid_flp hf) i j hj h').2 ?_
  have i1 : rho hS (flp f) (node k s t i (j + 1)) = node k s t i j := by
    rw [← rho_inv hS hf, Perm.inv_eq_iff_eq, e]
  have i2 : rho hS (flp f) (node k s t i j) = node k s t i (j + 1) := rho_fwd hS (valid_flp hf) h' hj
  rw [i2, i1]
noncomputable def code (k : ι → ℕ) (s t : ι → B) (τ : Perm (B ⊕ Σ i, Fin (k i))) : ι → Fin 3 := fun i =>
  if τ (node k s t i 0) = node k s t i 1 then 1 else if τ (node k s t i 1) = node k s t i 0 then 2 else 0
theorem long_inv {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {τ : Perm V} (h : τ ∈ longs G) :
    τ⁻¹ ∈ longs G := by
  rw [mem_longs] at h ⊢
  intro a ha
  have e : τ (τ⁻¹ a) = a := by simp
  have hm : τ (τ⁻¹ a) ≠ τ⁻¹ a := by rw [e]; exact Ne.symm ha
  have h1 := h _ hm
  rw [e] at h1
  refine ⟨h1.1.symm, fun k => h1.2 ?_⟩
  have := congrArg τ k
  rw [show τ (τ⁻¹ (τ⁻¹ a)) = τ⁻¹ a from by simp] at this
  exact this.symm
theorem prop_fwd (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) {i : ι} {j : ℕ}
    (hj : j < k i) (h : τ (node k s t i j) = node k s t i (j + 1)) :
    τ (node k s t i (j + 1)) = node k s t i (j + 2) := by
  rw [mem_longs] at hτ
  have ne : node k s t i j ≠ node k s t i (j + 1) := (node_adj hS (by omega : j ≤ k i)).ne
  have m0 : τ (node k s t i j) ≠ node k s t i j := by rw [h]; exact ne.symm
  have m1 : τ (node k s t i (j + 1)) ≠ node k s t i (j + 1) := fun e => ne (τ.injective (h.trans e.symm))
  have adj := (hτ _ m1).1
  have e := node_mid (k := k) (s := s) (t := t) (i := i) (j := j + 1) (by omega) (by omega)
  have adj' := adj
  rw [e] at adj'
  rcases adj_int adj' with c | c
  · rw [← e, show ((⟨j + 1 - 1, by omega⟩ : Fin (k i)).val) = j from rfl] at c
    have := (hτ _ m0).2
    rw [h] at this
    exact absurd c this
  · rw [← e] at c
    exact c
theorem prop_bwd (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) {i : ι} {j : ℕ}
    (hj : j < k i) (h : τ (node k s t i (j + 1)) = node k s t i (j + 2)) :
    τ (node k s t i j) = node k s t i (j + 1) := by
  have h' := mem_longs.1 hτ
  have e := node_mid (k := k) (s := s) (t := t) (i := i) (j := j + 1) (by omega) (by omega)
  have ne : node k s t i (j + 1) ≠ node k s t i (j + 2) := (node_adj hS (by omega : j + 1 ≤ k i)).ne
  set a := node k s t i (j + 1) with ha
  set c := τ⁻¹ a with hc
  have tc : τ c = a := by simp [hc]
  have m1 : τ a ≠ a := by rw [h]; exact ne.symm
  have mc : τ c ≠ c := by
    rw [tc]
    intro k0
    have h3 := tc
    rw [← k0] at h3
    exact m1 h3
  have adj := (h' _ mc).1
  rw [tc] at adj
  have adj' := adj.symm
  rw [e] at adj'
  rcases adj_int adj' with d | d
  · rw [show ((⟨j + 1 - 1, by omega⟩ : Fin (k i)).val) = j from rfl] at d
    rw [← d]
    exact tc
  · rw [show ((⟨j + 1 - 1, by omega⟩ : Fin (k i)).val + 2) = j + 2 from rfl] at d
    exact absurd (show τ (τ c) = c by rw [tc, h, d]) (h' _ mc).2
theorem prop_all (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) {i : ι} {p : ℕ}
    (hp : p ≤ k i) (h : τ (node k s t i p) = node k s t i (p + 1)) :
    ∀ j ≤ k i, τ (node k s t i j) = node k s t i (j + 1) := by
  have down : ∀ q, q ≤ k i → τ (node k s t i q) = node k s t i (q + 1) → τ (node k s t i 0) = node k s t i 1 := by
    intro q
    induction q with
    | zero => exact fun _ h => h
    | succ q ih =>
      intro hq h
      exact ih (by omega) (prop_bwd hS hτ (by omega) h)
  have h0 := down p hp h
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    exact prop_fwd hS hτ (by omega) (ih (by omega))
theorem code_one (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) {i : ι}
    (h : code k s t τ i = 1) : ∀ j ≤ k i, τ (node k s t i j) = node k s t i (j + 1) := by
  unfold code at h
  split_ifs at h with h1 h2
  · exact prop_all hS hτ (Nat.zero_le _) h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)
theorem code_two (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) {i : ι}
    (h : code k s t τ i = 2) : ∀ j ≤ k i, τ (node k s t i (j + 1)) = node k s t i j := by
  unfold code at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  swap
  · exact absurd h (by decide)
  have h3 : τ⁻¹ (node k s t i 0) = node k s t i (0 + 1) := by rw [Perm.inv_eq_iff_eq]; exact h2.symm
  intro j hj
  have := prop_all hS (long_inv hτ) (Nat.zero_le _) h3 j hj
  rw [Perm.inv_eq_iff_eq] at this
  exact this.symm
theorem not_both (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) {i : ι}
    (h1 : τ (node k s t i 0) = node k s t i 1) : τ (node k s t i 1) ≠ node k s t i 0 := by
  intro h2
  have m : τ (node k s t i 0) ≠ node k s t i 0 := by rw [h1]; exact (node_adj hS (Nat.zero_le _)).ne.symm
  have := ((mem_longs.1 hτ) _ m).2
  rw [h1] at this
  exact this h2
theorem code_inv (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) :
    code k s t τ⁻¹ = flp (code k s t τ) := by
  funext i
  have a : (τ⁻¹ (node k s t i 0) = node k s t i 1) ↔ τ (node k s t i 1) = node k s t i 0 := by
    rw [Perm.inv_eq_iff_eq]; exact eq_comm
  have b : (τ⁻¹ (node k s t i 1) = node k s t i 0) ↔ τ (node k s t i 0) = node k s t i 1 := by
    rw [Perm.inv_eq_iff_eq]; exact eq_comm
  unfold flp code
  simp only [a, b]
  by_cases h1 : τ (node k s t i 0) = node k s t i 1
  · have h2 := not_both hS hτ h1
    simp [h1, h2]
  · by_cases h2 : τ (node k s t i 1) = node k s t i 0 <;> simp [h1, h2]
theorem code_outs (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) (b : B) :
    (outs s t (code k s t τ) b).card = if τ (.inl b) = .inl b then 0 else 1 := by
  have val : ∀ i ∈ outs s t (code k s t τ) b, ∃ j, j ≤ k i ∧
      ((node k s t i j = .inl b ∧ τ (.inl b) = node k s t i (j + 1)) ∨
       (node k s t i (j + 1) = .inl b ∧ τ (.inl b) = node k s t i j)) := by
    intro i hi
    rcases (mem_filter.1 hi).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e : node k s t i 0 = .inl b := by rw [node_zero, h2]
      refine ⟨0, Nat.zero_le _, Or.inl ⟨e, ?_⟩⟩
      rw [← e]
      exact code_one hS hτ h1 0 (Nat.zero_le _)
    · have e : node k s t i (k i + 1) = .inl b := by rw [node_last, h2]
      refine ⟨k i, le_rfl, Or.inr ⟨e, ?_⟩⟩
      rw [← e]
      exact code_two hS hτ h1 (k i) le_rfl
  have le : (outs s t (code k s t τ) b).card ≤ 1 := by
    rw [card_le_one]
    intro i hi i' hi'
    obtain ⟨j, hj, h⟩ := val i hi
    obtain ⟨j', hj', h'⟩ := val i' hi'
    refine edge_ear hS hj hj' ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h1.trans h3.symm, h2.symm.trans h4⟩
    · exact Or.inr ⟨h1.trans h3.symm, h2.symm.trans h4⟩
    · exact Or.inr ⟨h2.symm.trans h4, h1.trans h3.symm⟩
    · exact Or.inl ⟨h2.symm.trans h4, h1.trans h3.symm⟩
  split_ifs with h
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := val i hi
    · exact (node_adj hS hj).ne (h1.trans (h.symm.trans h2))
    · exact (node_adj hS hj).ne (h2.symm.trans (h.trans h1.symm))
  · refine le_antisymm le (card_pos.2 ?_)
    have adj := ((mem_longs.1 hτ) _ h).1
    obtain ⟨i, j, hj, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := chain_edge adj
    · have j0 : j = 0 := by
        by_contra c
        rw [node_mid (show 1 ≤ j by omega) hj] at e1
        exact Sum.inl_ne_inr e1
      subst j0
      have hb : s i = b := by rw [node_zero] at e1; exact (Sum.inl.inj e1).symm
      have c : code k s t τ i = 1 := by
        unfold code
        rw [if_pos]
        rw [← e1]; exact e2
      exact ⟨i, mem_filter.2 ⟨mem_univ _, Or.inl ⟨c, hb⟩⟩⟩
    · have jk : j = k i := by
        by_contra c
        rw [node_mid (show 1 ≤ j + 1 by omega) (by omega)] at e2
        exact Sum.inl_ne_inr e2
      have hb : t i = b := by rw [jk, node_last] at e2; exact (Sum.inl.inj e2).symm
      have h3 : τ⁻¹ (node k s t i j) = node k s t i (j + 1) := by
        rw [Perm.inv_eq_iff_eq, ← e2]; exact e1.symm
      have h4 := prop_all hS (long_inv hτ) hj h3 0 (Nat.zero_le _)
      rw [Perm.inv_eq_iff_eq] at h4
      have c : code k s t τ i = 2 := by
        unfold code
        rw [if_neg, if_pos h4.symm]
        intro c
        exact not_both hS hτ c h4.symm
      exact ⟨i, mem_filter.2 ⟨mem_univ _, Or.inr ⟨c, hb⟩⟩⟩
theorem code_valid (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) :
    Valid s t (code k s t τ) := by
  intro b
  have a := code_outs hS hτ b
  have c := code_outs hS (long_inv hτ) b
  rw [code_inv hS hτ, outs_flp] at c
  have e : (τ⁻¹ (.inl b) = .inl b) ↔ τ (.inl b) = .inl b := by
    rw [Perm.inv_eq_iff_eq]; exact eq_comm
  simp only [e] at c
  refine ⟨?_, a.trans c.symm⟩
  rw [a]
  split_ifs <;> omega
theorem rho_code (hS : Simp k s t) {τ : Perm (B ⊕ Σ i, Fin (k i))} (hτ : τ ∈ longs (Chain k s t)) :
    rho hS (code k s t τ) = τ := by
  have hf := code_valid hS hτ
  refine Equiv.ext fun a => ?_
  by_cases h : τ a = a
  · rw [h]
    by_contra c
    obtain ⟨i, j, hj, ⟨h1, e⟩ | ⟨h1, e⟩⟩ := rho_moved hS hf c
    · have := code_one hS hτ h1 j hj
      rw [← e, h, e] at this
      exact (node_adj hS hj).ne this
    · have := code_two hS hτ h1 j hj
      rw [← e, h, e] at this
      exact (node_adj hS hj).ne this.symm
  · have adj := ((mem_longs.1 hτ) _ h).1
    obtain ⟨i, j, hj, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := chain_edge adj
    · have h3 : τ (node k s t i j) = node k s t i (j + 1) := by rw [← e1]; exact e2
      have h0 := prop_all hS hτ hj h3 0 (Nat.zero_le _)
      have c : code k s t τ i = 1 := by unfold code; rw [if_pos h0]
      rw [e2, e1, rho_fwd hS hf c hj]
    · have h3 : τ⁻¹ (node k s t i j) = node k s t i (j + 1) := by
        rw [Perm.inv_eq_iff_eq, ← e2]; exact e1.symm
      have h4 := prop_all hS (long_inv hτ) hj h3 0 (Nat.zero_le _)
      rw [Perm.inv_eq_iff_eq] at h4
      have c : code k s t τ i = 2 := by
        unfold code
        rw [if_neg, if_pos h4.symm]
        intro c
        exact not_both hS hτ c h4.symm
      rw [e1, e2, rho_bwd hS hf c hj]
theorem code_rho (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) : code k s t (rho hS f) = f := by
  funext i
  have ne : node k s t i 0 ≠ node k s t i 1 := (node_adj hS (Nat.zero_le _)).ne
  unfold code
  rcases fin3 (f i) with h | h | h
  · have no : ∀ j l, j ≤ 0 → l ≤ 1 → (rho hS f (node k s t i j) ≠ node k s t i j) →
        rho hS f (node k s t i j) = node k s t i l → ∀ p, p = 0 → (node k s t i p = node k s t i j ∨
          node k s t i p = node k s t i l) → True := fun _ _ _ _ _ _ _ _ _ => trivial
    have key : ∀ a b, a = node k s t i 0 ∧ b = node k s t i 1 ∨ a = node k s t i 1 ∧ b = node k s t i 0 →
        rho hS f a ≠ b := by
      intro a b hab e
      have hne : rho hS f a ≠ a := by
        rcases hab with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [e, x, y]
        · exact ne.symm
        · exact ne
      obtain ⟨i', j', hj', ⟨h', ea⟩ | ⟨h', ea⟩⟩ := rho_moved hS hf hne
      · rw [ea, rho_fwd hS hf h' hj'] at e
        have : i = i' := by
          rcases hab with ⟨x, y⟩ | ⟨x, y⟩
          · exact edge_ear hS (Nat.zero_le _) hj' (Or.inl ⟨x.symm.trans ea, y.symm.trans e.symm⟩)
          · exact edge_ear hS (Nat.zero_le _) hj' (Or.inr ⟨y.symm.trans e.symm, x.symm.trans ea⟩)
        rw [← this, h] at h'
        exact absurd h' (by decide)
      · rw [ea, rho_bwd hS hf h' hj'] at e
        have : i = i' := by
          rcases hab with ⟨x, y⟩ | ⟨x, y⟩
          · exact edge_ear hS (Nat.zero_le _) hj' (Or.inr ⟨x.symm.trans ea, y.symm.trans e.symm⟩)
          · exact edge_ear hS (Nat.zero_le _) hj' (Or.inl ⟨y.symm.trans e.symm, x.symm.trans ea⟩)
        rw [← this, h] at h'
        exact absurd h' (by decide)
    rw [if_neg (key _ _ (Or.inl ⟨rfl, rfl⟩)), if_neg (key _ _ (Or.inr ⟨rfl, rfl⟩)), h]
  · rw [if_pos (rho_fwd hS hf h (Nat.zero_le _)), h]
  · have b : rho hS f (node k s t i 1) = node k s t i 0 := rho_bwd hS hf h (Nat.zero_le _)
    have c : rho hS f (node k s t i 0) ≠ node k s t i 1 := by
      intro c
      have := ((mem_longs.1 (rho_long hS hf)) (node k s t i 0) (by rw [c]; exact ne.symm)).2
      rw [c] at this
      exact this b
    rw [if_neg c, if_pos b, h]
theorem rho_supp (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) : (rho hS f).support = vset k s t (used f) := by
  ext a
  rw [Perm.mem_support]
  constructor
  · intro ha
    have key : ∃ i p, i ∈ used f ∧ p ≤ k i + 1 ∧ a = node k s t i p := by
      obtain ⟨i, j, hj, ⟨h, e⟩ | ⟨h, e⟩⟩ := rho_moved hS hf ha
      · exact ⟨i, j, mem_filter.2 ⟨mem_univ _, by rw [h]; decide⟩, by omega, e⟩
      · exact ⟨i, j + 1, mem_filter.2 ⟨mem_univ _, by rw [h]; decide⟩, by omega, e⟩
    obtain ⟨i, p, hi, hp, e⟩ := key
    rw [e]
    rcases node_cases (s := s) (t := t) (i := i) hp with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ <;> rw [c]
    · exact mem_inl.2 ⟨i, hi, Or.inl rfl⟩
    · exact mem_inl.2 ⟨i, hi, Or.inr rfl⟩
    · exact mem_inr.2 hi
  · intro ha
    rcases a with b | ⟨i, j⟩
    · obtain ⟨i, hi, h⟩ := mem_inl.1 ha
      have hi' := (mem_filter.1 hi).2
      rcases h with h | h
      · rw [← h, ← node_zero (k := k) (s := s) (t := t) i]
        exact rho_node_ne hS hf hi' (by omega)
      · rw [← h, ← node_last (k := k) (s := s) (t := t) i]
        exact rho_node_ne hS hf hi' le_rfl
    · have hi' := (mem_filter.1 (mem_inr.1 ha)).2
      have := j.isLt
      rw [← node_int (k := k) (s := s) (t := t) i j]
      exact rho_node_ne hS hf hi' (by dsimp; omega)
theorem rho_card (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) :
    (rho hS f).support.card = ∑ i ∈ used f, (k i + 1) := by
  let tl : ι → ℕ → (B ⊕ Σ i, Fin (k i)) := fun i j => if f i = 1 then node k s t i j else node k s t i (j + 1)
  have hu : ∀ i ∈ used f, f i = 1 ∨ f i = 2 := fun i hi => (fin3 (f i)).resolve_left (mem_filter.1 hi).2
  have step : ∀ i ∈ used f, ∀ j, j ≤ k i →
      (tl i j = node k s t i j ∧ rho hS f (tl i j) = node k s t i (j + 1)) ∨
      (tl i j = node k s t i (j + 1) ∧ rho hS f (tl i j) = node k s t i j) := by
    intro i hi j hj
    rcases hu i hi with h | h
    · have e : tl i j = node k s t i j := if_pos h
      exact Or.inl ⟨e, by rw [e, rho_fwd hS hf h hj]⟩
    · have h1 : f i ≠ 1 := by rw [h]; decide
      have e : tl i j = node k s t i (j + 1) := if_neg h1
      exact Or.inr ⟨e, by rw [e, rho_bwd hS hf h hj]⟩
  have img : (rho hS f).support = (used f).biUnion (fun i => (range (k i + 1)).image (tl i)) := by
    ext a
    rw [Perm.mem_support, mem_biUnion]
    constructor
    · intro ha
      obtain ⟨i, j, hj, ⟨h, e⟩ | ⟨h, e⟩⟩ := rho_moved hS hf ha
      · have hi : i ∈ used f := mem_filter.2 ⟨mem_univ _, by rw [h]; decide⟩
        refine ⟨i, hi, mem_image.2 ⟨j, mem_range.2 (by omega), ?_⟩⟩
        rw [e]
        exact if_pos h
      · have hi : i ∈ used f := mem_filter.2 ⟨mem_univ _, by rw [h]; decide⟩
        refine ⟨i, hi, mem_image.2 ⟨j, mem_range.2 (by omega), ?_⟩⟩
        rw [e]
        exact if_neg (by rw [h]; decide)
    · rintro ⟨i, hi, h⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      have hj' : j ≤ k i := by have := mem_range.1 hj; omega
      have ne := (node_adj hS hj').ne
      rcases step i hi j hj' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e2, e1]; exact ne.symm
      · rw [e2, e1]; exact ne
  rw [img, card_biUnion]
  · refine sum_congr rfl (fun i hi => ?_)
    rw [card_image_of_injOn, card_range]
    intro a ha b hb e
    have ha' : a ≤ k i := by have := mem_range.1 (mem_coe.1 ha); omega
    have hb' : b ≤ k i := by have := mem_range.1 (mem_coe.1 hb); omega
    rcases hu i hi with h | h
    · have e' : node k s t i a = node k s t i b := by simpa only [tl, if_pos h] using e
      exact node_inj hS (by omega) (by omega) e'
    · have h1 : f i ≠ 1 := by rw [h]; decide
      have e' : node k s t i (a + 1) = node k s t i (b + 1) := by simpa only [tl, if_neg h1] using e
      have := node_inj hS (by omega) (by omega) e'
      omega
  · intro i hi i' hi' hne
    rw [Function.onFun, disjoint_left]
    intro a ha ha'
    obtain ⟨j, hj, e⟩ := mem_image.1 ha
    obtain ⟨j', hj', e'⟩ := mem_image.1 ha'
    have h1 : j ≤ k i := by have := mem_range.1 hj; omega
    have h2 : j' ≤ k i' := by have := mem_range.1 hj'; omega
    have ee : tl i j = tl i' j' := e.trans e'.symm
    have er := congrArg (rho hS f) ee
    apply hne
    refine edge_ear hS h1 h2 ?_
    rcases step i hi j h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases step i' hi' j' h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rw [a2, b2] at er <;> rw [a1, b1] at ee
    · exact Or.inl ⟨ee, er⟩
    · exact Or.inr ⟨ee, er⟩
    · exact Or.inr ⟨er, ee⟩
    · exact Or.inl ⟨er, ee⟩
def grow (s t : ι → B) (f : ι → Fin 3) (S : Finset B) : Finset B :=
  S ∪ (used f).biUnion (fun i => if s i ∈ S ∨ t i ∈ S then {s i, t i} else ∅)
theorem rho_cycle (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) (i0 : ι) (h0 : f i0 ≠ 0) (n : ℕ)
    (hc : ∀ i ∈ used f, s i ∈ (grow s t f)^[n] {s i0}) : (rho hS f).IsCycle := by
  have walk : ∀ i, f i ≠ 0 → ∀ j, j ≤ k i + 1 → Perm.SameCycle (rho hS f) (node k s t i 0) (node k s t i j) := by
    intro i hi j
    induction j with
    | zero => exact fun _ => Perm.SameCycle.refl _ _
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      rcases fin3 (f i) with h | h | h
      · exact absurd h hi
      · rw [← rho_fwd hS hf h (show j ≤ k i by omega)]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      · have := rho_bwd hS hf h (show j ≤ k i by omega)
        conv_lhs => rw [← this]
        exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)
  have ends : ∀ i, f i ≠ 0 → Perm.SameCycle (rho hS f) (.inl (s i)) (.inl (t i)) := by
    intro i hi
    have := walk i hi (k i + 1) le_rfl
    rwa [node_zero, node_last] at this
  have reach : ∀ n, ∀ b ∈ (grow s t f)^[n] {s i0}, Perm.SameCycle (rho hS f) (.inl (s i0)) (.inl b) := by
    intro n
    induction n with
    | zero =>
      intro b hb
      rw [Function.iterate_zero_apply, mem_singleton] at hb
      rw [hb]
    | succ n ih =>
      intro b hb
      rw [Function.iterate_succ_apply', grow, mem_union, mem_biUnion] at hb
      rcases hb with hb | ⟨i, hi, hb⟩
      · exact ih b hb
      have hi' := (mem_filter.1 hi).2
      split_ifs at hb with h
      swap
      · exact absurd hb (notMem_empty _)
      have both : Perm.SameCycle (rho hS f) (.inl (s i0)) (.inl (s i)) ∧
          Perm.SameCycle (rho hS f) (.inl (s i0)) (.inl (t i)) := by
        rcases h with h | h
        · exact ⟨ih _ h, (ih _ h).trans (ends i hi')⟩
        · exact ⟨(ih _ h).trans (ends i hi').symm, ih _ h⟩
      rcases mem_insert.1 hb with rfl | hb
      · exact both.1
      · rw [mem_singleton] at hb
        exact hb ▸ both.2
  have moved : ∀ i, f i ≠ 0 → rho hS f (.inl (s i)) ≠ .inl (s i) := by
    intro i hi
    have := rho_node_ne hS hf hi (show 0 ≤ k i + 1 by omega)
    rwa [node_zero] at this
  refine ⟨.inl (s i0), moved i0 h0, fun a ha => ?_⟩
  obtain ⟨i, j, hj, h⟩ := rho_moved hS hf ha
  have hi : f i ≠ 0 := by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have r := reach n (s i) (hc i (mem_filter.2 ⟨mem_univ _, hi⟩))
  rw [← node_zero (k := k) (s := s) (t := t) i] at r
  rcases h with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e]
    exact r.trans (walk i hi j (by omega))
  · rw [e]
    exact r.trans (walk i hi (j + 1) (by omega))
noncomputable def wt (hS : Simp k s t) (f : ι → Fin 3) : ℂ :=
  ((Perm.sign (rho hS f) : ℤ) : ℂ) * Complex.I ^ (rho hS f).support.card
theorem wt_cycle (hS : Simp k s t) {f : ι → Fin 3} (hf : Valid s t f) (i0 : ι) (h0 : f i0 ≠ 0) (n : ℕ)
    (hc : ∀ i ∈ used f, s i ∈ (grow s t f)^[n] {s i0}) : wt hS f = om (∑ i ∈ used f, (k i + 1)) := by
  have c := rho_cycle hS hf i0 h0 n hc
  unfold wt om
  rw [c.sign, rho_card hS hf]
  push_cast
  rw [neg_pow Complex.I]
  ring
theorem wt_zero (hS : Simp k s t) (f : ι → Fin 3) (h : ∀ i, f i = 0) (hf : Valid s t f) : wt hS f = 1 := by
  have : rho hS f = 1 := by
    refine Equiv.ext fun a => ?_
    by_contra c
    obtain ⟨i, j, -, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := rho_moved hS hf c
    · rw [h i] at h1; exact absurd h1 (by decide)
    · rw [h i] at h1; exact absurd h1 (by decide)
  simp [wt, this]
theorem wt_add (hS : Simp k s t) {f f1 f2 : ι → Fin 3} (hf : Valid s t f) (h1 : Valid s t f1) (h2 : Valid s t f2)
    (e : ∀ i, (f1 i = 0 ∧ f i = f2 i) ∨ (f2 i = 0 ∧ f i = f1 i))
    (d : ∀ i ∈ used f1, ∀ i' ∈ used f2, s i ≠ s i' ∧ s i ≠ t i' ∧ t i ≠ s i' ∧ t i ≠ t i') :
    wt hS f = wt hS f1 * wt hS f2 := by
  have ds : Disjoint (vset k s t (used f1)) (vset k s t (used f2)) := by
    rw [disjoint_left]
    rintro (b | p) ha hb
    · obtain ⟨i, hi, h⟩ := mem_inl.1 ha
      obtain ⟨i', hi', h'⟩ := mem_inl.1 hb
      obtain ⟨a1, a2, a3, a4⟩ := d i hi i' hi'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact a1 (h.trans h'.symm)
      · exact a2 (h.trans h'.symm)
      · exact a3 (h.trans h'.symm)
      · exact a4 (h.trans h'.symm)
    · have hi := mem_inr.1 ha
      have hi' := mem_inr.1 hb
      exact (d _ hi _ hi').1 rfl
  have dj : Perm.Disjoint (rho hS f1) (rho hS f2) := by
    rw [Perm.disjoint_iff_disjoint_support, rho_supp hS h1, rho_supp hS h2]
    exact ds
  have part : ∀ g : ι → Fin 3, Valid s t g → (∀ i, g i ≠ 0 → f i = g i) → ∀ a, rho hS g a ≠ a →
      rho hS f a = rho hS g a := by
    intro g hg hgf a ha
    obtain ⟨i, j, hj, ⟨h, ea⟩ | ⟨h, ea⟩⟩ := rho_moved hS hg ha
    · have : f i = 1 := by rw [hgf i (by rw [h]; decide), h]
      rw [ea, rho_fwd hS hf this hj, rho_fwd hS hg h hj]
    · have : f i = 2 := by rw [hgf i (by rw [h]; decide), h]
      rw [ea, rho_bwd hS hf this hj, rho_bwd hS hg h hj]
  have p1 : ∀ i, f1 i ≠ 0 → f i = f1 i := fun i hi => (e i).elim (fun k => absurd k.1 hi) (fun k => k.2)
  have p2 : ∀ i, f2 i ≠ 0 → f i = f2 i := fun i hi => (e i).elim (fun k => k.2) (fun k => absurd k.1 hi)
  have eq : rho hS f = rho hS f1 * rho hS f2 := by
    refine Equiv.ext fun a => ?_
    by_cases a1 : rho hS f1 a = a
    · have r : (rho hS f1 * rho hS f2) a = rho hS f2 a := by
        rw [dj.commute.eq, Perm.mul_apply, a1]
      rw [r]
      by_cases a2 : rho hS f2 a = a
      · rw [a2]
        by_contra c
        obtain ⟨i, j, hj, ⟨h, ea⟩ | ⟨h, ea⟩⟩ := rho_moved hS hf c
        all_goals
          have hi : f i ≠ 0 := by rw [h]; decide
          rcases e i with ⟨_, q⟩ | ⟨_, q⟩
          · rw [ea] at a2
            refine rho_node_ne hS h2 (by rw [← q]; exact hi) ?_ a2
            omega
          · rw [ea] at a1
            refine rho_node_ne hS h1 (by rw [← q]; exact hi) ?_ a1
            omega
      · exact part f2 h2 p2 a a2
    · have a2 : rho hS f2 a = a := (dj a).resolve_left a1
      rw [Perm.mul_apply, a2]
      exact part f1 h1 p1 a a1
  unfold wt
  rw [eq, Perm.sign_mul, dj.card_support_mul, pow_add]
  push_cast
  ring
section
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
theorem min_deg_sub {K T : Finset V} (h : Peel G K T) (A : Finset V) (hA : A ⊆ T)
    (hd : ∀ v ∈ A, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) : A ⊆ K := by
  induction h with
  | base => exact hA
  | @add T w _ hw huniq ih =>
    refine ih (fun v hv => ?_)
    refine (mem_insert.1 (hA hv)).resolve_left (fun e => ?_)
    subst e
    obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hd v hv
    have m : ∀ c ∈ A, G.Adj v c → c ∈ T := fun c hc hvc =>
      (mem_insert.1 (hA hc)).resolve_left (fun e => G.irrefl (e ▸ hvc))
    exact hab (huniq a (m a ha h1) b (m b hb h2) h1 h2)
theorem sachs_core (hS : Simp k s t) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) (x : ℝ) :
    W G univ x = ∑ f ∈ univ.filter (Valid s t),
      wt hS f * (m G x (univ \ (vset k s t (used f)).map φ.toEmbedding) : ℂ) := by
  classical
  rw [sachs]
  have mem : ∀ v, v ∈ rng φ ↔ ∃ a, φ a = v := fun v => by
    rw [rng, mem_map]
    exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, mem_univ _, h⟩⟩
  let e : (B ⊕ Σ i, Fin (k i)) ≃ {v : V // v ∈ rng φ} :=
    Equiv.ofBijective (fun a => ⟨φ a, (mem _).2 ⟨a, rfl⟩⟩)
      ⟨fun a b h => φ.injective (congrArg Subtype.val h),
       fun ⟨v, hv⟩ => by
        obtain ⟨a, ha⟩ := (mem v).1 hv
        exact ⟨a, Subtype.ext ha⟩⟩
  have ev : ∀ a, ((e a).1) = φ a := fun _ => rfl
  have on : ∀ (ρ : Perm (B ⊕ Σ i, Fin (k i))) a, ρ.extendDomain e (φ a) = φ (ρ a) := by
    intro ρ a
    have := Perm.extendDomain_apply_image ρ e a
    rwa [ev, ev] at this
  have off : ∀ (ρ : Perm (B ⊕ Σ i, Fin (k i))) v, v ∉ rng φ → ρ.extendDomain e v = v :=
    fun ρ v hv => Perm.extendDomain_apply_not_subtype ρ e hv
  have supp : ∀ ρ : Perm (B ⊕ Σ i, Fin (k i)), (ρ.extendDomain e).support = ρ.support.map φ.toEmbedding := by
    intro ρ
    ext v
    rw [Perm.mem_support, mem_map]
    by_cases hv : v ∈ rng φ
    · obtain ⟨a, rfl⟩ := (mem v).1 hv
      rw [on]
      constructor
      · intro h
        exact ⟨a, Perm.mem_support.2 (fun k0 => h (by rw [k0])), rfl⟩
      · rintro ⟨b, hb, h⟩
        have : b = a := φ.injective h
        rw [this, Perm.mem_support] at hb
        exact fun k0 => hb (φ.injective k0)
    · rw [off ρ v hv]
      constructor
      · exact fun h => absurd rfl h
      · rintro ⟨b, _, h⟩
        exact absurd ((mem v).2 ⟨b, h⟩) hv
  refine (sum_bij (fun f _ => (rho hS f).extendDomain e) ?_ ?_ ?_ ?_).symm
  · intro f hf
    have hv := (mem_filter.1 hf).2
    have l := mem_longs.1 (rho_long hS hv)
    rw [mem_longs]
    intro v hmv
    by_cases hr : v ∈ rng φ
    · obtain ⟨a, rfl⟩ := (mem v).1 hr
      rw [on] at hmv
      have h1 := l a (fun k0 => hmv (by rw [k0]))
      rw [on, on]
      exact ⟨φ.map_adj_iff.2 h1.1, fun k0 => h1.2 (φ.injective k0)⟩
    · exact absurd (off _ v hr) hmv
  · intro f hf g hg h
    have a := Perm.extendDomainHom_injective e h
    have := congrArg (code k s t) a
    rwa [code_rho hS (mem_filter.1 hf).2, code_rho hS (mem_filter.1 hg).2] at this
  · intro τ hτ
    have hτ' := mem_longs.1 hτ
    have sub : τ.support ⊆ rng φ := by
      refine min_deg_sub hP τ.support (subset_univ _) (fun v hv => ?_)
      rw [Perm.mem_support] at hv
      have h1 := hτ' v hv
      set c := τ⁻¹ v with hc
      have tc : τ c = v := by simp [hc]
      have mc : τ c ≠ c := by
        rw [tc]
        intro k0
        rw [← k0] at tc
        exact hv tc
      have h2 := hτ' c mc
      rw [tc] at h2
      refine ⟨τ v, ?_, c, Perm.mem_support.2 mc, fun k0 => h2.2 k0, h1.1, h2.1.symm⟩
      rw [Perm.mem_support]
      exact fun k0 => hv (τ.injective k0)
    have inv : ∀ a, ∃ b, τ (φ a) = φ b := by
      intro a
      by_cases h : τ (φ a) = φ a
      · exact ⟨a, h⟩
      have : τ (φ a) ∈ τ.support := Perm.apply_mem_support.2 (Perm.mem_support.2 h)
      obtain ⟨b, hb⟩ := (mem _).1 (sub this)
      exact ⟨b, hb.symm⟩
    choose g hg using inv
    have ginj : Function.Injective g := fun a b h => φ.injective (τ.injective (by rw [hg, hg, h]))
    let ρ : Perm (B ⊕ Σ i, Fin (k i)) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj)
    have hρ : ∀ a, ρ a = g a := fun _ => rfl
    have ext : ρ.extendDomain e = τ := by
      refine Equiv.ext fun v => ?_
      by_cases hr : v ∈ rng φ
      · obtain ⟨a, rfl⟩ := (mem v).1 hr
        rw [on, hρ, hg]
      · rw [off _ v hr]
        by_contra k0
        exact hr (sub (Perm.mem_support.2 (Ne.symm k0)))
    have lρ : ρ ∈ longs (Chain k s t) := by
      rw [mem_longs]
      intro a ha
      have ha' : τ (φ a) ≠ φ a := by
        rw [hg, ← hρ]
        exact fun k0 => ha (φ.injective k0)
      have h1 := hτ' _ ha'
      rw [hg] at h1
      refine ⟨φ.map_adj_iff.1 h1.1, fun k0 => h1.2 ?_⟩
      rw [hg]
      exact congrArg φ k0
    refine ⟨code k s t ρ, mem_filter.2 ⟨mem_univ _, code_valid hS lρ⟩, ?_⟩
    change (rho hS (code k s t ρ)).extendDomain e = τ
    rw [rho_code hS lρ, ext]
  · intro f hf
    have hv := (mem_filter.1 hf).2
    unfold wt
    rw [supp, card_map, Perm.sign_extendDomain, rho_supp hS hv]
end
end
end Tri.TriCon

end

section

namespace Tri.TriCon
open Bic Finset Equiv Bic.Core
theorem S_mono {x : ℝ} (hx : 0 < x) {a b : ℕ} (h : a ≤ b) (hp : a % 2 = b % 2) : S x a ≤ S x b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 2 * d := ⟨(b - a) / 2, by omega⟩
  clear h hp
  induction d with
  | zero => rfl
  | succ d ih =>
    refine ih.trans ?_
    rw [show a + 2 * (d + 1) = a + 2 * d + 2 by omega, S_rec]
    have := mul_nonneg hx.le (S_nn hx (a + 2 * d + 1))
    linarith
theorem S_prod4 {x : ℝ} (hx : 0 < x) {d n : ℕ} (hd : 3 ≤ d) (hn : d + 3 ≤ n) :
    S x d * S x (n - d) ≤ S x 4 * S x (n - 4) := by
  have h3 : S x 3 = x := S_three x
  have e1 : S x (n - 2) = S x 4 * S x (n - 4) + x * S x (n - 5) := by
    have := S_add x 2 (n - 6)
    rwa [show 2 + (n - 6) + 2 = n - 2 by omega, show n - 6 + 2 = n - 4 by omega,
      show n - 6 + 1 = n - 5 by omega, h3] at this
  have e2 : S x (n - 2) = S x d * S x (n - d) + S x (d - 1) * S x (n - d - 1) := by
    have := S_add x (d - 2) (n - d - 2)
    rwa [show d - 2 + (n - d - 2) + 2 = n - 2 by omega, show d - 2 + 2 = d by omega,
      show n - d - 2 + 2 = n - d by omega, show d - 2 + 1 = d - 1 by omega,
      show n - d - 2 + 1 = n - d - 1 by omega] at this
  suffices x * S x (n - 5) ≤ S x (d - 1) * S x (n - d - 1) by linarith
  by_cases a3 : d = 3
  · rw [a3, show (3 : ℕ) - 1 = 2 from rfl, S_two, one_mul, show n - 3 - 1 = n - 4 by omega]
    have := BicLeaf.xS hx (show 1 ≤ n - 5 by omega)
    rwa [show n - 5 + 1 = n - 4 by omega] at this
  by_cases b3 : n - d = 3
  · rw [b3, show (3 : ℕ) - 1 = 2 from rfl, S_two, mul_one]
    have := BicLeaf.xS hx (show 1 ≤ n - 5 by omega)
    rwa [show n - 5 + 1 = d - 1 by omega] at this
  obtain ⟨p, rfl⟩ : ∃ p, d = p + 4 := ⟨d - 4, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = p + q + 8 := ⟨n - p - 8, by omega⟩
  rw [show p + q + 8 - 5 = p + q + 3 by omega, show p + 4 - 1 = p + 3 by omega,
    show p + q + 8 - (p + 4) - 1 = q + 3 by omega]
  have a := S_add x (p + 1) q
  rw [show p + 1 + q + 2 = p + q + 3 by omega, show p + 1 + 2 = p + 3 by omega,
    show p + 1 + 1 = p + 2 by omega] at a
  have r1 : S x (q + 3) = x * S x (q + 2) + S x (q + 1) := S_rec x (q + 1)
  have r2 : S x (p + 3) = x * S x (p + 2) + S x (p + 1) := S_rec x (p + 1)
  have k0 : S x (p + 3) * S x (q + 3) - x * S x (p + q + 3) = S x (q + 1) * S x (p + 1) := by
    rw [a, r1, r2]; ring
  have := mul_nonneg (S_nn hx (q + 1)) (S_nn hx (p + 1))
  linarith
theorem S_low {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 4 ≤ n) :
    4 * S x (n - 2) ≤ S x (n + 2) + 2 * S x n + S x 4 * S x (n - 4) := by
  by_cases h4 : n = 4
  · subst h4
    have e4 : S x 4 = x ^ 2 + 1 := BicLeaf.s4 x
    have e6 : S x 6 = x ^ 4 + 3 * x ^ 2 + 1 := BicLeaf.s6 x
    have e0 : S x 0 = 1 := by simp [S]
    norm_num [S_two, e0, e4, e6]
    nlinarith [pow_pos hx 4, sq_nonneg x]
  have h3 : S x 3 = x := S_three x
  have e1 : S x (n - 2) = S x 4 * S x (n - 4) + x * S x (n - 5) := by
    have := S_add x 2 (n - 6 )
    by_cases h5 : n = 5
    · subst h5
      have e4 : S x 4 = x ^ 2 + 1 := BicLeaf.s4 x
      have e0 : S x 0 = 1 := by simp [S]
      have e1' : S x 1 = 0 := by simp [S]
      norm_num [h3, e0, e1']
    rwa [show 2 + (n - 6) + 2 = n - 2 by omega, show n - 6 + 2 = n - 4 by omega,
      show n - 6 + 1 = n - 5 by omega, h3] at this
  have a : S x (n + 2) = x * S x (n + 1) + S x n := S_rec x n
  have b : S x n = x * S x (n - 1) + S x (n - 2) := by
    have := S_rec x (n - 2)
    rwa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at this
  have c : S x (n - 5) ≤ S x (n - 1) := S_mono hx (by omega) (by omega)
  have d := mul_le_mul_of_nonneg_left c hx.le
  have e := mul_nonneg hx.le (S_nn hx (n + 1))
  have f := mul_nonneg hx.le (S_nn hx (n - 1))
  linarith
section
variable {V : Type} [DecidableEq V] [Fintype V]
theorem m_path (H : SimpleGraph V) {x : ℝ} (hx : 0 < x) (Y : Finset V) :
    ∀ (n : ℕ) (l : List V), l.length = 2 * n → l.Nodup → l.IsChain H.Adj → (∀ a ∈ l, a ∉ Y) →
      m H x Y ≤ m H x (Y ∪ l.toFinset) := by
  intro n
  induction n with
  | zero =>
    intro l hl _ _ _
    rw [List.length_eq_zero_iff.1 hl]
    simp
  | succ n ih =>
    intro l hl hd hc hY
    match l, hl with
    | a :: b :: r, hl =>
      rw [List.isChain_cons_cons] at hc
      rw [List.nodup_cons, List.nodup_cons] at hd
      have ha : a ∉ r := fun k => hd.1 (List.mem_cons_of_mem _ k)
      have hb : b ∉ r := hd.2.1
      have hab : a ≠ b := hc.1.ne
      have h1 := ih r (by simp only [List.length_cons] at hl; omega) hd.2.2 (by
          have := hc.2
          exact List.IsChain.of_cons this)
        (fun c hc' => hY c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')))
      refine h1.trans ?_
      have e : ((Y ∪ (a :: b :: r).toFinset).erase a).erase b = Y ∪ r.toFinset := by
        have haY : a ∉ Y := hY a List.mem_cons_self
        have hbY : b ∉ Y := hY b (List.mem_cons_of_mem _ List.mem_cons_self)
        ext c
        simp only [mem_erase, mem_union, List.toFinset_cons, mem_insert, List.mem_toFinset]
        constructor
        · rintro ⟨h2, h3, h4 | h4 | h4 | h4⟩
          · exact Or.inl h4
          · exact absurd h4 h3
          · exact absurd h4 h2
          · exact Or.inr h4
        · rintro (h4 | h4)
          · exact ⟨fun k => hbY (k ▸ h4), fun k => haY (k ▸ h4), Or.inl h4⟩
          · exact ⟨fun k => hb (k ▸ h4), fun k => ha (k ▸ h4), Or.inr (Or.inr (Or.inr h4))⟩
      rw [← e]
      exact m_mono2 H hx _ a b (mem_union_right _ (by simp)) (mem_union_right _ (by simp)) hc.1
theorem m_path' (H : SimpleGraph V) {x : ℝ} (hx : 0 < x) (Y : Finset V) (l : List V) (hl : l.length % 2 = 0)
    (hd : l.Nodup) (hc : l.IsChain H.Adj) (hY : ∀ a ∈ l, a ∉ Y) : m H x Y ≤ m H x (Y ∪ l.toFinset) :=
  m_path H hx Y (l.length / 2) l (by omega) hd hc hY
theorem m_cancel (H : SimpleGraph V) {x : ℝ} (hx : 0 < x) (X Y : Finset V) (a b : V) (r : List V)
    (hd : (a :: b :: r).Nodup) (hc : (a :: b :: r).IsChain H.Adj) (hr : r ≠ [])
    (hlast : H.Adj (r.getLast hr) a) (hev : r.length % 2 = 0) (hY : ∀ c ∈ a :: b :: r, c ∉ Y)
    (hX : X = Y ∪ (a :: b :: r).toFinset) :
    m H x Y ≤ m H x ((X.erase a).erase b) ∧ m H x Y ≤ m (H.deleteEdges {s(a, b)}) x X := by
  have hc0 := hc
  rw [List.isChain_cons_cons] at hc
  have hd0 := hd
  rw [List.nodup_cons, List.nodup_cons] at hd
  have ha : a ∉ r := fun k => hd.1 (List.mem_cons_of_mem _ k)
  have hb : b ∉ r := hd.2.1
  have hab : a ≠ b := hc.1.ne
  have haY : a ∉ Y := hY a List.mem_cons_self
  have hbY : b ∉ Y := hY b (List.mem_cons_of_mem _ List.mem_cons_self)
  have hrY : ∀ c ∈ r, c ∉ Y := fun c h => hY c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  constructor
  · have e : (X.erase a).erase b = Y ∪ r.toFinset := by
      subst hX
      ext c
      simp only [mem_erase, mem_union, List.toFinset_cons, mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨h2, h3, h4 | h4 | h4 | h4⟩
        · exact Or.inl h4
        · exact absurd h4 h3
        · exact absurd h4 h2
        · exact Or.inr h4
      · rintro (h4 | h4)
        · exact ⟨fun k => hbY (k ▸ h4), fun k => haY (k ▸ h4), Or.inl h4⟩
        · exact ⟨fun k => hb (k ▸ h4), fun k => ha (k ▸ h4), Or.inr (Or.inr (Or.inr h4))⟩
    rw [e]
    exact m_path' H hx Y r hev (hd.2.2) (List.IsChain.of_cons hc.2) hrY
  · set H' := H.deleteEdges {s(a, b)} with hH
    have eY : m H x Y = m H' x Y := by
      refine m_congr x Y (fun c hc' d _ => ?_)
      rw [hH, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun k => ⟨k, fun e => ?_⟩, fun k => k.1⟩
      rcases Sym2.eq_iff.1 e with ⟨h, _⟩ | ⟨h, _⟩
      · exact haY (h ▸ hc')
      · exact hbY (h ▸ hc')
    have e : X = Y ∪ (b :: r ++ [a]).toFinset := by
      rw [hX]
      congr 1
      ext c
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      tauto
    rw [eY, e]
    refine m_path' H' hx Y _ (by simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]; omega)
      ?_ ?_ ?_
    · have : (b :: r ++ [a]).Perm (a :: b :: r) := List.perm_append_singleton a (b :: r)
      exact this.nodup_iff.2 hd0
    · have keep : ∀ c d, H.Adj c d → c ≠ a → d ≠ a → H'.Adj c d := by
        intro c d h hca hda
        rw [hH, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨h, fun e => ?_⟩
        rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hca h1
        · exact hda h2
      rw [List.isChain_append]
      refine ⟨?_, List.isChain_singleton _, ?_⟩
      · refine List.IsChain.imp_of_mem_imp (fun c d hc' hd' h => keep c d h ?_ ?_) hc.2
        · exact fun k => hd.1 (k ▸ hc')
        · exact fun k => hd.1 (k ▸ hd')
      · intro c hc' d hd'
        have hd'' : a = d := by simpa using hd'
        subst hd''
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff,
          List.getLast_cons hr] at hc'
        subst hc'
        have hm := List.getLast_mem hr
        rw [hH, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hlast, fun e => ?_⟩
        rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ha (h1 ▸ hm)
        · exact hb (h1 ▸ hm)
    · intro c hc'
      refine hY c ?_
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc' ⊢
      tauto
theorem m_cancel2 (H : SimpleGraph V) {x : ℝ} (hx : 0 < x) (X Y : Finset V) (a b : V) (r : List V)
    (hd : (a :: b :: r).Nodup) (hc : (a :: b :: r).IsChain H.Adj) (hr : r ≠ [])
    (hlast : H.Adj (r.getLast hr) a) (hev : r.length % 2 = 0) (hY : ∀ c ∈ a :: b :: r, c ∉ Y)
    (hX : X = Y ∪ (a :: b :: r).toFinset) : 2 * m H x Y ≤ m H x X := by
  have h := m_cancel H hx X Y a b r hd hc hr hlast hev hY hX
  have hab : H.Adj a b := (List.isChain_cons_cons.1 hc).1
  rw [m_split H x X a b (by rw [hX]; exact mem_union_right _ (by simp))
    (by rw [hX]; exact mem_union_right _ (by simp)) hab]
  linarith [h.1, h.2]
end
section
variable {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]
variable {k : ι → ℕ} {s t : ι → B}
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
def MinD (s t : ι → B) (L : Finset ι) : Prop :=
  ∀ b, (∃ i ∈ L, s i = b ∨ t i = b) → 2 ≤ (L.filter (fun i => s i = b ∨ t i = b)).card
instance (s t : ι → B) : DecidablePred (MinD s t) := fun L => by
  unfold MinD; infer_instance
def Avail (H : SimpleGraph V) (φ : Chain k s t ↪g G) (X : Finset V) (i : ι) : Prop :=
  (∀ j ≤ k i + 1, φ (node k s t i j) ∈ X) ∧ (∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1))))
theorem peel_ears (hS : Simp k s t) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) (H : SimpleGraph V)
    (hH : ∀ a b, H.Adj a b → G.Adj a b) (X : Finset V) :
    ∃ L : Finset ι, (∀ i ∈ L, Avail H φ X i) ∧ MinD s t L ∧ Peel H ((vset k s t L).map φ.toEmbedding) X := by
  classical
  obtain ⟨K, hKX, hPK, hdeg⟩ := BicW.peelCore H X
  have hK : K ⊆ rng φ := by
    refine min_deg_sub hP K (subset_univ _) (fun v hv => ?_)
    obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hdeg v hv
    exact ⟨a, ha, b, hb, hab, hH _ _ h1, hH _ _ h2⟩
  have mem : ∀ v ∈ K, ∃ a, φ a = v := fun v hv => by
    have := hK hv
    rw [rng, mem_map] at this
    obtain ⟨a, _, h⟩ := this
    exact ⟨a, h⟩
  set L : Finset ι := univ.filter (fun i => (∀ j ≤ k i + 1, φ (node k s t i j) ∈ K) ∧
    (∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1))))) with hL
  have nb : ∀ i j, 1 ≤ j → j ≤ k i → φ (node k s t i j) ∈ K →
      (φ (node k s t i (j - 1)) ∈ K ∧ H.Adj (φ (node k s t i j)) (φ (node k s t i (j - 1)))) ∧
      (φ (node k s t i (j + 1)) ∈ K ∧ H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1)))) := by
    intro i j h1 h2 hv
    obtain ⟨a, ha, b, hb, hab, e1, e2⟩ := hdeg _ hv
    have two : ∀ c ∈ K, H.Adj (φ (node k s t i j)) c →
        c = φ (node k s t i (j - 1)) ∨ c = φ (node k s t i (j + 1)) := by
      intro c hc hadj
      obtain ⟨d, rfl⟩ := mem c hc
      have h3 := φ.map_adj_iff.1 (hH _ _ hadj)
      have e := node_mid (k := k) (s := s) (t := t) h1 h2
      rw [e] at h3
      rcases adj_int h3 with h4 | h4
      · exact Or.inl (by rw [h4])
      · exact Or.inr (by rw [h4]; congr 2; show j - 1 + 2 = j + 1; omega)
    rcases two a ha e1 with c1 | c1 <;> rcases two b hb e2 with c2 | c2
    · exact absurd (c1.trans c2.symm) hab
    · exact ⟨⟨c1 ▸ ha, c1 ▸ e1⟩, c2 ▸ hb, c2 ▸ e2⟩
    · exact ⟨⟨c2 ▸ hb, c2 ▸ e2⟩, c1 ▸ ha, c1 ▸ e1⟩
    · exact absurd (c1.trans c2.symm) hab
  have whole : ∀ i j, 1 ≤ j → j ≤ k i → φ (node k s t i j) ∈ K → i ∈ L := by
    intro i j h1 h2 hv
    have down : ∀ p q, 1 ≤ p → p ≤ k i → φ (node k s t i p) ∈ K → q ≤ p → φ (node k s t i q) ∈ K := by
      intro p
      induction p with
      | zero => intro q h; omega
      | succ p ih =>
        intro q _ hp hv' hq
        by_cases e : q = p + 1
        · rw [e]; exact hv'
        have h3 := (nb i (p + 1) (by omega) hp hv').1.1
        rw [Nat.add_sub_cancel] at h3
        by_cases p0 : p = 0
        · rw [show q = p by omega]; exact h3
        exact ih q (by omega) (by omega) h3 (by omega)
    have up : ∀ d, j + d ≤ k i + 1 → φ (node k s t i (j + d)) ∈ K := by
      intro d
      induction d with
      | zero => exact fun _ => hv
      | succ d ih =>
        intro hd
        exact (nb i (j + d) (by omega) (by omega) (ih (by omega))).2.1
    have all : ∀ q ≤ k i + 1, φ (node k s t i q) ∈ K := by
      intro q hq
      by_cases c : q ≤ j
      · exact down j q h1 h2 hv c
      · have := up (q - j) (by omega)
        rwa [show j + (q - j) = q by omega] at this
    refine mem_filter.2 ⟨mem_univ _, all, fun q hq => ?_⟩
    by_cases q0 : q = 0
    · have := (nb i 1 le_rfl (by omega) (all 1 (by omega))).1.2
      rw [q0]; exact this.symm
    · exact (nb i q (by omega) hq (all q (by omega))).2.2
  have branch : ∀ b, φ (.inl b) ∈ K → ∀ c ∈ K, H.Adj (φ (.inl b)) c →
      ∃ i ∈ L, (s i = b ∧ c = φ (node k s t i 1)) ∨ (t i = b ∧ c = φ (node k s t i (k i))) := by
    intro b hb c hc hadj
    obtain ⟨d, rfl⟩ := mem c hc
    have h3 := φ.map_adj_iff.1 (hH _ _ hadj)
    obtain ⟨i, j, hj, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := chain_edge h3
    · have j0 : j = 0 := by
        by_contra c0
        rw [node_mid (show 1 ≤ j by omega) hj] at e1
        exact Sum.inl_ne_inr e1
      subst j0
      have sb : s i = b := by rw [node_zero] at e1; exact (Sum.inl.inj e1).symm
      refine ⟨i, ?_, Or.inl ⟨sb, by rw [e2]⟩⟩
      by_cases h0 : k i = 0
      swap
      · exact whole i 1 le_rfl (by omega) (by rw [e2] at hc; exact hc)
      refine mem_filter.2 ⟨mem_univ _, fun q hq => ?_, fun q hq => ?_⟩
      · rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
        · rw [← e1]; exact hb
        · rw [e2] at hc; exact hc
      · rw [show q = 0 by omega, ← e1, show (0 : ℕ) + 1 = 1 from rfl, show node k s t i 1 = d from e2.symm]
        exact hadj
    · have jk : j = k i := by
        by_contra c0
        rw [node_mid (show 1 ≤ j + 1 by omega) (by omega)] at e2
        exact Sum.inl_ne_inr e2
      have tb : t i = b := by rw [jk, node_last] at e2; exact (Sum.inl.inj e2).symm
      refine ⟨i, ?_, Or.inr ⟨tb, by rw [e1, jk]⟩⟩
      by_cases h0 : k i = 0
      swap
      · exact whole i (k i) (by omega) le_rfl (by rw [e1, jk] at hc; exact hc)
      have j0 : j = 0 := by omega
      refine mem_filter.2 ⟨mem_univ _, fun q hq => ?_, fun q hq => ?_⟩
      · rcases (show q = j ∨ q = j + 1 by omega) with rfl | rfl
        · rw [← e1]; exact hc
        · rw [← e2]; exact hb
      · rw [show q = j by omega, ← e1, ← e2]
        exact hadj.symm
  have two : ∀ b, φ (.inl b) ∈ K → 2 ≤ (L.filter (fun i => s i = b ∨ t i = b)).card := by
    intro b hb
    obtain ⟨a, ha, c, hc, hac, e1, e2⟩ := hdeg _ hb
    obtain ⟨i, hi, h1⟩ := branch b hb a ha e1
    obtain ⟨i', hi', h2⟩ := branch b hb c hc e2
    have ne : i ≠ i' := by
      rintro rfl
      apply hac
      rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h2 with ⟨p', q'⟩ | ⟨p', q'⟩
      · rw [q, q']
      · exact absurd (p.trans p'.symm) (hS.1 i)
      · exact absurd (p'.trans p.symm) (hS.1 i)
      · rw [q, q']
    exact one_lt_card.2 ⟨i, mem_filter.2 ⟨hi, h1.imp And.left And.left⟩, i',
      mem_filter.2 ⟨hi', h2.imp And.left And.left⟩, ne⟩
  have inL : ∀ i ∈ L, (∀ j ≤ k i + 1, φ (node k s t i j) ∈ K) ∧
      (∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1)))) := fun i hi => (mem_filter.1 hi).2
  have eq : (vset k s t L).map φ.toEmbedding = K := by
    ext v
    rw [mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases a with b | ⟨i, j⟩
      · obtain ⟨i, hi, h | h⟩ := mem_inl.1 ha
        · have := (inL i hi).1 0 (by omega)
          rwa [node_zero, h] at this
        · have := (inL i hi).1 (k i + 1) le_rfl
          rwa [node_last, h] at this
      · have := j.isLt
        have := (inL i (mem_inr.1 ha)).1 (j.val + 1) (by omega)
        rwa [node_int] at this
    · intro hv
      obtain ⟨a, rfl⟩ := mem v hv
      refine ⟨a, ?_, rfl⟩
      rcases a with b | ⟨i, j⟩
      · have h2 := two b hv
        obtain ⟨i, hi⟩ := card_pos.1 (show 0 < (L.filter (fun i => s i = b ∨ t i = b)).card by omega)
        exact mem_inl.2 ⟨i, (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩
      · have := j.isLt
        exact mem_inr.2 (whole i (j.val + 1) (by omega) (by omega) (by rw [node_int]; exact hv))
  refine ⟨L, fun i hi => ⟨fun j hj => hKX ((inL i hi).1 j hj), (inL i hi).2⟩, fun b hb => two b ?_, eq ▸ hPK⟩
  obtain ⟨i, hi, h | h⟩ := hb
  · have := (inL i hi).1 0 (by omega)
    rwa [node_zero, h] at this
  · have := (inL i hi).1 (k i + 1) le_rfl
    rwa [node_last, h] at this
theorem m_ears_forest (hS : Simp k s t) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) (H : SimpleGraph V)
    (hH : ∀ a b, H.Adj a b → G.Adj a b) {x : ℝ} (hx : 0 < x) (X : Finset V) (A : Finset ι)
    (hA : ∀ i, Avail H φ X i → i ∈ A) (hdec : ∀ L ⊆ A, MinD s t L → L = ∅) :
    m H x X ≤ S x (X.card + 2) := by
  obtain ⟨L, h1, h2, h3⟩ := peel_ears hS φ hP H hH X
  have : L = ∅ := hdec L (fun i hi => hA i (h1 i hi)) h2
  rw [this, vset_empty, map_empty] at h3
  exact m_forest H hx X h3
theorem m_ears_cycle (hS : Simp k s t) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) (H : SimpleGraph V)
    (hH : ∀ a b, H.Adj a b → G.Adj a b) {x : ℝ} (hx : 0 < x) (X : Finset V) (A D : Finset ι) (i0 : ι)
    (hi0 : i0 ∈ D) (c : ℕ) (hc : (vset k s t D).card = c)
    (hA : ∀ i, Avail H φ X i → i ∈ A) (hdec : ∀ L ⊆ A, MinD s t L → L = ∅ ∨ L = D) :
    m H x X ≤ S x (X.card + 2) ∨ (c ≤ X.card ∧ m H x X ≤ S x (X.card + 2) + S x c * S x (X.card + 2 - c)) := by
  obtain ⟨L, h1, h2, h3⟩ := peel_ears hS φ hP H hH X
  rcases hdec L (fun i hi => hA i (h1 i hi)) h2 with e | e
  · rw [e, vset_empty, map_empty] at h3
    exact Or.inl (m_forest H hx X h3)
  subst e
  right
  set C := (vset k s t L).map φ.toEmbedding with hC
  have cC : C.card = c := by rw [hC, card_map, hc]
  have av : ∀ i ∈ L, Avail H φ X i := h1
  have nodeC : ∀ i ∈ L, ∀ j ≤ k i + 1, φ (node k s t i j) ∈ C := by
    intro i hi j hj
    refine mem_map.2 ⟨node k s t i j, ?_, rfl⟩
    rcases node_cases (s := s) (t := t) (i := i) hj with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact mem_inl.2 ⟨i, hi, Or.inl rfl⟩
    · exact mem_inl.2 ⟨i, hi, Or.inr rfl⟩
    · exact mem_inr.2 hi
  have CX : C ⊆ X := BicW.peel_le H h3
  set u := φ (node k s t i0 0) with hu
  set v := φ (node k s t i0 1) with hv
  have huv : H.Adj u v := (av i0 hi0).2 0 (Nat.zero_le _)
  have huC : u ∈ C := nodeC i0 hi0 0 (by omega)
  have hvC : v ∈ C := nodeC i0 hi0 1 (by omega)
  have hdel : ∀ z ∈ C, Peel H ∅ (C.erase z) := by
    intro z hz
    obtain ⟨L', k1, k2, k3⟩ := peel_ears hS φ hP H hH (C.erase z)
    have sub : ∀ i ∈ L', i ∈ A := fun i hi =>
      hA i ⟨fun j hj => CX (mem_of_mem_erase ((k1 i hi).1 j hj)), (k1 i hi).2⟩
    rcases hdec L' sub k2 with e | e
    · rwa [e, vset_empty, map_empty] at k3
    · exfalso
      have := BicW.peel_le H k3
      rw [e] at this
      exact (notMem_erase z C) (this hz)
  have hcut : Peel (H.deleteEdges {s(u, v)}) ∅ C := by
    set H' := H.deleteEdges {s(u, v)} with hH'
    have hH'' : ∀ a b, H'.Adj a b → G.Adj a b := fun a b h => hH a b (SimpleGraph.deleteEdges_adj.1 h).1
    obtain ⟨L', k1, k2, k3⟩ := peel_ears hS φ hP H' hH'' C
    have sub : ∀ i ∈ L', i ∈ A := fun i hi =>
      hA i ⟨fun j hj => CX ((k1 i hi).1 j hj), fun j hj => (SimpleGraph.deleteEdges_adj.1 ((k1 i hi).2 j hj)).1⟩
    rcases hdec L' sub k2 with e | e
    · rwa [e, vset_empty, map_empty] at k3
    · exfalso
      have := (k1 i0 (e ▸ hi0)).2 0 (Nat.zero_le _)
      rw [hH', SimpleGraph.deleteEdges_adj] at this
      exact this.2 rfl
  have := m_cyc H hx C X u v huC hvC huv hdel hcut h3
  rw [cC] at this
  exact ⟨cC ▸ card_le_card CX, this⟩
theorem cyc_list (hS : Simp k s t) (φ : Chain k s t ↪g G) {f : ι → Fin 3} (hf : Valid s t f)
    (hc : (rho hS f).IsCycle) (a : B ⊕ Σ i, Fin (k i)) (ha : rho hS f a ≠ a) :
    ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = (rho hS f).support.card ∧
      l.toFinset = (vset k s t (used f)).map φ.toEmbedding ∧
      (∀ n (h : n < l.length), l[n] = φ (((rho hS f) ^ n) a)) ∧
      G.Adj (φ (((rho hS f) ^ (l.length - 1)) a)) (φ a) := by
  set ρ := rho hS f with hρ
  have hco : ρ.cycleOf a = ρ := hc.cycleOf_eq ha
  have len : (ρ.toList a).length = ρ.support.card := by rw [Perm.length_toList, hco]
  have get : ∀ n (h : n < (ρ.toList a).length), (ρ.toList a)[n] = (ρ ^ n) a := fun n h => Perm.getElem_toList _ _ _ h
  have moved : ∀ n, ρ ((ρ ^ n) a) ≠ (ρ ^ n) a := fun n =>
    Perm.mem_support.1 (Perm.pow_apply_mem_support.2 (Perm.mem_support.2 ha))
  have adj : ∀ n, G.Adj (φ ((ρ ^ n) a)) (φ ((ρ ^ (n + 1)) a)) := by
    intro n
    have h := ((mem_longs.1 (rho_long hS hf)) _ (moved n)).1
    rw [pow_succ', Perm.mul_apply]
    exact φ.map_adj_iff.2 h
  refine ⟨(ρ.toList a).map φ, (Perm.nodup_toList _ _).map φ.injective, ?_, by rw [List.length_map, len], ?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.getElem_map, List.getElem_map, get, get]
    exact adj i
  · ext v
    rw [List.mem_toFinset, List.mem_map, mem_map, ← rho_supp hS hf, ← hρ]
    have : ∀ w, w ∈ ρ.toList a ↔ w ∈ ρ.support := by
      intro w
      rw [Perm.mem_toList_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact h1.mem_support_iff.1 h2
      · intro h
        exact ⟨hc.sameCycle ha (Perm.mem_support.1 h), Perm.mem_support.2 ha⟩
    exact exists_congr (fun w => and_congr (this w) Iff.rfl)
  · intro n h
    rw [List.getElem_map, get]
  · rw [List.length_map, len]
    have e : (ρ ^ ρ.support.card) a = a := by
      rw [← hc.orderOf, pow_orderOf_eq_one, Perm.one_apply]
    have pos : 0 < ρ.support.card := card_pos.2 ⟨a, Perm.mem_support.2 ha⟩
    have := adj (ρ.support.card - 1)
    rwa [show ρ.support.card - 1 + 1 = ρ.support.card by omega, e] at this
theorem cyc_cancel (hS : Simp k s t) (φ : Chain k s t ↪g G) {f : ι → Fin 3} (hf : Valid s t f)
    (hc : (rho hS f).IsCycle) (H : SimpleGraph V)
    (hH : ∀ i ∈ used f, ∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1))))
    {x : ℝ} (hx : 0 < x) (X Y : Finset V) (hX : X = Y ∪ (vset k s t (used f)).map φ.toEmbedding)
    (hd : Disjoint Y ((vset k s t (used f)).map φ.toEmbedding)) (hev : (rho hS f).support.card % 2 = 0) :
    2 * m H x Y ≤ m H x X := by
  obtain ⟨a, ha, -⟩ := id hc
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := cyc_list hS φ hf hc a ha
  have edge : ∀ b, rho hS f b ≠ b → H.Adj (φ b) (φ (rho hS f b)) := by
    intro b hb
    obtain ⟨i, j, hj, ⟨h, e⟩ | ⟨h, e⟩⟩ := rho_moved hS hf hb
    · have hi : i ∈ used f := mem_filter.2 ⟨mem_univ _, by rw [h]; decide⟩
      rw [e, rho_fwd hS hf h hj]
      exact hH i hi j hj
    · have hi : i ∈ used f := mem_filter.2 ⟨mem_univ _, by rw [h]; decide⟩
      rw [e, rho_bwd hS hf h hj]
      exact (hH i hi j hj).symm
  have moved : ∀ n, rho hS f (((rho hS f) ^ n) a) ≠ ((rho hS f) ^ n) a := fun n =>
    Perm.mem_support.1 (Perm.pow_apply_mem_support.2 (Perm.mem_support.2 ha))
  have chain : l.IsChain H.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [h5, h5, pow_succ', Perm.mul_apply]
    exact edge _ (moved i)
  have last : H.Adj (φ (((rho hS f) ^ (l.length - 1)) a)) (φ a) := by
    have e : ((rho hS f) ^ (rho hS f).support.card) a = a := by
      rw [← hc.orderOf, pow_orderOf_eq_one, Perm.one_apply]
    have pos : 0 < (rho hS f).support.card := card_pos.2 ⟨a, Perm.mem_support.2 ha⟩
    have := edge _ (moved (l.length - 1))
    rwa [← Perm.mul_apply, ← pow_succ', show l.length - 1 + 1 = (rho hS f).support.card by omega, e] at this
  have two : 2 ≤ (rho hS f).support.card := hc.two_le_card_support
  have three : (rho hS f).support.card ≠ 2 := by
    intro c
    have o : orderOf (rho hS f) = 2 := by rw [hc.orderOf, c]
    have p := pow_orderOf_eq_one (rho hS f)
    rw [o, pow_two] at p
    have := ((mem_longs.1 (rho_long hS hf)) a ha).2
    exact this (by rw [← Perm.mul_apply, p, Perm.one_apply])
  match l, h1, h2, h3, h4, h5, h6, chain, last with
  | [], _, _, h3, _, _, _, _, _ => simp only [List.length_nil] at h3; omega
  | [_], _, _, h3, _, _, _, _, _ => simp only [List.length_cons, List.length_nil] at h3; omega
  | p :: q :: r, h1, h2, h3, h4, h5, h6, chain, last =>
    simp only [List.length_cons] at h3
    have hr : r ≠ [] := by
      intro e
      rw [e, List.length_nil] at h3
      omega
    have hr' : 0 < r.length := List.length_pos_iff.2 hr
    have e0 : p = φ a := by
      have := h5 0 (by simp)
      simpa using this
    have eL : r.getLast hr = φ (((rho hS f) ^ ((p :: q :: r).length - 1)) a) := by
      rw [← h5 ((p :: q :: r).length - 1) (by simp), List.getLast_eq_getElem]
      have : (p :: q :: r).length - 1 = (r.length - 1) + 2 := by simp only [List.length_cons]; omega
      simp only [this, List.getElem_cons_succ]
    refine m_cancel2 H hx X Y p q r h1 chain hr (by rw [eL, e0]; exact last) (by omega) (fun c hc' => ?_) (by rw [h4, hX])
    have : c ∈ (vset k s t (used f)).map φ.toEmbedding := by rw [← h4]; exact List.mem_toFinset.2 hc'
    exact fun k0 => (disjoint_left.1 hd) k0 this
end
end Tri.TriCon

end

section

namespace Tri.TriCon
open Bic Finset Equiv Bic.Core
section
variable {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]
variable {k : ι → ℕ} {s t : ι → B}
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
def vsize (k : ι → ℕ) (D : Finset ι) : ℕ := ∑ i ∈ D, (k i + 1)
def br (s t : ι → B) (D : Finset ι) : Finset B := D.image s ∪ D.image t
def free (s t : ι → B) (Z : Finset B) : Finset ι := univ.filter (fun i => s i ∉ Z ∧ t i ∉ Z)
noncomputable def vmap (φ : Chain k s t ↪g G) (D : Finset ι) : Finset V := (vset k s t D).map φ.toEmbedding
theorem vmap_union (φ : Chain k s t ↪g G) (D E : Finset ι) : vmap φ (D ∪ E) = vmap φ D ∪ vmap φ E := by
  unfold vmap
  rw [← map_union]
  congr 1
  ext a
  rw [mem_union]
  rcases a with b | p
  · simp only [mem_inl, mem_union]
    constructor
    · rintro ⟨i, hi | hi, h⟩
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr ⟨i, hi, h⟩
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, Or.inl hi, h⟩
      · exact ⟨i, Or.inr hi, h⟩
  · simp only [mem_inr, mem_union]
noncomputable def ym (φ : Chain k s t ↪g G) (x : ℝ) (D : Finset ι) : ℝ := m G x (univ \ vmap φ D)
theorem vmap_card (hS : Simp k s t) (φ : Chain k s t ↪g G) {g : ι → Fin 3} (hg : Valid s t g) :
    (vmap φ (used g)).card = vsize k (used g) := by
  rw [vmap, card_map, ← rho_supp hS hg, rho_card hS hg]
  rfl
theorem avail_free (φ : Chain k s t ↪g G) (H : SimpleGraph V) (X : Finset V) (Z : Finset B)
    (hZ : ∀ b ∈ Z, φ (.inl b) ∉ X) (i : ι) (h : Avail H φ X i) : i ∈ free s t Z := by
  have h0 := h.1 0 (by omega)
  have h1 := h.1 (k i + 1) le_rfl
  rw [node_zero] at h0
  rw [node_last] at h1
  exact mem_filter.2 ⟨mem_univ _, fun c => hZ _ c h0, fun c => hZ _ c h1⟩
theorem br_notMem (φ : Chain k s t ↪g G) (D : Finset ι) : ∀ b ∈ br s t D, φ (.inl b) ∉ univ \ vmap φ D := by
  intro b hb h
  refine (mem_sdiff.1 h).2 (mem_map.2 ⟨.inl b, mem_inl.2 ?_, rfl⟩)
  rcases mem_union.1 hb with h | h
  · obtain ⟨i, hi, e⟩ := mem_image.1 h
    exact ⟨i, hi, Or.inl e⟩
  · obtain ⟨i, hi, e⟩ := mem_image.1 h
    exact ⟨i, hi, Or.inr e⟩
theorem y_forest (hS : Simp k s t) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) {x : ℝ} (hx : 0 < x)
    (D : Finset ι) (a : ℕ) (ha : (vmap φ D).card = a) (hdec : ∀ L ∈ (free s t (br s t D)).powerset, MinD s t L → L = ∅) :
    ym φ x D ≤ S x (Fintype.card V + 2 - a) := by
  have hc : (univ \ vmap φ D).card = Fintype.card V - a := by rw [card_univ_sdiff, ha]
  have hle : a ≤ Fintype.card V := ha ▸ card_le_univ _
  have := m_ears_forest hS φ hP G (fun _ _ h => h) hx (univ \ vmap φ D) (free s t (br s t D))
    (fun i h => avail_free φ G _ _ (br_notMem φ D) i h) (fun L hL => hdec L (mem_powerset.2 hL))
  rw [hc, show Fintype.card V - a + 2 = Fintype.card V + 2 - a by omega] at this
  exact this
theorem y_uni (hS : Simp k s t) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) {x : ℝ} (hx : 0 < x)
    (D E : Finset ι) (a c : ℕ) (ha : (vmap φ D).card = a) (hc : (vmap φ E).card = c) (i0 : ι) (h0 : i0 ∈ E)
    (hdec : ∀ L ∈ (free s t (br s t D)).powerset, MinD s t L → L = ∅ ∨ L = E) :
    ym φ x D ≤ S x (Fintype.card V + 2 - a) + S x c * S x (Fintype.card V + 2 - a - c) := by
  have hcard : (univ \ vmap φ D).card = Fintype.card V - a := by rw [card_univ_sdiff, ha]
  have hle : a ≤ Fintype.card V := ha ▸ card_le_univ _
  have := m_ears_cycle hS φ hP G (fun _ _ h => h) hx (univ \ vmap φ D) (free s t (br s t D)) E i0 h0 c
    (by rw [← hc, vmap, card_map]) (fun i h => avail_free φ G _ _ (br_notMem φ D) i h)
    (fun L hL => hdec L (mem_powerset.2 hL))
  rw [hcard, show Fintype.card V - a + 2 = Fintype.card V + 2 - a by omega] at this
  rcases this with h | ⟨_, h⟩
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (S_nn hx _) (S_nn hx _)))
  · exact h
theorem cyc_adj (φ : Chain k s t ↪g G) (hS : Simp k s t) (i : ι) (j : ℕ) (hj : j ≤ k i) :
    G.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1))) := φ.map_adj_iff.2 (node_adj hS hj)
theorem y_cancel (hS : Simp k s t) (φ : Chain k s t ↪g G) {x : ℝ} (hx : 0 < x) {g : ι → Fin 3} (hg : Valid s t g)
    (hc : (rho hS g).IsCycle) (hev : vsize k (used g) % 2 = 0) (E : Finset ι)
    (hd : Disjoint (vmap φ E) (vmap φ (used g))) : 2 * ym φ x (used g ∪ E) ≤ ym φ x E := by
  unfold ym
  refine cyc_cancel hS φ hg hc G (fun i _ j hj => cyc_adj φ hS i j hj) hx _ _ ?_ ?_
    (by rw [rho_card hS hg]; exact hev)
  · have key : ∀ A C : Finset V, Disjoint A C → univ \ A = univ \ (C ∪ A) ∪ C := by
      intro A C h
      ext v
      have d : v ∈ C → v ∉ A := fun h1 h2 => (disjoint_left.1 h) h2 h1
      simp only [mem_sdiff, mem_univ, true_and, mem_union]
      tauto
    rw [vmap_union]
    exact key _ _ hd
  · rw [← vmap.eq_1, vmap_union]
    exact disjoint_of_subset_left (fun v h => by
      have := (mem_sdiff.1 h).2
      rw [mem_union, not_or] at this
      exact mem_sdiff.2 ⟨mem_univ v, this.1⟩) sdiff_disjoint
theorem y_cancel0 (hS : Simp k s t) (φ : Chain k s t ↪g G) {x : ℝ} (hx : 0 < x) {g : ι → Fin 3} (hg : Valid s t g)
    (hc : (rho hS g).IsCycle) (hev : vsize k (used g) % 2 = 0) : 2 * ym φ x (used g) ≤ m G x univ := by
  have e : vmap φ (∅ : Finset ι) = ∅ := by rw [vmap, vset_empty, map_empty]
  have := y_cancel hS φ hx hg hc hev ∅ (by rw [e]; exact disjoint_empty_left _)
  rw [union_empty] at this
  unfold ym at this ⊢
  rwa [e, sdiff_empty] at this
theorem m_top (hS : Simp k s t) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) {x : ℝ} (hx : 0 < x)
    (j j' : ι) (hjj : j ≠ j') (p p' : ℕ) (hp : p ≤ k j) (hp' : p' ≤ k j') (Z Z' : Finset B)
    (hZ : ∀ b ∈ Z, (.inl b : B ⊕ Σ i, Fin (k i)) = node k s t j p ∨ .inl b = node k s t j (p + 1))
    (hZ' : ∀ b ∈ Z', (.inl b : B ⊕ Σ i, Fin (k i)) = node k s t j' p' ∨ .inl b = node k s t j' (p' + 1))
    (C : Finset ι) (i0 : ι) (h0 : i0 ∈ C) (l : ℕ) (hl : (vmap φ C).card = l)
    (hC : ∀ L ∈ ((univ.erase j).erase j').powerset, MinD s t L → L = ∅ ∨ L = C)
    (h2 : ∀ L ∈ ((free s t Z').erase j).powerset, MinD s t L → L = ∅)
    (h3 : (∀ L ∈ (free s t Z).powerset, MinD s t L → L = ∅) ∨
      ∃ D : Finset ι, ∃ d i1, i1 ∈ D ∧ (vmap φ D).card = d ∧ 3 ≤ d ∧ d + 3 ≤ Fintype.card V ∧
        ∀ L ∈ (free s t Z).powerset, MinD s t L → L = ∅ ∨ L = D)
    (h4 : 4 ≤ Fintype.card V) :
    m G x univ ≤ S x (Fintype.card V + 2) + S x l * S x (Fintype.card V + 2 - l) + 2 * S x (Fintype.card V)
      + S x 4 * S x (Fintype.card V - 4) := by
  set n := Fintype.card V with hn
  set a := φ (node k s t j p) with ha
  set b := φ (node k s t j (p + 1)) with hb
  set a' := φ (node k s t j' p') with ha'
  set b' := φ (node k s t j' (p' + 1)) with hb'
  have hab : G.Adj a b := cyc_adj φ hS j p hp
  have hab' : G.Adj a' b' := cyc_adj φ hS j' p' hp'
  set G1 := G.deleteEdges {s(a, b)} with hG1
  set G2 := G1.deleteEdges {s(a', b')} with hG2
  have h1G : ∀ u v, G1.Adj u v → G.Adj u v := fun u v h => (SimpleGraph.deleteEdges_adj.1 h).1
  have h2G : ∀ u v, G2.Adj u v → G.Adj u v := fun u v h => h1G u v (SimpleGraph.deleteEdges_adj.1 h).1
  have ne : s(a', b') ≠ s(a, b) := by
    intro e
    refine hjj (edge_ear hS hp hp' ?_)
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨(φ.injective e1).symm, (φ.injective e2).symm⟩
    · exact Or.inr ⟨(φ.injective e2).symm, (φ.injective e1).symm⟩
  have hab1 : G1.Adj a' b' := by
    rw [hG1, SimpleGraph.deleteEdges_adj]
    exact ⟨hab', ne⟩
  have card2 : ∀ u v : V, u ≠ v → ((univ.erase u).erase v).card = n - 2 := by
    intro u v h
    rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, ← hn]
    omega
  have s1 := m_split G x univ a b (mem_univ _) (mem_univ _) hab
  have s2 := m_split G1 x univ a' b' (mem_univ _) (mem_univ _) hab1
  rw [← hG1] at s1
  rw [← hG2] at s2
  have t1 : m G2 x univ ≤ S x (n + 2) + S x l * S x (n + 2 - l) := by
    have := m_ears_cycle hS φ hP G2 h2G hx univ ((univ.erase j).erase j') C i0 h0 l (by rw [← hl, vmap, card_map])
      (fun i h => by
        refine mem_erase.2 ⟨fun e => ?_, mem_erase.2 ⟨fun e => ?_, mem_univ _⟩⟩
        · subst e
          have := h.2 p' hp'
          rw [hG2, SimpleGraph.deleteEdges_adj] at this
          exact this.2 rfl
        · subst e
          have := h.2 p hp
          rw [hG2, SimpleGraph.deleteEdges_adj, hG1, SimpleGraph.deleteEdges_adj] at this
          exact this.1.2 rfl)
      (fun L hL => hC L (mem_powerset.2 hL))
    rw [card_univ, ← hn] at this
    rcases this with h | ⟨_, h⟩
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg (S_nn hx _) (S_nn hx _)))
    · exact h
  have nm : ∀ (Y : Finset B) (i : ι) (q : ℕ),
      (∀ c ∈ Y, (.inl c : B ⊕ Σ i, Fin (k i)) = node k s t i q ∨ .inl c = node k s t i (q + 1)) →
      ∀ c ∈ Y, φ (.inl c) ∉ (univ.erase (φ (node k s t i q))).erase (φ (node k s t i (q + 1))) := by
    intro Y i q h c hc m
    rw [mem_erase, mem_erase] at m
    rcases h c hc with e | e
    · exact m.2.1 (by rw [e])
    · exact m.1 (by rw [e])
  have t2 : m G1 x ((univ.erase a').erase b') ≤ S x n := by
    have := m_ears_forest hS φ hP G1 h1G hx ((univ.erase a').erase b') ((free s t Z').erase j)
      (fun i h => by
        refine mem_erase.2 ⟨fun e => ?_, avail_free φ G1 _ _ (nm Z' j' p' hZ') i h⟩
        subst e
        have := h.2 p hp
        rw [hG1, SimpleGraph.deleteEdges_adj] at this
        exact this.2 rfl)
      (fun L hL => h2 L (mem_powerset.2 hL))
    rwa [card2 a' b' hab'.ne, show n - 2 + 2 = n by omega] at this
  have t3 : m G x ((univ.erase a).erase b) ≤ S x n + S x 4 * S x (n - 4) := by
    have pos : 0 ≤ S x 4 * S x (n - 4) := mul_nonneg (S_nn hx _) (S_nn hx _)
    have av : ∀ i, Avail G φ ((univ.erase a).erase b) i → i ∈ free s t Z :=
      fun i h => avail_free φ G _ _ (nm Z j p hZ) i h
    rcases h3 with h3 | ⟨D, d, i1, hi1, hd, d3, dn, h3⟩
    · have := m_ears_forest hS φ hP G (fun _ _ h => h) hx ((univ.erase a).erase b) (free s t Z) av
        (fun L hL => h3 L (mem_powerset.2 hL))
      rw [card2 a b hab.ne, show n - 2 + 2 = n by omega] at this
      linarith
    · have := m_ears_cycle hS φ hP G (fun _ _ h => h) hx ((univ.erase a).erase b) (free s t Z) D i1 hi1 d
        (by rw [← hd, vmap, card_map]) av (fun L hL => h3 L (mem_powerset.2 hL))
      rw [card2 a b hab.ne, show n - 2 + 2 = n by omega] at this
      rcases this with h | ⟨_, h⟩
      · linarith
      · have := S_prod4 hx d3 dn
        linarith
  linarith
theorem peel_colour {K T : Finset V} (h : Peel G K T) (c : V → Bool) (hc : ∀ u ∈ K, ∀ v ∈ K, G.Adj u v → c u ≠ c v) :
    ∃ c' : V → Bool, ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → c' u ≠ c' v := by
  induction h with
  | base => exact ⟨c, hc⟩
  | @add T w _ hw huniq ih =>
    obtain ⟨c1, h1⟩ := ih
    have key : ∃ z : Bool, ∀ v ∈ T, G.Adj w v → z ≠ c1 v := by
      by_cases h : ∃ v ∈ T, G.Adj w v
      · obtain ⟨v, hv, av⟩ := h
        refine ⟨!c1 v, fun u hu au => ?_⟩
        rw [huniq u hu v hv au av]
        cases c1 v <;> decide
      · exact ⟨true, fun v hv av => absurd ⟨v, hv, av⟩ h⟩
    obtain ⟨z, hz⟩ := key
    refine ⟨Function.update c1 w z, fun u hu v hv a => ?_⟩
    have ne : ∀ y ∈ T, y ≠ w := fun y hy e => hw (e ▸ hy)
    by_cases e1 : u = w
    · by_cases e2 : v = w
      · exact absurd (e1.trans e2.symm) a.ne
      have hv' := (mem_insert.1 hv).resolve_left e2
      subst e1
      rw [Function.update_self, Function.update_of_ne e2]
      exact hz v hv' a
    have hu' := (mem_insert.1 hu).resolve_left e1
    by_cases e2 : v = w
    · subst e2
      rw [Function.update_self, Function.update_of_ne e1]
      exact (hz u hu' a.symm).symm
    have hv' := (mem_insert.1 hv).resolve_left e2
    rw [Function.update_of_ne e1, Function.update_of_ne e2]
    exact h1 u hu' v hv' a
theorem det_bip {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (N : Matrix α β ℝ) {x : ℝ}
    (hx : 0 < x) :
    0 ≤ (Matrix.det (Matrix.fromBlocks (Matrix.scalar α (x : ℂ)) (Complex.I • N.map (↑· : ℝ → ℂ))
      (Complex.I • N.transpose.map (↑· : ℝ → ℂ)) (Matrix.scalar β (x : ℂ)))).re := by
  have key : Matrix.fromBlocks (Matrix.scalar α (x : ℂ)) (Complex.I • N.map (↑· : ℝ → ℂ))
      (Complex.I • N.transpose.map (↑· : ℝ → ℂ)) (Matrix.scalar β (x : ℂ)) *
        Matrix.fromBlocks 1 (-((x : ℂ)⁻¹ • (Complex.I • N.map (↑· : ℝ → ℂ)))) 0 1 =
      Matrix.fromBlocks (Matrix.scalar α (x : ℂ)) 0 (Complex.I • N.transpose.map (↑· : ℝ → ℂ))
        ((x • (1 : Matrix β β ℝ) + x⁻¹ • (N.transpose * N)).map (↑· : ℝ → ℂ)) := by
    have x0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · rw [Matrix.mul_one, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_neg, Matrix.smul_mul,
        Matrix.one_mul, smul_smul, mul_inv_cancel₀ x0, one_smul, neg_add_cancel]
    · simp
    · rw [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_smul]
      ext i j
      have e : ∑ l, (N.transpose.map (↑· : ℝ → ℂ)) i l * (N.map (↑· : ℝ → ℂ)) l j =
          (((N.transpose * N) i j : ℝ) : ℂ) := by
        rw [Matrix.mul_apply]
        push_cast
        rfl
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.map_apply,
        Matrix.mul_apply (M := N.transpose.map (↑· : ℝ → ℂ)), smul_eq_mul]
      simp only [Matrix.map_apply] at e
      rw [e]
      have e2 : (Matrix.diagonal (fun _ : β => (x : ℂ))) i j = (((x • (1 : Matrix β β ℝ)) i j : ℝ) : ℂ) := by
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      rw [e2]
      push_cast
      have : (x : ℂ)⁻¹ * Complex.I * Complex.I = -(x : ℂ)⁻¹ := by
        rw [mul_assoc, Complex.I_mul_I]
        ring
      rw [this]
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
  have d := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂] at d
  rw [d]
  have pd : (x • (1 : Matrix β β ℝ) + x⁻¹ • (N.transpose * N)).PosDef := by
    refine Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.smul hx) ?_
    have := Matrix.posSemidef_conjTranspose_mul_self N
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this.smul (inv_nonneg.2 hx.le)
  have e1 : Matrix.det (Matrix.scalar α (x : ℂ)) = ((x ^ Fintype.card α : ℝ) : ℂ) := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, prod_const, card_univ]
    push_cast
    rfl
  have e2 := (RingHom.map_det Complex.ofRealHom (x • (1 : Matrix β β ℝ) + x⁻¹ • (N.transpose * N))).symm
  rw [RingHom.mapMatrix_apply] at e2
  change Matrix.det ((x • (1 : Matrix β β ℝ) + x⁻¹ • (N.transpose * N)).map (↑· : ℝ → ℂ)) = _ at e2
  rw [e1, e2, Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (pow_nonneg hx.le _) pd.det_pos.le
theorem W_bip (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    0 ≤ (W G univ x).re := by
  classical
  set e : {v // c v = true} ⊕ {v // ¬c v = true} ≃ V := Equiv.sumCompl (fun v => c v = true) with he
  set N : Matrix {v // c v = true} {v // ¬c v = true} ℝ := Matrix.of fun i j => if G.Adj i.1 j.1 then 1 else 0
  have := det_bip N hx
  rw [BicW.W_eq G univ x (e : _ → V) e.injective (fun v => ⟨fun _ => e.surjective v, fun _ => mem_univ _⟩)]
  refine le_of_le_of_eq this (congrArg
    (fun M : Matrix ({v // c v = true} ⊕ {v // ¬c v = true}) ({v // c v = true} ⊕ {v // ¬c v = true}) ℂ => (Matrix.det M).re) ?_)
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · have na : ¬G.Adj i.1 j.1 := fun a => hc _ _ a (by rw [i.2, j.2])
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.scalar_apply, Matrix.diagonal_apply, BicW.M, Matrix.of_apply, he,
      Equiv.sumCompl_apply_inl, na, if_false]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Subtype.val_injective.eq_iff]
  · have ne : i.1 ≠ j.1 := fun k => j.2 (k ▸ i.2)
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.map_apply, BicW.M, Matrix.of_apply, he,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, ne, if_false, N]
    by_cases hh : G.Adj i.1 j.1 <;> simp [hh]
  · have ne : i.1 ≠ j.1 := fun k => i.2 (k ▸ j.2)
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply, BicW.M,
      Matrix.of_apply, he, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, ne, if_false, N, G.adj_comm i.1]
    by_cases hh : G.Adj j.1 i.1 <;> simp [hh]
  · have na : ¬G.Adj i.1 j.1 := fun a => hc _ _ a (by
      rw [Bool.eq_false_iff.2 i.2, Bool.eq_false_iff.2 j.2])
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.scalar_apply, Matrix.diagonal_apply, BicW.M, Matrix.of_apply, he,
      Equiv.sumCompl_apply_inr, na, if_false]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Subtype.val_injective.eq_iff]
theorem model_bip (hS : Simp k s t) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) {x : ℝ} (hx : 0 < x)
    (χ : B → ℕ) (h : ∀ i, (χ (s i) + k i + 1) % 2 = χ (t i) % 2) : 0 ≤ (W G univ x).re := by
  classical
  let col : (B ⊕ Σ i, Fin (k i)) → ℕ := Sum.elim (fun b => χ b % 2) (fun p => (χ (s p.1) + p.2.val + 1) % 2)
  have cn : ∀ i j, j ≤ k i + 1 → col (node k s t i j) = (χ (s i) + j) % 2 := by
    intro i j hj
    by_cases j0 : j = 0
    · rw [j0, node_zero]
      rfl
    by_cases jk : j = k i + 1
    · rw [jk, node_last]
      exact (h i).symm
    rw [node_mid (show 1 ≤ j by omega) (by omega)]
    change (χ (s i) + (j - 1) + 1) % 2 = _
    congr 1
    omega
  have prop : ∀ a b, (Chain k s t).Adj a b → col a ≠ col b := by
    intro a b hab
    obtain ⟨i, j, hj, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := chain_edge hab <;>
      rw [e1, e2, cn i j (by omega), cn i (j + 1) (by omega)] <;> omega
  let c : V → Bool := fun v => if hv : ∃ a, φ a = v then decide (col hv.choose = 0) else true
  have cφ : ∀ a, c (φ a) = decide (col a = 0) := by
    intro a
    have hv : ∃ a', φ a' = φ a := ⟨a, rfl⟩
    have e : hv.choose = a := φ.injective hv.choose_spec
    simp only [c, dif_pos hv, e]
  have col2 : ∀ a, col a < 2 := by
    intro a
    rcases a with b | p
    · exact Nat.mod_lt _ two_pos
    · exact Nat.mod_lt _ two_pos
  obtain ⟨c', hc'⟩ := peel_colour hP c (fun u hu v hv a => by
    obtain ⟨a1, _, e1⟩ := mem_map.1 hu
    obtain ⟨a2, _, e2⟩ := mem_map.1 hv
    have e1' : φ a1 = u := e1
    have e2' : φ a2 = v := e2
    rw [← e1', ← e2'] at a ⊢
    have := prop _ _ (φ.map_adj_iff.1 a)
    rw [cφ, cφ, Ne, decide_eq_decide]
    have := col2 a1
    have := col2 a2
    omega)
  exact W_bip G hx c' (fun u v a => hc' u (mem_univ _) v (mem_univ _) a)
theorem strip (H : SimpleGraph V) (F : Finset V → ℝ) (P : V → Prop)
    (hF : ∀ U a b, a ∈ U → b ∈ U → P a → P b → H.Adj a b → F ((U.erase a).erase b) ≤ F U) (Y : Finset V) :
    ∀ (n : ℕ) (l : List V), l.length = 2 * n → l.Nodup → l.IsChain H.Adj → (∀ a ∈ l, a ∉ Y ∧ P a) →
      F Y ≤ F (Y ∪ l.toFinset) := by
  intro n
  induction n with
  | zero =>
    intro l hl _ _ _
    rw [List.length_eq_zero_iff.1 hl]
    simp
  | succ n ih =>
    intro l hl hd hc hY
    match l, hl with
    | a :: b :: r, hl =>
      rw [List.isChain_cons_cons] at hc
      rw [List.nodup_cons, List.nodup_cons] at hd
      have ha : a ∉ r := fun k => hd.1 (List.mem_cons_of_mem _ k)
      have hb : b ∉ r := hd.2.1
      have h1 := ih r (by simp only [List.length_cons] at hl; omega) hd.2.2 (List.IsChain.of_cons hc.2)
        (fun c hc' => hY c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')))
      refine h1.trans ?_
      have haY : a ∉ Y := (hY a List.mem_cons_self).1
      have hbY : b ∉ Y := (hY b (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have e : ((Y ∪ (a :: b :: r).toFinset).erase a).erase b = Y ∪ r.toFinset := by
        ext c
        simp only [mem_erase, mem_union, List.toFinset_cons, mem_insert, List.mem_toFinset]
        constructor
        · rintro ⟨h2, h3, h4 | h4 | h4 | h4⟩
          · exact Or.inl h4
          · exact absurd h4 h3
          · exact absurd h4 h2
          · exact Or.inr h4
        · rintro (h4 | h4)
          · exact ⟨fun k => hbY (k ▸ h4), fun k => haY (k ▸ h4), Or.inl h4⟩
          · exact ⟨fun k => hb (k ▸ h4), fun k => ha (k ▸ h4), Or.inr (Or.inr (Or.inr h4))⟩
      rw [← e]
      exact hF _ a b (mem_union_right _ (by simp)) (mem_union_right _ (by simp)) (hY a List.mem_cons_self).2
        (hY b (List.mem_cons_of_mem _ List.mem_cons_self)).2 hc.1
theorem y_two00 (hS : Simp k s t) (φ : Chain k s t ↪g G) {x : ℝ} (hx : 0 < x) {g g' : ι → Fin 3} (hg : Valid s t g)
    (hg' : Valid s t g') (hc : (rho hS g).IsCycle) (hc' : (rho hS g').IsCycle) (hev : vsize k (used g) % 2 = 0)
    (hev' : vsize k (used g') % 2 = 0) (hd : Disjoint (vmap φ (used g)) (vmap φ (used g'))) :
    2 * ym φ x (used g) + 2 * ym φ x (used g') ≤ m G x univ + 4 * ym φ x (used g ∪ used g') := by
  set Z := vmap φ (used g) with hZ
  set Z' := vmap φ (used g') with hZ'
  let F : SimpleGraph V → Finset V → ℝ := fun H U => m H x U - 2 * m H x (U \ Z)
  have pos : ∀ (H : SimpleGraph V), (∀ i ∈ used g, ∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1)))) →
      ∀ U, Z ⊆ U → 0 ≤ F H U := by
    intro H hH U hU
    have e : U = (U \ Z) ∪ Z := (sdiff_union_of_subset hU).symm
    have := cyc_cancel hS φ hg hc H hH hx U (U \ Z) e sdiff_disjoint (by rw [rho_card hS hg]; exact hev)
    exact sub_nonneg.2 this
  have split : ∀ (H : SimpleGraph V) (U : Finset V) (a b : V), a ∈ U → b ∈ U → a ∉ Z → b ∉ Z → H.Adj a b →
      F H U = F (H.deleteEdges {s(a, b)}) U + F H ((U.erase a).erase b) := by
    intro H U a b ha hb za zb h
    have s1 := m_split H x U a b ha hb h
    have s2 := m_split H x (U \ Z) a b (mem_sdiff.2 ⟨ha, za⟩) (mem_sdiff.2 ⟨hb, zb⟩) h
    have e : ((U.erase a).erase b) \ Z = ((U \ Z).erase a).erase b := by
      rw [erase_sdiff_comm, erase_sdiff_comm]
    simp only [F]
    rw [e, s1, s2]
    ring
  have edgeZ : ∀ (H : SimpleGraph V) (a b : V), a ∉ Z → b ∉ Z →
      (∀ i ∈ used g, ∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1)))) →
      ∀ i ∈ used g, ∀ j ≤ k i, (H.deleteEdges {s(a, b)}).Adj (φ (node k s t i j)) (φ (node k s t i (j + 1))) := by
    intro H a b za zb hH i hi j hj
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hH i hi j hj, fun e => ?_⟩
    have mz : φ (node k s t i j) ∈ Z := by
      refine mem_map.2 ⟨node k s t i j, ?_, rfl⟩
      rcases node_cases (s := s) (t := t) (i := i) (show j ≤ k i + 1 by omega) with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ <;>
        rw [c]
      · exact mem_inl.2 ⟨i, hi, Or.inl rfl⟩
      · exact mem_inl.2 ⟨i, hi, Or.inr rfl⟩
      · exact mem_inr.2 hi
    rcases Sym2.eq_iff.1 e with ⟨h, _⟩ | ⟨h, _⟩
    · exact za (h ▸ mz)
    · exact zb (h ▸ mz)
  have gG : ∀ i ∈ used g, ∀ j ≤ k i, G.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1))) :=
    fun i _ j hj => cyc_adj φ hS i j hj
  obtain ⟨a0, ha0, -⟩ := id hc'
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := cyc_list hS φ hg' hc' a0 ha0
  have h4' : l.toFinset = Z' := h4
  set Y := univ \ Z' with hY
  have lZ : ∀ a ∈ l, a ∉ Z := fun a ha k0 =>
    (disjoint_left.1 hd) k0 (h4' ▸ List.mem_toFinset.2 ha)
  have lY : ∀ a ∈ l, a ∉ Y := fun a ha k0 => (mem_sdiff.1 k0).2 (h4' ▸ List.mem_toFinset.2 ha)
  have ZY : Z ⊆ Y := fun v hv => mem_sdiff.2 ⟨mem_univ _, (disjoint_left.1 hd) hv⟩
  have len : l.length % 2 = 0 := by rw [h3, rho_card hS hg']; exact hev'
  have eU : Y ∪ l.toFinset = univ := by rw [h4', hY]; exact sdiff_union_of_subset (subset_univ _)
  have three : 3 ≤ l.length := by
    have two : 2 ≤ (rho hS g').support.card := hc'.two_le_card_support
    have : (rho hS g').support.card ≠ 2 := by
      intro c
      have o : orderOf (rho hS g') = 2 := by rw [hc'.orderOf, c]
      have p := pow_orderOf_eq_one (rho hS g')
      rw [o, pow_two] at p
      have := ((mem_longs.1 (rho_long hS hg')) a0 ha0).2
      exact this (by rw [← Perm.mul_apply, p, Perm.one_apply])
    omega
  match l, h1, h2, h3, h4', h5, h6, lZ, lY, len, eU, three with
  | a :: b :: r, h1, h2, h3, h4', h5, h6, lZ, lY, len, eU, three =>
    have hab : G.Adj a b := (List.isChain_cons_cons.1 h2).1
    have za : a ∉ Z := lZ a List.mem_cons_self
    have zb : b ∉ Z := lZ b (List.mem_cons_of_mem _ List.mem_cons_self)
    set G1 := G.deleteEdges {s(a, b)} with hG1
    have g1 := edgeZ G a b za zb gG
    rw [← hG1] at g1
    have sp := split G univ a b (mem_univ _) (mem_univ _) za zb hab
    rw [← hG1] at sp
    have mono : ∀ (H : SimpleGraph V),
        (∀ i ∈ used g, ∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1)))) →
        ∀ U u v, u ∈ U → v ∈ U → (u ∉ Z) → (v ∉ Z) → H.Adj u v → Z ⊆ (U.erase u).erase v →
          F H ((U.erase u).erase v) ≤ F H U := by
      intro H hH U u v hu hv zu zv huv hZU
      have := split H U u v hu hv zu zv huv
      have p := pos (H.deleteEdges {s(u, v)}) (edgeZ H u v zu zv hH) U
        (fun z hz => mem_of_mem_erase (mem_of_mem_erase (hZU hz)))
      linarith
    have mono' : ∀ (H : SimpleGraph V),
        (∀ i ∈ used g, ∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1)))) →
        ∀ U u v, u ∈ U → v ∈ U → (u ∉ Z) → (v ∉ Z) → H.Adj u v →
          F H ((U.erase u).erase v ∪ Z) ≤ F H (U ∪ Z) := by
      intro H hH U u v hu hv zu zv huv
      have e : (U.erase u).erase v ∪ Z = ((U ∪ Z).erase u).erase v := by
        rw [erase_union_distrib, erase_union_distrib, erase_eq_of_notMem zu, erase_eq_of_notMem zv]
      rw [e]
      refine mono H hH _ u v (mem_union_left _ hu) (mem_union_left _ hv) zu zv huv ?_
      rw [← e]
      exact subset_union_right
    have uz : ∀ W0 : Finset V, Z ⊆ W0 → W0 ∪ Z = W0 := fun W0 h => union_eq_left.2 h
    have stripF : ∀ (H : SimpleGraph V),
        (∀ i ∈ used g, ∀ j ≤ k i, H.Adj (φ (node k s t i j)) (φ (node k s t i (j + 1)))) →
        ∀ l' : List V, l'.length % 2 = 0 → l'.Nodup → l'.IsChain H.Adj → (∀ c ∈ l', c ∉ Y ∧ c ∉ Z) →
          F H Y ≤ F H (Y ∪ l'.toFinset) := by
      intro H hH l' e hn hch hcl
      have := strip H (fun U => F H (U ∪ Z)) (fun c => c ∉ Z)
        (fun U u v hu hv zu zv huv => mono' H hH U u v hu hv zu zv huv) Y (l'.length / 2) l' (by omega) hn hch hcl
      rwa [uz _ ZY, uz _ (ZY.trans subset_union_left)] at this
    have mm := m_cancel G hx univ Y a b r h1 h2
    clear mm
    have hr : r ≠ [] := by
      intro e
      rw [e] at three
      simp at three
    have h1' := h1
    rw [List.nodup_cons, List.nodup_cons] at h1'
    have rlen : r.length % 2 = 0 := by simp only [List.length_cons] at len; omega
    have rY : ∀ c ∈ r, c ∉ Y ∧ c ∉ Z := fun c h =>
      ⟨lY c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
        lZ c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
    have p2 : F G Y ≤ F G ((univ.erase a).erase b) := by
      have := stripF G gG r rlen h1'.2.2 (List.IsChain.of_cons (List.isChain_cons_cons.1 h2).2) rY
      have e : (univ.erase a).erase b = Y ∪ r.toFinset := by
        have aY := lY a List.mem_cons_self
        have bY := lY b (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [← eU]
        ext c
        simp only [mem_erase, mem_union, List.toFinset_cons, mem_insert, List.mem_toFinset]
        constructor
        · rintro ⟨q2, q3, q4 | q4 | q4 | q4⟩
          · exact Or.inl q4
          · exact absurd q4 q3
          · exact absurd q4 q2
          · exact Or.inr q4
        · rintro (q4 | q4)
          · exact ⟨fun k => bY (k ▸ q4), fun k => aY (k ▸ q4), Or.inl q4⟩
          · exact ⟨fun k => h1'.2.1 (k ▸ q4), fun k => h1'.1 (k ▸ List.mem_cons_of_mem _ q4),
              Or.inr (Or.inr (Or.inr q4))⟩
      rwa [e]
    have p1 : F G1 Y ≤ F G1 univ := by
      have perm : (b :: r ++ [a]).Perm (a :: b :: r) := List.perm_append_singleton a (b :: r)
      have keep : ∀ c d, G.Adj c d → c ≠ a → d ≠ a → G1.Adj c d := by
        intro c d h hca hda
        rw [hG1, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨h, fun e => ?_⟩
        rcases Sym2.eq_iff.1 e with ⟨q, _⟩ | ⟨_, q⟩
        · exact hca q
        · exact hda q
      have ch : (b :: r ++ [a]).IsChain G1.Adj := by
        rw [List.isChain_append]
        refine ⟨?_, List.isChain_singleton _, ?_⟩
        · refine List.IsChain.imp_of_mem_imp (fun c d q1 q2 h => keep c d h ?_ ?_) (List.isChain_cons_cons.1 h2).2
          · exact fun k => h1'.1 (k ▸ q1)
          · exact fun k => h1'.1 (k ▸ q2)
        · intro c hc1 d hd1
          have hd2 : a = d := by simpa using hd1
          subst hd2
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff,
            List.getLast_cons hr] at hc1
          subst hc1
          have hm := List.getLast_mem hr
          rw [hG1, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          have last : G.Adj (r.getLast hr) a := by
            have e0 : a = φ a0 := by
              have := h5 0 (by simp)
              simpa using this
            have eL : r.getLast hr = φ (((rho hS g') ^ ((a :: b :: r).length - 1)) a0) := by
              rw [← h5 ((a :: b :: r).length - 1) (by simp), List.getLast_eq_getElem]
              have pos' : 0 < r.length := List.length_pos_iff.2 hr
              have : (a :: b :: r).length - 1 = (r.length - 1) + 2 := by simp only [List.length_cons]; omega
              simp only [this, List.getElem_cons_succ]
            rw [eL, e0]
            exact h6
          refine ⟨last, fun e => ?_⟩
          rcases Sym2.eq_iff.1 e with ⟨q, _⟩ | ⟨q, _⟩
          · exact h1'.1 (q ▸ List.mem_cons_of_mem _ hm)
          · exact h1'.2.1 (q ▸ hm)
      have := stripF G1 g1 (b :: r ++ [a])
        (by simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]; omega)
        (perm.nodup_iff.2 h1) ch (fun c hc1 => by
          have := perm.mem_iff.1 hc1
          exact ⟨lY c this, lZ c this⟩)
      rwa [List.toFinset_eq_of_perm _ _ perm, eU] at this
    have same : F G1 Y = F G Y := by
      have cg : ∀ U : Finset V, U ⊆ Y → m G1 x U = m G x U := by
        intro U hU
        refine (m_congr x U (fun c hc1 d _ => ?_)).symm
        rw [hG1, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun q => ⟨q, fun e => ?_⟩, fun q => q.1⟩
        rcases Sym2.eq_iff.1 e with ⟨q1, _⟩ | ⟨q1, _⟩
        · exact lY a List.mem_cons_self (q1 ▸ hU hc1)
        · exact lY b (List.mem_cons_of_mem _ List.mem_cons_self) (q1 ▸ hU hc1)
      simp only [F]
      rw [cg Y (Subset.refl _), cg (Y \ Z) sdiff_subset]
    have tot : 2 * F G Y ≤ F G univ := by linarith
    have eY : Y \ Z = univ \ vmap φ (used g ∪ used g') := by
      rw [vmap_union, ← hZ, ← hZ', hY, sdiff_sdiff_left, union_comm]
      rfl
    have eX : univ \ Z = univ \ vmap φ (used g) := by rw [hZ]
    have eY' : Y = univ \ vmap φ (used g') := by rw [hY, hZ']
    simp only [F] at tot
    rw [eY, eX, eY'] at tot
    unfold ym
    linarith
  | [], _, _, _, _, _, _, _, _, _, _, three => exact absurd three (by simp)
  | [_], _, _, _, _, _, _, _, _, _, _, three => exact absurd three (by simp)
end
end Tri.TriCon

end

section

namespace Tri.TriCon
open Bic Finset Equiv Bic.Core
theorem om_two_re (r : ℕ) : (2 * om r).re = f2 r - BicLeaf.h0 r := by
  have : (2 * om r).re = 2 * (om r).re := by simp [Complex.mul_re]
  rw [this, BicLeaf.om_re]
  ring
theorem om_two_im (r : ℕ) (y : ℝ) (hy : 0 ≤ y) : |(2 * om r).im * y| ≤ g2 r * y := by
  have : (2 * om r).im = 2 * (om r).im := by simp [Complex.mul_im]
  rw [this, abs_mul, abs_mul, BicLeaf.om_im, abs_of_nonneg hy, abs_two]
  exact le_of_eq (by ring)
theorem om_data (r : ℕ) :
    (r % 4 = 0 ∧ om r = -1 ∧ f2 r = 0 ∧ BicLeaf.h0 r = 2 ∧ g2 r = 0) ∨
    (r % 4 = 1 ∧ om r = Complex.I ∧ f2 r = 0 ∧ BicLeaf.h0 r = 0 ∧ g2 r = 2) ∨
    (r % 4 = 2 ∧ om r = 1 ∧ f2 r = 2 ∧ BicLeaf.h0 r = 0 ∧ g2 r = 0) ∨
    (r % 4 = 3 ∧ om r = -Complex.I ∧ f2 r = 0 ∧ BicLeaf.h0 r = 0 ∧ g2 r = 2) := by
  have h2 : r % 2 = r % 4 % 2 := by omega
  have key : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases key with h | h | h | h
  · refine Or.inl ⟨h, ?_, ?_, ?_, ?_⟩ <;> simp [BicLeaf.om_cases, f2, BicLeaf.h0, g2, h, h2]
  · refine Or.inr (Or.inl ⟨h, ?_, ?_, ?_, ?_⟩) <;> simp [BicLeaf.om_cases, f2, BicLeaf.h0, g2, h, h2]
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_, ?_, ?_, ?_⟩)) <;> simp [BicLeaf.om_cases, f2, BicLeaf.h0, g2, h, h2]
  · refine Or.inr (Or.inr (Or.inr ⟨h, ?_, ?_, ?_, ?_⟩)) <;> simp [BicLeaf.om_cases, f2, BicLeaf.h0, g2, h, h2]
theorem pair_up (r1 r2 : ℕ) (y1 y2 z : ℝ) (p1 : 0 ≤ y1) (p2 : 0 ≤ y2) (pz : 0 ≤ z) (c1 : r2 % 2 = 0 → 2 * z ≤ y1)
    (c2 : r1 % 2 = 0 → 2 * z ≤ y2) :
    (f2 r1 - BicLeaf.h0 r1) * y1 + (f2 r2 - BicLeaf.h0 r2) * y2 + (4 * om r1 * om r2).re * z ≤
      f2 r1 * y1 + f2 r2 * y2 + (f2 r1 * f2 r2 + if (r1 + r2) % 4 = 2 then 0 else g2 r1 * g2 r2) * z := by
  have e : (r1 + r2) % 4 = (r1 % 4 + r2 % 4) % 4 := Nat.add_mod _ _ _
  rcases om_data r1 with ⟨a, o, f, h, g⟩ | ⟨a, o, f, h, g⟩ | ⟨a, o, f, h, g⟩ | ⟨a, o, f, h, g⟩ <;>
    rcases om_data r2 with ⟨a', o', f', h', g'⟩ | ⟨a', o', f', h', g'⟩ | ⟨a', o', f', h', g'⟩ |
      ⟨a', o', f', h', g'⟩ <;>
    rw [e, a, a', o, o', f, f', h, h', g, g'] <;> norm_num [Complex.mul_re, Complex.mul_im] <;>
    (try have := c1 (by omega)) <;> (try have := c2 (by omega)) <;> linarith
theorem pair_im (r1 r2 : ℕ) (y1 y2 z : ℝ) (p1 : 0 ≤ y1) (p2 : 0 ≤ y2) (pz : 0 ≤ z) (c1 : r2 % 2 = 0 → 2 * z ≤ y1)
    (c2 : r1 % 2 = 0 → 2 * z ≤ y2) :
    |(2 * om r1).im * y1 + (2 * om r2).im * y2 + (4 * om r1 * om r2).im * z| ≤
      g2 r1 * y1 + g2 r2 * y2 + (f2 r1 * g2 r2 + g2 r1 * f2 r2) * z := by
  rw [abs_le]
  rcases om_data r1 with ⟨a, o, f, h, g⟩ | ⟨a, o, f, h, g⟩ | ⟨a, o, f, h, g⟩ | ⟨a, o, f, h, g⟩ <;>
    rcases om_data r2 with ⟨a', o', f', h', g'⟩ | ⟨a', o', f', h', g'⟩ | ⟨a', o', f', h', g'⟩ |
      ⟨a', o', f', h', g'⟩ <;>
    rw [o, o', f, f', g, g'] <;> norm_num [Complex.mul_re, Complex.mul_im] <;>
    (try have := c1 (by omega)) <;> (try have := c2 (by omega)) <;> (try constructor) <;> linarith
theorem sum_neg (T : ℝ) (hT : 0 ≤ T) : ∀ P : List (ℕ × ℝ), (∀ c ∈ P, 0 ≤ c.2 ∧ (c.1 % 2 = 0 → c.2 ≤ T)) →
    -(P.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum ≤ (P.countP fun c => c.1 % 2 = 0) * (2 * T) := by
  intro P
  induction P with
  | nil => simp
  | cons c P ih =>
    intro h
    have ih' := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨p, q⟩ := h c List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases e : c.1 % 2 = 0
    · have q' := q e
      rw [if_pos (by simpa using e)]
      push_cast
      have : -((f2 c.1 - BicLeaf.h0 c.1) * c.2) ≤ 2 * T := by
        rcases om_data c.1 with ⟨-, -, f, g, -⟩ | ⟨-, -, f, g, -⟩ | ⟨-, -, f, g, -⟩ | ⟨-, -, f, g, -⟩ <;>
          rw [f, g] <;> linarith
      linarith
    · rw [if_neg (by simpa using e)]
      rcases om_data c.1 with ⟨a, -⟩ | ⟨-, -, f, g, -⟩ | ⟨a, -⟩ | ⟨-, -, f, g, -⟩
      · omega
      · rw [f, g]
        simp only [add_zero, sub_self, zero_mul]
        linarith
      · omega
      · rw [f, g]
        simp only [add_zero, sub_self, zero_mul]
        linarith
theorem sum_neg1 (T M : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M) : ∀ P : List (ℕ × ℝ),
    (∀ c ∈ P, 0 ≤ c.2 ∧ (c.1 % 2 = 0 → c.2 ≤ T ∧ 2 * c.2 ≤ M)) → (P.countP fun c => c.1 % 2 = 0) ≤ 3 →
    -(P.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum ≤ M + 4 * T := by
  intro P
  induction P with
  | nil =>
    intro _ _
    simp
    linarith
  | cons c P ih =>
    intro h n
    have ht := fun d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨p, q⟩ := h c List.mem_cons_self
    rw [List.countP_cons] at n
    rw [List.map_cons, List.sum_cons]
    by_cases e : c.1 % 2 = 0
    · obtain ⟨q1, q2⟩ := q e
      rw [if_pos (by simpa using e)] at n
      have s := sum_neg T hT P (fun d hd => ⟨(ht d hd).1, fun k => ((ht d hd).2 k).1⟩)
      have n2 : ((P.countP fun c => c.1 % 2 = 0 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show _ ≤ 2 by omega)
      have s2 := mul_le_mul_of_nonneg_right n2 (show (0 : ℝ) ≤ 2 * T by linarith)
      have : -((f2 c.1 - BicLeaf.h0 c.1) * c.2) ≤ M := by
        rcases om_data c.1 with ⟨-, -, f, g, -⟩ | ⟨-, -, f, g, -⟩ | ⟨-, -, f, g, -⟩ | ⟨-, -, f, g, -⟩ <;>
          rw [f, g] <;> linarith
      linarith
    · have := ih ht (by rw [if_neg (by simpa using e)] at n; omega)
      have : (f2 c.1 - BicLeaf.h0 c.1) * c.2 = 0 := by
        rcases om_data c.1 with ⟨a, -⟩ | ⟨-, -, f, g, -⟩ | ⟨a, -⟩ | ⟨-, -, f, g, -⟩
        · omega
        · rw [f, g]; ring
        · omega
        · rw [f, g]; ring
      linarith
theorem list_up (Q : ℕ → ℝ) : ∀ P : List (ℕ × ℝ), (∀ c ∈ P, 0 ≤ c.2 ∧ c.2 ≤ Q c.1) →
    (P.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum ≤ ((P.map Prod.fst).map fun c => f2 c * Q c).sum := by
  intro P h
  rw [List.map_map]
  refine List.sum_le_sum fun c hc => ?_
  obtain ⟨p, q⟩ := h c hc
  have := mul_le_mul_of_nonneg_left q (BicLeaf.f2_nn c.1)
  have := mul_nonneg (BicLeaf.h0_nn c.1) p
  simp only [Function.comp]
  linarith
theorem list_im (Q : ℕ → ℝ) : ∀ P : List (ℕ × ℝ), (∀ c ∈ P, 0 ≤ c.2 ∧ c.2 ≤ Q c.1) →
    |(P.map fun c => (2 * om c.1).im * c.2).sum| ≤ ((P.map Prod.fst).map fun c => g2 c * Q c).sum := by
  intro P
  induction P with
  | nil => simp
  | cons c P ih =>
    intro h
    obtain ⟨p, q⟩ := h c List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun d hd => h d (List.mem_cons_of_mem _ hd)))
    exact (om_two_im _ _ p).trans (mul_le_mul_of_nonneg_left q (BicLeaf.g2_nn _))
theorem re_sum (m0 : ℝ) (P : List (ℕ × ℝ)) :
    ((m0 : ℂ) + (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum).re = m0 + (P.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum ∧
    ((m0 : ℂ) + (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum).im = (P.map fun c => (2 * om c.1).im * c.2).sum := by
  have : (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum.re = (P.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum ∧
      (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum.im = (P.map fun c => (2 * om c.1).im * c.2).sum := by
    induction P with
    | nil => simp
    | cons c P ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.add_im, Complex.re_mul_ofReal,
        Complex.im_mul_ofReal, om_two_re, ih.1, ih.2, and_self]
  simp [this.1, this.2]
theorem finish (n l : ℕ) (x : ℝ) (hx : 0 < x) (hn : 4 ≤ n) (w : ℂ) (m0 : ℝ) (m0p : 0 ≤ m0) (P : List (ℕ × ℝ))
    (cyc : List ℕ) (hc : cyc = P.map Prod.fst)
    (hw : w = (m0 : ℂ) + (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum)
    (hy : ∀ c ∈ P, 0 ≤ c.2 ∧ c.2 ≤ S x (n + 2 - c.1) ∧ (c.1 % 2 = 0 → 4 ≤ c.1 ∧ c.1 ≤ n ∧ 2 * c.2 ≤ m0))
    (h0' : m0 ≤ S x (n + 2) + S x l * S x (n + 2 - l) + 2 * S x n + S x 4 * S x (n - 4))
    (low : ((∀ c ∈ P, c.1 % 2 = 0) → 0 ≤ w.re) ∧ ((¬ ∀ c ∈ P, c.1 % 2 = 0) → (P.countP fun c => c.1 % 2 = 0) ≤ 3)) :
    |w.re| ≤ conA l cyc [] n x ∧ |w.im| ≤ conB cyc [] n x := by
  have e := re_sum m0 P
  rw [← hw] at e
  have yy : ∀ c ∈ P, 0 ≤ c.2 ∧ c.2 ≤ S x (n + 2 - c.1) := fun c h => ⟨(hy c h).1, (hy c h).2.1⟩
  have up := list_up (fun c => S x (n + 2 - c)) P yy
  have im := list_im (fun c => S x (n + 2 - c)) P yy
  rw [← hc] at up im
  simp only [conA, conB, List.map_nil, List.sum_nil, add_zero]
  have nn : 0 ≤ (cyc.map fun c => f2 c * S x (n + 2 - c)).sum := List.sum_nonneg fun a ha => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    exact mul_nonneg (BicLeaf.f2_nn _) (S_nn hx _)
  refine ⟨abs_le.2 ⟨?_, by rw [e.1]; linarith⟩, by rw [e.2]; exact im⟩
  have low4 := S_low hx hn
  have base : 4 * S x (n - 2) ≤ S x (n + 2) + S x l * S x (n + 2 - l) + 2 * S x n + S x 4 * S x (n - 4) := by
    have := mul_nonneg (S_nn hx l) (S_nn hx (n + 2 - l))
    linarith
  have : -w.re ≤ 4 * S x (n - 2) := by
    by_cases hb : ∀ c ∈ P, c.1 % 2 = 0
    · have := low.1 hb
      have := S_nn hx (n - 2)
      linarith
    have := sum_neg1 (S x (n - 2)) m0 (S_nn hx _) m0p P (fun c h => by
      refine ⟨(hy c h).1, fun ev => ?_⟩
      obtain ⟨c4, cn, c2⟩ := (hy c h).2.2 ev
      exact ⟨(hy c h).2.1.trans (S_mono hx (by omega) (by omega)), c2⟩) (low.2 hb)
    rw [e.1]
    linarith
  linarith
section
variable {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]
variable {k : ι → ℕ} {s t : ι → B}
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
structure Cyc (hS : Simp k s t) (g : ι → Fin 3) (D : Finset ι) (L : ℕ) : Prop where
  valid : Valid s t g
  used_eq : used g = D
  size : vsize k D = L
  cyc : (rho hS g).IsCycle
  wt_eq : wt hS g = om L
theorem mkCyc (hS : Simp k s t) {g : ι → Fin 3} {D : Finset ι} {L : ℕ} (hg : Valid s t g) (i0 : ι) (h0 : g i0 ≠ 0)
    (n : ℕ) (hc : ∀ i ∈ used g, s i ∈ (grow s t g)^[n] {s i0}) (hu : used g = D) (hL : vsize k D = L) :
    Cyc hS g D L := by
  refine ⟨hg, hu, hL, rho_cycle hS hg i0 h0 n hc, ?_⟩
  rw [wt_cycle hS hg i0 h0 n hc, ← hL, ← hu]
  rfl
variable {hS : Simp k s t} {g g' : ι → Fin 3} {D D' : Finset ι} {L L' : ℕ}
theorem Cyc.card (c : Cyc hS g D L) (φ : Chain k s t ↪g G) : (vmap φ D).card = L := by
  rw [← c.used_eq, vmap_card hS φ c.valid, c.used_eq, c.size]
theorem Cyc.le (c : Cyc hS g D L) (φ : Chain k s t ↪g G) : L ≤ Fintype.card V := c.card φ ▸ card_le_univ _
theorem Cyc.cancel (c : Cyc hS g D L) (φ : Chain k s t ↪g G) {x : ℝ} (hx : 0 < x) (h : L % 2 = 0) :
    2 * ym φ x D ≤ m G x univ := by
  have := y_cancel0 hS φ hx c.valid c.cyc (by rw [c.used_eq, c.size]; exact h)
  rwa [c.used_eq] at this
theorem Cyc.beside (c : Cyc hS g D L) (φ : Chain k s t ↪g G) {x : ℝ} (hx : 0 < x) (h : L % 2 = 0) (E : Finset ι)
    (hd : Disjoint (vmap φ E) (vmap φ D)) : 2 * ym φ x (D ∪ E) ≤ ym φ x E := by
  have := y_cancel hS φ hx c.valid c.cyc (by rw [c.used_eq, c.size]; exact h) E (by rw [c.used_eq]; exact hd)
  rwa [c.used_eq] at this
theorem ym_nn (φ : Chain k s t ↪g G) {x : ℝ} (hx : 0 < x) (D : Finset ι) : 0 ≤ ym φ x D := m_nn G hx _
theorem Cyc.forest (c : Cyc hS g D L) (φ : Chain k s t ↪g G) (hP : Peel G (rng φ) univ) {x : ℝ} (hx : 0 < x)
    (hdec : ∀ A ∈ (free s t (br s t D)).powerset, MinD s t A → A = ∅) :
    ym φ x D ≤ S x (Fintype.card V + 2 - L) :=
  y_forest hS φ hP hx D L (c.card φ) hdec
end
section
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
theorem th4_bound (a b c d : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ c) (h4 : c ≤ d) (h5 : 2 ≤ b)
    (φ : th4 a b c d ↪g G) (hP : Peel G (rng φ) univ) (l : ℕ)
    (hl : l ∈ [a + b, a + c, a + d, b + c, b + d, c + d])
    (hmin : ∀ e ∈ [a + b, a + c, a + d, b + c, b + d, c + d], l ≤ e) (x : ℝ) (hx : 0 < x) :
    |(W G univ x).re| ≤ conA l [a + b, a + c, a + d, b + c, b + d, c + d] [] (Fintype.card V) x ∧
      |(W G univ x).im| ≤ conB [a + b, a + c, a + d, b + c, b + d, c + d] [] (Fintype.card V) x := by
  set k : Fin 4 → ℕ := ![a - 1, b - 1, c - 1, d - 1] with hk
  set s : Fin 4 → Fin 2 := fun _ => 0 with hs
  set t : Fin 4 → Fin 2 := fun _ => 1 with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have hS : Simp k s t := by
    refine ⟨fun _ => by simp [hs, ht], fun i j p q _ => ?_⟩
    have : ∀ i, k i = 0 → i = 0 := by
      intro i hi
      fin_cases i
      · rfl
      · change b - 1 = 0 at hi; omega
      · change c - 1 = 0 at hi; omega
      · change d - 1 = 0 at hi; omega
    rw [this i p, this j q]
  have vs : ∀ i j : Fin 4, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have C1 : Cyc hS ![1,2,0,0] {0,1} (a + b) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k0, k1]; omega)
  have C2 : Cyc hS ![1,0,2,0] {0,2} (a + c) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k0, k2]; omega)
  have C3 : Cyc hS ![1,0,0,2] {0,3} (a + d) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k0, k3]; omega)
  have C4 : Cyc hS ![0,1,2,0] {1,2} (b + c) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k1, k2]; omega)
  have C5 : Cyc hS ![0,1,0,2] {1,3} (b + d) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k1, k3]; omega)
  have C6 : Cyc hS ![0,0,1,2] {2,3} (c + d) := mkCyc hS (by rw [hs, ht]; decide) 2 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k2, k3]; omega)
  have D1 : Cyc hS ![2,1,0,0] {0,1} (a + b) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k0, k1]; omega)
  have D2 : Cyc hS ![2,0,1,0] {0,2} (a + c) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k0, k2]; omega)
  have D3 : Cyc hS ![2,0,0,1] {0,3} (a + d) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k0, k3]; omega)
  have D4 : Cyc hS ![0,2,1,0] {1,2} (b + c) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k1, k2]; omega)
  have D5 : Cyc hS ![0,2,0,1] {1,3} (b + d) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k1, k3]; omega)
  have D6 : Cyc hS ![0,0,2,1] {2,3} (c + d) := mkCyc hS (by rw [hs, ht]; decide) 2 (by decide) 2
    (by rw [hs, ht]; decide) (by decide) (by rw [vs _ _ (by decide), k2, k3]; omega)
  have F1 := C1.forest φ hP hx (by rw [hs, ht]; decide)
  have F2 := C2.forest φ hP hx (by rw [hs, ht]; decide)
  have F3 := C3.forest φ hP hx (by rw [hs, ht]; decide)
  have F4 := C4.forest φ hP hx (by rw [hs, ht]; decide)
  have F5 := C5.forest φ hP hx (by rw [hs, ht]; decide)
  have F6 := C6.forest φ hP hx (by rw [hs, ht]; decide)
  set P : List (ℕ × ℝ) := [(a + b, ym φ x {0,1}), (a + c, ym φ x {0,2}), (a + d, ym φ x {0,3}),
    (b + c, ym φ x {1,2}), (b + d, ym φ x {1,3}), (c + d, ym φ x {2,3})] with hPl
  have hW : W G univ x = (m G x univ : ℂ) + (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum := by
    rw [sachs_core hS φ hP x]
    have list : univ.filter (Valid s t) = ({![0,0,0,0], ![1,2,0,0], ![2,1,0,0], ![1,0,2,0], ![2,0,1,0], ![1,0,0,2],
        ![2,0,0,1], ![0,1,2,0], ![0,2,1,0], ![0,1,0,2], ![0,2,0,1], ![0,0,1,2], ![0,0,2,1]} : Finset (Fin 4 → Fin 3)) := by
      rw [hs, ht]; decide
    have z : Valid s t ![0,0,0,0] := by rw [hs, ht]; decide
    have zu : used (![0,0,0,0] : Fin 4 → Fin 3) = ∅ := by decide
    rw [show (∑ f ∈ univ.filter (Valid s t), wt hS f * (m G x (univ \ (vset k s t (used f)).map φ.toEmbedding) : ℂ)) =
      ∑ f ∈ univ.filter (Valid s t), wt hS f * (ym φ x (used f) : ℂ) from rfl, list]
    iterate 12 rw [sum_insert (by decide)]
    rw [sum_singleton, wt_zero hS _ (by decide) z, zu]
    rw [C1.wt_eq, C2.wt_eq, C3.wt_eq, C4.wt_eq, C5.wt_eq, C6.wt_eq, D1.wt_eq, D2.wt_eq, D3.wt_eq, D4.wt_eq,
      D5.wt_eq, D6.wt_eq, C1.used_eq, C2.used_eq, C3.used_eq, C4.used_eq, C5.used_eq, C6.used_eq, D1.used_eq,
      D2.used_eq, D3.used_eq, D4.used_eq, D5.used_eq, D6.used_eq]
    have e0 : ym φ x (∅ : Finset (Fin 4)) = m G x univ := by
      rw [ym, vmap, vset_empty, map_empty, sdiff_empty]
    rw [e0, hPl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have n4 : 4 ≤ Fintype.card V := by
    have := C6.le φ
    omega
  refine finish _ l x hx n4 _ _ (m_nn G hx _) P _ (by rw [hPl]; rfl) hW ?_ ?_ ?_
  · intro e he
    have one : ∀ (g : Fin 4 → Fin 3) (D : Finset (Fin 4)) (L : ℕ), Cyc hS g D L → 3 ≤ L →
        ym φ x D ≤ S x (Fintype.card V + 2 - L) → 0 ≤ ym φ x D ∧ ym φ x D ≤ S x (Fintype.card V + 2 - L) ∧
          (L % 2 = 0 → 4 ≤ L ∧ L ≤ Fintype.card V ∧ 2 * ym φ x D ≤ m G x univ) := fun g D L c h3 f =>
      ⟨ym_nn φ hx D, f, fun ev => ⟨by omega, c.le φ, c.cancel φ hx ev⟩⟩
    simp only [hPl, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one _ _ _ C1 (by omega) F1
    · exact one _ _ _ C2 (by omega) F2
    · exact one _ _ _ C3 (by omega) F3
    · exact one _ _ _ C4 (by omega) F4
    · exact one _ _ _ C5 (by omega) F5
    · exact one _ _ _ C6 (by omega) F6
  · have lab : l = a + b := by
      have := hmin (a + b) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      omega
    refine m_top hS φ hP hx 2 3 (by decide) 0 0 (Nat.zero_le _) (Nat.zero_le _) {0} {0} ?_ ?_ {0,1} 0 (by decide) l
      (by rw [lab]; exact C1.card φ) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
      (Or.inl (by rw [hs, ht]; decide)) n4
    · intro z hz
      rw [mem_singleton.1 hz]
      exact Or.inl (node_zero (k := k) (s := s) (t := t) 2).symm
    · intro z hz
      rw [mem_singleton.1 hz]
      exact Or.inl (node_zero (k := k) (s := s) (t := t) 3).symm
  · constructor
    · intro hb
      simp only [hPl, List.forall_mem_cons] at hb
      obtain ⟨e1, e2, e3, -⟩ := hb
      refine model_bip hS φ hP hx ![0, a] (fun i => ?_)
      change ((![0, a] : Fin 2 → ℕ) 0 + k i + 1) % 2 = (![0, a] : Fin 2 → ℕ) 1 % 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, k0, k1, k2, k3] <;> omega
    · intro hb
      simp only [hPl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
      simp only [hPl, List.countP_cons, List.countP_nil]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb' | hb' <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
        simp [Nat.add_mod, ha, hb', hc, hd] at hb ⊢
end
end Tri.TriCon

end

section

namespace Tri.TriCon
open Bic Finset Equiv Bic.Core
section
variable {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]
variable {k : ι → ℕ} {s t : ι → B}
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
theorem chain_mid {α : Type} {R : α → α → Prop} (p m q : List α) (h : (p ++ m ++ q).IsChain R) : m.IsChain R :=
  (List.isChain_append.1 (List.isChain_append.1 h).1).2.1
theorem vmap_disj (φ : Chain k s t ↪g G) (D E : Finset ι)
    (h : ∀ i ∈ D, ∀ j ∈ E, i ≠ j ∧ s i ≠ s j ∧ s i ≠ t j ∧ t i ≠ s j ∧ t i ≠ t j) :
    Disjoint (vmap φ D) (vmap φ E) := by
  refine (disjoint_map _).2 (disjoint_left.2 fun a ha hb => ?_)
  rcases a with b | p
  · obtain ⟨i, hi, e⟩ := mem_inl.1 ha
    obtain ⟨j, hj, f⟩ := mem_inl.1 hb
    obtain ⟨-, h1, h2, h3, h4⟩ := h i hi j hj
    rcases e with e | e <;> rcases f with f | f
    · exact h1 (e.trans f.symm)
    · exact h2 (e.trans f.symm)
    · exact h3 (e.trans f.symm)
    · exact h4 (e.trans f.symm)
  · exact (h _ (mem_inr.1 ha) _ (mem_inr.1 hb)).1 rfl
theorem node_ears {β δ : ι} (hne : β ≠ δ) (h : s β ≠ s δ ∧ s β ≠ t δ ∧ t β ≠ s δ ∧ t β ≠ t δ) {p q : ℕ}
    (hp : p ≤ k β + 1) (hq : q ≤ k δ + 1) : node k s t β p ≠ node k s t δ q := by
  intro e
  rcases node_cases (s := s) (t := t) (i := β) hp with ⟨hp', c⟩ | ⟨hp', c⟩ | ⟨hp', c⟩ <;>
    rcases node_cases (s := s) (t := t) (i := δ) hq with ⟨hq', d⟩ | ⟨hq', d⟩ | ⟨hq', d⟩ <;>
    rw [c, d] at e
  · exact h.1 (Sum.inl.inj e)
  · exact h.2.1 (Sum.inl.inj e)
  · exact Sum.inl_ne_inr e
  · exact h.2.2.1 (Sum.inl.inj e)
  · exact h.2.2.2 (Sum.inl.inj e)
  · exact Sum.inl_ne_inr e
  · exact Sum.inr_ne_inl e
  · exact Sum.inr_ne_inl e
  · exact hne (by injection e with e; exact congrArg Sigma.fst e)
theorem y_two (hS : Simp k s t) (φ : Chain k s t ↪g G) {x : ℝ} (hx : 0 < x) {g g' : ι → Fin 3} (hg : Valid s t g)
    (hg' : Valid s t g') (hc : (rho hS g).IsCycle) (hc' : (rho hS g').IsCycle) (hev : vsize k (used g) % 2 = 0)
    (hev' : vsize k (used g') % 2 = 0) (β δ : ι) (hβ : β ∈ used g') (hδ : δ ∈ used g') (hβ0 : β ∉ used g)
    (hδ0 : δ ∉ used g) (hne : β ≠ δ) (hbr : s β ≠ s δ ∧ s β ≠ t δ ∧ t β ≠ s δ ∧ t β ≠ t δ)
    (hodd : k δ % 2 = 1) (hcov : s β ∈ br s t (used g) ∧ t β ∈ br s t (used g) ∧ s δ ∈ br s t (used g) ∧
      t δ ∈ br s t (used g)) :
    2 * ym φ x (used g) + 2 * ym φ x (used g') ≤ m G x univ := by
  have dir : ∀ i ∈ used g', g' i = 1 ∨ g' i = 2 := fun i hi => (fin3 (g' i)).resolve_left (mem_filter.1 hi).2
  let q : ι → ℕ → (B ⊕ Σ i, Fin (k i)) := fun i j =>
    if g' i = 1 then node k s t i j else node k s t i (k i + 1 - j)
  have qnode : ∀ i j, j ≤ k i + 1 → ∃ p, p ≤ k i + 1 ∧ q i j = node k s t i p := by
    intro i j hj
    by_cases h : g' i = 1
    · exact ⟨j, hj, if_pos h⟩
    · exact ⟨k i + 1 - j, by omega, if_neg h⟩
  have step : ∀ i ∈ used g', ∀ j ≤ k i, rho hS g' (q i j) = q i (j + 1) := by
    intro i hi j hj
    by_cases h : g' i = 1
    · simp only [q, if_pos h]
      exact rho_fwd hS hg' h hj
    · have h2 := (dir i hi).resolve_left h
      simp only [q, if_neg h]
      rw [show k i + 1 - j = (k i - j) + 1 by omega, show k i + 1 - (j + 1) = k i - j by omega]
      exact rho_bwd hS hg' h2 (by omega)
  have pw : ∀ i ∈ used g', ∀ j ≤ k i + 1, ((rho hS g') ^ j) (q i 0) = q i j := by
    intro i hi j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega), step i hi j (by omega)]
  have ends : ∀ i j, j = 0 ∨ j = k i + 1 → ∃ b, (b = s i ∨ b = t i) ∧ q i j = .inl b := by
    intro i j hj
    by_cases h : g' i = 1
    · simp only [q, if_pos h]
      rcases hj with rfl | rfl
      · exact ⟨_, Or.inl rfl, node_zero i⟩
      · exact ⟨_, Or.inr rfl, node_last i⟩
    · simp only [q, if_neg h]
      rcases hj with rfl | rfl
      · rw [Nat.sub_zero]
        exact ⟨_, Or.inr rfl, node_last i⟩
      · rw [Nat.sub_self]
        exact ⟨_, Or.inl rfl, node_zero i⟩
  have qne : ∀ j ≤ k δ + 1, ∀ j' ≤ k β + 1, q δ j ≠ q β j' := by
    intro j hj j' hj' e
    obtain ⟨p, hp, e1⟩ := qnode δ j hj
    obtain ⟨p', hp', e2⟩ := qnode β j' hj'
    rw [e1, e2] at e
    exact node_ears hne hbr hp' hp e.symm
  set a0 := q β 0 with ha0
  have moved : rho hS g' a0 ≠ a0 := by
    obtain ⟨p, hp, e⟩ := qnode β 0 (by omega)
    rw [ha0, e]
    exact rho_node_ne hS hg' (mem_filter.1 hβ).2 hp
  obtain ⟨l, l1, l2, l3, l4, l5, l6⟩ := cyc_list hS φ hg' hc' a0 moved
  have len : l.length % 2 = 0 := by rw [l3, rho_card hS hg']; exact hev'
  have mem0 : φ (q δ 0) ∈ l := by
    rw [← List.mem_toFinset, l4]
    obtain ⟨b, hb, e⟩ := ends δ 0 (Or.inl rfl)
    refine mem_map.2 ⟨q δ 0, ?_, rfl⟩
    rw [e]
    exact mem_inl.2 ⟨δ, hδ, hb.imp Eq.symm Eq.symm⟩
  obtain ⟨n0, hn0, en0⟩ := List.mem_iff_getElem.1 mem0
  have en : ((rho hS g') ^ n0) a0 = q δ 0 := φ.injective ((l5 n0 hn0).symm.trans en0)
  have shift : ∀ j ≤ k δ + 1, ((rho hS g') ^ (n0 + j)) a0 = q δ j := by
    intro j hj
    rw [add_comm, pow_add, Perm.mul_apply, en, pw δ hδ j hj]
  have full : ((rho hS g') ^ l.length) a0 = a0 := by
    rw [l3, ← hc'.orderOf, pow_orderOf_eq_one, Perm.one_apply]
  have inside : n0 + (k δ + 1) < l.length := by
    by_contra h
    have := shift (l.length - n0) (by omega)
    rw [show n0 + (l.length - n0) = l.length by omega, full] at this
    exact qne (l.length - n0) (by omega) 0 (by omega) this.symm
  have two : 2 ≤ n0 := by
    have h0 : n0 ≠ 0 := by
      intro h
      rw [h, pow_zero, Perm.one_apply] at en
      exact qne 0 (by omega) 0 (by omega) en.symm
    have h1 : n0 ≠ 1 := by
      intro h
      rw [h, pow_one, step β hβ 0 (Nat.zero_le _)] at en
      exact qne 0 (by omega) 1 (by omega) en.symm
    omega
  obtain ⟨n, i, hi, i3, ilen, ieq, iodd, brv⟩ : ∃ n i, n ≤ k δ ∧ 3 ≤ i ∧ i + 1 < l.length ∧ i = n0 + n ∧ i % 2 = 1 ∧
      (n = 0 ∨ n + 1 = k δ + 1) := by
    by_cases h : n0 % 2 = 1
    · exact ⟨0, n0, Nat.zero_le _, by omega, by omega, rfl, h, Or.inl rfl⟩
    · exact ⟨k δ, n0 + k δ, le_rfl, by omega, by omega, rfl, by omega, Or.inr rfl⟩
  have get : ∀ j ≤ 1, ∀ h : i + j < l.length, l[i + j] = φ (q δ (n + j)) := by
    intro j hj h
    rw [l5 _ h, show i + j = n0 + (n + j) by omega, shift (n + j) (by omega)]
  have qe : ∀ i' j, j ≤ k i' → ∃ p, p ≤ k i' ∧
      s(q i' j, q i' (j + 1)) = s(node k s t i' p, node k s t i' (p + 1)) := by
    intro i' j hj
    by_cases h : g' i' = 1
    · exact ⟨j, hj, by simp only [q, if_pos h]⟩
    · refine ⟨k i' - j, by omega, ?_⟩
      simp only [q, if_neg h]
      rw [show k i' + 1 - j = k i' - j + 1 by omega, show k i' + 1 - (j + 1) = k i' - j by omega]
      exact Sym2.eq_swap
  have keepg : ∀ i' j', j' ≤ k i' → i' ∉ used g → ∀ i0 ∈ used g, ∀ j0 ≤ k i0,
      s(φ (node k s t i0 j0), φ (node k s t i0 (j0 + 1))) ≠ s(φ (q i' j'), φ (q i' (j' + 1))) := by
    intro i' j' hj' hi' i0 hi0 j0 hj0 e
    obtain ⟨p, hp, e2⟩ := qe i' j' hj'
    have e3 : s(node k s t i0 j0, node k s t i0 (j0 + 1)) = s(q i' j', q i' (j' + 1)) :=
      Sym2.map.injective φ.injective (by simpa only [Sym2.map_mk] using e)
    rw [e2] at e3
    exact hi' (edge_ear hS hj0 hp (Sym2.eq_iff.1 e3) ▸ hi0)
  have g0 := get 0 (by omega) (by omega)
  have g1 := get 1 le_rfl ilen
  simp only [Nat.add_zero] at g0
  have e0 : l[0]'(by omega) = φ (q β 0) := by
    rw [l5]
    rfl
  have e1 : l[1]'(by omega) = φ (q β 1) := by
    rw [l5, pow_one, step β hβ 0 (Nat.zero_le _)]
  have decomp : ∃ a b c d, ∃ r1 r2 : List V, l = a :: b :: (r1 ++ c :: d :: r2) ∧ r1.length = i - 2 ∧
      a = φ (q β 0) ∧ b = φ (q β 1) ∧ c = φ (q δ n) ∧ d = φ (q δ (n + 1)) := by
    refine ⟨l[0]'(by omega), l[1]'(by omega), l[i]'(by omega), l[i + 1]'ilen, (l.drop 2).take (i - 2), l.drop (i + 2),
      ?_, by rw [List.length_take, List.length_drop]; omega, e0, e1, ?_, ?_⟩
    · have h1 : (l.drop 2).drop (i - 2) = l.drop i := by
        rw [List.drop_drop, show 2 + (i - 2) = i by omega]
      have h2 : l.drop i = l[i]'(by omega) :: l[i + 1]'ilen :: l.drop (i + 2) := by
        rw [List.drop_eq_getElem_cons (show i < l.length by omega), List.drop_eq_getElem_cons ilen]
      rw [← h2, ← h1, List.take_append_drop, ← List.drop_eq_getElem_cons (show 1 < l.length by omega),
        ← List.drop_eq_getElem_cons (show 0 < l.length by omega), List.drop_zero]
    · exact g0
    · exact g1
  obtain ⟨a, b, c, d, r1, r2, el, lr1, ea, eb, ec, ed⟩ := decomp
  have r2len : r2.length + i + 2 = l.length := by
    have := congrArg List.length el
    simp only [List.length_cons, List.length_append] at this
    omega
  have nd := l1
  rw [el] at nd
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at nd
  obtain ⟨⟨ab, a1, ac, ad, a2⟩, ⟨b1, bc, bd, b2⟩, n1, ⟨⟨cd, c2⟩, d2, n2⟩, dj⟩ := nd
  have c1 : c ∉ r1 := fun h => dj c h c (Or.inl rfl) rfl
  have d1 : d ∉ r1 := fun h => dj d h d (Or.inr (Or.inl rfl)) rfl
  have d12 : ∀ v ∈ r1, v ∉ r2 := fun v h h' => dj v h v (Or.inr (Or.inr h')) rfl
  set Y1 := univ \ vmap φ (used g) with hY1
  set Y2 := univ \ vmap φ (used g') with hY2
  have l4' : l.toFinset = vmap φ (used g') := l4
  have mY : ∀ v, v ∈ Y2 ↔ v ∉ l := fun v => by
    rw [hY2, mem_sdiff, ← l4', List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have ml : ∀ v, v ∈ l ↔ v = a ∨ v = b ∨ v ∈ r1 ∨ v = c ∨ v = d ∨ v ∈ r2 := fun v => by
    rw [el]
    simp only [List.mem_cons, List.mem_append]
  have inZ : ∀ bb ∈ br s t (used g), φ (.inl bb) ∉ Y1 := fun bb h => br_notMem φ (used g) bb h
  have aY1 : a ∉ Y1 := by
    obtain ⟨bb, hb, e⟩ := ends β 0 (Or.inl rfl)
    rw [ea, e]
    refine inZ bb ?_
    rcases hb with rfl | rfl
    · exact hcov.1
    · exact hcov.2.1
  have cdY1 : c ∉ Y1 ∨ d ∉ Y1 := by
    have br' : ∀ bb, bb = s δ ∨ bb = t δ → bb ∈ br s t (used g) := by
      rintro bb (rfl | rfl)
      · exact hcov.2.2.1
      · exact hcov.2.2.2
    rcases brv with h | h
    · obtain ⟨bb, hb, e⟩ := ends δ n (Or.inl h)
      exact Or.inl (by rw [ec, e]; exact inZ bb (br' bb hb))
    · obtain ⟨bb, hb, e⟩ := ends δ (n + 1) (Or.inr h)
      exact Or.inr (by rw [ed, e]; exact inZ bb (br' bb hb))
  have chain := l2
  have last : G.Adj (l[l.length - 1]'(by omega)) a := by
    rw [l5, ea]
    exact l6
  have hab : G.Adj a b := by
    rw [el] at chain
    exact (List.isChain_cons_cons.1 chain).1
  have hcd : G.Adj c d := by
    have : [c, d].IsChain G.Adj := chain_mid (a :: b :: r1) [c, d] r2 (by rw [show (a :: b :: r1) ++ [c, d] ++ r2 = l by rw [el]; simp]; exact chain)
    exact (List.isChain_cons_cons.1 this).1
  set G1 := G.deleteEdges {s(a, b)} with hG1
  set G2 := G1.deleteEdges {s(c, d)} with hG2
  have ne : s(c, d) ≠ s(a, b) := by
    intro e
    rcases Sym2.eq_iff.1 e with ⟨q1, _⟩ | ⟨q1, _⟩
    · exact ac q1.symm
    · exact bc q1.symm
  have hcd1 : G1.Adj c d := by
    rw [hG1, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨hcd, ne⟩
  have s1 := m_split G x univ a b (mem_univ _) (mem_univ _) hab
  have s2 := m_split G1 x univ c d (mem_univ _) (mem_univ _) hcd1
  rw [← hG1] at s1
  rw [← hG2] at s2
  have A : 2 * m G x Y1 ≤ m G2 x univ := by
    have surv : ∀ i0 ∈ used g, ∀ j0 ≤ k i0, G2.Adj (φ (node k s t i0 j0)) (φ (node k s t i0 (j0 + 1))) := by
      intro i0 hi0 j0 hj0
      rw [hG2, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hG1, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      refine ⟨⟨cyc_adj φ hS i0 j0 hj0, ?_⟩, ?_⟩
      · rw [ea, eb]
        exact keepg β 0 (Nat.zero_le _) hβ0 i0 hi0 j0 hj0
      · rw [ec, ed]
        exact keepg δ n hi hδ0 i0 hi0 j0 hj0
    have := cyc_cancel hS φ hg hc G2 surv hx univ Y1 (sdiff_union_of_subset (subset_univ _)).symm sdiff_disjoint
      (by rw [rho_card hS hg]; exact hev)
    have cg : m G x Y1 = m G2 x Y1 := by
      refine m_congr x Y1 (fun u hu v hv => ?_)
      rw [hG2, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hG1, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      refine ⟨fun h => ⟨⟨h, fun e => ?_⟩, fun e => ?_⟩, fun h => h.1.1⟩
      · rcases Sym2.eq_iff.1 e with ⟨q1, _⟩ | ⟨_, q1⟩
        · exact aY1 (q1 ▸ hu)
        · exact aY1 (q1 ▸ hv)
      · rcases Sym2.eq_iff.1 e with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · rcases cdY1 with h | h
          · exact h (q1 ▸ hu)
          · exact h (q2 ▸ hv)
        · rcases cdY1 with h | h
          · exact h (q2 ▸ hv)
          · exact h (q1 ▸ hu)
    rwa [cg]
  have al : a ∈ l := (ml a).2 (Or.inl rfl)
  have bl : b ∈ l := (ml b).2 (Or.inr (Or.inl rfl))
  have r1l : ∀ v ∈ r1, v ∈ l := fun v h => (ml v).2 (Or.inr (Or.inr (Or.inl h)))
  have r2l : ∀ v ∈ r2, v ∈ l := fun v h => (ml v).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have B' : m G x Y2 ≤ m G x ((univ.erase a).erase b) := by
    set r := r1 ++ c :: d :: r2 with hr
    have mr : ∀ v, v ∈ r ↔ v ∈ r1 ∨ v = c ∨ v = d ∨ v ∈ r2 := fun v => by
      simp only [hr, List.mem_append, List.mem_cons]
    have ar : a ∉ r := by
      rw [mr]
      rintro (h | h | h | h)
      exacts [a1 h, ac h, ad h, a2 h]
    have br1 : b ∉ r := by
      rw [mr]
      rintro (h | h | h | h)
      exacts [b1 h, bc h, bd h, b2 h]
    have rn : r.Nodup := by
      have := l1
      rw [el, List.nodup_cons, List.nodup_cons] at this
      exact this.2.2
    have rc : r.IsChain G.Adj := chain_mid [a, b] r [] (by rw [show [a, b] ++ r ++ [] = l by rw [el]; simp [hr]]; exact chain)
    have e : (univ.erase a).erase b = Y2 ∪ r.toFinset := by
      ext v
      have ev : v ∈ l ↔ v = a ∨ v = b ∨ v ∈ r := by rw [ml, mr]
      simp only [mem_erase, mem_univ, and_true, mem_union, List.mem_toFinset, mY, ev]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : v ∈ r
        · exact Or.inr h
        · exact Or.inl (by simp [h1, h2, h])
      · rintro (h | h)
        · exact ⟨fun q => h (Or.inr (Or.inl q)), fun q => h (Or.inl q)⟩
        · exact ⟨fun q => br1 (q ▸ h), fun q => ar (q ▸ h)⟩
    rw [e]
    refine m_path' G hx Y2 r ?_ rn rc (fun v hv h => (mY v).1 h ?_)
    · simp only [hr, List.length_append, List.length_cons]
      omega
    · exact (ml v).2 (Or.inr (Or.inr ((mr v).1 hv)))
  have C' : m G x Y2 ≤ m G1 x ((univ.erase c).erase d) := by
    have cg : m G x Y2 = m G1 x Y2 := by
      refine m_congr x Y2 (fun u hu v hv => ?_)
      rw [hG1, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun h => ⟨h, fun e => ?_⟩, fun h => h.1⟩
      rcases Sym2.eq_iff.1 e with ⟨q1, _⟩ | ⟨_, q1⟩
      · exact (mY u).1 hu (q1 ▸ al)
      · exact (mY v).1 hv (q1 ▸ al)
    have keep : ∀ u v, G.Adj u v → u ≠ a → v ≠ a → G1.Adj u v := by
      intro u v h hu hv
      rw [hG1, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨h, fun e => ?_⟩
      rcases Sym2.eq_iff.1 e with ⟨q1, _⟩ | ⟨_, q1⟩
      · exact hu q1
      · exact hv q1
    have p1 : (b :: r1).IsChain G1.Adj := by
      have h0 : (b :: r1).IsChain G.Adj := chain_mid [a] (b :: r1) (c :: d :: r2) (by rw [show [a] ++ (b :: r1) ++ (c :: d :: r2) = l by rw [el]; simp]; exact chain)
      have na : ∀ v ∈ b :: r1, v ≠ a := by
        intro v hv e
        rcases List.mem_cons.1 hv with h | h
        · exact ab (e.symm.trans h)
        · exact a1 (e ▸ h)
      exact h0.imp_of_mem_imp (fun u v hu hv h => keep u v h (na u hu) (na v hv))
    have r2ne : r2 ≠ [] := by
      intro e
      rw [e, List.length_nil] at r2len
      omega
    have p2 : (r2 ++ [a]).IsChain G1.Adj := by
      rw [List.isChain_append]
      refine ⟨?_, List.isChain_singleton _, ?_⟩
      · have h0 : r2.IsChain G.Adj := chain_mid (a :: b :: (r1 ++ [c, d])) r2 [] (by rw [show (a :: b :: (r1 ++ [c, d])) ++ r2 ++ [] = l by rw [el]; simp]; exact chain)
        exact h0.imp_of_mem_imp (fun u v hu hv h => keep u v h (fun e => a2 (e ▸ hu)) (fun e => a2 (e ▸ hv)))
      · intro u hu v hv
        have hv' : a = v := by simpa using hv
        subst hv'
        rw [List.getLast?_eq_some_getLast r2ne, Option.mem_some_iff] at hu
        subst hu
        have hm := List.getLast_mem r2ne
        have eL : r2.getLast r2ne = l[l.length - 1]'(by omega) := by
          have : l.getLast (by rw [el]; simp) = r2.getLast r2ne := by
            have e : l = (a :: b :: (r1 ++ [c, d])) ++ r2 := by rw [el]; simp
            rw [List.getLast_congr _ (by simp [r2ne]) e, List.getLast_append_of_right_ne_nil _ _ r2ne]
          rw [← this, List.getLast_eq_getElem]
        rw [hG1, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨eL ▸ last, fun e => ?_⟩
        rcases Sym2.eq_iff.1 e with ⟨q1, _⟩ | ⟨q1, _⟩
        · exact a2 (q1 ▸ hm)
        · exact b2 (q1 ▸ hm)
    have e : (univ.erase c).erase d = Y2 ∪ (b :: r1).toFinset ∪ (r2 ++ [a]).toFinset := by
      ext v
      simp only [mem_erase, mem_univ, and_true, mem_union, List.mem_toFinset, mY, ml, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases ha : v = a
        · exact Or.inr (Or.inr ha)
        by_cases hb : v = b
        · exact Or.inl (Or.inr (Or.inl hb))
        by_cases h3 : v ∈ r1
        · exact Or.inl (Or.inr (Or.inr h3))
        by_cases h4 : v ∈ r2
        · exact Or.inr (Or.inl h4)
        exact Or.inl (Or.inl (by simp [ha, hb, h3, h4, h1, h2]))
      · rintro ((h | h | h) | h | h)
        · exact ⟨fun q => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl q))))),
            fun q => h (Or.inr (Or.inr (Or.inr (Or.inl q))))⟩
        · exact ⟨fun q => bd (h.symm.trans q), fun q => bc (h.symm.trans q)⟩
        · exact ⟨fun q => d1 (q ▸ h), fun q => c1 (q ▸ h)⟩
        · exact ⟨fun q => d2 (q ▸ h), fun q => c2 (q ▸ h)⟩
        · exact ⟨fun q => ad (h.symm.trans q), fun q => ac (h.symm.trans q)⟩
    rw [cg, e]
    have q1 := m_path' G1 hx Y2 (b :: r1) (by simp only [List.length_cons]; omega)
      (List.nodup_cons.2 ⟨b1, n1⟩) p1 (fun v hv h => (mY v).1 h (by
        rcases List.mem_cons.1 hv with q | q
        · exact q ▸ bl
        · exact r1l v q))
    refine q1.trans (m_path' G1 hx _ (r2 ++ [a]) ?_ ?_ p2 (fun v hv h => ?_))
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · exact (List.perm_append_singleton a r2).nodup_iff.2 (List.nodup_cons.2 ⟨a2, n2⟩)
    · rcases mem_union.1 h with h | h
      · refine (mY v).1 h ?_
        rcases List.mem_append.1 hv with q | q
        · exact r2l v q
        · rw [List.mem_singleton.1 q]; exact al
      · rw [List.mem_toFinset, List.mem_cons] at h
        rcases List.mem_append.1 hv with q | q
        · rcases h with h | h
          · exact b2 (h ▸ q)
          · exact d12 v h q
        · have q' := List.mem_singleton.1 q
          rcases h with h | h
          · exact ab (q'.symm.trans h)
          · exact a1 (q' ▸ h)
  unfold ym
  rw [← hY1, ← hY2]
  linarith
end
end Tri.TriCon

end

section

namespace Tri.TriCon
open Bic Finset Equiv Bic.Core
section
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
theorem k9_bound (a b c d p : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (φ : k9 a b c d p ↪g G) (hP : Peel G (rng φ) univ) (l : ℕ)
    (hl : l ∈ [a + b, c + d, a + c + p, a + d + p, b + c + p, b + d + p]) (x : ℝ) (hx : 0 < x) :
    |(W G univ x).re| ≤ conA l [a + b, c + d, a + c + p, a + d + p, b + c + p, b + d + p] [] (Fintype.card V) x ∧
      |(W G univ x).im| ≤ conB [a + b, c + d, a + c + p, a + d + p, b + c + p, b + d + p] [] (Fintype.card V) x := by
  set k : Fin 5 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1] with hk
  set s : Fin 5 → Fin 3 := ![0,0,0,0,1] with hs
  set t : Fin 5 → Fin 3 := ![1,1,2,2,2] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have hS : Simp k s t := by
    refine ⟨by rw [hs, ht]; decide, fun i j ki kj e => ?_⟩
    have nz : ∀ i, k i = 0 → i ≠ 1 ∧ i ≠ 3 := by
      intro i hi
      constructor <;> rintro rfl
      · rw [k1] at hi; omega
      · rw [k3] at hi; omega
    have key : ∀ i j : Fin 5, i ≠ 1 ∧ i ≠ 3 → j ≠ 1 ∧ j ≠ 3 →
        (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j := by
      rw [hs, ht]; decide
    exact key i j (nz i ki) (nz j kj) e
  have v2 : ∀ i j : Fin 5, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v3 : ∀ i j m : Fin 5, i ∉ ({j, m} : Finset (Fin 5)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have C1 : Cyc hS ![1,2,0,0,0] {0,1} (a + b) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v2 _ _ (by decide), k0, k1]; omega)
  have C2 : Cyc hS ![0,0,1,2,0] {2,3} (c + d) := mkCyc hS (by rw [hs, ht]; decide) 2 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v2 _ _ (by decide), k2, k3]; omega)
  have C3 : Cyc hS ![1,0,2,0,1] {0,2,4} (a + c + p) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k0, k2, k4]; omega)
  have C4 : Cyc hS ![1,0,0,2,1] {0,3,4} (a + d + p) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k0, k3, k4]; omega)
  have C5 : Cyc hS ![0,1,2,0,1] {1,2,4} (b + c + p) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k1, k2, k4]; omega)
  have C6 : Cyc hS ![0,1,0,2,1] {1,3,4} (b + d + p) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k1, k3, k4]; omega)
  have D1 : Cyc hS ![2,1,0,0,0] {0,1} (a + b) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v2 _ _ (by decide), k0, k1]; omega)
  have D2 : Cyc hS ![0,0,2,1,0] {2,3} (c + d) := mkCyc hS (by rw [hs, ht]; decide) 2 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v2 _ _ (by decide), k2, k3]; omega)
  have D3 : Cyc hS ![2,0,1,0,2] {0,2,4} (a + c + p) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k0, k2, k4]; omega)
  have D4 : Cyc hS ![2,0,0,1,2] {0,3,4} (a + d + p) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k0, k3, k4]; omega)
  have D5 : Cyc hS ![0,2,1,0,2] {1,2,4} (b + c + p) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k1, k2, k4]; omega)
  have D6 : Cyc hS ![0,2,0,1,2] {1,3,4} (b + d + p) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 3
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k1, k3, k4]; omega)
  have F1 := C1.forest φ hP hx (by rw [hs, ht]; decide)
  have F2 := C2.forest φ hP hx (by rw [hs, ht]; decide)
  have F3 := C3.forest φ hP hx (by rw [hs, ht]; decide)
  have F4 := C4.forest φ hP hx (by rw [hs, ht]; decide)
  have F5 := C5.forest φ hP hx (by rw [hs, ht]; decide)
  have F6 := C6.forest φ hP hx (by rw [hs, ht]; decide)
  set P : List (ℕ × ℝ) := [(a + b, ym φ x {0,1}), (c + d, ym φ x {2,3}), (a + c + p, ym φ x {0,2,4}),
    (a + d + p, ym φ x {0,3,4}), (b + c + p, ym φ x {1,2,4}), (b + d + p, ym φ x {1,3,4})] with hPl
  have hW : W G univ x = (m G x univ : ℂ) + (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum := by
    rw [sachs_core hS φ hP x]
    have list : univ.filter (Valid s t) = ({![0,0,0,0,0], ![1,2,0,0,0], ![2,1,0,0,0], ![0,0,1,2,0], ![0,0,2,1,0],
        ![1,0,2,0,1], ![2,0,1,0,2], ![1,0,0,2,1], ![2,0,0,1,2], ![0,1,2,0,1], ![0,2,1,0,2], ![0,1,0,2,1],
        ![0,2,0,1,2]} : Finset (Fin 5 → Fin 3)) := by
      rw [hs, ht]; decide
    have z : Valid s t ![0,0,0,0,0] := by rw [hs, ht]; decide
    have zu : used (![0,0,0,0,0] : Fin 5 → Fin 3) = ∅ := by decide
    rw [show (∑ f ∈ univ.filter (Valid s t), wt hS f * (m G x (univ \ (vset k s t (used f)).map φ.toEmbedding) : ℂ)) =
      ∑ f ∈ univ.filter (Valid s t), wt hS f * (ym φ x (used f) : ℂ) from rfl, list]
    iterate 12 rw [sum_insert (by decide)]
    rw [sum_singleton, wt_zero hS _ (by decide) z, zu]
    rw [C1.wt_eq, C2.wt_eq, C3.wt_eq, C4.wt_eq, C5.wt_eq, C6.wt_eq, D1.wt_eq, D2.wt_eq, D3.wt_eq, D4.wt_eq,
      D5.wt_eq, D6.wt_eq, C1.used_eq, C2.used_eq, C3.used_eq, C4.used_eq, C5.used_eq, C6.used_eq, D1.used_eq,
      D2.used_eq, D3.used_eq, D4.used_eq, D5.used_eq, D6.used_eq]
    have e0 : ym φ x (∅ : Finset (Fin 5)) = m G x univ := by
      rw [ym, vmap, vset_empty, map_empty, sdiff_empty]
    rw [e0, hPl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have n4 : 4 ≤ Fintype.card V := by
    have := C6.le φ
    omega
  refine finish _ l x hx n4 _ _ (m_nn G hx _) P _ (by rw [hPl]; rfl) hW ?_ ?_ ?_
  · intro e he
    have one : ∀ (g : Fin 5 → Fin 3) (D : Finset (Fin 5)) (L : ℕ), Cyc hS g D L → 3 ≤ L →
        ym φ x D ≤ S x (Fintype.card V + 2 - L) → 0 ≤ ym φ x D ∧ ym φ x D ≤ S x (Fintype.card V + 2 - L) ∧
          (L % 2 = 0 → 4 ≤ L ∧ L ≤ Fintype.card V ∧ 2 * ym φ x D ≤ m G x univ) := fun g D L c h3 f =>
      ⟨ym_nn φ hx D, f, fun ev => ⟨by omega, c.le φ, c.cancel φ hx ev⟩⟩
    simp only [hPl, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one _ _ _ C1 (by omega) F1
    · exact one _ _ _ C2 (by omega) F2
    · exact one _ _ _ C3 (by omega) F3
    · exact one _ _ _ C4 (by omega) F4
    · exact one _ _ _ C5 (by omega) F5
    · exact one _ _ _ C6 (by omega) F6
  · have top : ∀ (j j' : Fin 5), j ≠ j' → ∀ (C : Finset (Fin 5)) (i0 : Fin 5), i0 ∈ C → (vmap φ C).card = l →
        (∀ L ∈ ((univ.erase j).erase j').powerset, MinD s t L → L = ∅ ∨ L = C) →
        (∀ L ∈ ((free s t {0}).erase j).powerset, MinD s t L → L = ∅) → s j = 0 → s j' = 0 →
        m G x univ ≤ S x (Fintype.card V + 2) + S x l * S x (Fintype.card V + 2 - l) + 2 * S x (Fintype.card V)
          + S x 4 * S x (Fintype.card V - 4) := by
      intro j j' hj C i0 hi0 hc q1 q2 sj sj'
      refine m_top hS φ hP hx j j' hj 0 0 (Nat.zero_le _) (Nat.zero_le _) {0} {0} ?_ ?_ C i0 hi0 l hc q1 q2
        (Or.inl (by rw [hs, ht]; decide)) n4
      · intro z hz
        rw [mem_singleton.1 hz]
        exact Or.inl (by rw [node_zero, sj])
      · intro z hz
        rw [mem_singleton.1 hz]
        exact Or.inl (by rw [node_zero, sj'])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h | h | h | h
    · exact top 2 3 (by decide) {0,1} 0 (by decide) (by rw [h]; exact C1.card φ) (by rw [hs, ht]; decide)
        (by rw [hs, ht]; decide) rfl rfl
    · exact top 0 1 (by decide) {2,3} 2 (by decide) (by rw [h]; exact C2.card φ) (by rw [hs, ht]; decide)
        (by rw [hs, ht]; decide) rfl rfl
    · exact top 1 3 (by decide) {0,2,4} 0 (by decide) (by rw [h]; exact C3.card φ) (by rw [hs, ht]; decide)
        (by rw [hs, ht]; decide) rfl rfl
    · exact top 1 2 (by decide) {0,3,4} 0 (by decide) (by rw [h]; exact C4.card φ) (by rw [hs, ht]; decide)
        (by rw [hs, ht]; decide) rfl rfl
    · exact top 0 3 (by decide) {1,2,4} 1 (by decide) (by rw [h]; exact C5.card φ) (by rw [hs, ht]; decide)
        (by rw [hs, ht]; decide) rfl rfl
    · exact top 0 2 (by decide) {1,3,4} 1 (by decide) (by rw [h]; exact C6.card φ) (by rw [hs, ht]; decide)
        (by rw [hs, ht]; decide) rfl rfl
  · constructor
    · intro hb
      simp only [hPl, List.forall_mem_cons] at hb
      obtain ⟨e1, e2, e3, -⟩ := hb
      refine model_bip hS φ hP hx ![0, a, c] (fun i => ?_)
      fin_cases i
      · change (0 + (a - 1) + 1) % 2 = a % 2
        omega
      · change (0 + (b - 1) + 1) % 2 = a % 2
        omega
      · change (0 + (c - 1) + 1) % 2 = c % 2
        omega
      · change (0 + (d - 1) + 1) % 2 = c % 2
        omega
      · change (a + (p - 1) + 1) % 2 = c % 2
        omega
    · intro hb
      simp only [hPl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
      simp only [hPl, List.countP_cons, List.countP_nil]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb' | hb' <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
        rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
        simp [Nat.add_mod, ha, hb', hc, hd, hp] at hb ⊢
theorem k14_hS (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Simp (![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] : Fin 6 → ℕ) (![0,0,0,1,1,2] : Fin 6 → Fin 4)
      ![1,2,3,2,3,3] := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  refine ⟨by rw [hs, ht]; decide, fun i j _ _ e => ?_⟩
  have key : ∀ i j : Fin 6, (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j := by
    rw [hs, ht]; decide
  exact key i j e
set_option maxHeartbeats 1600000 in
theorem k14_C1 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![1,2,0,1,0,0] {0,1,3} (l0 + l1 + l3) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C1 : Cyc hS ![1,2,0,1,0,0] {0,1,3} (l0 + l1 + l3) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k0, k1, k3]; omega)
  exact C1
set_option maxHeartbeats 1600000 in
theorem k14_C2 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![1,0,2,0,1,0] {0,2,4} (l0 + l2 + l4) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C2 : Cyc hS ![1,0,2,0,1,0] {0,2,4} (l0 + l2 + l4) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k0, k2, k4]; omega)
  exact C2
set_option maxHeartbeats 1600000 in
theorem k14_C3 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![0,1,2,0,0,1] {1,2,5} (l1 + l2 + l5) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C3 : Cyc hS ![0,1,2,0,0,1] {1,2,5} (l1 + l2 + l5) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k1, k2, k5]; omega)
  exact C3
set_option maxHeartbeats 1600000 in
theorem k14_C4 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![0,0,0,1,2,1] {3,4,5} (l3 + l4 + l5) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C4 : Cyc hS ![0,0,0,1,2,1] {3,4,5} (l3 + l4 + l5) := mkCyc hS (by rw [hs, ht]; decide) 3 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k3, k4, k5]; omega)
  exact C4
set_option maxHeartbeats 1600000 in
theorem k14_C5 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![1,0,2,1,0,1] {0,2,3,5} (l0 + l3 + l5 + l2) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C5 : Cyc hS ![1,0,2,1,0,1] {0,2,3,5} (l0 + l3 + l5 + l2) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k0, k2, k3, k5]; omega)
  exact C5
set_option maxHeartbeats 1600000 in
theorem k14_C6 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![1,2,0,0,1,2] {0,1,4,5} (l0 + l4 + l5 + l1) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C6 : Cyc hS ![1,2,0,0,1,2] {0,1,4,5} (l0 + l4 + l5 + l1) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k0, k1, k4, k5]; omega)
  exact C6
set_option maxHeartbeats 1600000 in
theorem k14_C7 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![0,1,2,2,1,0] {1,2,3,4} (l1 + l3 + l4 + l2) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C7 : Cyc hS ![0,1,2,2,1,0] {1,2,3,4} (l1 + l3 + l4 + l2) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k1, k2, k3, k4]; omega)
  exact C7
set_option maxHeartbeats 1600000 in
theorem k14_D1 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![2,1,0,2,0,0] {0,1,3} (l0 + l1 + l3) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D1 : Cyc hS ![2,1,0,2,0,0] {0,1,3} (l0 + l1 + l3) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k0, k1, k3]; omega)
  exact D1
set_option maxHeartbeats 1600000 in
theorem k14_D2 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![2,0,1,0,2,0] {0,2,4} (l0 + l2 + l4) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D2 : Cyc hS ![2,0,1,0,2,0] {0,2,4} (l0 + l2 + l4) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k0, k2, k4]; omega)
  exact D2
set_option maxHeartbeats 1600000 in
theorem k14_D3 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![0,2,1,0,0,2] {1,2,5} (l1 + l2 + l5) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D3 : Cyc hS ![0,2,1,0,0,2] {1,2,5} (l1 + l2 + l5) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k1, k2, k5]; omega)
  exact D3
set_option maxHeartbeats 1600000 in
theorem k14_D4 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![0,0,0,2,1,2] {3,4,5} (l3 + l4 + l5) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D4 : Cyc hS ![0,0,0,2,1,2] {3,4,5} (l3 + l4 + l5) := mkCyc hS (by rw [hs, ht]; decide) 3 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v3 _ _ _ (by decide) (by decide), k3, k4, k5]; omega)
  exact D4
set_option maxHeartbeats 1600000 in
theorem k14_D5 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![2,0,1,2,0,2] {0,2,3,5} (l0 + l3 + l5 + l2) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D5 : Cyc hS ![2,0,1,2,0,2] {0,2,3,5} (l0 + l3 + l5 + l2) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k0, k2, k3, k5]; omega)
  exact D5
set_option maxHeartbeats 1600000 in
theorem k14_D6 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![2,1,0,0,2,1] {0,1,4,5} (l0 + l4 + l5 + l1) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D6 : Cyc hS ![2,1,0,0,2,1] {0,1,4,5} (l0 + l4 + l5 + l1) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k0, k1, k4, k5]; omega)
  exact D6
set_option maxHeartbeats 1600000 in
theorem k14_D7 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) :
    Cyc (k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5) ![0,2,1,1,2,0] {1,2,3,4} (l1 + l3 + l4 + l2) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have v3 : ∀ i j m : Fin 6, i ∉ ({j, m} : Finset (Fin 6)) → j ≠ m →
      vsize k {i, j, m} = k i + 1 + (k j + 1 + (k m + 1)) := fun i j m hi hj => by
    rw [vsize, sum_insert hi, sum_pair hj]
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D7 : Cyc hS ![0,2,1,1,2,0] {1,2,3,4} (l1 + l3 + l4 + l2) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k1, k2, k3, k4]; omega)
  exact D7
set_option maxHeartbeats 1600000 in
theorem k14_H0 (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5)
    (φ : k14 l0 l1 l2 l3 l4 l5 ↪g G) (hP : Peel G (rng φ) univ) (x : ℝ) (hx : 0 < x)
    (l : ℕ) (hl : l ∈ [l0 + l1 + l3, l0 + l2 + l4, l1 + l2 + l5, l3 + l4 + l5, l0 + l3 + l5 + l2, l0 + l4 + l5 + l1,
      l1 + l3 + l4 + l2])
    (hmin : ∀ e ∈ [l0 + l1 + l3, l0 + l2 + l4, l1 + l2 + l5, l3 + l4 + l5, l0 + l3 + l5 + l2, l0 + l4 + l5 + l1,
      l1 + l3 + l4 + l2], l ≤ e) :
    m G x univ ≤ S x (Fintype.card V + 2) + S x l * S x (Fintype.card V + 2 - l) + 2 * S x (Fintype.card V)
      + S x 4 * S x (Fintype.card V - 4) := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C1 : Cyc hS ![1,2,0,1,0,0] {0,1,3} (l0 + l1 + l3) := k14_C1 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C2 : Cyc hS ![1,0,2,0,1,0] {0,2,4} (l0 + l2 + l4) := k14_C2 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C3 : Cyc hS ![0,1,2,0,0,1] {1,2,5} (l1 + l2 + l5) := k14_C3 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C4 : Cyc hS ![0,0,0,1,2,1] {3,4,5} (l3 + l4 + l5) := k14_C4 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C5 : Cyc hS ![1,0,2,1,0,1] {0,2,3,5} (l0 + l3 + l5 + l2) := k14_C5 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C6 : Cyc hS ![1,2,0,0,1,2] {0,1,4,5} (l0 + l4 + l5 + l1) := k14_C6 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C7 : Cyc hS ![0,1,2,2,1,0] {1,2,3,4} (l1 + l3 + l4 + l2) := k14_C7 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have big : 4 + (k 0 + k 1 + k 2 + k 3 + k 4 + k 5) ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective φ φ.injective
    simp only [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_six, Fintype.card_fin] at this
    exact this
  have n4 : 4 ≤ Fintype.card V := by omega
  have zs : ∀ (j : Fin 6) (p : ℕ) (z : Fin 4), (p = 0 ∧ z = s j) ∨ (p = k j ∧ z = t j) →
      ∀ y ∈ ({z} : Finset (Fin 4)), (.inl y : Fin 4 ⊕ Σ i, Fin (k i)) = node k s t j p ∨
        .inl y = node k s t j (p + 1) := by
    rintro j p z h y hy
    rw [mem_singleton.1 hy]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by rw [node_zero])
    · exact Or.inr (by rw [node_last])
  have ple : ∀ (j : Fin 6) (p : ℕ) (z : Fin 4), (p = 0 ∧ z = s j) ∨ (p = k j ∧ z = t j) → p ≤ k j := by
    rintro j p z (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact Nat.zero_le _
    · exact le_rfl
  have short : ∀ (j j' : Fin 6), j ≠ j' → k j = 0 → ∀ (p' : ℕ) (z' : Fin 4),
      (p' = 0 ∧ z' = s j') ∨ (p' = k j' ∧ z' = t j') → ∀ (C : Finset (Fin 6)) (i0 : Fin 6), i0 ∈ C →
      (vmap φ C).card = l → (∀ L ∈ ((univ.erase j).erase j').powerset, MinD s t L → L = ∅ ∨ L = C) →
      (∀ L ∈ ((free s t {z'}).erase j).powerset, MinD s t L → L = ∅) →
      (∀ L ∈ (free s t {s j, t j}).powerset, MinD s t L → L = ∅) →
      m G x univ ≤ S x (Fintype.card V + 2) + S x l * S x (Fintype.card V + 2 - l) + 2 * S x (Fintype.card V)
        + S x 4 * S x (Fintype.card V - 4) := by
    intro j j' hj kj p' z' hz C i0 hi0 hc q1 q2 q3
    refine m_top hS φ hP hx j j' hj 0 p' (Nat.zero_le _) (ple j' p' z' hz) {s j, t j} {z'} ?_ (zs j' p' z' hz)
      C i0 hi0 l hc q1 q2 (Or.inl q3) n4
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact Or.inl (by rw [node_zero])
    · rw [mem_singleton.1 hy]
      refine Or.inr ?_
      rw [show (0 : ℕ) + 1 = k j + 1 by omega, node_last]
  have long : ∀ (j j' : Fin 6), j ≠ j' → ∀ (p p' : ℕ) (z z' : Fin 4),
      (p = 0 ∧ z = s j) ∨ (p = k j ∧ z = t j) → (p' = 0 ∧ z' = s j') ∨ (p' = k j' ∧ z' = t j') →
      ∀ (C : Finset (Fin 6)) (i0 : Fin 6), i0 ∈ C → (vmap φ C).card = l →
      (∀ L ∈ ((univ.erase j).erase j').powerset, MinD s t L → L = ∅ ∨ L = C) →
      (∀ L ∈ ((free s t {z'}).erase j).powerset, MinD s t L → L = ∅) →
      ∀ (D : Finset (Fin 6)) (d : ℕ) (i1 : Fin 6), i1 ∈ D → (vmap φ D).card = d → 3 ≤ d →
      d + 3 ≤ Fintype.card V → (∀ L ∈ (free s t {z}).powerset, MinD s t L → L = ∅ ∨ L = D) →
      m G x univ ≤ S x (Fintype.card V + 2) + S x l * S x (Fintype.card V + 2 - l) + 2 * S x (Fintype.card V)
        + S x 4 * S x (Fintype.card V - 4) := by
    intro j j' hj p p' z z' hz hz' C i0 hi0 hc q1 q2 D d i1 hi1 hd d3 dn q3
    exact m_top hS φ hP hx j j' hj p p' (ple j p z hz) (ple j' p' z' hz') {z} {z'} (zs j p z hz)
      (zs j' p' z' hz') C i0 hi0 l hc q1 q2 (Or.inr ⟨D, d, i1, hi1, hd, d3, dn, q3⟩) n4
  have l3' : 3 ≤ l := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    omega
  by_cases t1 : l = l3 + l4 + l5
  · have hc : (vmap φ {3,4,5}).card = l := by rw [t1]; exact C4.card φ
    by_cases a0 : k 0 = 0
    · exact short 0 1 (by decide) a0 (k 1) (t 1) (Or.inr ⟨rfl, rfl⟩) {3,4,5} 3 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    by_cases a1 : k 1 = 0
    · exact short 1 2 (by decide) a1 (k 2) (t 2) (Or.inr ⟨rfl, rfl⟩) {3,4,5} 3 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    by_cases a2 : k 2 = 0
    · exact short 2 0 (by decide) a2 (k 0) (t 0) (Or.inr ⟨rfl, rfl⟩) {3,4,5} 3 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    exact long 0 1 (by decide) 0 (k 1) (s 0) (t 1) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) {3,4,5} 3 (by decide) hc
      (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {3,4,5} l 3 (by decide) hc l3' (by omega)
      (by rw [hs, ht]; decide)
  by_cases t2 : l = l1 + l2 + l5
  · have hc : (vmap φ {1,2,5}).card = l := by rw [t2]; exact C3.card φ
    by_cases a0 : k 0 = 0
    · exact short 0 3 (by decide) a0 (k 3) (t 3) (Or.inr ⟨rfl, rfl⟩) {1,2,5} 1 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    by_cases a1 : k 3 = 0
    · exact short 3 4 (by decide) a1 (k 4) (t 4) (Or.inr ⟨rfl, rfl⟩) {1,2,5} 1 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    by_cases a2 : k 4 = 0
    · exact short 4 0 (by decide) a2 0 (s 0) (Or.inl ⟨rfl, rfl⟩) {1,2,5} 1 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    exact long 0 3 (by decide) (k 0) (k 3) (t 0) (t 3) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) {1,2,5} 1
      (by decide) hc (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {1,2,5} l 1 (by decide) hc l3'
      (by omega) (by rw [hs, ht]; decide)
  by_cases t3 : l = l0 + l2 + l4
  · have hc : (vmap φ {0,2,4}).card = l := by rw [t3]; exact C2.card φ
    by_cases a0 : k 1 = 0
    · exact short 1 3 (by decide) a0 0 (s 3) (Or.inl ⟨rfl, rfl⟩) {0,2,4} 0 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    by_cases a1 : k 3 = 0
    · exact short 3 5 (by decide) a1 (k 5) (t 5) (Or.inr ⟨rfl, rfl⟩) {0,2,4} 0 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    by_cases a2 : k 5 = 0
    · exact short 5 1 (by decide) a2 0 (s 1) (Or.inl ⟨rfl, rfl⟩) {0,2,4} 0 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    exact long 1 3 (by decide) (k 1) 0 (t 1) (s 3) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) {0,2,4} 0
      (by decide) hc (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {0,2,4} l 0 (by decide) hc l3'
      (by omega) (by rw [hs, ht]; decide)
  by_cases t4 : l = l0 + l1 + l3
  · have hc : (vmap φ {0,1,3}).card = l := by rw [t4]; exact C1.card φ
    by_cases a0 : k 2 = 0
    · exact short 2 4 (by decide) a0 0 (s 4) (Or.inl ⟨rfl, rfl⟩) {0,1,3} 0 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    by_cases a1 : k 4 = 0
    · exact short 4 5 (by decide) a1 0 (s 5) (Or.inl ⟨rfl, rfl⟩) {0,1,3} 0 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    by_cases a2 : k 5 = 0
    · exact short 5 2 (by decide) a2 0 (s 2) (Or.inl ⟨rfl, rfl⟩) {0,1,3} 0 (by decide) hc
        (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide)
    exact long 2 4 (by decide) (k 2) 0 (t 2) (s 4) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) {0,1,3} 0
      (by decide) hc (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {0,1,3} l 0 (by decide) hc l3'
      (by omega) (by rw [hs, ht]; decide)
  have m1 := hmin (l0 + l1 + l3) (by simp)
  have m2 := hmin (l0 + l2 + l4) (by simp)
  have m3 := hmin (l1 + l2 + l5) (by simp)
  have m4 := hmin (l3 + l4 + l5) (by simp)
  have d4 : (vmap φ {3,4,5}).card = l3 + l4 + l5 := C4.card φ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h
  · exact absurd h t4
  · exact absurd h t3
  · exact absurd h t2
  · exact absurd h t1
  · exact long 1 4 (by decide) 0 0 (s 1) (s 4) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) {0,2,3,5} 0 (by decide)
      (by rw [h]; exact C5.card φ) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {3,4,5} _ 3 (by decide) d4
      (by omega) (by omega) (by rw [hs, ht]; decide)
  · exact long 2 3 (by decide) 0 0 (s 2) (s 3) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) {0,1,4,5} 0 (by decide)
      (by rw [h]; exact C6.card φ) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {3,4,5} _ 3 (by decide) d4
      (by omega) (by omega) (by rw [hs, ht]; decide)
  · exact long 0 5 (by decide) 0 0 (s 0) (s 5) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) {1,2,3,4} 1 (by decide)
      (by rw [h]; exact C7.card φ) (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {3,4,5} _ 3 (by decide) d4
      (by omega) (by omega) (by rw [hs, ht]; decide)
set_option maxHeartbeats 1600000 in
theorem k14_count (l0 l1 l2 l3 l4 l5 : ℕ) (u1 u2 u3 u4 u5 u6 u7 : ℝ) :
    (¬ ∀ c ∈ ([(l0 + l1 + l3, u1), (l0 + l2 + l4, u2),
    (l1 + l2 + l5, u3), (l3 + l4 + l5, u4), (l0 + l3 + l5 + l2, u5),
    (l0 + l4 + l5 + l1, u6), (l1 + l3 + l4 + l2, u7)] : List (ℕ × ℝ)), c.1 % 2 = 0) →
      (([(l0 + l1 + l3, u1), (l0 + l2 + l4, u2),
    (l1 + l2 + l5, u3), (l3 + l4 + l5, u4), (l0 + l3 + l5 + l2, u5),
    (l0 + l4 + l5 + l1, u6), (l1 + l3 + l4 + l2, u7)] : List (ℕ × ℝ)).countP fun c => c.1 % 2 = 0) ≤ 3 := by
  set P : List (ℕ × ℝ) := [(l0 + l1 + l3, u1), (l0 + l2 + l4, u2),
    (l1 + l2 + l5, u3), (l3 + l4 + l5, u4), (l0 + l3 + l5 + l2, u5),
    (l0 + l4 + l5 + l1, u6), (l1 + l3 + l4 + l2, u7)] with hPl
  intro hb
  simp only [hPl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
  simp only [hPl, List.countP_cons, List.countP_nil]
  rcases Nat.mod_two_eq_zero_or_one l0 with a0 | a0 <;> rcases Nat.mod_two_eq_zero_or_one l1 with a1 | a1 <;>
    rcases Nat.mod_two_eq_zero_or_one l2 with a2 | a2 <;> rcases Nat.mod_two_eq_zero_or_one l3 with a3 | a3 <;>
    rcases Nat.mod_two_eq_zero_or_one l4 with a4 | a4 <;> rcases Nat.mod_two_eq_zero_or_one l5 with a5 | a5 <;>
    simp [Nat.add_mod, a0, a1, a2, a3, a4, a5] at hb ⊢
theorem k14_list :
    univ.filter (Valid (![0,0,0,1,1,2] : Fin 6 → Fin 4) ![1,2,3,2,3,3]) = ({![0,0,0,0,0,0], ![1,2,0,1,0,0], ![2,1,0,2,0,0], ![1,0,2,0,1,0],
      ![2,0,1,0,2,0], ![0,1,2,0,0,1], ![0,2,1,0,0,2], ![0,0,0,1,2,1], ![0,0,0,2,1,2], ![1,0,2,1,0,1],
      ![2,0,1,2,0,2], ![1,2,0,0,1,2], ![2,1,0,0,2,1], ![0,1,2,2,1,0], ![0,2,1,1,2,0]} : Finset (Fin 6 → Fin 3)) := by
  decide
set_option maxHeartbeats 1600000 in
theorem k14_hW (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5)
    (φ : k14 l0 l1 l2 l3 l4 l5 ↪g G) (hP : Peel G (rng φ) univ) (x : ℝ) (hx : 0 < x) :
    W G univ x = (m G x univ : ℂ) + (([(l0 + l1 + l3, ym φ x {0,1,3}), (l0 + l2 + l4, ym φ x {0,2,4}),
    (l1 + l2 + l5, ym φ x {1,2,5}), (l3 + l4 + l5, ym φ x {3,4,5}), (l0 + l3 + l5 + l2, ym φ x {0,2,3,5}),
    (l0 + l4 + l5 + l1, ym φ x {0,1,4,5}), (l1 + l3 + l4 + l2, ym φ x {1,2,3,4})] : List (ℕ × ℝ)).map fun c => 2 * om c.1 * (c.2 : ℂ)).sum := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C1 : Cyc hS ![1,2,0,1,0,0] {0,1,3} (l0 + l1 + l3) := k14_C1 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C2 : Cyc hS ![1,0,2,0,1,0] {0,2,4} (l0 + l2 + l4) := k14_C2 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C3 : Cyc hS ![0,1,2,0,0,1] {1,2,5} (l1 + l2 + l5) := k14_C3 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C4 : Cyc hS ![0,0,0,1,2,1] {3,4,5} (l3 + l4 + l5) := k14_C4 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C5 : Cyc hS ![1,0,2,1,0,1] {0,2,3,5} (l0 + l3 + l5 + l2) := k14_C5 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C6 : Cyc hS ![1,2,0,0,1,2] {0,1,4,5} (l0 + l4 + l5 + l1) := k14_C6 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C7 : Cyc hS ![0,1,2,2,1,0] {1,2,3,4} (l1 + l3 + l4 + l2) := k14_C7 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D1 : Cyc hS ![2,1,0,2,0,0] {0,1,3} (l0 + l1 + l3) := k14_D1 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D2 : Cyc hS ![2,0,1,0,2,0] {0,2,4} (l0 + l2 + l4) := k14_D2 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D3 : Cyc hS ![0,2,1,0,0,2] {1,2,5} (l1 + l2 + l5) := k14_D3 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D4 : Cyc hS ![0,0,0,2,1,2] {3,4,5} (l3 + l4 + l5) := k14_D4 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D5 : Cyc hS ![2,0,1,2,0,2] {0,2,3,5} (l0 + l3 + l5 + l2) := k14_D5 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D6 : Cyc hS ![2,1,0,0,2,1] {0,1,4,5} (l0 + l4 + l5 + l1) := k14_D6 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D7 : Cyc hS ![0,2,1,1,2,0] {1,2,3,4} (l1 + l3 + l4 + l2) := k14_D7 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  set P : List (ℕ × ℝ) := [(l0 + l1 + l3, ym φ x {0,1,3}), (l0 + l2 + l4, ym φ x {0,2,4}),
    (l1 + l2 + l5, ym φ x {1,2,5}), (l3 + l4 + l5, ym φ x {3,4,5}), (l0 + l3 + l5 + l2, ym φ x {0,2,3,5}),
    (l0 + l4 + l5 + l1, ym φ x {0,1,4,5}), (l1 + l3 + l4 + l2, ym φ x {1,2,3,4})] with hPl
  show W G univ x = (m G x univ : ℂ) + (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum
  rw [sachs_core hS φ hP x]
  have list : univ.filter (Valid s t) = ({![0,0,0,0,0,0], ![1,2,0,1,0,0], ![2,1,0,2,0,0], ![1,0,2,0,1,0],
      ![2,0,1,0,2,0], ![0,1,2,0,0,1], ![0,2,1,0,0,2], ![0,0,0,1,2,1], ![0,0,0,2,1,2], ![1,0,2,1,0,1],
      ![2,0,1,2,0,2], ![1,2,0,0,1,2], ![2,1,0,0,2,1], ![0,1,2,2,1,0], ![0,2,1,1,2,0]} : Finset (Fin 6 → Fin 3)) := k14_list
  have z : Valid s t ![0,0,0,0,0,0] := by rw [hs, ht]; decide
  have zu : used (![0,0,0,0,0,0] : Fin 6 → Fin 3) = ∅ := by decide
  rw [show (∑ f ∈ univ.filter (Valid s t), wt hS f * (m G x (univ \ (vset k s t (used f)).map φ.toEmbedding) : ℂ)) =
    ∑ f ∈ univ.filter (Valid s t), wt hS f * (ym φ x (used f) : ℂ) from rfl, list]
  iterate 14 rw [sum_insert (by decide)]
  rw [sum_singleton, wt_zero hS _ (by decide) z, zu]
  rw [C1.wt_eq, C2.wt_eq, C3.wt_eq, C4.wt_eq, C5.wt_eq, C6.wt_eq, C7.wt_eq, D1.wt_eq, D2.wt_eq, D3.wt_eq,
    D4.wt_eq, D5.wt_eq, D6.wt_eq, D7.wt_eq, C1.used_eq, C2.used_eq, C3.used_eq, C4.used_eq, C5.used_eq,
    C6.used_eq, C7.used_eq, D1.used_eq, D2.used_eq, D3.used_eq, D4.used_eq, D5.used_eq, D6.used_eq, D7.used_eq]
  have e0 : ym φ x (∅ : Finset (Fin 6)) = m G x univ := by
    rw [ym, vmap, vset_empty, map_empty, sdiff_empty]
  rw [e0, hPl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring
set_option maxHeartbeats 1600000 in
theorem k14_bound (l0 l1 l2 l3 l4 l5 : ℕ) (h0 : 1 ≤ l0) (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (h4 : 1 ≤ l4)
    (h5 : 1 ≤ l5) (φ : k14 l0 l1 l2 l3 l4 l5 ↪g G) (hP : Peel G (rng φ) univ) (l : ℕ)
    (hl : l ∈ [l0 + l1 + l3, l0 + l2 + l4, l1 + l2 + l5, l3 + l4 + l5, l0 + l3 + l5 + l2, l0 + l4 + l5 + l1,
      l1 + l3 + l4 + l2])
    (hmin : ∀ e ∈ [l0 + l1 + l3, l0 + l2 + l4, l1 + l2 + l5, l3 + l4 + l5, l0 + l3 + l5 + l2, l0 + l4 + l5 + l1,
      l1 + l3 + l4 + l2], l ≤ e) (x : ℝ) (hx : 0 < x) :
    |(W G univ x).re| ≤ conA l [l0 + l1 + l3, l0 + l2 + l4, l1 + l2 + l5, l3 + l4 + l5, l0 + l3 + l5 + l2,
        l0 + l4 + l5 + l1, l1 + l3 + l4 + l2] [] (Fintype.card V) x ∧
      |(W G univ x).im| ≤ conB [l0 + l1 + l3, l0 + l2 + l4, l1 + l2 + l5, l3 + l4 + l5, l0 + l3 + l5 + l2,
        l0 + l4 + l5 + l1, l1 + l3 + l4 + l2] [] (Fintype.card V) x := by
  set k : Fin 6 → ℕ := ![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,0,1,1,2] with hs
  set t : Fin 6 → Fin 4 := ![1,2,3,2,3,3] with ht
  have k0 : k 0 = l0 - 1 := rfl
  have k1 : k 1 = l1 - 1 := rfl
  have k2 : k 2 = l2 - 1 := rfl
  have k3 : k 3 = l3 - 1 := rfl
  have k4 : k 4 = l4 - 1 := rfl
  have k5 : k 5 = l5 - 1 := rfl
  have hS : Simp k s t := k14_hS l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C1 : Cyc hS ![1,2,0,1,0,0] {0,1,3} (l0 + l1 + l3) := k14_C1 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C2 : Cyc hS ![1,0,2,0,1,0] {0,2,4} (l0 + l2 + l4) := k14_C2 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C3 : Cyc hS ![0,1,2,0,0,1] {1,2,5} (l1 + l2 + l5) := k14_C3 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C4 : Cyc hS ![0,0,0,1,2,1] {3,4,5} (l3 + l4 + l5) := k14_C4 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C5 : Cyc hS ![1,0,2,1,0,1] {0,2,3,5} (l0 + l3 + l5 + l2) := k14_C5 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C6 : Cyc hS ![1,2,0,0,1,2] {0,1,4,5} (l0 + l4 + l5 + l1) := k14_C6 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have C7 : Cyc hS ![0,1,2,2,1,0] {1,2,3,4} (l1 + l3 + l4 + l2) := k14_C7 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D1 : Cyc hS ![2,1,0,2,0,0] {0,1,3} (l0 + l1 + l3) := k14_D1 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D2 : Cyc hS ![2,0,1,0,2,0] {0,2,4} (l0 + l2 + l4) := k14_D2 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D3 : Cyc hS ![0,2,1,0,0,2] {1,2,5} (l1 + l2 + l5) := k14_D3 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D4 : Cyc hS ![0,0,0,2,1,2] {3,4,5} (l3 + l4 + l5) := k14_D4 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D5 : Cyc hS ![2,0,1,2,0,2] {0,2,3,5} (l0 + l3 + l5 + l2) := k14_D5 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D6 : Cyc hS ![2,1,0,0,2,1] {0,1,4,5} (l0 + l4 + l5 + l1) := k14_D6 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have D7 : Cyc hS ![0,2,1,1,2,0] {1,2,3,4} (l1 + l3 + l4 + l2) := k14_D7 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  have F1 := C1.forest φ hP hx (by rw [hs, ht]; decide)
  have F2 := C2.forest φ hP hx (by rw [hs, ht]; decide)
  have F3 := C3.forest φ hP hx (by rw [hs, ht]; decide)
  have F4 := C4.forest φ hP hx (by rw [hs, ht]; decide)
  have F5 := C5.forest φ hP hx (by rw [hs, ht]; decide)
  have F6 := C6.forest φ hP hx (by rw [hs, ht]; decide)
  have F7 := C7.forest φ hP hx (by rw [hs, ht]; decide)
  set P : List (ℕ × ℝ) := [(l0 + l1 + l3, ym φ x {0,1,3}), (l0 + l2 + l4, ym φ x {0,2,4}),
    (l1 + l2 + l5, ym φ x {1,2,5}), (l3 + l4 + l5, ym φ x {3,4,5}), (l0 + l3 + l5 + l2, ym φ x {0,2,3,5}),
    (l0 + l4 + l5 + l1, ym φ x {0,1,4,5}), (l1 + l3 + l4 + l2, ym φ x {1,2,3,4})] with hPl
  have hW : W G univ x = (m G x univ : ℂ) + (P.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum := k14_hW l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 φ hP x hx
  have big : 4 + (k 0 + k 1 + k 2 + k 3 + k 4 + k 5) ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective φ φ.injective
    simp only [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_six, Fintype.card_fin] at this
    exact this
  have n4 : 4 ≤ Fintype.card V := by omega
  refine finish _ l x hx n4 _ _ (m_nn G hx _) P _ (by rw [hPl]; rfl) hW ?_ ?_ ?_
  · intro e he
    have one : ∀ (g : Fin 6 → Fin 3) (D : Finset (Fin 6)) (L : ℕ), Cyc hS g D L → 3 ≤ L →
        ym φ x D ≤ S x (Fintype.card V + 2 - L) → 0 ≤ ym φ x D ∧ ym φ x D ≤ S x (Fintype.card V + 2 - L) ∧
          (L % 2 = 0 → 4 ≤ L ∧ L ≤ Fintype.card V ∧ 2 * ym φ x D ≤ m G x univ) := fun g D L c h3 f =>
      ⟨ym_nn φ hx D, f, fun ev => ⟨by omega, c.le φ, c.cancel φ hx ev⟩⟩
    simp only [hPl, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one _ _ _ C1 (by omega) F1
    · exact one _ _ _ C2 (by omega) F2
    · exact one _ _ _ C3 (by omega) F3
    · exact one _ _ _ C4 (by omega) F4
    · exact one _ _ _ C5 (by omega) F5
    · exact one _ _ _ C6 (by omega) F6
    · exact one _ _ _ C7 (by omega) F7
  · exact k14_H0 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 φ hP x hx l hl hmin
  · constructor
    · intro hb
      simp only [hPl, List.forall_mem_cons] at hb
      obtain ⟨e1, e2, e3, e4, -⟩ := hb
      refine model_bip hS φ hP hx ![0, l0, l1, l2] (fun i => ?_)
      fin_cases i
      · change (0 + (l0 - 1) + 1) % 2 = l0 % 2
        omega
      · change (0 + (l1 - 1) + 1) % 2 = l1 % 2
        omega
      · change (0 + (l2 - 1) + 1) % 2 = l2 % 2
        omega
      · change (l0 + (l3 - 1) + 1) % 2 = l1 % 2
        omega
      · change (l0 + (l4 - 1) + 1) % 2 = l2 % 2
        omega
      · change (l1 + (l5 - 1) + 1) % 2 = l2 % 2
        omega
    · exact k14_count l0 l1 l2 l3 l4 l5 _ _ _ _ _ _ _
end
end Tri.TriCon

end

section

namespace Tri.TriCon
open Bic Finset Equiv Bic.Core
theorem mixed (r1 r2 : ℕ) (y1 y2 z M : ℝ) (h1 : r1 % 2 = 1) (h2 : r2 % 2 = 0) (p : 0 ≤ y2) (hM : 0 ≤ M)
    (c : r2 % 4 = 0 → 2 * y2 ≤ M) :
    -((f2 r1 - BicLeaf.h0 r1) * y1 + (f2 r2 - BicLeaf.h0 r2) * y2 + (4 * om r1 * om r2).re * z) ≤ M := by
  rcases om_data r1 with ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ <;>
    rcases om_data r2 with ⟨a', o', f', h', -⟩ | ⟨a', o', f', h', -⟩ | ⟨a', o', f', h', -⟩ |
      ⟨a', o', f', h', -⟩ <;>
    (try (exfalso; omega)) <;> rw [o, o', f, f', h, h'] <;> norm_num [Complex.mul_re, Complex.mul_im] <;>
    (try have := c (by omega)) <;> linarith
theorem evens (r1 r2 : ℕ) (y1 y2 z M : ℝ) (h1 : r1 % 2 = 0) (h2 : r2 % 2 = 0) (p1 : 0 ≤ y1) (p2 : 0 ≤ y2)
    (pz : 0 ≤ z) (c1 : 2 * y1 ≤ M) (c2 : 2 * y2 ≤ M) (d1 : 2 * z ≤ y1) (d2 : 2 * z ≤ y2)
    (two : r1 % 4 = 0 → r2 % 4 = 0 → 2 * y1 + 2 * y2 ≤ M + 4 * z) :
    -((f2 r1 - BicLeaf.h0 r1) * y1 + (f2 r2 - BicLeaf.h0 r2) * y2 + (4 * om r1 * om r2).re * z) ≤ M := by
  rcases om_data r1 with ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ <;>
    rcases om_data r2 with ⟨a', o', f', h', -⟩ | ⟨a', o', f', h', -⟩ | ⟨a', o', f', h', -⟩ |
      ⟨a', o', f', h', -⟩ <;>
    (try (exfalso; omega)) <;> rw [o, o', f, f', h, h'] <;> norm_num [Complex.mul_re, Complex.mul_im] <;>
    (try have := two (by omega) (by omega)) <;> linarith
theorem odds (r1 r2 : ℕ) (y1 y2 z : ℝ) (h1 : r1 % 2 = 1) (h2 : r2 % 2 = 1) (pz : 0 ≤ z) :
    ((r1 + r2) % 4 = 0 ∧
      -((f2 r1 - BicLeaf.h0 r1) * y1 + (f2 r2 - BicLeaf.h0 r2) * y2 + (4 * om r1 * om r2).re * z) ≤ 0) ∨
    ((r1 + r2) % 4 = 2 ∧
      -((f2 r1 - BicLeaf.h0 r1) * y1 + (f2 r2 - BicLeaf.h0 r2) * y2 + (4 * om r1 * om r2).re * z) ≤ 4 * z) := by
  rcases om_data r1 with ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ | ⟨a, o, f, h, -⟩ <;>
    rcases om_data r2 with ⟨a', o', f', h', -⟩ | ⟨a', o', f', h', -⟩ | ⟨a', o', f', h', -⟩ |
      ⟨a', o', f', h', -⟩ <;>
    (try (exfalso; omega)) <;> rw [o, o', f, f', h, h'] <;> norm_num [Complex.mul_re, Complex.mul_im] <;>
    (first
      | exact Or.inl ⟨by omega, by linarith⟩
      | exact Or.inr ⟨by omega, by linarith⟩
      | exact Or.inl (by omega)
      | exact Or.inr (by omega)
      | omega)
theorem two_terms (r r' : ℕ) (y y' M : ℝ) (p : 0 ≤ y) (p' : 0 ≤ y') (hM : 0 ≤ M) (c : r % 4 = 0 → 2 * y ≤ M)
    (c' : r' % 4 = 0 → 2 * y' ≤ M) (both : r % 4 = 0 → r' % 4 = 0 → 2 * y + 2 * y' ≤ M) :
    -((f2 r - BicLeaf.h0 r) * y) + -((f2 r' - BicLeaf.h0 r') * y') ≤ M := by
  rcases om_data r with ⟨a, -, f, h, -⟩ | ⟨a, -, f, h, -⟩ | ⟨a, -, f, h, -⟩ | ⟨a, -, f, h, -⟩ <;>
    rcases om_data r' with ⟨a', -, f', h', -⟩ | ⟨a', -, f', h', -⟩ | ⟨a', -, f', h', -⟩ | ⟨a', -, f', h', -⟩ <;>
    rw [f, f', h, h'] <;> (try have := c (by omega)) <;> (try have := c' (by omega)) <;>
    (try have := both (by omega) (by omega)) <;> linarith
theorem odd_zero (r : ℕ) (h : r % 2 = 1) (y : ℝ) : (f2 r - BicLeaf.h0 r) * y = 0 := by
  rcases om_data r with ⟨a, -⟩ | ⟨-, -, f, g, -⟩ | ⟨a, -⟩ | ⟨-, -, f, g, -⟩
  · omega
  · rw [f, g]; ring
  · omega
  · rw [f, g]; ring
section
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
theorem k13_hS (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Simp (![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] : Fin 6 → ℕ) (![0,0,2,2,0,1] : Fin 6 → Fin 4)
      ![1,1,3,3,2,3] := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k1 : k 1 = b - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  refine ⟨by rw [hs, ht]; decide, fun i j ki kj e => ?_⟩
  have nz : ∀ i, k i = 0 → i ≠ 1 ∧ i ≠ 3 := by
    intro i hi
    constructor <;> rintro rfl
    · rw [k1] at hi; omega
    · rw [k3] at hi; omega
  have key : ∀ i j : Fin 6, i ≠ 1 ∧ i ≠ 3 → j ≠ 1 ∧ j ≠ 3 →
      (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j := by
    rw [hs, ht]; decide
  exact key i j (nz i ki) (nz j kj) e
set_option maxHeartbeats 1600000 in
theorem k13_C1 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![1,2,0,0,0,0] {0,1} (a + b) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C1 : Cyc hS ![1,2,0,0,0,0] {0,1} (a + b) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v2 _ _ (by decide), k0, k1]; omega)
  exact C1
set_option maxHeartbeats 1600000 in
theorem k13_C2 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![0,0,1,2,0,0] {2,3} (c + d) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C2 : Cyc hS ![0,0,1,2,0,0] {2,3} (c + d) := mkCyc hS (by rw [hs, ht]; decide) 2 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v2 _ _ (by decide), k2, k3]; omega)
  exact C2
set_option maxHeartbeats 1600000 in
theorem k13_C3 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![1,0,2,0,2,1] {0,2,4,5} (a + c + p + q) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C3 : Cyc hS ![1,0,2,0,2,1] {0,2,4,5} (a + c + p + q) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k0, k2, k4, k5]; omega)
  exact C3
set_option maxHeartbeats 1600000 in
theorem k13_C4 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![1,0,0,2,2,1] {0,3,4,5} (a + d + p + q) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C4 : Cyc hS ![1,0,0,2,2,1] {0,3,4,5} (a + d + p + q) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k0, k3, k4, k5]; omega)
  exact C4
set_option maxHeartbeats 1600000 in
theorem k13_C5 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![0,1,2,0,2,1] {1,2,4,5} (b + c + p + q) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C5 : Cyc hS ![0,1,2,0,2,1] {1,2,4,5} (b + c + p + q) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k1, k2, k4, k5]; omega)
  exact C5
set_option maxHeartbeats 1600000 in
theorem k13_C6 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![0,1,0,2,2,1] {1,3,4,5} (b + d + p + q) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C6 : Cyc hS ![0,1,0,2,2,1] {1,3,4,5} (b + d + p + q) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k1, k3, k4, k5]; omega)
  exact C6
set_option maxHeartbeats 1600000 in
theorem k13_D1 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![2,1,0,0,0,0] {0,1} (a + b) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D1 : Cyc hS ![2,1,0,0,0,0] {0,1} (a + b) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v2 _ _ (by decide), k0, k1]; omega)
  exact D1
set_option maxHeartbeats 1600000 in
theorem k13_D2 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![0,0,2,1,0,0] {2,3} (c + d) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D2 : Cyc hS ![0,0,2,1,0,0] {2,3} (c + d) := mkCyc hS (by rw [hs, ht]; decide) 2 (by decide) 4
    (by rw [hs, ht]; decide) (by decide) (by rw [v2 _ _ (by decide), k2, k3]; omega)
  exact D2
set_option maxHeartbeats 1600000 in
theorem k13_D3 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![2,0,1,0,1,2] {0,2,4,5} (a + c + p + q) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D3 : Cyc hS ![2,0,1,0,1,2] {0,2,4,5} (a + c + p + q) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k0, k2, k4, k5]; omega)
  exact D3
set_option maxHeartbeats 1600000 in
theorem k13_D4 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![2,0,0,1,1,2] {0,3,4,5} (a + d + p + q) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D4 : Cyc hS ![2,0,0,1,1,2] {0,3,4,5} (a + d + p + q) := mkCyc hS (by rw [hs, ht]; decide) 0 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k0, k3, k4, k5]; omega)
  exact D4
set_option maxHeartbeats 1600000 in
theorem k13_D5 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![0,2,1,0,1,2] {1,2,4,5} (b + c + p + q) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D5 : Cyc hS ![0,2,1,0,1,2] {1,2,4,5} (b + c + p + q) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k1, k2, k4, k5]; omega)
  exact D5
set_option maxHeartbeats 1600000 in
theorem k13_D6 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) :
    Cyc (k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8) ![0,2,0,1,1,2] {1,3,4,5} (b + d + p + q) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have D6 : Cyc hS ![0,2,0,1,1,2] {1,3,4,5} (b + d + p + q) := mkCyc hS (by rw [hs, ht]; decide) 1 (by decide) 4
    (by rw [hs, ht]; decide) (by decide)
    (by rw [v4 _ _ _ _ (by decide) (by decide) (by decide), k1, k3, k4, k5]; omega)
  exact D6
theorem k13_list :
    univ.filter (Valid (![0,0,2,2,0,1] : Fin 6 → Fin 4) ![1,1,3,3,2,3]) = ({![0,0,0,0,0,0], ![1,2,0,0,0,0], ![2,1,0,0,0,0], ![0,0,1,2,0,0],
      ![0,0,2,1,0,0], ![1,0,2,0,2,1], ![2,0,1,0,1,2], ![1,0,0,2,2,1], ![2,0,0,1,1,2], ![0,1,2,0,2,1],
      ![0,2,1,0,1,2], ![0,1,0,2,2,1], ![0,2,0,1,1,2], ![1,2,1,2,0,0], ![1,2,2,1,0,0], ![2,1,1,2,0,0],
      ![2,1,2,1,0,0]} : Finset (Fin 6 → Fin 3)) := by
  decide
set_option maxHeartbeats 1600000 in
theorem k13_hW (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q)
    (φ : k13 a b c d p q ↪g G) (hP : Peel G (rng φ) univ) (x : ℝ) (hx : 0 < x) :
    W G univ x = ((m G x univ : ℂ) + (([(a + c + p + q, ym φ x {0,2,4,5}), (a + d + p + q, ym φ x {0,3,4,5}),
    (b + c + p + q, ym φ x {1,2,4,5}), (b + d + p + q, ym φ x {1,3,4,5})] : List (ℕ × ℝ)).map fun c => 2 * om c.1 * (c.2 : ℂ)).sum) +
      (2 * om (a + b) * (ym φ x {0,1} : ℂ) + 2 * om (c + d) * (ym φ x {2,3} : ℂ) + 4 * om (a + b) * om (c + d) * (ym φ x {0,1,2,3} : ℂ)) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C1 : Cyc hS ![1,2,0,0,0,0] {0,1} (a + b) := k13_C1 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C2 : Cyc hS ![0,0,1,2,0,0] {2,3} (c + d) := k13_C2 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C3 : Cyc hS ![1,0,2,0,2,1] {0,2,4,5} (a + c + p + q) := k13_C3 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C4 : Cyc hS ![1,0,0,2,2,1] {0,3,4,5} (a + d + p + q) := k13_C4 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C5 : Cyc hS ![0,1,2,0,2,1] {1,2,4,5} (b + c + p + q) := k13_C5 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C6 : Cyc hS ![0,1,0,2,2,1] {1,3,4,5} (b + d + p + q) := k13_C6 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D1 : Cyc hS ![2,1,0,0,0,0] {0,1} (a + b) := k13_D1 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D2 : Cyc hS ![0,0,2,1,0,0] {2,3} (c + d) := k13_D2 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D3 : Cyc hS ![2,0,1,0,1,2] {0,2,4,5} (a + c + p + q) := k13_D3 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D4 : Cyc hS ![2,0,0,1,1,2] {0,3,4,5} (a + d + p + q) := k13_D4 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D5 : Cyc hS ![0,2,1,0,1,2] {1,2,4,5} (b + c + p + q) := k13_D5 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D6 : Cyc hS ![0,2,0,1,1,2] {1,3,4,5} (b + d + p + q) := k13_D6 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  set T : List (ℕ × ℝ) := [(a + c + p + q, ym φ x {0,2,4,5}), (a + d + p + q, ym φ x {0,3,4,5}),
    (b + c + p + q, ym φ x {1,2,4,5}), (b + d + p + q, ym φ x {1,3,4,5})] with hT
  set y1 := ym φ x {0,1} with hy1
  set y2 := ym φ x {2,3} with hy2
  set z := ym φ x {0,1,2,3} with hz
  show W G univ x = ((m G x univ : ℂ) + (T.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum) +
      (2 * om (a + b) * (y1 : ℂ) + 2 * om (c + d) * (y2 : ℂ) + 4 * om (a + b) * om (c + d) * (z : ℂ))
  rw [sachs_core hS φ hP x]
  have list : univ.filter (Valid s t) = ({![0,0,0,0,0,0], ![1,2,0,0,0,0], ![2,1,0,0,0,0], ![0,0,1,2,0,0],
      ![0,0,2,1,0,0], ![1,0,2,0,2,1], ![2,0,1,0,1,2], ![1,0,0,2,2,1], ![2,0,0,1,1,2], ![0,1,2,0,2,1],
      ![0,2,1,0,1,2], ![0,1,0,2,2,1], ![0,2,0,1,1,2], ![1,2,1,2,0,0], ![1,2,2,1,0,0], ![2,1,1,2,0,0],
      ![2,1,2,1,0,0]} : Finset (Fin 6 → Fin 3)) := k13_list
  have zz : Valid s t ![0,0,0,0,0,0] := by rw [hs, ht]; decide
  have zu : used (![0,0,0,0,0,0] : Fin 6 → Fin 3) = ∅ := by decide
  have pairw : ∀ f f1 f2 : Fin 6 → Fin 3, Valid s t f → Valid s t f1 → Valid s t f2 →
      (∀ i, (f1 i = 0 ∧ f i = f2 i) ∨ (f2 i = 0 ∧ f i = f1 i)) →
      (∀ i ∈ used f1, ∀ i' ∈ used f2, s i ≠ s i' ∧ s i ≠ t i' ∧ t i ≠ s i' ∧ t i ≠ t i') →
      wt hS f = wt hS f1 * wt hS f2 := fun f f1 f2 v v1 v2 e d => wt_add hS v v1 v2 e d
  have w1 : wt hS ![1,2,1,2,0,0] = om (a + b) * om (c + d) := by
    rw [pairw _ _ _ (by rw [hs, ht]; decide) C1.valid C2.valid (by decide) (by rw [hs, ht]; decide), C1.wt_eq,
      C2.wt_eq]
  have w2 : wt hS ![1,2,2,1,0,0] = om (a + b) * om (c + d) := by
    rw [pairw _ _ _ (by rw [hs, ht]; decide) C1.valid D2.valid (by decide) (by rw [hs, ht]; decide), C1.wt_eq,
      D2.wt_eq]
  have w3 : wt hS ![2,1,1,2,0,0] = om (a + b) * om (c + d) := by
    rw [pairw _ _ _ (by rw [hs, ht]; decide) D1.valid C2.valid (by decide) (by rw [hs, ht]; decide), D1.wt_eq,
      C2.wt_eq]
  have w4 : wt hS ![2,1,2,1,0,0] = om (a + b) * om (c + d) := by
    rw [pairw _ _ _ (by rw [hs, ht]; decide) D1.valid D2.valid (by decide) (by rw [hs, ht]; decide), D1.wt_eq,
      D2.wt_eq]
  have u1 : used (![1,2,1,2,0,0] : Fin 6 → Fin 3) = {0,1,2,3} := by decide
  have u2 : used (![1,2,2,1,0,0] : Fin 6 → Fin 3) = {0,1,2,3} := by decide
  have u3 : used (![2,1,1,2,0,0] : Fin 6 → Fin 3) = {0,1,2,3} := by decide
  have u4 : used (![2,1,2,1,0,0] : Fin 6 → Fin 3) = {0,1,2,3} := by decide
  rw [show (∑ f ∈ univ.filter (Valid s t), wt hS f * (m G x (univ \ (vset k s t (used f)).map φ.toEmbedding) : ℂ)) =
    ∑ f ∈ univ.filter (Valid s t), wt hS f * (ym φ x (used f) : ℂ) from rfl, list]
  iterate 16 rw [sum_insert (by decide)]
  rw [sum_singleton, wt_zero hS _ (by decide) zz, zu]
  rw [C1.wt_eq, C2.wt_eq, C3.wt_eq, C4.wt_eq, C5.wt_eq, C6.wt_eq, D1.wt_eq, D2.wt_eq, D3.wt_eq, D4.wt_eq,
    D5.wt_eq, D6.wt_eq, w1, w2, w3, w4, C1.used_eq, C2.used_eq, C3.used_eq, C4.used_eq, C5.used_eq, C6.used_eq,
    D1.used_eq, D2.used_eq, D3.used_eq, D4.used_eq, D5.used_eq, D6.used_eq, u1, u2, u3, u4]
  have e0 : ym φ x (∅ : Finset (Fin 6)) = m G x univ := by
    rw [ym, vmap, vset_empty, map_empty, sdiff_empty]
  rw [e0, ← hy1, ← hy2, ← hz, hT]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring
set_option maxHeartbeats 1600000 in
theorem k13_H0 (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q)
    (φ : k13 a b c d p q ↪g G) (hP : Peel G (rng φ) univ) (x : ℝ) (hx : 0 < x)
    (l : ℕ) (hl : l ∈ [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q]) :
    m G x univ ≤ S x (Fintype.card V + 2) + S x l * S x (Fintype.card V + 2 - l) + 2 * S x (Fintype.card V)
      + S x 4 * S x (Fintype.card V - 4) := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have v2 : ∀ i j : Fin 6, i ≠ j → vsize k {i, j} = k i + 1 + (k j + 1) := fun i j h => sum_pair h
  have v4 : ∀ i j m n : Fin 6, i ∉ ({j, m, n} : Finset (Fin 6)) → j ∉ ({m, n} : Finset (Fin 6)) → m ≠ n →
      vsize k {i, j, m, n} = k i + 1 + (k j + 1 + (k m + 1 + (k n + 1))) := fun i j m n hi hj hm => by
    rw [vsize, sum_insert hi, sum_insert hj, sum_pair hm]
  have C1 : Cyc hS ![1,2,0,0,0,0] {0,1} (a + b) := k13_C1 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C2 : Cyc hS ![0,0,1,2,0,0] {2,3} (c + d) := k13_C2 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C3 : Cyc hS ![1,0,2,0,2,1] {0,2,4,5} (a + c + p + q) := k13_C3 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C4 : Cyc hS ![1,0,0,2,2,1] {0,3,4,5} (a + d + p + q) := k13_C4 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C5 : Cyc hS ![0,1,2,0,2,1] {1,2,4,5} (b + c + p + q) := k13_C5 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C6 : Cyc hS ![0,1,0,2,2,1] {1,3,4,5} (b + d + p + q) := k13_C6 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have big : 4 + (k 0 + k 1 + k 2 + k 3 + k 4 + k 5) ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective φ φ.injective
    simp only [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_six, Fintype.card_fin] at this
    exact this
  have n4 : 4 ≤ Fintype.card V := by omega
  have L1 : 3 ≤ a + b := by omega
  have L2 : 3 ≤ c + d := by omega
  have zs : ∀ (j : Fin 6) (p : ℕ) (z : Fin 4), (p = 0 ∧ z = s j) ∨ (p = k j ∧ z = t j) →
      ∀ y ∈ ({z} : Finset (Fin 4)), (.inl y : Fin 4 ⊕ Σ i, Fin (k i)) = node k s t j p ∨
        .inl y = node k s t j (p + 1) := by
    rintro j p z h y hy
    rw [mem_singleton.1 hy]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by rw [node_zero])
    · exact Or.inr (by rw [node_last])
  have ple : ∀ (j : Fin 6) (p : ℕ) (z : Fin 4), (p = 0 ∧ z = s j) ∨ (p = k j ∧ z = t j) → p ≤ k j := by
    rintro j p z (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact Nat.zero_le _
    · exact le_rfl
  have top : ∀ (j j' : Fin 6), j ≠ j' → ∀ (z z' : Fin 4) (p' : ℕ), z = s j →
      (p' = 0 ∧ z' = s j') ∨ (p' = k j' ∧ z' = t j') →
      ∀ (C : Finset (Fin 6)) (i0 : Fin 6), i0 ∈ C → (vmap φ C).card = l →
      (∀ L ∈ ((univ.erase j).erase j').powerset, MinD s t L → L = ∅ ∨ L = C) →
      (∀ L ∈ ((free s t {z'}).erase j).powerset, MinD s t L → L = ∅) →
      ∀ (D : Finset (Fin 6)) (d : ℕ) (i1 : Fin 6), i1 ∈ D → (vmap φ D).card = d → 3 ≤ d →
      d + 3 ≤ Fintype.card V → (∀ L ∈ (free s t {z}).powerset, MinD s t L → L = ∅ ∨ L = D) →
      m G x univ ≤ S x (Fintype.card V + 2) + S x l * S x (Fintype.card V + 2 - l) + 2 * S x (Fintype.card V)
        + S x 4 * S x (Fintype.card V - 4) := by
    intro j j' hj z z' p' hz hz' C i0 hi0 hc q1 q2 D d i1 hi1 hd d3 dn q3
    exact m_top hS φ hP hx j j' hj 0 p' (Nat.zero_le _) (ple j' p' z' hz') {z} {z'}
      (zs j 0 z (Or.inl ⟨rfl, hz⟩)) (zs j' p' z' hz') C i0 hi0 l hc q1 q2 (Or.inr ⟨D, d, i1, hi1, hd, d3, dn, q3⟩) n4
  have n1 : a + b + 3 ≤ Fintype.card V := by omega
  have n2 : c + d + 3 ≤ Fintype.card V := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h
  · exact top 2 4 (by decide) 2 0 0 rfl (Or.inl ⟨rfl, rfl⟩) {0,1} 0 (by decide) (by rw [h]; exact C1.card φ)
      (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {0,1} _ 0 (by decide) (C1.card φ) L1 n1
      (by rw [hs, ht]; decide)
  · exact top 0 4 (by decide) 0 2 (k 4) rfl (Or.inr ⟨rfl, rfl⟩) {2,3} 2 (by decide) (by rw [h]; exact C2.card φ)
      (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {2,3} _ 2 (by decide) (C2.card φ) L2 n2
      (by rw [hs, ht]; decide)
  · exact top 1 3 (by decide) 0 2 0 rfl (Or.inl ⟨rfl, rfl⟩) {0,2,4,5} 0 (by decide) (by rw [h]; exact C3.card φ)
      (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {2,3} _ 2 (by decide) (C2.card φ) L2 n2
      (by rw [hs, ht]; decide)
  · exact top 1 2 (by decide) 0 2 0 rfl (Or.inl ⟨rfl, rfl⟩) {0,3,4,5} 0 (by decide) (by rw [h]; exact C4.card φ)
      (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {2,3} _ 2 (by decide) (C2.card φ) L2 n2
      (by rw [hs, ht]; decide)
  · exact top 0 3 (by decide) 0 2 0 rfl (Or.inl ⟨rfl, rfl⟩) {1,2,4,5} 1 (by decide) (by rw [h]; exact C5.card φ)
      (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {2,3} _ 2 (by decide) (C2.card φ) L2 n2
      (by rw [hs, ht]; decide)
  · exact top 0 2 (by decide) 0 2 0 rfl (Or.inl ⟨rfl, rfl⟩) {1,3,4,5} 1 (by decide) (by rw [h]; exact C6.card φ)
      (by rw [hs, ht]; decide) (by rw [hs, ht]; decide) {2,3} _ 2 (by decide) (C2.card φ) L2 n2
      (by rw [hs, ht]; decide)
set_option maxHeartbeats 1600000 in
theorem k13_low (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q)
    (φ : k13 a b c d p q ↪g G) (hP : Peel G (rng φ) univ) (x : ℝ) (hx : 0 < x) :
    -(W G univ x).re ≤ 4 * S x (Fintype.card V - 2) ∨ 0 ≤ (W G univ x).re := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C1 : Cyc hS ![1,2,0,0,0,0] {0,1} (a + b) := k13_C1 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C2 : Cyc hS ![0,0,1,2,0,0] {2,3} (c + d) := k13_C2 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C3 : Cyc hS ![1,0,2,0,2,1] {0,2,4,5} (a + c + p + q) := k13_C3 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C4 : Cyc hS ![1,0,0,2,2,1] {0,3,4,5} (a + d + p + q) := k13_C4 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C5 : Cyc hS ![0,1,2,0,2,1] {1,2,4,5} (b + c + p + q) := k13_C5 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C6 : Cyc hS ![0,1,0,2,2,1] {1,3,4,5} (b + d + p + q) := k13_C6 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D1 : Cyc hS ![2,1,0,0,0,0] {0,1} (a + b) := k13_D1 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D2 : Cyc hS ![0,0,2,1,0,0] {2,3} (c + d) := k13_D2 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D3 : Cyc hS ![2,0,1,0,1,2] {0,2,4,5} (a + c + p + q) := k13_D3 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D4 : Cyc hS ![2,0,0,1,1,2] {0,3,4,5} (a + d + p + q) := k13_D4 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D5 : Cyc hS ![0,2,1,0,1,2] {1,2,4,5} (b + c + p + q) := k13_D5 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D6 : Cyc hS ![0,2,0,1,1,2] {1,3,4,5} (b + d + p + q) := k13_D6 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have F3 := C3.forest φ hP hx (by rw [hs, ht]; decide)
  have F4 := C4.forest φ hP hx (by rw [hs, ht]; decide)
  have F5 := C5.forest φ hP hx (by rw [hs, ht]; decide)
  have F6 := C6.forest φ hP hx (by rw [hs, ht]; decide)
  have big : 4 + (k 0 + k 1 + k 2 + k 3 + k 4 + k 5) ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective φ φ.injective
    simp only [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_six, Fintype.card_fin] at this
    exact this
  have n4 : 4 ≤ Fintype.card V := by omega
  have d12 : Disjoint (vmap φ {0,1}) (vmap φ {2,3}) := vmap_disj φ _ _ (by decide)
  have U12 : ym φ x {0,1,2,3} ≤ S x (Fintype.card V + 2 - (a + b) - (c + d)) := by
    have e : ({0,1,2,3} : Finset (Fin 6)) = {0,1} ∪ {2,3} := by decide
    have := y_forest hS φ hP hx {0,1,2,3} (a + b + (c + d))
      (by rw [e, vmap_union, card_union_of_disjoint d12, C1.card φ, C2.card φ]) (by rw [hs, ht]; decide)
    rwa [Nat.sub_add_eq] at this
  have B1 : (c + d) % 2 = 0 → 2 * ym φ x {0,1,2,3} ≤ ym φ x {0,1} := by
    intro h
    have := C2.beside φ hx h {0,1} d12
    rwa [show ({2,3} ∪ {0,1} : Finset (Fin 6)) = {0,1,2,3} from by decide] at this
  have B2 : (a + b) % 2 = 0 → 2 * ym φ x {0,1,2,3} ≤ ym φ x {2,3} := by
    intro h
    have := C1.beside φ hx h {2,3} d12.symm
    rwa [show ({0,1} ∪ {2,3} : Finset (Fin 6)) = {0,1,2,3} from by decide] at this
  set T : List (ℕ × ℝ) := [(a + c + p + q, ym φ x {0,2,4,5}), (a + d + p + q, ym φ x {0,3,4,5}),
    (b + c + p + q, ym φ x {1,2,4,5}), (b + d + p + q, ym φ x {1,3,4,5})] with hT
  set y1 := ym φ x {0,1} with hy1
  set y2 := ym φ x {2,3} with hy2
  set z := ym φ x {0,1,2,3} with hz
  have hW : W G univ x = ((m G x univ : ℂ) + (T.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum) +
      (2 * om (a + b) * (y1 : ℂ) + 2 * om (c + d) * (y2 : ℂ) + 4 * om (a + b) * om (c + d) * (z : ℂ)) := k13_hW a b c d p q h1 h2 h3 h4 h5 h6 h7 h8 φ hP x hx
  have m0p : 0 ≤ m G x univ := m_nn G hx _
  have p1 : 0 ≤ y1 := ym_nn φ hx _
  have p2 : 0 ≤ y2 := ym_nn φ hx _
  have pz : 0 ≤ z := ym_nn φ hx _
  have L1 : 3 ≤ a + b := by omega
  have L2 : 3 ≤ c + d := by omega
  have tb : ∀ e ∈ T, 0 ≤ e.2 ∧ e.2 ≤ S x (Fintype.card V + 2 - e.1) := by
    intro e he
    simp only [hT, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨ym_nn φ hx _, F3⟩
    · exact ⟨ym_nn φ hx _, F4⟩
    · exact ⟨ym_nn φ hx _, F5⟩
    · exact ⟨ym_nn φ hx _, F6⟩
  have tl : ∀ e ∈ T, 0 ≤ e.2 ∧ (e.1 % 2 = 0 → e.2 ≤ S x (Fintype.card V - 2)) := by
    intro e he
    refine ⟨(tb e he).1, fun ev => (tb e he).2.trans ?_⟩
    have : 4 ≤ e.1 ∧ e.1 ≤ Fintype.card V := by
      simp only [hT, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · have := C3.le φ
        exact ⟨by dsimp only; omega, this⟩
      · have := C4.le φ
        exact ⟨by dsimp only; omega, this⟩
      · have := C5.le φ
        exact ⟨by dsimp only; omega, this⟩
      · have := C6.le φ
        exact ⟨by dsimp only; omega, this⟩
    exact S_mono hx (by omega) (by omega)
  have e := re_sum (m G x univ) T
  have wre : (W G univ x).re = m G x univ + (T.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum +
      ((f2 (a + b) - BicLeaf.h0 (a + b)) * y1 + (f2 (c + d) - BicLeaf.h0 (c + d)) * y2 +
        (4 * om (a + b) * om (c + d)).re * z) := by
    rw [hW, Complex.add_re, e.1, Complex.add_re, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal,
      Complex.re_mul_ofReal, om_two_re, om_two_re]
  have S2 := S_nn hx (Fintype.card V - 2)
  have sn := sum_neg (S x (Fintype.card V - 2)) S2 T tl
  have cnt : ∀ n : ℕ, (T.countP fun c => c.1 % 2 = 0) ≤ n →
      -(T.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum ≤ n * (2 * S x (Fintype.card V - 2)) := by
    intro n h
    exact sn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith))
  have c1 : (a + b) % 2 = 0 → 2 * y1 ≤ m G x univ := C1.cancel φ hx
  have c2 : (c + d) % 2 = 0 → 2 * y2 ≤ m G x univ := C2.cancel φ hx
  have two : (T.countP fun c => c.1 % 2 = 0) ≤ 2 → -(W G univ x).re ≤
      -(m G x univ) + 4 * S x (Fintype.card V - 2) - ((f2 (a + b) - BicLeaf.h0 (a + b)) * y1 +
        (f2 (c + d) - BicLeaf.h0 (c + d)) * y2 + (4 * om (a + b) * om (c + d)).re * z) := by
    intro h
    have := cnt 2 h
    push_cast at this
    rw [wre]
    linarith
  rcases Nat.mod_two_eq_zero_or_one (a + b) with e1 | e1 <;>
    rcases Nat.mod_two_eq_zero_or_one (c + d) with e2 | e2
  · by_cases bip : (a + c + p + q) % 2 = 0
    · right
      refine model_bip hS φ hP hx ![0, a, p, a + q] (fun i => ?_)
      fin_cases i
      · change (0 + (a - 1) + 1) % 2 = a % 2
        omega
      · change (0 + (b - 1) + 1) % 2 = a % 2
        omega
      · change (p + (c - 1) + 1) % 2 = (a + q) % 2
        omega
      · change (p + (d - 1) + 1) % 2 = (a + q) % 2
        omega
      · change (0 + (p - 1) + 1) % 2 = p % 2
        omega
      · change (a + (q - 1) + 1) % 2 = (a + q) % 2
        omega
    left
    have t0 : (T.countP fun c => c.1 % 2 = 0) ≤ 0 := by
      simp only [hT, List.countP_cons, List.countP_nil]
      have q1 : ¬(a + d + p + q) % 2 = 0 := by omega
      have q2 : ¬(b + c + p + q) % 2 = 0 := by omega
      have q3 : ¬(b + d + p + q) % 2 = 0 := by omega
      simp [bip, q1, q2, q3]
    have s0 := cnt 0 t0
    rw [Nat.cast_zero, zero_mul] at s0
    have ev := evens (a + b) (c + d) y1 y2 z (m G x univ) e1 e2 p1 p2 pz (c1 e1) (c2 e2) (B1 e2) (B2 e1)
      (fun q1 q2 => y_two00 hS φ hx C1.valid C2.valid C1.cyc C2.cyc (by rw [C1.used_eq, C1.size]; exact e1)
        (by rw [C2.used_eq, C2.size]; exact e2) (by rw [C1.used_eq, C2.used_eq]; exact d12) |>
        fun h => by
          rw [C1.used_eq, C2.used_eq, show ({0,1} ∪ {2,3} : Finset (Fin 6)) = {0,1,2,3} from by decide] at h
          exact h)
    rw [wre]
    linarith
  · left
    have t2 : (T.countP fun c => c.1 % 2 = 0) ≤ 2 := by
      simp only [hT, List.countP_cons, List.countP_nil]
      rcases Nat.mod_two_eq_zero_or_one (a + c + p + q) with q1 | q1
      · have q2 : (b + c + p + q) % 2 = 0 := by omega
        have q3 : ¬(a + d + p + q) % 2 = 0 := by omega
        have q4 : ¬(b + d + p + q) % 2 = 0 := by omega
        simp [q1, q2, q3, q4]
      · have q0 : ¬(a + c + p + q) % 2 = 0 := by omega
        have q2 : ¬(b + c + p + q) % 2 = 0 := by omega
        have q3 : (a + d + p + q) % 2 = 0 := by omega
        have q4 : (b + d + p + q) % 2 = 0 := by omega
        simp [q0, q2, q3, q4]
    have mx := mixed (c + d) (a + b) y2 y1 z (m G x univ) e2 e1 p1 m0p (fun _ => c1 e1)
    rw [show 4 * om (c + d) * om (a + b) = 4 * om (a + b) * om (c + d) by ring] at mx
    have := two t2
    linarith
  · left
    have t2 : (T.countP fun c => c.1 % 2 = 0) ≤ 2 := by
      simp only [hT, List.countP_cons, List.countP_nil]
      rcases Nat.mod_two_eq_zero_or_one (a + c + p + q) with q1 | q1
      · have q2 : (a + d + p + q) % 2 = 0 := by omega
        have q3 : ¬(b + c + p + q) % 2 = 0 := by omega
        have q4 : ¬(b + d + p + q) % 2 = 0 := by omega
        simp [q1, q2, q3, q4]
      · have q0 : ¬(a + c + p + q) % 2 = 0 := by omega
        have q2 : ¬(a + d + p + q) % 2 = 0 := by omega
        have q3 : (b + c + p + q) % 2 = 0 := by omega
        have q4 : (b + d + p + q) % 2 = 0 := by omega
        simp [q0, q2, q3, q4]
    have mx := mixed (a + b) (c + d) y1 y2 z (m G x univ) e1 e2 p2 m0p (fun _ => c2 e2)
    have := two t2
    linarith
  · left
    have t2 : (T.countP fun c => c.1 % 2 = 0) ≤ 2 := by
      simp only [hT, List.countP_cons, List.countP_nil]
      rcases Nat.mod_two_eq_zero_or_one (a + c + p + q) with q1 | q1
      · have q2 : (b + d + p + q) % 2 = 0 := by omega
        have q3 : ¬(b + c + p + q) % 2 = 0 := by omega
        have q4 : ¬(a + d + p + q) % 2 = 0 := by omega
        simp [q1, q2, q3, q4]
      · have q0 : ¬(a + c + p + q) % 2 = 0 := by omega
        have q2 : ¬(b + d + p + q) % 2 = 0 := by omega
        have q3 : (b + c + p + q) % 2 = 0 := by omega
        have q4 : (a + d + p + q) % 2 = 0 := by omega
        simp [q0, q2, q3, q4]
    rcases odds (a + b) (c + d) y1 y2 z e1 e2 pz with ⟨-, od⟩ | ⟨sum2, od⟩
    · have := two t2
      linarith
    have zS : z ≤ S x (Fintype.card V - 2) := by
      have le : a + b + (c + d) ≤ Fintype.card V := by omega
      exact U12.trans (S_mono hx (by omega) (by omega))
    suffices -(T.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum ≤ m G x univ by
      rw [wre]
      linarith
    simp only [hT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have cc : ∀ (g : Fin 6 → Fin 3) (D : Finset (Fin 6)) (L : ℕ), Cyc hS g D L → L % 4 = 0 →
        2 * ym φ x D ≤ m G x univ := fun g D L C h => C.cancel φ hx (by omega)
    have kodd : ∀ (g g' : Fin 6 → Fin 3) (D D' : Finset (Fin 6)) (L L' : ℕ), Cyc hS g D L → Cyc hS g' D' L' →
        L % 4 = 0 → L' % 4 = 0 → ∀ β δ : Fin 6, β ∈ D' → δ ∈ D' → β ∉ D → δ ∉ D → β ≠ δ →
        (s β ≠ s δ ∧ s β ≠ t δ ∧ t β ≠ s δ ∧ t β ≠ t δ) → k δ % 2 = 1 →
        (s β ∈ br s t D ∧ t β ∈ br s t D ∧ s δ ∈ br s t D ∧ t δ ∈ br s t D) →
        2 * ym φ x D + 2 * ym φ x D' ≤ m G x univ := by
      intro g g' D D' L L' C C' h h' β δ m1' m2' m3' m4' ne br' od' cov
      have := y_two hS φ hx C.valid C'.valid C.cyc C'.cyc (by rw [C.used_eq, C.size]; omega)
        (by rw [C'.used_eq, C'.size]; omega) β δ (by rw [C'.used_eq]; exact m1') (by rw [C'.used_eq]; exact m2')
        (by rw [C.used_eq]; exact m3') (by rw [C.used_eq]; exact m4') ne br' od' (by rw [C.used_eq]; exact cov)
      rwa [C.used_eq, C'.used_eq] at this
    rcases Nat.mod_two_eq_zero_or_one (a + c + p + q) with q1 | q1
    · have o1 : (a + d + p + q) % 2 = 1 := by omega
      have o2 : (b + c + p + q) % 2 = 1 := by omega
      rw [odd_zero _ o1, odd_zero _ o2]
      have both : (a + c + p + q) % 4 = 0 → (b + d + p + q) % 4 = 0 →
          2 * ym φ x {0,2,4,5} + 2 * ym φ x {1,3,4,5} ≤ m G x univ := by
        intro w1 w2
        have : k 1 % 2 = 1 ∨ k 3 % 2 = 1 := by
          rw [k1, k3]
          omega
        rcases this with o | o
        · exact kodd _ _ _ _ _ _ C3 C6 w1 w2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by rw [hs, ht]; decide) o (by rw [hs, ht]; decide)
        · exact kodd _ _ _ _ _ _ C3 C6 w1 w2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by rw [hs, ht]; decide) o (by rw [hs, ht]; decide)
      have := two_terms (a + c + p + q) (b + d + p + q) (ym φ x {0,2,4,5}) (ym φ x {1,3,4,5}) (m G x univ)
        (ym_nn φ hx _) (ym_nn φ hx _) m0p (cc _ _ _ C3) (cc _ _ _ C6) both
      linarith
    · have o1 : (b + d + p + q) % 2 = 1 := by omega
      rw [odd_zero _ q1, odd_zero _ o1]
      have both : (a + d + p + q) % 4 = 0 → (b + c + p + q) % 4 = 0 →
          2 * ym φ x {0,3,4,5} + 2 * ym φ x {1,2,4,5} ≤ m G x univ := by
        intro w1 w2
        have : k 1 % 2 = 1 ∨ k 2 % 2 = 1 := by
          rw [k1, k2]
          omega
        rcases this with o | o
        · exact kodd _ _ _ _ _ _ C4 C5 w1 w2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by rw [hs, ht]; decide) o (by rw [hs, ht]; decide)
        · exact kodd _ _ _ _ _ _ C4 C5 w1 w2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by rw [hs, ht]; decide) o (by rw [hs, ht]; decide)
      have := two_terms (a + d + p + q) (b + c + p + q) (ym φ x {0,3,4,5}) (ym φ x {1,2,4,5}) (m G x univ)
        (ym_nn φ hx _) (ym_nn φ hx _) m0p (cc _ _ _ C4) (cc _ _ _ C5) both
      linarith
set_option maxHeartbeats 1600000 in
theorem k13_bound (a b c d p q : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d) (h6 : 2 ≤ d)
    (h7 : 1 ≤ p) (h8 : 1 ≤ q) (φ : k13 a b c d p q ↪g G) (hP : Peel G (rng φ) univ) (l : ℕ)
    (hl : l ∈ [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q]) (x : ℝ) (hx : 0 < x) :
    |(W G univ x).re| ≤ conA l [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q]
        [(a + b, c + d)] (Fintype.card V) x ∧
      |(W G univ x).im| ≤ conB [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q]
        [(a + b, c + d)] (Fintype.card V) x := by
  set k : Fin 6 → ℕ := ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] with hk
  set s : Fin 6 → Fin 4 := ![0,0,2,2,0,1] with hs
  set t : Fin 6 → Fin 4 := ![1,1,3,3,2,3] with ht
  have k0 : k 0 = a - 1 := rfl
  have k1 : k 1 = b - 1 := rfl
  have k2 : k 2 = c - 1 := rfl
  have k3 : k 3 = d - 1 := rfl
  have k4 : k 4 = p - 1 := rfl
  have k5 : k 5 = q - 1 := rfl
  have hS : Simp k s t := k13_hS a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C1 : Cyc hS ![1,2,0,0,0,0] {0,1} (a + b) := k13_C1 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C2 : Cyc hS ![0,0,1,2,0,0] {2,3} (c + d) := k13_C2 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C3 : Cyc hS ![1,0,2,0,2,1] {0,2,4,5} (a + c + p + q) := k13_C3 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C4 : Cyc hS ![1,0,0,2,2,1] {0,3,4,5} (a + d + p + q) := k13_C4 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C5 : Cyc hS ![0,1,2,0,2,1] {1,2,4,5} (b + c + p + q) := k13_C5 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have C6 : Cyc hS ![0,1,0,2,2,1] {1,3,4,5} (b + d + p + q) := k13_C6 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D1 : Cyc hS ![2,1,0,0,0,0] {0,1} (a + b) := k13_D1 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D2 : Cyc hS ![0,0,2,1,0,0] {2,3} (c + d) := k13_D2 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D3 : Cyc hS ![2,0,1,0,1,2] {0,2,4,5} (a + c + p + q) := k13_D3 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D4 : Cyc hS ![2,0,0,1,1,2] {0,3,4,5} (a + d + p + q) := k13_D4 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D5 : Cyc hS ![0,2,1,0,1,2] {1,2,4,5} (b + c + p + q) := k13_D5 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have D6 : Cyc hS ![0,2,0,1,1,2] {1,3,4,5} (b + d + p + q) := k13_D6 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8
  have F3 := C3.forest φ hP hx (by rw [hs, ht]; decide)
  have F4 := C4.forest φ hP hx (by rw [hs, ht]; decide)
  have F5 := C5.forest φ hP hx (by rw [hs, ht]; decide)
  have F6 := C6.forest φ hP hx (by rw [hs, ht]; decide)
  have big : 4 + (k 0 + k 1 + k 2 + k 3 + k 4 + k 5) ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective φ φ.injective
    simp only [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_six, Fintype.card_fin] at this
    exact this
  have n4 : 4 ≤ Fintype.card V := by omega
  have U1 := y_uni hS φ hP hx {0,1} {2,3} (a + b) (c + d) (C1.card φ) (C2.card φ) 2 (by decide)
    (by rw [hs, ht]; decide)
  have U2 := y_uni hS φ hP hx {2,3} {0,1} (c + d) (a + b) (C2.card φ) (C1.card φ) 0 (by decide)
    (by rw [hs, ht]; decide)
  have d12 : Disjoint (vmap φ {0,1}) (vmap φ {2,3}) := vmap_disj φ _ _ (by decide)
  have U12 : ym φ x {0,1,2,3} ≤ S x (Fintype.card V + 2 - (a + b) - (c + d)) := by
    have e : ({0,1,2,3} : Finset (Fin 6)) = {0,1} ∪ {2,3} := by decide
    have := y_forest hS φ hP hx {0,1,2,3} (a + b + (c + d))
      (by rw [e, vmap_union, card_union_of_disjoint d12, C1.card φ, C2.card φ]) (by rw [hs, ht]; decide)
    rwa [Nat.sub_add_eq] at this
  have B1 : (c + d) % 2 = 0 → 2 * ym φ x {0,1,2,3} ≤ ym φ x {0,1} := by
    intro h
    have := C2.beside φ hx h {0,1} d12
    rwa [show ({2,3} ∪ {0,1} : Finset (Fin 6)) = {0,1,2,3} from by decide] at this
  have B2 : (a + b) % 2 = 0 → 2 * ym φ x {0,1,2,3} ≤ ym φ x {2,3} := by
    intro h
    have := C1.beside φ hx h {2,3} d12.symm
    rwa [show ({0,1} ∪ {2,3} : Finset (Fin 6)) = {0,1,2,3} from by decide] at this
  set T : List (ℕ × ℝ) := [(a + c + p + q, ym φ x {0,2,4,5}), (a + d + p + q, ym φ x {0,3,4,5}),
    (b + c + p + q, ym φ x {1,2,4,5}), (b + d + p + q, ym φ x {1,3,4,5})] with hT
  set y1 := ym φ x {0,1} with hy1
  set y2 := ym φ x {2,3} with hy2
  set z := ym φ x {0,1,2,3} with hz
  have hW : W G univ x = ((m G x univ : ℂ) + (T.map fun c => 2 * om c.1 * (c.2 : ℂ)).sum) +
      (2 * om (a + b) * (y1 : ℂ) + 2 * om (c + d) * (y2 : ℂ) + 4 * om (a + b) * om (c + d) * (z : ℂ)) := k13_hW a b c d p q h1 h2 h3 h4 h5 h6 h7 h8 φ hP x hx
  have m0p : 0 ≤ m G x univ := m_nn G hx _
  have p1 : 0 ≤ y1 := ym_nn φ hx _
  have p2 : 0 ≤ y2 := ym_nn φ hx _
  have pz : 0 ≤ z := ym_nn φ hx _
  have L1 : 3 ≤ a + b := by omega
  have L2 : 3 ≤ c + d := by omega
  have tb : ∀ e ∈ T, 0 ≤ e.2 ∧ e.2 ≤ S x (Fintype.card V + 2 - e.1) := by
    intro e he
    simp only [hT, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨ym_nn φ hx _, F3⟩
    · exact ⟨ym_nn φ hx _, F4⟩
    · exact ⟨ym_nn φ hx _, F5⟩
    · exact ⟨ym_nn φ hx _, F6⟩
  have tl : ∀ e ∈ T, 0 ≤ e.2 ∧ (e.1 % 2 = 0 → e.2 ≤ S x (Fintype.card V - 2)) := by
    intro e he
    refine ⟨(tb e he).1, fun ev => (tb e he).2.trans ?_⟩
    have : 4 ≤ e.1 ∧ e.1 ≤ Fintype.card V := by
      simp only [hT, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · have := C3.le φ
        exact ⟨by dsimp only; omega, this⟩
      · have := C4.le φ
        exact ⟨by dsimp only; omega, this⟩
      · have := C5.le φ
        exact ⟨by dsimp only; omega, this⟩
      · have := C6.le φ
        exact ⟨by dsimp only; omega, this⟩
    exact S_mono hx (by omega) (by omega)
  have H0 : m G x univ ≤ S x (Fintype.card V + 2) + S x l * S x (Fintype.card V + 2 - l) + 2 * S x (Fintype.card V)
      + S x 4 * S x (Fintype.card V - 4) := k13_H0 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8 φ hP x hx l hl
  have e := re_sum (m G x univ) T
  have up := list_up (fun c => S x (Fintype.card V + 2 - c)) T tb
  have im := list_im (fun c => S x (Fintype.card V + 2 - c)) T tb
  have pu := pair_up (a + b) (c + d) y1 y2 z p1 p2 pz B1 B2
  have pim := pair_im (a + b) (c + d) y1 y2 z p1 p2 pz B1 B2
  have wre : (W G univ x).re = m G x univ + (T.map fun c => (f2 c.1 - BicLeaf.h0 c.1) * c.2).sum +
      ((f2 (a + b) - BicLeaf.h0 (a + b)) * y1 + (f2 (c + d) - BicLeaf.h0 (c + d)) * y2 +
        (4 * om (a + b) * om (c + d)).re * z) := by
    rw [hW, Complex.add_re, e.1, Complex.add_re, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal,
      Complex.re_mul_ofReal, om_two_re, om_two_re]
  have wim : (W G univ x).im = (T.map fun c => (2 * om c.1).im * c.2).sum +
      ((2 * om (a + b)).im * y1 + (2 * om (c + d)).im * y2 + (4 * om (a + b) * om (c + d)).im * z) := by
    rw [hW, Complex.add_im, e.2, Complex.add_im, Complex.add_im, Complex.im_mul_ofReal, Complex.im_mul_ofReal,
      Complex.im_mul_ofReal]
  have cycA : (([a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q].map
      fun c => f2 c * S x (Fintype.card V + 2 - c)).sum) = f2 (a + b) * S x (Fintype.card V + 2 - (a + b)) +
      f2 (c + d) * S x (Fintype.card V + 2 - (c + d)) +
      ((T.map Prod.fst).map fun c => f2 c * S x (Fintype.card V + 2 - c)).sum := by
    simp only [hT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have cycB : (([a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q].map
      fun c => g2 c * S x (Fintype.card V + 2 - c)).sum) = g2 (a + b) * S x (Fintype.card V + 2 - (a + b)) +
      g2 (c + d) * S x (Fintype.card V + 2 - (c + d)) +
      ((T.map Prod.fst).map fun c => g2 c * S x (Fintype.card V + 2 - c)).sum := by
    simp only [hT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have nn : 0 ≤ ((T.map Prod.fst).map fun c => f2 c * S x (Fintype.card V + 2 - c)).sum := List.sum_nonneg fun v hv => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
    exact mul_nonneg (BicLeaf.f2_nn _) (S_nn hx _)
  have swap : Fintype.card V + 2 - (c + d) - (a + b) = Fintype.card V + 2 - (a + b) - (c + d) := by omega
  rw [swap] at U2
  set Z := S x (Fintype.card V + 2 - (a + b) - (c + d)) with hZ
  have Znn : 0 ≤ Z := S_nn hx _
  have m1 := mul_le_mul_of_nonneg_left U1 (BicLeaf.f2_nn (a + b))
  have m2 := mul_le_mul_of_nonneg_left U2 (BicLeaf.f2_nn (c + d))
  have m3 := mul_le_mul_of_nonneg_left U1 (BicLeaf.g2_nn (a + b))
  have m4 := mul_le_mul_of_nonneg_left U2 (BicLeaf.g2_nn (c + d))
  have delta : 0 ≤ (if (a + b + (c + d)) % 4 = 2 then 0 else g2 (a + b) * g2 (c + d)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (BicLeaf.g2_nn _) (BicLeaf.g2_nn _)
  have m5 := mul_le_mul_of_nonneg_left U12 (add_nonneg (mul_nonneg (BicLeaf.f2_nn (a + b)) (BicLeaf.f2_nn (c + d))) delta)
  have m6 := mul_le_mul_of_nonneg_left U12 (add_nonneg (mul_nonneg (BicLeaf.f2_nn (a + b)) (BicLeaf.g2_nn (c + d)))
    (mul_nonneg (BicLeaf.g2_nn (a + b)) (BicLeaf.f2_nn (c + d))))
  simp only [conA, conB, List.map_cons (l := []), List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [cycA, cycB, ← hZ]
  have disnn : 0 ≤ (f2 (a + b) * S x (c + d) + f2 (c + d) * S x (a + b) + f2 (a + b) * f2 (c + d)
      + if (a + b + (c + d)) % 4 = 2 then 0 else g2 (a + b) * g2 (c + d)) * Z := by
    refine mul_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) delta) Znn
    · exact mul_nonneg (BicLeaf.f2_nn _) (S_nn hx _)
    · exact mul_nonneg (BicLeaf.f2_nn _) (S_nn hx _)
    · exact mul_nonneg (BicLeaf.f2_nn _) (BicLeaf.f2_nn _)
  have s1nn := mul_nonneg (BicLeaf.f2_nn (a + b)) (S_nn hx (Fintype.card V + 2 - (a + b)))
  have s2nn := mul_nonneg (BicLeaf.f2_nn (c + d)) (S_nn hx (Fintype.card V + 2 - (c + d)))
  have lS := mul_nonneg (S_nn hx l) (S_nn hx (Fintype.card V + 2 - l))
  have up' : (W G univ x).re ≤ m G x univ +
      ((T.map Prod.fst).map fun c => f2 c * S x (Fintype.card V + 2 - c)).sum +
      (f2 (a + b) * y1 + f2 (c + d) * y2 + (f2 (a + b) * f2 (c + d) +
        if (a + b + (c + d)) % 4 = 2 then 0 else g2 (a + b) * g2 (c + d)) * z) := by
    rw [wre]
    linarith
  refine ⟨abs_le.2 ⟨?_, by linarith⟩, ?_⟩
  swap
  · rw [wim]
    refine (abs_add_le _ _).trans ?_
    linarith
  have low : -(W G univ x).re ≤ 4 * S x (Fintype.card V - 2) ∨ 0 ≤ (W G univ x).re := k13_low a b c d p q h1 h2 h3 h4 h5 h6 h7 h8 φ hP x hx
  rcases low with low | low
  swap
  · have := S_nn hx (Fintype.card V + 2)
    have := S_nn hx (Fintype.card V)
    have := mul_nonneg (S_nn hx 4) (S_nn hx (Fintype.card V - 4))
    linarith
  have := S_low hx n4
  linarith
end
section
variable {V : Type} [DecidableEq V]
theorem peel_res (G : SimpleGraph V) (K T0 : Finset V) {T : Finset V} (h : Peel G K T) (hT : T ⊆ T0) :
    Peel (G.comap (Subtype.val : {v // v ∈ T0} → V)) (K.subtype (· ∈ T0)) (T.subtype (· ∈ T0)) := by
  induction h with
  | base => exact Peel.base
  | @add T w _ hw huniq ih =>
    have hw0 : w ∈ T0 := hT (mem_insert_self _ _)
    have e : (insert w T).subtype (· ∈ T0) = insert ⟨w, hw0⟩ (T.subtype (· ∈ T0)) := by
      ext v
      rw [mem_subtype, mem_insert, mem_insert, mem_subtype, Subtype.ext_iff]
    rw [e]
    refine Peel.add _ (ih ((subset_insert _ _).trans hT)) (by rwa [mem_subtype]) (fun u hu v hv h1 h2 => ?_)
    rw [mem_subtype] at hu hv
    exact Subtype.ext (huniq u.1 hu v.1 hv h1 h2)
theorem restrict {U : Type} [Fintype U] [DecidableEq U] {M : SimpleGraph U} (G : SimpleGraph V) (K T : Finset V)
    (φ : M ↪g G) (hK : rng φ = K) (hP : Peel G K T) :
    ∃ ψ : M ↪g G.comap (Subtype.val : {v // v ∈ T} → V),
      Peel (G.comap (Subtype.val : {v // v ∈ T} → V)) (rng ψ) univ := by
  have KT : K ⊆ T := BicW.peel_le G hP
  have mem : ∀ u, φ u ∈ T := fun u => KT (hK ▸ mem_map.2 ⟨u, mem_univ _, rfl⟩)
  let ψ : M ↪g G.comap (Subtype.val : {v // v ∈ T} → V) :=
    { toFun := fun u => ⟨φ u, mem u⟩
      inj' := fun a b h => φ.injective (congrArg Subtype.val h)
      map_rel_iff' := fun {a b} => φ.map_adj_iff }
  refine ⟨ψ, ?_⟩
  have e1 : rng ψ = K.subtype (· ∈ T) := by
    ext v
    rw [mem_subtype, ← hK, mem_map, mem_map]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    exact Subtype.ext_iff
  have e2 : T.subtype (· ∈ T) = univ := by
    ext v
    simp [v.2]
  rw [e1, ← e2]
  exact peel_res G K T hP Subset.rfl
theorem lCon : LCon := by
  intro V _ G K T cyc dis hC hP l hl hmin x hx
  set H := G.comap (Subtype.val : {v // v ∈ T} → V) with hH
  let ι : H ↪g G :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := Iff.rfl }
  have hW : W G T x = W H univ x := by
    have e : (univ : Finset {v // v ∈ T}).map ι.toEmbedding = T := by
      ext v
      rw [mem_map]
      exact ⟨fun ⟨u, _, h⟩ => h ▸ u.2, fun h => ⟨⟨v, h⟩, mem_univ _, rfl⟩⟩
    have := BicW.wEmb _ _ H G ι univ x
    rwa [e] at this
  have hc : Fintype.card {v // v ∈ T} = T.card := Fintype.card_coe T
  rw [hW, ← hc]
  cases hC with
  | th4 a b c d h1 h2 h3 h4 h5 φ hr =>
    obtain ⟨ψ, hψ⟩ := restrict G K T φ hr hP
    exact th4_bound a b c d h1 h2 h3 h4 h5 ψ hψ l hl hmin x hx
  | k9 a b c d p h1 h2 h3 h4 h5 h6 h7 φ hr =>
    obtain ⟨ψ, hψ⟩ := restrict G K T φ hr hP
    exact k9_bound a b c d p h1 h2 h3 h4 h5 h6 h7 ψ hψ l hl x hx
  | k13 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8 φ hr =>
    obtain ⟨ψ, hψ⟩ := restrict G K T φ hr hP
    exact k13_bound a b c d p q h1 h2 h3 h4 h5 h6 h7 h8 ψ hψ l hl x hx
  | k14 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 φ hr =>
    obtain ⟨ψ, hψ⟩ := restrict G K T φ hr hP
    exact k14_bound l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 ψ hψ l hl hmin x hx
end
end Tri.TriCon

end

section

namespace Bic.BicEven
open Bic
theorem mono {x : ℝ} (hx : 0 < x) (j k : ℕ) : S x j ≤ S x (j + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ih ?_
    rw [show j + 2 * (k + 1) = (j + 2 * k) + 2 by ring, S_rec]
    have := mul_nonneg hx.le (S_nn hx (j + 2 * k + 1))
    linarith
theorem mono' {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i ≤ j) (hp : (j - i) % 2 = 0) : S x i ≤ S x j := by
  have := mono hx i ((j - i) / 2)
  rwa [show i + 2 * ((j - i) / 2) = j by omega] at this
theorem red (x : ℝ) (a b : ℕ) :
    S x (a + 3) * S x (b + 3) + S x (a + b + 2) = S x (a + b + 4) + S x (a + 1) * S x (b + 1) := by
  have h1 := S_add x (a + 1) (b + 1)
  have h2 := S_add x a b
  rw [show a + 1 + (b + 1) + 2 = a + b + 4 by ring, show a + 1 + 2 = a + 3 by ring, show b + 1 + 2 = b + 3 by ring,
    show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at h1
  linarith
theorem xS {x : ℝ} (hx : 0 < x) (j : ℕ) : x * S x (j + 1) ≤ S x (j + 2) := by
  rw [S_rec]; linarith [S_nn hx j]
theorem prod_le {x : ℝ} (hx : 0 < x) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : S x a * S x b ≤ S x (a + b - 2) := by
  obtain ⟨p, rfl⟩ : ∃ p, a = p + 2 := ⟨a - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = q + 2 := ⟨b - 2, by omega⟩
  rw [show p + 2 + (q + 2) - 2 = p + q + 2 by omega, S_add]
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  linarith
theorem S4_eq (x : ℝ) : S x 4 = x ^ 2 + 1 := by
  rw [S_rec, S_three, S_two]; ring
theorem three_le {x : ℝ} (hx : 0 < x) (j : ℕ) (hj : 3 ≤ j) : S x 3 * S x j ≤ S x 4 * S x (j - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 3 := ⟨j - 3, by omega⟩
  rw [show p + 3 - 1 = p + 2 by omega, S_three, S4_eq, show p + 3 = (p + 1) + 2 by ring, S_rec]
  have := mul_le_mul_of_nonneg_left (xS hx p) (le_refl (1 : ℝ) |>.trans' zero_le_one)
  nlinarith [xS hx p]
theorem Q4le {x : ℝ} (hx : 0 < x) (k j M : ℕ) (hk : 3 ≤ k) (hj : 3 ≤ j) (hM : M + 4 = k + j) :
    S x k * S x j ≤ S x 4 * S x M := by
  by_cases h3 : k = 3
  · subst h3
    rw [show M = j - 1 by omega]; exact three_le hx j hj
  by_cases h3' : j = 3
  · subst h3'
    rw [show M = k - 1 by omega, mul_comm]; exact three_le hx k hk
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 4 := ⟨k - 4, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 4 := ⟨j - 4, by omega⟩
  obtain rfl : M = p + q + 4 := by omega
  have h1 := red x (p + 1) (q + 1)
  have h2 := red x 1 (p + q + 1)
  have h3 := S_add x p q
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  rw [show p + 1 + 3 = p + 4 by ring, show q + 1 + 3 = q + 4 by ring,
    show p + 1 + (q + 1) + 2 = p + q + 4 by ring, show p + 1 + (q + 1) + 4 = p + q + 6 by ring,
    show p + 1 + 1 = p + 2 by ring, show q + 1 + 1 = q + 2 by ring] at h1
  rw [show 1 + 3 = 4 by rfl, show p + q + 1 + 3 = p + q + 4 by ring, show 1 + (p + q + 1) + 2 = p + q + 4 by ring,
    show 1 + (p + q + 1) + 4 = p + q + 6 by ring, show 1 + 1 = 2 by rfl,
    show p + q + 1 + 1 = p + q + 2 by ring, S_two] at h2
  linarith
end Bic.BicEven

end

section

namespace Bic.BicOdd
open Bic
theorem qe {x : ℝ} (hx : 0 < x) (c d : ℕ) : ∀ j,
    S x (c + 2 * j + 2) * S x (d + 2 * j + 2) ≤ S x (2 * j + 2) * S x (c + d + 2 * j + 2)
  | 0 => by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    rw [S_two, one_mul, S_add]
    have := mul_nonneg (S_nn hx (c + 1)) (S_nn hx (d + 1))
    linarith
  | (j + 1) => by
    have ih := qe hx c d j
    have h1 := S_add x (c + 2 * j + 2) (d + 2 * j + 2)
    have h2 := S_add x (c + 2 * j + 1) (d + 2 * j + 1)
    have h3 := S_add x (2 * j + 2) (c + d + 2 * j + 2)
    have h4 := S_add x (2 * j + 1) (c + d + 2 * j + 1)
    ring_nf at ih h1 h2 h3 h4 ⊢
    linarith
theorem qo {x : ℝ} (hx : 0 < x) (c d : ℕ) : ∀ j,
    S x (2 * j + 3) * S x (c + d + 2 * j + 3) ≤ S x (c + 2 * j + 3) * S x (d + 2 * j + 3)
  | 0 => by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    have h1 := S_add x (c + 1) (d + 1)
    have h2 := S_add x c d
    have h3 := S_rec x (c + d + 2)
    have h4 : S x (c + d + 2) ≥ S x (c + 2) * S x (d + 2) := by
      have := mul_nonneg (S_nn hx (c + 1)) (S_nn hx (d + 1))
      linarith
    rw [S_three]
    ring_nf at h1 h3 h4 ⊢
    linarith
  | (j + 1) => by
    have ih := qo hx c d j
    have h1 := S_add x (c + 2 * j + 3) (d + 2 * j + 3)
    have h2 := S_add x (c + 2 * j + 2) (d + 2 * j + 2)
    have h3 := S_add x (2 * j + 3) (c + d + 2 * j + 3)
    have h4 := S_add x (2 * j + 2) (c + d + 2 * j + 2)
    ring_nf at ih h1 h2 h3 h4 ⊢
    linarith
theorem q4 {x : ℝ} (hx : 0 < x) (a b m : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hm : m + 4 = a + b) :
    S x a * S x b ≤ S x 4 * S x m := by
  have key : ∀ a b m : ℕ, 3 ≤ a → a ≤ b → m + 4 = a + b → S x a * S x b ≤ S x 4 * S x m := by
    intro a b m ha hab hm
    by_cases h : 4 ≤ a
    · have := qe hx (a - 4) (b - 4) 1
      rwa [show a - 4 + 2 * 1 + 2 = a by omega, show b - 4 + 2 * 1 + 2 = b by omega,
        show a - 4 + (b - 4) + 2 * 1 + 2 = m by omega] at this
    · obtain rfl : a = 3 := by omega
      by_cases h4 : 4 ≤ b
      · have := qo hx 1 (b - 4) 0
        rw [show 1 + (b - 4) + 2 * 0 + 3 = b by omega, show 1 + 2 * 0 + 3 = 4 by omega,
          show b - 4 + 2 * 0 + 3 = m by omega, show 2 * 0 + 3 = 3 by omega] at this
        exact this
      · obtain rfl : b = 3 := by omega
        obtain rfl : m = 2 := by omega
        have e : S x 4 = x * x + 1 := by rw [S_rec, S_three, S_two]
        rw [e, S_two, S_three]
        linarith
  rcases Nat.le_total a b with h | h
  · exact key a b m ha h hm
  · rw [mul_comm]
    exact key b a m hb h (by omega)
end Bic.BicOdd

end

section

namespace Tri.TriStep
open Bic Tri
theorem S_odd_lt {x : ℝ} (hx : 0 < x) : ∀ i, S x (2 * i + 1) < S x (2 * i + 2)
  | 0 => by simp [S]
  | (i + 1) => by
    have ih := S_odd_lt hx i
    have h0 : 0 ≤ S x (2 * i + 1) := S_nn hx _
    have e1 : S x (2 * i + 3) = x * S x (2 * i + 2) + S x (2 * i + 1) := S_rec x (2 * i + 1)
    have e2 : S x (2 * i + 4) = x * S x (2 * i + 3) + S x (2 * i + 2) := S_rec x (2 * i + 2)
    rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring, show 2 * (i + 1) + 2 = 2 * i + 4 by ring, e2, e1]
    generalize S x (2 * i + 2) = s at *
    generalize S x (2 * i + 1) = t at *
    have hs : 0 < s := lt_of_le_of_lt h0 ih
    rcases le_or_gt 1 x with h | h
    · have p1 : 0 ≤ (x - 1) * t := mul_nonneg (by linarith) h0
      have p2 : 0 < (x * (x - 1) + 1) * s := mul_pos (by nlinarith) hs
      nlinarith
    · have p1 : 0 ≤ (1 - x) * (s - t) := mul_nonneg (by linarith) (by linarith)
      have p2 : 0 < x ^ 2 * s := mul_pos (by positivity) hs
      nlinarith
theorem Rec_shift_eq {x : ℝ} {m : ℕ} {g : ℕ → ℝ} (hg : Rec x m g) (i : ℕ) :
    g (m + i) = S x (i + 1) * g (m + 1) + S x i * g m := by
  have key : ∀ i, g (m + i) = S x (i + 1) * g (m + 1) + S x i * g m ∧
      g (m + (i + 1)) = S x (i + 2) * g (m + 1) + S x (i + 1) * g m := by
    intro i
    induction i with
    | zero => constructor <;> simp [S]
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + (i + 1 + 1) = (m + i) + 2 by ring, hg (m + i) (by omega),
        show m + i + 1 = m + (i + 1) by ring, ih.1, ih.2,
        show S x (i + 1 + 2) = x * S x (i + 2) + S x (i + 1) from S_rec x (i + 1),
        show S x (i + 1 + 1) = x * S x (i + 1) + S x i from S_rec x i]
      ring
  exact (key i).1
theorem cone2 {x p q : ℝ} (hx : 0 < x) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) {m : ℕ} {f a b : ℕ → ℝ} (hf : Rec x m f)
    (ha : Rec x m a) (hb : Rec x m b) (F0 : 0 ≤ f m) (F1 : 0 ≤ (x + 1) * f (m + 1) + f m)
    (h0 : q * (a m ^ 2 + b m ^ 2) ≤ p * f m ^ 2)
    (h1 : q * (((x + 1) * a (m + 1) + a m) ^ 2 + ((x + 1) * b (m + 1) + b m) ^ 2) ≤ p * ((x + 1) * f (m + 1) + f m) ^ 2)
    (n : ℕ) (hn : m ≤ n) (hp : (n - m) % 2 = 0) :
    q * (a n ^ 2 + b n ^ 2) ≤ p * f n ^ 2 ∧
      (q * (a m ^ 2 + b m ^ 2) < p * f m ^ 2 →
        q * (((x + 1) * a (m + 1) + a m) ^ 2 + ((x + 1) * b (m + 1) + b m) ^ 2) < p * ((x + 1) * f (m + 1) + f m) ^ 2 →
        q * (a n ^ 2 + b n ^ 2) < p * f n ^ 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = m + 2 * j := ⟨(n - m) / 2, by omega⟩
  have hα : 0 ≤ S x (2 * j + 1) := S_nn hx _
  have hβ : 0 < (x + 1) * S x (2 * j) - S x (2 * j + 1) := by
    cases j with
    | zero => simp [S]; linarith
    | succ k =>
      have h := S_odd_lt hx k
      have e : S x (2 * k + 3) = x * S x (2 * k + 2) + S x (2 * k + 1) := S_rec x (2 * k + 1)
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring, e]
      linarith
  have key : ∀ g : ℕ → ℝ, Rec x m g → (x + 1) * g (m + 2 * j)
      = S x (2 * j + 1) * ((x + 1) * g (m + 1) + g m) + ((x + 1) * S x (2 * j) - S x (2 * j + 1)) * g m := by
    intro g hg
    rw [Rec_shift_eq hg (2 * j)]
    ring
  have kf := key f hf
  have ka := key a ha
  have kb := key b hb
  generalize S x (2 * j + 1) = α at *
  generalize (x + 1) * S x (2 * j) - α = β at *
  generalize (x + 1) * f (m + 1) + f m = f1 at *
  generalize (x + 1) * a (m + 1) + a m = a1 at *
  generalize (x + 1) * b (m + 1) + b m = b1 at *
  have hx1 : 0 < (x + 1) ^ 2 := by positivity
  have hpf : 0 ≤ p * (f1 * f m) := mul_nonneg hp0 (mul_nonneg F1 F0)
  have cross : q * (a1 * a m + b1 * b m) ≤ p * (f1 * f m) := by
    have cs : (a1 * a m + b1 * b m) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) * (a m ^ 2 + b m ^ 2) := by
      nlinarith [sq_nonneg (a1 * b m - b1 * a m)]
    have s1 : (q * (a1 * a m + b1 * b m)) ^ 2 ≤ (q * (a1 ^ 2 + b1 ^ 2)) * (q * (a m ^ 2 + b m ^ 2)) := by
      have := mul_le_mul_of_nonneg_left cs (sq_nonneg q)
      linear_combination this
    have s2 : (q * (a1 ^ 2 + b1 ^ 2)) * (q * (a m ^ 2 + b m ^ 2)) ≤ (p * f1 ^ 2) * (p * f m ^ 2) :=
      mul_le_mul h1 h0 (by positivity) (mul_nonneg hp0 (sq_nonneg _))
    have s3 : (q * (a1 * a m + b1 * b m)) ^ 2 ≤ (p * (f1 * f m)) ^ 2 := by linear_combination s1 + s2
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq s3 hpf)
  have e : (x + 1) ^ 2 * (p * f (m + 2 * j) ^ 2 - q * (a (m + 2 * j) ^ 2 + b (m + 2 * j) ^ 2))
      = α ^ 2 * (p * f1 ^ 2 - q * (a1 ^ 2 + b1 ^ 2)) + 2 * α * β * (p * (f1 * f m) - q * (a1 * a m + b1 * b m))
        + β ^ 2 * (p * f m ^ 2 - q * (a m ^ 2 + b m ^ 2)) := by
    linear_combination (p * ((x + 1) * f (m + 2 * j) + α * f1 + β * f m)) * kf
      - (q * ((x + 1) * a (m + 2 * j) + α * a1 + β * a m)) * ka
      - (q * ((x + 1) * b (m + 2 * j) + α * b1 + β * b m)) * kb
  have n1 : 0 ≤ α ^ 2 * (p * f1 ^ 2 - q * (a1 ^ 2 + b1 ^ 2)) := mul_nonneg (sq_nonneg _) (by linarith)
  have n2 : 0 ≤ 2 * α * β * (p * (f1 * f m) - q * (a1 * a m + b1 * b m)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα) hβ.le) (by linarith)
  have n3 : 0 ≤ β ^ 2 * (p * f m ^ 2 - q * (a m ^ 2 + b m ^ 2)) := mul_nonneg (sq_nonneg _) (by linarith)
  constructor
  · have := nonneg_of_mul_nonneg_right (le_of_le_of_eq (add_nonneg (add_nonneg n1 n2) n3) e.symm) hx1
    linarith
  · intro s0 _
    have n3' : 0 < β ^ 2 * (p * f m ^ 2 - q * (a m ^ 2 + b m ^ 2)) := mul_pos (pow_pos hβ 2) (by linarith)
    have := pos_of_mul_pos_right (lt_of_lt_of_eq (add_pos_of_nonneg_of_pos (add_nonneg n1 n2) n3') e.symm) hx1.le
    linarith
def RecF (m : ℕ) (A : ℕ → ℝ → ℝ) : Prop := ∀ x : ℝ, Rec x m (fun n => A n x)
theorem rS {m a b : ℕ} (h : b ≤ m + a) : RecF m (fun n x => S x (n + a - b)) := by
  intro x j hj
  simp only
  rw [show j + 2 + a - b = (j + a - b) + 2 by omega, show j + 1 + a - b = (j + a - b) + 1 by omega, S_rec]
theorem rSp {m a : ℕ} : RecF m (fun n x => S x (n + a)) := fun x => Rec_S' x m a
theorem rSm {m b : ℕ} (h : b ≤ m) : RecF m (fun n x => S x (n - b)) := fun x => Rec_S x h
theorem rAdd {m : ℕ} {A B : ℕ → ℝ → ℝ} (hA : RecF m A) (hB : RecF m B) : RecF m (fun n x => A n x + B n x) :=
  fun x => (hA x).add (hB x)
theorem rMul {m : ℕ} {A : ℕ → ℝ → ℝ} (c : ℝ → ℝ) (hA : RecF m A) : RecF m (fun n x => c x * A n x) :=
  fun x => (hA x).mul (c x)
theorem rF {m : ℕ} (h : 18 ≤ m) : RecF m Tri.F := by
  have a : ∀ k, k ≤ 18 → RecF m (fun n x => S x (n - k)) := fun k hk => rSm (le_trans hk h)
  have e : Tri.F = fun n x => S x (n + 2) + (3 * (S x 6 + 2)) * S x (n - 4) + (3 * (S x 6 + 2) ^ 2) * S x (n - 10)
      + (S x 6 + 2) ^ 3 * S x (n - 16) + (-(S x 7 ^ 2)) * S x (n - 12) + (-(S x 7 ^ 2 * (S x 6 + 2))) * S x (n - 18) := by
    funext n x
    unfold Tri.F
    ring
  rw [e]
  exact rAdd (rAdd (rAdd (rAdd (rAdd rSp (rMul (fun x => 3 * (S x 6 + 2)) (a 4 (by omega))))
    (rMul (fun x => 3 * (S x 6 + 2) ^ 2) (a 10 (by omega)))) (rMul (fun x => (S x 6 + 2) ^ 3) (a 16 (by omega))))
    (rMul (fun x => -(S x 7 ^ 2)) (a 12 (by omega)))) (rMul (fun x => -(S x 7 ^ 2 * (S x 6 + 2))) (a 18 le_rfl))
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * ev p x
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q => (a + b) :: padd p q
def psm (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: psm c p
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (psm a q) (0 :: pmul p q)
def psub (p q : List ℤ) : List ℤ := padd p (psm (-1) q)
@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (c : ℤ) (p : List ℤ) (x : ℝ) : ev (c :: p) x = (c : ℝ) + x * ev p x := rfl
theorem ev_add (x : ℝ) : ∀ p q, ev (padd p q) x = ev p x + ev q x
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by
    simp only [padd, ev_cons, ev_add x p q]
    push_cast
    ring
theorem ev_sm (x : ℝ) (c : ℤ) : ∀ p, ev (psm c p) x = (c : ℝ) * ev p x
  | [] => by simp [psm]
  | a :: p => by
    simp only [psm, ev_cons, ev_sm x c p]
    push_cast
    ring
theorem ev_mul (x : ℝ) (q : List ℤ) : ∀ p, ev (pmul p q) x = ev p x * ev q x
  | [] => by simp [pmul]
  | a :: p => by
    simp only [pmul, ev_add, ev_sm, ev_cons, ev_mul x q p]
    push_cast
    ring
theorem ev_sub (x : ℝ) (p q : List ℤ) : ev (psub p q) x = ev p x - ev q x := by
  rw [psub, ev_add, ev_sm]
  push_cast
  ring
def SpP : ℕ → List ℤ × List ℤ
  | 0 => ([1], [])
  | n + 1 => ((SpP n).2, padd (0 :: (SpP n).2) (SpP n).1)
def Sp (n : ℕ) : List ℤ := (SpP n).1
theorem ev_SpP (x : ℝ) : ∀ n, ev (SpP n).1 x = S x n ∧ ev (SpP n).2 x = S x (n + 1)
  | 0 => by simp [SpP, S]
  | n + 1 => by
    have ih := ev_SpP x n
    refine ⟨ih.2, ?_⟩
    simp only [SpP, ev_add, ev_cons, ih.1, ih.2]
    rw [show n + 1 + 1 = n + 2 by ring, S_rec]
    push_cast
    ring
theorem ev_Sp (x : ℝ) (n : ℕ) : ev (Sp n) x = S x n := (ev_SpP x n).1
def Poly (A : ℕ → ℝ → ℝ) (P : ℕ → List ℤ) : Prop := ∀ n x, A n x = ev (P n) x
def FP (n : ℕ) : List ℤ :=
  let z := padd (Sp 6) [2]
  let s := pmul (Sp 7) (Sp 7)
  psub (padd (padd (padd (Sp (n + 2)) (pmul (psm 3 z) (Sp (n - 4)))) (pmul (psm 3 (pmul z z)) (Sp (n - 10))))
      (pmul (pmul z (pmul z z)) (Sp (n - 16))))
    (pmul s (padd (Sp (n - 12)) (pmul z (Sp (n - 18)))))
theorem ev_F : Poly Tri.F FP := by
  intro n x
  have h2 : ev [2] x = 2 := by simp
  simp only [Tri.F, FP, ev_sub, ev_add, ev_mul, ev_sm, ev_Sp, h2]
  push_cast
  ring
def pnn : List ℤ → Bool
  | [] => true
  | .ofNat _ :: p => pnn p
  | .negSucc _ :: _ => false
def ppow : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => padd (ppow k) (0 :: ppow k)
def pshift : List ℤ → List ℤ
  | [] => []
  | a :: p => padd [a] (pmul [2, 1] (pshift p))
def pmob : List ℤ → List ℤ
  | [] => []
  | a :: p => padd (psm a (ppow p.length)) (0 :: psm 2 (pmob p))
def reg : ℕ → List ℤ → List ℤ
  | 0, p => p
  | 1, p => pshift p
  | _, p => pmob p
def Dom : ℕ → ℝ → Prop
  | 0, x => 0 < x
  | 1, x => 2 ≤ x
  | _, x => 0 < x ∧ x < 2
def ok (r k : ℕ) (p : List ℤ) : Bool := pnn (pmul (ppow k) (reg r p))
theorem Dom_pos : ∀ {r : ℕ} {x : ℝ}, Dom r x → 0 < x
  | 0, _, h => h
  | 1, x, h => lt_of_lt_of_le (by norm_num) (show (2 : ℝ) ≤ x from h)
  | _ + 2, _, h => h.1
theorem ev_nn {x : ℝ} (hx : 0 ≤ x) : ∀ p, pnn p = true → 0 ≤ ev p x
  | [], _ => le_rfl
  | .ofNat c :: p, h => by
    have := ev_nn hx p h
    simp only [ev_cons, Int.ofNat_eq_natCast, Int.cast_natCast]
    positivity
  | .negSucc _ :: _, h => by simp [pnn] at h
theorem ev_ppow (x : ℝ) : ∀ k, ev (ppow k) x = (1 + x) ^ k
  | 0 => by simp [ppow]
  | k + 1 => by
    simp only [ppow, ev_add, ev_cons, ev_ppow x k]
    push_cast
    ring
theorem ev_pshift (y : ℝ) : ∀ p, ev (pshift p) y = ev p (y + 2)
  | [] => rfl
  | a :: p => by
    simp only [pshift, ev_add, ev_mul, ev_cons, ev_nil, ev_pshift y p]
    push_cast
    ring
theorem ev_pmob {y : ℝ} (hy : 0 ≤ y) : ∀ p, ev (pmob p) y * (1 + y) = (1 + y) ^ p.length * ev p (2 * y / (1 + y))
  | [] => by simp [pmob]
  | a :: p => by
    have h1 : (1 + y) ≠ 0 := by positivity
    have e : 2 * y / (1 + y) * (1 + y) = 2 * y := div_mul_cancel₀ _ h1
    have ih := ev_pmob hy p
    simp only [pmob, ev_add, ev_sm, ev_cons, ev_ppow, List.length_cons]
    generalize 2 * y / (1 + y) = z at *
    have ih2 : 2 * y * (ev (pmob p) y * (1 + y)) = 2 * y * ((1 + y) ^ p.length * ev p z) := by rw [ih]
    push_cast
    linear_combination ih2 - (1 + y) ^ p.length * ev p z * e
theorem ok_nn {r k : ℕ} {p : List ℤ} (h : ok r k p = true) {x : ℝ} (hx : Dom r x) : 0 ≤ ev p x := by
  have key : ∀ y : ℝ, 0 ≤ y → 0 ≤ ev (reg r p) y := by
    intro y hy
    have h1 := ev_nn hy _ h
    rw [ev_mul, ev_ppow] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  match r, hx, key with
  | 0, hx, key => exact key x (le_of_lt hx)
  | 1, hx, key =>
    have hx' : (2 : ℝ) ≤ x := hx
    have := key (x - 2) (by linarith)
    simp only [reg, ev_pshift, sub_add_cancel] at this
    exact this
  | r + 2, hx, key =>
    have h0 : 0 < x := hx.1
    have h2 : 0 < 2 - x := by have : x < 2 := hx.2; linarith
    obtain ⟨y, hy, e⟩ : ∃ y : ℝ, 0 ≤ y ∧ 2 * y / (1 + y) = x := by
      refine ⟨x / (2 - x), div_nonneg h0.le h2.le, ?_⟩
      have : (2 - x) ≠ 0 := h2.ne'
      have e1 : 1 + x / (2 - x) = 2 / (2 - x) := by field_simp; ring
      rw [e1]
      field_simp
    have h3 := key y hy
    have h4 : 0 ≤ ev (pmob p) y * (1 + y) := mul_nonneg h3 (by positivity)
    rw [ev_pmob hy, e] at h4
    exact nonneg_of_mul_nonneg_right h4 (by positivity)
def sq2 (a b : List ℤ) : List ℤ := padd (pmul a a) (pmul b b)
def form (Wa Wb f a b : List ℤ) : List ℤ := psub (pmul Wa (pmul f f)) (pmul Wb (sq2 a b))
def gen1 (P : ℕ → List ℤ) (m : ℕ) : List ℤ := padd (pmul [1, 1] (P (m + 1))) (P m)
def D0 (PA PB : ℕ → List ℤ) (Wa Wb : List ℤ) (m : ℕ) : List ℤ := form Wa Wb (FP m) (PA m) (PB m)
def D1 (PA PB : ℕ → List ℤ) (Wa Wb : List ℤ) (m : ℕ) : List ℤ := form Wa Wb (gen1 FP m) (gen1 PA m) (gen1 PB m)
theorem ev_gen1 {A : ℕ → ℝ → ℝ} {P : ℕ → List ℤ} (hA : Poly A P) (m : ℕ) (x : ℝ) :
    ev (gen1 P m) x = (x + 1) * A (m + 1) x + A m x := by
  have e : ev [1, 1] x = x + 1 := by simp; ring
  rw [gen1, ev_add, ev_mul, e, ← hA, ← hA]
theorem cone_ineq {A B : ℕ → ℝ → ℝ} {PA PB : ℕ → List ℤ} (hA : Poly A PA) (hB : Poly B PB) {m : ℕ} (hm : 18 ≤ m)
    (rA : RecF m A) (rB : RecF m B) (Wa Wb : List ℤ) (wa : pnn Wa = true) (wb : pnn Wb = true)
    (f0 : pnn (FP m) = true) (f1 : pnn (gen1 FP m) = true) (r k0 k1 : ℕ)
    (c0 : ok r k0 (D0 PA PB Wa Wb m) = true) (c1 : ok r k1 (D1 PA PB Wa Wb m) = true)
    (n : ℕ) (hn : m ≤ n) (hp : (n - m) % 2 = 0) (x : ℝ) (hx : Dom r x) :
    ev Wb x * (A n x ^ 2 + B n x ^ 2) ≤ ev Wa x * Tri.F n x ^ 2 := by
  have hx0 := Dom_pos hx
  have d0 := ok_nn c0 hx
  have d1 := ok_nn c1 hx
  have g0 := ev_nn hx0.le _ f0
  have g1 := ev_nn hx0.le _ f1
  simp only [D0, D1, form, sq2, ev_sub, ev_mul, ev_add, ev_gen1 hA, ev_gen1 hB, ev_gen1 ev_F, ← hA _ x, ← hB _ x,
    ← ev_F _ x] at d0 d1 g0 g1
  refine (cone2 (p := ev Wa x) (q := ev Wb x) hx0 (ev_nn hx0.le _ wa) (ev_nn hx0.le _ wb) (rF hm x) (rA x) (rB x)
    g0 g1 ?_ ?_ n hn hp).1
  · linear_combination d0
  · linear_combination d1
def wp (Q : ℕ) : List ℕ → List ℤ
  | [] => [1]
  | t :: l => pmul [(t : ℤ) * t, 0, (Q : ℤ) * Q] (wp Q l)
theorem ev_wp_prod {Q : ℕ} (hQ : 0 < Q) (x : ℝ) : ∀ l : List ℕ,
    ev (wp Q l) x = ((Q : ℝ) ^ 2) ^ l.length * ∏ i : Fin l.length, (x ^ 2 + ((l[i.val] : ℝ) / Q) ^ 2)
  | [] => by simp [wp]
  | t :: l => by
    have hq : (Q : ℝ) ≠ 0 := by positivity
    have e : (Q : ℝ) ^ 2 * (x ^ 2 + ((t : ℝ) / Q) ^ 2) = (t : ℝ) * t + x * (x * ((Q : ℝ) * Q)) := by
      field_simp
      ring
    rw [wp, ev_mul, ev_wp_prod hQ x l]
    simp only [ev_cons, ev_nil, List.length_cons, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, pow_succ']
    push_cast
    rw [mul_zero, add_zero, zero_add, ← e]
    ring
theorem sum_get (l : List ℕ) : ∑ i : Fin l.length, (l[i.val] : ℝ) = (l.sum : ℝ) := by
  rw [Fin.sum_univ_fun_getElem l (fun t => (t : ℝ)), Nat.cast_list_sum]
theorem beat_of_ineq {n : ℕ} {A B : ℝ → ℝ} (Q : ℕ) (a b : List ℕ) (hQ : 0 < Q) (hl : b.length = a.length)
    (hs : a.sum < b.sum)
    (h : ∀ x : ℝ, 0 < x → ev (wp Q b) x * (A x ^ 2 + B x ^ 2) ≤ ev (wp Q a) x * Tri.F n x ^ 2) : Beat n A B := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine Or.inr ⟨a.length, fun i => (a[i.val] : ℝ) / Q, fun i => (b[i.val]'(by omega) : ℝ) / Q, ?_, ?_⟩
  · have hb : ∑ i : Fin a.length, (b[i.val]'(by omega) : ℝ) = (b.sum : ℝ) := by
      rw [← sum_get b]
      exact Fintype.sum_equiv (finCongr hl.symm) _ _ (fun i => rfl)
    have p : ∀ t : ℕ, |(t : ℝ) / Q| = (t : ℝ) / Q := fun t => abs_of_nonneg (div_nonneg (Nat.cast_nonneg t) hq.le)
    simp only [p, ← Finset.sum_div, sum_get, hb]
    exact div_lt_div_of_pos_right (by exact_mod_cast hs) hq
  · intro x hx
    have hb : ∏ i : Fin a.length, (x ^ 2 + ((b[i.val]'(by omega) : ℝ) / Q) ^ 2)
        = ∏ i : Fin b.length, (x ^ 2 + ((b[i.val] : ℝ) / Q) ^ 2) :=
      Fintype.prod_equiv (finCongr hl.symm) _ _ (fun i => rfl)
    have h1 := h x hx
    rw [ev_wp_prod hQ x a, ev_wp_prod hQ x b, congrArg (((Q : ℝ) ^ 2) ^ ·) hl, mul_assoc, mul_assoc] at h1
    rw [hb]
    exact le_of_mul_le_mul_left h1 (by positivity)
theorem r_sum {α : Type} {m : ℕ} (g : α → ℕ → ℝ → ℝ) : ∀ l : List α, (∀ a ∈ l, RecF m (g a)) →
    RecF m (fun n x => (l.map fun a => g a n x).sum)
  | [], _ => fun x j _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact rAdd (h a (by simp)) (r_sum g l (fun b hb => h b (by simp [hb])))
abbrev Tm := ℤ × List ℕ × ℕ × ℕ
def tm (t : Tm) (n : ℕ) (x : ℝ) : ℝ := (t.1 : ℝ) * (t.2.1.map (S x)).prod * S x (n + 2 - t.2.2.1) * (x ^ 2 - 4) ^ t.2.2.2
def cmp (L : List Tm) (n : ℕ) (x : ℝ) : ℝ := (L.map fun t => tm t n x).sum
def pprod : List ℕ → List ℤ
  | [] => [1]
  | f :: l => pmul (Sp f) (pprod l)
def upow : ℕ → List ℤ
  | 0 => [1]
  | j + 1 => pmul [-4, 0, 1] (upow j)
def tmP (t : Tm) (n : ℕ) : List ℤ := pmul (psm t.1 (pprod t.2.1)) (pmul (Sp (n + 2 - t.2.2.1)) (upow t.2.2.2))
def cmpP : List Tm → ℕ → List ℤ
  | [], _ => []
  | t :: L, n => padd (tmP t n) (cmpP L n)
theorem ev_pprod (x : ℝ) : ∀ l, ev (pprod l) x = (l.map (S x)).prod
  | [] => by simp [pprod]
  | f :: l => by simp only [pprod, ev_mul, ev_Sp, ev_pprod x l, List.map_cons, List.prod_cons]
theorem ev_upow (x : ℝ) : ∀ j, ev (upow j) x = (x ^ 2 - 4) ^ j
  | 0 => by simp [upow]
  | j + 1 => by
    have e : ev [-4, 0, 1] x = x ^ 2 - 4 := by simp; ring
    rw [upow, ev_mul, ev_upow x j, e, pow_succ' (x ^ 2 - 4)]
theorem p_cmp (L : List Tm) : Poly (cmp L) (cmpP L) := by
  intro n x
  induction L with
  | nil => rfl
  | cons t L ih =>
    have e : cmp (t :: L) n x = tm t n x + cmp L n x := by simp [cmp]
    rw [e, ih, cmpP, ev_add, tmP, ev_mul, ev_sm, ev_mul, ev_pprod, ev_Sp, ev_upow, tm]
    ring
theorem r_cmp {m : ℕ} : ∀ L : List Tm, (∀ t ∈ L, t.2.2.1 ≤ m + 2) → RecF m (cmp L) := by
  intro L h
  refine r_sum (fun t n x => tm t n x) L (fun t ht => ?_)
  have e : (fun n x => tm t n x)
      = fun n x => ((t.1 : ℝ) * (t.2.1.map (S x)).prod * (x ^ 2 - 4) ^ t.2.2.2) * S x (n + 2 - t.2.2.1) := by
    funext n x
    unfold tm
    ring
  rw [e]
  exact rMul (fun x => (t.1 : ℝ) * (t.2.1.map (S x)).prod * (x ^ 2 - 4) ^ t.2.2.2) (rS (h t ht))
theorem S_mono {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i ≤ j) (hp : (j - i) % 2 = 0) : S x i ≤ S x j :=
  Bic.BicEven.mono' hx h hp
theorem S_prod_le {x : ℝ} (hx : 0 < x) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : S x a * S x b ≤ S x (a + b - 2) :=
  Bic.BicEven.prod_le hx a b ha hb
theorem Q_le_Q4 {x : ℝ} (hx : 0 < x) {k j M : ℕ} (hk : 3 ≤ k) (hj : j = 1 ∨ 3 ≤ j) (hM : M + 4 = k + j) :
    S x k * S x j ≤ S x 4 * S x M := by
  rcases hj with rfl | hj
  · have e : S x 1 = 0 := by simp [S]
    rw [e, mul_zero]
    exact mul_nonneg (S_nn hx 4) (S_nn hx M)
  · exact Bic.BicEven.Q4le hx k j M hk hj hM
end Tri.TriStep

end

section

namespace Tri.Num3
open Bic Tri Tri.TriStep
def C1_A : List Tm := [(1, [], 0, 0), (1, [3], 3, 0), (2, [], 2, 0), (1, [4], 6, 0)]
def C1_B : List Tm := [(8, [], 3, 0)]
set_option maxRecDepth 20000 in
theorem C1_even_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [607, 607, 607]) x * ((cmp C1_A) n x ^ 2 + (cmp C1_B) n x ^ 2) ≤ ev (wp 1000 [169, 169, 1479]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp C1_A) (p_cmp C1_B) (m := 20) (by omega) (r_cmp (m := 20) C1_A (by decide)) (r_cmp (m := 20) C1_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 6 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem C1_even (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((cmp C1_A) n) ((cmp C1_B) n) :=
  beat_of_ineq 1000 [169, 169, 1479] [607, 607, 607] (by norm_num) rfl (by decide) (C1_even_ineq n hn hp)
set_option maxRecDepth 20000 in
theorem C1_odd_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 699, 699, 699, 2987]) x * ((cmp C1_A) n x ^ 2 + (cmp C1_B) n x ^ 2) ≤ ev (wp 1000 [170, 175, 176, 2276, 2282]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp C1_A) (p_cmp C1_B) (m := 23) (by omega) (r_cmp (m := 23) C1_A (by decide)) (r_cmp (m := 23) C1_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem C1_odd (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((cmp C1_A) n) ((cmp C1_B) n) :=
  beat_of_ineq 1000 [170, 175, 176, 2276, 2282] [0, 699, 699, 699, 2987] (by norm_num) rfl (by decide) (C1_odd_ineq n hn hp)
end Tri.Num3

end

section

namespace Tri.Num3
open Bic Tri Tri.TriStep
def C2_A : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (2, [], 2, 0), (1, [4], 6, 0), (6, [], 6, 0)]
def C2_B : List Tm := [(4, [], 3, 0), (4, [], 5, 0)]
set_option maxRecDepth 20000 in
theorem C2_even_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [795, 795, 2720]) x * ((cmp C2_A) n x ^ 2 + (cmp C2_B) n x ^ 2) ≤ ev (wp 1000 [103, 2102, 2102]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp C2_A) (p_cmp C2_B) (m := 20) (by omega) (r_cmp (m := 20) C2_A (by decide)) (r_cmp (m := 20) C2_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 9 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem C2_even (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((cmp C2_A) n) ((cmp C2_B) n) :=
  beat_of_ineq 1000 [103, 2102, 2102] [795, 795, 2720] (by norm_num) rfl (by decide) (C2_even_ineq n hn hp)
set_option maxRecDepth 20000 in
theorem C2_odd_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 649, 650, 650, 2525]) x * ((cmp C2_A) n x ^ 2 + (cmp C2_B) n x ^ 2) ≤ ev (wp 1000 [70, 257, 257, 1942, 1944]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp C2_A) (p_cmp C2_B) (m := 23) (by omega) (r_cmp (m := 23) C2_A (by decide)) (r_cmp (m := 23) C2_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 14 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem C2_odd (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((cmp C2_A) n) ((cmp C2_B) n) :=
  beat_of_ineq 1000 [70, 257, 257, 1942, 1944] [0, 649, 650, 650, 2525] (by norm_num) rfl (by decide) (C2_odd_ineq n hn hp)
end Tri.Num3

end

section

namespace Tri.Num3
open Bic Tri Tri.TriStep
def Cbip_A : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (2, [], 2, 0), (1, [4], 6, 0), (12, [], 6, 0)]
def Cbip_B : List Tm := []
set_option maxRecDepth 20000 in
theorem Cbip_even_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [737, 737, 2475]) x * ((cmp Cbip_A) n x ^ 2 + (cmp Cbip_B) n x ^ 2) ≤ ev (wp 1000 [120, 1913, 1913]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp Cbip_A) (p_cmp Cbip_B) (m := 20) (by omega) (r_cmp (m := 20) Cbip_A (by decide)) (r_cmp (m := 20) Cbip_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 8 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem Cbip_even (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((cmp Cbip_A) n) ((cmp Cbip_B) n) :=
  beat_of_ineq 1000 [120, 1913, 1913] [737, 737, 2475] (by norm_num) rfl (by decide) (Cbip_even_ineq n hn hp)
set_option maxRecDepth 20000 in
theorem Cbip_odd_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 779, 779, 2480]) x * ((cmp Cbip_A) n x ^ 2 + (cmp Cbip_B) n x ^ 2) ≤ ev (wp 1000 [1, 199, 1917, 1917]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp Cbip_A) (p_cmp Cbip_B) (m := 23) (by omega) (r_cmp (m := 23) Cbip_A (by decide)) (r_cmp (m := 23) Cbip_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem Cbip_odd (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((cmp Cbip_A) n) ((cmp Cbip_B) n) :=
  beat_of_ineq 1000 [1, 199, 1917, 1917] [0, 779, 779, 2480] (by norm_num) rfl (by decide) (Cbip_odd_ineq n hn hp)
end Tri.Num3

end

section

namespace Tri.Num3
open Bic Tri Tri.TriStep
def K0_A : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (2, [], 2, 0), (1, [4], 6, 0), (8, [], 6, 0), (4, [], 8, 0), (4, [], 10, 0), (4, [], 12, 0)]
def K0_B : List Tm := []
set_option maxRecDepth 20000 in
theorem K0_even_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [691, 691, 2080]) x * ((cmp K0_A) n x ^ 2 + (cmp K0_B) n x ^ 2) ≤ ev (wp 1000 [187, 1636, 1637]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp K0_A) (p_cmp K0_B) (m := 20) (by omega) (r_cmp (m := 20) K0_A (by decide)) (r_cmp (m := 20) K0_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 1 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem K0_even (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((cmp K0_A) n) ((cmp K0_B) n) :=
  beat_of_ineq 1000 [187, 1636, 1637] [691, 691, 2080] (by norm_num) rfl (by decide) (K0_even_ineq n hn hp)
set_option maxRecDepth 20000 in
theorem K0_odd_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 753, 753, 2141]) x * ((cmp K0_A) n x ^ 2 + (cmp K0_B) n x ^ 2) ≤ ev (wp 1000 [1, 271, 1686, 1686]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp K0_A) (p_cmp K0_B) (m := 23) (by omega) (r_cmp (m := 23) K0_A (by decide)) (r_cmp (m := 23) K0_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem K0_odd (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((cmp K0_A) n) ((cmp K0_B) n) :=
  beat_of_ineq 1000 [1, 271, 1686, 1686] [0, 753, 753, 2141] (by norm_num) rfl (by decide) (K0_odd_ineq n hn hp)
end Tri.Num3

end

section

namespace Tri.Num3
open Bic Tri Tri.TriStep
def K1_A : List Tm := [(1, [], 0, 0), (1, [3], 3, 0), (2, [], 2, 0), (1, [4], 6, 0), (4, [], 6, 0)]
def K1_B : List Tm := [(4, [], 3, 0), (4, [], 5, 0), (4, [3], 6, 0)]
set_option maxRecDepth 20000 in
theorem K1_even_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [809, 809, 2779]) x * ((cmp K1_A) n x ^ 2 + (cmp K1_B) n x ^ 2) ≤ ev (wp 1000 [88, 2153, 2153]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp K1_A) (p_cmp K1_B) (m := 20) (by omega) (r_cmp (m := 20) K1_A (by decide)) (r_cmp (m := 20) K1_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 9 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem K1_even (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((cmp K1_A) n) ((cmp K1_B) n) :=
  beat_of_ineq 1000 [88, 2153, 2153] [809, 809, 2779] (by norm_num) rfl (by decide) (K1_even_ineq n hn hp)
set_option maxRecDepth 20000 in
theorem K1_odd_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 852, 852, 2716]) x * ((cmp K1_A) n x ^ 2 + (cmp K1_B) n x ^ 2) ≤ ev (wp 1000 [104, 104, 2104, 2104]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp K1_A) (p_cmp K1_B) (m := 23) (by omega) (r_cmp (m := 23) K1_A (by decide)) (r_cmp (m := 23) K1_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 12 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem K1_odd (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((cmp K1_A) n) ((cmp K1_B) n) :=
  beat_of_ineq 1000 [104, 104, 2104, 2104] [0, 852, 852, 2716] (by norm_num) rfl (by decide) (K1_odd_ineq n hn hp)
end Tri.Num3

end

section

namespace Tri.Num3
open Bic Tri Tri.TriStep
def K2_A : List Tm := [(1, [], 0, 0), (1, [3], 3, 0), (2, [], 2, 0), (1, [4], 6, 0), (6, [], 6, 0), (2, [], 8, 0)]
def K2_B : List Tm := [(2, [], 3, 0), (6, [], 5, 0), (4, [], 7, 0)]
set_option maxRecDepth 20000 in
theorem K2_even_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [715, 715, 2271]) x * ((cmp K2_A) n x ^ 2 + (cmp K2_B) n x ^ 2) ≤ ev (wp 1000 [126, 1786, 1786]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp K2_A) (p_cmp K2_B) (m := 20) (by omega) (r_cmp (m := 20) K2_A (by decide)) (r_cmp (m := 20) K2_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 5 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem K2_even (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((cmp K2_A) n) ((cmp K2_B) n) :=
  beat_of_ineq 1000 [126, 1786, 1786] [715, 715, 2271] (by norm_num) rfl (by decide) (K2_even_ineq n hn hp)
set_option maxRecDepth 20000 in
theorem K2_odd_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 610, 610, 610, 2129]) x * ((cmp K2_A) n x ^ 2 + (cmp K2_B) n x ^ 2) ≤ ev (wp 1000 [88, 271, 271, 1663, 1663]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp K2_A) (p_cmp K2_B) (m := 23) (by omega) (r_cmp (m := 23) K2_A (by decide)) (r_cmp (m := 23) K2_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem K2_odd (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((cmp K2_A) n) ((cmp K2_B) n) :=
  beat_of_ineq 1000 [88, 271, 271, 1663, 1663] [0, 610, 610, 610, 2129] (by norm_num) rfl (by decide) (K2_odd_ineq n hn hp)
end Tri.Num3

end

section

namespace Tri.Num3
open Bic Tri Tri.TriStep
def K3_A : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (2, [], 2, 0), (1, [4], 6, 0), (6, [], 6, 0), (2, [], 8, 0), (4, [], 12, 0)]
def K3_B : List Tm := [(8, [], 5, 0), (4, [], 7, 0)]
set_option maxRecDepth 20000 in
theorem K3_even_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [673, 673, 2001]) x * ((cmp K3_A) n x ^ 2 + (cmp K3_B) n x ^ 2) ≤ ev (wp 1000 [153, 1595, 1595]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp K3_A) (p_cmp K3_B) (m := 20) (by omega) (r_cmp (m := 20) K3_A (by decide)) (r_cmp (m := 20) K3_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 2 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem K3_even (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((cmp K3_A) n) ((cmp K3_B) n) :=
  beat_of_ineq 1000 [153, 1595, 1595] [673, 673, 2001] (by norm_num) rfl (by decide) (K3_even_ineq n hn hp)
set_option maxRecDepth 20000 in
theorem K3_odd_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 606, 607, 607, 1952]) x * ((cmp K3_A) n x ^ 2 + (cmp K3_B) n x ^ 2) ≤ ev (wp 1000 [71, 306, 306, 1541, 1545]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp K3_A) (p_cmp K3_B) (m := 23) (by omega) (r_cmp (m := 23) K3_A (by decide)) (r_cmp (m := 23) K3_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem K3_odd (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((cmp K3_A) n) ((cmp K3_B) n) :=
  beat_of_ineq 1000 [71, 306, 306, 1541, 1545] [0, 606, 607, 607, 1952] (by norm_num) rfl (by decide) (K3_odd_ineq n hn hp)
end Tri.Num3

end

section

namespace Tri.Num3
open Bic Tri Tri.TriStep
def fn (c : ℕ) : ℕ := if c % 4 = 2 then 1 else 0
def gn (c : ℕ) : ℕ := if c % 2 = 1 then 1 else 0
def t3 (c : ℕ) : ℕ := if c = 3 then 1 else 0
def t5 (c : ℕ) : ℕ := if c = 3 then 0 else gn c
def six (c : ℕ) : ℕ := if c = 6 then 1 else 0
def ten (c : ℕ) : ℕ := if c = 6 then 0 else fn c
def xn (p q : ℕ) : ℕ := fn p * fn q + (if (p + q) % 4 = 2 then 0 else gn p * gn q)
def mn (p q : ℕ) : ℕ := fn p * gn q + gn p * fn q
theorem f2_eq (c : ℕ) : f2 c = 2 * (fn c : ℝ) := by
  unfold f2 fn
  split <;> simp
theorem g2_eq (c : ℕ) : g2 c = 2 * (gn c : ℝ) := by
  unfold g2 gn
  split <;> simp
theorem fn_zero {c : ℕ} (h : c % 4 ≠ 2) : fn c = 0 := by simp [fn, h]
theorem gn_zero {c : ℕ} (h : c % 2 ≠ 1) : gn c = 0 := by simp [gn, h]
theorem dom4 {a b c d : ℝ} (hd : 0 ≤ d) (hc : d ≤ c) (hb : c ≤ b) (ha : b ≤ a) (p1 p2 p3 p4 q1 q2 q3 q4 : ℕ)
    (h1 : p1 ≤ q1) (h2 : p1 + p2 ≤ q1 + q2) (h3 : p1 + p2 + p3 ≤ q1 + q2 + q3)
    (h4 : p1 + p2 + p3 + p4 ≤ q1 + q2 + q3 + q4) :
    (p1 : ℝ) * a + p2 * b + p3 * c + p4 * d ≤ q1 * a + q2 * b + q3 * c + q4 * d := by
  have e1 : (p1 : ℝ) ≤ q1 := by exact_mod_cast h1
  have e2 : (p1 : ℝ) + p2 ≤ q1 + q2 := by exact_mod_cast h2
  have e3 : (p1 : ℝ) + p2 + p3 ≤ q1 + q2 + q3 := by exact_mod_cast h3
  have e4 : (p1 : ℝ) + p2 + p3 + p4 ≤ q1 + q2 + q3 + q4 := by exact_mod_cast h4
  nlinarith [mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 ha), mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 e3) (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 e4) hd]
def sv (x : ℝ) (n c : ℕ) : ℝ := S x (n + 2 - c)
theorem sv_nn {x : ℝ} (hx : 0 < x) (n c : ℕ) : 0 ≤ sv x n c := S_nn hx _
theorem sv_le {x : ℝ} (hx : 0 < x) {n c B : ℕ} (h : B ≤ c) (hp : (c - B) % 2 = 0) (hc : c ≤ n + 2) :
    sv x n c ≤ sv x n B := S_mono hx (by omega) (by omega)
theorem lev {x : ℝ} (hx : 0 < x) {n c B k : ℕ} (h : k ≠ 0 → B ≤ c ∧ (c - B) % 2 = 0 ∧ c ≤ n + 2) :
    (k : ℝ) * sv x n c ≤ k * sv x n B := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · simp [h0]
  · obtain ⟨a, b, d⟩ := h (by omega)
    exact mul_le_mul_of_nonneg_left (sv_le hx a b d) (Nat.cast_nonneg k)
theorem fn_ne {c : ℕ} (h : fn c ≠ 0) : c % 4 = 2 := by
  by_contra h'
  exact h (fn_zero h')
theorem gn_ne {c : ℕ} (h : gn c ≠ 0) : c % 2 = 1 := by
  by_contra h'
  exact h (gn_zero h')
theorem sumA {x : ℝ} (hx : 0 < x) {n : ℕ} : ∀ cyc : List ℕ, (∀ c ∈ cyc, 3 ≤ c ∧ c ≤ n) →
    (cyc.map fun c => f2 c * S x (n + 2 - c)).sum ≤ 2 * (((cyc.map fn).sum : ℕ) : ℝ) * sv x n 6
  | [], _ => by simp
  | c :: cyc, h => by
    have ih := sumA hx cyc (fun d hd => h d (by simp [hd]))
    have hc := h c (by simp)
    have l : (fn c : ℝ) * sv x n c ≤ fn c * sv x n 6 := lev hx (fun k => by
      have := fn_ne k
      omega)
    simp only [List.map_cons, List.sum_cons, f2_eq c, Nat.cast_add]
    change 2 * (fn c : ℝ) * sv x n c + _ ≤ _
    linear_combination 2 * l + ih
theorem sumA2 {x : ℝ} (hx : 0 < x) {n : ℕ} : ∀ cyc : List ℕ, (∀ c ∈ cyc, 3 ≤ c ∧ c ≤ n) →
    (cyc.map fun c => f2 c * S x (n + 2 - c)).sum
      ≤ 2 * (((cyc.map six).sum : ℕ) : ℝ) * sv x n 6 + 2 * (((cyc.map ten).sum : ℕ) : ℝ) * sv x n 10
  | [], _ => by simp
  | c :: cyc, h => by
    have ih := sumA2 hx cyc (fun d hd => h d (by simp [hd]))
    have hc := h c (by simp)
    have l : (fn c : ℝ) * sv x n c ≤ six c * sv x n 6 + ten c * sv x n 10 := by
      by_cases h6 : c = 6
      · subst h6
        simp [fn, six, ten]
      · have l' : (fn c : ℝ) * sv x n c ≤ fn c * sv x n 10 := lev hx (fun k => by
          have := fn_ne k
          omega)
        simpa [six, ten, h6] using l'
    simp only [List.map_cons, List.sum_cons, f2_eq c, Nat.cast_add]
    change 2 * (fn c : ℝ) * sv x n c + _ ≤ _
    linear_combination 2 * l + ih
theorem sumB {x : ℝ} (hx : 0 < x) {n : ℕ} : ∀ cyc : List ℕ, (∀ c ∈ cyc, 3 ≤ c ∧ c ≤ n) →
    (cyc.map fun c => g2 c * S x (n + 2 - c)).sum
      ≤ 2 * (((cyc.map t3).sum : ℕ) : ℝ) * sv x n 3 + 2 * (((cyc.map t5).sum : ℕ) : ℝ) * sv x n 5
  | [], _ => by simp
  | c :: cyc, h => by
    have ih := sumB hx cyc (fun d hd => h d (by simp [hd]))
    have hc := h c (by simp)
    have l : (gn c : ℝ) * sv x n c ≤ t3 c * sv x n 3 + t5 c * sv x n 5 := by
      by_cases h3 : c = 3
      · subst h3
        simp [gn, t3, t5]
      · have l' : (gn c : ℝ) * sv x n c ≤ gn c * sv x n 5 := lev hx (fun k => by
          have := gn_ne k
          omega)
        simpa [t3, t5, h3] using l'
    simp only [List.map_cons, List.sum_cons, g2_eq c, Nat.cast_add]
    change 2 * (gn c : ℝ) * sv x n c + _ ≤ _
    linear_combination 2 * l + ih
theorem t35 : ∀ cyc : List ℕ, (cyc.map t3).sum + (cyc.map t5).sum = (cyc.map gn).sum
  | [] => rfl
  | c :: cyc => by
    have ih := t35 cyc
    have e : t3 c + t5 c = gn c := by
      by_cases h : c = 3
      · subst h
        rfl
      · simp [t3, t5, h]
    simp only [List.map_cons, List.sum_cons]
    omega
theorem pairA {x : ℝ} (hx : 0 < x) {n p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (h : p + q ≤ n) :
    (f2 p * S x q + f2 q * S x p + f2 p * f2 q + if (p + q) % 4 = 2 then 0 else g2 p * g2 q) * S x (n + 2 - p - q)
      ≤ 2 * (fn p : ℝ) * sv x n (p + 2) + 2 * (fn q : ℝ) * sv x n (q + 2) + 4 * (xn p q : ℝ) * sv x n (p + q) := by
  have e : S x (n + 2 - p - q) = sv x n (p + q) := by rw [sv, Nat.sub_sub]
  have m1 : S x q * sv x n (p + q) ≤ sv x n (p + 2) := by
    have := S_prod_le hx (a := q) (b := n + 2 - (p + q)) (by omega) (by omega)
    rwa [show q + (n + 2 - (p + q)) - 2 = n + 2 - (p + 2) by omega] at this
  have m2 : S x p * sv x n (p + q) ≤ sv x n (q + 2) := by
    have := S_prod_le hx (a := p) (b := n + 2 - (p + q)) (by omega) (by omega)
    rwa [show p + (n + 2 - (p + q)) - 2 = n + 2 - (q + 2) by omega] at this
  have c : (if (p + q) % 4 = 2 then (0 : ℝ) else g2 p * g2 q) = 4 * ((if (p + q) % 4 = 2 then 0 else gn p * gn q : ℕ) : ℝ) := by
    split
    · simp
    · rw [g2_eq, g2_eq]
      push_cast
      ring
  have a1 := mul_le_mul_of_nonneg_left m1 (show (0 : ℝ) ≤ 2 * fn p by positivity)
  have a2 := mul_le_mul_of_nonneg_left m2 (show (0 : ℝ) ≤ 2 * fn q by positivity)
  rw [e, c, f2_eq, f2_eq, xn, Nat.cast_add, Nat.cast_mul]
  linear_combination a1 + a2
theorem pairB {x : ℝ} (hx : 0 < x) {n p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (h : p + q ≤ n) :
    (g2 p * S x q + g2 q * S x p + f2 p * g2 q + g2 p * f2 q) * S x (n + 2 - p - q)
      ≤ 2 * (gn p : ℝ) * sv x n (p + 2) + 2 * (gn q : ℝ) * sv x n (q + 2) + 4 * (mn p q : ℝ) * sv x n (p + q) := by
  have e : S x (n + 2 - p - q) = sv x n (p + q) := by rw [sv, Nat.sub_sub]
  have m1 : S x q * sv x n (p + q) ≤ sv x n (p + 2) := by
    have := S_prod_le hx (a := q) (b := n + 2 - (p + q)) (by omega) (by omega)
    rwa [show q + (n + 2 - (p + q)) - 2 = n + 2 - (p + 2) by omega] at this
  have m2 : S x p * sv x n (p + q) ≤ sv x n (q + 2) := by
    have := S_prod_le hx (a := p) (b := n + 2 - (p + q)) (by omega) (by omega)
    rwa [show p + (n + 2 - (p + q)) - 2 = n + 2 - (q + 2) by omega] at this
  have a1 := mul_le_mul_of_nonneg_left m1 (show (0 : ℝ) ≤ 2 * gn p by positivity)
  have a2 := mul_le_mul_of_nonneg_left m2 (show (0 : ℝ) ≤ 2 * gn q by positivity)
  rw [e, f2_eq, f2_eq, g2_eq, g2_eq, mn, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  linear_combination a1 + a2
theorem head4 {x : ℝ} (hx : 0 < x) {n l : ℕ} (hn : 20 ≤ n) (hl : 3 ≤ l) (hln : l < n) (cyc : List ℕ) (dis : List (ℕ × ℕ)) :
    conA l cyc dis n x ≤ S x (n + 2) + S x 4 * sv x n 4 + 2 * sv x n 2 + S x 4 * sv x n 6
      + (cyc.map fun c => f2 c * S x (n + 2 - c)).sum
      + (dis.map fun p => (f2 p.1 * S x p.2 + f2 p.2 * S x p.1 + f2 p.1 * f2 p.2
        + if (p.1 + p.2) % 4 = 2 then 0 else g2 p.1 * g2 p.2) * S x (n + 2 - p.1 - p.2)).sum := by
  have q : S x l * sv x n l ≤ S x 4 * sv x n 4 :=
    Q_le_Q4 hx (k := l) (j := n + 2 - l) (M := n + 2 - 4) hl (by omega) (by omega)
  have e2 : S x n = sv x n 2 := by rw [sv, Nat.add_sub_cancel]
  have e6 : S x (n - 4) = sv x n 6 := by rw [sv, show n + 2 - 6 = n - 4 by omega]
  unfold conA
  rw [e2, e6]
  unfold sv at q ⊢
  linear_combination q
theorem head3 {x : ℝ} {n : ℕ} (hn : 20 ≤ n) (cyc : List ℕ) (dis : List (ℕ × ℕ)) :
    conA 3 cyc dis n x = S x (n + 2) + S x 3 * sv x n 3 + 2 * sv x n 2 + S x 4 * sv x n 6
      + (cyc.map fun c => f2 c * S x (n + 2 - c)).sum
      + (dis.map fun p => (f2 p.1 * S x p.2 + f2 p.2 * S x p.1 + f2 p.1 * f2 p.2
        + if (p.1 + p.2) % 4 = 2 then 0 else g2 p.1 * g2 p.2) * S x (n + 2 - p.1 - p.2)).sum := by
  have e6 : S x (n - 4) = sv x n 6 := by rw [sv, show n + 2 - 6 = n - 4 by omega]
  have e2 : S x n = sv x n 2 := by rw [sv, Nat.add_sub_cancel]
  unfold conA
  rw [e2, e6]
  rfl
theorem conA_nn {x : ℝ} (hx : 0 < x) (l n : ℕ) (cyc : List ℕ) (dis : List (ℕ × ℕ)) : 0 ≤ conA l cyc dis n x := by
  have s := S_nn hx
  have f : ∀ c, 0 ≤ f2 c := fun c => by rw [f2_eq]; positivity
  have g : ∀ c, 0 ≤ g2 c := fun c => by rw [g2_eq]; positivity
  unfold conA
  refine add_nonneg (add_nonneg ?_ (List.sum_nonneg ?_)) (List.sum_nonneg ?_)
  · exact add_nonneg (add_nonneg (add_nonneg (s _) (mul_nonneg (s _) (s _))) (mul_nonneg (by norm_num) (s _)))
      (mul_nonneg (s _) (s _))
  · intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    exact mul_nonneg (f _) (s _)
  · intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
    refine mul_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (f _) (s _)) (mul_nonneg (f _) (s _)))
      (mul_nonneg (f _) (f _))) ?_) (s _)
    split
    · exact le_rfl
    · exact mul_nonneg (g _) (g _)
theorem conB_nn {x : ℝ} (hx : 0 < x) (n : ℕ) (cyc : List ℕ) (dis : List (ℕ × ℕ)) : 0 ≤ conB cyc dis n x := by
  have s := S_nn hx
  have f : ∀ c, 0 ≤ f2 c := fun c => by rw [f2_eq]; positivity
  have g : ∀ c, 0 ≤ g2 c := fun c => by rw [g2_eq]; positivity
  unfold conB
  refine add_nonneg (List.sum_nonneg ?_) (List.sum_nonneg ?_)
  · intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    exact mul_nonneg (g _) (s _)
  · intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
    exact mul_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (g _) (s _)) (mul_nonneg (g _) (s _)))
      (mul_nonneg (f _) (g _))) (mul_nonneg (g _) (f _))) (s _)
theorem beat_mono {n : ℕ} {A B A' B' : ℝ → ℝ} (h : Beat n A' B') (hA : ∀ x, 0 < x → 0 ≤ A x ∧ A x ≤ A' x)
    (hB : ∀ x, 0 < x → 0 ≤ B x ∧ B x ≤ B' x) : Beat n A B := by
  have key : ∀ x, 0 < x → A x ^ 2 + B x ^ 2 ≤ A' x ^ 2 + B' x ^ 2 := fun x hx =>
    add_le_add (pow_le_pow_left₀ (hA x hx).1 (hA x hx).2 2) (pow_le_pow_left₀ (hB x hx).1 (hB x hx).2 2)
  rcases h with h | ⟨m, a, b, hs, h⟩
  · exact Or.inl fun x hx => lt_of_le_of_lt (key x hx) (h x hx)
  · refine Or.inr ⟨m, a, b, hs, fun x hx => le_trans (mul_le_mul_of_nonneg_left (key x hx) ?_) (h x hx)⟩
    exact Finset.prod_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem fin {n l : ℕ} {cyc : List ℕ} {dis : List (ℕ × ℕ)} {A' B' : ℝ → ℝ} (h : Beat n A' B')
    (hA : ∀ x, 0 < x → conA l cyc dis n x ≤ A' x) (hB : ∀ x, 0 < x → conB cyc dis n x ≤ B' x) :
    Beat n (conA l cyc dis n) (conB cyc dis n) :=
  beat_mono h (fun x hx => ⟨conA_nn hx _ _ _ _, hA x hx⟩) (fun x hx => ⟨conB_nn hx _ _ _, hB x hx⟩)
theorem par {n : ℕ} (hn : Rg n) {P : Prop} (he : 20 ≤ n → n % 2 = 0 → P) (ho : 23 ≤ n → n % 2 = 1 → P) : P := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact he (by omega) h
  · exact ho (by omega) h
theorem rg20 {n : ℕ} (hn : Rg n) : 20 ≤ n := by
  unfold Rg at hn
  omega
theorem C1A (n : ℕ) (x : ℝ) : cmp C1_A n x = S x (n + 2) + S x 3 * sv x n 3 + 2 * sv x n 2 + S x 4 * sv x n 6 := by
  simp [TriStep.cmp, C1_A, tm, sv, add_assoc]
theorem C1B (n : ℕ) (x : ℝ) : cmp C1_B n x = 8 * sv x n 3 := by
  simp [TriStep.cmp, C1_B, tm, sv]
theorem C2A (n : ℕ) (x : ℝ) : cmp C2_A n x
    = S x (n + 2) + S x 4 * sv x n 4 + 2 * sv x n 2 + S x 4 * sv x n 6 + 6 * sv x n 6 := by
  simp [TriStep.cmp, C2_A, tm, sv, add_assoc]
theorem C2B (n : ℕ) (x : ℝ) : cmp C2_B n x = 4 * sv x n 3 + 4 * sv x n 5 := by
  simp [TriStep.cmp, C2_B, tm, sv]
theorem CbA (n : ℕ) (x : ℝ) : cmp Cbip_A n x
    = S x (n + 2) + S x 4 * sv x n 4 + 2 * sv x n 2 + S x 4 * sv x n 6 + 12 * sv x n 6 := by
  simp [TriStep.cmp, Cbip_A, tm, sv, add_assoc]
theorem CbB (n : ℕ) (x : ℝ) : cmp Cbip_B n x = 0 := by
  simp [TriStep.cmp, Cbip_B]
theorem K0A (n : ℕ) (x : ℝ) : cmp K0_A n x = S x (n + 2) + S x 4 * sv x n 4 + 2 * sv x n 2 + S x 4 * sv x n 6
    + 8 * sv x n 6 + 4 * sv x n 8 + 4 * sv x n 10 + 4 * sv x n 12 := by
  simp [TriStep.cmp, K0_A, tm, sv, add_assoc]
theorem K0B (n : ℕ) (x : ℝ) : cmp K0_B n x = 0 := by
  simp [TriStep.cmp, K0_B]
theorem K1A (n : ℕ) (x : ℝ) : cmp K1_A n x
    = S x (n + 2) + S x 3 * sv x n 3 + 2 * sv x n 2 + S x 4 * sv x n 6 + 4 * sv x n 6 := by
  simp [TriStep.cmp, K1_A, tm, sv, add_assoc]
theorem K1B (n : ℕ) (x : ℝ) : cmp K1_B n x = 4 * sv x n 3 + 4 * sv x n 5 + 4 * S x 3 * sv x n 6 := by
  simp [TriStep.cmp, K1_B, tm, sv, add_assoc]
theorem K2A (n : ℕ) (x : ℝ) : cmp K2_A n x
    = S x (n + 2) + S x 3 * sv x n 3 + 2 * sv x n 2 + S x 4 * sv x n 6 + 6 * sv x n 6 + 2 * sv x n 8 := by
  simp [TriStep.cmp, K2_A, tm, sv, add_assoc]
theorem K2B (n : ℕ) (x : ℝ) : cmp K2_B n x = 2 * sv x n 3 + 6 * sv x n 5 + 4 * sv x n 7 := by
  simp [TriStep.cmp, K2_B, tm, sv, add_assoc]
theorem K3A (n : ℕ) (x : ℝ) : cmp K3_A n x = S x (n + 2) + S x 4 * sv x n 4 + 2 * sv x n 2 + S x 4 * sv x n 6
    + 6 * sv x n 6 + 2 * sv x n 8 + 4 * sv x n 12 := by
  simp [TriStep.cmp, K3_A, tm, sv, add_assoc]
theorem K3B (n : ℕ) (x : ℝ) : cmp K3_B n x = 8 * sv x n 5 + 4 * sv x n 7 := by
  simp [TriStep.cmp, K3_B, tm, sv, add_assoc]
theorem caseC1 {n : ℕ} (hn : Rg n) {cyc : List ℕ} (hc : ∀ c ∈ cyc, 3 ≤ c ∧ c ≤ n)
    (hf : (cyc.map fn).sum = 0) (hg : (cyc.map gn).sum ≤ 4) :
    Beat n (conA 3 cyc [] n) (conB cyc [] n) := by
  have h20 := rg20 hn
  have hb : Beat n (cmp C1_A n) (cmp C1_B n) := par hn (fun a b => C1_even n a b) (fun a b => C1_odd n a b)
  refine fin hb (fun x hx => ?_) (fun x hx => ?_)
  · have a := sumA hx cyc hc
    rw [hf] at a
    simp only [Nat.cast_zero, mul_zero, zero_mul] at a
    rw [head3 h20, C1A]
    simp only [List.map_nil, List.sum_nil]
    linear_combination a
  · have b := sumB hx cyc hc
    have s53 : sv x n 5 ≤ sv x n 3 := sv_le hx (by omega) (by omega) (by omega)
    have d := dom4 (a := sv x n 3) (b := sv x n 5) (c := 0) (d := 0) le_rfl le_rfl (sv_nn hx _ _) s53
      (cyc.map t3).sum (cyc.map t5).sum 0 0 4 0 0 0 (by have := t35 cyc; omega) (by have := t35 cyc; omega)
      (by have := t35 cyc; omega) (by have := t35 cyc; omega)
    push_cast at d b
    rw [C1B]
    unfold conB
    simp only [List.map_nil, List.sum_nil, add_zero]
    linear_combination b + 2 * d
theorem caseC2 {n l : ℕ} (hn : Rg n) {cyc : List ℕ} (hl : 3 ≤ l) (hln : l < n) (hc : ∀ c ∈ cyc, 3 ≤ c ∧ c ≤ n)
    (hf : (cyc.map fn).sum ≤ 3) (hg : (cyc.map gn).sum ≤ 4) (h3 : (cyc.map t3).sum ≤ 2) :
    Beat n (conA l cyc [] n) (conB cyc [] n) := by
  have h20 := rg20 hn
  have hb : Beat n (cmp C2_A n) (cmp C2_B n) := par hn (fun a b => C2_even n a b) (fun a b => C2_odd n a b)
  refine fin hb (fun x hx => ?_) (fun x hx => ?_)
  · have a := sumA hx cyc hc
    have h := head4 hx h20 hl hln cyc []
    simp only [List.map_nil, List.sum_nil, add_zero] at h
    have m : (((cyc.map fn).sum : ℕ) : ℝ) * sv x n 6 ≤ 3 * sv x n 6 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (sv_nn hx _ _)
    rw [C2A]
    linear_combination h + a + 2 * m
  · have b := sumB hx cyc hc
    have s53 : sv x n 5 ≤ sv x n 3 := sv_le hx (by omega) (by omega) (by omega)
    have d := dom4 (a := sv x n 3) (b := sv x n 5) (c := 0) (d := 0) le_rfl le_rfl (sv_nn hx _ _) s53
      (cyc.map t3).sum (cyc.map t5).sum 0 0 2 2 0 0 h3 (by have := t35 cyc; omega)
      (by have := t35 cyc; omega) (by have := t35 cyc; omega)
    push_cast at d b
    rw [C2B]
    unfold conB
    simp only [List.map_nil, List.sum_nil, add_zero]
    linear_combination b + 2 * d
theorem caseCb {n l : ℕ} (hn : Rg n) {cyc : List ℕ} (hl : 3 ≤ l) (hln : l < n) (hc : ∀ c ∈ cyc, 3 ≤ c ∧ c ≤ n)
    (hf : (cyc.map fn).sum ≤ 6) (hg : (cyc.map gn).sum = 0) :
    Beat n (conA l cyc [] n) (conB cyc [] n) := by
  have h20 := rg20 hn
  have hb : Beat n (cmp Cbip_A n) (cmp Cbip_B n) := par hn (fun a b => Cbip_even n a b) (fun a b => Cbip_odd n a b)
  refine fin hb (fun x hx => ?_) (fun x hx => ?_)
  · have a := sumA hx cyc hc
    have h := head4 hx h20 hl hln cyc []
    simp only [List.map_nil, List.sum_nil, add_zero] at h
    have m : (((cyc.map fn).sum : ℕ) : ℝ) * sv x n 6 ≤ 6 * sv x n 6 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (sv_nn hx _ _)
    rw [CbA]
    linear_combination h + a + 2 * m
  · have b := sumB hx cyc hc
    have e3 : (cyc.map t3).sum = 0 := by have := t35 cyc; omega
    have e5 : (cyc.map t5).sum = 0 := by have := t35 cyc; omega
    rw [e3, e5] at b
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at b
    rw [CbB]
    unfold conB
    simpa using b
theorem exmin : ∀ (a : ℕ) (l : List ℕ), ∃ m ∈ a :: l, ∀ c ∈ a :: l, m ≤ c
  | a, [] => ⟨a, by simp, by simp⟩
  | a, b :: l => by
    obtain ⟨m, hm, h⟩ := exmin b l
    by_cases hab : a ≤ m
    · refine ⟨a, by simp, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact le_rfl
      · exact le_trans hab (h c hc)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · exact h c hc
theorem caseC {n a : ℕ} (hn : Rg n) {t : List ℕ} (hc : ∀ c ∈ a :: t, 3 ≤ c ∧ c ≤ n)
    (hg : ((a :: t).map gn).sum ≤ 4) (hf : ((a :: t).map fn).sum ≤ 6)
    (hfo : ((a :: t).map gn).sum ≠ 0 → ((a :: t).map fn).sum ≤ 3)
    (htri : 3 ≤ ((a :: t).map t3).sum → ((a :: t).map fn).sum = 0) (ha : a < n) :
    ∃ l ∈ a :: t, (∀ c ∈ a :: t, l ≤ c) ∧ Beat n (conA l (a :: t) [] n) (conB (a :: t) [] n) := by
  by_cases h3 : 3 ≤ ((a :: t).map t3).sum
  · have mem : 3 ∈ a :: t := by
      by_contra hm
      have z : ((a :: t).map t3).sum = 0 := by
        refine List.sum_eq_zero fun k hk => ?_
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hk
        have : c ≠ 3 := fun e => hm (e ▸ hcm)
        simp [t3, this]
      omega
    exact ⟨3, mem, fun c h => (hc c h).1, caseC1 hn hc (htri h3) hg⟩
  · obtain ⟨l, hl, hmin⟩ := exmin a t
    refine ⟨l, hl, hmin, ?_⟩
    have ln : l < n := lt_of_le_of_lt (hmin a (by simp)) ha
    by_cases ho : ((a :: t).map gn).sum = 0
    · exact caseCb hn (hc l hl).1 ln hc hf ho
    · exact caseC2 hn (hc l hl).1 ln hc (hfo ho) hg (by omega)
def Res (L : List ℕ) : Prop :=
  (L.map gn).sum ≤ 4 ∧ (L.map fn).sum ≤ 6 ∧ ((L.map gn).sum ≠ 0 → (L.map fn).sum ≤ 3)
instance (L : List ℕ) : Decidable (Res L) := by
  unfold Res
  infer_instance
theorem Res_mod (L : List ℕ) : Res (L.map (· % 4)) → Res L := by
  have f : fn ∘ (· % 4) = fn := by
    funext c
    simp [fn]
  have g : gn ∘ (· % 4) = gn := by
    funext c
    simp only [Function.comp, gn]
    rw [Nat.mod_mod_of_dvd c (by norm_num : 2 ∣ 4)]
  intro h
  unfold Res at h ⊢
  rwa [List.map_map, List.map_map, f, g] at h
theorem res4 : ∀ a < 4, ∀ b < 4, ∀ c < 4, ∀ d < 4,
    Res [(a + b) % 4, (a + c) % 4, (a + d) % 4, (b + c) % 4, (b + d) % 4, (c + d) % 4] := by decide
theorem res9 : ∀ a < 4, ∀ b < 4, ∀ c < 4, ∀ d < 4, ∀ p < 4,
    Res [(a + b) % 4, (c + d) % 4, (a + c + p) % 4, (a + d + p) % 4, (b + c + p) % 4, (b + d + p) % 4] := by decide
def L14 (a b c d e f : ℕ) : List ℕ :=
  [(a + b + d) % 4, (a + c + e) % 4, (b + c + f) % 4, (d + e + f) % 4, (a + d + f + c) % 4, (a + e + f + b) % 4,
    (b + d + e + c) % 4]
theorem res14_0 : ∀ b < 4, ∀ c < 4, ∀ d < 4, ∀ e < 4, ∀ f < 4, Res (L14 0 b c d e f) := by decide
theorem res14_1 : ∀ b < 4, ∀ c < 4, ∀ d < 4, ∀ e < 4, ∀ f < 4, Res (L14 1 b c d e f) := by decide
theorem res14_2 : ∀ b < 4, ∀ c < 4, ∀ d < 4, ∀ e < 4, ∀ f < 4, Res (L14 2 b c d e f) := by decide
theorem res14_3 : ∀ b < 4, ∀ c < 4, ∀ d < 4, ∀ e < 4, ∀ f < 4, Res (L14 3 b c d e f) := by decide
theorem m4 (a : ℕ) : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
theorem R4 (a b c d : ℕ) : Res [a + b, a + c, a + d, b + c, b + d, c + d] := by
  refine Res_mod _ ?_
  have h := res4 _ (m4 a) _ (m4 b) _ (m4 c) _ (m4 d)
  simpa only [List.map_cons, List.map_nil, Nat.add_mod, Nat.mod_mod] using h
theorem R9 (a b c d p : ℕ) : Res [a + b, c + d, a + c + p, a + d + p, b + c + p, b + d + p] := by
  refine Res_mod _ ?_
  have h := res9 _ (m4 a) _ (m4 b) _ (m4 c) _ (m4 d) _ (m4 p)
  simpa only [List.map_cons, List.map_nil, Nat.add_mod, Nat.mod_mod] using h
theorem R14 (a b c d e f : ℕ) : Res [a + b + d, a + c + e, b + c + f, d + e + f, a + d + f + c, a + e + f + b,
    b + d + e + c] := by
  refine Res_mod _ ?_
  have h : Res (L14 (a % 4) (b % 4) (c % 4) (d % 4) (e % 4) (f % 4)) := by
    have h4 := m4 a
    generalize a % 4 = k at h4 ⊢
    interval_cases k
    · exact res14_0 _ (m4 b) _ (m4 c) _ (m4 d) _ (m4 e) _ (m4 f)
    · exact res14_1 _ (m4 b) _ (m4 c) _ (m4 d) _ (m4 e) _ (m4 f)
    · exact res14_2 _ (m4 b) _ (m4 c) _ (m4 d) _ (m4 e) _ (m4 f)
    · exact res14_3 _ (m4 b) _ (m4 c) _ (m4 d) _ (m4 e) _ (m4 f)
  simpa only [L14, List.map_cons, List.map_nil, Nat.add_mod, Nat.mod_mod] using h
theorem swapA (l n p q : ℕ) (r : List ℕ) (x : ℝ) : conA l (p :: q :: r) [(p, q)] n x = conA l (q :: p :: r) [(q, p)] n x := by
  have e : n + 2 - q - p = n + 2 - p - q := by omega
  unfold conA
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, Nat.add_comm q p]
  split <;> ring
theorem swapB (n p q : ℕ) (r : List ℕ) (x : ℝ) : conB (p :: q :: r) [(p, q)] n x = conB (q :: p :: r) [(q, p)] n x := by
  have e : n + 2 - q - p = n + 2 - p - q := by omega
  unfold conB
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e]
  ring
theorem caseK1 {n : ℕ} (hn : Rg n) {r : List ℕ} (hc : ∀ c ∈ r, 3 ≤ c ∧ c ≤ n) (h5 : ∀ c ∈ r, c ≠ 3)
    (hf : (r.map fn).sum ≤ 2) (hg : (r.map gn).sum ≤ 2) :
    Beat n (conA 3 (3 :: 3 :: r) [(3, 3)] n) (conB (3 :: 3 :: r) [(3, 3)] n) := by
  have h20 := rg20 hn
  have hb : Beat n (cmp K1_A n) (cmp K1_B n) := par hn (fun a b => K1_even n a b) (fun a b => K1_odd n a b)
  refine fin hb (fun x hx => ?_) (fun x hx => ?_)
  · have a := sumA hx r hc
    have m : (((r.map fn).sum : ℕ) : ℝ) * sv x n 6 ≤ 2 * sv x n 6 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (sv_nn hx _ _)
    rw [head3 h20, K1A]
    have z : f2 3 = 0 := by simp [f2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z, zero_mul, zero_add, add_zero,
      mul_zero, if_pos (show (3 + 3) % 4 = 2 by norm_num), ite_true]
    linear_combination a + 2 * m
  · have b := sumB hx r hc
    have e3 : (r.map t3).sum = 0 := by
      refine List.sum_eq_zero fun k hk => ?_
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hk
      simp [t3, h5 c hcm]
    have e5 : (r.map t5).sum ≤ 2 := by have := t35 r; omega
    rw [e3] at b
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at b
    have m : (((r.map t5).sum : ℕ) : ℝ) * sv x n 5 ≤ 2 * sv x n 5 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast e5) (sv_nn hx _ _)
    have g3 : g2 3 = 2 := by simp [g2]
    have z : f2 3 = 0 := by simp [f2]
    have e : n + 2 - 3 - 3 = n + 2 - 6 := by omega
    rw [K1B]
    unfold conB
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, g3, z, e, zero_mul, mul_zero, add_zero]
    unfold sv at b m ⊢
    linear_combination b + 2 * m
def five (c : ℕ) : ℕ := if c = 5 then 1 else 0
theorem K2five {c d s : ℕ} (hq : 4 ≤ c + d) (hs : 2 ≤ s) (hc : 1 ≤ c) (hd : c ≤ d) :
    1 + 1 + gn (c + d) + five (c + s + 1) + five (d + s + 1) + five (c + s + 2) + five (d + s + 2) ≤ 4 := by
  unfold gn five
  split_ifs <;> omega
theorem caseK2 {n q r1 r2 r3 r4 : ℕ} (hn : Rg n) (hq : 4 ≤ q) (hpq : 3 + q ≤ n)
    (h1 : 4 ≤ r1 ∧ r1 ≤ n) (h2 : 4 ≤ r2 ∧ r2 ≤ n) (h3 : 4 ≤ r3 ∧ r3 ≤ n) (h4 : 4 ≤ r4 ∧ r4 ≤ n)
    (a6 : fn q + fn r1 + fn r2 + fn r3 + fn r4 ≤ 3)
    (a8 : fn q + fn r1 + fn r2 + fn r3 + fn r4 + fn q + 2 * xn 3 q ≤ 4)
    (b5 : 1 + 1 + gn q + five r1 + five r2 + five r3 + five r4 ≤ 4)
    (b7 : 1 + 1 + gn q + gn r1 + gn r2 + gn r3 + gn r4 + gn q + 2 * mn 3 q ≤ 6) :
    Beat n (conA 3 [3, q, r1, r2, r3, r4] [(3, q)] n) (conB [3, q, r1, r2, r3, r4] [(3, q)] n) := by
  have h20 := rg20 hn
  have hb : Beat n (cmp K2_A n) (cmp K2_B n) := par hn (fun a b => K2_even n a b) (fun a b => K2_odd n a b)
  have f3 : fn 3 = 0 := rfl
  have g3 : gn 3 = 1 := rfl
  refine fin hb (fun x hx => ?_) (fun x hx => ?_)
  · have a := sumA hx [q, r1, r2, r3, r4] (n := n) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega)
    have pa := pairA hx (p := 3) (q := q) (n := n) le_rfl (by omega) hpq
    have l1 : (fn q : ℝ) * sv x n (q + 2) ≤ fn q * sv x n 8 := lev hx (fun k => by
      have := fn_ne k
      omega)
    have l2 : (xn 3 q : ℝ) * sv x n (3 + q) ≤ xn 3 q * sv x n 8 := lev hx (fun k => by
      have : (3 + q) % 4 = 0 := by
        unfold xn at k
        rw [f3, g3, zero_mul, zero_add, one_mul] at k
        split at k
        · exact absurd rfl k
        · have := gn_ne k
          omega
      omega)
    have s86 : sv x n 8 ≤ sv x n 6 := sv_le hx (by omega) (by omega) (by omega)
    have d := dom4 (a := sv x n 6) (b := sv x n 8) (c := 0) (d := 0) le_rfl le_rfl (sv_nn hx _ _) s86
      (fn q + fn r1 + fn r2 + fn r3 + fn r4) (fn q + 2 * xn 3 q) 0 0 3 1 0 0 a6 (by omega) (by omega) (by omega)
    have z : f2 3 = 0 := by simp [f2]
    have z3 : (fn 3 : ℝ) = 0 := by simp [f3]
    rw [head3 h20, K2A]
    rw [show (([3, q, r1, r2, r3, r4].map fun c => f2 c * S x (n + 2 - c)).sum)
      = (([q, r1, r2, r3, r4].map fun c => f2 c * S x (n + 2 - c)).sum) by simp [z]]
    simp only [List.map_cons (a := (3, q)), List.map_nil, List.sum_cons (a := _ * S x (n + 2 - 3 - q)), List.sum_nil,
      add_zero]
    rw [z3] at pa
    simp only [mul_zero, zero_mul, zero_add] at pa
    have es : ([q, r1, r2, r3, r4].map fn).sum = fn q + fn r1 + fn r2 + fn r3 + fn r4 := by
      simp [add_assoc]
    rw [es] at a
    push_cast at a d
    linear_combination a + pa + 2 * l1 + 4 * l2 + 2 * d
  · have b := pairB hx (p := 3) (q := q) (n := n) le_rfl (by omega) hpq
    have t : ∀ c, 4 ≤ c → c ≤ n → g2 c * S x (n + 2 - c) ≤ 2 * (gn c : ℝ) * sv x n 5 := by
      intro c c4 cn
      have l : (gn c : ℝ) * sv x n c ≤ gn c * sv x n 5 := lev hx (fun k => by
        have := gn_ne k
        omega)
      rw [g2_eq]
      change 2 * (gn c : ℝ) * sv x n c ≤ _
      linear_combination 2 * l
    have tq := t q hq (by omega)
    have tr : ∀ c, 4 ≤ c → c ≤ n → g2 c * S x (n + 2 - c)
        ≤ 2 * (five c : ℝ) * sv x n 5 + 2 * ((gn c - five c : ℕ) : ℝ) * sv x n 7 := by
      intro c c4 cn
      have l : (gn c : ℝ) * sv x n c ≤ five c * sv x n 5 + ((gn c - five c : ℕ) : ℝ) * sv x n 7 := by
        by_cases h5 : c = 5
        · subst h5
          simp [gn, five]
        · have l' : (gn c : ℝ) * sv x n c ≤ gn c * sv x n 7 := lev hx (fun k => by
            have := gn_ne k
            omega)
          simpa [five, h5] using l'
      rw [g2_eq]
      change 2 * (gn c : ℝ) * sv x n c ≤ _
      linear_combination 2 * l
    have t1 := tr r1 h1.1 h1.2
    have t2 := tr r2 h2.1 h2.2
    have t3' := tr r3 h3.1 h3.2
    have t4 := tr r4 h4.1 h4.2
    have fg : ∀ c, five c + (gn c - five c) = gn c := fun c => by
      unfold five gn
      split <;> split <;> omega
    have l1 : (gn q : ℝ) * sv x n (q + 2) ≤ gn q * sv x n 7 := lev hx (fun k => by
      have := gn_ne k
      omega)
    have l2 : (mn 3 q : ℝ) * sv x n (3 + q) ≤ mn 3 q * sv x n 7 := lev hx (fun k => by
      have : q % 4 = 2 := by
        unfold mn at k
        rw [f3, g3, zero_mul, zero_add, one_mul] at k
        exact fn_ne k
      omega)
    have s53 : sv x n 5 ≤ sv x n 3 := sv_le hx (by omega) (by omega) (by omega)
    have s75 : sv x n 7 ≤ sv x n 5 := sv_le hx (by omega) (by omega) (by omega)
    have d := dom4 (a := sv x n 3) (b := sv x n 5) (c := sv x n 7) (d := 0) le_rfl (sv_nn hx _ _) s75 s53
      1 (1 + gn q + five r1 + five r2 + five r3 + five r4)
      ((gn r1 - five r1) + (gn r2 - five r2) + (gn r3 - five r3) + (gn r4 - five r4) + gn q + 2 * mn 3 q) 0 1 3 2 0 le_rfl
      (by omega) (by have := fg r1; have := fg r2; have := fg r3; have := fg r4; omega)
      (by have := fg r1; have := fg r2; have := fg r3; have := fg r4; omega)
    have g3' : g2 3 = 2 := by simp [g2]
    have c3 : g2 3 * S x (n + 2 - 3) = 2 * sv x n 3 := by rw [g3']; rfl
    have z3 : (gn 3 : ℝ) = 1 := by simp [g3]
    have e5 : sv x n (3 + 2) = sv x n 5 := rfl
    rw [K2B]
    unfold conB
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [z3, e5] at b
    push_cast at d t1 t2 t3' t4
    linear_combination c3 + tq + t1 + t2 + t3' + t4 + b + 2 * l1 + 4 * l2 + 2 * d
theorem caseK3 {n p q r1 r2 r3 r4 : ℕ} (hn : Rg n) (hp : 4 ≤ p) (hq : 4 ≤ q) (hpq : p + q ≤ n)
    (h1 : 4 ≤ r1 ∧ r1 ≤ n) (h2 : 4 ≤ r2 ∧ r2 ≤ n) (h3 : 4 ≤ r3 ∧ r3 ≤ n) (h4 : 4 ≤ r4 ∧ r4 ≤ n)
    (a6 : fn p + fn q + fn r1 + fn r2 + fn r3 + fn r4 ≤ 3)
    (a8 : fn p + fn q + fn r1 + fn r2 + fn r3 + fn r4 + fn p + fn q ≤ 4)
    (a12 : fn p + fn q + fn r1 + fn r2 + fn r3 + fn r4 + fn p + fn q + 2 * xn p q ≤ 6)
    (b5 : gn p + gn q + gn r1 + gn r2 + gn r3 + gn r4 ≤ 4)
    (b7 : gn p + gn q + gn r1 + gn r2 + gn r3 + gn r4 + gn p + gn q + 2 * mn p q ≤ 6) {l : ℕ} (hl : 3 ≤ l) (hln : l < n) :
    Beat n (conA l [p, q, r1, r2, r3, r4] [(p, q)] n) (conB [p, q, r1, r2, r3, r4] [(p, q)] n) := by
  have h20 := rg20 hn
  have hb : Beat n (cmp K3_A n) (cmp K3_B n) := par hn (fun a b => K3_even n a b) (fun a b => K3_odd n a b)
  refine fin hb (fun x hx => ?_) (fun x hx => ?_)
  · have a := sumA hx [p, q, r1, r2, r3, r4] (n := n) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    have h := head4 hx h20 hl hln [p, q, r1, r2, r3, r4] [(p, q)]
    simp only [List.map_cons (a := (p, q)), List.map_nil (f := fun p : ℕ × ℕ => (f2 p.1 * S x p.2 + f2 p.2 * S x p.1
      + f2 p.1 * f2 p.2 + if (p.1 + p.2) % 4 = 2 then 0 else g2 p.1 * g2 p.2) * S x (n + 2 - p.1 - p.2)),
      List.sum_cons (a := _ * S x (n + 2 - p - q)), List.sum_nil, add_zero] at h
    have pa := pairA hx (p := p) (q := q) (n := n) (by omega) (by omega) hpq
    have l1 : (fn p : ℝ) * sv x n (p + 2) ≤ fn p * sv x n 8 := lev hx (fun k => by
      have := fn_ne k
      omega)
    have l2 : (fn q : ℝ) * sv x n (q + 2) ≤ fn q * sv x n 8 := lev hx (fun k => by
      have := fn_ne k
      omega)
    have l3 : (xn p q : ℝ) * sv x n (p + q) ≤ xn p q * sv x n 12 := lev hx (fun k => by
      have : 12 ≤ p + q ∧ (p + q) % 2 = 0 := by
        unfold xn at k
        by_cases f : fn p * fn q = 0
        · rw [f, zero_add] at k
          split at k
          · exact absurd rfl k
          · have := gn_ne (left_ne_zero_of_mul k)
            have := gn_ne (right_ne_zero_of_mul k)
            omega
        · have := fn_ne (left_ne_zero_of_mul f)
          have := fn_ne (right_ne_zero_of_mul f)
          omega
      omega)
    have s86 : sv x n 8 ≤ sv x n 6 := sv_le hx (by omega) (by omega) (by omega)
    have s128 : sv x n 12 ≤ sv x n 8 := sv_le hx (by omega) (by omega) (by omega)
    have d := dom4 (a := sv x n 6) (b := sv x n 8) (c := sv x n 12) (d := 0) le_rfl (sv_nn hx _ _) s128 s86
      (fn p + fn q + fn r1 + fn r2 + fn r3 + fn r4) (fn p + fn q) (2 * xn p q) 0 3 1 2 0 a6 (by omega) (by omega) (by omega)
    have es : ([p, q, r1, r2, r3, r4].map fn).sum = fn p + fn q + fn r1 + fn r2 + fn r3 + fn r4 := by
      simp [add_assoc]
    rw [es] at a
    push_cast at a d
    rw [K3A]
    linear_combination h + a + pa + 2 * l1 + 2 * l2 + 4 * l3 + 2 * d
  · have b := pairB hx (p := p) (q := q) (n := n) (by omega) (by omega) hpq
    have t : ∀ c, 4 ≤ c → c ≤ n → g2 c * S x (n + 2 - c) ≤ 2 * (gn c : ℝ) * sv x n 5 := by
      intro c c4 cn
      have l : (gn c : ℝ) * sv x n c ≤ gn c * sv x n 5 := lev hx (fun k => by
        have := gn_ne k
        omega)
      rw [g2_eq]
      change 2 * (gn c : ℝ) * sv x n c ≤ _
      linear_combination 2 * l
    have tp := t p hp (by omega)
    have tq := t q hq (by omega)
    have t1 := t r1 h1.1 h1.2
    have t2 := t r2 h2.1 h2.2
    have t3' := t r3 h3.1 h3.2
    have t4 := t r4 h4.1 h4.2
    have l1 : (gn p : ℝ) * sv x n (p + 2) ≤ gn p * sv x n 7 := lev hx (fun k => by
      have := gn_ne k
      omega)
    have l2 : (gn q : ℝ) * sv x n (q + 2) ≤ gn q * sv x n 7 := lev hx (fun k => by
      have := gn_ne k
      omega)
    have l3 : (mn p q : ℝ) * sv x n (p + q) ≤ mn p q * sv x n 7 := lev hx (fun k => by
      have : 7 ≤ p + q ∧ (p + q) % 2 = 1 := by
        unfold mn at k
        by_cases f : fn p * gn q = 0
        · rw [f, zero_add] at k
          have := gn_ne (left_ne_zero_of_mul k)
          have := fn_ne (right_ne_zero_of_mul k)
          omega
        · have := fn_ne (left_ne_zero_of_mul f)
          have := gn_ne (right_ne_zero_of_mul f)
          omega
      omega)
    have s75 : sv x n 7 ≤ sv x n 5 := sv_le hx (by omega) (by omega) (by omega)
    have d := dom4 (a := sv x n 5) (b := sv x n 7) (c := 0) (d := 0) le_rfl le_rfl (sv_nn hx _ _) s75
      (gn p + gn q + gn r1 + gn r2 + gn r3 + gn r4) (gn p + gn q + 2 * mn p q) 0 0 4 2 0 0 b5 (by omega) (by omega)
      (by omega)
    rw [K3B]
    unfold conB
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast at d
    linear_combination tp + tq + t1 + t2 + t3' + t4 + b + 2 * l1 + 2 * l2 + 4 * l3 + 2 * d
theorem caseK0 {n p q r1 r2 r3 r4 : ℕ} (hn : Rg n) (hp : 4 ≤ p) (hq : 4 ≤ q) (hpq : p + q ≤ n)
    (h1 : 4 ≤ r1 ∧ r1 ≤ n) (h2 : 4 ≤ r2 ∧ r2 ≤ n) (h3 : 4 ≤ r3 ∧ r3 ≤ n) (h4 : 4 ≤ r4 ∧ r4 ≤ n)
    (ep : p % 2 = 0) (eq : q % 2 = 0) (e1 : r1 % 2 = 0) (e2 : r2 % 2 = 0) (e3 : r3 % 2 = 0) (e4 : r4 % 2 = 0)
    (a6 : six p + six q + six r1 + six r2 + six r3 + six r4 ≤ 4) {l : ℕ} (hl : 3 ≤ l) (hln : l < n) :
    Beat n (conA l [p, q, r1, r2, r3, r4] [(p, q)] n) (conB [p, q, r1, r2, r3, r4] [(p, q)] n) := by
  have h20 := rg20 hn
  have hb : Beat n (cmp K0_A n) (cmp K0_B n) := par hn (fun a b => K0_even n a b) (fun a b => K0_odd n a b)
  have fl : ∀ c, fn c ≤ 1 := fun c => by
    unfold fn
    split <;> omega
  have st : ∀ c, six c + ten c ≤ 1 := fun c => by
    by_cases h : c = 6
    · subst h
      simp [six, ten]
    · simpa [six, ten, h] using fl c
  refine fin hb (fun x hx => ?_) (fun x hx => ?_)
  · have a := sumA2 hx [p, q, r1, r2, r3, r4] (n := n) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    have h := head4 hx h20 hl hln [p, q, r1, r2, r3, r4] [(p, q)]
    simp only [List.map_cons (a := (p, q)), List.map_nil (f := fun p : ℕ × ℕ => (f2 p.1 * S x p.2 + f2 p.2 * S x p.1
      + f2 p.1 * f2 p.2 + if (p.1 + p.2) % 4 = 2 then 0 else g2 p.1 * g2 p.2) * S x (n + 2 - p.1 - p.2)),
      List.sum_cons (a := _ * S x (n + 2 - p - q)), List.sum_nil, add_zero] at h
    have pa := pairA hx (p := p) (q := q) (n := n) (by omega) (by omega) hpq
    have l1 : (fn p : ℝ) * sv x n (p + 2) ≤ fn p * sv x n 8 := lev hx (fun k => by
      have := fn_ne k
      omega)
    have l2 : (fn q : ℝ) * sv x n (q + 2) ≤ fn q * sv x n 8 := lev hx (fun k => by
      have := fn_ne k
      omega)
    have xe : xn p q = fn p * fn q := by
      unfold xn
      rw [gn_zero (c := p) (by omega), zero_mul, ite_self, add_zero]
    have xl : xn p q ≤ 1 := by
      rw [xe]
      exact Nat.mul_le_mul (fl p) (fl q)
    have l3 : (xn p q : ℝ) * sv x n (p + q) ≤ xn p q * sv x n 12 := lev hx (fun k => by
      rw [xe] at k
      have := fn_ne (left_ne_zero_of_mul k)
      have := fn_ne (right_ne_zero_of_mul k)
      omega)
    have s86 : sv x n 8 ≤ sv x n 6 := sv_le hx (by omega) (by omega) (by omega)
    have s108 : sv x n 10 ≤ sv x n 8 := sv_le hx (by omega) (by omega) (by omega)
    have s1210 : sv x n 12 ≤ sv x n 10 := sv_le hx (by omega) (by omega) (by omega)
    have d := dom4 (a := sv x n 6) (b := sv x n 8) (c := sv x n 10) (d := sv x n 12) (sv_nn hx _ _) s1210 s108 s86
      (six p + six q + six r1 + six r2 + six r3 + six r4) (fn p + fn q) (ten p + ten q + ten r1 + ten r2 + ten r3 + ten r4)
      (2 * xn p q) 4 2 2 2 a6 (by have := fl p; have := fl q; omega)
      (by have := fl p; have := fl q; have := st p; have := st q; have := st r1; have := st r2; have := st r3
          have := st r4; omega)
      (by have := fl p; have := fl q; have := st p; have := st q; have := st r1; have := st r2; have := st r3
          have := st r4; omega)
    have es : ([p, q, r1, r2, r3, r4].map six).sum = six p + six q + six r1 + six r2 + six r3 + six r4 := by
      simp [add_assoc]
    have et : ([p, q, r1, r2, r3, r4].map ten).sum = ten p + ten q + ten r1 + ten r2 + ten r3 + ten r4 := by
      simp [add_assoc]
    rw [es, et] at a
    push_cast at a d
    rw [K0A]
    linear_combination h + a + pa + 2 * l1 + 2 * l2 + 4 * l3 + 2 * d
  · have z : ∀ c : ℕ, c % 2 = 0 → g2 c = 0 := fun c h => by
      rw [g2_eq, gn_zero (by omega)]
      simp
    rw [K0B]
    unfold conB
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z p ep, z q eq, z r1 e1, z r2 e2, z r3 e3,
      z r4 e4, zero_mul, mul_zero, add_zero, le_refl]
def R13 (a b c d s : ℕ) : Prop :=
  let p := (a + b) % 4
  let q := (c + d) % 4
  let r1 := (a + c + s) % 4
  let r2 := (a + d + s) % 4
  let r3 := (b + c + s) % 4
  let r4 := (b + d + s) % 4
  let F := fn p + fn q + fn r1 + fn r2 + fn r3 + fn r4
  let G := gn p + gn q + gn r1 + gn r2 + gn r3 + gn r4
  G ≠ 0 → F ≤ 3 ∧ F + fn p + fn q ≤ 4 ∧ F + fn p + fn q + 2 * xn p q ≤ 6 ∧ G ≤ 4 ∧ G + gn p + gn q + 2 * mn p q ≤ 6
instance (a b c d s : ℕ) : Decidable (R13 a b c d s) := by
  unfold R13
  infer_instance
theorem res13 : ∀ a < 4, ∀ b < 4, ∀ c < 4, ∀ d < 4, ∀ s < 4, R13 a b c d s := by decide
theorem fn4 (c : ℕ) : fn (c % 4) = fn c := by simp [fn]
theorem gn4 (c : ℕ) : gn (c % 4) = gn c := by
  simp only [gn]
  rw [Nat.mod_mod_of_dvd c (by norm_num : 2 ∣ 4)]
theorem xn4 (p q : ℕ) : xn (p % 4) (q % 4) = xn p q := by
  simp only [xn, fn4, gn4, ← Nat.add_mod]
theorem mn4 (p q : ℕ) : mn (p % 4) (q % 4) = mn p q := by
  simp only [mn, fn4, gn4]
theorem R13_of (a b c d s : ℕ) : R13 (a % 4) (b % 4) (c % 4) (d % 4) (s % 4) :=
  res13 _ (m4 a) _ (m4 b) _ (m4 c) _ (m4 d) _ (m4 s)
theorem K3res (a b c d s : ℕ) :
    let F := fn (a + b) + fn (c + d) + fn (a + c + s) + fn (a + d + s) + fn (b + c + s) + fn (b + d + s)
    let G := gn (a + b) + gn (c + d) + gn (a + c + s) + gn (a + d + s) + gn (b + c + s) + gn (b + d + s)
    G ≠ 0 → F ≤ 3 ∧ F + fn (a + b) + fn (c + d) ≤ 4
      ∧ F + fn (a + b) + fn (c + d) + 2 * xn (a + b) (c + d) ≤ 6 ∧ G ≤ 4
      ∧ G + gn (a + b) + gn (c + d) + 2 * mn (a + b) (c + d) ≤ 6 := by
  have h := R13_of a b c d s
  have e2 : ∀ u v : ℕ, (u % 4 + v % 4) % 4 = (u + v) % 4 := fun u v => (Nat.add_mod u v 4).symm
  have e3 : ∀ u v w : ℕ, (u % 4 + v % 4 + w % 4) % 4 = (u + v + w) % 4 := fun u v w => by omega
  simp only [R13, e2, e3, fn4, gn4, xn4, mn4] at h
  exact h
def R2 (c d s : ℕ) : Prop :=
  let q := (c + d) % 4
  let r1 := (c + s + 1) % 4
  let r2 := (d + s + 1) % 4
  let r3 := (c + s + 2) % 4
  let r4 := (d + s + 2) % 4
  let F := fn q + fn r1 + fn r2 + fn r3 + fn r4
  let G := gn q + gn r1 + gn r2 + gn r3 + gn r4
  F ≤ 3 ∧ F + fn q + 2 * xn 3 q ≤ 4 ∧ 2 + G + gn q + 2 * mn 3 q ≤ 6
instance (c d s : ℕ) : Decidable (R2 c d s) := by
  unfold R2
  infer_instance
theorem res2 : ∀ c < 4, ∀ d < 4, ∀ s < 4, R2 c d s := by decide
theorem K2res (c d s : ℕ) :
    let F := fn (c + d) + fn (c + s + 1) + fn (d + s + 1) + fn (c + s + 2) + fn (d + s + 2)
    let G := gn (c + d) + gn (c + s + 1) + gn (d + s + 1) + gn (c + s + 2) + gn (d + s + 2)
    F ≤ 3 ∧ F + fn (c + d) + 2 * xn 3 (c + d) ≤ 4 ∧ 2 + G + gn (c + d) + 2 * mn 3 (c + d) ≤ 6 := by
  have h : R2 (c % 4) (d % 4) (s % 4) := res2 _ (m4 c) _ (m4 d) _ (m4 s)
  have e2 : (c % 4 + d % 4) % 4 = (c + d) % 4 := (Nat.add_mod c d 4).symm
  have e3 : ∀ u v w : ℕ, (u % 4 + v % 4 + w) % 4 = (u + v + w) % 4 := fun u v w => by omega
  have x3 : ∀ q, xn 3 (q % 4) = xn 3 q := fun q => xn4 3 q
  have m3 : ∀ q, mn 3 (q % 4) = mn 3 q := fun q => mn4 3 q
  simp only [R2, e2, e3, fn4, gn4, x3, m3] at h
  exact h
theorem caseK13 {n a b c d p q : ℕ} (hn : Rg n) (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : 2 ≤ b) (h4 : 1 ≤ c) (h5 : c ≤ d)
    (h6 : 2 ≤ d) (h7 : 1 ≤ p) (h8 : 1 ≤ q) (hN : a + b + c + d + p + q ≤ n + 2) :
    ∃ l ∈ [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q],
      (∀ k ∈ [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q], l ≤ k) ∧
      Beat n (conA l [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q] [(a + b, c + d)] n)
        (conB [a + b, c + d, a + c + p + q, a + d + p + q, b + c + p + q, b + d + p + q] [(a + b, c + d)] n) := by
  obtain ⟨s, hs⟩ : ∃ s, s = p + q := ⟨_, rfl⟩
  have e : ∀ u v : ℕ, u + v + p + q = u + v + s := fun u v => by omega
  simp only [e]
  have s2 : 2 ≤ s := by omega
  have sn : a + b + c + d + s ≤ n + 2 := by omega
  have all : ∀ k ∈ [a + b, c + d, a + c + s, a + d + s, b + c + s, b + d + s], 3 ≤ k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have key := K3res a b c d s
  have f3 : fn 3 = 0 := rfl
  have g3 : gn 3 = 1 := rfl
  by_cases p3 : a + b = 3
  · refine ⟨3, by simp [p3], all, ?_⟩
    have a1 : a = 1 := by omega
    have b2 : b = 2 := by omega
    rw [p3] at key ⊢
    have G0 : gn 3 + gn (c + d) + gn (a + c + s) + gn (a + d + s) + gn (b + c + s) + gn (b + d + s) ≠ 0 := by
      omega
    obtain ⟨k1, k2, k3, k4, k5⟩ := key G0
    by_cases q3 : c + d = 3
    · have c1 : c = 1 := by omega
      have d2 : d = 2 := by omega
      rw [q3] at k1 k2 k3 k4 k5 ⊢
      refine caseK1 hn (r := [a + c + s, a + d + s, b + c + s, b + d + s]) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> omega
      · intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> omega
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fn]
        split_ifs <;> omega
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gn]
        split_ifs <;> omega
    · have b4 : 4 ≤ c + d := by omega
      have o : gn (a + c + s) + gn (b + c + s) = 1 ∧ gn (a + d + s) + gn (b + d + s) = 1 := by
        unfold gn
        constructor <;> split <;> split <;> omega
      have kk := K2res c d s
      rw [show c + s + 1 = a + c + s by omega, show d + s + 1 = a + d + s by omega,
        show c + s + 2 = b + c + s by omega, show d + s + 2 = b + d + s by omega] at kk
      obtain ⟨j1, j2, j4⟩ := kk
      have kf := K2five (c := c) (d := d) (s := s) b4 s2 h4 h5
      rw [show c + s + 1 = a + c + s by omega, show d + s + 1 = a + d + s by omega,
        show c + s + 2 = b + c + s by omega, show d + s + 2 = b + d + s by omega] at kf
      exact caseK2 (q := c + d) hn b4 (by omega) (by omega) (by omega) (by omega) (by omega) j1 (by omega)
        kf (by omega)
  · have b4 : 4 ≤ a + b := by omega
    by_cases q3 : c + d = 3
    · refine ⟨3, by simp [q3], all, ?_⟩
      have c1 : c = 1 := by omega
      have d2 : d = 2 := by omega
      rw [q3] at key ⊢
      have kk := K2res a b s
      rw [show a + s + 1 = a + c + s by omega, show b + s + 1 = b + c + s by omega,
        show a + s + 2 = a + d + s by omega, show b + s + 2 = b + d + s by omega] at kk
      obtain ⟨j1, j2, j4⟩ := kk
      have xc : xn 3 (a + b) = xn (a + b) 3 := by
        simp only [xn, Nat.add_comm (a + b), Nat.mul_comm]
      have mc : mn 3 (a + b) = mn (a + b) 3 := by
        simp only [mn, Nat.add_comm, Nat.mul_comm]
      have kf := K2five (c := a) (d := b) (s := s) b4 s2 h1 h2
      rw [show a + s + 1 = a + c + s by omega, show b + s + 1 = b + c + s by omega,
        show a + s + 2 = a + d + s by omega, show b + s + 2 = b + d + s by omega] at kf
      have k := caseK2 (q := a + b) (r1 := a + c + s) (r2 := a + d + s) (r3 := b + c + s) (r4 := b + d + s) hn b4
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine fin (l := 3) (n := n) (A' := conA 3 (3 :: (a + b) :: [a + c + s, a + d + s, b + c + s, b + d + s]) [(3, a + b)] n)
        (B' := conB (3 :: (a + b) :: [a + c + s, a + d + s, b + c + s, b + d + s]) [(3, a + b)] n) k ?_ ?_
      · intro x _
        exact (swapA 3 n (a + b) 3 _ x).le
      · intro x _
        exact (swapB n (a + b) 3 _ x).le
    · have b4' : 4 ≤ c + d := by omega
      obtain ⟨l, hl, hmin⟩ := exmin (a + b) [c + d, a + c + s, a + d + s, b + c + s, b + d + s]
      refine ⟨l, hl, hmin, ?_⟩
      have l3 := all l hl
      have ln : l < n := lt_of_le_of_lt (hmin (a + b) (by simp)) (by omega)
      by_cases G0 : gn (a + b) + gn (c + d) + gn (a + c + s) + gn (a + d + s) + gn (b + c + s) + gn (b + d + s) = 0
      · have ev : ∀ k, gn k = 0 → k % 2 = 0 := fun k h => by
          unfold gn at h
          split at h <;> omega
        refine caseK0 hn b4 b4' (by omega) (by omega) (by omega) (by omega) (by omega)
          (ev _ (by omega)) (ev _ (by omega)) (ev _ (by omega)) (ev _ (by omega)) (ev _ (by omega)) (ev _ (by omega))
          ?_ l3 ln
        have pr : ∀ u v : ℕ, ¬(u = 6 ∧ v = 6) → six u + six v ≤ 1 := fun u v h => by
          unfold six
          split <;> split <;> omega
        have one : ∀ u : ℕ, six u ≤ 1 := fun u => by
          unfold six
          split <;> omega
        by_cases h6 : a + b = 6 ∨ c + d = 6
        · have x1 := pr (a + c + s) (b + d + s) (by omega)
          have x2 := pr (a + d + s) (b + c + s) (by omega)
          have := one (a + b)
          have := one (c + d)
          omega
        · have z1 : six (a + b) = 0 := by
            unfold six
            rw [if_neg (by omega)]
          have z2 : six (c + d) = 0 := by
            unfold six
            rw [if_neg (by omega)]
          have := one (a + c + s)
          have := one (a + d + s)
          have := one (b + c + s)
          have := one (b + d + s)
          omega
      · obtain ⟨k1, k2, k3, k4, k5⟩ := key G0
        exact caseK3 hn b4 b4' (by omega) (by omega) (by omega) (by omega) (by omega) k1 k2 k3 k4 k5 l3 ln
theorem ncon : NCon := by
  intro n G K cyc dis hn hc
  cases hc with
  | th4 a b c d h1 h2 h3 h4 h5 φ hφ =>
    have hN : a + b + c + d ≤ n + 2 := by
      have h := Fintype.card_le_of_injective φ φ.injective
      simp [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_succ] at h
      omega
    have R := R4 a b c d
    refine caseC hn ?_ R.1 R.2.1 R.2.2 ?_ (by omega)
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
      have key : b = 2 ∧ c = 2 ∧ d = 2 ∧ a = 1 := by
        unfold t3 at h
        split_ifs at h <;> omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := key
      decide
  | k9 a b c d p h1 h2 h3 h4 h5 h6 h7 φ hφ =>
    have hN : a + b + c + d + p ≤ n + 2 := by
      have h := Fintype.card_le_of_injective φ φ.injective
      simp [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_succ] at h
      omega
    have R := R9 a b c d p
    refine caseC hn ?_ R.1 R.2.1 R.2.2 ?_ (by omega)
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
      have key : a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 2 ∧ p = 1 := by
        unfold t3 at h
        split_ifs at h <;> omega
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := key
      decide
  | k13 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8 φ hφ =>
    have hN : a + b + c + d + p + q ≤ n + 2 := by
      have h := Fintype.card_le_of_injective φ φ.injective
      simp [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_succ] at h
      omega
    exact caseK13 hn h1 h2 h3 h4 h5 h6 h7 h8 hN
  | k14 a b c d e f h1 h2 h3 h4 h5 h6 φ hφ =>
    have hN : a + b + c + d + e + f ≤ n + 2 := by
      have h := Fintype.card_le_of_injective φ φ.injective
      simp [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_succ] at h
      omega
    have R := R14 a b c d e f
    refine caseC hn ?_ R.1 R.2.1 R.2.2 ?_ (by omega)
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
      have q1 : t3 (a + d + f + c) = 0 := if_neg (by omega)
      have q2 : t3 (a + e + f + b) = 0 := if_neg (by omega)
      have q3 : t3 (b + d + e + c) = 0 := if_neg (by omega)
      have key : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 := by
        rw [q1, q2, q3] at h
        unfold t3 at h
        split_ifs at h <;> omega
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := key
      decide
end Tri.Num3

end

section

namespace Tri.Glue
open Bic Finset
open scoped Classical
theorem chain_eq (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) :
    (SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
      match p, q with
      | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
      | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
      | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
      | _, _ => False) = Chain k s t := by
  unfold Chain
  congr 1
  funext p q
  rcases p with a | a <;> rcases q with b | b <;> rfl
theorem emb_of {U V : Type} [Fintype U] [DecidableEq V] {G : SimpleGraph V} {H H' : SimpleGraph U} (e : H = H')
    (φ : H ↪g G) : ∃ ψ : H' ↪g G, rng ψ = univ.image φ := by
  subst e
  exact ⟨φ, by ext a; simp [rng]⟩
theorem peel_of {V : Type} [DecidableEq V] {G : SimpleGraph V} {K T : Finset V}
    (h : ∀ Q : Finset V → Prop, Q K →
      (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T) : Peel G K T :=
  h (Peel G K) Peel.base fun _ w q h1 h2 => Peel.add w q h1 h2
end Tri.Glue

end

section

namespace Tri.Glue
open Bic Finset
open scoped Classical
theorem S_pair (x : ℝ) (m : ℕ) :
    (Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m) = (S x m, S x (m + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show ((Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m).2, _) = _
    rw [ih]
    rfl
theorem det_W {n : ℕ} (G : SimpleGraph (Fin n)) (x : ℝ) :
    (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det = Complex.normSq (W G univ x) := by
  have hA : (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix
  have hW : W G univ x =
      Matrix.det ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (G.adjMatrix ℝ).map (algebraMap ℝ ℂ)) := by
    unfold W
    refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun i : Fin n => mem_univ i)) _)
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.subtypeUnivEquiv_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
    by_cases h : (i : Fin n) = j
    · have h' : ¬ G.Adj (i : Fin n) j := h ▸ G.irrefl
      rw [if_pos h, if_pos h, if_neg h', map_zero, mul_one, mul_zero, add_zero]
    · by_cases h' : G.Adj (i : Fin n) j
      · rw [if_neg h, if_neg h, if_pos h', if_pos h', map_one, mul_one, mul_zero, zero_add]
      · rw [if_neg h, if_neg h, if_neg h', if_neg h', map_zero, mul_zero, mul_zero, add_zero]
  rw [OMA.R_tricyclic_graph_maximal_energy_R1.det_eig _ hA x, hW,
    OMA.R_tricyclic_graph_maximal_energy_R1.det_lin _ hA x _ Complex.I_mul_I, map_prod]
  refine prod_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply]
  ring
theorem toB {n : ℕ} (G : SimpleGraph (Fin n)) {a b : ℝ → ℝ} (F : ℝ → ℝ) (hF : ∀ x, F x = Tri.F n x) (hb : Beat n a b)
    (h : ∀ x : ℝ, 0 < x → |(W G univ x).re| ≤ a x ∧ |(W G univ x).im| ≤ b x) :
    (∀ x, 0 < x → (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det < F x ^ 2) ∨
      ∃ (m : ℕ) (p q : Fin m → ℝ), ∑ i, |p i| < ∑ i, |q i| ∧ ∀ x, 0 < x →
        (∏ i, (x ^ 2 + q i ^ 2)) * (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det ≤
          (∏ i, (x ^ 2 + p i ^ 2)) * F x ^ 2 := by
  have key : ∀ x : ℝ, 0 < x → Complex.normSq (W G univ x) ≤ a x ^ 2 + b x ^ 2 := fun x hx => by
    rw [Tri.nsq]; exact add_le_add (Tri.sq_le_of_abs (h x hx).1) (Tri.sq_le_of_abs (h x hx).2)
  rcases hb with hb | ⟨m, p, q, hpq, hb⟩
  · exact Or.inl fun x hx => by rw [det_W, hF]; exact (key x hx).trans_lt (hb x hx)
  · refine Or.inr ⟨m, p, q, hpq, fun x hx => ?_⟩
    rw [det_W, hF]
    exact (mul_le_mul_of_nonneg_left (key x hx) (prod_nonneg fun i _ => by positivity)).trans (hb x hx)
end Tri.Glue

end

section

open Bic Finset Tri Tri.Glue
open scoped Classical
theorem OMA.solution : OMA.R_tricyclic_graph_maximal_energy_R1.H2 := by
  intro n hn G Ch Pl S F D B
  have hCh : ∀ v m k s t, Ch v m k s t = Chain k s t := fun v m k s t => chain_eq v m k s t
  have hS : S = fun x m => Bic.S x m := funext fun x => funext fun m => congrArg Prod.fst (S_pair x m)
  have hF : ∀ x, F x = Tri.F n x := fun x => by simp only [F, hS, Tri.F]
  have main : ∀ (K : Finset (Fin n)) (cyc : List ℕ) (dis : List (ℕ × ℕ)), Con G K cyc dis → Pl K univ → B := by
    intro K cyc dis hK hPl
    obtain ⟨l, hl, hmin, hB⟩ := Tri.Num3.ncon n G K cyc dis hn hK
    have L := Tri.TriCon.lCon (Fin n) G K univ cyc dis hK (peel_of hPl) l hl hmin
    simp only [card_univ, Fintype.card_fin] at L
    exact toB G F hF hB L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k h01 h12 h23 h1
    have e : k = ![k 0 + 1 - 1, k 1 + 1 - 1, k 2 + 1 - 1, k 3 + 1 - 1] := by
      funext i
      fin_cases i <;> rfl
    have a1 : 1 ≤ k 0 + 1 := by omega
    have a2 : k 0 + 1 ≤ k 1 + 1 := by omega
    have a3 : k 1 + 1 ≤ k 2 + 1 := by omega
    have a4 : k 2 + 1 ≤ k 3 + 1 := by omega
    have a5 : 2 ≤ k 1 + 1 := by omega
    generalize k 0 + 1 = a, k 1 + 1 = b, k 2 + 1 = c, k 3 + 1 = d at e a1 a2 a3 a4 a5
    subst e
    intro φ hPl
    obtain ⟨ψ, h⟩ := emb_of (hCh _ _ _ _ _) φ
    rw [← h] at hPl
    exact main _ _ _ (Con.th4 a b c d a1 a2 a3 a4 a5 ψ rfl) hPl
  · intro k h01 h1 h23 h3
    have e : k = ![k 0 + 1 - 1, k 1 + 1 - 1, k 2 + 1 - 1, k 3 + 1 - 1, k 4 + 1 - 1] := by
      funext i
      fin_cases i <;> rfl
    have a1 : 1 ≤ k 0 + 1 := by omega
    have a2 : k 0 + 1 ≤ k 1 + 1 := by omega
    have a3 : 2 ≤ k 1 + 1 := by omega
    have a4 : 1 ≤ k 2 + 1 := by omega
    have a5 : k 2 + 1 ≤ k 3 + 1 := by omega
    have a6 : 2 ≤ k 3 + 1 := by omega
    have a7 : 1 ≤ k 4 + 1 := by omega
    generalize k 0 + 1 = a, k 1 + 1 = b, k 2 + 1 = c, k 3 + 1 = d, k 4 + 1 = p at e a1 a2 a3 a4 a5 a6 a7
    subst e
    intro φ hPl
    obtain ⟨ψ, h⟩ := emb_of (hCh _ _ _ _ _) φ
    rw [← h] at hPl
    exact main _ _ _ (Con.k9 a b c d p a1 a2 a3 a4 a5 a6 a7 ψ rfl) hPl
  · intro k h01 h1 h23 h3
    have e : k = ![k 0 + 1 - 1, k 1 + 1 - 1, k 2 + 1 - 1, k 3 + 1 - 1, k 4 + 1 - 1, k 5 + 1 - 1] := by
      funext i
      fin_cases i <;> rfl
    have a1 : 1 ≤ k 0 + 1 := by omega
    have a2 : k 0 + 1 ≤ k 1 + 1 := by omega
    have a3 : 2 ≤ k 1 + 1 := by omega
    have a4 : 1 ≤ k 2 + 1 := by omega
    have a5 : k 2 + 1 ≤ k 3 + 1 := by omega
    have a6 : 2 ≤ k 3 + 1 := by omega
    have a7 : 1 ≤ k 4 + 1 := by omega
    have a8 : 1 ≤ k 5 + 1 := by omega
    generalize k 0 + 1 = a, k 1 + 1 = b, k 2 + 1 = c, k 3 + 1 = d, k 4 + 1 = p, k 5 + 1 = q at e a1 a2 a3 a4 a5 a6 a7 a8
    subst e
    intro φ hPl
    obtain ⟨ψ, h⟩ := emb_of (hCh _ _ _ _ _) φ
    rw [← h] at hPl
    exact main _ _ _ (Con.k13 a b c d p q a1 a2 a3 a4 a5 a6 a7 a8 ψ rfl) hPl
  · intro k
    have e : k = ![k 0 + 1 - 1, k 1 + 1 - 1, k 2 + 1 - 1, k 3 + 1 - 1, k 4 + 1 - 1, k 5 + 1 - 1] := by
      funext i
      fin_cases i <;> rfl
    have a1 : 1 ≤ k 0 + 1 := by omega
    have a2 : 1 ≤ k 1 + 1 := by omega
    have a3 : 1 ≤ k 2 + 1 := by omega
    have a4 : 1 ≤ k 3 + 1 := by omega
    have a5 : 1 ≤ k 4 + 1 := by omega
    have a6 : 1 ≤ k 5 + 1 := by omega
    generalize k 0 + 1 = a, k 1 + 1 = b, k 2 + 1 = c, k 3 + 1 = d, k 4 + 1 = p, k 5 + 1 = q at e a1 a2 a3 a4 a5 a6
    subst e
    intro φ hPl
    obtain ⟨ψ, h⟩ := emb_of (hCh _ _ _ _ _) φ
    rw [← h] at hPl
    exact main _ _ _ (Con.k14 a b c d p q a1 a2 a3 a4 a5 a6 ψ rfl) hPl

end
