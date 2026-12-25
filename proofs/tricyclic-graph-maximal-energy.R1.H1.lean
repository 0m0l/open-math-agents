import OMAReductions.R_tricyclic_graph_maximal_energy_R1
import Mathlib

/-!
Step H1 of the reduction R1 of `tricyclic-graph-maximal-energy`.

Classification of the connected graphs with n + 2 edges by their core.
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
abbrev cyc1 (l : ℕ) := Chain (B := Fin 1) (ι := Fin 1) (fun _ => l - 1) (fun _ => 0) (fun _ => 0)
abbrev cyc2 (a b : ℕ) := Chain (B := Fin 2) (ι := Fin 2) ![a - 1, b - 1] (fun _ => 0) (fun _ => 1)
abbrev fig8 (r s : ℕ) := Chain (B := Fin 1) (ι := Fin 2) ![r - 1, s - 1] (fun _ => 0) (fun _ => 0)
abbrev dumb (r s d : ℕ) := Chain (B := Fin 2) (ι := Fin 3) ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1]
abbrev theta (a b c : ℕ) := Chain (B := Fin 2) (ι := Fin 3) ![a - 1, b - 1, c - 1] (fun _ => 0) (fun _ => 1)
abbrev rng {U V : Type} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} (φ : H ↪g G) : Finset V := univ.map φ.toEmbedding
noncomputable def om (r : ℕ) : ℂ := -(-Complex.I) ^ r
noncomputable def zc (x : ℝ) (r : ℕ) : ℂ := (S x r : ℂ) + 2 * om r
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
def IsCyc (C : Finset V) (l : ℕ) : Prop :=
  3 ≤ l ∧ C.card = l ∧ (∀ x : ℝ, 0 < x → W G C x = S x (l + 2) + zc x l) ∧ ∀ z ∈ C, Peel G ∅ (C.erase z)
noncomputable def twoW (r s N : ℕ) (x : ℝ) : ℂ :=
  S x N + zc x r * S x (N - r) + zc x s * S x (N - s) + zc x r * zc x s * S x (N - r - s)
def IsTwo (K : Finset V) (r s : ℕ) : Prop :=
  3 ≤ r ∧ 3 ≤ s ∧ r + s ≤ K.card + 1 ∧ (∀ x : ℝ, 0 < x → W G K x = twoW r s (K.card + 2) x) ∧
  ∀ z ∈ K, Peel G ∅ (K.erase z) ∨ (∃ C, IsCyc G C r ∧ Peel G C (K.erase z)) ∨ (∃ C, IsCyc G C s ∧ Peel G C (K.erase z)) ∨
    ∃ C D, IsCyc G C r ∧ IsCyc G D s ∧ Disjoint C D ∧ (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) ∧ Peel G (C ∪ D) (K.erase z)
noncomputable def thetaW (a b c : ℕ) (x : ℝ) : ℂ :=
  S x (a + b + c + 1) + S x (a + b) * S x (c + 1) + S x (a + b + c - 1) - S x (c - 1) * S x a * S x b
    + 2 * om (a + b) * S x (c + 1) + 2 * om (a + c) * S x (b + 1) + 2 * om (b + c) * S x (a + 1)
def IsTheta (K : Finset V) (a b c : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 2 ≤ b ∧ K.card + 1 = a + b + c ∧ (∀ x : ℝ, 0 < x → W G K x = thetaW a b c x) ∧
  ∀ z ∈ K, Peel G ∅ (K.erase z) ∨
    ∃ C l, (l = a + b ∨ l = a + c ∨ l = b + c) ∧ IsCyc G C l ∧ Peel G C (K.erase z)
end
def f2 (r : ℕ) : ℝ := if r % 4 = 2 then 2 else 0
def F (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * (S x 6 + 2) * S x (n - 4) + (S x 6 + 2) ^ 2 * S x (n - 10)
def thA (a b c n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + S x (a + b) * S x (n + 2 - (a + b)) + S x n
    + f2 (a + b) * S x (n + 2 - (a + b)) + f2 (a + c) * S x (n + 2 - (a + c)) + f2 (b + c) * S x (n + 2 - (b + c))
def WEmb : Prop := ∀ (U V : Type) [DecidableEq U] [DecidableEq V] [Fintype U] (H : SimpleGraph U) (G : SimpleGraph V)
  (φ : H ↪g G) (T : Finset U) (x : ℝ), W G (T.map φ.toEmbedding) x = W H T x
def PeelCore : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V),
  ∃ K ⊆ T, Peel G K T ∧ ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
def ValCyc : Prop := ∀ x : ℝ, 0 < x → (∀ l, 3 ≤ l → W (cyc1 l) univ x = S x (l + 2) + zc x l) ∧
  ∀ a b, 1 ≤ a → 1 ≤ b → 3 ≤ a + b → W (cyc2 a b) univ x = S x (a + b + 2) + zc x (a + b)
def ValTwo : Prop := ∀ x : ℝ, 0 < x → ∀ r s, 3 ≤ r → 3 ≤ s → W (fig8 r s) univ x = twoW r s (r + s + 1) x ∧
  ∀ d, 1 ≤ d → W (dumb r s d) univ x = twoW r s (r + s + d + 1) x
def ValTheta : Prop := ∀ x : ℝ, 0 < x → ∀ a b c, 1 ≤ a → 2 ≤ b → 2 ≤ c → W (theta a b c) univ x = thetaW a b c x
def CoreTwo : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (r s : ℕ), 3 ≤ r → 3 ≤ s →
  (∀ φ : fig8 r s ↪g G, IsTwo G (rng φ) r s) ∧ ∀ d, 1 ≤ d → ∀ φ : dumb r s d ↪g G, IsTwo G (rng φ) r s
def CoreTheta : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (a b c : ℕ), 1 ≤ a → a ≤ b → b ≤ c → 2 ≤ b →
  ∀ φ : theta a b c ↪g G, IsTheta G (rng φ) a b c
def StructHom : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → G.edgeSet.ncard = n + 1 →
  (∃ r s, 3 ≤ r ∧ r ≤ s ∧ ∃ φ : fig8 r s →g G, Function.Injective φ) ∨
  (∃ r s d, 3 ≤ r ∧ r ≤ s ∧ 1 ≤ d ∧ ∃ φ : dumb r s d →g G, Function.Injective φ) ∨
  (∃ a b c, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 2 ≤ b ∧ ∃ φ : theta a b c →g G, Function.Injective φ)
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
def EndCyc {V : Type} [DecidableEq V] (G : SimpleGraph V) (C R K0 : Finset V) (u : V) (t : ℕ) : Prop :=
  IsCyc G C t ∧ C ∩ R = {u} ∧ (∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧ Peel G K0 R
def CycEmb {V : Type} [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (t : ℕ) : Prop := ∃ ψ : cyc1 t ↪g G, rng ψ = C
def TwoEmb {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (r s : ℕ) : Prop :=
  (∃ φ : fig8 r s ↪g G, rng φ = K) ∨ ∃ d, 1 ≤ d ∧ ∃ φ : dumb r s d ↪g G, rng φ = K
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
end Tri

end

section

namespace Bic
theorem S_two (x : ℝ) : S x 2 = 1 := by simp [S]
theorem S_rec (x : ℝ) (j : ℕ) : S x (j + 2) = x * S x (j + 1) + S x j := rfl
theorem S_nn {x : ℝ} (hx : 0 < x) : ∀ j, 0 ≤ S x j
  | 0 => by simp [S]
  | 1 => by simp [S]
  | (j + 2) => by have := S_nn hx j; have := S_nn hx (j + 1); rw [S_rec]; positivity
theorem S_pos {x : ℝ} (hx : 0 < x) : ∀ j, 0 < S x (j + 2)
  | 0 => by simp [S]
  | (j + 1) => by
    rw [S_rec]
    have h1 := S_pos hx j
    have h2 := S_nn hx (j + 1)
    positivity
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
theorem Rec.add {x : ℝ} {m : ℕ} {f g : ℕ → ℝ} (hf : Rec x m f) (hg : Rec x m g) : Rec x m (fun n => f n + g n) :=
  fun j hj => by simp only [hf j hj, hg j hj]; ring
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
theorem peelCoreI : PeelCore := fun _ _ G T => peelCore G T
end Bic.BicW

end

section

namespace Bic.BicVal
open Bic Finset Matrix Complex
noncomputable def N (x : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if i = j then (x : ℂ) else if j.val = i.val + 1 ∨ i.val = j.val + 1 then I else 0
theorem N_sub (x : ℝ) (k : ℕ) : (N x (k + 1)).submatrix Fin.succ Fin.succ = N x k := by
  ext i j
  simp [N, Fin.succ_inj]
theorem det_N (x : ℝ) : ∀ k, (N x k).det = (S x (k + 2) : ℂ)
  | 0 => by simp [S]
  | 1 => by simp [N, S]
  | (k + 2) => by
    have h1 := det_N x (k + 1)
    have h2 := det_N x k
    have hm : ((N x (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).det = I * (N x k).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
      · have e : ((N x (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ = N x k := by
          ext i j
          simp [N, Fin.succ_inj]
        rw [e]
        simp [N, Fin.ext_iff]
      · intro i _
        simp [N, Fin.ext_iff]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · have e0 : (N x (k + 2)).submatrix Fin.succ (Fin.succAbove 0) = N x (k + 1) := by
        rw [Fin.succAbove_zero, N_sub]
      have a0 : N x (k + 2) 0 0 = x := by simp [N]
      have a1 : N x (k + 2) 0 (Fin.succ 0) = I := by simp [N, Fin.ext_iff]
      have s1 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
      rw [e0, a0, a1, s1, hm, h1, h2, S_rec x (k + 2)]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      push_cast
      linear_combination (-(S x (k + 2) : ℂ)) * I_mul_I
    · intro i _
      have : N x (k + 2) 0 i.succ.succ = 0 := by simp [N, Fin.ext_iff]
      rw [this]; ring
noncomputable def g (x : ℝ) (k m : ℕ) : ℂ := (-I) ^ m * (S x (k - m + 1) : ℂ) / (S x (k + 2) : ℂ)
theorem sum_up (k j : ℕ) (hj : j < k) (f : ℕ → ℂ) (hf : f k = 0) :
    (∑ l : Fin k, if l.val = j + 1 then f l.val else 0) = f (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = j + 1 then f l else 0), Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have : j + 1 = k := by simp at h; omega
    rw [this, hf]
theorem sum_down (k j : ℕ) (hj : j < k) (f : ℕ → ℂ) :
    (∑ l : Fin k, if j = l.val + 1 then f l.val else 0) = if j = 0 then 0 else f (j - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if j = l + 1 then f l else 0)]
  split_ifs with h
  · subst h; simp
  · rw [Finset.sum_eq_single (j - 1)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hb; exact absurd (Finset.mem_range.2 (by omega)) hb
theorem N_g {x : ℝ} (hx : 0 < x) (k : ℕ) (j : Fin k) :
    ∑ l, N x k j l * g x k l.val = if j.val = 0 then 1 else 0 := by
  have hP : (S x (k + 2) : ℂ) ≠ 0 := by exact_mod_cast (S_pos hx k).ne'
  have hk : g x k k = 0 := by simp [g, S]
  have e : ∀ l : Fin k, N x k j l * g x k l.val = (if j = l then (x : ℂ) * g x k l.val else 0)
      + I * (if l.val = j.val + 1 then g x k l.val else 0) + I * (if j.val = l.val + 1 then g x k l.val else 0) := by
    intro l
    by_cases h : j = l
    · subst h; simp [N]
    · have h' : j.val ≠ l.val := fun c => h (Fin.ext c)
      simp only [N, of_apply, if_neg h]
      by_cases h1 : l.val = j.val + 1
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by omega)]; ring
      · by_cases h2 : j.val = l.val + 1
        · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; ring
        · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sum_up k j.val j.isLt (g x k) hk, sum_down k j.val j.isLt (g x k)]
  obtain ⟨j, hj⟩ := j
  simp only
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m + 1 := ⟨k - j - 1, by omega⟩
  have a1 : j + m + 1 - (j + 1) + 1 = m + 1 := by omega
  cases j with
  | zero =>
    simp only [if_true, mul_zero, add_zero, g, a1, pow_zero, one_mul]
    have b1 : 0 + m + 1 - 0 + 1 = m + 2 := by omega
    have b2 : 0 + m + 1 + 2 = (m + 1) + 2 := by omega
    rw [b2] at hP ⊢
    simp only [pow_one, Nat.zero_add]
    rw [S_rec x (m + 1)] at hP ⊢
    push_cast at hP ⊢
    field_simp
    linear_combination (-(S x (m + 1) : ℂ)) * I_sq
  | succ i =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, g, a1]
    have b1 : i + 1 + m + 1 - (i + 1) + 1 = m + 2 := by omega
    have b2 : i + 1 + m + 1 - i + 1 = m + 3 := by omega
    have b3 : S x (m + 3) = x * S x (m + 2) + S x (m + 1) := S_rec x (m + 1)
    rw [b1, b2, b3]
    push_cast
    simp only [pow_succ]
    linear_combination ((-I) ^ i * (S x (m + 1) : ℂ) * I / (S x (i + 1 + m + 1 + 2) : ℂ)) * I_sq
theorem N_rev (x : ℝ) (k : ℕ) (i j : Fin k) : N x k i.rev j.rev = N x k i j := by
  have h : (j.rev.val = i.rev.val + 1 ∨ i.rev.val = j.rev.val + 1) ↔ (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
    simp only [Fin.val_rev]; omega
  simp only [N, of_apply, Fin.rev_inj, h]
theorem N_g' {x : ℝ} (hx : 0 < x) (k : ℕ) (j : Fin k) :
    ∑ l, N x k j l * g x k l.rev.val = if j.val + 1 = k then 1 else 0 := by
  have h := N_g hx k j.rev
  rw [← Equiv.sum_comp Fin.revPerm] at h
  simp only [Fin.revPerm_apply, N_rev] at h
  rw [h]
  have : j.rev.val = 0 ↔ j.val + 1 = k := by simp only [Fin.val_rev]; omega
  simp only [this]
theorem det_blocks {n : ℕ} (k : Fin n → ℕ) (d : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    (blockDiagonal' d).det = ∏ i, (d i).det := by
  rw [(blockTriangular_blockDiagonal' d).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : Fin (k i) ≃ {p : Σ i, Fin (k i) // p.1 = i} :=
    { toFun := fun j => ⟨⟨i, j⟩, rfl⟩
      invFun := fun p => Fin.cast (congrArg k p.2) p.1.2
      left_inv := fun j => rfl
      right_inv := fun p => by
        obtain ⟨⟨a, b⟩, h⟩ := p
        subst h
        rfl }
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext a b
  simp [e, toSquareBlock_def, blockDiagonal'_apply_eq]
noncomputable def al (x : ℝ) (k : ℕ) : ℂ := (S x (k + 1) : ℂ) / (S x (k + 2) : ℂ)
noncomputable def be (x : ℝ) (k : ℕ) : ℂ := I * (-I) ^ k / (S x (k + 2) : ℂ)
def d1 {B : Type} [DecidableEq B] (a b : B) : ℂ := if a = b then 1 else 0
noncomputable def T {B : Type} [DecidableEq B] (x : ℝ) (k : ℕ) (s t a b : B) : ℂ :=
  (d1 s a * d1 s b + d1 t a * d1 t b) * al x k + (d1 s a * d1 t b + d1 t a * d1 s b) * be x k
theorem chain_det {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} (k : Fin n → ℕ) (s t : Fin n → B)
    (h1 : ∀ i, s i = t i → 2 ≤ k i)
    (h2 : ∀ i j, k i = 0 → k j = 0 → (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j)
    {x : ℝ} (hx : 0 < x) :
    W (Chain k s t) univ x = (∏ i, (S x (k i + 2) : ℂ)) *
      (Matrix.of fun a b : B => (if a = b then (x : ℂ) else 0) + ∑ i, T x (k i) (s i) (t i) a b).det := by
  classical
  let M : Matrix (B ⊕ Σ i, Fin (k i)) (B ⊕ Σ i, Fin (k i)) ℂ :=
    Matrix.of fun u v => if u = v then (x : ℂ) else if (Chain k s t).Adj u v then I else 0
  have hW : W (Chain k s t) univ x = M.det := by
    unfold W
    convert det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun v => Finset.mem_univ v)) M using 2
    ext ⟨i, hi⟩ ⟨j, hj⟩
    by_cases h : i = j
    · subst h; simp [M]
    · have h' : (⟨i, hi⟩ : (univ : Finset (B ⊕ Σ i, Fin (k i)))) ≠ ⟨j, hj⟩ := fun c => h (congrArg Subtype.val c)
      rw [of_apply, if_neg h', submatrix_apply]
      exact (if_neg h).symm
  let Y : Matrix (Σ i, Fin (k i)) B ℂ :=
    Matrix.of fun p b => I * (d1 (s p.1) b * g x (k p.1) p.2.val + d1 (t p.1) b * g x (k p.1) p.2.rev.val)
  have hD : M.toBlocks₂₂ = blockDiagonal' (fun i => N x (k i)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst h
      rw [blockDiagonal'_apply_eq]
      by_cases hab : a = b
      · subst hab; simp [toBlocks₂₂, M, N]
      · have hv : a.val ≠ b.val := fun c => hab (Fin.ext c)
        simp [toBlocks₂₂, M, N, Chain, chainRel, hab]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      have h' : ¬ j = i := fun c => h c.symm
      simp [toBlocks₂₂, M, Chain, chainRel, h, h']
  have hB : ∀ a (p : Σ i, Fin (k i)), M.toBlocks₁₂ a p
      = I * (d1 (s p.1) a * (if p.2.val = 0 then 1 else 0) + d1 (t p.1) a * (if p.2.val + 1 = k p.1 then 1 else 0)) := by
    intro a p
    have hex : ¬ ((s p.1 = a ∧ p.2.val = 0) ∧ (t p.1 = a ∧ p.2.val + 1 = k p.1)) := by
      rintro ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩
      have := h1 p.1 (u1.trans u3.symm)
      omega
    have hm : M.toBlocks₁₂ a p = if (s p.1 = a ∧ p.2.val = 0) ∨ (t p.1 = a ∧ p.2.val + 1 = k p.1) then I else 0 := by
      simp [toBlocks₁₂, M, Chain, chainRel]
    rw [hm]
    unfold d1
    by_cases u : s p.1 = a ∧ p.2.val = 0
    · have v : ¬ (t p.1 = a ∧ p.2.val + 1 = k p.1) := fun v => hex ⟨u, v⟩
      rw [if_pos (Or.inl u), if_pos u.1, if_pos u.2]
      by_cases w : t p.1 = a
      · rw [if_neg (fun c => v ⟨w, c⟩)]; ring
      · rw [if_neg w]; ring
    · have z : (if s p.1 = a then (1 : ℂ) else 0) * (if p.2.val = 0 then 1 else 0) = 0 := by
        split_ifs <;> first | exact absurd ⟨by assumption, by assumption⟩ u | ring
      rw [z, zero_add]
      by_cases v : t p.1 = a ∧ p.2.val + 1 = k p.1
      · rw [if_pos (Or.inr v), if_pos v.1, if_pos v.2]; ring
      · rw [if_neg (not_or.2 ⟨u, v⟩)]
        split_ifs <;> first | exact absurd ⟨by assumption, by assumption⟩ v | ring
  have hC : M.toBlocks₂₁ = blockDiagonal' (fun i => N x (k i)) * Y := by
    ext ⟨i, j⟩ b
    have hs : M.toBlocks₂₁ ⟨i, j⟩ b = M.toBlocks₁₂ b ⟨i, j⟩ := by
      simp [toBlocks₂₁, toBlocks₁₂, M, SimpleGraph.adj_comm]
    have hr : (blockDiagonal' (fun i => N x (k i)) * Y) ⟨i, j⟩ b = ∑ l : Fin (k i), N x (k i) j l * Y ⟨i, l⟩ b := by
      rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp [blockDiagonal'_apply_eq]
      · intro c _ hc
        exact Finset.sum_eq_zero fun l _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hc), zero_mul]
      · simp
    have e : ∀ l : Fin (k i), N x (k i) j l * Y ⟨i, l⟩ b
        = I * d1 (s i) b * (N x (k i) j l * g x (k i) l.val) + I * d1 (t i) b * (N x (k i) j l * g x (k i) l.rev.val) := by
      intro l; simp only [Y, of_apply]; ring
    rw [hs, hB, hr]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, N_g hx, N_g' hx]
    ring
  have hsch : M.det = (M.toBlocks₁₁ - M.toBlocks₁₂ * Y).det * (blockDiagonal' (fun i => N x (k i))).det := by
    have e : M = fromBlocks (M.toBlocks₁₁ - M.toBlocks₁₂ * Y) M.toBlocks₁₂ 0 (blockDiagonal' (fun i => N x (k i)))
        * fromBlocks 1 0 Y 1 := by
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, sub_add_cancel]
      rw [← hC, ← hD, fromBlocks_toBlocks]
    conv_lhs => rw [e]
    rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, mul_one, mul_one]
  rw [hW, hsch, det_blocks, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => det_N x (k i)
  congr 1
  ext a b
  have hA : M.toBlocks₁₁ a b = (if a = b then (x : ℂ) else 0)
      + ∑ i, (if k i = 0 then I * (d1 (s i) a * d1 (t i) b + d1 (t i) a * d1 (s i) b) else 0) := by
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_zero, add_zero]
      · simp [toBlocks₁₁, M]
      intro i _
      split_ifs with hk
      · have : ¬ (s i = a ∧ t i = a) := fun c => by
          have := h1 i (c.1.trans c.2.symm); omega
        unfold d1
        split_ifs with c1 c2 <;> first | (exact absurd ⟨by assumption, by assumption⟩ this) | ring
      · rfl
    · have hm : M.toBlocks₁₁ a b = if (∃ i, k i = 0 ∧ s i = a ∧ t i = b) ∨ (∃ i, k i = 0 ∧ s i = b ∧ t i = a)
          then I else 0 := by
        simp [toBlocks₁₁, M, Chain, chainRel, hab]
      rw [hm, if_neg hab, zero_add]
      by_cases hex : (∃ i, k i = 0 ∧ s i = a ∧ t i = b) ∨ (∃ i, k i = 0 ∧ s i = b ∧ t i = a)
      · rw [if_pos hex]
        obtain ⟨i, hk, hi⟩ : ∃ i, k i = 0 ∧ ((s i = a ∧ t i = b) ∨ (s i = b ∧ t i = a)) := by
          rcases hex with ⟨i, hk, hi⟩ | ⟨i, hk, hi⟩
          · exact ⟨i, hk, Or.inl hi⟩
          · exact ⟨i, hk, Or.inr hi⟩
        rw [Finset.sum_eq_single i]
        · rcases hi with ⟨u, v⟩ | ⟨u, v⟩ <;> simp [hk, d1, u, v, hab, Ne.symm hab]
        · intro j _ hj
          split_ifs with hkj
          · have n1 : ¬ (s j = a ∧ t j = b) := fun c => hj <| h2 j i hkj hk <| by
              rcases hi with ⟨u, v⟩ | ⟨u, v⟩
              · exact Or.inl ⟨c.1.trans u.symm, c.2.trans v.symm⟩
              · exact Or.inr ⟨c.1.trans v.symm, c.2.trans u.symm⟩
            have n2 : ¬ (t j = a ∧ s j = b) := fun c => hj <| h2 j i hkj hk <| by
              rcases hi with ⟨u, v⟩ | ⟨u, v⟩
              · exact Or.inr ⟨c.2.trans v.symm, c.1.trans u.symm⟩
              · exact Or.inl ⟨c.2.trans u.symm, c.1.trans v.symm⟩
            unfold d1
            split_ifs <;> first
              | (exact absurd ⟨by assumption, by assumption⟩ n1)
              | (exact absurd ⟨by assumption, by assumption⟩ n2)
              | ring
          · rfl
        · simp
      · rw [if_neg hex, Finset.sum_eq_zero]
        intro i _
        split_ifs with hk
        · have n1 : ¬ (s i = a ∧ t i = b) := fun c => hex (Or.inl ⟨i, hk, c⟩)
          have n2 : ¬ (t i = a ∧ s i = b) := fun c => hex (Or.inr ⟨i, hk, c.2, c.1⟩)
          unfold d1
          split_ifs <;> first
            | (exact absurd ⟨by assumption, by assumption⟩ n1)
            | (exact absurd ⟨by assumption, by assumption⟩ n2)
            | ring
        · rfl
  have hBY : (M.toBlocks₁₂ * Y) a b = ∑ i, ∑ j : Fin (k i), M.toBlocks₁₂ a ⟨i, j⟩ * Y ⟨i, j⟩ b := by
    rw [mul_apply, Fintype.sum_sigma]
  rw [Matrix.sub_apply, hA, hBY, of_apply, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hB, Y, of_apply, T]
  rcases Nat.eq_zero_or_pos (k i) with hk | hk
  · have : IsEmpty (Fin (k i)) := by rw [hk]; infer_instance
    rw [if_pos hk]
    simp [hk, al, be, S]
    ring
  · obtain ⟨m, hm⟩ : ∃ m, k i = m + 1 := ⟨k i - 1, by omega⟩
    rw [if_neg (by omega), zero_sub]
    have key : ∀ m, m = k i → ∀ f : Fin m → ℂ, ∀ h0 : 0 < m,
        (∑ j : Fin m, (if j.val = 0 then f j else 0)) = f ⟨0, h0⟩ ∧
        (∑ j : Fin m, (if j.val + 1 = m then f j else 0)) = f ⟨m - 1, by omega⟩ := by
      intro m _ f h0
      constructor
      · rw [Finset.sum_eq_single ⟨0, h0⟩]
        · simp
        · intro c _ hc; rw [if_neg (fun e => hc (Fin.ext e))]
        · simp
      · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · rw [if_pos (by simp only; omega)]
        · intro c _ hc; rw [if_neg (fun e => hc (Fin.ext (by simp only; omega)))]
        · simp
    set f : Fin (k i) → ℂ := fun j => d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val with hf
    have e : ∀ j : Fin (k i), I * (d1 (s i) a * (if j.val = 0 then 1 else 0)
          + d1 (t i) a * (if j.val + 1 = k i then 1 else 0))
          * (I * (d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val))
        = -(d1 (s i) a * (if j.val = 0 then f j else 0)) - d1 (t i) a * (if j.val + 1 = k i then f j else 0) := by
      intro j
      have q : ∀ (c : Prop) [Decidable c], (if c then f j else 0) = (if c then 1 else 0) * f j := by
        intro c _; split_ifs <;> simp
      rw [q, q]
      simp only [hf]
      linear_combination ((d1 (s i) a * (if j.val = 0 then 1 else 0) + d1 (t i) a * (if j.val + 1 = k i then 1 else 0))
          * (d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val)) * I_mul_I
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, (key _ rfl f hk).1, (key _ rfl f hk).2]
    have g0 : g x (k i) 0 = al x (k i) := by simp [g, al]
    have g1 : g x (k i) (k i - 1) = be x (k i) := by
      have u1 : k i - (k i - 1) + 1 = 2 := by omega
      have u2 : I * (-I) ^ (k i) = (-I) ^ (k i - 1) := by
        have u3 : k i - 1 = m := by omega
        rw [u3, hm, pow_succ]
        linear_combination (-(-I) ^ m) * I_mul_I
      simp only [g, be, u1, u2, S_two, ofReal_one, mul_one]
    have r0 : k i - (0 + 1) = k i - 1 := by omega
    have r1 : k i - (k i - 1 + 1) = 0 := by omega
    simp only [hf, Fin.val_rev, r0, r1, g0, g1]
    ring
theorem cass (x : ℝ) : ∀ a, S x (a + 2) ^ 2 - x * S x (a + 2) * S x (a + 1) - S x (a + 1) ^ 2 = (-1) ^ a
  | 0 => by simp [S]
  | (a + 1) => by
    have h := cass x a
    rw [show a + 1 + 2 = (a + 1) + 2 from rfl, S_rec x (a + 1), pow_succ]
    linear_combination (-1) * h
theorem om_sq (a : ℕ) : om a ^ 2 = (-1) ^ a := by
  unfold om
  rw [neg_sq, ← pow_mul, mul_comm, pow_mul, neg_sq, I_sq]
theorem om_mul (a b : ℕ) : om a * om b = -om (a + b) := by
  unfold om; rw [pow_add]; ring
theorem om_cass (x : ℝ) (a : ℕ) : om a ^ 2
    = (S x (a + 2) : ℂ) ^ 2 - x * S x (a + 2) * S x (a + 1) - (S x (a + 1) : ℂ) ^ 2 := by
  rw [om_sq]; exact_mod_cast (cass x a).symm
theorem S_add1 (x : ℝ) (a b : ℕ) : S x (a + b + 1)
    = S x (a + 1) * S x (b + 2) + S x (a + 2) * S x (b + 1) - x * S x (a + 1) * S x (b + 1) := by
  cases b with
  | zero => simp [S]
  | succ c =>
    have h := S_add x a c
    rw [show a + (c + 1) + 1 = a + c + 2 by ring, h, show c + 1 + 2 = (c + 1) + 2 from rfl, S_rec x (c + 1)]
    ring
theorem S_c (x : ℝ) (a : ℕ) : (S x a : ℂ) = S x (a + 2) - x * S x (a + 1) := by
  rw [S_rec]; push_cast; ring
theorem be_om (x : ℝ) {a : ℕ} (ha : 1 ≤ a) : be x (a - 1) = om a / (S x (a + 1) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have : I * (-I) ^ m = om (m + 1) := by unfold om; rw [pow_succ]; ring
  simp only [be, Nat.add_sub_cancel, this]
theorem al_S (x : ℝ) {a : ℕ} (ha : 1 ≤ a) : al x (a - 1) = (S x a : ℂ) / (S x (a + 1) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  simp only [al, Nat.add_sub_cancel]
theorem S_ne {x : ℝ} (hx : 0 < x) {a : ℕ} (ha : 1 ≤ a) : (S x (a + 1) : ℂ) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  exact_mod_cast (S_pos hx m).ne'
theorem pred2 {a : ℕ} (ha : 1 ≤ a) : a - 1 + 2 = a + 1 := by omega
theorem valCyc : ValCyc := by
  intro x hx
  constructor
  · intro l hl
    have h := chain_det (B := Fin 1) (fun _ : Fin 1 => l - 1) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by omega) (fun i j _ _ _ => Subsingleton.elim i j) hx
    rw [cyc1, h]
    have hl1 : 1 ≤ l := by omega
    have p := S_ne hx hl1
    simp only [det_fin_one, of_apply, Fin.sum_univ_one, Fin.prod_univ_one, T, d1, if_true, pred2 hl1,
      al_S x hl1, be_om x hl1]
    have q : S x (l + 2) = x * S x (l + 1) + S x l := S_rec x l
    rw [zc, q]
    push_cast
    field_simp
    ring
  · intro a b ha hb hab
    have h := chain_det (B := Fin 2) ![a - 1, b - 1] (fun _ => 0) (fun _ => 1)
      (fun _ h => absurd h (by decide)) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [cyc2, h]
    have p1 := S_ne hx ha
    have p2 := S_ne hx hb
    have n10 : (1 : Fin 2) ≠ 0 := by decide
    have n01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [det_fin_two, of_apply, Fin.sum_univ_two, Fin.prod_univ_two, T, d1, if_true, n10, n01, if_false,
      cons_val_zero, cons_val_one, pred2 ha, pred2 hb, al_S x ha, al_S x hb, be_om x ha, be_om x hb]
    have e1 : S x (a + b + 2) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := S_add x a b
    have e2 := S_add1 x a b
    have e3 : S x (a + b) = S x (a + b + 2) - x * S x (a + b + 1) := by rw [S_rec]; ring
    have m := om_mul a b
    have o : om (a + b) = -(om a * om b) := by rw [m]; ring
    rw [zc, o, e3, e1, e2]
    push_cast
    rw [S_c x a, S_c x b]
    simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, zero_mul]
    field_simp
    linear_combination (-(S x (b + 1) : ℂ) ^ 2) * om_cass x a + (-(S x (a + 1) : ℂ) ^ 2) * om_cass x b
theorem valTheta : ValTheta := by
  intro x hx a b c ha hb hc
  have hb1 : 1 ≤ b := by omega
  have hc1 : 1 ≤ c := by omega
  have h := chain_det (B := Fin 2) ![a - 1, b - 1, c - 1] (fun _ => 0) (fun _ => 1)
    (fun _ h => absurd h (by decide)) (fun i j hi hj _ => by
      fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
  rw [theta, h]
  have p1 := S_ne hx ha
  have p2 := S_ne hx hb1
  have p3 := S_ne hx hc1
  have n10 : (1 : Fin 2) ≠ 0 := by decide
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [det_fin_two, of_apply, Fin.sum_univ_three, Fin.prod_univ_three, T, d1, if_true, n10, n01, if_false,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, pred2 ha, pred2 hb1, pred2 hc1,
    al_S x ha, al_S x hb1, al_S x hc1, be_om x ha, be_om x hb1, be_om x hc1]
  have e1 : S x (a + b + 2) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := S_add x a b
  have e2 := S_add1 x a b
  have e3 : S x (a + b) = S x (a + b + 2) - x * S x (a + b + 1) := by rw [S_rec]; ring
  have f1 : S x (a + b + c + 1) = S x (a + b + 2) * S x (c + 1) + S x (a + b + 1) * S x c := by
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    exact S_add x (a + b) m
  have f2 : S x (a + b + c) = S x (a + b + 1) * S x (c + 1) + S x (a + b) * S x c := by
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, a + b = j + 1 := ⟨a + b - 1, by omega⟩
    rw [hj, show j + 1 + (m + 1) = j + m + 2 by ring]
    exact S_add x j m
  have f3 : S x (a + b + c - 1) = S x (a + b + c + 1) - x * S x (a + b + c) := by
    have := S_rec x (a + b + c - 1)
    rw [show a + b + c - 1 + 2 = a + b + c + 1 by omega, show a + b + c - 1 + 1 = a + b + c by omega] at this
    rw [this]; ring
  have f4 : S x (c - 1) = S x (c + 1) - x * S x c := by
    have := S_rec x (c - 1)
    rw [show c - 1 + 2 = c + 1 by omega, show c - 1 + 1 = c by omega] at this
    rw [this]; ring
  have oab : om (a + b) = -(om a * om b) := by rw [om_mul]; ring
  have oac : om (a + c) = -(om a * om c) := by rw [om_mul]; ring
  have obc : om (b + c) = -(om b * om c) := by rw [om_mul]; ring
  rw [thetaW, oab, oac, obc, f3, f4, f1, f2, e3, e1, e2]
  push_cast
  rw [S_c x a, S_c x b, S_c x c]
  simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, zero_mul]
  field_simp
  linear_combination (-((S x (b + 1) : ℂ) * S x (c + 1)) ^ 2) * om_cass x a
    + (-((S x (a + 1) : ℂ) * S x (c + 1)) ^ 2) * om_cass x b + (-((S x (a + 1) : ℂ) * S x (b + 1)) ^ 2) * om_cass x c
theorem valTwo : ValTwo := by
  intro x hx r s hr hs
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have p1 := S_ne hx hr1
  have p2 := S_ne hx hs1
  have e1 : S x (r + s + 2) = S x (r + 2) * S x (s + 2) + S x (r + 1) * S x (s + 1) := S_add x r s
  have e2 := S_add1 x r s
  constructor
  · have h := chain_det (B := Fin 1) ![r - 1, s - 1] (fun _ => 0) (fun _ => 0)
      (fun i _ => by fin_cases i <;> simp <;> omega) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [fig8, h]
    simp only [det_fin_one, of_apply, Fin.sum_univ_two, Fin.prod_univ_two, T, d1, if_true,
      cons_val_zero, cons_val_one, pred2 hr1, pred2 hs1, al_S x hr1, al_S x hs1, be_om x hr1, be_om x hs1]
    have u1 : r + s + 1 - r = s + 1 := by omega
    have u2 : r + s + 1 - s = r + 1 := by omega
    have u3 : r + s + 1 - r - s = 1 := by omega
    have s1 : S x 1 = 0 := by simp [S]
    rw [twoW, u3, u1, u2, s1, zc, zc, e2]
    push_cast
    rw [S_c x r, S_c x s]
    field_simp
    ring
  · intro d hd
    have h := chain_det (B := Fin 2) ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1]
      (fun i hi => by
        fin_cases i
        · simp; omega
        · simp; omega
        · exact absurd hi (by decide)) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [dumb, h]
    have p3 := S_ne hx hd
    have n10 : (1 : Fin 2) ≠ 0 := by decide
    have n01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [det_fin_two, of_apply, Fin.sum_univ_three, Fin.prod_univ_three, T, d1, if_true, n10, n01, if_false,
      cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, pred2 hr1, pred2 hs1, pred2 hd,
      al_S x hr1, al_S x hs1, al_S x hd, be_om x hr1, be_om x hs1, be_om x hd]
    have f1 : S x (r + s + d + 1) = S x (r + s + 2) * S x (d + 1) + S x (r + s + 1) * S x d := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      exact S_add x (r + s) m
    have u1 : r + s + d + 1 - r = s + d + 1 := by omega
    have u2 : r + s + d + 1 - s = r + d + 1 := by omega
    have u3 : r + s + d + 1 - r - s = d + 1 := by omega
    rw [twoW, u3, u1, u2, f1, e1, e2, S_add1 x s d, S_add1 x r d, zc, zc]
    push_cast
    rw [S_c x r, S_c x s, S_c x d]
    simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, zero_mul]
    field_simp
    linear_combination (-((S x (r + 1) : ℂ) * S x (s + 1))) * om_cass x d
end Bic.BicVal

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
def Live (k : ι → ℕ) (s t : ι → B) (K : Finset (B ⊕ Σ i, Fin (k i))) (i : ι) : Prop := ∀ m, m ≤ k i + 1 → node k s t i m ∈ K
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
def Closed (s t : ι → B) (L : Finset ι) : Prop := ∀ i ∈ L, ∀ b, s i = b ∨ t i = b →
  (∃ j ∈ L, s j = b ∧ t j = b) ∨ (∃ j ∈ L, ∃ j' ∈ L, j ≠ j' ∧ (s j = b ∨ t j = b) ∧ (s j' = b ∨ t j' = b))
theorem two_core [Fintype B] [Fintype ι] (K : Finset (B ⊕ Σ i, Fin (k i)))
    (hK : ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ (Chain k s t).Adj v a ∧ (Chain k s t).Adj v b) :
    ∃ L : Finset ι, K = vset k s t L ∧ Closed s t L ∧
      ∀ i, k i = 0 → Sum.inl (s i) ∈ K → Sum.inl (t i) ∈ K → i ∈ L := by
  classical
  have step : ∀ i m, 1 ≤ m → m ≤ k i → node k s t i m ∈ K → node k s t i (m - 1) ∈ K ∧ node k s t i (m + 1) ∈ K := by
    intro i m h1 h2 hm
    obtain ⟨j, rfl⟩ : ∃ j : Fin (k i), m = j.val + 1 := ⟨⟨m - 1, by omega⟩, by dsimp; omega⟩
    rw [node_int] at hm
    obtain ⟨a, ha, b, hb, hab, va, vb⟩ := hK _ hm
    rw [show j.val + 1 - 1 = j.val by omega, show j.val + 1 + 1 = j.val + 2 by ring]
    rcases adj_int va with rfl | rfl <;> rcases adj_int vb with rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
    · exact (hab rfl).elim
  have live : ∀ i (j : Fin (k i)), (Sum.inr ⟨i, j⟩ : B ⊕ Σ i, Fin (k i)) ∈ K → Live k s t K i := by
    intro i j hj
    have hj' : node k s t i (j.val + 1) ∈ K := by rwa [node_int]
    have down : ∀ d, d ≤ j.val + 1 → node k s t i (j.val + 1 - d) ∈ K := by
      intro d
      induction d with
      | zero => intro _; exact hj'
      | succ d ih =>
        intro hd
        have := (step i (j.val + 1 - d) (by omega) (by omega) (ih (by omega))).1
        rwa [show j.val + 1 - (d + 1) = j.val + 1 - d - 1 by omega]
    have up : ∀ d, j.val + 1 + d ≤ k i + 1 → node k s t i (j.val + 1 + d) ∈ K := by
      intro d
      induction d with
      | zero => intro _; exact hj'
      | succ d ih =>
        intro hd
        exact (step i (j.val + 1 + d) (by omega) (by omega) (ih (by omega))).2
    intro m hm
    rcases le_total m (j.val + 1) with h | h
    · have := down (j.val + 1 - m) (by omega)
      rwa [show j.val + 1 - (j.val + 1 - m) = m by omega] at this
    · have := up (m - (j.val + 1)) (by omega)
      rwa [show j.val + 1 + (m - (j.val + 1)) = m by omega] at this
  have live0 : ∀ i, k i = 0 → Sum.inl (s i) ∈ K → Sum.inl (t i) ∈ K → Live k s t K i := by
    intro i h0 hs ht m hm
    rcases (show m = 0 ∨ m = k i + 1 by omega) with rfl | rfl
    · rwa [node_zero]
    · rwa [node_last]
  have nbr : ∀ b, Sum.inl b ∈ K → ∀ a ∈ K, (Chain k s t).Adj (.inl b) a →
      ∃ i, Live k s t K i ∧ ((s i = b ∧ a = node k s t i 1) ∨ (t i = b ∧ a = node k s t i (k i))) := by
    intro b hb a ha hadj
    rcases a with c | ⟨i, j⟩
    · have one : ∀ i, k i = 0 → node k s t i 1 = .inl (t i) ∧ node k s t i (k i) = .inl (s i) := by
        intro i h0
        refine ⟨?_, by rw [h0, node_zero]⟩
        rw [show 1 = k i + 1 by omega, node_last]
      obtain ⟨-, h | h⟩ := hadj
      · obtain ⟨i, h0, rfl, rfl⟩ := h
        exact ⟨i, live0 i h0 hb ha, Or.inl ⟨rfl, (one i h0).1.symm⟩⟩
      · obtain ⟨i, h0, rfl, rfl⟩ := h
        exact ⟨i, live0 i h0 ha hb, Or.inr ⟨rfl, (one i h0).2.symm⟩⟩
    · refine ⟨i, live i j ha, ?_⟩
      obtain ⟨-, h | h⟩ := hadj
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp at h1 h2
          refine Or.inl ⟨h1, ?_⟩
          rw [show 1 = j.val + 1 by omega, node_int]
        · dsimp at h1 h2
          refine Or.inr ⟨h1, ?_⟩
          rw [← h2, node_int]
      · exact h.elim
  have ends : ∀ i, Live k s t K i → ∀ b, s i = b ∨ t i = b → Sum.inl b ∈ K := by
    intro i hi b hb
    rcases hb with rfl | rfl
    · rw [← node_zero (k := k) (t := t)]; exact hi 0 (by omega)
    · rw [← node_last (k := k) (s := s)]; exact hi _ le_rfl
  let L : Finset ι := univ.filter (Live k s t K)
  have hL : ∀ i, i ∈ L ↔ Live k s t K i := fun i => by simp [L]
  have atb : ∀ b, Sum.inl b ∈ K → ∃ i ∈ L, (s i = b ∨ t i = b) ∧
      ((s i = b ∧ t i = b) ∨ ∃ j ∈ L, i ≠ j ∧ (s j = b ∨ t j = b)) := by
    intro b hb
    obtain ⟨a, ha, c, hc, hac, va, vc⟩ := hK _ hb
    obtain ⟨i, hi, hia⟩ := nbr b hb a ha va
    obtain ⟨j, hj, hjc⟩ := nbr b hb c hc vc
    have inc : s i = b ∨ t i = b := hia.imp And.left And.left
    refine ⟨i, (hL i).2 hi, inc, ?_⟩
    by_cases h : i = j
    · subst h
      left
      rcases hia with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjc with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (hac (h2.trans h4.symm)).elim
      · exact ⟨h1, h3⟩
      · exact ⟨h3, h1⟩
      · exact (hac (h2.trans h4.symm)).elim
    · exact Or.inr ⟨j, (hL j).2 hj, h, hjc.imp And.left And.left⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · ext u
    rcases u with b | ⟨i, j⟩
    · rw [mem_inl]
      constructor
      · intro hb
        obtain ⟨i, hi, h, -⟩ := atb b hb
        exact ⟨i, hi, h⟩
      · rintro ⟨i, hi, h⟩
        exact ends i ((hL i).1 hi) b h
    · rw [mem_inr, hL]
      constructor
      · exact live i j
      · intro h
        have := h (j.val + 1) (by have := j.isLt; dsimp only; omega)
        rwa [node_int] at this
  · intro i hi b hb
    obtain ⟨j, hj, hjb, h | ⟨j', hj', hne, hj'b⟩⟩ := atb b (ends i ((hL i).1 hi) b hb)
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr ⟨j, hj, j', hj', hne, hjb, hj'b⟩
  · intro i h0 hs ht
    exact (hL i).2 (live0 i h0 hs ht)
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
theorem rng_card {U : Type} [Fintype U] {H : SimpleGraph U} (φ : H ↪g G) : (rng φ).card = Fintype.card U := by
  simp [rng]
theorem card_chain {B ι : Type} [Fintype B] [Fintype ι] (k : ι → ℕ) :
    Fintype.card (B ⊕ Σ i, Fin (k i)) = Fintype.card B + ∑ i, k i := by
  simp [Fintype.card_sum, Fintype.card_sigma]
theorem rng_comp {U U' : Type} [Fintype U] [Fintype U'] {H : SimpleGraph U} {H' : SimpleGraph U'} (ψ : H' ↪g H) (φ : H ↪g G) :
    rng (ψ.trans φ) = (rng ψ).map φ.toEmbedding := by
  unfold rng
  rw [map_map]
  rfl
variable [DecidableEq V]
theorem del (hP : PeelCore) {B ι : Type} [Fintype B] [Fintype ι] {k : ι → ℕ} {s t : ι → B}
    (φ : Chain k s t ↪g G) (z : V) (hz : z ∈ rng φ) :
    ∃ z0, ∃ L : Finset ι, z0 ∉ vset k s t L ∧ Closed s t L ∧
      (∀ i, k i = 0 → Sum.inl (s i) ∈ vset k s t L → Sum.inl (t i) ∈ vset k s t L → i ∈ L) ∧
      Peel G ((vset k s t L).map φ.toEmbedding) ((rng φ).erase z) := by
  classical
  obtain ⟨z0, -, hz0⟩ := mem_map.1 hz
  obtain ⟨K0, hsub, hpeel, hdeg⟩ := hP V G ((rng φ).erase z)
  let K1 := univ.filter (fun u => φ u ∈ K0)
  have back : ∀ a ∈ K0, ∃ u ∈ K1, φ u = a := by
    intro a ha
    obtain ⟨u, -, hu⟩ := mem_map.1 (mem_of_mem_erase (hsub ha))
    have hu' : φ u = a := hu
    exact ⟨u, mem_filter.2 ⟨mem_univ _, by rw [hu']; exact ha⟩, hu'⟩
  have hmap : K1.map φ.toEmbedding = K0 := by
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_filter.1 hu).2
    · intro ha
      exact back a ha
  obtain ⟨L, hL, hc, h0⟩ := two_core (k := k) (s := s) (t := t) K1 (by
    intro v hv
    obtain ⟨a, ha, b, hb, hab, va, vb⟩ := hdeg _ (mem_filter.1 hv).2
    obtain ⟨a', ha', rfl⟩ := back a ha
    obtain ⟨b', hb', rfl⟩ := back b hb
    exact ⟨a', ha', b', hb', fun h => hab (by rw [h]), φ.map_adj_iff.1 va, φ.map_adj_iff.1 vb⟩)
  refine ⟨z0, L, ?_, hc, ?_, ?_⟩
  · rw [← hL]
    intro h
    have h' : φ z0 ∈ K0 := (mem_filter.1 h).2
    have e : φ z0 = z := hz0
    rw [e] at h'
    exact (mem_erase.1 (hsub h')).1 rfl
  · rw [← hL]; exact h0
  · rw [← hL, hmap]; exact hpeel
theorem not_all {B ι : Type} [Fintype B] [Fintype ι] {k : ι → ℕ} {s t : ι → B} (L : Finset ι) (z0 : B ⊕ Σ i, Fin (k i))
    (hz : z0 ∉ vset k s t L) (hB : ∀ b, ∃ i, s i = b ∨ t i = b) (h : ∀ i, i ∈ L) : False := by
  apply hz
  rcases z0 with b | p
  · obtain ⟨i, hi⟩ := hB b
    exact mem_inl.2 ⟨i, h i, hi⟩
  · exact mem_inr.2 (h _)
theorem vset_empty {B ι : Type} [Fintype B] [Fintype ι] (k : ι → ℕ) (s t : ι → B) : vset k s t ∅ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro (b | p) h
  · obtain ⟨i, hi, -⟩ := mem_inl.1 h
    simp at hi
  · exact notMem_empty _ (mem_inr.1 h)
theorem cyc1_isCyc (hW : WEmb) (hP : PeelCore) (hV : ValCyc) (l : ℕ) (hl : 3 ≤ l) (φ : cyc1 l ↪g G) :
    IsCyc G (rng φ) l := by
  have hcard : (rng φ).card = l := by
    rw [rng_card, card_chain]; simp; omega
  refine ⟨hl, hcard, fun x hx => ?_, fun z hz => ?_⟩
  · rw [show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hV x hx).1 l hl
  · obtain ⟨z0, L, hz0, -, -, hp⟩ := del G hP φ z hz
    have : L = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      refine not_all L z0 hz0 (fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩) (fun j => ?_)
      rwa [Subsingleton.elim j i]
    rw [this, vset_empty] at hp
    simpa using hp
theorem two_of_closed {B ι : Type} {s t : ι → B} {L : Finset ι} (hc : Closed s t L) (hl : ∀ i, s i ≠ t i)
    (i : ι) (hi : i ∈ L) : ∃ j ∈ L, j ≠ i := by
  rcases hc i hi (s i) (Or.inl rfl) with ⟨j, -, h1, h2⟩ | ⟨j, hj, j', hj', hne, -⟩
  · exact (hl j (h1.trans h2.symm)).elim
  · by_cases h : j = i
    · exact ⟨j', hj', fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨j, hj, h⟩
theorem cyc2_isCyc (hW : WEmb) (hP : PeelCore) (hV : ValCyc) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hl : 3 ≤ a + b)
    (φ : cyc2 a b ↪g G) : IsCyc G (rng φ) (a + b) := by
  have hcard : (rng φ).card = a + b := by
    rw [rng_card, card_chain]; simp; omega
  refine ⟨hl, hcard, fun x hx => ?_, fun z hz => ?_⟩
  · rw [show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hV x hx).2 a b ha hb hl
  · obtain ⟨z0, L, hz0, hc, -, hp⟩ := del G hP φ z hz
    have : L = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨j, hj, hji⟩ := two_of_closed hc (by intro _; exact Fin.zero_ne_one) i hi
      refine not_all L z0 hz0 (fun v => ⟨0, ?_⟩) (fun m => ?_)
      · revert v; decide
      · rcases (show m = i ∨ m = j by omega) with rfl | rfl
        exacts [hi, hj]
    rw [this, vset_empty] at hp
    simpa using hp
theorem loop_isCyc (hW : WEmb) (hP : PeelCore) (hV : ValCyc) {B ι : Type} [Fintype B] [Fintype ι]
    {k : ι → ℕ} {s t : ι → B} (φ : Chain k s t ↪g G) (i : ι) (l : ℕ) (hl : 3 ≤ l) (hk : k i = l - 1) (hi : t i = s i) :
    IsCyc G ((vset k s t {i}).map φ.toEmbedding) l := by
  obtain ⟨ψ, hψ⟩ := sub k s t (fun _ : Fin 1 => l - 1) (fun _ => (0 : Fin 1)) (fun _ => 0) (fun _ => s i) (fun _ => i)
    (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b) (fun _ => hk.symm) (fun _ => rfl)
    (fun _ => hi) (fun _ a b hab _ _ _ => (hab (Subsingleton.elim a b)).elim)
    (fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩) {i} (fun j => by simp [eq_comm])
  have := cyc1_isCyc G hW hP hV l hl (ψ.trans φ)
  rwa [rng_comp, hψ] at this
end
theorem fig8_isTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) (V : Type) [DecidableEq V] (G : SimpleGraph V)
    (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (φ : fig8 r s ↪g G) : IsTwo G (rng φ) r s := by
  have hcard : (rng φ).card + 2 = r + s + 1 := by
    rw [rng_card, card_chain]; simp [Fin.sum_univ_two]; omega
  refine ⟨hr, hs, by omega, fun x hx => ?_, fun z hz => ?_⟩
  · rw [hcard, show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hT x hx r s hr hs).1
  · obtain ⟨z0, L, hz0, -, -, hp⟩ := del G hP φ z hz
    have hB : ∀ b : Fin 1, ∃ i : Fin 2, (fun _ => (0 : Fin 1)) i = b ∨ (fun _ => (0 : Fin 1)) i = b :=
      fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩
    by_cases h0 : (0 : Fin 2) ∈ L
    · by_cases h1 : (1 : Fin 2) ∈ L
      · exact (not_all L z0 hz0 hB (fun i => by fin_cases i <;> assumption)).elim
      · have : L = {0} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [this] at hp
        exact Or.inr (Or.inl ⟨_, loop_isCyc G hW hP hC φ 0 r hr rfl rfl, hp⟩)
    · by_cases h1 : (1 : Fin 2) ∈ L
      · have : L = {1} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [this] at hp
        exact Or.inr (Or.inr (Or.inl ⟨_, loop_isCyc G hW hP hC φ 1 s hs rfl rfl, hp⟩))
      · have : L = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> assumption
        rw [this, vset_empty] at hp
        exact Or.inl (by simpa using hp)
theorem dumb_isTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) (V : Type) [DecidableEq V] (G : SimpleGraph V)
    (r s d : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (hd : 1 ≤ d) (φ : dumb r s d ↪g G) : IsTwo G (rng φ) r s := by
  have hcard : (rng φ).card + 2 = r + s + d + 1 := by
    rw [rng_card, card_chain]; simp [Fin.sum_univ_three]; omega
  refine ⟨hr, hs, by omega, fun x hx => ?_, fun z hz => ?_⟩
  · rw [hcard, show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hT x hx r s hr hs).2 d hd
  · obtain ⟨z0, L, hz0, hc, hdir, hp⟩ := del G hP φ z hz
    have hB : ∀ b : Fin 2, ∃ i : Fin 3, (![0, 1, 0] : Fin 3 → Fin 2) i = b ∨ (![0, 1, 1] : Fin 3 → Fin 2) i = b := by
      intro b
      fin_cases b
      exacts [⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩]
    have h2 : (2 : Fin 3) ∉ L := by
      intro h2
      have h0 : (0 : Fin 3) ∈ L := by
        rcases hc 2 h2 0 (Or.inl rfl) with ⟨j, hj, a, b⟩ | ⟨j, hj, j', hj', hne, a, b⟩
        · fin_cases j
          exacts [hj, absurd a (by simp), absurd b (by simp)]
        · fin_cases j
          · exact hj
          · simp at a
          · fin_cases j'
            exacts [hj', absurd b (by simp), absurd rfl hne]
      have h1 : (1 : Fin 3) ∈ L := by
        rcases hc 2 h2 1 (Or.inr rfl) with ⟨j, hj, a, b⟩ | ⟨j, hj, j', hj', hne, a, b⟩
        · fin_cases j
          exacts [absurd a (by simp), hj, absurd a (by simp)]
        · fin_cases j
          · simp at a
          · exact hj
          · fin_cases j'
            exacts [absurd b (by simp), hj', absurd rfl hne]
      exact not_all L z0 hz0 hB (fun i => by fin_cases i <;> assumption)
    have c0 := loop_isCyc G hW hP hC φ 0 r hr rfl rfl
    have c1 := loop_isCyc G hW hP hC φ 1 s hs rfl rfl
    by_cases h0 : (0 : Fin 3) ∈ L
    · by_cases h1 : (1 : Fin 3) ∈ L
      · have hLe : L = {0} ∪ {1} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        have hU : vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] L
            = vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {0}
              ∪ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {1} := by
          rw [hLe]
          ext u
          rcases u with b | p
          · simp only [mem_union, mem_inl]
            simp only [mem_singleton, or_and_right, exists_or]
          · simp only [mem_union, mem_inr]
        rw [hU, map_union] at hp
        refine Or.inr (Or.inr (Or.inr ⟨_, _, c0, c1, ?_, ?_, hp⟩))
        · rw [disjoint_map, disjoint_left]
          rintro (b | ⟨i, x⟩) hu hv
          · obtain ⟨i, hi, hib⟩ := mem_inl.1 hu
            obtain ⟨j, hj, hjb⟩ := mem_inl.1 hv
            rw [mem_singleton] at hi hj
            subst hi hj
            simp at hib hjb
            rw [← hib] at hjb
            exact one_ne_zero hjb
          · have e0 := mem_singleton.1 (mem_inr.1 hu)
            have e1 := mem_singleton.1 (mem_inr.1 hv)
            exact absurd (e0.symm.trans e1) (by simp)
        · intro a ha b hb hab
          obtain ⟨u, hu, rfl⟩ := mem_map.1 ha
          obtain ⟨v, hv, rfl⟩ := mem_map.1 hb
          have hab' : (dumb r s d).Adj u v := φ.map_adj_iff.1 hab
          obtain ⟨-, h⟩ := hab'
          have inl0 : ∀ a : Fin 2, Sum.inl a ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) ![0, 1, 0] ![0, 1, 1] {0} → a = 0 := by
            intro a h
            obtain ⟨i, hi, h⟩ := mem_inl.1 h
            rw [mem_singleton] at hi
            subst hi
            simpa [eq_comm] using h
          have inl1 : ∀ a : Fin 2, Sum.inl a ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) ![0, 1, 0] ![0, 1, 1] {1} → a = 1 := by
            intro a h
            obtain ⟨i, hi, h⟩ := mem_inl.1 h
            rw [mem_singleton] at hi
            subst hi
            simpa [eq_comm] using h
          have inr0 : ∀ p, Sum.inr p ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {0} → p.1 = 0 :=
            fun p h => mem_singleton.1 (mem_inr.1 h)
          have inr1 : ∀ p, Sum.inr p ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {1} → p.1 = 1 :=
            fun p h => mem_singleton.1 (mem_inr.1 h)
          rcases u with a | p <;> rcases v with b | q
          · obtain rfl := inl0 a hu
            obtain rfl := inl1 b hv
            rcases h with ⟨i, hk, hsi, hti⟩ | ⟨i, hk, hsi, hti⟩
            · have i2 : i = 2 := by
                fin_cases i
                exacts [absurd hti (by simp), absurd hsi (by simp), rfl]
              subst i2
              refine h2 (hdir 2 hk ?_ ?_)
              · exact mem_inl.2 ⟨0, h0, Or.inl rfl⟩
              · exact mem_inl.2 ⟨1, h1, Or.inl rfl⟩
            · fin_cases i
              exacts [absurd hsi (by simp), absurd hti (by simp), absurd hsi (by simp)]
          · obtain rfl := inl0 a hu
            have q1 := inr1 q hv
            obtain ⟨i, x⟩ := q
            dsimp at q1
            subst q1
            rcases h with h | h
            · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
            · exact h
          · obtain rfl := inl1 b hv
            have p0 := inr0 p hu
            obtain ⟨i, x⟩ := p
            dsimp at p0
            subst p0
            rcases h with h | h
            · exact h
            · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
          · have p0 := inr0 p hu
            have q1 := inr1 q hv
            rcases h with ⟨h, -⟩ | ⟨h, -⟩
            · rw [p0, q1] at h; exact absurd h (by simp)
            · rw [p0, q1] at h; exact absurd h (by simp)
      · have : L = {0} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this] at hp
        exact Or.inr (Or.inl ⟨_, c0, hp⟩)
    · by_cases h1 : (1 : Fin 3) ∈ L
      · have : L = {1} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this] at hp
        exact Or.inr (Or.inr (Or.inl ⟨_, c1, hp⟩))
      · have : L = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> assumption
        rw [this, vset_empty] at hp
        exact Or.inl (by simpa using hp)
theorem coreTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) : CoreTwo := by
  intro V _ G r s hr hs
  exact ⟨fun φ => fig8_isTwo hW hP hC hT V G r s hr hs φ,
    fun d hd φ => dumb_isTwo hW hP hC hT V G r s d hr hs hd φ⟩
theorem coreTheta (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTheta) : CoreTheta := by
  intro V _ G a b c ha hab hbc hb φ
  have hcard : (rng φ).card + 1 = a + b + c := by
    rw [rng_card, card_chain]; simp [Fin.sum_univ_three]; omega
  refine ⟨ha, hab, hbc, hb, hcard, fun x hx => ?_, fun z hz => ?_⟩
  · rw [show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact hT x hx a b c ha hb (by omega)
  obtain ⟨z0, L, hz0, hcl, hdir, hp⟩ := del G hP φ z hz
  have hB : ∀ v : Fin 2, ∃ i : Fin 3, (fun _ => (0 : Fin 2)) i = v ∨ (fun _ => (1 : Fin 2)) i = v := by
    intro v
    refine ⟨0, ?_⟩
    revert v; decide
  have pair : ∀ (i j : Fin 3) (p q : ℕ), i ≠ j → 1 ≤ p → 1 ≤ q → 3 ≤ p + q →
      (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) i = p - 1 → (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) j = q - 1 →
      (∀ m : Fin 3, (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) m = 0 → m = i ∨ m = j) → L = {i, j} →
      ∃ C, IsCyc G C (p + q) ∧ Peel G C ((rng φ).erase z) := by
    intro i j p q hij hp1 hq1 hpq ki kj h0 hL
    obtain ⟨ψ, hψ⟩ := sub (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) (fun _ => (0 : Fin 2)) (fun _ => 1)
      (![p - 1, q - 1] : Fin 2 → ℕ) (fun _ => (0 : Fin 2)) (fun _ => 1) id ![i, j]
      Function.injective_id
      (by
        intro u v h
        fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
      (by
        intro u
        fin_cases u
        exacts [ki.symm, kj.symm])
      (fun _ => rfl) (fun _ => rfl)
      (fun m _ _ _ hm _ _ => by
        rcases h0 m hm with h | h
        exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩])
      (fun v => ⟨0, by revert v; decide⟩) L
      (fun m => by simp [hL, Fin.exists_fin_two, eq_comm])
    have := cyc2_isCyc G hW hP hC p q hp1 hq1 hpq (ψ.trans φ)
    rw [rng_comp, hψ] at this
    exact ⟨_, this, hp⟩
  have no3 : ¬ ((0 : Fin 3) ∈ L ∧ (1 : Fin 3) ∈ L ∧ (2 : Fin 3) ∈ L) := by
    rintro ⟨h0, h1, h2⟩
    exact not_all L z0 hz0 hB (fun i => by fin_cases i <;> assumption)
  have two : ∀ i ∈ L, ∃ j ∈ L, j ≠ i := two_of_closed hcl (by intro _; exact Fin.zero_ne_one)
  have hz0' : ∀ m : Fin 3, (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) m = 0 → m = 0 := by
    intro m
    fin_cases m <;> simp <;> omega
  by_cases h0 : (0 : Fin 3) ∈ L
  · obtain ⟨j, hj, hne⟩ := two 0 h0
    by_cases h1 : (1 : Fin 3) ∈ L
    · have h2 : (2 : Fin 3) ∉ L := fun h2 => no3 ⟨h0, h1, h2⟩
      have hL : L = {0, 1} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      obtain ⟨C, hC1, hC2⟩ := pair 0 1 a b (by decide) ha (by omega) (by omega) rfl rfl
        (fun m hm => Or.inl (hz0' m hm)) hL
      exact Or.inr ⟨C, a + b, Or.inl rfl, hC1, hC2⟩
    · have h2 : (2 : Fin 3) ∈ L := by
        fin_cases j
        exacts [absurd rfl hne, absurd hj h1, hj]
      have hL : L = {0, 2} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      obtain ⟨C, hC1, hC2⟩ := pair 0 2 a c (by decide) ha (by omega) (by omega) rfl rfl
        (fun m hm => Or.inl (hz0' m hm)) hL
      exact Or.inr ⟨C, a + c, Or.inr (Or.inl rfl), hC1, hC2⟩
  · by_cases h1 : (1 : Fin 3) ∈ L
    · obtain ⟨j, hj, hne⟩ := two 1 h1
      have h2 : (2 : Fin 3) ∈ L := by
        fin_cases j
        exacts [absurd hj h0, absurd rfl hne, hj]
      have hL : L = {1, 2} := by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      have ha0 : (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) 0 ≠ 0 := fun h =>
        h0 (hdir 0 h (mem_inl.2 ⟨1, h1, Or.inl rfl⟩) (mem_inl.2 ⟨1, h1, Or.inr rfl⟩))
      obtain ⟨C, hC1, hC2⟩ := pair 1 2 b c (by decide) (by omega) (by omega) (by omega) rfl rfl
        (fun m hm => by
          obtain rfl := hz0' m hm
          exact absurd hm ha0) hL
      exact Or.inr ⟨C, b + c, Or.inr (Or.inr rfl), hC1, hC2⟩
    · have h2 : (2 : Fin 3) ∉ L := by
        intro h2
        obtain ⟨j, hj, hne⟩ := two 2 h2
        fin_cases j
        exacts [h0 hj, h1 hj, hne rfl]
      have : L = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> assumption
      rw [this, vset_empty] at hp
      exact Or.inl (by simpa using hp)
end Bic.Core

end

section

namespace Bic.Hom
open Bic List
variable {V : Type}
theorem chainHom {B ι : Type} (k : ι → ℕ) (s t : ι → B) (G : SimpleGraph V) (f : B → V) (l : ι → List V)
    (hlen : ∀ i, (l i).length = k i) (hf : Function.Injective f) (hl : ∀ i, (l i).Nodup)
    (hd : ∀ i j x, x ∈ l i → x ∈ l j → i = j) (hfl : ∀ b i, f b ∉ l i)
    (hc : ∀ i, IsChain G.Adj (f (s i) :: l i ++ [f (t i)])) :
    ∃ φ : Chain k s t →g G, Function.Injective φ := by
  let g : (B ⊕ Σ i, Fin (k i)) → V := fun
    | .inl b => f b
    | .inr p => (l p.1)[p.2.val]'(by rw [hlen]; exact p.2.isLt)
  have key : ∀ x y, chainRel k s t x y → G.Adj (g x) (g y) := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
    · obtain ⟨i, h0, rfl, rfl⟩ := h
      have e : l i = [] := length_eq_zero_iff.1 (by rw [hlen]; exact h0)
      have := hc i
      rw [e] at this
      simpa [g] using this
    · have hj := hlen j
      have hq := q.isLt
      have hch := isChain_iff_getElem.1 (hc j)
      rcases h with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
      · have := hch 0 (by simp)
        simp only at h0
        simpa [g, h0, getElem_append_left (show 0 < (l j).length by omega)] using this
      · have := hch (q.val + 1) (by simp; omega)
        simp only at h1
        simp only [cons_append, getElem_cons_succ] at this
        rw [getElem_append_left (show q.val < (l j).length by omega),
          getElem_append_right (show (l j).length ≤ q.val + 1 by omega)] at this
        simpa [g] using this.symm
    · exact h.elim
    · obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      subst h1
      have hi := hlen i
      have hp := p.isLt
      have hq := q.isLt
      have := isChain_iff_getElem.1 (hc i) (p.val + 1) (by simp; omega)
      simp only [cons_append, getElem_cons_succ] at this
      rw [getElem_append_left (show p.val < (l i).length by omega),
        getElem_append_left (show p.val + 1 < (l i).length by omega)] at this
      simpa [g, h2] using this
  have hg : Function.Injective g := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
    · exact congrArg _ (hf h)
    · change f a = (l j)[q.val]'_ at h
      exact (hfl a j (h ▸ getElem_mem _)).elim
    · change (l i)[p.val]'_ = f b at h
      exact (hfl b i (h ▸ getElem_mem _)).elim
    · change (l i)[p.val]'_ = (l j)[q.val]'_ at h
      have : i = j := hd i j _ (getElem_mem _) (by rw [h]; exact getElem_mem _)
      subst this
      have : p = q := Fin.ext ((hl i).getElem_inj_iff.1 h)
      subst this
      rfl
  refine ⟨⟨g, ?_⟩, hg⟩
  intro x y h
  rcases h.2 with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm
theorem fig8Hom (G : SimpleGraph V) (w : V) (X Y : List V) (nd : (w :: (X ++ Y)).Nodup)
    (hX : IsChain G.Adj (w :: X ++ [w])) (hY : IsChain G.Adj (w :: Y ++ [w])) :
    ∃ φ : fig8 (X.length + 1) (Y.length + 1) →g G, Function.Injective φ := by
  rw [nodup_cons, mem_append, nodup_append] at nd
  obtain ⟨hw, ndX, ndY, hXY⟩ := nd
  rw [not_or] at hw
  refine chainHom _ _ _ G (fun _ => w) ![X, Y] ?_ (fun a b _ => Subsingleton.elim a b) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> assumption
  · intro i j x hi hj
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd rfl (hXY x hi x hj)
      | exact absurd rfl (hXY x hj x hi)
  · intro b i; fin_cases i
    exacts [hw.1, hw.2]
  · intro i; fin_cases i
    exacts [hX, hY]
theorem dumbHom (G : SimpleGraph V) (a b : V) (X Y Z : List V) (nd : (a :: b :: (X ++ Y ++ Z)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [a])) (hY : IsChain G.Adj (b :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b])) :
    ∃ φ : dumb (X.length + 1) (Y.length + 1) (Z.length + 1) →g G, Function.Injective φ := by
  simp only [nodup_cons, mem_cons, mem_append, nodup_append, not_or] at nd
  obtain ⟨⟨hab, ⟨haX, haY⟩, haZ⟩, ⟨⟨hbX, hbY⟩, hbZ⟩, ⟨ndX, ndY, hXY⟩, ndZ, h3⟩ := nd
  have hXZ : ∀ x, x ∈ X → x ∈ Z → False := fun x h h' => h3 x (Or.inl h) x h' rfl
  have hYZ : ∀ x, x ∈ Y → x ∈ Z → False := fun x h h' => h3 x (Or.inr h) x h' rfl
  have hXY' : ∀ x, x ∈ X → x ∈ Y → False := fun x h h' => hXY x h x h' rfl
  refine chainHom _ _ _ G ![a, b] ![X, Y, Z] ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h hab
      | exact absurd h.symm hab
  · intro i; fin_cases i <;> assumption
  · intro i j x hi hj
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hXY' x hi hj).elim
      | exact (hXY' x hj hi).elim
      | exact (hXZ x hi hj).elim
      | exact (hXZ x hj hi).elim
      | exact (hYZ x hi hj).elim
      | exact (hYZ x hj hi).elim
  · intro c i; fin_cases c <;> fin_cases i <;> assumption
  · intro i; fin_cases i
    exacts [hX, hY, hZ]
theorem thetaHom (G : SimpleGraph V) (a b : V) (X Y Z : List V) (nd : (a :: b :: (X ++ Y ++ Z)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b])) :
    ∃ φ : theta (X.length + 1) (Y.length + 1) (Z.length + 1) →g G, Function.Injective φ := by
  simp only [nodup_cons, mem_cons, mem_append, nodup_append, not_or] at nd
  obtain ⟨⟨hab, ⟨haX, haY⟩, haZ⟩, ⟨⟨hbX, hbY⟩, hbZ⟩, ⟨ndX, ndY, hXY⟩, ndZ, h3⟩ := nd
  have hXZ : ∀ x, x ∈ X → x ∈ Z → False := fun x h h' => h3 x (Or.inl h) x h' rfl
  have hYZ : ∀ x, x ∈ Y → x ∈ Z → False := fun x h h' => h3 x (Or.inr h) x h' rfl
  have hXY' : ∀ x, x ∈ X → x ∈ Y → False := fun x h h' => hXY x h x h' rfl
  refine chainHom _ _ _ G ![a, b] ![X, Y, Z] ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h hab
      | exact absurd h.symm hab
  · intro i; fin_cases i <;> assumption
  · intro i j x hi hj
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hXY' x hi hj).elim
      | exact (hXY' x hj hi).elim
      | exact (hXZ x hi hj).elim
      | exact (hXZ x hj hi).elim
      | exact (hYZ x hi hj).elim
      | exact (hYZ x hj hi).elim
  · intro c i; fin_cases c <;> fin_cases i <;> assumption
  · intro i; fin_cases i
    exacts [hX, hY, hZ]
def Concl (G : SimpleGraph V) : Prop :=
  (∃ r s, 3 ≤ r ∧ r ≤ s ∧ ∃ φ : fig8 r s →g G, Function.Injective φ) ∨
  (∃ r s d, 3 ≤ r ∧ r ≤ s ∧ 1 ≤ d ∧ ∃ φ : dumb r s d →g G, Function.Injective φ) ∨
  (∃ a b c, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 2 ≤ b ∧ ∃ φ : theta a b c →g G, Function.Injective φ)
theorem thetaSorted (G : SimpleGraph V) (a b : V) (X Y Z : List V) (nd : (a :: b :: (X ++ Y ++ Z)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b]))
    (h1 : X ≠ [] ∨ Y ≠ []) (h2 : X ≠ [] ∨ Z ≠ []) (h3 : Y ≠ [] ∨ Z ≠ []) : Concl G := by
  simp only [← length_pos_iff] at h1 h2 h3
  have key : ∀ X Y Z : List V, (a :: b :: (X ++ Y ++ Z)).Perm (a :: b :: (X ++ Y ++ Z)) → (a :: b :: (X ++ Y ++ Z)).Nodup →
      IsChain G.Adj (a :: X ++ [b]) → IsChain G.Adj (a :: Y ++ [b]) → IsChain G.Adj (a :: Z ++ [b]) →
      X.length ≤ Y.length → Y.length ≤ Z.length → 0 < Y.length → Concl G := by
    intro X Y Z _ nd hX hY hZ l1 l2 l3
    exact Or.inr (Or.inr ⟨X.length + 1, Y.length + 1, Z.length + 1, by omega, by omega, by omega, by omega,
      thetaHom G a b X Y Z nd hX hY hZ⟩)
  have perm : ∀ L : List V, L.Perm (X ++ Y ++ Z) → (a :: b :: L).Nodup := fun L h =>
    (((h.cons b).cons a).nodup_iff).2 nd
  have pXZY : (X ++ Z ++ Y).Perm (X ++ Y ++ Z) := by
    simp only [append_assoc]; exact perm_append_comm.append_left X
  have pYXZ : (Y ++ X ++ Z).Perm (X ++ Y ++ Z) := perm_append_comm.append_right Z
  have pYZX : (Y ++ Z ++ X).Perm (X ++ Y ++ Z) := by
    rw [append_assoc X]; exact perm_append_comm
  have pZXY : (Z ++ X ++ Y).Perm (X ++ Y ++ Z) := by
    rw [append_assoc Z]; exact perm_append_comm
  have pZYX : (Z ++ Y ++ X).Perm (X ++ Y ++ Z) :=
    (perm_append_comm.append_right X).trans pYZX
  rcases le_total X.length Y.length with a1 | a1 <;> rcases le_total Y.length Z.length with a2 | a2 <;>
    rcases le_total X.length Z.length with a3 | a3
  all_goals first
    | exact key X Y Z (Perm.refl _) nd hX hY hZ (by omega) (by omega) (by omega)
    | exact key X Z Y (Perm.refl _) (perm _ pXZY) hX hZ hY (by omega) (by omega) (by omega)
    | exact key Y X Z (Perm.refl _) (perm _ pYXZ) hY hX hZ (by omega) (by omega) (by omega)
    | exact key Y Z X (Perm.refl _) (perm _ pYZX) hY hZ hX (by omega) (by omega) (by omega)
    | exact key Z X Y (Perm.refl _) (perm _ pZXY) hZ hX hY (by omega) (by omega) (by omega)
    | exact key Z Y X (Perm.refl _) (perm _ pZYX) hZ hY hX (by omega) (by omega) (by omega)
def Cyc (G : SimpleGraph V) (L : List V) : Prop := L.Nodup ∧ 3 ≤ L.length ∧ Cycle.Chain G.Adj (L : Cycle V)
theorem Cyc.rot {G : SimpleGraph V} {L L' : List V} (h : Cyc G L) (r : L ~r L') : Cyc G L' :=
  ⟨r.perm.nodup_iff.1 h.1, r.perm.length_eq ▸ h.2.1, (Cycle.coe_eq_coe.2 r) ▸ h.2.2⟩
theorem Cyc.chain {G : SimpleGraph V} {a : V} {T : List V} (h : Cyc G (a :: T)) : IsChain G.Adj (a :: T ++ [a]) :=
  (Cycle.chain_coe_cons _ _ _).1 h.2.2
theorem rotTo {L : List V} {x : V} (h : x ∈ L) : ∃ T, L ~r (x :: T) := by
  obtain ⟨s, t, rfl⟩ := mem_iff_append.1 h
  exact ⟨t ++ s, isRotated_append⟩
theorem firstSplit (p : V → Prop) : ∀ L : List V, (∃ x ∈ L, p x) →
    ∃ A b C, L = A ++ b :: C ∧ p b ∧ ∀ x ∈ A, ¬ p x
  | [], h => by simp at h
  | y :: L, h => by
    by_cases hy : p y
    · exact ⟨[], y, L, rfl, hy, by simp⟩
    · have : ∃ x ∈ L, p x := by
        obtain ⟨x, hx, px⟩ := h
        rcases mem_cons.1 hx with rfl | hx
        exacts [absurd px hy, ⟨x, hx, px⟩]
      obtain ⟨A, b, C, rfl, pb, hA⟩ := firstSplit p L this
      refine ⟨y :: A, b, C, rfl, pb, fun x hx => ?_⟩
      rcases mem_cons.1 hx with rfl | hx
      exacts [hy, hA x hx]
theorem twoCycles (G : SimpleGraph V) (hG : G.Connected) (u v : V) (R M : List V)
    (hL : Cyc G (u :: v :: R)) (hM : Cyc (G.deleteEdges {s(u, v)}) M) : Concl G := by
  classical
  have hMG : ∀ (a : V) (T : List V), M ~r (a :: T) → Cyc G (a :: T) ∧
      IsChain (G.deleteEdges {s(u, v)}).Adj (a :: T ++ [a]) := by
    intro a T r
    have h := hM.rot r
    exact ⟨⟨h.1, h.2.1, (Cycle.chain_coe_cons _ _ _).2
      (h.chain.imp fun _ _ e => (SimpleGraph.deleteEdges_adj.1 e).1)⟩, h.chain.imp fun _ _ e => (SimpleGraph.deleteEdges_adj.1 e).1 |> fun _ => e⟩
  by_cases h2 : ∃ x ∈ u :: v :: R, ∃ y ∈ u :: v :: R, x ∈ M ∧ y ∈ M ∧ x ≠ y
  ·
    have r1 : (u :: v :: R) ~r (v :: R ++ [u]) := by
      have := isRotated_append (l := [u]) (l' := v :: R)
      simpa using this
    obtain ⟨x, hx, y, hy, xM, yM, hxy⟩ := h2
    have hx' := r1.mem_iff.1 hx
    have hy' := r1.mem_iff.1 hy
    obtain ⟨A, b, rest, e1, bM, hA⟩ := firstSplit (· ∈ M) (v :: R ++ [u]) ⟨x, hx', xM⟩
    have hrest : ∃ z ∈ rest.reverse, z ∈ M := by
      have : ∀ z, z ∈ v :: R ++ [u] → z ∈ M → z ≠ b → z ∈ rest.reverse := by
        intro z hz zM zb
        rw [e1, mem_append, mem_cons] at hz
        rcases hz with hz | hz | hz
        exacts [absurd zM (hA z hz), absurd hz zb, mem_reverse.2 hz]
      by_cases xb : x = b
      · exact ⟨y, this y hy' yM (fun h => hxy (xb.trans h.symm)), yM⟩
      · exact ⟨x, this x hx' xM xb, xM⟩
    obtain ⟨B, a, C, e2, aM, hB⟩ := firstSplit (· ∈ M) rest.reverse hrest
    have e3 : rest = C.reverse ++ a :: B.reverse := by
      have := congrArg List.reverse e2
      simpa using this
    have e4 : v :: R ++ [u] = (A ++ b :: C.reverse) ++ (a :: B.reverse) := by
      rw [e1, e3]; simp
    have r2 : (u :: v :: R) ~r (a :: (B.reverse ++ A) ++ b :: C.reverse) := by
      refine r1.trans ?_
      rw [e4]
      have := isRotated_append (l := A ++ b :: C.reverse) (l' := a :: B.reverse)
      simpa using this
    have hL' := hL.rot r2
    have hab : a ≠ b := by
      intro h
      have := hL'.1
      rw [h] at this
      simp at this
    have hQchain : IsChain G.Adj (a :: (B.reverse ++ A) ++ [b]) := by
      have h := hL'.chain
      have h' : IsChain G.Adj (a :: (B.reverse ++ A) ++ b :: (C.reverse ++ [a])) := by simpa using h
      exact (isChain_split.1 h').1
    have hQM : ∀ z ∈ B.reverse ++ A, z ∉ M := by
      intro z hz
      rcases mem_append.1 hz with hz | hz
      exacts [hB z (mem_reverse.1 hz), hA z hz]
    have hQnd : (B.reverse ++ A).Nodup := by
      have := hL'.1
      rw [cons_append, nodup_cons] at this
      exact this.2.sublist (sublist_append_left _ _)
    obtain ⟨T, rT⟩ := rotTo aM
    have bT : b ∈ T := by
      rcases mem_cons.1 (rT.mem_iff.1 bM) with h | h
      exacts [absurd h.symm hab, h]
    obtain ⟨X, Y, rfl⟩ := mem_iff_append.1 bT
    obtain ⟨hMc, hMH⟩ := hMG a _ rT
    have hc : IsChain G.Adj (a :: X ++ b :: (Y ++ [a])) := by
      have := hMc.chain
      simpa using this
    obtain ⟨hcX, hcY⟩ := isChain_split.1 hc
    have hcY' : IsChain G.Adj (a :: Y.reverse ++ [b]) := by
      have : IsChain G.Adj (b :: Y ++ [a]).reverse := by
        rw [isChain_reverse]
        exact IsChain.imp (fun _ _ h => h.symm) hcY
      simpa using this
    have hne : B.reverse ++ A = [] → X ≠ [] ∧ Y ≠ [] := by
      intro hq
      obtain ⟨hB0, hA0⟩ := append_eq_nil_iff.1 hq
      rw [reverse_eq_nil_iff] at hB0
      subst hB0 hA0
      have hbv : v = b := by
        have := congrArg List.head? e1
        simpa using this
      have hau : u = a := by
        have : (v :: R) ++ [u] = (b :: C.reverse) ++ [a] := by simpa using e4
        simpa using (append_inj' this rfl).2
      subst hbv hau
      have no : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by simp [SimpleGraph.deleteEdges_adj]
      constructor
      · rintro rfl
        simp only [nil_append, cons_append, isChain_cons_cons] at hMH
        exact no hMH.1
      · rintro rfl
        have h : IsChain (G.deleteEdges {s(u, v)}).Adj (u :: X ++ v :: [u]) := by simpa using hMH
        have := (isChain_split.1 h).2
        simp only [isChain_cons_cons] at this
        exact no this.1.symm
    have ndM := hMc.1
    have aQ : a ∉ B.reverse ++ A := fun h => hQM a h aM
    have bQ : b ∉ B.reverse ++ A := fun h => hQM b h bM
    have ndAll : (a :: b :: (X ++ Y.reverse ++ (B.reverse ++ A))).Nodup := by
      have p1 : (a :: b :: (X ++ Y.reverse ++ (B.reverse ++ A))).Perm ((a :: (X ++ b :: Y)) ++ (B.reverse ++ A)) := by
        rw [cons_append]
        refine Perm.cons a ?_
        rw [← cons_append]
        refine Perm.append_right _ ?_
        exact (((reverse_perm Y).append_left X).cons b).trans perm_middle.symm
      refine p1.nodup_iff.2 (nodup_append.2 ⟨ndM, hQnd, ?_⟩)
      intro z hz w hw h
      subst h
      exact hQM z hw (rT.mem_iff.2 hz)
    refine thetaSorted G a b X Y.reverse (B.reverse ++ A) ndAll hcX hcY' hQchain ?_ ?_ ?_
    · by_contra h
      rw [not_or, not_not, not_not, reverse_eq_nil_iff] at h
      have := hMc.2.1
      rw [h.1, h.2] at this
      simp at this
    · by_cases hq : B.reverse ++ A = []
      · exact Or.inl (hne hq).1
      · exact Or.inr hq
    · by_cases hq : B.reverse ++ A = []
      · exact Or.inl (by simpa using (hne hq).2)
      · exact Or.inr hq
  by_cases h1 : ∃ w ∈ u :: v :: R, w ∈ M
  ·
    obtain ⟨w, wL, wM⟩ := h1
    obtain ⟨X, rX⟩ := rotTo wL
    obtain ⟨Y, rY⟩ := rotTo wM
    have hX := hL.rot rX
    obtain ⟨hY, -⟩ := hMG w Y rY
    have ndX := nodup_cons.1 hX.1
    have ndY := nodup_cons.1 hY.1
    have nd : (w :: (X ++ Y)).Nodup := by
      refine nodup_cons.2 ⟨by rw [mem_append, not_or]; exact ⟨ndX.1, ndY.1⟩, nodup_append.2 ⟨ndX.2, ndY.2, ?_⟩⟩
      intro z hz z' hz' h
      subst h
      refine h2 ⟨w, wL, z, rX.mem_iff.2 (mem_cons_of_mem _ hz), wM, rY.mem_iff.2 (mem_cons_of_mem _ hz'), ?_⟩
      rintro rfl
      exact ndX.1 hz
    have lX := hX.2.1
    have lY := hY.2.1
    simp only [length_cons] at lX lY
    rcases le_total X.length Y.length with h | h
    · exact Or.inl ⟨_, _, by omega, by omega, fig8Hom G w X Y nd hX.chain hY.chain⟩
    · have nd' : (w :: (Y ++ X)).Nodup := (perm_append_comm.cons w).nodup_iff.1 nd
      exact Or.inl ⟨_, _, by omega, by omega, fig8Hom G w Y X nd' hY.chain hX.chain⟩
  have dis : ∀ z, z ∈ u :: v :: R → z ∈ M → False := fun z h h' => h1 ⟨z, h, h'⟩
  let Q : ℕ → Prop := fun n => ∃ a ∈ u :: v :: R, ∃ b ∈ M, ∃ Z : List V, Z.length = n ∧
    IsChain G.Adj (a :: Z ++ [b]) ∧ (a :: Z ++ [b]).Nodup
  have ex : ∃ n, Q n := by
    have hM0 : M ≠ [] := by
      intro h
      have := hM.2.1
      simp [h] at this
    obtain ⟨y, yM⟩ := exists_mem_of_ne_nil M hM0
    obtain ⟨p, hp⟩ := (hG.preconnected u y).exists_isPath
    have huy : u ≠ y := fun h => dis u mem_cons_self (h ▸ yM)
    obtain ⟨T, hT⟩ : ∃ T, p.support = u :: T := by
      cases p with
      | nil => exact ⟨_, rfl⟩
      | cons h q => exact ⟨_, rfl⟩
    have hlast : p.support.getLast? = some y := by
      rw [getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
    have hdl : ∃ W, p.support = u :: W ++ [y] := by
      rcases eq_nil_or_concat T with rfl | ⟨W, z, rfl⟩
      · rw [hT] at hlast
        simp at hlast
        exact (huy hlast).elim
      · rw [concat_eq_append, ← cons_append] at hT
        rw [hT, getLast?_concat, Option.some.injEq] at hlast
        exact ⟨W, hlast ▸ hT⟩
    obtain ⟨W, hW⟩ := hdl
    exact ⟨_, u, mem_cons_self, y, yM, W, rfl, hW ▸ p.isChain_adj_support, hW ▸ hp.support_nodup⟩
  obtain ⟨a, aL, b, bM, Z, hZ, hZc, hZn⟩ := Nat.find_spec ex
  have mini : ∀ n, n < Z.length → ¬ Q n := fun n h => Nat.find_min ex (hZ ▸ h)
  have ZL : ∀ z ∈ Z, z ∉ u :: v :: R := by
    intro z hz zL
    obtain ⟨s, t, rfl⟩ := mem_iff_append.1 hz
    have suf : (z :: t ++ [b]) <:+ (a :: (s ++ z :: t) ++ [b]) := ⟨a :: s, by simp⟩
    exact mini t.length (by simp; omega)
      ⟨z, zL, b, bM, t, rfl, hZc.suffix suf, hZn.sublist suf.sublist⟩
  have ZM : ∀ z ∈ Z, z ∉ M := by
    intro z hz zM
    obtain ⟨s, t, rfl⟩ := mem_iff_append.1 hz
    have pre : (a :: s ++ [z]) <+: (a :: (s ++ z :: t) ++ [b]) := ⟨t ++ [b], by simp⟩
    exact mini s.length (by simp)
      ⟨a, aL, z, zM, s, rfl, (by obtain ⟨r, hr⟩ := pre; rw [← hr] at hZc; exact hZc.left_of_append), hZn.sublist pre.sublist⟩
  obtain ⟨X, rX⟩ := rotTo aL
  obtain ⟨Y, rY⟩ := rotTo bM
  have hX := hL.rot rX
  obtain ⟨hY, -⟩ := hMG b Y rY
  have ndZ : Z.Nodup := hZn.sublist ((sublist_append_left Z [b]).trans (sublist_cons_self a _))
  have nd : ((a :: X) ++ (b :: Y) ++ Z).Nodup := by
    refine nodup_append.2 ⟨nodup_append.2 ⟨hX.1, hY.1, ?_⟩, ndZ, ?_⟩
    · intro z hz w hw h
      subst h
      exact dis z (rX.mem_iff.2 hz) (rY.mem_iff.2 hw)
    · intro z hz w hw h
      subst h
      rcases mem_append.1 hz with hz | hz
      exacts [ZL z hw (rX.mem_iff.2 hz), ZM z hw (rY.mem_iff.2 hz)]
  have nd' : (a :: b :: (X ++ Y ++ Z)).Nodup := by
    refine Perm.nodup_iff ?_ |>.1 nd
    simp only [cons_append, append_assoc]
    exact perm_middle.cons a
  have lX := hX.2.1
  have lY := hY.2.1
  simp only [length_cons] at lX lY
  rcases le_total X.length Y.length with h | h
  · exact Or.inr (Or.inl ⟨_, _, _, by omega, by omega, by omega, dumbHom G a b X Y Z nd' hX.chain hY.chain hZc⟩)
  · have nd'' : (b :: a :: (Y ++ X ++ Z.reverse)).Nodup := by
      refine Perm.nodup_iff ?_ |>.1 nd'
      refine (Perm.swap _ _ _).trans ((((perm_append_comm.append (reverse_perm Z).symm).cons a).cons b))
    have hZr : IsChain G.Adj (b :: Z.reverse ++ [a]) := by
      have : IsChain G.Adj (a :: Z ++ [b]).reverse := by
        rw [isChain_reverse]
        exact IsChain.imp (fun _ _ h => h.symm) hZc
      simpa using this
    exact Or.inr (Or.inl ⟨_, _, _, by omega, by omega, by omega,
      dumbHom G b a Y X Z.reverse nd'' hY.chain hX.chain hZr⟩)
theorem hasCycle {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (h : n ≤ G.edgeSet.ncard) :
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle := by
  by_contra hc
  have ht : G.IsTree := ⟨hG, fun v c hcy => hc ⟨v, c, hcy⟩⟩
  have := (SimpleGraph.isTree_iff_connected_and_card.1 ht).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega
theorem cycList {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    ∃ w R, Cyc G (v :: w :: R) ∧ s(v, w) ∈ c.edges := by
  have h3 := hc.three_le_length
  have hnd := hc.support_nodup
  have hch := c.isChain_adj_support
  have hs : c.support = v :: c.support.tail := c.cons_tail_support.symm
  have hlen : c.support.tail.length = c.length := by simp
  have ht : c.support.tail ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hlast : c.support.tail.getLast ht = v := by rw [getLast_tail]; exact c.getLast_support
  obtain ⟨T, hT⟩ : ∃ T, c.support.tail = T ++ [v] :=
    ⟨c.support.tail.dropLast, by
      conv_lhs => rw [← dropLast_concat_getLast ht, hlast]⟩
  rw [hT] at hnd hlen
  rw [hs, hT] at hch
  have hed : ∀ w R, T = w :: R → s(v, w) ∈ c.edges := by
    intro w R e
    cases c with
    | nil => simp at h3
    | cons h p =>
      rw [e] at hT
      simp only [SimpleGraph.Walk.support_cons, tail_cons] at hT
      rw [p.cons_tail_support.symm, cons_append] at hT
      obtain ⟨rfl, -⟩ := cons.inj hT
      simp
  match T, hnd, hlen, hch, hed with
  | [], _, hlen, _, _ => simp at hlen; omega
  | w :: R, hnd, hlen, hch, hed =>
    refine ⟨w, R, ⟨?_, ?_, (Cycle.chain_coe_cons _ _ _).2 hch⟩, hed w R rfl⟩
    · exact (perm_append_singleton v (w :: R)).nodup_iff.1 hnd
    · simp at hlen ⊢; omega
theorem structHom : StructHom := by
  intro n G hG hE
  obtain ⟨v, c, hc⟩ := hasCycle G hG (by omega)
  obtain ⟨w, R, hL, he⟩ := cycList hc
  have heG : s(v, w) ∈ G.edgeSet := c.edges_subset_edgeSet he
  have hbr : ¬ G.IsBridge s(v, w) := fun h => h.notMem_edges_of_isCycle hc he
  have hH := hG.connected_delete_edge_of_not_isBridge hbr
  have hEH : n ≤ (G.deleteEdges {s(v, w)}).edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem heG]
    omega
  obtain ⟨v', c', hc'⟩ := hasCycle _ hH hEH
  obtain ⟨w', R', hM, -⟩ := cycList hc'
  exact twoCycles G hG v w R _ hL hM
end Bic.Hom

end

section

namespace Bic.Grow
open Bic Finset
theorem peel_trans {V : Type} [DecidableEq V] {G : SimpleGraph V} {J K T : Finset V}
    (h1 : Peel G J K) (h2 : Peel G K T) : Peel G J T := by
  induction h2 with
  | base => exact h1
  | add w _ hw ha ih => exact Peel.add w ih hw ha
section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
def eT (T : Finset (Fin n)) : Finset (Sym2 (Fin n)) := G.edgeFinset.filter (fun e => e ∈ T.sym2)
theorem eT_insert (T : Finset (Fin n)) (w : Fin n) (hw : w ∉ T) :
    (eT G (insert w T)).card = (eT G T).card + (T.filter (G.Adj w)).card := by
  have h : eT G (insert w T) = eT G T ∪ (T.filter (G.Adj w)).image (fun a => s(w, a)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [eT, mem_union, mem_filter, mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        mk_mem_sym2_iff, mem_insert]
      constructor
      · rintro ⟨hab, ha | ha, hb | hb⟩
        · exact absurd (ha.trans hb.symm) hab.ne
        · subst ha
          exact Or.inr ⟨b, ⟨hb, hab⟩, rfl⟩
        · subst hb
          exact Or.inr ⟨a, ⟨ha, hab.symm⟩, Sym2.eq_swap⟩
        · exact Or.inl ⟨hab, ha, hb⟩
      · rintro (⟨hab, ha, hb⟩ | ⟨c, ⟨hc, hwc⟩, he⟩)
        · exact ⟨hab, Or.inr ha, Or.inr hb⟩
        · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1 h2
            exact ⟨hwc, Or.inl rfl, Or.inr hc⟩
          · subst h1 h2
            exact ⟨hwc.symm, Or.inr hc, Or.inl rfl⟩
  rw [h, card_union_of_disjoint, card_image_of_injective]
  · intro a b hab
    exact Sym2.congr_right.1 hab
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨a, _, rfl⟩ := mem_image.1 he'
    exact hw (mk_mem_sym2_iff.1 (mem_filter.1 he).2).1
theorem grow_aux (hc : G.Connected) (T : Finset (Fin n)) (hT : T.Nonempty) :
    (eT G T).card + (n - T.card) ≤ (eT G univ).card ∧
      ((eT G univ).card ≤ (eT G T).card + (n - T.card) → Peel G T univ) := by
  induction hm : n - T.card using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    by_cases hu : T = univ
    · subst hu
      have : m = 0 := by simp at hm; omega
      subst this
      exact ⟨le_rfl, fun _ => Peel.base⟩
    · obtain ⟨v, hv⟩ : ∃ v, v ∉ T := by
        by_contra h
        push Not at h
        exact hu (eq_univ_of_forall h)
      obtain ⟨u, hu'⟩ := hT
      obtain ⟨p⟩ := hc.preconnected u v
      obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart (T : Set (Fin n)) (by simpa using hu') (by simpa using hv)
      have hw : d.snd ∉ T := by simpa using hd2
      have hnb : 0 < (T.filter (G.Adj d.snd)).card :=
        card_pos.2 ⟨d.fst, mem_filter.2 ⟨by simpa using hd1, d.adj.symm⟩⟩
      have hcard : (insert d.snd T).card = T.card + 1 := card_insert_of_notMem hw
      have hle : (insert d.snd T).card ≤ n := by simpa using card_le_univ (insert d.snd T)
      have h := ih (n - (insert d.snd T).card) (by omega) (insert d.snd T) (insert_nonempty _ _) rfl
      rw [eT_insert G T _ hw] at h
      refine ⟨by omega, fun hle' => ?_⟩
      have h1 : (T.filter (G.Adj d.snd)).card ≤ 1 := by omega
      have hp : Peel G T (insert d.snd T) :=
        Peel.add _ Peel.base hw (fun a ha b hb haa hab =>
          card_le_one.1 h1 a (mem_filter.2 ⟨ha, haa⟩) b (mem_filter.2 ⟨hb, hab⟩))
      exact peel_trans hp (h.2 (by omega))
end
section
variable {B ι : Type} (k : ι → ℕ) (s t : ι → B)
def pv (i : ι) (m : ℕ) : B ⊕ Σ i, Fin (k i) :=
  if m = 0 then .inl (s i) else if h : m - 1 < k i then .inr ⟨i, ⟨m - 1, h⟩⟩ else .inl (t i)
theorem pv_zero (i : ι) : pv k s t i 0 = .inl (s i) := if_pos rfl
theorem pv_mid (i : ι) (m : ℕ) (h : m < k i) : pv k s t i (m + 1) = .inr ⟨i, ⟨m, h⟩⟩ := by
  unfold pv
  rw [if_neg (by omega), dif_pos (show m + 1 - 1 < k i by omega)]
  rfl
theorem pv_end (i : ι) (m : ℕ) (h : m = k i + 1) : pv k s t i m = .inl (t i) := by
  unfold pv
  rw [if_neg (by omega), dif_neg (by omega)]
theorem pv_cases (i : ι) (m : ℕ) (hm : m ≤ k i + 1) :
    (m = 0 ∧ pv k s t i m = .inl (s i)) ∨ (m = k i + 1 ∧ pv k s t i m = .inl (t i)) ∨
      ∃ (h : m - 1 < k i), 0 < m ∧ pv k s t i m = .inr ⟨i, ⟨m - 1, h⟩⟩ := by
  by_cases h0 : m = 0
  · subst h0
    exact Or.inl ⟨rfl, pv_zero k s t i⟩
  by_cases h : m - 1 < k i
  · refine Or.inr (Or.inr ⟨h, by omega, ?_⟩)
    unfold pv
    rw [if_neg h0, dif_pos h]
  · exact Or.inr (Or.inl ⟨by omega, pv_end k s t i m (by omega)⟩)
theorem inr_inj' {i j : ι} {a : Fin (k i)} {b : Fin (k j)}
    (h : (Sum.inr ⟨i, a⟩ : B ⊕ Σ i, Fin (k i)) = Sum.inr ⟨j, b⟩) : i = j ∧ a.val = b.val := by
  have h' := Sum.inr.inj h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h'
  subst h1
  exact ⟨rfl, congrArg Fin.val (eq_of_heq h2)⟩
theorem pv_inj (i : ι) (a b : ℕ) (ha : a ≤ k i + 1) (hb : b ≤ k i + 1) (h : pv k s t i a = pv k s t i b) :
    a = b ∨ (s i = t i ∧ ((a = 0 ∧ b = k i + 1) ∨ (a = k i + 1 ∧ b = 0))) := by
  rcases pv_cases k s t i a ha with ⟨a0, ea⟩ | ⟨a0, ea⟩ | ⟨ha', a0, ea⟩ <;>
  rcases pv_cases k s t i b hb with ⟨b0, eb⟩ | ⟨b0, eb⟩ | ⟨hb', b0, eb⟩ <;>
  rw [ea, eb] at h
  · left; omega
  · exact Or.inr ⟨Sum.inl.inj h, Or.inl ⟨a0, b0⟩⟩
  · exact absurd h (by simp)
  · exact Or.inr ⟨(Sum.inl.inj h).symm, Or.inr ⟨a0, b0⟩⟩
  · left; omega
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · have := (inr_inj' k h).2
    simp only at this
    left; omega
def ed (x : Σ i, Fin (k i + 1)) : Sym2 (B ⊕ Σ i, Fin (k i)) := s(pv k s t x.1 x.2.val, pv k s t x.1 (x.2.val + 1))
theorem ed_adj (h1 : ∀ i, s i = t i → 2 ≤ k i) (i : ι) (j : ℕ) (hj : j ≤ k i) :
    (Chain k s t).Adj (pv k s t i j) (pv k s t i (j + 1)) := by
  rw [Chain, SimpleGraph.fromRel_adj]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [pv_zero]
    rcases Nat.eq_zero_or_pos (k i) with hk | hk
    · rw [pv_end k s t i (0 + 1) (by omega)]
      refine ⟨fun h => ?_, Or.inl ⟨i, hk, rfl, rfl⟩⟩
      have := h1 i (Sum.inl.inj h)
      omega
    · rw [pv_mid k s t i 0 hk]
      exact ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm : m < k i := by omega
    rw [pv_mid k s t i m hm]
    rcases Nat.lt_or_ge (m + 1) (k i) with h | h
    · rw [pv_mid k s t i (m + 1) h]
      refine ⟨fun e => ?_, Or.inl ⟨rfl, rfl⟩⟩
      have := (inr_inj' k e).2
      simp only at this
      omega
    · rw [pv_end k s t i (m + 1 + 1) (by omega)]
      exact ⟨by simp, Or.inr (Or.inr ⟨rfl, show m + 1 = k i by omega⟩)⟩
end
end Bic.Grow

end

section

namespace Tri.Struct
open Bic Bic.Grow Finset List
section
variable {B ι : Type} (k : ι → ℕ) (s t : ι → B)
theorem ed_inj (h1 : ∀ i, s i = t i → 2 ≤ k i) (h2 : ∀ i j, k i = 0 → k j = 0 → s(s i, t i) = s(s j, t j) → i = j) :
    Function.Injective (ed k s t) := by
  rintro ⟨i, ⟨j, hj⟩⟩ ⟨i', ⟨j', hj'⟩⟩ h
  simp only [ed] at h
  have hii : i = i' := by
    rcases Nat.eq_zero_or_pos (k i) with hk | hk
    · have j0 : j = 0 := by omega
      subst j0
      rw [pv_zero, pv_end k s t i (0 + 1) (by omega)] at h
      have hk' : k i' = 0 := by
        by_contra hk'
        have hm : pv k s t i' j' = .inl (s i) ∨ pv k s t i' j' = .inl (t i) := by
          rcases Sym2.eq_iff.1 h with ⟨x, _⟩ | ⟨_, x⟩
          · exact Or.inl x.symm
          · exact Or.inr x.symm
        have hm' : pv k s t i' (j' + 1) = .inl (s i) ∨ pv k s t i' (j' + 1) = .inl (t i) := by
          rcases Sym2.eq_iff.1 h with ⟨_, x⟩ | ⟨x, _⟩
          · exact Or.inr x.symm
          · exact Or.inl x.symm
        rcases Nat.eq_zero_or_pos j' with h0 | h0
        · subst h0
          rw [pv_mid k s t i' 0 (by omega)] at hm'
          rcases hm' with x | x <;> exact absurd x (by simp)
        · obtain ⟨m, rfl⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
          rw [pv_mid k s t i' m (by omega)] at hm
          rcases hm with x | x <;> exact absurd x (by simp)
      have j0' : j' = 0 := by omega
      subst j0'
      rw [pv_zero, pv_end k s t i' (0 + 1) (by omega)] at h
      refine h2 i i' hk hk' ?_
      apply Sym2.map.injective (Sum.inl_injective (α := B) (β := Σ i, Fin (k i)))
      simpa only [Sym2.map_mk] using h
    · have key : ∀ m (hm : m < k i), pv k s t i' j' = .inr ⟨i, ⟨m, hm⟩⟩ ∨ pv k s t i' (j' + 1) = .inr ⟨i, ⟨m, hm⟩⟩ → i = i' := by
        intro m hm hx
        have : ∀ a, a ≤ k i' + 1 → pv k s t i' a = .inr ⟨i, ⟨m, hm⟩⟩ → i = i' := by
          intro a ha e
          rcases pv_cases k s t i' a ha with ⟨_, ea⟩ | ⟨_, ea⟩ | ⟨_, _, ea⟩ <;> rw [ea] at e
          · exact absurd e (by simp)
          · exact absurd e (by simp)
          · exact (inr_inj' k e).1.symm
        rcases hx with x | x
        · exact this j' (by omega) x
        · exact this (j' + 1) (by omega) x
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        rw [pv_mid k s t i 0 hk] at h
        rcases Sym2.eq_iff.1 h with ⟨_, x⟩ | ⟨_, x⟩
        · exact key 0 hk (Or.inr x.symm)
        · exact key 0 hk (Or.inl x.symm)
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        have hm : m < k i := by omega
        rw [pv_mid k s t i m hm] at h
        rcases Sym2.eq_iff.1 h with ⟨x, _⟩ | ⟨x, _⟩
        · exact key m hm (Or.inl x.symm)
        · exact key m hm (Or.inr x.symm)
  subst hii
  have hjj : j = j' := by
    rcases Sym2.eq_iff.1 h with ⟨x, _⟩ | ⟨x, y⟩
    · rcases pv_inj k s t i j j' (by omega) (by omega) x with e | ⟨_, e⟩ <;> omega
    · rcases Nat.eq_zero_or_pos (k i) with hk | hk
      · omega
      rcases pv_inj k s t i j (j' + 1) (by omega) (by omega) x with e | ⟨e1, e⟩ <;>
      rcases pv_inj k s t i (j + 1) j' (by omega) (by omega) y with f | ⟨f1, f⟩
      · omega
      · have := h1 i f1; omega
      · have := h1 i e1; omega
      · have := h1 i e1; omega
  subst hjj
  rfl
theorem model_edges [Fintype ι] [Fintype B] (h1 : ∀ i, s i = t i → 2 ≤ k i)
    (h2 : ∀ i j, k i = 0 → k j = 0 → s(s i, t i) = s(s j, t j) → i = j) :
    ∑ i, (k i + 1) ≤ (Chain k s t).edgeSet.ncard := by
  have hsub : Set.range (ed k s t) ⊆ (Chain k s t).edgeSet := by
    rintro e ⟨⟨i, j⟩, rfl⟩
    exact ed_adj k s t h1 i j.val (by have := j.isLt; omega)
  refine le_trans (le_of_eq ?_) (Set.ncard_le_ncard hsub (Set.toFinite _))
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (ed_inj k s t h1 h2), Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp
end
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
theorem base {m p : ℕ} (k : Fin p → ℕ) (s t : Fin p → Fin m) (f : Fin m → V) (l : Fin p → List V)
    (hlen : ∀ i, (l i).length = k i) (hn : (List.ofFn f ++ (List.ofFn l).flatten).Nodup)
    (hf : Function.Injective f) (hd : ∀ i j x, x ∈ l i → x ∈ l j → i = j)
    (hc : ∀ i, IsChain G.Adj (f (s i) :: l i ++ [f (t i)])) :
    ∃ φ : Chain k s t →g G, Function.Injective φ ∧ univ.image φ = (List.ofFn f ++ (List.ofFn l).flatten).toFinset := by
  rw [nodup_append] at hn
  obtain ⟨-, hn2, hn3⟩ := hn
  have hl : ∀ i, (l i).Nodup := fun i => (nodup_flatten.1 hn2).1 _ (mem_ofFn.2 ⟨i, rfl⟩)
  have hfl : ∀ b i, f b ∉ l i := fun b i h =>
    hn3 _ (mem_ofFn.2 ⟨b, rfl⟩) _ (mem_flatten.2 ⟨_, mem_ofFn.2 ⟨i, rfl⟩, h⟩) rfl
  let g : (Fin m ⊕ Σ i, Fin (k i)) → V := fun
    | .inl b => f b
    | .inr p => (l p.1)[p.2.val]'(by rw [hlen]; exact p.2.isLt)
  have key : ∀ x y, chainRel k s t x y → G.Adj (g x) (g y) := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
    · obtain ⟨i, h0, rfl, rfl⟩ := h
      have e : l i = [] := length_eq_zero_iff.1 (by rw [hlen]; exact h0)
      have := hc i
      rw [e] at this
      simpa [g] using this
    · have hj := hlen j
      have hq := q.isLt
      have hch := isChain_iff_getElem.1 (hc j)
      rcases h with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
      · have := hch 0 (by simp)
        simp only at h0
        simpa [g, h0, getElem_append_left (show 0 < (l j).length by omega)] using this
      · have := hch (q.val + 1) (by simp; omega)
        simp only at h1
        simp only [cons_append, getElem_cons_succ] at this
        rw [getElem_append_left (show q.val < (l j).length by omega),
          getElem_append_right (show (l j).length ≤ q.val + 1 by omega)] at this
        simpa [g] using this.symm
    · exact h.elim
    · obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      subst h1
      have hi := hlen i
      have hp := p.isLt
      have hq := q.isLt
      have := isChain_iff_getElem.1 (hc i) (p.val + 1) (by simp; omega)
      simp only [cons_append, getElem_cons_succ] at this
      rw [getElem_append_left (show p.val < (l i).length by omega),
        getElem_append_left (show p.val + 1 < (l i).length by omega)] at this
      simpa [g, h2] using this
  have hg : Function.Injective g := by
    rintro (a | ⟨i, p⟩) (b | ⟨j, q⟩) h
    · exact congrArg _ (hf h)
    · change f a = (l j)[q.val]'_ at h
      exact (hfl a j (h ▸ getElem_mem _)).elim
    · change (l i)[p.val]'_ = f b at h
      exact (hfl b i (h ▸ getElem_mem _)).elim
    · change (l i)[p.val]'_ = (l j)[q.val]'_ at h
      have : i = j := hd i j _ (getElem_mem _) (by rw [h]; exact getElem_mem _)
      subst this
      have : p = q := Fin.ext ((hl i).getElem_inj_iff.1 h)
      subst this
      rfl
  refine ⟨⟨g, ?_⟩, hg, ?_⟩
  · intro x y h
    rcases h.2 with h | h
    · exact key _ _ h
    · exact (key _ _ h).symm
  · ext v
    simp only [mem_image, mem_univ, true_and, mem_toFinset, mem_append, mem_ofFn, mem_flatten]
    constructor
    · rintro ⟨(b | ⟨i, p⟩), rfl⟩
      · exact Or.inl ⟨b, rfl⟩
      · exact Or.inr ⟨l i, ⟨i, rfl⟩, getElem_mem _⟩
    · rintro (⟨b, rfl⟩ | ⟨L, ⟨i, rfl⟩, h⟩)
      · exact ⟨.inl b, rfl⟩
      · obtain ⟨m, hm, rfl⟩ := mem_iff_getElem.1 h
        exact ⟨.inr ⟨i, ⟨m, by rw [← hlen]; exact hm⟩⟩, rfl⟩
theorem disj_of_nodup {ι : Type} {m : ℕ} (l : Fin m → List ι) (h : (List.ofFn l).flatten.Nodup) :
    ∀ i j x, x ∈ l i → x ∈ l j → i = j := by
  have hp := (nodup_flatten.1 h).2
  rw [pairwise_ofFn] at hp
  intro i j x hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact (hp h hi hj).elim
  · exact h
  · exact (hp h hj hi).elim
theorem model {m p : ℕ} (k : Fin p → ℕ) (s t : Fin p → Fin m) (f : Fin m → V) (l : Fin p → List V)
    (hlen : ∀ i, (l i).length = k i) (L : List V) (hL : L = List.ofFn f ++ (List.ofFn l).flatten) (hn : L.Nodup)
    (hc : ∀ i, IsChain G.Adj (f (s i) :: l i ++ [f (t i)])) :
    ∃ φ : Chain k s t →g G, Function.Injective φ ∧ univ.image φ = L.toFinset ∧ L.toFinset.card = m + ∑ i, k i := by
  subst hL
  have hn' := nodup_append.1 hn
  obtain ⟨φ, h1, h2⟩ := base G k s t f l hlen hn (nodup_ofFn.1 hn'.1) (disj_of_nodup l hn'.2.1) hc
  refine ⟨φ, h1, h2, ?_⟩
  rw [← h2, card_image_of_injective _ h1, card_univ, Bic.Core.card_chain, Fintype.card_fin]
theorem chain_rev {p q : V} {A : List V} (h : IsChain G.Adj (p :: A ++ [q])) : IsChain G.Adj (q :: A.reverse ++ [p]) := by
  have : IsChain G.Adj (p :: A ++ [q]).reverse := by
    rw [isChain_reverse]
    exact IsChain.imp (fun _ _ h => h.symm) h
  simpa using this
theorem chain_cat {p m q : V} {A B : List V} (h1 : IsChain G.Adj (p :: A ++ [m])) (h2 : IsChain G.Adj (m :: B ++ [q])) :
    IsChain G.Adj (p :: (A ++ m :: B) ++ [q]) := by
  have := (isChain_split (R := G.Adj) (c := m) (l₁ := p :: A) (l₂ := B ++ [q])).2 ⟨h1, h2⟩
  simpa using this
theorem chain_cut {p m q : V} {A B : List V} (h : IsChain G.Adj (p :: (A ++ m :: B) ++ [q])) :
    IsChain G.Adj (p :: A ++ [m]) ∧ IsChain G.Adj (m :: B ++ [q]) := by
  apply (isChain_split (R := G.Adj) (c := m) (l₁ := p :: A) (l₂ := B ++ [q])).1
  simpa using h
theorem ndc {L L' : List V} (h : L.Nodup) (hc : ∀ v, L'.count v ≤ L.count v) : L'.Nodup :=
  nodup_iff_count_le_one.2 fun v => (hc v).trans (nodup_iff_count_le_one.1 h v)
def Ear (H : SimpleGraph V) (x y : V) (E : List V) : Prop := IsChain G.Adj (x :: E ++ [y]) ∧ (E = [] → ¬ H.Adj x y)
theorem Ear.symm {H : SimpleGraph V} {x y : V} {E : List V} (h : Ear G H x y E) : Ear G H y x E.reverse :=
  ⟨chain_rev G h.1, fun e he => h.2 (reverse_eq_nil_iff.1 e) he.symm⟩
theorem Ear.ne {H : SimpleGraph V} {x y : V} {E P : List V} (h : Ear G H x y E) (hP : IsChain H.Adj (x :: P ++ [y])) :
    P ≠ [] ∨ E ≠ [] := by
  by_cases e : E = []
  · refine Or.inl fun p => h.2 e ?_
    subst p
    simpa using hP
  · exact Or.inr e
theorem arcs (H : SimpleGraph V) (a x y : V) (X : List V) (nd : (a :: X).Nodup) (h2 : 2 ≤ X.length)
    (hc : IsChain H.Adj (a :: X ++ [a])) (hx : x ∈ a :: X) (hy : y ∈ a :: X) (hxy : x ≠ y) :
    ∃ P Q : List V, IsChain H.Adj (x :: P ++ [y]) ∧ IsChain H.Adj (x :: Q ++ [y]) ∧ (x :: y :: (P ++ Q)).Perm (a :: X) ∧
      (P ≠ [] ∨ Q ≠ []) := by
  have hC : Bic.Hom.Cyc H (a :: X) := ⟨nd, by simp; omega, (Cycle.chain_coe_cons _ _ _).2 hc⟩
  obtain ⟨T, rT⟩ := Bic.Hom.rotTo hx
  have hC' := hC.rot rT
  have yT : y ∈ T := by
    rcases List.mem_cons.1 (rT.mem_iff.1 hy) with h | h
    exacts [absurd h.symm hxy, h]
  obtain ⟨P, R, rfl⟩ := mem_iff_append.1 yT
  have hch : IsChain H.Adj (x :: (P ++ y :: R) ++ [x]) := hC'.chain
  obtain ⟨c1, c2⟩ := chain_cut H hch
  have perm : (x :: y :: (P ++ R.reverse)).Perm (x :: (P ++ y :: R)) :=
    (((reverse_perm R).append_left P).cons y |>.trans perm_middle.symm).cons x
  refine ⟨P, R.reverse, c1, chain_rev H c2, perm.trans rT.perm.symm, ?_⟩
  have hl := (perm.trans rT.perm.symm).length_eq
  by_contra h
  rw [not_or, not_not, not_not] at h
  rw [h.1, h.2] at hl
  simp at hl
  omega
end
section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
theorem hom_edges {U : Type} [Fintype U] (H : SimpleGraph U) [Fintype H.edgeSet] [DecidableEq U] (φ : H →g G) :
    H.edgeFinset.image (Sym2.map φ) ⊆ eT G (univ.image φ) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := mem_image.1 he
  induction d using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hd
    rw [Sym2.map_mk, eT, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mk_mem_sym2_iff]
    exact ⟨φ.map_adj hd, mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
theorem lower {U : Type} [Fintype U] (H : SimpleGraph U) (φ : H →g G) (hφ : Function.Injective φ) (m : ℕ)
    (hm : m ≤ H.edgeSet.ncard) (S : Finset (Fin n)) (hS : univ.image φ = S) : m ≤ (eT G S).card := by
  classical
  have h := card_le_card (hom_edges G H φ)
  rw [card_image_of_injective _ (Sym2.map.injective hφ), hS] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm
  omega
theorem tight {U : Type} [Fintype U] (H : SimpleGraph U) (φ : H →g G) (hφ : Function.Injective φ) (m : ℕ)
    (hm : m ≤ H.edgeSet.ncard) (S : Finset (Fin n)) (hS : univ.image φ = S) (h : (eT G S).card ≤ m) :
    ∃ ψ : H ↪g G, rng ψ = S := by
  classical
  subst hS
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm
  have heq : H.edgeFinset.image (Sym2.map φ) = eT G (univ.image φ) :=
    eq_of_subset_of_card_le (hom_edges G H φ) (by rw [card_image_of_injective _ (Sym2.map.injective hφ)]; omega)
  have hind : ∀ a b, G.Adj (φ a) (φ b) → H.Adj a b := by
    intro a b hab
    have : s(φ a, φ b) ∈ eT G (univ.image φ) := by
      rw [eT, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mk_mem_sym2_iff]
      exact ⟨hab, mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    rw [← heq] at this
    obtain ⟨d, hd, he⟩ := mem_image.1 this
    rw [← Sym2.map_mk] at he
    rw [Sym2.map.injective hφ he, SimpleGraph.mem_edgeFinset] at hd
    exact hd
  refine ⟨⟨⟨φ, hφ⟩, fun {a b} => ⟨hind a b, fun h => φ.map_adj h⟩⟩, ?_⟩
  rw [rng, map_eq_image]
  rfl
theorem eT_super (A B : Finset (Fin n)) (h : (A ∩ B).card ≤ 1) :
    (eT G A ∪ eT G B) ⊆ eT G (A ∪ B) ∧ (eT G A ∪ eT G B).card = (eT G A).card + (eT G B).card := by
  constructor
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [eT, mem_union, Finset.mem_filter, Finset.mk_mem_sym2_iff] at he ⊢
      tauto
  · refine card_union_of_disjoint (disjoint_left.2 fun e hA hB => ?_)
    induction e using Sym2.ind with
    | _ a b =>
      simp only [eT, Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hA hB
      exact hA.1.ne (card_le_one.1 h a (mem_inter.2 ⟨hA.2.1, hB.2.1⟩) b (mem_inter.2 ⟨hA.2.2, hB.2.2⟩))
theorem path_grow (K : Finset (Fin n)) (z : Fin n) (hz : z ∈ K) : ∀ Q : List (Fin n), Q.Nodup → (∀ q ∈ Q, q ∉ K) →
    IsChain G.Adj (Q ++ [z]) →
    (eT G K).card + Q.length ≤ (eT G (K ∪ Q.toFinset)).card ∧
      ((eT G (K ∪ Q.toFinset)).card ≤ (eT G K).card + Q.length → Peel G K (K ∪ Q.toFinset))
  | [], _, _, _ => by
    simp only [toFinset_nil, union_empty, length_nil, add_zero, le_refl, true_and]
    exact fun _ => Peel.base
  | w :: Q, nd, hK, hc => by
    rw [nodup_cons] at nd
    have hc' : IsChain G.Adj (Q ++ [z]) := by
      rw [cons_append] at hc
      exact hc.tail
    obtain ⟨ih1, ih2⟩ := path_grow K z hz Q nd.2 (fun q hq => hK q (mem_cons_of_mem _ hq)) hc'
    have hw : w ∉ K ∪ Q.toFinset := by
      rw [mem_union, mem_toFinset, not_or]
      exact ⟨hK w mem_cons_self, nd.1⟩
    have e : K ∪ (w :: Q).toFinset = insert w (K ∪ Q.toFinset) := by
      rw [toFinset_cons, union_insert]
    have hnb : 0 < ((K ∪ Q.toFinset).filter (G.Adj w)).card := by
      refine card_pos.2 ?_
      cases Q with
      | nil =>
        refine ⟨z, Finset.mem_filter.2 ⟨mem_union_left _ hz, ?_⟩⟩
        simpa using hc
      | cons q Q =>
        refine ⟨q, Finset.mem_filter.2 ⟨mem_union_right _ (mem_toFinset.2 mem_cons_self), ?_⟩⟩
        simp only [cons_append, isChain_cons_cons] at hc
        exact hc.1
    rw [e, eT_insert G _ _ hw, length_cons]
    refine ⟨by omega, fun h => ?_⟩
    have h1 : ((K ∪ Q.toFinset).filter (G.Adj w)).card ≤ 1 := by omega
    exact Peel.add _ (ih2 (by omega)) hw (fun a ha b hb haa hab =>
      card_le_one.1 h1 a (Finset.mem_filter.2 ⟨ha, haa⟩) b (Finset.mem_filter.2 ⟨hb, hab⟩))
def Rank2 (S : Finset (Fin n)) : Prop :=
  S.card + 1 ≤ (eT G S).card ∧ ((eT G S).card ≤ S.card + 1 → (∃ r s, IsTwo G S r s ∧ TwoEmb G S r s) ∨ ∃ a b c, IsTheta G S a b c ∧ ∃ φ : theta a b c ↪g G, rng φ = S)
def Goal : Prop :=
  (∃ C R K0 u t, EndCyc G C R K0 u t ∧ CycEmb G C t ∧ Peel G (C ∪ R) univ ∧
    ((∃ r s, IsTwo G K0 r s ∧ TwoEmb G K0 r s) ∨ ∃ a b c, IsTheta G K0 a b c ∧ ∃ φ : theta a b c ↪g G, rng φ = K0)) ∨
  ∃ K cyc dis, Con G K cyc dis ∧ Peel G K univ
variable (hc : G.Connected) (hE : (eT G univ).card = n + 2)
include hc hE
theorem global (S : Finset (Fin n)) (hS : S.Nonempty) :
    (eT G S).card ≤ S.card + 2 ∧ (S.card + 2 ≤ (eT G S).card → Peel G S univ) := by
  have h := grow_aux G hc S hS
  have : S.card ≤ n := by simpa using card_le_univ S
  exact ⟨by omega, fun h' => h.2 (by omega)⟩
theorem finish (S : Finset (Fin n)) (hS : Rank2 G S) (u : Fin n) (T Q : List (Fin n)) (z : Fin n) (hz : z ∈ S)
    (nd : (T ++ Q).Nodup) (hd : ∀ v ∈ T ++ Q, v ∉ S) (hu : (Q ++ [z]).head? = some u) (hQ : IsChain G.Adj (Q ++ [z]))
    (hC : IsChain G.Adj (u :: T ++ [u])) (hT : 2 ≤ T.length) : Goal G := by
  obtain ⟨ndT, ndQ, hTQ⟩ := nodup_append.1 nd
  have uQ : u ∈ Q ∨ u = z ∧ Q = [] := by
    cases Q with
    | nil => exact Or.inr ⟨by simpa using hu.symm, rfl⟩
    | cons q Q => exact Or.inl (by simp at hu; simp [hu])
  have uT : u ∉ T := by
    intro h
    rcases uQ with h' | ⟨h', -⟩
    · exact hTQ u h u h' rfl
    · exact hd u (mem_append_left _ h) (h' ▸ hz)
  have ndC : (u :: T).Nodup := nodup_cons.2 ⟨uT, ndT⟩
  obtain ⟨φ, hφ, him, hcard⟩ := model G (m := 1) (p := 1) (fun _ => (T.length + 1) - 1) (fun _ => 0) (fun _ => 0)
    (fun _ => u) (fun _ => T) (fun _ => rfl) (u :: T) (by simp) ndC (fun _ => hC)
  set C := (u :: T).toFinset with hCdef
  set R := S ∪ Q.toFinset with hRdef
  have hCc : C.card = T.length + 1 := by rw [hCdef, toFinset_card_of_nodup ndC, length_cons]
  have hm : T.length + 1 ≤ (cyc1 (T.length + 1)).edgeSet.ncard := by
    refine le_trans (le_of_eq ?_) (model_edges _ _ _ (fun _ _ => by omega) (fun i j _ _ _ => Subsingleton.elim i j))
    simp
  have eC := lower G _ φ hφ _ hm C him
  obtain ⟨eR, pR⟩ := path_grow G S z hz Q ndQ (fun q hq => hd q (mem_append_right _ hq)) hQ
  rw [← hRdef] at eR pR
  have hRc : R.card = S.card + Q.length := by
    rw [hRdef, card_union_of_disjoint, toFinset_card_of_nodup ndQ]
    exact disjoint_right.2 fun q hq => hd q (mem_append_right _ (mem_toFinset.1 hq))
  have uC : u ∈ C := mem_toFinset.2 mem_cons_self
  have uR : u ∈ R := by
    rcases uQ with h | ⟨h, -⟩
    · exact mem_union_right _ (mem_toFinset.2 h)
    · exact mem_union_left _ (h ▸ hz)
  have hCR : C ∩ R = {u} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨uC, uR⟩, fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hv
    rcases List.mem_cons.1 (mem_toFinset.1 h1) with h1 | h1
    · exact h1
    rcases mem_union.1 h2 with h2 | h2
    · exact (hd v (mem_append_left _ h1) h2).elim
    · exact (hTQ v h1 v (mem_toFinset.1 h2) rfl).elim
  have hUc : (C ∪ R).card + 1 = C.card + R.card := by
    have := card_union_add_card_inter C R
    rw [hCR, card_singleton] at this
    exact this
  have hsup := eT_super G C R (by rw [hCR, card_singleton])
  have hle := card_le_card hsup.1
  rw [hsup.2] at hle
  have hne : (C ∪ R).Nonempty := ⟨u, mem_union_left _ uC⟩
  have hg := global G hc hE (C ∪ R) hne
  have e0 := hS.1
  have eS : (eT G S).card ≤ S.card + 1 := by omega
  have eC' : (eT G C).card ≤ T.length + 1 := by omega
  obtain ⟨ψ, hψ⟩ := tight G _ φ hφ _ hm C him eC'
  have isC : IsCyc G C (T.length + 1) := by
    have := Bic.Core.cyc1_isCyc G Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc (T.length + 1) (by omega) ψ
    rwa [hψ] at this
  refine Or.inl ⟨C, R, S, u, T.length + 1, ⟨isC, hCR, ?_, pR (by omega)⟩, ⟨ψ, hψ⟩, hg.2 (by omega), hS.2 eS⟩
  intro a ha b hb hab
  by_contra h
  rw [not_or] at h
  have hmem : s(a, b) ∈ eT G (C ∪ R) := by
    rw [eT, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mk_mem_sym2_iff]
    exact ⟨hab, mem_union_left _ ha, mem_union_right _ hb⟩
  have heq : eT G C ∪ eT G R = eT G (C ∪ R) := eq_of_subset_of_card_le hsup.1 (by rw [hsup.2]; omega)
  rw [← heq, mem_union] at hmem
  rcases hmem with hm' | hm' <;> simp only [eT, Finset.mem_filter, Finset.mk_mem_sym2_iff] at hm'
  · exact h.2 (by
      have : b ∈ C ∩ R := mem_inter.2 ⟨hm'.2.2, hb⟩
      rwa [hCR, Finset.mem_singleton] at this)
  · exact h.1 (by
      have : a ∈ C ∩ R := mem_inter.2 ⟨ha, hm'.2.1⟩
      rwa [hCR, Finset.mem_singleton] at this)
theorem kern {m p : ℕ} (k : Fin p → ℕ) (s t : Fin p → Fin m) (hp : p = m + 2) (hm : 0 < m)
    (h1 : ∀ i, s i = t i → 2 ≤ k i) (h2 : ∀ i j, k i = 0 → k j = 0 → s(s i, t i) = s(s j, t j) → i = j)
    (φ : Chain k s t →g G) (hφ : Function.Injective φ) :
    ∃ ψ : Chain k s t ↪g G, Peel G (rng ψ) univ := by
  have hcard : (univ.image φ).card = m + ∑ i, k i := by
    rw [card_image_of_injective _ hφ, card_univ, Bic.Core.card_chain, Fintype.card_fin]
  have hed : (univ.image φ).card + 2 ≤ (Chain k s t).edgeSet.ncard := by
    refine le_trans (le_of_eq ?_) (model_edges k s t h1 h2)
    rw [hcard, sum_add_distrib]
    simp
    omega
  have hne : (univ.image φ).Nonempty := card_pos.1 (by omega)
  have hg := global G hc hE _ hne
  have he := lower G _ φ hφ _ hed _ rfl
  obtain ⟨ψ, hψ⟩ := tight G _ φ hφ _ hed _ rfl hg.1
  exact ⟨ψ, hψ ▸ hg.2 he⟩
theorem th4S (a b : Fin n) (X Y Z W : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ W)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b]))
    (hW : IsChain G.Adj (a :: W ++ [b])) (l1 : X.length ≤ Y.length) (l2 : Y.length ≤ Z.length)
    (l3 : Z.length ≤ W.length) (l4 : 0 < Y.length) : Goal G := by
  obtain ⟨φ, hφ, -, -⟩ := model G (m := 2) (p := 4)
    ![(X.length + 1) - 1, (Y.length + 1) - 1, (Z.length + 1) - 1, (W.length + 1) - 1] (fun _ => 0) (fun _ => 1)
    ![a, b] ![X, Y, Z, W] (fun i => by fin_cases i <;> rfl) _ (by simp [List.ofFn_succ]) nd
    (fun i => by fin_cases i <;> assumption)
  obtain ⟨ψ, hψ⟩ := kern G hc hE _ _ _ rfl (by omega) (fun i h => absurd h (by simp))
    (fun i j hi hj _ => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (simp [-List.length_eq_zero_iff] at hi hj; omega)) φ hφ
  exact Or.inr ⟨_, _, _, Con.th4 (X.length + 1) (Y.length + 1) (Z.length + 1) (W.length + 1) (by omega) (by omega)
    (by omega) (by omega) (by omega) ψ rfl, hψ⟩
theorem th4G (a b : Fin n) (Ls : List (List (Fin n))) (h4 : Ls.length = 4) (nd : (a :: b :: Ls.flatten).Nodup)
    (hC : ∀ L ∈ Ls, IsChain G.Adj (a :: L ++ [b])) (hP : Ls.Pairwise (fun X Y => X ≠ [] ∨ Y ≠ [])) : Goal G := by
  let le : List (Fin n) → List (Fin n) → Bool := fun X Y => decide (X.length ≤ Y.length)
  have hperm : (Ls.mergeSort le).Perm Ls := mergeSort_perm _ _
  have hsort : (Ls.mergeSort le).Pairwise (fun X Y => le X Y) := by
    refine pairwise_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) _
    · simp only [le, decide_eq_true_eq] at h1 h2 ⊢; omega
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega
  have nd' : (a :: b :: (Ls.mergeSort le).flatten).Nodup := ((hperm.flatten.cons b).cons a).nodup_iff.2 nd
  have hP' : (Ls.mergeSort le).Pairwise (fun X Y => X ≠ [] ∨ Y ≠ []) :=
    (hperm.pairwise_iff (fun h => Or.symm h)).2 hP
  have hC' : ∀ L ∈ Ls.mergeSort le, IsChain G.Adj (a :: L ++ [b]) := fun L h => hC L (hperm.mem_iff.1 h)
  have hl : (Ls.mergeSort le).length = 4 := hperm.length_eq.trans h4
  generalize Ls.mergeSort le = M at hsort nd' hP' hC' hl
  match M, hl with
  | [X, Y, Z, W], _ =>
    simp only [List.pairwise_cons, List.mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq, le,
      decide_eq_true_eq] at hsort hP'
    have l4 : 0 < Y.length := by
      rcases hP'.1.1 with h | h
      · have := length_pos_iff.2 h
        omega
      · exact length_pos_iff.2 h
    refine th4S G hc hE a b X Y Z W ?_ (hC' X (by simp)) (hC' Y (by simp)) (hC' Z (by simp)) (hC' W (by simp))
      hsort.1.1 hsort.2.1.1 hsort.2.2.1 l4
    simpa using nd'
theorem k9S (a b c : Fin n) (X Y Z W E : List (Fin n)) (nd : (a :: b :: c :: (X ++ Y ++ Z ++ W ++ E)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [c]))
    (hW : IsChain G.Adj (a :: W ++ [c])) (hE' : IsChain G.Adj (b :: E ++ [c])) (l1 : X.length ≤ Y.length)
    (l2 : Z.length ≤ W.length) (l3 : 0 < Y.length) (l4 : 0 < W.length) : Goal G := by
  obtain ⟨φ, hφ, -, -⟩ := model G (m := 3) (p := 5)
    ![(X.length + 1) - 1, (Y.length + 1) - 1, (Z.length + 1) - 1, (W.length + 1) - 1, (E.length + 1) - 1]
    ![0, 0, 0, 0, 1] ![1, 1, 2, 2, 2] ![a, b, c] ![X, Y, Z, W, E] (fun i => by fin_cases i <;> rfl) _
    (by simp [List.ofFn_succ]) nd (fun i => by fin_cases i <;> assumption)
  obtain ⟨ψ, hψ⟩ := kern G hc hE _ _ _ rfl (by omega) (fun i h => by fin_cases i <;> simp at h)
    (fun i j hi hj h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (simp at hi hj h; done)
        | (simp [-List.length_eq_zero_iff] at hi hj; omega)) φ hφ
  exact Or.inr ⟨_, _, _, Con.k9 (X.length + 1) (Y.length + 1) (Z.length + 1) (W.length + 1) (E.length + 1) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ψ rfl, hψ⟩
theorem k9G (a b c : Fin n) (X Y Z W E : List (Fin n)) (nd : (a :: b :: c :: (X ++ Y ++ Z ++ W ++ E)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [c]))
    (hW : IsChain G.Adj (a :: W ++ [c])) (hE' : IsChain G.Adj (b :: E ++ [c])) (p1 : X ≠ [] ∨ Y ≠ [])
    (p2 : Z ≠ [] ∨ W ≠ []) : Goal G := by
  simp only [← length_pos_iff] at p1 p2
  have key : ∀ X Y Z W : List (Fin n), (a :: b :: c :: (X ++ Y ++ Z ++ W ++ E)).Nodup →
      IsChain G.Adj (a :: X ++ [b]) → IsChain G.Adj (a :: Y ++ [b]) → IsChain G.Adj (a :: Z ++ [c]) →
      IsChain G.Adj (a :: W ++ [c]) → X.length ≤ Y.length → Z.length ≤ W.length → 0 < Y.length → 0 < W.length →
      Goal G := fun X Y Z W nd hX hY hZ hW => k9S G hc hE a b c X Y Z W E nd hX hY hZ hW hE'
  have perm : ∀ X' Y' Z' W' : List (Fin n), (∀ v, count v X' + count v Y' = count v X + count v Y) →
      (∀ v, count v Z' + count v W' = count v Z + count v W) → (a :: b :: c :: (X' ++ Y' ++ Z' ++ W' ++ E)).Nodup := by
    intro X' Y' Z' W' h1 h2
    refine ndc nd fun v => ?_
    have := h1 v
    have := h2 v
    simp only [count_cons, count_append]
    omega
  rcases le_total X.length Y.length with a1 | a1 <;> rcases le_total Z.length W.length with a2 | a2
  · exact key X Y Z W nd hX hY hZ hW a1 a2 (by omega) (by omega)
  · exact key X Y W Z (perm _ _ _ _ (fun _ => rfl) (fun _ => Nat.add_comm _ _)) hX hY hW hZ a1 a2 (by omega) (by omega)
  · exact key Y X Z W (perm _ _ _ _ (fun _ => Nat.add_comm _ _) (fun _ => rfl)) hY hX hZ hW a1 a2 (by omega) (by omega)
  · exact key Y X W Z (perm _ _ _ _ (fun _ => Nat.add_comm _ _) (fun _ => Nat.add_comm _ _)) hY hX hW hZ a1 a2
      (by omega) (by omega)
theorem k13S (a b c d : Fin n) (X Y Z W P Q : List (Fin n))
    (nd : (a :: b :: c :: d :: (X ++ Y ++ Z ++ W ++ P ++ Q)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (c :: Z ++ [d]))
    (hW : IsChain G.Adj (c :: W ++ [d])) (hP : IsChain G.Adj (a :: P ++ [c])) (hQ : IsChain G.Adj (b :: Q ++ [d]))
    (l1 : X.length ≤ Y.length) (l2 : Z.length ≤ W.length) (l3 : 0 < Y.length) (l4 : 0 < W.length) : Goal G := by
  obtain ⟨φ, hφ, -, -⟩ := model G (m := 4) (p := 6)
    ![(X.length + 1) - 1, (Y.length + 1) - 1, (Z.length + 1) - 1, (W.length + 1) - 1, (P.length + 1) - 1,
      (Q.length + 1) - 1]
    ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3] ![a, b, c, d] ![X, Y, Z, W, P, Q] (fun i => by fin_cases i <;> rfl) _
    (by simp [List.ofFn_succ]) nd (fun i => by fin_cases i <;> assumption)
  obtain ⟨ψ, hψ⟩ := kern G hc hE _ _ _ rfl (by omega) (fun i h => by fin_cases i <;> simp at h)
    (fun i j hi hj h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (simp at hi hj h; done)
        | (simp [-List.length_eq_zero_iff] at hi hj; omega)) φ hφ
  exact Or.inr ⟨_, _, _, Con.k13 (X.length + 1) (Y.length + 1) (Z.length + 1) (W.length + 1) (P.length + 1)
    (Q.length + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ψ rfl, hψ⟩
theorem k13G (a b c d : Fin n) (X Y Z W P Q : List (Fin n))
    (nd : (a :: b :: c :: d :: (X ++ Y ++ Z ++ W ++ P ++ Q)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (c :: Z ++ [d]))
    (hW : IsChain G.Adj (c :: W ++ [d])) (hP : IsChain G.Adj (a :: P ++ [c])) (hQ : IsChain G.Adj (b :: Q ++ [d]))
    (p1 : X ≠ [] ∨ Y ≠ []) (p2 : Z ≠ [] ∨ W ≠ []) : Goal G := by
  simp only [← length_pos_iff] at p1 p2
  have key : ∀ X Y Z W : List (Fin n), (a :: b :: c :: d :: (X ++ Y ++ Z ++ W ++ P ++ Q)).Nodup →
      IsChain G.Adj (a :: X ++ [b]) → IsChain G.Adj (a :: Y ++ [b]) → IsChain G.Adj (c :: Z ++ [d]) →
      IsChain G.Adj (c :: W ++ [d]) → X.length ≤ Y.length → Z.length ≤ W.length → 0 < Y.length → 0 < W.length →
      Goal G := fun X Y Z W nd hX hY hZ hW => k13S G hc hE a b c d X Y Z W P Q nd hX hY hZ hW hP hQ
  have perm : ∀ X' Y' Z' W' : List (Fin n), (∀ v, count v X' + count v Y' = count v X + count v Y) →
      (∀ v, count v Z' + count v W' = count v Z + count v W) →
      (a :: b :: c :: d :: (X' ++ Y' ++ Z' ++ W' ++ P ++ Q)).Nodup := by
    intro X' Y' Z' W' h1 h2
    refine ndc nd fun v => ?_
    have := h1 v
    have := h2 v
    simp only [count_cons, count_append]
    omega
  rcases le_total X.length Y.length with a1 | a1 <;> rcases le_total Z.length W.length with a2 | a2
  · exact key X Y Z W nd hX hY hZ hW a1 a2 (by omega) (by omega)
  · exact key X Y W Z (perm _ _ _ _ (fun _ => rfl) (fun _ => Nat.add_comm _ _)) hX hY hW hZ a1 a2 (by omega) (by omega)
  · exact key Y X Z W (perm _ _ _ _ (fun _ => Nat.add_comm _ _) (fun _ => rfl)) hY hX hZ hW a1 a2 (by omega) (by omega)
  · exact key Y X W Z (perm _ _ _ _ (fun _ => Nat.add_comm _ _) (fun _ => Nat.add_comm _ _)) hY hX hW hZ a1 a2
      (by omega) (by omega)
theorem k14G (a b c d : Fin n) (A B C D E F : List (Fin n))
    (nd : (a :: b :: c :: d :: (A ++ B ++ C ++ D ++ E ++ F)).Nodup)
    (hA : IsChain G.Adj (a :: A ++ [b])) (hB : IsChain G.Adj (a :: B ++ [c])) (hC : IsChain G.Adj (a :: C ++ [d]))
    (hD : IsChain G.Adj (b :: D ++ [c])) (hE' : IsChain G.Adj (b :: E ++ [d])) (hF : IsChain G.Adj (c :: F ++ [d])) :
    Goal G := by
  obtain ⟨φ, hφ, -, -⟩ := model G (m := 4) (p := 6)
    ![(A.length + 1) - 1, (B.length + 1) - 1, (C.length + 1) - 1, (D.length + 1) - 1, (E.length + 1) - 1,
      (F.length + 1) - 1]
    ![0, 0, 0, 1, 1, 2] ![1, 2, 3, 2, 3, 3] ![a, b, c, d] ![A, B, C, D, E, F] (fun i => by fin_cases i <;> rfl) _
    (by simp [List.ofFn_succ]) nd (fun i => by fin_cases i <;> assumption)
  obtain ⟨ψ, hψ⟩ := kern G hc hE _ _ _ rfl (by omega) (fun i h => by fin_cases i <;> simp at h)
    (fun i j _ _ h => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (simp at h; done)) φ hφ
  exact Or.inr ⟨_, _, _, Con.k14 (A.length + 1) (B.length + 1) (C.length + 1) (D.length + 1) (E.length + 1)
    (F.length + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ψ rfl, hψ⟩
omit hc hE in
theorem thetaR (a b : Fin n) (X Y Z : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [b])) (hY : IsChain G.Adj (a :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b]))
    (p1 : X ≠ [] ∨ Y ≠ []) (p2 : X ≠ [] ∨ Z ≠ []) (p3 : Y ≠ [] ∨ Z ≠ []) :
    Rank2 G (a :: b :: (X ++ Y ++ Z)).toFinset := by
  simp only [← length_pos_iff] at p1 p2 p3
  have key : ∀ X Y Z : List (Fin n), (a :: b :: (X ++ Y ++ Z)).Nodup → IsChain G.Adj (a :: X ++ [b]) →
      IsChain G.Adj (a :: Y ++ [b]) → IsChain G.Adj (a :: Z ++ [b]) → X.length ≤ Y.length → Y.length ≤ Z.length →
      0 < Y.length → Rank2 G (a :: b :: (X ++ Y ++ Z)).toFinset := by
    intro X Y Z nd hX hY hZ l1 l2 l3
    obtain ⟨φ, hφ, him, hcard⟩ := model G (m := 2) (p := 3) ![(X.length + 1) - 1, (Y.length + 1) - 1,
      (Z.length + 1) - 1] (fun _ => 0) (fun _ => 1) ![a, b] ![X, Y, Z] (fun i => by fin_cases i <;> rfl) _
      (by simp [List.ofFn_succ]) nd (fun i => by fin_cases i <;> assumption)
    have hm : (a :: b :: (X ++ Y ++ Z)).toFinset.card + 1 ≤
        (theta (X.length + 1) (Y.length + 1) (Z.length + 1)).edgeSet.ncard := by
      refine le_trans (le_of_eq ?_) (model_edges _ _ _ (fun i h => absurd h (by simp)) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (simp [-List.length_eq_zero_iff] at hi hj; omega)))
      rw [hcard]
      simp [Fin.sum_univ_three]
      omega
    refine ⟨lower G _ φ hφ _ hm _ him, fun h => ?_⟩
    obtain ⟨ψ, hψ⟩ := tight G _ φ hφ _ hm _ him h
    have := Bic.Core.coreTheta Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc Bic.BicVal.valTheta (Fin n) G (X.length + 1) (Y.length + 1)
      (Z.length + 1) (by omega) (by omega) (by omega) (by omega) ψ
    rw [hψ] at this
    exact Or.inr ⟨_, _, _, this, ψ, hψ⟩
  have perm : ∀ X' Y' Z' : List (Fin n), (∀ v, count v X' + count v Y' + count v Z' = count v X + count v Y + count v Z) →
      (a :: b :: (X' ++ Y' ++ Z')).Perm (a :: b :: (X ++ Y ++ Z)) := by
    intro X' Y' Z' h
    refine perm_iff_count.2 fun v => ?_
    have := h v
    simp only [count_cons, count_append]
    omega
  have k2 : ∀ X' Y' Z' : List (Fin n), (∀ v, count v X' + count v Y' + count v Z' = count v X + count v Y + count v Z) →
      IsChain G.Adj (a :: X' ++ [b]) → IsChain G.Adj (a :: Y' ++ [b]) → IsChain G.Adj (a :: Z' ++ [b]) →
      X'.length ≤ Y'.length → Y'.length ≤ Z'.length → 0 < Y'.length → Rank2 G (a :: b :: (X ++ Y ++ Z)).toFinset := by
    intro X' Y' Z' h cx cy cz l1 l2 l3
    have hp := perm X' Y' Z' h
    rw [← toFinset_eq_of_perm _ _ hp]
    exact key X' Y' Z' (hp.nodup_iff.2 nd) cx cy cz l1 l2 l3
  rcases le_total X.length Y.length with a1 | a1 <;> rcases le_total Y.length Z.length with a2 | a2 <;>
    rcases le_total X.length Z.length with a3 | a3
  all_goals first
    | exact k2 X Y Z (fun _ => rfl) hX hY hZ (by omega) (by omega) (by omega)
    | exact k2 X Z Y (fun _ => by omega) hX hZ hY (by omega) (by omega) (by omega)
    | exact k2 Y X Z (fun _ => by omega) hY hX hZ (by omega) (by omega) (by omega)
    | exact k2 Y Z X (fun _ => by omega) hY hZ hX (by omega) (by omega) (by omega)
    | exact k2 Z X Y (fun _ => by omega) hZ hX hY (by omega) (by omega) (by omega)
    | exact k2 Z Y X (fun _ => by omega) hZ hY hX (by omega) (by omega) (by omega)
omit hc hE in
theorem fig8R (w : Fin n) (X Y : List (Fin n)) (nd : (w :: (X ++ Y)).Nodup) (hX : IsChain G.Adj (w :: X ++ [w]))
    (hY : IsChain G.Adj (w :: Y ++ [w])) (p1 : 2 ≤ X.length) (p2 : 2 ≤ Y.length) :
    Rank2 G (w :: (X ++ Y)).toFinset := by
  obtain ⟨φ, hφ, him, hcard⟩ := model G (m := 1) (p := 2) ![(X.length + 1) - 1, (Y.length + 1) - 1]
    (fun _ => 0) (fun _ => 0) ![w] ![X, Y] (fun i => by fin_cases i <;> rfl) _
    (by simp [List.ofFn_succ]) nd (fun i => by fin_cases i <;> assumption)
  have hm : (w :: (X ++ Y)).toFinset.card + 1 ≤ (fig8 (X.length + 1) (Y.length + 1)).edgeSet.ncard := by
    refine le_trans (le_of_eq ?_) (model_edges _ _ _ (fun i _ => by fin_cases i <;> simp <;> omega) (fun i j hi _ _ => by
      fin_cases i <;> simp at hi <;> subst hi <;> simp at p1 p2))
    rw [hcard]
    simp [Fin.sum_univ_two]
    omega
  refine ⟨lower G _ φ hφ _ hm _ him, fun h => ?_⟩
  obtain ⟨ψ, hψ⟩ := tight G _ φ hφ _ hm _ him h
  have := (Bic.Core.coreTwo Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc Bic.BicVal.valTwo (Fin n) G (X.length + 1) (Y.length + 1)
    (by omega) (by omega)).1 ψ
  rw [hψ] at this
  exact Or.inl ⟨_, _, this, Or.inl ⟨ψ, hψ⟩⟩
omit hc hE in
theorem dumbR (a b : Fin n) (X Y Z : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z)).Nodup)
    (hX : IsChain G.Adj (a :: X ++ [a])) (hY : IsChain G.Adj (b :: Y ++ [b])) (hZ : IsChain G.Adj (a :: Z ++ [b]))
    (p1 : 2 ≤ X.length) (p2 : 2 ≤ Y.length) : Rank2 G (a :: b :: (X ++ Y ++ Z)).toFinset := by
  obtain ⟨φ, hφ, him, hcard⟩ := model G (m := 2) (p := 3) ![(X.length + 1) - 1, (Y.length + 1) - 1,
    (Z.length + 1) - 1] ![0, 1, 0] ![0, 1, 1] ![a, b] ![X, Y, Z] (fun i => by fin_cases i <;> rfl) _
    (by simp [List.ofFn_succ]) nd (fun i => by fin_cases i <;> assumption)
  have hm : (a :: b :: (X ++ Y ++ Z)).toFinset.card + 1 ≤
      (dumb (X.length + 1) (Y.length + 1) (Z.length + 1)).edgeSet.ncard := by
    refine le_trans (le_of_eq ?_) (model_edges _ _ _ (fun i h => by
      fin_cases i <;> simp at h ⊢ <;> omega) (fun i j hi hj _ => by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (simp at hi hj; subst_vars; simp at p1 p2)
        | (simp [-List.length_eq_zero_iff] at hi hj; omega)))
    rw [hcard]
    simp [Fin.sum_univ_three]
    omega
  refine ⟨lower G _ φ hφ _ hm _ him, fun h => ?_⟩
  obtain ⟨ψ, hψ⟩ := tight G _ φ hφ _ hm _ him h
  have := (Bic.Core.coreTwo Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc Bic.BicVal.valTwo (Fin n) G (X.length + 1) (Y.length + 1)
    (by omega) (by omega)).2 (Z.length + 1) (by omega) ψ
  rw [hψ] at this
  exact Or.inl ⟨_, _, this, Or.inr ⟨Z.length + 1, by omega, ψ, hψ⟩⟩
end
end Tri.Struct

end

section

namespace Tri.Struct
open Bic Bic.Grow Finset List
section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (hc : G.Connected) (hE : (eT G univ).card = n + 2)
include hc hE
variable (H : SimpleGraph (Fin n)) (hH : H ≤ G)
include hH
omit hc hE [DecidableRel G.Adj] in
theorem up {L : List (Fin n)} (h : IsChain H.Adj L) : IsChain G.Adj L := h.imp fun _ _ e => hH e
theorem thAB (a b : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [b])) (hY : IsChain H.Adj (a :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p1 : X ≠ [] ∨ Y ≠ []) (p2 : X ≠ [] ∨ Z ≠ []) (p3 : Y ≠ [] ∨ Z ≠ []) (he : Ear G H a b E) : Goal G := by
  refine th4G G hc hE a b [X, Y, Z, E] rfl (by simpa using nd) ?_ ?_
  · intro L hL
    simp only [List.mem_cons, not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    exacts [up G H hH hX, up G H hH hY, up G H hH hZ, he.1]
  · simp only [List.pairwise_cons, List.mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff,
      implies_true, Pairwise.nil, and_true]
    exact ⟨⟨p1, p2, he.ne G hX⟩, ⟨p3, he.ne G hY⟩, he.ne G hZ⟩
theorem thA (a b y : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [b])) (hY : IsChain H.Adj (a :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p1 : X ≠ [] ∨ Y ≠ []) (hy : y ∈ Z) (he : Ear G H a y E) : Goal G := by
  obtain ⟨Z1, Z2, rfl⟩ := mem_iff_append.1 hy
  obtain ⟨c1, c2⟩ := chain_cut H hZ
  refine k9G G hc hE a b y X Y Z1 E Z2.reverse (ndc nd fun v => ?_) (up G H hH hX) (up G H hH hY) (up G H hH c1) he.1
    (chain_rev G (up G H hH c2)) p1 (he.ne G c1)
  simp only [count_cons, count_append, count_reverse]
  omega
theorem thZZ (a b x y : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [b])) (hY : IsChain H.Adj (a :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p1 : X ≠ [] ∨ Y ≠ []) (hx : x ∈ Z) (hy : y ∈ Z) (hxy : x ≠ y) (he : Ear G H x y E) : Goal G := by
  have key : ∀ x y : Fin n, ∀ E Z1 Z2 Z3 : List (Fin n), Z = Z1 ++ x :: (Z2 ++ y :: Z3) →
      (a :: b :: (X ++ Y ++ Z ++ E)).Nodup → Ear G H x y E → Goal G := by
    intro x y E Z1 Z2 Z3 e nd he
    subst e
    obtain ⟨c1, c⟩ := chain_cut H hZ
    obtain ⟨c2, c3⟩ := chain_cut H c
    refine k13G G hc hE a b x y X Y Z2 E Z1 Z3.reverse (ndc nd fun v => ?_) (up G H hH hX) (up G H hH hY)
      (up G H hH c2) he.1 (up G H hH c1) (chain_rev G (up G H hH c3)) p1 (he.ne G c2)
    simp only [count_cons, count_append, count_reverse]
    omega
  obtain ⟨Z1, R, rfl⟩ := mem_iff_append.1 hx
  rcases mem_append.1 hy with h | h
  · obtain ⟨A, B, rfl⟩ := mem_iff_append.1 h
    refine key y x E.reverse A B R (by simp) (ndc nd fun v => ?_) (he.symm G)
    simp only [count_cons, count_append, count_reverse]
    omega
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm hxy
    obtain ⟨A, B, rfl⟩ := mem_iff_append.1 h
    exact key x y E Z1 A B rfl nd he
theorem thXY (a b x y : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [b])) (hY : IsChain H.Adj (a :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (hx : x ∈ X) (hy : y ∈ Y) (he : Ear G H x y E) : Goal G := by
  obtain ⟨X1, X2, rfl⟩ := mem_iff_append.1 hx
  obtain ⟨Y1, Y2, rfl⟩ := mem_iff_append.1 hy
  obtain ⟨c1, c2⟩ := chain_cut H hX
  obtain ⟨d1, d2⟩ := chain_cut H hY
  refine k14G G hc hE a b x y Z X1 Y1 X2.reverse Y2.reverse E (ndc nd fun v => ?_) (up G H hH hZ) (up G H hH c1)
    (up G H hH d1) (chain_rev G (up G H hH c2)) (chain_rev G (up G H hH d2)) he.1
  simp only [count_cons, count_append, count_reverse]
  omega
theorem thetaEar (a b x y : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [b])) (hY : IsChain H.Adj (a :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p1 : X ≠ [] ∨ Y ≠ []) (p2 : X ≠ [] ∨ Z ≠ []) (p3 : Y ≠ [] ∨ Z ≠ [])
    (hx : x ∈ a :: b :: (X ++ Y ++ Z)) (hy : y ∈ a :: b :: (X ++ Y ++ Z)) (hxy : x ≠ y) (he : Ear G H x y E) :
    Goal G := by
  have perm : ∀ X' Y' Z' E' : List (Fin n), (∀ v, count v X' + count v Y' + count v Z' + count v E' =
      count v X + count v Y + count v Z + count v E) → (a :: b :: (X' ++ Y' ++ Z' ++ E')).Nodup := by
    intro X' Y' Z' E' h
    refine ndc nd fun v => ?_
    have := h v
    simp only [count_cons, count_append]
    omega
  have rperm : ∀ E' : List (Fin n), (∀ v, count v E' = count v E) →
      (b :: a :: (X.reverse ++ Y.reverse ++ Z.reverse ++ E')).Nodup := by
    intro E' h
    refine ndc nd fun v => ?_
    have := h v
    simp only [count_cons, count_append, count_reverse]
    omega
  have rX := chain_rev H hX
  have rY := chain_rev H hY
  have rZ := chain_rev H hZ
  have q1 : X.reverse ≠ [] ∨ Y.reverse ≠ [] := by simpa using p1
  have q2 : X.reverse ≠ [] ∨ Z.reverse ≠ [] := by simpa using p2
  have q3 : Y.reverse ≠ [] ∨ Z.reverse ≠ [] := by simpa using p3
  have atA : ∀ y E', y ∈ X ∨ y ∈ Y ∨ y ∈ Z → (∀ v, count v E' = count v E) → Ear G H a y E' → Goal G := by
    intro y E' hy hE' he'
    rcases hy with h | h | h
    · exact thA G hc hE H hH a b y Y Z X E' (perm _ _ _ _ fun v => by have := hE' v; omega) hY hZ hX p3 h he'
    · exact thA G hc hE H hH a b y X Z Y E' (perm _ _ _ _ fun v => by have := hE' v; omega) hX hZ hY p2 h he'
    · exact thA G hc hE H hH a b y X Y Z E' (perm _ _ _ _ fun v => by have := hE' v; omega) hX hY hZ p1 h he'
  have atB : ∀ y E', y ∈ X ∨ y ∈ Y ∨ y ∈ Z → (∀ v, count v E' = count v E) → Ear G H b y E' → Goal G := by
    intro y E' hy hE' he'
    have nd' := rperm E' hE'
    have perm' : ∀ A B C : List (Fin n), (∀ v, count v A + count v B + count v C =
        count v X.reverse + count v Y.reverse + count v Z.reverse) → (b :: a :: (A ++ B ++ C ++ E')).Nodup := by
      intro A B C h
      refine ndc nd' fun v => ?_
      have := h v
      simp only [count_cons, count_append]
      omega
    rcases hy with h | h | h
    · exact thA G hc hE H hH b a y _ _ _ E' (perm' Y.reverse Z.reverse X.reverse fun v => by omega) rY rZ rX q3
        (mem_reverse.2 h) he'
    · exact thA G hc hE H hH b a y _ _ _ E' (perm' X.reverse Z.reverse Y.reverse fun v => by omega) rX rZ rY q2
        (mem_reverse.2 h) he'
    · exact thA G hc hE H hH b a y _ _ _ E' nd' rX rY rZ q1 (mem_reverse.2 h) he'
  have int : ∀ x y : Fin n, ∀ E' : List (Fin n), (∀ v, count v E' = count v E) → x ∈ X ∨ x ∈ Y ∨ x ∈ Z →
      y ∈ X ∨ y ∈ Y ∨ y ∈ Z → x ≠ y → Ear G H x y E' → Goal G := by
    intro x y E' hE' hx hy hxy he'
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    · exact thZZ G hc hE H hH a b x y Y Z X E' (perm _ _ _ _ fun v => by have := hE' v; omega) hY hZ hX p3 hx hy hxy he'
    · exact thXY G hc hE H hH a b x y X Y Z E' (perm _ _ _ _ fun v => by have := hE' v; omega) hX hY hZ hx hy he'
    · exact thXY G hc hE H hH a b x y X Z Y E' (perm _ _ _ _ fun v => by have := hE' v; omega) hX hZ hY hx hy he'
    · exact thXY G hc hE H hH a b x y Y X Z E' (perm _ _ _ _ fun v => by have := hE' v; omega) hY hX hZ hx hy he'
    · exact thZZ G hc hE H hH a b x y X Z Y E' (perm _ _ _ _ fun v => by have := hE' v; omega) hX hZ hY p2 hx hy hxy he'
    · exact thXY G hc hE H hH a b x y Y Z X E' (perm _ _ _ _ fun v => by have := hE' v; omega) hY hZ hX hx hy he'
    · exact thXY G hc hE H hH a b x y Z X Y E' (perm _ _ _ _ fun v => by have := hE' v; omega) hZ hX hY hx hy he'
    · exact thXY G hc hE H hH a b x y Z Y X E' (perm _ _ _ _ fun v => by have := hE' v; omega) hZ hY hX hx hy he'
    · exact thZZ G hc hE H hH a b x y X Y Z E' (perm _ _ _ _ fun v => by have := hE' v; omega) hX hY hZ p1 hx hy hxy he'
  simp only [List.mem_cons, mem_append, or_assoc] at hx hy
  have same : ∀ v, count v E = count v E := fun _ => rfl
  have srev : ∀ v, count v E.reverse = count v E := fun _ => count_reverse
  rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
  · exact absurd rfl hxy
  · exact thAB G hc hE H hH _ _ X Y Z E nd hX hY hZ p1 p2 p3 he
  · exact atA y E hy same he
  · exact thAB G hc hE H hH _ _ X Y Z E.reverse (perm _ _ _ _ fun v => by rw [srev]) hX hY hZ p1 p2 p3 (he.symm G)
  · exact absurd rfl hxy
  · exact atB y E hy same he
  · exact atA x _ hx srev (he.symm G)
  · exact atB x _ hx srev (he.symm G)
  · exact int x y E same hx hy hxy he
theorem figAA (w x y : Fin n) (X Y E : List (Fin n)) (nd : (w :: (X ++ Y ++ E)).Nodup)
    (hX : IsChain H.Adj (w :: X ++ [w])) (hY : IsChain H.Adj (w :: Y ++ [w])) (p1 : 2 ≤ X.length) (p2 : 2 ≤ Y.length)
    (hx : x ∈ w :: X) (hy : y ∈ w :: X) (hxy : x ≠ y) (he : Ear G H x y E) : Goal G := by
  have ndX : (w :: X).Nodup := ndc nd fun v => by simp only [count_cons, count_append]; omega
  obtain ⟨P, Q, cP, cQ, hp, hne⟩ := arcs H w x y X ndX p1 hX hx hy hxy
  have hpc : ∀ v, count v (x :: y :: (P ++ Q)) = count v (w :: X) := fun v => hp.count_eq v
  have nd' : (x :: y :: (P ++ Q ++ E)).Nodup := by
    refine ndc nd fun v => ?_
    have := hpc v
    simp only [count_cons, count_append] at this ⊢
    omega
  have hR := thetaR G x y P Q E nd' (up G H hH cP) (up G H hH cQ) he.1 hne (he.ne G cP) (he.ne G cQ)
  have mw : w ∈ (x :: y :: (P ++ Q ++ E)).toFinset := by
    have : w ∈ x :: y :: (P ++ Q) := hp.mem_iff.2 mem_cons_self
    simp only [mem_toFinset, List.mem_cons, mem_append] at this ⊢
    tauto
  refine finish G hc hE _ hR w Y [] w mw (ndc nd fun v => by simp only [count_cons, count_append, count_nil]; omega)
    ?_ (by simp) (by simp) (up G H hH hY) p2
  intro v hv hm
  rw [append_nil] at hv
  have h1 := nodup_iff_count_le_one.1 nd v
  have h2 := count_pos_iff.2 hv
  have h3 := count_pos_iff.2 (mem_toFinset.1 hm)
  have h4 := hpc v
  simp only [count_cons, count_append] at h1 h3 h4
  omega
theorem figEar (w x y : Fin n) (X Y E : List (Fin n)) (nd : (w :: (X ++ Y ++ E)).Nodup)
    (hX : IsChain H.Adj (w :: X ++ [w])) (hY : IsChain H.Adj (w :: Y ++ [w])) (p1 : 2 ≤ X.length) (p2 : 2 ≤ Y.length)
    (hx : x ∈ w :: (X ++ Y)) (hy : y ∈ w :: (X ++ Y)) (hxy : x ≠ y) (he : Ear G H x y E) : Goal G := by
  have nd' : (w :: (Y ++ X ++ E)).Nodup := ndc nd fun v => by simp only [count_cons, count_append]; omega
  have mixed : ∀ x y : Fin n, ∀ E' : List (Fin n), (∀ v, count v E' = count v E) → x ∈ X → y ∈ Y → Ear G H x y E' →
      Goal G := by
    intro x y E' hE' hxm hym he'
    obtain ⟨X1, X2, rfl⟩ := mem_iff_append.1 hxm
    obtain ⟨Y1, Y2, rfl⟩ := mem_iff_append.1 hym
    obtain ⟨c1, c2⟩ := chain_cut H hX
    obtain ⟨d1, d2⟩ := chain_cut H hY
    refine k9G G hc hE w x y X1 X2.reverse Y1 Y2.reverse E' (ndc nd fun v => ?_) (up G H hH c1)
      (chain_rev G (up G H hH c2)) (up G H hH d1) (chain_rev G (up G H hH d2)) he'.1 ?_ ?_
    · have := hE' v
      simp only [count_cons, count_append, count_reverse]
      omega
    · rw [ne_eq, ne_eq, reverse_eq_nil_iff]
      by_contra h
      rw [not_or, not_not, not_not] at h
      rw [h.1, h.2] at p1
      simp at p1
    · rw [ne_eq, ne_eq, reverse_eq_nil_iff]
      by_contra h
      rw [not_or, not_not, not_not] at h
      rw [h.1, h.2] at p2
      simp at p2
  have split : ∀ z : Fin n, z ∈ w :: (X ++ Y) → z ∈ w :: X ∨ z ∈ Y := by
    intro z hz
    simp only [List.mem_cons, mem_append] at hz ⊢
    tauto
  rcases split x hx with hx' | hx' <;> rcases split y hy with hy' | hy'
  · exact figAA G hc hE H hH w x y X Y E nd hX hY p1 p2 hx' hy' hxy he
  · rcases List.mem_cons.1 hx' with rfl | hx''
    · exact figAA G hc hE H hH x x y Y X E nd' hY hX p2 p1 mem_cons_self (mem_cons_of_mem _ hy') hxy he
    · exact mixed x y E (fun _ => rfl) hx'' hy' he
  · rcases List.mem_cons.1 hy' with rfl | hy''
    · exact figAA G hc hE H hH y x y Y X E nd' hY hX p2 p1 (mem_cons_of_mem _ hx') mem_cons_self hxy he
    · exact mixed y x E.reverse (fun _ => count_reverse) hy'' hx' (he.symm G)
  · exact figAA G hc hE H hH w x y Y X E nd' hY hX p2 p1 (mem_cons_of_mem _ hx') (mem_cons_of_mem _ hy') hxy he
theorem endB (S : Finset (Fin n)) (hS : Rank2 G S) (a b y : Fin n) (Y Z Z1 Z2 : List (Fin n))
    (e : Z ++ [b] = Z1 ++ y :: Z2) (hY : IsChain H.Adj (b :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p2 : 2 ≤ Y.length) (nd : (Y ++ Z2.reverse).Nodup) (hd : ∀ v ∈ Y ++ Z2.reverse, v ∉ S) (hy : y ∈ S) : Goal G := by
  have h1 : IsChain H.Adj (a :: Z1 ++ y :: Z2) := by
    have e' : a :: Z ++ [b] = a :: Z1 ++ y :: Z2 := by rw [cons_append, e, cons_append]
    rwa [e'] at hZ
  have h2 : IsChain H.Adj (y :: Z2) := (isChain_split.1 h1).2
  have h3 : IsChain G.Adj (Z2.reverse ++ [y]) := by
    have : IsChain G.Adj (y :: Z2).reverse := by
      rw [isChain_reverse]
      exact IsChain.imp (fun _ _ h => (hH h).symm) h2
    simpa using this
  have h4 : (Z2.reverse ++ [y]).head? = some b := by
    have h5 := congrArg getLast? e
    rw [getLast?_concat] at h5
    have h6 : Z2.reverse ++ [y] = (y :: Z2).reverse := by simp
    rw [h6, head?_reverse, h5, getLast?_append_of_ne_nil _ (cons_ne_nil _ _)]
  exact finish G hc hE S hS b Y Z2.reverse y hy nd hd h4 h3 (up G H hH hY) p2
theorem dbAA (a b x y : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [a])) (hY : IsChain H.Adj (b :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p1 : 2 ≤ X.length) (p2 : 2 ≤ Y.length) (hx : x ∈ a :: X) (hy : y ∈ a :: X) (hxy : x ≠ y) (he : Ear G H x y E) :
    Goal G := by
  have ndX : (a :: X).Nodup := ndc nd fun v => by simp only [count_cons, count_append]; omega
  obtain ⟨P, Q, cP, cQ, hp, hne⟩ := arcs H a x y X ndX p1 hX hx hy hxy
  have hpc : ∀ v, count v (x :: y :: (P ++ Q)) = count v (a :: X) := fun v => hp.count_eq v
  have nd' : (x :: y :: (P ++ Q ++ E)).Nodup := by
    refine ndc nd fun v => ?_
    have := hpc v
    simp only [count_cons, count_append] at this ⊢
    omega
  have hR := thetaR G x y P Q E nd' (up G H hH cP) (up G H hH cQ) he.1 hne (he.ne G cP) (he.ne G cQ)
  have ma : a ∈ (x :: y :: (P ++ Q ++ E)).toFinset := by
    have : a ∈ x :: y :: (P ++ Q) := hp.mem_iff.2 mem_cons_self
    simp only [mem_toFinset, List.mem_cons, mem_append] at this ⊢
    tauto
  have hQ : IsChain G.Adj (b :: Z.reverse ++ [a]) := chain_rev G (up G H hH hZ)
  refine finish G hc hE _ hR b Y (b :: Z.reverse) a ma (ndc nd fun v => by
    simp only [count_cons, count_append, count_reverse]; omega) ?_ (by simp) hQ (up G H hH hY) p2
  intro v hv hm
  have h1 := nodup_iff_count_le_one.1 nd v
  have h2 := count_pos_iff.2 hv
  have h3 := count_pos_iff.2 (mem_toFinset.1 hm)
  have h4 := hpc v
  simp only [count_cons, count_append, count_reverse] at h1 h2 h3 h4
  omega
theorem dbAZ (a b x y : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [a])) (hY : IsChain H.Adj (b :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p1 : 2 ≤ X.length) (p2 : 2 ≤ Y.length) (hx : x ∈ a :: X) (hy : y ∈ Z ++ [b]) (he : Ear G H x y E) : Goal G := by
  obtain ⟨Z1, Z2, e⟩ := mem_iff_append.1 hy
  have ec : ∀ v, count v Z + count v [b] = count v Z1 + count v (y :: Z2) := fun v => by
    rw [← count_append, ← count_append, e]
  have c1 : IsChain H.Adj (a :: Z1 ++ [y]) := by
    have e' : a :: Z ++ [b] = a :: Z1 ++ y :: Z2 := by rw [cons_append, e, cons_append]
    rw [e'] at hZ
    exact (isChain_split.1 hZ).1
  have ndE : (Y ++ Z2.reverse).Nodup := ndc nd fun v => by
    have := ec v
    simp only [count_cons, count_append, count_reverse, count_nil] at this ⊢
    omega
  have disj : ∀ S : List (Fin n), (∀ v, count v S + count v Y + count v Z2 ≤
      count v (a :: b :: (X ++ Y ++ Z ++ E))) → ∀ v ∈ Y ++ Z2.reverse, v ∉ S.toFinset := by
    intro S hS v hv hm
    have h1 := nodup_iff_count_le_one.1 nd v
    have h2 := count_pos_iff.2 hv
    have h3 := count_pos_iff.2 (mem_toFinset.1 hm)
    have h4 := hS v
    simp only [count_append, count_reverse] at h2 h4
    omega
  by_cases hxa : x = a
  · subst hxa
    have cl : IsChain G.Adj (x :: (Z1 ++ y :: E.reverse) ++ [x]) :=
      chain_cat G (up G H hH c1) (chain_rev G he.1)
    have ndS : (x :: (X ++ (Z1 ++ y :: E.reverse))).Nodup := ndc nd fun v => by
      have := ec v
      simp only [count_cons, count_append, count_reverse, count_nil] at this ⊢
      omega
    have hR := fig8R G x X (Z1 ++ y :: E.reverse) ndS (up G H hH hX) cl p1 (by
      rcases he.ne G c1 with h | h <;> have := length_pos_iff.2 h <;>
        simp only [length_append, length_cons, length_reverse] <;> omega)
    refine endB G hc hE H hH _ hR x b y Y Z Z1 Z2 e hY hZ p2 ndE (disj _ fun v => ?_) (by simp)
    have := ec v
    simp only [count_cons, count_append, count_reverse, count_nil] at this ⊢
    omega
  · have ndX : (a :: X).Nodup := ndc nd fun v => by simp only [count_cons, count_append]; omega
    obtain ⟨P, Q, cP, cQ, hp, hne⟩ := arcs H a x a X ndX p1 hX hx mem_cons_self hxa
    have hpc : ∀ v, count v (x :: a :: (P ++ Q)) = count v (a :: X) := fun v => hp.count_eq v
    have c3 : IsChain G.Adj (x :: (E ++ y :: Z1.reverse) ++ [a]) :=
      chain_cat G he.1 (chain_rev G (up G H hH c1))
    have ndS : (x :: a :: (P ++ Q ++ (E ++ y :: Z1.reverse))).Nodup := ndc nd fun v => by
      have := ec v
      have := hpc v
      simp only [count_cons, count_append, count_reverse, count_nil] at *
      omega
    have hR := thetaR G x a P Q (E ++ y :: Z1.reverse) ndS (up G H hH cP) (up G H hH cQ) c3 hne
      (Or.inr (by simp)) (Or.inr (by simp))
    refine endB G hc hE H hH _ hR a b y Y Z Z1 Z2 e hY hZ p2 ndE (disj _ fun v => ?_) (by simp)
    have := ec v
    have := hpc v
    simp only [count_cons, count_append, count_reverse, count_nil] at *
    omega
theorem dbZZ (a b x y : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [a])) (hY : IsChain H.Adj (b :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p1 : 2 ≤ X.length) (p2 : 2 ≤ Y.length) (hx : x ∈ Z) (hy : y ∈ Z) (hxy : x ≠ y) (he : Ear G H x y E) : Goal G := by
  have key : ∀ x y : Fin n, ∀ E Z1 Z2 Z3 : List (Fin n), Z = Z1 ++ x :: (Z2 ++ y :: Z3) →
      (a :: b :: (X ++ Y ++ Z ++ E)).Nodup → Ear G H x y E → Goal G := by
    intro x y E Z1 Z2 Z3 e nd he
    have hZ' := hZ
    rw [e] at hZ'
    obtain ⟨c1, c⟩ := chain_cut H hZ'
    obtain ⟨c2, -⟩ := chain_cut H c
    have ec : ∀ v, count v Z = count v (Z1 ++ x :: (Z2 ++ y :: Z3)) := fun v => by rw [e]
    have cl : IsChain G.Adj (x :: (Z2 ++ y :: E.reverse) ++ [x]) := chain_cat G (up G H hH c2) (chain_rev G he.1)
    have ndS : (a :: x :: (X ++ (Z2 ++ y :: E.reverse) ++ Z1)).Nodup := ndc nd fun v => by
      have := ec v
      simp only [count_cons, count_append, count_reverse, count_nil] at this ⊢
      omega
    have hR := dumbR G a x X (Z2 ++ y :: E.reverse) Z1 ndS (up G H hH hX) cl (up G H hH c1) p1 (by
      rcases he.ne G c2 with h | h <;> have := length_pos_iff.2 h <;>
        simp only [length_append, length_cons, length_reverse] <;> omega)
    refine endB G hc hE H hH _ hR a b y Y Z (Z1 ++ x :: Z2) (Z3 ++ [b]) (by rw [e]; simp) hY hZ p2
      (ndc nd fun v => ?_) (fun v hv hm => ?_) (by simp)
    · have := ec v
      simp only [count_cons, count_append, count_reverse, count_nil] at this ⊢
      omega
    · have h1 := nodup_iff_count_le_one.1 nd v
      have h2 := count_pos_iff.2 hv
      have h3 := count_pos_iff.2 (mem_toFinset.1 hm)
      have := ec v
      simp only [count_cons, count_append, count_reverse, count_nil] at *
      omega
  obtain ⟨Z1, R, e⟩ := mem_iff_append.1 hx
  rw [e] at hy
  rcases mem_append.1 hy with h | h
  · obtain ⟨A, B, rfl⟩ := mem_iff_append.1 h
    refine key y x E.reverse A B R (by rw [e]; simp) (ndc nd fun v => ?_) (he.symm G)
    simp only [count_cons, count_append, count_reverse]
    omega
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm hxy
    obtain ⟨A, B, rfl⟩ := mem_iff_append.1 h
    exact key x y E Z1 A B e nd he
theorem dumbEar (a b x y : Fin n) (X Y Z E : List (Fin n)) (nd : (a :: b :: (X ++ Y ++ Z ++ E)).Nodup)
    (hX : IsChain H.Adj (a :: X ++ [a])) (hY : IsChain H.Adj (b :: Y ++ [b])) (hZ : IsChain H.Adj (a :: Z ++ [b]))
    (p1 : 2 ≤ X.length) (p2 : 2 ≤ Y.length) (hx : x ∈ a :: b :: (X ++ Y ++ Z)) (hy : y ∈ a :: b :: (X ++ Y ++ Z))
    (hxy : x ≠ y) (he : Ear G H x y E) : Goal G := by
  have rZ := chain_rev H hZ
  have rnd : ∀ E' : List (Fin n), (∀ v, count v E' = count v E) → (b :: a :: (Y ++ X ++ Z.reverse ++ E')).Nodup := by
    intro E' h
    refine ndc nd fun v => ?_
    have := h v
    simp only [count_cons, count_append, count_reverse]
    omega
  have snd : ∀ E' : List (Fin n), (∀ v, count v E' = count v E) → (a :: b :: (X ++ Y ++ Z ++ E')).Nodup := by
    intro E' h
    refine ndc nd fun v => ?_
    have := h v
    simp only [count_cons, count_append]
    omega
  have AZ : ∀ x y : Fin n, ∀ E' : List (Fin n), (∀ v, count v E' = count v E) → x ∈ a :: X → y ∈ Z ++ [b] →
      Ear G H x y E' → Goal G := fun x y E' h hx hy he' =>
    dbAZ G hc hE H hH a b x y X Y Z E' (snd E' h) hX hY hZ p1 p2 hx hy he'
  have BZ : ∀ x y : Fin n, ∀ E' : List (Fin n), (∀ v, count v E' = count v E) → x ∈ b :: Y → y ∈ Z ++ [a] →
      Ear G H x y E' → Goal G := fun x y E' h hx hy he' =>
    dbAZ G hc hE H hH b a x y Y X Z.reverse E' (rnd E' h) hY hX rZ p2 p1 hx
      (by simpa only [mem_append, mem_reverse] using hy) he'
  have AB : ∀ x y : Fin n, ∀ E' : List (Fin n), (∀ v, count v E' = count v E) → x ∈ a :: X → y ∈ b :: Y →
      Ear G H x y E' → Goal G := by
    intro x y E' h hx hy he'
    rcases List.mem_cons.1 hy with hyb | hy'
    · exact AZ x y E' h hx (mem_append_right _ (List.mem_singleton.2 hyb)) he'
    rcases List.mem_cons.1 hx with hxa | hx'
    · refine BZ y x E'.reverse (fun v => by rw [count_reverse]; exact h v) hy
        (mem_append_right _ (List.mem_singleton.2 hxa)) (he'.symm G)
    obtain ⟨X1, X2, rfl⟩ := mem_iff_append.1 hx'
    obtain ⟨Y1, Y2, rfl⟩ := mem_iff_append.1 hy'
    obtain ⟨c1, c2⟩ := chain_cut H hX
    obtain ⟨d1, d2⟩ := chain_cut H hY
    refine k13G G hc hE a x b y X1 X2.reverse Y1 Y2.reverse Z E' (ndc nd fun v => ?_) (up G H hH c1)
      (chain_rev G (up G H hH c2)) (up G H hH d1) (chain_rev G (up G H hH d2)) (up G H hH hZ) he'.1 ?_ ?_
    · have := h v
      simp only [count_cons, count_append, count_reverse]
      omega
    · rw [ne_eq, ne_eq, reverse_eq_nil_iff]
      by_contra h
      rw [not_or, not_not, not_not] at h
      rw [h.1, h.2] at p1
      simp at p1
    · rw [ne_eq, ne_eq, reverse_eq_nil_iff]
      by_contra h
      rw [not_or, not_not, not_not] at h
      rw [h.1, h.2] at p2
      simp at p2
  have split : ∀ z : Fin n, z ∈ a :: b :: (X ++ Y ++ Z) → z ∈ a :: X ∨ z ∈ b :: Y ∨ z ∈ Z := by
    intro z hz
    simp only [List.mem_cons, mem_append] at hz ⊢
    tauto
  have same : ∀ v, count v E = count v E := fun _ => rfl
  have srev : ∀ v, count v E.reverse = count v E := fun _ => count_reverse
  rcases split x hx with hx' | hx' | hx' <;> rcases split y hy with hy' | hy' | hy'
  · exact dbAA G hc hE H hH a b x y X Y Z E nd hX hY hZ p1 p2 hx' hy' hxy he
  · exact AB x y E same hx' hy' he
  · exact AZ x y E same hx' (mem_append_left _ hy') he
  · exact AB y x _ srev hy' hx' (he.symm G)
  · exact dbAA G hc hE H hH b a x y Y X Z.reverse E (rnd E same) hY hX rZ p2 p1 hx' hy' hxy he
  · exact BZ x y E same hx' (mem_append_left _ hy') he
  · exact AZ y x _ srev hy' (mem_append_left _ hx') (he.symm G)
  · exact BZ y x _ srev hy' (mem_append_left _ hx') (he.symm G)
  · exact dbZZ G hc hE H hH a b x y X Y Z E nd hX hY hZ p1 p2 hx' hy' hxy he
omit hE hc [DecidableRel G.Adj] hH in
theorem toSet (hHc : H.Connected) (S : List (Fin n)) (k : Fin n) (hk : k ∈ S) (v : Fin n) :
    ∃ P x, x ∈ S ∧ IsChain H.Adj (P ++ [x]) ∧ (P ++ [x]).head? = some v ∧ (P ++ [x]).Nodup ∧ ∀ p ∈ P, p ∉ S := by
  obtain ⟨p, hp⟩ := (hHc.preconnected v k).exists_isPath
  obtain ⟨A, x, C, e, xS, hA⟩ := Bic.Hom.firstSplit (· ∈ S) p.support ⟨k, p.end_mem_support, hk⟩
  have pre : (A ++ [x]) <+: p.support := ⟨C, by rw [e]; simp⟩
  have hch := p.isChain_adj_support
  have hnd := hp.support_nodup
  have hhead : p.support.head? = some v := by
    rw [head?_eq_some_head p.support_ne_nil, p.head_support]
  refine ⟨A, x, xS, ?_, ?_, hnd.sublist pre.sublist, hA⟩
  · obtain ⟨r, hr⟩ := pre
    rw [← hr] at hch
    exact hch.left_of_append
  · rw [e] at hhead
    cases A <;> simpa using hhead
theorem ears (hHc : H.Connected) (v w : Fin n) (hvw : G.Adj v w) (hne : ¬ H.Adj v w) (S : List (Fin n))
    (k : Fin n) (hk : k ∈ S) (hS : Rank2 G S.toFinset)
    (hear : ∀ x y E, x ∈ S → y ∈ S → x ≠ y → E.Nodup → (∀ e ∈ E, e ∉ S) → Ear G H x y E → Goal G) : Goal G := by
  obtain ⟨P, x, xS, cP, hP, ndP, dP⟩ := toSet H hHc S k hk v
  obtain ⟨Q, y, yS, cQ, hQ, ndQ, dQ⟩ := toSet H hHc S k hk w
  have headP : ∀ (A : List (Fin n)) (z : Fin n) (B C : List (Fin n)) (u : Fin n), A ++ z :: B = C → C.head? = some u →
      (z :: A.reverse).getLast? = some u := by
    intro A z B C u e h
    subst e
    have e' : z :: A.reverse = (A ++ [z]).reverse := by simp
    rw [e', getLast?_reverse]
    cases A <;> simpa using h
  by_cases hcom : ∃ z ∈ P ++ [x], z ∈ Q ++ [y]
  · obtain ⟨A, z, B, e1, zQ, hA⟩ := Bic.Hom.firstSplit (· ∈ Q ++ [y]) (P ++ [x]) hcom
    obtain ⟨A', B', e2⟩ := mem_iff_append.1 zQ
    have hcut : ∀ (L R M : List (Fin n)) (u : Fin n), L ++ [u] = M ++ z :: R → ∃ R0, z :: R = R0 ++ [u] ∧ L = M ++ R0 := by
      intro L R M u e
      rcases eq_nil_or_concat R with rfl | ⟨R', r, rfl⟩
      · obtain ⟨h1, h2⟩ := append_inj' e rfl
        exact ⟨[], by simp [(cons.inj h2).1], by simp [h1]⟩
      · have e' : L ++ [u] = (M ++ z :: R') ++ [r] := by rw [e]; simp
        obtain ⟨h1, h2⟩ := append_inj' e' rfl
        refine ⟨z :: R', ?_, h1⟩
        rw [(cons.inj h2).1]
        simp
    obtain ⟨AP, hzB, eP⟩ := hcut P B A x e1
    obtain ⟨R, hzR, eQ⟩ := hcut Q B' A' y e2
    have AsubP : ∀ a ∈ A, a ∈ P := fun a ha => eP ▸ mem_append_left _ ha
    have A'subQ : ∀ a ∈ A', a ∈ Q := fun a ha => eQ ▸ mem_append_left _ ha
    have RsubQ : ∀ a ∈ R, a ∈ Q := fun a ha => eQ ▸ mem_append_right _ ha
    have ndA : A.Nodup := ndP.sublist (e1 ▸ sublist_append_left _ _)
    have cAz : IsChain H.Adj (A ++ [z]) := by
      rw [e1] at cP
      exact (isChain_split.1 cP).1
    have cA'z : IsChain H.Adj (A' ++ [z]) := by
      rw [e2] at cQ
      exact (isChain_split.1 cQ).1
    have czB : IsChain H.Adj (R ++ [y]) := by
      rw [e2] at cQ
      rw [← hzR]
      exact (isChain_split.1 cQ).2
    have ndA'R : (A' ++ R).Nodup := eQ ▸ ndQ.sublist (sublist_append_left _ _)
    have hC : IsChain G.Adj (z :: (A.reverse ++ A') ++ [z]) := by
      have c1 : IsChain G.Adj (z :: A.reverse) := by
        have : IsChain G.Adj (A ++ [z]).reverse := by
          rw [isChain_reverse]
          exact IsChain.imp (fun _ _ h => (hH h).symm) cAz
        simpa using this
      have c2 : IsChain G.Adj (A' ++ [z]) := up G H hH cA'z
      have := c1.append c2 (by
        intro p hp q hq
        rw [headP A z B (P ++ [x]) v e1.symm hP, Option.mem_some_iff] at hp
        have hq' : (A' ++ [z]).head? = some w := by
          rw [e2] at hQ
          cases A' <;> simpa using hQ
        rw [hq', Option.mem_some_iff] at hq
        subst hp hq
        exact hvw)
      simpa using this
    have hT : 2 ≤ (A.reverse ++ A').length := by
      rw [length_append, length_reverse]
      by_contra hlt
      have hv : ∀ q, (A ++ [z]).head? = some q → q = v := by
        intro q hq
        rw [e1] at hP
        cases A <;> simp at hq hP <;> rw [← hq, hP]
      have hw : ∀ q, (A' ++ [z]).head? = some q → q = w := by
        intro q hq
        rw [e2] at hQ
        cases A' <;> simp at hq hQ <;> rw [← hq, hQ]
      match A, A', hlt with
      | [], [], _ =>
        have h1 := hv z rfl
        have h2 := hw z rfl
        exact hvw.ne (h1.symm.trans h2)
      | [a], [], _ =>
        have h1 := hv a rfl
        have h2 := hw z rfl
        apply hne
        simp only [cons_append, nil_append, isChain_cons_cons] at cAz
        rw [← h1, ← h2]
        exact cAz.1
      | [], [a], _ =>
        have h1 := hv z rfl
        have h2 := hw a rfl
        apply hne
        simp only [cons_append, nil_append, isChain_cons_cons] at cA'z
        rw [← h1, ← h2]
        exact cA'z.1.symm
      | [a], b :: l, h => simp at h
      | a :: b :: l, _, h => simp at h; omega
      | [], a :: b :: l, h => simp at h
    have nd : (A.reverse ++ A' ++ R).Nodup := by
      rw [append_assoc]
      refine nodup_append.2 ⟨nodup_reverse.2 ndA, ndA'R, fun a ha b hb e => ?_⟩
      subst e
      refine hA a (mem_reverse.1 ha) (mem_append_left _ ?_)
      rcases mem_append.1 hb with h | h
      exacts [A'subQ a h, RsubQ a h]
    have hhead : (R ++ [y]).head? = some z := by rw [← hzR]; rfl
    refine finish G hc hE _ hS z (A.reverse ++ A') R y (mem_toFinset.2 yS) nd ?_ hhead (up G H hH czB) hC hT
    intro a ha hm
    rw [mem_toFinset] at hm
    rcases mem_append.1 ha with h | h
    · rcases mem_append.1 h with h | h
      exacts [dP a (AsubP a (mem_reverse.1 h)) hm, dQ a (A'subQ a h) hm]
    · exact dQ a (RsubQ a h) hm
  · have dis : ∀ a ∈ P ++ [x], a ∉ Q ++ [y] := fun a ha hb => hcom ⟨a, ha, hb⟩
    have hxy : x ≠ y := fun h => dis x (mem_append_right _ mem_cons_self) (h ▸ mem_append_right _ mem_cons_self)
    refine hear x y (P.reverse ++ Q) xS yS hxy ?_ ?_ ⟨?_, ?_⟩
    · refine nodup_append.2 ⟨nodup_reverse.2 (ndP.sublist (sublist_append_left _ _)),
        ndQ.sublist (sublist_append_left _ _), fun a ha b hb e => ?_⟩
      subst e
      exact dis a (mem_append_left _ (mem_reverse.1 ha)) (mem_append_left _ hb)
    · intro a ha
      rcases mem_append.1 ha with h | h
      exacts [dP a (mem_reverse.1 h), dQ a h]
    · have c1 : IsChain G.Adj (x :: P.reverse) := by
        have : IsChain G.Adj (P ++ [x]).reverse := by
          rw [isChain_reverse]
          exact IsChain.imp (fun _ _ h => (hH h).symm) cP
        simpa using this
      have c2 : IsChain G.Adj (Q ++ [y]) := up G H hH cQ
      have := c1.append c2 (by
        intro p hp q hq
        rw [headP P x [] (P ++ [x]) v rfl hP, Option.mem_some_iff] at hp
        rw [hQ, Option.mem_some_iff] at hq
        subst hp hq
        exact hvw)
      simpa using this
    · intro h
      obtain ⟨h1, h2⟩ := append_eq_nil_iff.1 h
      rw [reverse_eq_nil_iff] at h1
      subst h1 h2
      simp at hP hQ
      rw [hP, hQ]
      exact hne
end
theorem chainL {B ι : Type} {n : ℕ} {k : ι → ℕ} {s t : ι → B} (H : SimpleGraph (Fin n)) (φ : Chain k s t →g H)
    (h1 : ∀ i, s i = t i → 2 ≤ k i) (i : ι) :
    IsChain H.Adj (φ (.inl (s i)) :: List.ofFn (fun j : Fin (k i) => φ (.inr ⟨i, j⟩)) ++ [φ (.inl (t i))]) := by
  have key : ∀ m (hm : m < (φ (.inl (s i)) :: List.ofFn (fun j : Fin (k i) => φ (.inr ⟨i, j⟩)) ++ [φ (.inl (t i))]).length),
      (φ (.inl (s i)) :: List.ofFn (fun j : Fin (k i) => φ (.inr ⟨i, j⟩)) ++ [φ (.inl (t i))])[m] = φ (pv k s t i m) := by
    intro m hm
    simp at hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [pv_zero]
      rfl
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp only [cons_append, getElem_cons_succ]
    by_cases hj : j < k i
    · rw [getElem_append_left (by simpa using hj), List.getElem_ofFn, pv_mid k s t i j hj]
    · rw [getElem_append_right (by simp; omega), pv_end k s t i (j + 1) (by omega)]
      simp
  rw [isChain_iff_getElem]
  intro m hm
  rw [key m (by omega), key (m + 1) hm]
  simp at hm
  exact φ.map_adj (ed_adj k s t h1 i m (by omega))
theorem srcNodup (m p : ℕ) (k : Fin p → ℕ) :
    (List.ofFn (fun b : Fin m => (Sum.inl b : Fin m ⊕ Σ i, Fin (k i))) ++
      (List.ofFn fun i => List.ofFn fun j : Fin (k i) => (Sum.inr ⟨i, j⟩ : Fin m ⊕ Σ i, Fin (k i))).flatten).Nodup := by
  refine nodup_append.2 ⟨nodup_ofFn.2 Sum.inl_injective, nodup_flatten.2 ⟨fun L hL => ?_, ?_⟩, fun a ha b hb e => ?_⟩
  · obtain ⟨i, rfl⟩ := mem_ofFn.1 hL
    exact nodup_ofFn.2 fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2
  · rw [pairwise_ofFn]
    intro i j hij x hi hj
    obtain ⟨a, rfl⟩ := mem_ofFn.1 hi
    obtain ⟨b, h⟩ := mem_ofFn.1 hj
    exact hij.ne (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).1.symm
  · obtain ⟨c, rfl⟩ := mem_ofFn.1 ha
    obtain ⟨L, hL, hb⟩ := mem_flatten.1 hb
    obtain ⟨i, rfl⟩ := mem_ofFn.1 hL
    obtain ⟨j, rfl⟩ := mem_ofFn.1 hb
    cases e
theorem struct (n : ℕ) (G : SimpleGraph (Fin n)) (hc : G.Connected) (hE : G.edgeSet.ncard = n + 2) :
    Goal G := by
  classical
  have htot : (eT G univ).card = n + 2 := by
    have : eT G univ = G.edgeFinset := by
      rw [eT, sym2_univ]
      exact filter_true_of_mem (fun _ _ => mem_univ _)
    rw [this, ← hE, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  obtain ⟨v, c, hcy⟩ := Bic.Hom.hasCycle G hc (by omega)
  obtain ⟨w, R, -, he⟩ := Bic.Hom.cycList hcy
  have heG : s(v, w) ∈ G.edgeSet := c.edges_subset_edgeSet he
  have hbr : ¬ G.IsBridge s(v, w) := fun h => h.notMem_edges_of_isCycle hcy he
  have hHc := hc.connected_delete_edge_of_not_isBridge hbr
  set H := G.deleteEdges {s(v, w)} with hHdef
  have hH : H ≤ G := SimpleGraph.deleteEdges_le _
  have hHE : H.edgeSet.ncard = n + 1 := by
    rw [hHdef, SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem heG, hE]
    rfl
  have hvw : G.Adj v w := heG
  have hne : ¬ H.Adj v w := by simp [hHdef, SimpleGraph.deleteEdges_adj]
  rcases Bic.Hom.structHom n H hHc hHE with ⟨r, s, h3, hrs, φ, hφ⟩ | ⟨r, s, d, h3, hrs, hd, φ, hφ⟩ |
    ⟨a, b, c, h1, h2, h3, h4, φ, hφ⟩
  · have h1 : ∀ i : Fin 2, (fun _ => (0 : Fin 1)) i = (fun _ => (0 : Fin 1)) i → 2 ≤ (![r - 1, s - 1] : Fin 2 → ℕ) i := by
      intro i _
      fin_cases i <;> simp <;> omega
    have cX := chainL H φ h1 0
    have cY := chainL H φ h1 1
    set X := List.ofFn fun j => φ (.inr ⟨0, j⟩) with hXdef
    set Y := List.ofFn fun j => φ (.inr ⟨1, j⟩) with hYdef
    set z := φ (.inl 0) with hz
    have lX : 2 ≤ X.length := by rw [hXdef, length_ofFn]; simp; omega
    have lY : 2 ≤ Y.length := by rw [hYdef, length_ofFn]; simp; omega
    have nd : (z :: (X ++ Y)).Nodup := by
      have := (srcNodup 1 2 ![r - 1, s - 1]).map hφ
      have e : z :: (X ++ Y) = (List.ofFn (fun β : Fin 1 => (Sum.inl β : Fin 1 ⊕ Σ i, Fin ((![r - 1, s - 1] : Fin 2 → ℕ) i))) ++
          (List.ofFn fun i => List.ofFn fun j : Fin ((![r - 1, s - 1] : Fin 2 → ℕ) i) => (Sum.inr ⟨i, j⟩ : Fin 1 ⊕ Σ i, Fin ((![r - 1, s - 1] : Fin 2 → ℕ) i))).flatten).map φ := by
        simp [hXdef, hYdef, hz, List.ofFn_succ, map_ofFn, Function.comp_def]
        try rfl
      rw [e]
      exact this
    refine ears G hc htot H hH hHc v w hvw hne (z :: (X ++ Y)) z mem_cons_self
      (fig8R G z X Y nd (up G H hH cX) (up G H hH cY) lX lY) fun x y E hx hy hxy ndE dE hear => ?_
    have nd' : (z :: (X ++ Y ++ E)).Nodup := by
      rw [← cons_append]
      exact nodup_append.2 ⟨nd, ndE, fun a ha b hb e => dE b hb (e ▸ ha)⟩
    exact figEar G hc htot H hH z x y X Y E nd' cX cY lX lY hx hy hxy hear
  · have h1 : ∀ i : Fin 3, (![0, 1, 0] : Fin 3 → Fin 2) i = (![0, 1, 1] : Fin 3 → Fin 2) i →
        2 ≤ (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) i := by
      intro i hi
      fin_cases i <;> simp at hi ⊢ <;> omega
    have cX := chainL H φ h1 0
    have cY := chainL H φ h1 1
    have cZ := chainL H φ h1 2
    set X := List.ofFn fun j => φ (.inr ⟨0, j⟩) with hXdef
    set Y := List.ofFn fun j => φ (.inr ⟨1, j⟩) with hYdef
    set Z := List.ofFn fun j => φ (.inr ⟨2, j⟩) with hZdef
    set p := φ (.inl 0) with hp
    set q := φ (.inl 1) with hq
    have lX : 2 ≤ X.length := by rw [hXdef, length_ofFn]; simp; omega
    have lY : 2 ≤ Y.length := by rw [hYdef, length_ofFn]; simp; omega
    have nd : (p :: q :: (X ++ Y ++ Z)).Nodup := by
      have := (srcNodup 2 3 ![r - 1, s - 1, d - 1]).map hφ
      have e : p :: q :: (X ++ Y ++ Z) = (List.ofFn (fun β : Fin 2 => (Sum.inl β : Fin 2 ⊕ Σ i, Fin ((![r - 1, s - 1, d - 1] : Fin 3 → ℕ) i))) ++
          (List.ofFn fun i => List.ofFn fun j : Fin ((![r - 1, s - 1, d - 1] : Fin 3 → ℕ) i) => (Sum.inr ⟨i, j⟩ : Fin 2 ⊕ Σ i, Fin ((![r - 1, s - 1, d - 1] : Fin 3 → ℕ) i))).flatten).map φ := by
        simp [hXdef, hYdef, hZdef, hp, hq, List.ofFn_succ, map_ofFn, Function.comp_def]
        try rfl
      rw [e]
      exact this
    refine ears G hc htot H hH hHc v w hvw hne (p :: q :: (X ++ Y ++ Z)) p mem_cons_self
      (dumbR G p q X Y Z nd (up G H hH cX) (up G H hH cY) (up G H hH cZ) lX lY) fun x y E hx hy hxy ndE dE hear => ?_
    have nd' : (p :: q :: (X ++ Y ++ Z ++ E)).Nodup := by
      rw [← cons_append, ← cons_append]
      exact nodup_append.2 ⟨nd, ndE, fun a ha b hb e => dE b hb (e ▸ ha)⟩
    exact dumbEar G hc htot H hH p q x y X Y Z E nd' cX cY cZ lX lY hx hy hxy hear
  · have h1' : ∀ i : Fin 3, (fun _ => (0 : Fin 2)) i = (fun _ => (1 : Fin 2)) i →
        2 ≤ (![a - 1, b - 1, c - 1] : Fin 3 → ℕ) i := fun i hi => absurd hi (by simp)
    have cX := chainL H φ h1' 0
    have cY := chainL H φ h1' 1
    have cZ := chainL H φ h1' 2
    set X := List.ofFn fun j => φ (.inr ⟨0, j⟩) with hXdef
    set Y := List.ofFn fun j => φ (.inr ⟨1, j⟩) with hYdef
    set Z := List.ofFn fun j => φ (.inr ⟨2, j⟩) with hZdef
    set p := φ (.inl 0) with hp
    set q := φ (.inl 1) with hq
    have lY : Y ≠ [] := by
      rw [← length_pos_iff, hYdef, length_ofFn]
      simp
      omega
    have lZ : Z ≠ [] := by
      rw [← length_pos_iff, hZdef, length_ofFn]
      simp
      omega
    have nd : (p :: q :: (X ++ Y ++ Z)).Nodup := by
      have := (srcNodup 2 3 ![a - 1, b - 1, c - 1]).map hφ
      have e : p :: q :: (X ++ Y ++ Z) = (List.ofFn (fun β : Fin 2 => (Sum.inl β : Fin 2 ⊕ Σ i, Fin ((![a - 1, b - 1, c - 1] : Fin 3 → ℕ) i))) ++
          (List.ofFn fun i => List.ofFn fun j : Fin ((![a - 1, b - 1, c - 1] : Fin 3 → ℕ) i) => (Sum.inr ⟨i, j⟩ : Fin 2 ⊕ Σ i, Fin ((![a - 1, b - 1, c - 1] : Fin 3 → ℕ) i))).flatten).map φ := by
        simp [hXdef, hYdef, hZdef, hp, hq, List.ofFn_succ, map_ofFn, Function.comp_def]
        try rfl
      rw [e]
      exact this
    refine ears G hc htot H hH hHc v w hvw hne (p :: q :: (X ++ Y ++ Z)) p mem_cons_self
      (thetaR G p q X Y Z nd (up G H hH cX) (up G H hH cY) (up G H hH cZ) (Or.inr lY) (Or.inr lZ) (Or.inl lY))
      fun x y E hx hy hxy ndE dE hear => ?_
    have nd' : (p :: q :: (X ++ Y ++ Z ++ E)).Nodup := by
      rw [← cons_append, ← cons_append]
      exact nodup_append.2 ⟨nd, ndE, fun a ha b hb e => dE b hb (e ▸ ha)⟩
    exact thetaEar G hc htot H hH p q x y X Y Z E nd' cX cY cZ (Or.inr lY) (Or.inr lZ) (Or.inl lY) hx hy hxy hear
end Tri.Struct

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
theorem emb_to {U V : Type} [Fintype U] [DecidableEq V] {G : SimpleGraph V} {H H' : SimpleGraph U} (e : H = H')
    (φ : H' ↪g G) : ∃ ψ : H ↪g G, univ.image ψ = rng φ := by
  subst e
  exact ⟨φ, by ext a; simp [rng]⟩
theorem of_peel {V : Type} [DecidableEq V] {G : SimpleGraph V} {K T : Finset V} (h : Peel G K T) :
    ∀ Q : Finset V → Prop, Q K →
      (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T := by
  intro Q hK hs
  induction h with
  | base => exact hK
  | add w _ hw hu ih => exact hs _ w ih hw hu
end Tri.Glue

end

section

open Bic Finset Tri Tri.Glue
open scoped Classical
theorem OMA.solution : OMA.R_tricyclic_graph_maximal_energy_R1.H1 := by
  intro n hn G hc hE Ch Pl E
  have hCh : ∀ v m k s t, Ch v m k s t = Chain k s t := fun v m k s t => chain_eq v m k s t
  rcases Tri.Struct.struct n G hc hE with
    ⟨C, R, K0, u, t, hEnd, ⟨ψ, hψ⟩, hP, ⟨r, s, hK, hKe⟩ | ⟨a, b, c, hK, φ, hφ⟩⟩ | ⟨K, cyc, dis, hK, hP⟩
  · have h3t : 3 ≤ t := hEnd.1.1
    have hE0 : E K0 t := by
      obtain ⟨ψ', h⟩ := emb_to (hCh _ _ _ _ _) ψ
      obtain ⟨-, hCR, hedge, hPK⟩ := hEnd
      rw [hψ] at h
      subst h
      exact ⟨ψ', u, R, hCR, hedge, of_peel hPK, of_peel hP⟩
    have h3r : 3 ≤ r := hK.1
    have h3s : 3 ≤ s := hK.2.1
    rcases hKe with ⟨φ, hφ⟩ | ⟨d, hd, φ, hφ⟩
    · obtain ⟨φ', h⟩ := emb_to (hCh _ _ _ _ _) φ
      rw [hφ] at h
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, s, t, φ', h3r, h3s, h3t, hE0⟩)))))
    · obtain ⟨φ', h⟩ := emb_to (hCh _ _ _ _ _) φ
      rw [hφ] at h
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, s, d, t, φ', h3r, h3s, hd, h3t, hE0⟩)))))
  · have h3t : 3 ≤ t := hEnd.1.1
    have hE0 : E K0 t := by
      obtain ⟨ψ', h⟩ := emb_to (hCh _ _ _ _ _) ψ
      obtain ⟨-, hCR, hedge, hPK⟩ := hEnd
      rw [hψ] at h
      subst h
      exact ⟨ψ', u, R, hCR, hedge, of_peel hPK, of_peel hP⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := hK
    obtain ⟨φ', h⟩ := emb_to (hCh _ _ _ _ _) φ
    rw [hφ] at h
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, t, φ', h1, h2, h3, h4, h3t, hE0⟩))))
  · cases hK with
    | th4 a b c d h1 h2 h3 h4 h5 φ hφ =>
      obtain ⟨φ', h⟩ := emb_to (hCh _ _ _ _ _) φ
      rw [hφ] at h
      subst h
      refine Or.inl ⟨![a - 1, b - 1, c - 1, d - 1], φ', ?_, ?_, ?_, ?_, of_peel hP⟩
      · show a - 1 ≤ b - 1
        omega
      · show b - 1 ≤ c - 1
        omega
      · show c - 1 ≤ d - 1
        omega
      · show 1 ≤ b - 1
        omega
    | k9 a b c d p h1 h2 h3 h4 h5 h6 h7 φ hφ =>
      obtain ⟨φ', h⟩ := emb_to (hCh _ _ _ _ _) φ
      rw [hφ] at h
      subst h
      refine Or.inr (Or.inl ⟨![a - 1, b - 1, c - 1, d - 1, p - 1], φ', ?_, ?_, ?_, ?_, of_peel hP⟩)
      · show a - 1 ≤ b - 1
        omega
      · show 1 ≤ b - 1
        omega
      · show c - 1 ≤ d - 1
        omega
      · show 1 ≤ d - 1
        omega
    | k13 a b c d p q h1 h2 h3 h4 h5 h6 h7 h8 φ hφ =>
      obtain ⟨φ', h⟩ := emb_to (hCh _ _ _ _ _) φ
      rw [hφ] at h
      subst h
      refine Or.inr (Or.inr (Or.inl ⟨![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1], φ', ?_, ?_, ?_, ?_, of_peel hP⟩))
      · show a - 1 ≤ b - 1
        omega
      · show 1 ≤ b - 1
        omega
      · show c - 1 ≤ d - 1
        omega
      · show 1 ≤ d - 1
        omega
    | k14 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 φ hφ =>
      obtain ⟨φ', h⟩ := emb_to (hCh _ _ _ _ _) φ
      rw [hφ] at h
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨![l0 - 1, l1 - 1, l2 - 1, l3 - 1, l4 - 1, l5 - 1], φ', of_peel hP⟩)))

end
