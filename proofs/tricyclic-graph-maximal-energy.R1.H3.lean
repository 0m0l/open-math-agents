import OMAReductions.R_tricyclic_graph_maximal_energy_R1
import Mathlib

/-!
Step H3 of the reduction R1 of `tricyclic-graph-maximal-energy`.

A theta graph with a cycle hung on it, and the value of det (x^2 + A^2) at P_n^{6,6,6}.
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
abbrev theta (a b c : ℕ) := Chain (B := Fin 2) (ι := Fin 3) ![a - 1, b - 1, c - 1] (fun _ => 0) (fun _ => 1)
abbrev rng {U V : Type} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} (φ : H ↪g G) : Finset V := univ.map φ.toEmbedding
noncomputable def om (r : ℕ) : ℂ := -(-Complex.I) ^ r
noncomputable def zc (x : ℝ) (r : ℕ) : ℂ := (S x r : ℂ) + 2 * om r
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
def IsCyc (C : Finset V) (l : ℕ) : Prop :=
  3 ≤ l ∧ C.card = l ∧ (∀ x : ℝ, 0 < x → W G C x = S x (l + 2) + zc x l) ∧ ∀ z ∈ C, Peel G ∅ (C.erase z)
noncomputable def thetaW (a b c : ℕ) (x : ℝ) : ℂ :=
  S x (a + b + c + 1) + S x (a + b) * S x (c + 1) + S x (a + b + c - 1) - S x (c - 1) * S x a * S x b
    + 2 * om (a + b) * S x (c + 1) + 2 * om (a + c) * S x (b + 1) + 2 * om (b + c) * S x (a + 1)
def IsTheta (K : Finset V) (a b c : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 2 ≤ b ∧ K.card + 1 = a + b + c ∧ (∀ x : ℝ, 0 < x → W G K x = thetaW a b c x) ∧
  ∀ z ∈ K, Peel G ∅ (K.erase z) ∨
    ∃ C l, (l = a + b ∨ l = a + c ∨ l = b + c) ∧ IsCyc G C l ∧ Peel G C (K.erase z)
end
def f2 (r : ℕ) : ℝ := if r % 4 = 2 then 2 else 0
def g2 (r : ℕ) : ℝ := if r % 2 = 1 then 2 else 0
def zp (x : ℝ) (r : ℕ) : ℝ := S x r + f2 r
def twA (r s n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + zp x r * S x (n + 2 - r) + zp x s * S x (n + 2 - s) + (zp x r * zp x s + g2 r * g2 s) * S x (n + 2 - r - s)
def F (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * (S x 6 + 2) * S x (n - 4) + (S x 6 + 2) ^ 2 * S x (n - 10)
def thA (a b c n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + S x (a + b) * S x (n + 2 - (a + b)) + S x n
    + f2 (a + b) * S x (n + 2 - (a + b)) + f2 (a + c) * S x (n + 2 - (a + c)) + f2 (b + c) * S x (n + 2 - (b + c))
def thB (a b c n : ℕ) (x : ℝ) : ℝ :=
  g2 (a + b) * S x (n + 2 - (a + b)) + g2 (a + c) * S x (n + 2 - (a + c)) + g2 (b + c) * S x (n + 2 - (b + c))
def fibc (x u v : ℝ) (j : ℕ) : ℝ := v * S x (j + 2) + u * S x (j + 1)
def exA : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, n, x => fibc x (x ^ 3 + 3 * x) (x ^ 4 + 5 * x ^ 2 + 2) (n - 4)
  | 1, 5, 5, n, x => fibc x (x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x)
      (x ^ 10 + 11 * x ^ 8 + 41 * x ^ 6 + 65 * x ^ 4 + 43 * x ^ 2 + 9) (n - 10)
  | 2, 2, 4, n, x => fibc x (x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4) (x ^ 7 + 8 * x ^ 5 + 15 * x ^ 3 + 8 * x) (n - 7)
  | 2, 4, 4, n, x => fibc x (x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4)
      (x ^ 9 + 10 * x ^ 7 + 32 * x ^ 5 + 40 * x ^ 3 + 16 * x) (n - 9)
  | 3, 3, 3, n, x => fibc x (x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x) (x ^ 8 + 9 * x ^ 6 + 24 * x ^ 4 + 25 * x ^ 2 + 9) (n - 8)
  | _, _, _, _, _ => 0
def exB : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, n, x => fibc x 2 (4 * x) (n - 4)
  | _, _, _, _, _ => 0
def Exc (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 1 ∧ b = 5 ∧ c = 5) ∨ (a = 2 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 4) ∨ (a = 3 ∧ b = 3 ∧ c = 3)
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
def PeelTrans : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (J K T : Finset V),
  Peel G J K → Peel G K T → Peel G J T
def PeelCore : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V),
  ∃ K ⊆ T, Peel G K T ∧ ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
def ValCyc : Prop := ∀ x : ℝ, 0 < x → (∀ l, 3 ≤ l → W (cyc1 l) univ x = S x (l + 2) + zc x l) ∧
  ∀ a b, 1 ≤ a → 1 ≤ b → 3 ≤ a + b → W (cyc2 a b) univ x = S x (a + b + 2) + zc x (a + b)
def ValTheta : Prop := ∀ x : ℝ, 0 < x → ∀ a b c, 1 ≤ a → 2 ≤ b → 2 ≤ c → W (theta a b c) univ x = thetaW a b c x
def CoreTheta : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (a b c : ℕ), 1 ≤ a → a ≤ b → b ≤ c → 2 ≤ b →
  ∀ φ : theta a b c ↪g G, IsTheta G (rng φ) a b c
def LTheta : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V) (a b c : ℕ), IsTheta G K a b c →
  Peel G K T → ∀ x : ℝ, 0 < x → |(W G T x).re| ≤ thA a b c T.card x ∧ |(W G T x).im| ≤ thB a b c T.card x
def LThetaX : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V) (a b c : ℕ), IsTheta G K a b c →
  Exc a b c → Peel G K T → ∀ x : ℝ, 0 < x → |(W G T x).re| ≤ exA a b c T.card x ∧ |(W G T x).im| ≤ exB a b c T.card x
def Beat (n : ℕ) (A B : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → A x ^ 2 + B x ^ 2 < F n x ^ 2) ∨
  ∃ k : Fin 4, ∀ x : ℝ, 0 < x → wd k x * (A x ^ 2 + B x ^ 2) ≤ wn k x * F n x ^ 2
end Bic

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
theorem fib_nn {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} {m : ℕ} (h : ∀ j, m ≤ j → x * f (j + 1) + f j ≤ f (j + 2))
    (h0 : 0 ≤ f m) (h1 : 0 ≤ f (m + 1)) : ∀ n, m ≤ n → 0 ≤ f n := by
  have key : ∀ j, 0 ≤ f (m + j) ∧ 0 ≤ f (m + j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, le_trans ?_ (h (m + j) (by omega))⟩
      have := ih.1; have := ih.2; positivity
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (key j).1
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
theorem isol (T : Finset V) (w : V) (x : ℝ) (hw : w ∉ T) (h : ∀ a ∈ T, ¬ G.Adj w a) :
    W G (insert w T) x = x * W G T x := by
  rw [Finset.insert_eq, disj G {w} T x (by simpa using hw) (by simpa using h)]
  congr 1
  rw [W_eq G {w} x (fun _ : Unit => w) (fun _ _ _ => rfl) (fun v => by simp [eq_comm])]
  simp [M_self]
theorem leaf (T : Finset V) (w z : V) (x : ℝ) (hw : w ∉ T) (hz : z ∈ T) (hwz : G.Adj w z)
    (huniq : ∀ a ∈ T, G.Adj w a → a = z) :
    W G (insert w T) x = x * W G T x + W G (T.erase z) x := by
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃ (T.erase z : Finset V)) :=
    ⟨_, ⟨(T.erase z).equivFin.symm⟩⟩
  let g : Fin m → V := fun i => (e i).1
  have hg : Function.Injective g := fun a b h => e.injective (Subtype.ext h)
  have hgT : ∀ i, g i ∈ T ∧ g i ≠ z := fun i =>
    ⟨Finset.mem_of_mem_erase (e i).2, Finset.ne_of_mem_erase (e i).2⟩
  have hgr : ∀ v, v ∈ T.erase z ↔ ∃ i, g i = v := by
    intro v
    constructor
    · intro hv
      exact ⟨e.symm ⟨v, hv⟩, by simp [g]⟩
    · rintro ⟨i, rfl⟩
      exact (e i).2
  let f1 : Fin (m + 1) → V := Fin.cons z g
  have hf1 : Function.Injective f1 := by
    refine Fin.cons_injective_iff.2 ⟨?_, hg⟩
    rintro ⟨i, hi⟩
    exact (hgT i).2 hi
  have hf1r : ∀ v, v ∈ T ↔ ∃ a, f1 a = v := by
    intro v
    rw [Fin.exists_fin_succ]
    simp only [f1, Fin.cons_zero, Fin.cons_succ]
    rw [← hgr, Finset.mem_erase]
    constructor
    · intro hv
      by_cases h : v = z
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hv⟩
    · rintro (rfl | h)
      · exact hz
      · exact h.2
  let f : Fin (m + 2) → V := Fin.cons w f1
  have hf : Function.Injective f := by
    refine Fin.cons_injective_iff.2 ⟨?_, hf1⟩
    rintro ⟨i, hi⟩
    exact hw ((hf1r w).2 ⟨i, hi⟩)
  have hfr : ∀ v, v ∈ insert w T ↔ ∃ a, f a = v := by
    intro v
    rw [Fin.exists_fin_succ, Finset.mem_insert, hf1r]
    simp only [f, Fin.cons_zero, Fin.cons_succ, eq_comm]
  have f0 : f 0 = w := rfl
  have fs : ∀ i, f i.succ = f1 i := fun i => rfl
  have f10 : f1 0 = z := rfl
  have f1s : ∀ i, f1 i.succ = g i := fun i => rfl
  rw [W_eq G _ x f hf hfr, W_eq G T x f1 hf1 hf1r, W_eq G _ x g hg hgr,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin m, M G x w (g i) = 0 := fun i =>
    M_zero G (fun h => hw (by rw [h]; exact (hgT i).1)) (fun h => (hgT i).2 (huniq _ (hgT i).1 h))
  have hsum : ∀ h : Fin m → ℂ,
      (∑ i : Fin m, (-1) ^ ((i.succ.succ : Fin (m + 2)) : ℕ) *
        (Matrix.of fun a b => M G x (f a) (f b)) 0 i.succ.succ * h i) = 0 := by
    intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Matrix.of_apply, f0, fs, f1s, hrest]
  rw [hsum, add_zero]
  have h00 : (Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ (Fin.succAbove 0)
      = Matrix.of fun a b => M G x (f1 a) (f1 b) := by
    ext a b
    simp [fs]
  have h01 : Matrix.det ((Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ
        (Fin.succAbove (Fin.succ 0)))
      = Complex.I * Matrix.det (Matrix.of fun a b => M G x (g a) (g b)) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hc : ∀ i : Fin m, M G x (g i) w = 0 := fun i =>
      M_zero G (fun h => hw (by rw [← h]; exact (hgT i).1))
        (fun h => (hgT i).2 (huniq _ (hgT i).1 h.symm))
    have e0 : (Fin.succ (0 : Fin (m + 1))).succAbove 0 = 0 :=
      Fin.succ_succAbove_zero 0
    rw [Finset.sum_eq_zero, add_zero]
    · have hsub : ((Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ
            (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ
          = Matrix.of fun a b => M G x (g a) (g b) := by
        ext a b
        simp [fs, f1s]
      rw [hsub]
      have f11 : f 1 = z := rfl
      simp [f0, f11, M_adj G hwz.symm]
    · intro i _
      simp [f0, fs, f1s, hc]
  rw [h00, h01]
  simp only [Matrix.of_apply, f0, fs, f10, M_self, M_adj G hwz, Fin.val_zero, Fin.val_succ]
  linear_combination
    (-(Matrix.det (Matrix.of fun a b => M G x (g a) (g b)))) * Complex.I_sq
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
theorem wLeaf : WLeaf := fun _ _ G T w z x hw hz hwz hu => leaf G T w z x hw hz hwz hu
theorem wIsol : WIsol := fun _ _ G T w x hw h => isol G T w x hw h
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
theorem peelSubI : PeelSub := fun _ _ G _ _ U h hU => peelSub G h U hU
theorem peelTransI : PeelTrans := fun _ _ G _ _ _ h1 h2 => peelTrans G h1 h2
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
end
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
def F (n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + 3 * (S x 6 + 2) * S x (n - 4) + 3 * (S x 6 + 2) ^ 2 * S x (n - 10) + (S x 6 + 2) ^ 3 * S x (n - 16)
    - S x 7 ^ 2 * (S x (n - 12) + (S x 6 + 2) * S x (n - 18))
def cA (A B : ℕ → ℝ → ℝ) (t n : ℕ) (x : ℝ) : ℝ := A n x + zp x t * A (n - t) x + g2 t * B (n - t) x
def cB (A B : ℕ → ℝ → ℝ) (t n : ℕ) (x : ℝ) : ℝ := B n x + zp x t * B (n - t) x + g2 t * A (n - t) x
def exU : ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, x => x ^ 3 + 3 * x
  | 1, 5, 5, x => x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x
  | 2, 2, 4, x => x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4
  | 2, 4, 4, x => x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4
  | 3, 3, 3, x => x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x
  | _, _, _, _ => 0
def eA (a b c n : ℕ) (x : ℝ) : ℝ := if n + 2 = a + b + c then exU a b c x else exA a b c n x
def eB (a b c n : ℕ) (x : ℝ) : ℝ := if n + 2 = a + b + c then g2 (a + b) else exB a b c n x
def h124 (n : ℕ) (x : ℝ) : ℝ := 2 * S x (n - 1)
noncomputable def u125A (n : ℕ) (x : ℝ) : ℝ := max (thA 1 2 5 n x + x * thA 1 2 5 (n - 3) x) (2 * thB 1 2 5 (n - 3) x)
def Beat (n : ℕ) (A B : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → A x ^ 2 + B x ^ 2 < F n x ^ 2) ∨
  ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
    ∀ x : ℝ, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * (A x ^ 2 + B x ^ 2) ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F n x ^ 2
def Rg (n : ℕ) : Prop := n = 20 ∨ 22 ≤ n
def WP : Prop := ∀ n, 19 ≤ n → ∀ x : ℝ, 0 < x → W (P n) univ x = (F n x : ℂ)
def LThC : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (C R K0 T : Finset V) (u : V) (a b c t : ℕ),
  EndCyc G C R K0 u t → IsTheta G K0 a b c → Peel G (C ∪ R) T → ∀ x : ℝ, 0 < x →
    (|(W G T x).re| ≤ cA (thA a b c) (thB a b c) t T.card x ∧ |(W G T x).im| ≤ cB (thA a b c) (thB a b c) t T.card x) ∧
    (Exc a b c → |(W G T x).re| ≤ cA (eA a b c) (eB a b c) t T.card x ∧ |(W G T x).im| ≤ cB (eA a b c) (eB a b c) t T.card x) ∧
    (a = 1 → b = 2 → c = 4 → |(W G T x).re| ≤ cA (thA 1 2 4) h124 t T.card x ∧ |(W G T x).im| ≤ cB (thA 1 2 4) h124 t T.card x) ∧
    (a = 1 → b = 2 → c = 5 → t = 3 → |(W G T x).re| ≤ u125A T.card x ∧ |(W G T x).im| ≤ cB (thA 1 2 5) (thB 1 2 5) 3 T.card x)
def NThC : Prop := ∀ n a b c t, Rg n → 3 ≤ t → 1 ≤ a → a ≤ b → b ≤ c → 2 ≤ b → a + b + c + t ≤ n + 2 → ¬ Exc a b c →
  ¬(a = 1 ∧ b = 2 ∧ c = 4) → ¬(a = 1 ∧ b = 2 ∧ c = 5 ∧ t = 3) → Beat n (cA (thA a b c) (thB a b c) t n) (cB (thA a b c) (thB a b c) t n)
def NThX : Prop := ∀ n a b c t, Rg n → 3 ≤ t → a + b + c + t ≤ n + 2 → Exc a b c →
  Beat n (cA (eA a b c) (eB a b c) t n) (cB (eA a b c) (eB a b c) t n)
def NThS : Prop := ∀ n t, Rg n → 3 ≤ t → (t + 7 ≤ n + 2 → Beat n (cA (thA 1 2 4) h124 t n) (cB (thA 1 2 4) h124 t n)) ∧
  Beat n (u125A n) (cB (thA 1 2 5) (thB 1 2 5) 3 n)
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
theorem peel_sub {V : Type} [DecidableEq V] {G : SimpleGraph V} {K T : Finset V} (h : Peel G K T) : K ⊆ T := by
  induction h with
  | base => exact Subset.rfl
  | add w _ _ _ ih => exact ih.trans (subset_insert _ _)
theorem card_end {n : ℕ} {G : SimpleGraph (Fin n)} {C R K0 : Finset (Fin n)} {u : Fin n} {t : ℕ}
    (hE : EndCyc G C R K0 u t) : 3 ≤ t ∧ K0.card + t ≤ n + 1 := by
  obtain ⟨⟨h3, hc, -, -⟩, hi, -, hp⟩ := hE
  have h1 := card_union_add_card_inter C R
  rw [hi, card_singleton, hc] at h1
  have h2 : (C ∪ R).card ≤ n := by simpa using card_le_univ (C ∪ R)
  have h3' := card_le_card (peel_sub hp)
  exact ⟨h3, by omega⟩
section
variable (A : All)
include A
end
end Tri

end

section

namespace Bic.BicLeaf
open Bic Finset
theorem xS {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 1 ≤ j) : x * S x j ≤ S x (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [S_rec]
  linarith [S_nn hx i]
theorem S_mul {x : ℝ} (hx : 0 < x) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : S x i * S x j ≤ S x (i + j - 2) := by
  have h1 : S x 1 = 0 := by simp [S]
  by_cases hi1 : i = 1
  · rw [hi1, h1, zero_mul]; exact S_nn hx _
  by_cases hj1 : j = 1
  · rw [hj1, h1, mul_zero]; exact S_nn hx _
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 2 := ⟨j - 2, by omega⟩
  rw [show p + 2 + (q + 2) - 2 = p + q + 2 by omega, S_add]
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  linarith
theorem S_even {x : ℝ} (hx : 0 < x) (k : ℕ) : 1 ≤ S x (2 * k) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, S_rec]
    have := mul_nonneg hx.le (S_nn hx (2 * k + 1))
    linarith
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
theorem Good.mul {x : ℝ} {c : ℕ} {A : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hA : Good x c A) : Good x c (fun n => a * A n) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [hA.1 n hn]; ring
  · simp only
    have := mul_le_mul_of_nonneg_left (hA.2 n hn) ha
    linarith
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
theorem core_abs (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (K : Finset V) (x : ℝ) (hx : 0 < x) (f : ℂ →ₗ[ℝ] ℝ)
    (A : ℕ → ℝ) (hA : Good x K.card A) (hK : |f (W G K x)| ≤ A K.card)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → |f (W G U x)| ≤ A U.card) :
    ∀ T, Peel G K T → |f (W G T x)| ≤ A T.card := by
  intro T hT
  rw [abs_le]
  have h1 := core hL hI hS K x hx f A hA (abs_le.1 hK).2 (fun z hz U hU => (abs_le.1 (hdel z hz U hU)).2) T hT
  have h2 := core hL hI hS K x hx (-f) A hA (by have := (abs_le.1 hK).1; simp only [LinearMap.neg_apply]; linarith)
    (fun z hz U hU => by have := (abs_le.1 (hdel z hz U hU)).1; simp only [LinearMap.neg_apply]; linarith) T hT
  simp only [LinearMap.neg_apply] at h2
  exact ⟨by linarith, h1⟩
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
theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := add_nonneg (S_nn hx r) (f2_nn r)
theorem zc_re (x : ℝ) (r : ℕ) : (zc x r).re = S x r + f2 r - h0 r := by
  simp [zc, Complex.mul_re, om_re]; ring
theorem zc_im (x : ℝ) (r : ℕ) : |(zc x r).im| = g2 r := by
  have e : (zc x r).im = 2 * (om r).im := by simp [zc, Complex.mul_im]
  rw [e, abs_mul, om_im, abs_two]; ring
theorem zc_abs {x : ℝ} (hx : 0 < x) (r : ℕ) : |(zc x r).re| ≤ zp x r := by
  rw [zc_re, abs_le]
  unfold zp
  have hS := S_nn hx r
  have hf := f2_nn r
  by_cases h : r % 4 = 0
  · have h1 := S_even hx (r / 2)
    rw [show 2 * (r / 2) = r by omega] at h1
    have e : h0 r = 2 := if_pos h
    have e' : f2 r = 0 := if_neg (by omega)
    rw [e, e']
    constructor <;> linarith
  · have e : h0 r = 0 := if_neg h
    rw [e]
    constructor <;> linarith
theorem cyc_low {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ S x (r + 2) + (zc x r).re := by
  rw [zc_re]
  have hS := S_nn hx r
  have hS2 := S_nn hx (r + 2)
  have hf := f2_nn r
  by_cases h : r % 4 = 0
  · have h1 := S_even hx (r / 2)
    have h2 := S_even hx (r / 2 + 1)
    rw [show 2 * (r / 2) = r by omega] at h1
    rw [show 2 * (r / 2 + 1) = r + 2 by omega] at h2
    have e : h0 r = 2 := if_pos h
    linarith
  · have e : h0 r = 0 := if_neg h
    rw [e]
    linarith
theorem good_twA {x : ℝ} (hx : 0 < x) {r s c : ℕ} (h : r + s ≤ c + 1) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    Good x c (fun n => twA r s n x) := by
  unfold twA
  simp only [Nat.sub_sub]
  exact (((good_S hx 2 0 (by omega)).add ((good_S hx 2 r (by omega)).mul (zp_nn hx r))).add
    ((good_S hx 2 s (by omega)).mul (zp_nn hx s))).add
    ((good_S hx 2 (r + s) (by omega)).mul (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s))
      (mul_nonneg (g2_nn r) (g2_nn s))))
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
theorem cycle (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x) (C : Finset V) (l : ℕ)
    (hC : IsCyc G C l) (U : Finset V) (h : Peel G C U) :
    0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) + zp x l * S x (U.card + 2 - l) ∧
      |(W G U x).im| ≤ g2 l * S x (U.card + 2 - l) := by
  obtain ⟨hl, hcard, hW, hdel⟩ := hC
  have hW' := hW x hx
  have F : ∀ z ∈ C, ∀ U, Peel G (C.erase z) U →
      0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) ∧ (W G U x).im = 0 :=
    fun z hz U hU => forest hL hI hS x hx U (hT V G _ _ _ (hdel z hz) hU)
  have e2 : S x (l + 2 - l) = 1 := by rw [show l + 2 - l = 2 by omega, S_two]
  have hre : (W G C x).re = S x (l + 2) + (zc x l).re := by rw [hW']; simp
  have him : (W G C x).im = (zc x l).im := by rw [hW']; simp
  have hg : Good x C.card (fun n => g2 l * S x (n + 2 - l)) := (good_S hx 2 l (by omega)).mul (g2_nn l)
  have a := core hL hI hS C x hx Complex.reLm (fun n => S x (n + 2 - 0) + zp x l * S x (n + 2 - l))
    ((good_S hx 2 0 (by omega)).add ((good_S hx 2 l (by omega)).mul (zp_nn hx l)))
    (by
      simp only [Complex.reLm_coe, Nat.sub_zero]
      rw [hre, hcard, e2, mul_one]
      have := (abs_le.1 (zc_abs hx l)).2
      linarith)
    (fun z hz U hU => by
      simp only [Complex.reLm_coe, Nat.sub_zero]
      have := (F z hz U hU).2.1
      have := mul_nonneg (zp_nn hx l) (S_nn hx (U.card + 2 - l))
      linarith) U h
  have b := core hL hI hS C x hx (-Complex.reLm) (fun _ => 0) (good_zero _ _)
    (by
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      rw [hre]
      have := cyc_low hx l
      linarith)
    (fun z hz U hU => by
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      linarith [(F z hz U hU).1]) U h
  have c := core_abs hL hI hS C x hx Complex.imLm _ hg
    (by
      simp only [Complex.imLm_coe]
      rw [him, hcard, e2, mul_one, zc_im])
    (fun z hz U hU => by
      simp only [Complex.imLm_coe]
      rw [(F z hz U hU).2.2, abs_zero]
      exact mul_nonneg (g2_nn l) (S_nn hx _)) U h
  simp only [LinearMap.neg_apply, Complex.reLm_coe, Complex.imLm_coe, Nat.sub_zero] at a b c
  exact ⟨by linarith, a, c⟩
theorem cycle_abs (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x) (C : Finset V) (l : ℕ)
    (hC : IsCyc G C l) (U : Finset V) (h : Peel G C U) :
    |(W G U x).re| ≤ S x (U.card + 2) + zp x l * S x (U.card + 2 - l) := by
  have := cycle hL hI hS hT x hx C l hC U h
  rw [abs_of_nonneg this.1]
  exact this.2.1
end
theorem s4 (x : ℝ) : S x 4 = x ^ 2 + 1 := by rw [S_rec x 2, S_three, S_two]; ring
theorem s5 (x : ℝ) : S x 5 = x ^ 3 + 2 * x := by rw [S_rec x 3, s4, S_three]; ring
theorem theta_re (a b c : ℕ) (x : ℝ) : (thetaW a b c x).re =
    S x (a + b + c + 1) + S x (a + b) * S x (c + 1) + S x (a + b + c - 1) - S x (c - 1) * S x a * S x b
    + (f2 (a + b) - h0 (a + b)) * S x (c + 1) + (f2 (a + c) - h0 (a + c)) * S x (b + 1)
    + (f2 (b + c) - h0 (b + c)) * S x (a + 1) := by
  simp [thetaW, Complex.mul_re, om_re]; ring
theorem theta_im (a b c : ℕ) (x : ℝ) : (thetaW a b c x).im =
    2 * (om (a + b)).im * S x (c + 1) + 2 * (om (a + c)).im * S x (b + 1) + 2 * (om (b + c)).im * S x (a + 1) := by
  simp [thetaW, Complex.mul_im, Complex.mul_re]
theorem two_om_le {x : ℝ} (hx : 0 < x) (l j : ℕ) : |2 * (om l).im * S x j| ≤ g2 l * S x j := by
  rw [abs_mul, abs_mul, abs_two, om_im, abs_of_nonneg (S_nn hx j)]
  exact le_of_eq (by ring)
theorem lTheta (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) : LTheta := by
  intro V _ G K T a b c hK hP x hx
  obtain ⟨ha, hab, hbc, hb, hcard, hW, hdel⟩ := hK
  have e1 : K.card + 2 = a + b + c + 1 := by omega
  have e2 : K.card + 2 - (a + b) = c + 1 := by omega
  have e3 : K.card + 2 - (a + c) = b + 1 := by omega
  have e4 : K.card + 2 - (b + c) = a + 1 := by omega
  have e5 : K.card = a + b + c - 1 := by omega
  have gA : Good x K.card (fun n => thA a b c n x) := by
    unfold thA
    exact (((((good_S hx 2 0 (by omega)).add ((good_S hx 2 (a + b) (by omega)).mul (S_nn hx _))).add
      (good_S hx 0 0 (by omega))).add ((good_S hx 2 (a + b) (by omega)).mul (f2_nn _))).add
      ((good_S hx 2 (a + c) (by omega)).mul (f2_nn _))).add ((good_S hx 2 (b + c) (by omega)).mul (f2_nn _))
  have gB : Good x K.card (fun n => thB a b c n x) := by
    unfold thB
    exact (((good_S hx 2 (a + b) (by omega)).mul (g2_nn _)).add ((good_S hx 2 (a + c) (by omega)).mul (g2_nn _))).add
      ((good_S hx 2 (b + c) (by omega)).mul (g2_nn _))
  have nA : ∀ n, S x (n + 2) ≤ thA a b c n x ∧ ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) → a + b + c ≤ n + 2 →
      S x (n + 2) + zp x l * S x (n + 2 - l) ≤ thA a b c n x := by
    intro n
    have p1 := mul_nonneg (S_nn hx (a + b)) (S_nn hx (n + 2 - (a + b)))
    have p2 := S_nn hx n
    have q1 := mul_nonneg (f2_nn (a + b)) (S_nn hx (n + 2 - (a + b)))
    have q2 := mul_nonneg (f2_nn (a + c)) (S_nn hx (n + 2 - (a + c)))
    have q3 := mul_nonneg (f2_nn (b + c)) (S_nn hx (n + 2 - (b + c)))
    unfold thA
    refine ⟨by linarith, fun l hl hn => ?_⟩
    have m := S_mul hx (show 1 ≤ l by omega) (show 1 ≤ n + 2 - l by omega)
    rw [show l + (n + 2 - l) - 2 = n by omega] at m
    unfold zp
    rcases hl with rfl | rfl | rfl <;> linarith
  have nB : ∀ n, 0 ≤ thB a b c n x ∧ ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) →
      g2 l * S x (n + 2 - l) ≤ thB a b c n x := by
    intro n
    have q1 := mul_nonneg (g2_nn (a + b)) (S_nn hx (n + 2 - (a + b)))
    have q2 := mul_nonneg (g2_nn (a + c)) (S_nn hx (n + 2 - (a + c)))
    have q3 := mul_nonneg (g2_nn (b + c)) (S_nn hx (n + 2 - (b + c)))
    unfold thB
    refine ⟨by linarith, fun l hl => ?_⟩
    rcases hl with rfl | rfl | rfl <;> linarith
  have base_re : |(W G K x).re| ≤ thA a b c K.card x := by
    rw [hW x hx, theta_re]
    unfold thA
    rw [e2, e3, e4, e1, ← e5]
    have prod0 : 0 ≤ S x (c - 1) * S x a * S x b := mul_nonneg (mul_nonneg (S_nn hx _) (S_nn hx _)) (S_nn hx _)
    have p1 := mul_nonneg (S_nn hx (a + b)) (S_nn hx (c + 1))
    have p2 := S_nn hx K.card
    have nN : S x K.card ≤ S x (a + b + c + 1) := by
      rw [← e1, S_rec]
      have := mul_nonneg hx.le (S_nn hx (K.card + 1))
      linarith
    have hh : ∀ l, h0 l = 0 ∨ (h0 l = 2 ∧ (l % 2 = 0 → 1 ≤ S x l) ∧ l % 2 = 0) := by
      intro l
      unfold h0
      split_ifs with h
      · refine Or.inr ⟨rfl, fun he => ?_, by omega⟩
        have := S_even hx (l / 2)
        rwa [show 2 * (l / 2) = l by omega] at this
      · exact Or.inl rfl
    have tm : ∀ l j, l + j = a + b + c + 1 → 1 ≤ l → 1 ≤ j → h0 l * S x j ≤ 2 * S x K.card := by
      intro l j hlj hl hj
      rcases hh l with h | ⟨h, hs, he⟩
      · rw [h, zero_mul]; linarith
      have m := S_mul hx hl hj
      rw [show l + j - 2 = K.card by omega] at m
      have := le_mul_of_one_le_left (S_nn hx j) (hs he)
      rw [h]; linarith
    have mid : h0 (a + c) * S x (b + 1) + S x (c - 1) * S x a * S x b ≤ 2 * S x K.card := by
      have split : S x K.card = S x (a + c) * S x (b + 1) + S x (a + c - 1) * S x b := by
        have := S_add x (a + c - 2) (b - 1)
        rwa [show a + c - 2 + (b - 1) + 2 = K.card by omega, show a + c - 2 + 2 = a + c by omega,
          show b - 1 + 2 = b + 1 by omega, show a + c - 2 + 1 = a + c - 1 by omega,
          show b - 1 + 1 = b by omega] at this
      have low : S x (c - 1) * S x a * S x b ≤ S x (a + c - 1) * S x b := by
        refine mul_le_mul_of_nonneg_right ?_ (S_nn hx b)
        by_cases hc2 : c = 2
        · rw [hc2, show S x (2 - 1) = 0 by simp [S], zero_mul]; exact S_nn hx _
        by_cases hc1 : c = 1
        · omega
        have := S_add x (c - 3) a
        rw [show c - 3 + a + 2 = a + c - 1 by omega, show c - 3 + 2 = c - 1 by omega,
          show c - 3 + 1 = c - 2 by omega] at this
        have m := mul_nonneg (S_nn hx (c - 2)) (S_nn hx (a + 1))
        have up : S x a ≤ S x (a + 2) := by
          rw [S_rec]
          have := mul_nonneg hx.le (S_nn hx (a + 1))
          linarith
        have := mul_le_mul_of_nonneg_left up (S_nn hx (c - 1))
        linarith
      have q := mul_nonneg (S_nn hx (a + c)) (S_nn hx (b + 1))
      have q' := mul_nonneg (S_nn hx (a + c - 1)) (S_nn hx b)
      rcases hh (a + c) with h | ⟨h, hs, he⟩
      · rw [h, zero_mul]; linarith
      have := le_mul_of_one_le_left (S_nn hx (b + 1)) (hs he)
      rw [h]; linarith
    have t1 : h0 (a + b) * S x (c + 1) ≤ 2 * (S x (a + b) * S x (c + 1)) := by
      rcases hh (a + b) with h | ⟨h, hs, he⟩
      · rw [h, zero_mul]; linarith
      have := le_mul_of_one_le_left (S_nn hx (c + 1)) (hs he)
      rw [h]; linarith
    have t3 := tm (b + c) (a + 1) (by omega) (by omega) (by omega)
    have q : ∀ l j, 0 ≤ f2 l * S x j ∧ 0 ≤ h0 l * S x j :=
      fun l j => ⟨mul_nonneg (f2_nn l) (S_nn hx j), mul_nonneg (h0_nn l) (S_nn hx j)⟩
    have q1 := q (a + b) (c + 1)
    have q2 := q (a + c) (b + 1)
    have q3 := q (b + c) (a + 1)
    rw [abs_le]
    simp only [sub_mul]
    constructor
    · linarith [q1.1, q2.1, q3.1]
    · linarith [q1.2, q2.2, q3.2]
  have base_im : |(W G K x).im| ≤ thB a b c K.card x := by
    rw [hW x hx, theta_im]
    unfold thB
    rw [e2, e3, e4]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (two_om_le hx _ _) (two_om_le hx _ _))) (two_om_le hx _ _))
  have del : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U →
      |(W G U x).re| ≤ thA a b c U.card x ∧ |(W G U x).im| ≤ thB a b c U.card x := by
    intro z hz U hU
    have hc : a + b + c ≤ U.card + 2 := by
      have := card_le_card (peel_sub hU)
      rw [card_erase_of_mem hz] at this
      omega
    rcases hdel z hz with h | ⟨C, l, hl, hC, h⟩
    · have F := forest hL hI hS x hx U (hT V G _ _ _ h hU)
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg F.1]; exact F.2.1.trans (nA _).1
      · rw [F.2.2, abs_zero]; exact (nB _).1
    · have h' := hT V G _ _ _ h hU
      exact ⟨(cycle_abs hL hI hS hT x hx C l hC U h').trans ((nA _).2 l hl hc),
        (cycle hL hI hS hT x hx C l hC U h').2.2.trans ((nB _).2 l hl)⟩
  exact ⟨core_abs hL hI hS K x hx Complex.reLm _ gA base_re (fun z hz U hU => (del z hz U hU).1) T hP,
    core_abs hL hI hS K x hx Complex.imLm _ gB base_im (fun z hz U hU => (del z hz U hU).2) T hP⟩
theorem s6 (x : ℝ) : S x 6 = x ^ 4 + 3 * x ^ 2 + 1 := by rw [S_rec x 4, s5, s4]; ring
theorem s7 (x : ℝ) : S x 7 = x ^ 5 + 4 * x ^ 3 + 3 * x := by rw [S_rec x 5, s6, s5]; ring
theorem s8 (x : ℝ) : S x 8 = x ^ 6 + 5 * x ^ 4 + 6 * x ^ 2 + 1 := by rw [S_rec x 6, s7, s6]; ring
theorem s9 (x : ℝ) : S x 9 = x ^ 7 + 6 * x ^ 5 + 10 * x ^ 3 + 4 * x := by rw [S_rec x 7, s8, s7]; ring
theorem s10 (x : ℝ) : S x 10 = x ^ 8 + 7 * x ^ 6 + 15 * x ^ 4 + 10 * x ^ 2 + 1 := by rw [S_rec x 8, s9, s8]; ring
theorem s11 (x : ℝ) : S x 11 = x ^ 9 + 8 * x ^ 7 + 21 * x ^ 5 + 20 * x ^ 3 + 5 * x := by rw [S_rec x 9, s10, s9]; ring
theorem s12 (x : ℝ) : S x 12 = x ^ 10 + 9 * x ^ 8 + 28 * x ^ 6 + 35 * x ^ 4 + 15 * x ^ 2 + 1 := by
  rw [S_rec x 10, s11, s10]; ring
def cmp (x u v : ℝ) (n0 n : ℕ) : ℝ := v * S x (n + 2 - n0) + u * S x (n + 1 - n0)
theorem good_cmp {x u v : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v) (n0 : ℕ) : Good x n0 (cmp x u v n0) :=
  ((good_S hx 2 n0 (by omega)).mul hv).add ((good_S hx 1 n0 (by omega)).mul hu)
theorem cmp_dom {x u v : ℝ} (hx : 0 < x) {n0 : ℕ} (h4 : 1 ≤ n0) (hu : 0 ≤ u) (hv : 0 ≤ v) (i k l : ℕ) (c : ℝ)
    (d : ℝ) (j : ℕ) (hj : j + 1 ≤ n0 + i) (hl : l + 1 ≤ n0 + k)
    (b0 : c * S x (n0 - 1 + i - j) + d * S x (n0 - 1 + k - l) ≤ u)
    (b1 : c * S x (n0 + i - j) + d * S x (n0 + k - l) ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∀ n, n0 ≤ n + 1 → c * S x (n + i - j) + d * S x (n + k - l) ≤ cmp x u v n0 n := by
  intro n hn
  have g := good_cmp hx hu hv n0
  have g' : Good x n0 (fun n => c * S x (n + i - j) + d * S x (n + k - l)) :=
    ((good_S hx i j hj).mul hc).add ((good_S hx k l hl).mul hd)
  have key := fib_nn hx (f := fun n => cmp x u v n0 n - (c * S x (n + i - j) + d * S x (n + k - l))) (m := n0 - 1)
    (fun m hm => by
      have a := g.1 m (by omega)
      have b := g'.1 m (by omega)
      simp only at b ⊢
      rw [a, b]
      linarith)
    (by
      have e : cmp x u v n0 (n0 - 1) = u := by
        unfold cmp
        rw [show n0 - 1 + 2 - n0 = 1 by omega, show n0 - 1 + 1 - n0 = 0 by omega]
        simp [S]
      rw [e]; linarith)
    (by
      have e : cmp x u v n0 (n0 - 1 + 1) = v := by
        unfold cmp
        rw [show n0 - 1 + 1 + 2 - n0 = 2 by omega, show n0 - 1 + 1 + 1 - n0 = 1 by omega]
        simp [S]
      rw [e, show n0 - 1 + 1 = n0 by omega]; linarith) n (by omega)
  linarith
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
theorem exc (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) {x : ℝ} (hx : 0 < x) {K T : Finset V}
    {a b c n0 : ℕ} {u v uB vB : ℝ} (hK : IsTheta G K a b c) (hn0 : a + b + c = n0 + 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huB : 0 ≤ uB) (hvB : 0 ≤ vB)
    (kre : |(thetaW a b c x).re| ≤ v) (kim : |(thetaW a b c x).im| ≤ vB)
    (cyc : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) →
      S x (n0 + 1) + zp x l * S x (n0 + 1 - l) ≤ u ∧ S x (n0 + 2) + zp x l * S x (n0 + 2 - l) ≤ v ∧
      g2 l * S x (n0 + 1 - l) ≤ uB ∧ g2 l * S x (n0 + 2 - l) ≤ vB)
    (hP : Peel G K T) : |(W G T x).re| ≤ cmp x u v n0 T.card ∧ |(W G T x).im| ≤ cmp x uB vB n0 T.card := by
  obtain ⟨ha, hab, hbc, hb, hcard, hW, hdel⟩ := hK
  have e : K.card = n0 := by omega
  have h1 : 1 ≤ n0 := by omega
  have dA : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) → ∀ n, n0 ≤ n + 1 →
      S x (n + 2) + zp x l * S x (n + 2 - l) ≤ cmp x u v n0 n := by
    intro l hl n hn
    have c' := cyc l hl
    have := cmp_dom hx h1 hu hv 2 2 l 1 (zp x l) 0 (by omega) (by omega)
      (by rw [one_mul, show n0 - 1 + 2 - 0 = n0 + 1 by omega, show n0 - 1 + 2 - l = n0 + 1 - l by omega]; exact c'.1)
      (by rw [one_mul, Nat.sub_zero]; exact c'.2.1) zero_le_one (zp_nn hx l) n hn
    rwa [one_mul, Nat.sub_zero] at this
  have dB : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) → ∀ n, n0 ≤ n + 1 →
      g2 l * S x (n + 2 - l) ≤ cmp x uB vB n0 n := by
    intro l hl n hn
    have c' := cyc l hl
    have := cmp_dom hx h1 huB hvB 2 2 l 0 (g2 l) 0 (by omega) (by omega)
      (by rw [zero_mul, zero_add, show n0 - 1 + 2 - l = n0 + 1 - l by omega]; exact c'.2.2.1)
      (by rw [zero_mul, zero_add]; exact c'.2.2.2) le_rfl (g2_nn l) n hn
    rwa [zero_mul, zero_add] at this
  have del : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U →
      |(W G U x).re| ≤ cmp x u v n0 U.card ∧ |(W G U x).im| ≤ cmp x uB vB n0 U.card := by
    intro z hz U hU
    have hc : n0 ≤ U.card + 1 := by
      have := card_le_card (peel_sub hU)
      rw [card_erase_of_mem hz] at this
      omega
    rcases hdel z hz with h | ⟨C, l, hl, hC, h⟩
    · have F := forest hL hI hS x hx U (hT V G _ _ _ h hU)
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg F.1]
        refine F.2.1.trans (le_trans ?_ (dA (a + b) (Or.inl rfl) _ hc))
        have := mul_nonneg (zp_nn hx (a + b)) (S_nn hx (U.card + 2 - (a + b)))
        linarith
      · rw [F.2.2, abs_zero]
        exact (mul_nonneg (g2_nn (a + b)) (S_nn hx _)).trans (dB (a + b) (Or.inl rfl) _ hc)
    · have h' := hT V G _ _ _ h hU
      exact ⟨(cycle_abs hL hI hS hT x hx C l hC U h').trans (dA l hl _ hc),
        (cycle hL hI hS hT x hx C l hC U h').2.2.trans (dB l hl _ hc)⟩
  have bre : |Complex.reLm (W G K x)| ≤ cmp x u v n0 K.card := by
    have E : cmp x u v n0 n0 = v := by
      unfold cmp
      rw [show n0 + 2 - n0 = 2 by omega, show n0 + 1 - n0 = 1 by omega]; simp [S]
    rw [e, E, Complex.reLm_coe, hW x hx]; exact kre
  have bim : |Complex.imLm (W G K x)| ≤ cmp x uB vB n0 K.card := by
    have E : cmp x uB vB n0 n0 = vB := by
      unfold cmp
      rw [show n0 + 2 - n0 = 2 by omega, show n0 + 1 - n0 = 1 by omega]; simp [S]
    rw [e, E, Complex.imLm_coe, hW x hx]; exact kim
  exact ⟨core_abs hL hI hS K x hx Complex.reLm _ (e ▸ good_cmp hx hu hv n0) bre (fun z hz U hU => (del z hz U hU).1) T hP,
    core_abs hL hI hS K x hx Complex.imLm _ (e ▸ good_cmp hx huB hvB n0) bim (fun z hz U hU => (del z hz U hU).2) T hP⟩
end
theorem fibc_cmp {x u v : ℝ} {n0 n : ℕ} (h : n0 ≤ n) : cmp x u v n0 n = fibc x u v (n - n0) := by
  unfold cmp fibc
  rw [show n + 2 - n0 = n - n0 + 2 by omega, show n + 1 - n0 = n - n0 + 1 by omega]
theorem lThetaX (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) : LThetaX := by
  intro V _ G K T a b c hK hE hP x hx
  have p : ∀ k : ℕ, 0 ≤ x ^ k := fun k => pow_nonneg hx.le k
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p7 := p 7
  have p8 := p 8
  have p9 := p 9
  have p10 := p 10
  rw [pow_one] at p1
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have hn : a + b + c - 1 ≤ T.card := by
    have h1 := card_le_card (peel_sub hP)
    have h2 := hK.2.2.2.2.1
    omega
  rcases hE with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have key := exc hL hI hS hT hx (n0 := 4) (u := x ^ 3 + 3 * x) (v := x ^ 4 + 5 * x ^ 2 + 2) (uB := 2)
      (vB := 4 * x) hK rfl (by positivity) (by positivity) (by positivity) (by positivity)
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6]
        constructor <;> linarith)
      (by
        rw [theta_im, abs_le]
        norm_num [om_cases, S_two, S_three]
        constructor <;> linarith)
      (by
        intro l hl
        have hl' : l = 3 ∨ l = 4 := by omega
        rcases hl' with rfl | rfl <;>
          norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6] <;>
          (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), fibc_cmp (by omega)] at key
    simpa only [exA, exB] using key
  · have key := exc hL hI hS hT hx (n0 := 10) (u := x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x)
      (v := x ^ 10 + 11 * x ^ 8 + 41 * x ^ 6 + 65 * x ^ 4 + 43 * x ^ 2 + 9) (uB := 0) (vB := 0) hK rfl
      (by positivity) (by positivity) le_rfl le_rfl
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11, s12]
        constructor <;> linarith)
      (by
        rw [theta_im]
        norm_num [om_cases])
      (by
        intro l hl
        have hl' : l = 6 ∨ l = 10 := by omega
        rcases hl' with rfl | rfl <;>
          norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11, s12] <;>
          (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), show cmp x 0 0 10 T.card = 0 by simp [cmp]] at key
    simpa only [exA, exB] using key
  · have key := exc hL hI hS hT hx (n0 := 7) (u := x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4)
      (v := x ^ 7 + 8 * x ^ 5 + 15 * x ^ 3 + 8 * x) (uB := 0) (vB := 0) hK rfl
      (by positivity) (by positivity) le_rfl le_rfl
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9]
        constructor <;> linarith)
      (by
        rw [theta_im]
        norm_num [om_cases])
      (by
        intro l hl
        have hl' : l = 4 ∨ l = 6 := by omega
        rcases hl' with rfl | rfl <;>
          norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9] <;>
          (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), show cmp x 0 0 7 T.card = 0 by simp [cmp]] at key
    simpa only [exA, exB] using key
  · have key := exc hL hI hS hT hx (n0 := 9) (u := x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4)
      (v := x ^ 9 + 10 * x ^ 7 + 32 * x ^ 5 + 40 * x ^ 3 + 16 * x) (uB := 0) (vB := 0) hK rfl
      (by positivity) (by positivity) le_rfl le_rfl
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11]
        constructor <;> linarith)
      (by
        rw [theta_im]
        norm_num [om_cases])
      (by
        intro l hl
        have hl' : l = 6 ∨ l = 8 := by omega
        rcases hl' with rfl | rfl <;>
          norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11] <;>
          (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), show cmp x 0 0 9 T.card = 0 by simp [cmp]] at key
    simpa only [exA, exB] using key
  · have key := exc hL hI hS hT hx (n0 := 8) (u := x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x)
      (v := x ^ 8 + 9 * x ^ 6 + 24 * x ^ 4 + 25 * x ^ 2 + 9) (uB := 0) (vB := 0) hK rfl
      (by positivity) (by positivity) le_rfl le_rfl
      (by
        rw [theta_re, abs_le]
        norm_num [f2, h0, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10]
        constructor <;> linarith)
      (by
        rw [theta_im]
        norm_num [om_cases])
      (by
        intro l hl
        have hl' : l = 6 := by omega
        subst hl'
        norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10]
        (repeat' apply And.intro) <;> linarith) hP
    rw [fibc_cmp (by omega), show cmp x 0 0 8 T.card = 0 by simp [cmp]] at key
    simpa only [exA, exB] using key
end Bic.BicLeaf

end

section

namespace Tri.TriCut
open Bic Finset
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
theorem det_unit (K : Finset V) (u : V) (hu : u ∈ K) (f : V → V → ℂ) :
    Matrix.det (Matrix.updateRow (Matrix.of fun a b : K => f a.1 b.1) ⟨u, hu⟩ (Pi.single ⟨u, hu⟩ 1))
      = Matrix.det (Matrix.of fun a b : (K.erase u : Finset V) => f a.1 b.1) := by
  let g : Unit ⊕ (K.erase u : Finset V) → K :=
    Sum.elim (fun _ => ⟨u, hu⟩) (fun a => ⟨a.1, mem_of_mem_erase a.2⟩)
  have hg : Function.Bijective g := by
    constructor
    · rintro (a | a) (b | b) e
      · rfl
      · exact absurd (congrArg Subtype.val e).symm (ne_of_mem_erase b.2)
      · exact absurd (congrArg Subtype.val e) (ne_of_mem_erase a.2)
      · have := congrArg Subtype.val e
        exact congrArg Sum.inr (Subtype.ext this)
    · rintro ⟨a, ha⟩
      by_cases h : a = u
      · exact ⟨Sum.inl (), Subtype.ext h.symm⟩
      · exact ⟨Sum.inr ⟨a, mem_erase.2 ⟨h, ha⟩⟩, rfl⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg)]
  have e : (Matrix.updateRow (Matrix.of fun a b : K => f a.1 b.1) ⟨u, hu⟩ (Pi.single ⟨u, hu⟩ 1)).submatrix
        (Equiv.ofBijective g hg) (Equiv.ofBijective g hg)
      = Matrix.fromBlocks 1 0 (Matrix.of fun (a : (K.erase u : Finset V)) (_ : Unit) => f a.1 u)
          (Matrix.of fun a b : (K.erase u : Finset V) => f a.1 b.1) := by
    ext (a | a) (b | b)
    · simp [g]
    · have : (⟨b.1, mem_of_mem_erase b.2⟩ : K) ≠ ⟨u, hu⟩ := fun h => ne_of_mem_erase b.2 (congrArg Subtype.val h)
      simp [g, this]
    · have : (⟨a.1, mem_of_mem_erase a.2⟩ : K) ≠ ⟨u, hu⟩ := fun h => ne_of_mem_erase a.2 (congrArg Subtype.val h)
      simp [g, this]
    · have : (⟨a.1, mem_of_mem_erase a.2⟩ : K) ≠ ⟨u, hu⟩ := fun h => ne_of_mem_erase a.2 (congrArg Subtype.val h)
      simp [g, Matrix.updateRow_ne this]
  rw [e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
theorem det_block (C D : Finset V) (hd : Disjoint C D) (N : Matrix (C ∪ D : Finset V) (C ∪ D : Finset V) ℂ)
    (f g : V → V → ℂ) (h1 : ∀ a b : (C ∪ D : Finset V), a.1 ∈ C → b.1 ∈ C → N a b = f a.1 b.1)
    (h2 : ∀ a b : (C ∪ D : Finset V), a.1 ∈ D → b.1 ∈ D → N a b = g a.1 b.1)
    (h0 : ∀ a b : (C ∪ D : Finset V), a.1 ∈ C → b.1 ∈ D → N a b = 0) :
    N.det = Matrix.det (Matrix.of fun a b : C => f a.1 b.1) * Matrix.det (Matrix.of fun a b : D => g a.1 b.1) := by
  let e : C ⊕ D → (C ∪ D : Finset V) :=
    Sum.elim (fun a => ⟨a.1, mem_union_left _ a.2⟩) (fun a => ⟨a.1, mem_union_right _ a.2⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (a | a) (b | b) h
      · have : a.1 = b.1 := by have k := congrArg Subtype.val h; exact k
        exact congrArg Sum.inl (Subtype.ext this)
      · have : a.1 = b.1 := by have k := congrArg Subtype.val h; exact k
        exact absurd b.2 (disjoint_left.1 hd (this ▸ a.2))
      · have : a.1 = b.1 := by have k := congrArg Subtype.val h; exact k
        exact absurd a.2 (disjoint_left.1 hd (this ▸ b.2))
      · have : a.1 = b.1 := by have k := congrArg Subtype.val h; exact k
        exact congrArg Sum.inr (Subtype.ext this)
    · rintro ⟨a, ha⟩
      rcases mem_union.1 ha with h | h
      · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective e he)]
  have q : N.submatrix (Equiv.ofBijective e he) (Equiv.ofBijective e he)
      = Matrix.fromBlocks (Matrix.of fun a b : C => f a.1 b.1) 0
          (Matrix.of fun (a : D) (b : C) => N (e (Sum.inr a)) (e (Sum.inl b)))
          (Matrix.of fun a b : D => g a.1 b.1) := by
    ext (a | a) (b | b)
    · exact h1 _ _ a.2 b.2
    · exact h0 _ _ a.2 b.2
    · rfl
    · exact h2 _ _ a.2 b.2
  rw [q, Matrix.det_fromBlocks_zero₁₂]
theorem W_of (K : Finset V) (x : ℝ) : W G K x = Matrix.det (Matrix.of fun a b : K => BicW.M G x a.1 b.1) :=
  BicW.W_sub G K x
theorem glue (C R : Finset V) (u : V) (x : ℝ) (hCR : C ∩ R = {u})
    (he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) :
    W G (C ∪ R) x = W G C x * W G (R.erase u) x + W G (C.erase u) x * W G R x
      - x * W G (C.erase u) x * W G (R.erase u) x := by
  have huCR : u ∈ C ∩ R := by rw [hCR]; exact mem_singleton_self u
  have huC := (mem_inter.1 huCR).1
  have huR := (mem_inter.1 huCR).2
  have hboth : ∀ a, a ∈ C → a ∈ R → a = u := fun a h1 h2 => by
    have : a ∈ C ∩ R := mem_inter.2 ⟨h1, h2⟩
    rw [hCR] at this
    exact mem_singleton.1 this
  have hz : ∀ a ∈ C, ∀ b ∈ R, a ≠ u → b ≠ u → BicW.M G x a b = 0 ∧ BicW.M G x b a = 0 := by
    intro a ha b hb hau hbu
    have hab : a ≠ b := fun h => hau (hboth a ha (h ▸ hb))
    have hn : ¬ G.Adj a b := fun h => (he a ha b hb h).elim hau hbu
    exact ⟨BicW.M_zero G hab hn, BicW.M_zero G hab.symm (fun h => hn h.symm)⟩
  have huU : u ∈ C ∪ R := mem_union_left _ huC
  set N : Matrix (C ∪ R : Finset V) (C ∪ R : Finset V) ℂ := Matrix.of fun a b => BicW.M G x a.1 b.1 with hN
  set r1 : (C ∪ R : Finset V) → ℂ := fun b => if b.1 ∈ C then BicW.M G x u b.1 else 0 with hr1
  set r2 : (C ∪ R : Finset V) → ℂ := fun b => if b.1 ∈ C then 0 else BicW.M G x u b.1 with hr2
  have hsplit : N.det = (N.updateRow ⟨u, huU⟩ r1).det + (N.updateRow ⟨u, huU⟩ r2).det := by
    rw [← Matrix.det_updateRow_add]
    have : r1 + r2 = N ⟨u, huU⟩ := by
      funext b
      simp only [Pi.add_apply, hr1, hr2, hN, Matrix.of_apply]
      split_ifs <;> simp
    rw [this, Matrix.updateRow_eq_self]
  have hne : ∀ a : (C ∪ R : Finset V), a.1 ≠ u → a ≠ ⟨u, huU⟩ := fun a h e => h (congrArg Subtype.val e)
  have h1 : (N.updateRow ⟨u, huU⟩ r1).det = W G C x * W G (R.erase u) x := by
    have hU : C ∪ R = C ∪ R.erase u := by
      ext a
      simp only [mem_union, mem_erase]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases ha : a = u
          · exact Or.inl (ha ▸ huC)
          · exact Or.inr ⟨ha, h⟩
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.2
    have hd : Disjoint C (R.erase u) := disjoint_left.2 fun a ha hb =>
      ne_of_mem_erase hb (hboth a ha (mem_of_mem_erase hb))
    rw [W_of G C, W_of G (R.erase u)]
    let q : (C ∪ R.erase u : Finset V) ≃ (C ∪ R : Finset V) := Equiv.subtypeEquivRight (fun a => by rw [← hU])
    rw [← Matrix.det_submatrix_equiv_self q]
    refine det_block C (R.erase u) hd _ (BicW.M G x) (BicW.M G x) ?_ ?_ ?_
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r1) (q a) (q b) = BicW.M G x a.1 b.1
      by_cases hau : a.1 = u
      · have : q a = ⟨u, huU⟩ := Subtype.ext hau
        rw [this, Matrix.updateRow_self, hau]
        exact if_pos hb
      · rw [Matrix.updateRow_ne (hne (q a) hau)]
        rfl
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r1) (q a) (q b) = BicW.M G x a.1 b.1
      rw [Matrix.updateRow_ne (hne (q a) (ne_of_mem_erase ha))]
      rfl
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r1) (q a) (q b) = 0
      have hbu := ne_of_mem_erase hb
      have hbR := mem_of_mem_erase hb
      have hbC : b.1 ∉ C := fun h => hbu (hboth _ h hbR)
      by_cases hau : a.1 = u
      · have : q a = ⟨u, huU⟩ := Subtype.ext hau
        rw [this, Matrix.updateRow_self]
        exact if_neg hbC
      · rw [Matrix.updateRow_ne (hne (q a) hau)]
        exact (hz a.1 ha b.1 hbR hau hbu).1
  set h : V → V → ℂ := fun a b => if a = u ∧ b = u then 0 else BicW.M G x a b with hh
  have h2 : (N.updateRow ⟨u, huU⟩ r2).det
      = W G (C.erase u) x * Matrix.det (Matrix.of fun a b : R => h a.1 b.1) := by
    have hU : C ∪ R = C.erase u ∪ R := by
      ext a
      simp only [mem_union, mem_erase]
      constructor
      · rintro (h | h)
        · by_cases ha : a = u
          · exact Or.inr (ha ▸ huR)
          · exact Or.inl ⟨ha, h⟩
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h.2
        · exact Or.inr h
    have hd : Disjoint (C.erase u) R := disjoint_left.2 fun a ha hb =>
      ne_of_mem_erase ha (hboth a (mem_of_mem_erase ha) hb)
    rw [W_of G (C.erase u), ← Matrix.det_transpose (N.updateRow ⟨u, huU⟩ r2),
      ← Matrix.det_transpose (Matrix.of fun a b : R => h a.1 b.1)]
    let q : (C.erase u ∪ R : Finset V) ≃ (C ∪ R : Finset V) := Equiv.subtypeEquivRight (fun a => by rw [← hU])
    rw [← Matrix.det_submatrix_equiv_self q]
    refine det_block (C.erase u) R hd _ (fun a b => BicW.M G x b a) (fun a b => h b a) ?_ ?_ ?_ |>.trans ?_
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r2) (q b) (q a) = BicW.M G x b.1 a.1
      rw [Matrix.updateRow_ne (hne (q b) (ne_of_mem_erase hb))]
      rfl
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r2) (q b) (q a) = h b.1 a.1
      by_cases hbu : b.1 = u
      · have : q b = ⟨u, huU⟩ := Subtype.ext hbu
        rw [this, Matrix.updateRow_self]
        change (if a.1 ∈ C then 0 else BicW.M G x u a.1) = h b.1 a.1
        simp only [hh, hbu, true_and]
        by_cases hau : a.1 = u
        · rw [if_pos hau, if_pos (show a.1 ∈ C by rw [hau]; exact huC)]
        · rw [if_neg hau, if_neg (fun k => hau (hboth _ k ha))]
      · rw [Matrix.updateRow_ne (hne (q b) hbu)]
        simp only [hh, hbu, false_and, if_false]
        rfl
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r2) (q b) (q a) = 0
      have hau := ne_of_mem_erase ha
      have haC := mem_of_mem_erase ha
      by_cases hbu : b.1 = u
      · have : q b = ⟨u, huU⟩ := Subtype.ext hbu
        rw [this, Matrix.updateRow_self]
        exact if_pos haC
      · rw [Matrix.updateRow_ne (hne (q b) hbu)]
        exact (hz a.1 haC b.1 hb hau hbu).2
    · exact congrArg₂ (fun p q : ℂ => p * q) (Matrix.det_transpose (Matrix.of fun a b : (C.erase u : Finset V) => BicW.M G x a.1 b.1)) rfl
  have h3 : W G R x = Matrix.det (Matrix.of fun a b : R => h a.1 b.1) + x * W G (R.erase u) x := by
    set MR : Matrix R R ℂ := Matrix.of fun a b => BicW.M G x a.1 b.1 with hMR
    set s1 : R → ℂ := fun b => h u b.1 with hs1
    have hrow : MR ⟨u, huR⟩ = s1 + (x : ℂ) • Pi.single ⟨u, huR⟩ 1 := by
      funext b
      by_cases hb : b = ⟨u, huR⟩
      · subst hb
        simp [hMR, hs1, hh, BicW.M_self]
      · have : b.1 ≠ u := fun k => hb (Subtype.ext k)
        simp [hMR, hs1, hh, this, hb]
    have e1 : Matrix.of (fun a b : R => h a.1 b.1) = MR.updateRow ⟨u, huR⟩ s1 := by
      ext a b
      by_cases ha : a = ⟨u, huR⟩
      · subst ha
        rw [Matrix.updateRow_self]
        rfl
      · have : a.1 ≠ u := fun k => ha (Subtype.ext k)
        rw [Matrix.updateRow_ne ha]
        simp [hMR, hh, this]
    rw [W_of G R, ← hMR, W_of G (R.erase u), e1]
    have key : MR.det = (MR.updateRow ⟨u, huR⟩ s1).det
        + x * (MR.updateRow ⟨u, huR⟩ (Pi.single ⟨u, huR⟩ 1)).det := by
      rw [← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add, ← hrow, Matrix.updateRow_eq_self]
    rw [key, det_unit R u huR (BicW.M G x)]
  rw [W_of G (C ∪ R), ← hN, hsplit, h1, h2, h3]
  ring
theorem W_empty (x : ℝ) : W G ∅ x = 1 := BicLeaf.W_empty x
theorem sum_insert_deg [DecidableRel G.Adj] (T : Finset V) (w : V) (hw : w ∉ T) :
    ∑ a ∈ insert w T, ((insert w T).filter (G.Adj a)).card
      = ∑ a ∈ T, (T.filter (G.Adj a)).card + 2 * (T.filter (G.Adj w)).card := by
  have h0 : (insert w T).filter (G.Adj w) = T.filter (G.Adj w) := by
    rw [filter_insert, if_neg (G.irrefl)]
  have h1 : ∀ a ∈ T, ((insert w T).filter (G.Adj a)).card
      = (T.filter (G.Adj a)).card + if G.Adj w a then 1 else 0 := by
    intro a _
    rw [filter_insert]
    by_cases h : G.Adj a w
    · rw [if_pos h, if_pos h.symm, card_insert_of_notMem (fun k => hw (mem_filter.1 k).1)]
    · rw [if_neg h, if_neg (fun k => h k.symm), add_zero]
  rw [sum_insert hw, h0, sum_congr rfl h1, sum_add_distrib, ← card_filter]
  ring
theorem sum_deg_le [DecidableRel G.Adj] (U : Finset V) (h : Peel G ∅ U) (hne : U.Nonempty) :
    (∑ a ∈ U, (U.filter (G.Adj a)).card) + 2 ≤ 2 * U.card := by
  induction h with
  | base => exact absurd hne not_nonempty_empty
  | @add T w _ hw huniq ih =>
    rw [sum_insert_deg G T w hw, card_insert_of_notMem hw]
    have hle : (T.filter (G.Adj w)).card ≤ 1 :=
      card_le_one.2 (fun a ha b hb => huniq a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
        (mem_filter.1 ha).2 (mem_filter.1 hb).2)
    rcases T.eq_empty_or_nonempty with h | h
    · subst h; simp
    · have := ih h
      omega
theorem path_val [DecidableRel G.Adj] (x : ℝ) : ∀ (n : ℕ) (U : Finset V), U.card = n → Peel G ∅ U →
    (∀ a ∈ U, (U.filter (G.Adj a)).card ≤ 2) → (∑ a ∈ U, (U.filter (G.Adj a)).card) + 2 = 2 * U.card →
    W G U x = S x (U.card + 2) ∧ ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ 1 → W G (U.erase v) x = S x (U.card + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hn hP hdeg hsum
    cases hP with
    | base => simp at hsum
    | @add T w hT hw huniq =>
      have hcard : (insert w T).card = T.card + 1 := card_insert_of_notMem hw
      by_cases hT0 : T = ∅
      · subst hT0
        have h1 : W G (insert w ∅) x = x * W G ∅ x := BicW.isol G ∅ w x (notMem_empty w) (by simp)
        refine ⟨?_, fun v hv _ => ?_⟩
        · rw [h1, W_empty]; simp [S]
        · have : v = w := by simpa using hv
          subst this
          simp [W_empty, S]
      have hTne : T.Nonempty := nonempty_iff_ne_empty.2 hT0
      have forest_le : ∀ T' : Finset V, Peel G ∅ T' → T'.Nonempty → (∑ a ∈ T', (T'.filter (G.Adj a)).card) + 2 ≤ 2 * T'.card :=
        fun T' h hne => sum_deg_le G T' h hne
      have hsumw := sum_insert_deg G T w hw
      have hle1 : (T.filter (G.Adj w)).card ≤ 1 :=
        card_le_one.2 (fun a ha b hb => huniq a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
          (mem_filter.1 ha).2 (mem_filter.1 hb).2)
      have hTle := forest_le T hT hTne
      have hk : (T.filter (G.Adj w)).card = 1 := by omega
      have hTsum : (∑ a ∈ T, (T.filter (G.Adj a)).card) + 2 = 2 * T.card := by omega
      obtain ⟨z, hz⟩ := card_eq_one.1 hk
      have hzm : z ∈ T.filter (G.Adj w) := by rw [hz]; exact mem_singleton_self z
      have hzT := (mem_filter.1 hzm).1
      have hwz := (mem_filter.1 hzm).2
      have huz : ∀ a ∈ T, G.Adj w a → a = z := fun a ha h => by
        have : a ∈ T.filter (G.Adj w) := mem_filter.2 ⟨ha, h⟩
        rw [hz] at this
        exact mem_singleton.1 this
      have mono : ∀ (A B : Finset V) (a : V), A ⊆ B → (A.filter (G.Adj a)).card ≤ (B.filter (G.Adj a)).card :=
        fun A B a h => card_le_card (filter_subset_filter _ h)
      have hTdeg : ∀ a ∈ T, (T.filter (G.Adj a)).card ≤ 2 := fun a ha =>
        (mono T _ a (subset_insert _ _)).trans (hdeg a (mem_insert_of_mem ha))
      have hzdeg : (T.filter (G.Adj z)).card ≤ 1 := by
        have h := hdeg z (mem_insert_of_mem hzT)
        rw [filter_insert, if_pos hwz.symm, card_insert_of_notMem (fun h => hw (mem_filter.1 h).1)] at h
        omega
      have hTlt : T.card < n := by omega
      obtain ⟨hWT, hWTe⟩ := ih _ hTlt T rfl hT hTdeg hTsum
      have hmain : W G (insert w T) x = S x ((insert w T).card + 2) := by
        rw [BicW.leaf G T w z x hw hzT hwz huz, hWT, hWTe z hzT hzdeg, hcard]
        rw [show T.card + 1 + 2 = (T.card + 1) + 2 from rfl, S_rec x (T.card + 1)]
        push_cast; ring
      refine ⟨hmain, fun v hv hv1 => ?_⟩
      by_cases hvw : v = w
      · subst hvw
        rw [erase_insert hw, hWT, hcard]
      have hvT : v ∈ T := (mem_insert.1 hv).resolve_left hvw
      have hvdeg : (T.filter (G.Adj v)).card ≤ 1 := (mono T _ v (subset_insert _ _)).trans hv1
      have hTv : (T.erase v).card + 1 = T.card := card_erase_add_one hvT
      have hPv : Peel G ∅ (T.erase v) := by
        have := BicW.peelSub G hT (T.erase v) (erase_subset _ _)
        rwa [empty_inter] at this
      have hsumv := sum_insert_deg G (T.erase v) v (notMem_erase v T)
      rw [insert_erase hvT] at hsumv
      have hfe : (T.erase v).filter (G.Adj v) = T.filter (G.Adj v) := by
        rw [filter_erase, erase_eq_of_notMem (fun h => G.irrefl (mem_filter.1 h).2)]
      rw [hfe] at hsumv
      by_cases hTv0 : T.erase v = ∅
      · have h2 : T = {v} := by rw [← insert_erase hvT, hTv0, insert_empty_eq]
        have h3 : (insert w T).erase v = insert w ∅ := by
          rw [h2, erase_insert_of_ne (Ne.symm hvw), erase_singleton]
        have h4 : (insert w T).card = 2 := by rw [hcard, h2, card_singleton]
        rw [h3, h4, BicW.isol G ∅ w x (notMem_empty w) (by simp), W_empty]
        simp [S]
      have hvz : v ≠ z := by
        intro e
        subst e
        have h0 : (T.filter (G.Adj v)).card = 0 := by
          rw [filter_insert, if_pos hwz.symm, card_insert_of_notMem (fun h => hw (mem_filter.1 h).1)] at hv1
          omega
        have := forest_le _ hPv (nonempty_iff_ne_empty.2 hTv0)
        omega
      have hzv : z ∈ T.erase v := mem_erase.2 ⟨Ne.symm hvz, hzT⟩
      have hTvne : (T.erase v).Nonempty := ⟨z, hzv⟩
      have hle2 := forest_le _ hPv hTvne
      have hsTv : (∑ a ∈ T.erase v, ((T.erase v).filter (G.Adj a)).card) + 2 = 2 * (T.erase v).card := by omega
      have hdTv : ∀ a ∈ T.erase v, ((T.erase v).filter (G.Adj a)).card ≤ 2 := fun a ha =>
        (mono (T.erase v) T a (erase_subset _ _)).trans (hTdeg a (mem_of_mem_erase ha))
      have hTvlt : (T.erase v).card < n := by omega
      obtain ⟨hA, hB⟩ := ih _ hTvlt (T.erase v) rfl hPv hdTv hsTv
      have hzd : ((T.erase v).filter (G.Adj z)).card ≤ 1 := (mono _ T z (erase_subset _ _)).trans hzdeg
      rw [erase_insert_of_ne (Ne.symm hvw), BicW.leaf G (T.erase v) w z x (fun h => hw (mem_of_mem_erase h)) hzv hwz
        (fun a ha => huz a (mem_of_mem_erase ha)), hA, hB z hzv hzd, hcard, ← hTv]
      rw [show (T.erase v).card + 1 + 1 + 1 = ((T.erase v).card + 1) + 2 from rfl, S_rec]
      simp only [add_comm (1 : ℕ), add_comm (3 : ℕ), S]
      push_cast; ring
theorem cyc_path (C : Finset V) (t : ℕ) (hC : IsCyc G C t) (u : V) (hu : u ∈ C) (x : ℝ) (hx : 0 < x) :
    W G (C.erase u) x = S x (t + 1) := by
  classical
  obtain ⟨ht, hcard, hW, hdel⟩ := hC
  have hnf : ¬ Peel G ∅ C := by
    intro h
    have h3 : (0 : ℝ) < 3 := by norm_num
    have f := (BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI 3 h3 C h).2.1
    rw [hcard, hW 3 h3, Complex.add_re, Complex.ofReal_re, BicLeaf.zc_re] at f
    have hS : ∀ j, (3 : ℝ) ≤ S 3 (j + 3) := by
      intro j
      induction j with
      | zero => norm_num [S]
      | succ j ih =>
        rw [show j + 1 + 3 = (j + 2) + 2 from rfl, S_rec]
        have := S_nn h3 (j + 2)
        have e : S 3 (j + 2 + 1) = S 3 (j + 3) := rfl
        rw [e]; linarith
    have h1 := hS (t - 3)
    rw [show t - 3 + 3 = t by omega] at h1
    have h2 := BicLeaf.f2_nn t
    have h4 : BicLeaf.h0 t ≤ 2 := by unfold BicLeaf.h0; split_ifs <;> norm_num
    linarith
  have hmin : ∀ a ∈ C, 2 ≤ (C.filter (G.Adj a)).card := by
    obtain ⟨K, hKC, hP, hdeg⟩ := BicW.peelCore G C
    have hKne : K.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      exact hnf (h ▸ hP)
    have hKeq : K = C := by
      by_contra hne
      obtain ⟨z, hzC, hzK⟩ : ∃ z ∈ C, z ∉ K := not_subset.1 (fun h => hne (Subset.antisymm hKC h))
      have h1 := BicW.peelSub G (hdel z hzC) K (subset_erase.2 ⟨hKC, hzK⟩)
      rw [empty_inter] at h1
      have h2 := sum_deg_le G K h1 hKne
      have h3 : ∑ a ∈ K, 2 ≤ ∑ a ∈ K, (K.filter (G.Adj a)).card := by
        refine sum_le_sum (fun a ha => ?_)
        obtain ⟨b, hb, c, hc, hbc, hab, hac⟩ := hdeg a ha
        exact one_lt_card.2 ⟨b, mem_filter.2 ⟨hb, hab⟩, c, mem_filter.2 ⟨hc, hac⟩, hbc⟩
      rw [sum_const, smul_eq_mul] at h3
      omega
    intro a ha
    rw [← hKeq] at ha ⊢
    obtain ⟨b, hb, c, hc, hbc, hab, hac⟩ := hdeg a ha
    exact one_lt_card.2 ⟨b, mem_filter.2 ⟨hb, hab⟩, c, mem_filter.2 ⟨hc, hac⟩, hbc⟩
  have hce : ∀ z ∈ C, (C.erase z).card + 1 = t := fun z hz => by rw [card_erase_add_one hz, hcard]
  have hsplit : ∀ z ∈ C, (∑ a ∈ C, (C.filter (G.Adj a)).card)
      = (∑ a ∈ C.erase z, ((C.erase z).filter (G.Adj a)).card) + 2 * (C.filter (G.Adj z)).card := by
    intro z hz
    have h := sum_insert_deg G (C.erase z) z (notMem_erase z C)
    rw [insert_erase hz] at h
    have e : (C.erase z).filter (G.Adj z) = C.filter (G.Adj z) := by
      rw [filter_erase, erase_eq_of_notMem (fun k => G.irrefl (mem_filter.1 k).2)]
    rwa [e] at h
  have hforest : ∀ z ∈ C, (∑ a ∈ C.erase z, ((C.erase z).filter (G.Adj a)).card) + 2 ≤ 2 * (C.erase z).card := by
    intro z hz
    have := hce z hz
    exact sum_deg_le G _ (hdel z hz) (card_pos.1 (by omega))
  set D := ∑ a ∈ C, (C.filter (G.Adj a)).card with hD
  have hlow : 2 * t ≤ D := by
    have h : ∑ a ∈ C, 2 ≤ D := sum_le_sum hmin
    rw [sum_const, smul_eq_mul, hcard] at h
    omega
  have hup : ∀ z ∈ C, D + 4 ≤ 2 * t + 2 * (C.filter (G.Adj z)).card - 0 := by
    intro z hz
    have h1 := hsplit z hz
    have h2 := hforest z hz
    have h3 := hce z hz
    omega
  have hD2 : D ≤ 2 * t := by
    have h : ∑ z ∈ C, (D + 4) ≤ ∑ z ∈ C, (2 * t + 2 * (C.filter (G.Adj z)).card) :=
      sum_le_sum (fun z hz => by have := hup z hz; omega)
    simp only [sum_add_distrib, ← mul_sum, ← hD, sum_const, hcard, smul_eq_mul] at h
    by_contra hc
    have h5 : (t - 2) * (2 * t + 1) ≤ (t - 2) * D := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [Nat.add_sub_cancel] at h5
    nlinarith
  have hall : ∀ z ∈ C, (C.filter (G.Adj z)).card = 2 := by
    intro z hz
    by_contra hne
    have h3 : 2 < (C.filter (G.Adj z)).card := lt_of_le_of_ne (hmin z hz) (Ne.symm hne)
    have h : ∑ a ∈ C, 2 < D := sum_lt_sum hmin ⟨z, hz, h3⟩
    rw [sum_const, smul_eq_mul, hcard] at h
    omega
  have hu2 := hall u hu
  have h1 := hsplit u hu
  have h2 := hce u hu
  have h3 := (path_val G x _ (C.erase u) rfl (hdel u hu)
    (fun a ha => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hall a (mem_of_mem_erase ha)).le)
    (by omega)).1
  rw [h3, show (C.erase u).card + 2 = t + 1 by omega]
theorem cut (C R : Finset V) (u : V) (t : ℕ) (hC : IsCyc G C t) (hCR : C ∩ R = {u})
    (he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) (x : ℝ) (hx : 0 < x) :
    W G (C ∪ R) x = (zc x t + (S x t : ℂ)) * W G (R.erase u) x + (S x (t + 1) : ℂ) * W G R x := by
  have hu : u ∈ C := by
    have : u ∈ C ∩ R := by rw [hCR]; exact mem_singleton_self u
    exact (mem_inter.1 this).1
  rw [glue G C R u x hCR he, cyc_path G C t hC u hu x hx, hC.2.2.1 x hx, S_rec]
  push_cast
  ring
end
end Tri.TriCut

end

section

namespace Tri.TriLeaf
open Bic Finset
open Bic.BicLeaf
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
inductive RPeel (u : V) (C : Finset V) : Finset V → Prop
  | base : RPeel u C C
  | add {T : Finset V} (w : V) : RPeel u C T → w ∉ T → (∀ a ∈ T, ∀ b ∈ T, G.Adj w a → G.Adj w b → a = b) →
      ¬ G.Adj w u → RPeel u C (insert w T)
theorem rpeel_peel {u : V} {C X : Finset V} (h : RPeel G u C X) : Peel G C X := by
  induction h with
  | base => exact Peel.base
  | add w _ hw hn _ ih => exact Peel.add w ih hw hn
theorem rpeel_sub {u : V} {C T : Finset V} (h : RPeel G u C T) : ∀ U ⊆ T, C ⊆ U → RPeel G u C U := by
  induction h with
  | base =>
    intro U hU hC
    rw [Subset.antisymm hU hC]
    exact RPeel.base
  | @add T w hP hw hn hu ih =>
    intro U hU hC
    have hsub : U.erase w ⊆ T := subset_insert_iff.1 hU
    have hwC : w ∉ C := fun k => hw (BicLeaf.peel_sub (rpeel_peel G hP) k)
    have hC' : C ⊆ U.erase w := subset_erase.2 ⟨hC, hwC⟩
    by_cases hwU : w ∈ U
    · have := RPeel.add (G := G) (u := u) (C := C) w (ih _ hsub hC') (notMem_erase w U)
        (fun a ha b hb => hn a (hsub ha) b (hsub hb)) hu
      rwa [insert_erase hwU] at this
    · rw [erase_eq_of_notMem hwU] at hsub
      exact ih U hsub hC
theorem split {C R T : Finset V} {u : V} (hCR : C ∩ R = {u})
    (he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) (h : Peel G (C ∪ R) T) :
    ∃ X Y, T = X ∪ Y ∧ X ∩ Y = {u} ∧ (∀ a ∈ X, ∀ b ∈ Y, G.Adj a b → a = u ∨ b = u) ∧ RPeel G u C X ∧ Peel G R Y := by
  induction h with
  | base => exact ⟨C, R, rfl, hCR, he, RPeel.base, Peel.base⟩
  | @add T w _ hw hn ih =>
    obtain ⟨X, Y, rfl, hI, hE, hX, hY⟩ := ih
    have huI : u ∈ X ∩ Y := by rw [hI]; exact mem_singleton_self u
    have huX := (mem_inter.1 huI).1
    have huY := (mem_inter.1 huI).2
    have hwX : w ∉ X := fun k => hw (mem_union_left _ k)
    have hwY : w ∉ Y := fun k => hw (mem_union_right _ k)
    have hwu : w ≠ u := fun k => hwX (k ▸ huX)
    by_cases hz : ∃ z ∈ X, z ≠ u ∧ G.Adj w z
    · obtain ⟨z, hzX, hzu, hwz⟩ := hz
      have hnu : ¬ G.Adj w u := fun k =>
        hzu (hn z (mem_union_left _ hzX) u (mem_union_left _ huX) hwz k)
      refine ⟨insert w X, Y, (insert_union w X Y).symm, ?_, ?_, ?_, hY⟩
      · rw [insert_inter_of_notMem hwY, hI]
      · intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha
        · refine Or.inr ?_
          have hbz : b = z := hn b (mem_union_right _ hb) z (mem_union_left _ hzX) hab hwz
          have : z ∈ X ∩ Y := mem_inter.2 ⟨hzX, hbz ▸ hb⟩
          rw [hI] at this
          exact absurd (mem_singleton.1 this) hzu
        · exact hE a ha b hb hab
      · exact RPeel.add w hX hwX (fun a ha b hb => hn a (mem_union_left _ ha) b (mem_union_left _ hb)) hnu
    · refine ⟨X, insert w Y, (union_insert w X Y).symm, ?_, ?_, hX, ?_⟩
      · rw [inter_insert_of_notMem hwX, hI]
      · intro a ha b hb hab
        rcases mem_insert.1 hb with rfl | hb
        · by_cases hau : a = u
          · exact Or.inl hau
          · exact absurd ⟨a, ha, hau, hab.symm⟩ hz
        · exact hE a ha b hb hab
      · exact Peel.add w hY hwY (fun a ha b hb => hn a (mem_union_right _ ha) b (mem_union_right _ hb))
theorem forest_real (x : ℝ) (hx : 0 < x) (U : Finset V) (h : Peel G ∅ U) :
    W G U x = ((W G U x).re : ℂ) ∧ 0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) := by
  have F := BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx U h
  refine ⟨?_, F.1, F.2.1⟩
  apply Complex.ext
  · simp
  · simp [F.2.2]
theorem sub_forest {U T : Finset V} (h : Peel G ∅ T) (hU : U ⊆ T) : Peel G ∅ U := by
  have := BicW.peelSub G h U hU
  rwa [empty_inter] at this
theorem froot (x : ℝ) (hx : 0 < x) (u : V) : ∀ (n : ℕ) (U : Finset V), U.card = n → Peel G ∅ U → u ∈ U →
    x * (W G (U.erase u) x).re ≤ (W G U x).re := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hn hP hu
    cases hP with
    | base => simp at hu
    | @add T w hT hw huniq =>
      have hcard : (insert w T).card = T.card + 1 := card_insert_of_notMem hw
      have nn : ∀ A : Finset V, A ⊆ T → 0 ≤ (W G A x).re := fun A hA =>
        (forest_real G x hx A (sub_forest G hT hA)).2.1
      have rec1 : ∀ z ∈ T, G.Adj w z → W G (insert w T) x = x * W G T x + W G (T.erase z) x := fun z hz h =>
        BicW.leaf G T w z x hw hz h (fun a ha haw => huniq a ha z hz haw h)
      have rec0 : (∀ z ∈ T, ¬ G.Adj w z) → W G (insert w T) x = x * W G T x := fun h =>
        BicW.isol G T w x hw h
      by_cases hwu : w = u
      · subst hwu
        rw [erase_insert hw]
        by_cases hz : ∃ z ∈ T, G.Adj w z
        · obtain ⟨z, hz, h⟩ := hz
          rw [rec1 z hz h]
          simp
          exact nn _ (erase_subset _ _)
        · rw [rec0 (fun y hy h => hz ⟨y, hy, h⟩)]
          simp
      have huT : u ∈ T := (mem_insert.1 hu).resolve_left (Ne.symm hwu)
      have iT := ih _ (by omega) T rfl hT huT
      rw [erase_insert_of_ne hwu]
      have hwT : w ∉ T.erase u := fun k => hw (mem_of_mem_erase k)
      by_cases hz : ∃ z ∈ T, G.Adj w z
      swap
      · rw [rec0 (fun z hz' h => hz ⟨z, hz', h⟩),
          BicW.isol G (T.erase u) w x hwT (fun a ha h => hz ⟨a, mem_of_mem_erase ha, h⟩)]
        simp
        exact mul_le_mul_of_nonneg_left iT hx.le
      obtain ⟨z, hz, h⟩ := hz
      rw [rec1 z hz h]
      by_cases hzu : z = u
      · subst hzu
        rw [BicW.isol G (T.erase z) w x hwT (fun a ha haw =>
          ne_of_mem_erase ha (huniq a (mem_of_mem_erase ha) z hz haw h))]
        simp
        have a := mul_le_mul_of_nonneg_left iT hx.le
        have b := nn _ (erase_subset z T)
        linarith
      rw [BicW.leaf G (T.erase u) w z x hwT (mem_erase.2 ⟨hzu, hz⟩) h
        (fun a ha haw => huniq a (mem_of_mem_erase ha) z hz haw h)]
      simp
      have hlt : (T.erase z).card < n := by
        have := card_erase_add_one hz
        omega
      have i2 := ih _ hlt (T.erase z) rfl (sub_forest G hT (erase_subset _ _)) (mem_erase.2 ⟨Ne.symm hzu, huT⟩)
      rw [erase_right_comm] at i2
      have a := mul_le_mul_of_nonneg_left iT hx.le
      linarith
theorem xpart (x : ℝ) (hx : 0 < x) {C : Finset V} {u : V} {t : ℕ} (hC : IsCyc G C t) (hu : u ∈ C) :
    ∀ (n : ℕ) (X : Finset V), X.card = n → RPeel G u C X → ∃ zf : ℝ,
      W G X x = zf + x * W G (X.erase u) x + 2 * om t * W G (X \ C) x ∧
      h0 t * (W G (X \ C) x).re ≤ zf ∧
      zf + x * (W G (X.erase u) x).re ≤ S x (n + 2) + S x t * S x (n + 2 - t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hn hX
    have ht : 3 ≤ t := hC.1
    cases hX with
    | base =>
      have hnt : n = t := by rw [← hn, hC.2.1]
      subst hnt
      refine ⟨2 * S x n, ?_, ?_, ?_⟩
      · rw [sdiff_self, bot_eq_empty, TriCut.W_empty, hC.2.2.1 x hx, TriCut.cyc_path G C n hC u hu x hx, zc, S_rec]
        push_cast
        ring
      · rw [sdiff_self, bot_eq_empty, TriCut.W_empty, Complex.one_re, mul_one]
        unfold h0
        split_ifs with h
        · have := S_even hx (n / 2)
          rw [show 2 * (n / 2) = n by omega] at this
          linarith
        · have := S_nn hx n
          linarith
      · rw [TriCut.cyc_path G C n hC u hu x hx, Complex.ofReal_re, show n + 2 - n = 2 by omega, S_two, S_rec x n]
        linarith
    | @add T w hT hw huniq hnu =>
      have hcard : (insert w T).card = T.card + 1 := card_insert_of_notMem hw
      have hCT : C ⊆ T := BicLeaf.peel_sub (rpeel_peel G hT)
      have htT : t ≤ T.card := hC.2.1 ▸ card_le_card hCT
      have huT : u ∈ T := hCT hu
      have hwu : w ≠ u := fun k => hw (k ▸ huT)
      have hwC : w ∉ C := fun k => hw (hCT k)
      have hn1 : n = T.card + 1 := by omega
      obtain ⟨zf, e, l, up⟩ := ih T.card (by omega) T rfl hT
      have hwTu : w ∉ T.erase u := fun k => hw (mem_of_mem_erase k)
      have hwTC : w ∉ T \ C := fun k => hw (mem_sdiff.1 k).1
      rw [erase_insert_of_ne hwu, insert_sdiff_of_notMem T hwC, hn1]
      have rS : S x (T.card + 1 + 2) = x * S x (T.card + 2) + S x (T.card + 1) := S_rec x (T.card + 1)
      have rS' : S x (T.card + 1 + 2 - t) = x * S x (T.card + 2 - t) + S x (T.card + 1 - t) := by
        rw [show T.card + 1 + 2 - t = (T.card - t + 1) + 2 by omega, S_rec,
          show T.card - t + 1 + 1 = T.card + 2 - t by omega, show T.card - t + 1 = T.card + 1 - t by omega]
      have hSt := S_nn hx t
      have mono := mul_nonneg hSt (S_nn hx (T.card + 1 - t))
      by_cases hz : ∃ z ∈ T, G.Adj w z
      swap
      · refine ⟨x * zf, ?_, ?_, ?_⟩
        · rw [BicW.isol G T w x hw (fun a ha h => hz ⟨a, ha, h⟩),
            BicW.isol G (T.erase u) w x hwTu (fun a ha h => hz ⟨a, mem_of_mem_erase ha, h⟩),
            BicW.isol G (T \ C) w x hwTC (fun a ha h => hz ⟨a, (mem_sdiff.1 ha).1, h⟩), e]
          push_cast
          ring
        · rw [BicW.isol G (T \ C) w x hwTC (fun a ha h => hz ⟨a, (mem_sdiff.1 ha).1, h⟩),
            Complex.re_ofReal_mul]
          have := mul_le_mul_of_nonneg_left l hx.le
          linarith
        · rw [BicW.isol G (T.erase u) w x hwTu (fun a ha h => hz ⟨a, mem_of_mem_erase ha, h⟩),
            Complex.re_ofReal_mul, rS, rS']
          have := mul_le_mul_of_nonneg_left up hx.le
          have := S_nn hx (T.card + 1)
          linarith
      obtain ⟨z, hz, h⟩ := hz
      have huq : ∀ a ∈ T, G.Adj w a → a = z := fun a ha haw => huniq a ha z hz haw h
      have hzu : z ≠ u := fun k => hnu (k ▸ h)
      have e1 := BicW.leaf G T w z x hw hz h huq
      have e2 := BicW.leaf G (T.erase u) w z x hwTu (mem_erase.2 ⟨hzu, hz⟩) h
        (fun a ha => huq a (mem_of_mem_erase ha))
      have hlt : (T.erase z).card < n := by
        have := card_erase_add_one hz
        omega
      have hm : (T.erase z).card + 1 = T.card := card_erase_add_one hz
      by_cases hzC : z ∈ C
      · have e3 : W G (insert w (T \ C)) x = x * W G (T \ C) x :=
          BicW.isol G (T \ C) w x hwTC (fun a ha haw =>
            (mem_sdiff.1 ha).2 (huq a (mem_sdiff.1 ha).1 haw ▸ hzC))
        have hF : Peel G ∅ (T.erase z) := by
          have a := BicW.peelSub G (rpeel_peel G hT) (T.erase z) (erase_subset _ _)
          rw [BicLeaf.inter_erase hCT] at a
          exact BicW.peelTrans G (hC.2.2.2 z hzC) a
        have F := forest_real G x hx _ hF
        have huz : u ∈ T.erase z := mem_erase.2 ⟨Ne.symm hzu, huT⟩
        have Fr := froot G x hx u _ _ rfl hF huz
        have F' := forest_real G x hx _ (sub_forest G hF (erase_subset u _))
        rw [erase_right_comm] at Fr F'
        set a := (W G (T.erase z) x).re with ha
        set b := (W G ((T.erase u).erase z) x).re with hb
        refine ⟨x * zf + (a - x * b), ?_, ?_, ?_⟩
        · rw [e1, e2, e3, e, F.1, F'.1]
          push_cast
          ring
        · rw [e3, Complex.re_ofReal_mul]
          have := mul_le_mul_of_nonneg_left l hx.le
          linarith
        · rw [e2, Complex.add_re, Complex.re_ofReal_mul, ← hb, rS, rS']
          have h1 := mul_le_mul_of_nonneg_left up hx.le
          have h2 : a ≤ S x (T.card + 1) := by
            have := F.2.2
            rwa [show (T.erase z).card + 2 = T.card + 1 by omega] at this
          have h3 := mul_nonneg hSt (mul_nonneg hx.le (S_nn hx (T.card + 1)))
          linarith
      · have hCz : C ⊆ T.erase z := subset_erase.2 ⟨hCT, hzC⟩
        obtain ⟨zf', e', l', up'⟩ := ih (T.erase z).card hlt (T.erase z) rfl
          (rpeel_sub G hT _ (erase_subset _ _) hCz)
        have e3 := BicW.leaf G (T \ C) w z x hwTC (mem_sdiff.2 ⟨hz, hzC⟩) h
          (fun a ha => huq a (mem_sdiff.1 ha).1)
        have s1 : (T \ C).erase z = T.erase z \ C := by rw [erase_sdiff_comm]
        have s2 : (T.erase u).erase z = (T.erase z).erase u := erase_right_comm
        rw [s1] at e3
        rw [s2] at e2
        rw [show (T.erase z).card + 2 = T.card + 1 by omega] at up'
        refine ⟨x * zf + zf', ?_, ?_, ?_⟩
        · rw [e1, e2, e3, e, e']
          push_cast
          ring
        · rw [e3, Complex.add_re, Complex.re_ofReal_mul]
          have := mul_le_mul_of_nonneg_left l hx.le
          linarith
        · rw [e2, Complex.add_re, Complex.re_ofReal_mul, rS, rS']
          have := mul_le_mul_of_nonneg_left up hx.le
          linarith
def Sub (x : ℝ) (A D : ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ m j, k ≤ m → S x (j + 2) * D m ≤ D (m + j)) ∧ (∀ m, k ≤ m → D m ≤ A m)
theorem shift_of_good {x : ℝ} (hx : 0 < x) {c : ℕ} {A : ℕ → ℝ} (g : Good x c A) (nn : ∀ m, c ≤ m + 1 → 0 ≤ A m)
    (m : ℕ) (hm : c ≤ m + 1) : ∀ j, A (m + 1 + j) = S x (j + 2) * A (m + 1) + S x (j + 1) * A m := by
  have key : ∀ j, A (m + 1 + j) = S x (j + 2) * A (m + 1) + S x (j + 1) * A m ∧
      A (m + 1 + (j + 1)) = S x (j + 3) * A (m + 1) + S x (j + 2) * A m := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [S], ?_⟩
      rw [show m + 1 + (0 + 1) = m + 2 by omega, g.1 m hm]
      simp [S]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + 1 + (j + 1 + 1) = (m + 1 + j) + 2 by omega, g.1 (m + 1 + j) (by omega),
        show m + 1 + j + 1 = m + 1 + (j + 1) by omega, ih.1, ih.2,
        show j + 1 + 3 = (j + 2) + 2 by omega, S_rec x (j + 2),
        show S x (j + 1 + 2) = x * S x (j + 2) + S x (j + 1) from S_rec x (j + 1)]
      ring
  exact fun j => (key j).1
theorem sub_self {x : ℝ} (hx : 0 < x) {c k : ℕ} {A : ℕ → ℝ} (g : Good x c A) (nn : ∀ m, c ≤ m + 1 → 0 ≤ A m)
    (hk : c ≤ k) (hk1 : 1 ≤ k) : Sub x A A k := by
  refine ⟨fun m j hm => ?_, fun _ _ => le_rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  rw [shift_of_good hx g nn i (by omega) j]
  have := mul_nonneg (S_nn hx (j + 1)) (nn i (by omega))
  linarith
theorem shift_S {x : ℝ} (hx : 0 < x) (k m j : ℕ) (h : k ≤ m + 1) :
    S x (j + 2) * S x (m + 2 - k) ≤ S x (m + j + 2 - k) := by
  have := S_mul hx (show 1 ≤ j + 2 by omega) (show 1 ≤ m + 2 - k by omega)
  rwa [show j + 2 + (m + 2 - k) - 2 = m + j + 2 - k by omega] at this
theorem sides (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} {t : ℕ} (hE : EndCyc G C R K0 u t)
    (hP : Peel G (C ∪ R) T) : ∃ (Y : Finset V) (p m zf : ℝ) (k : ℕ), Peel G K0 Y ∧ u ∈ Y ∧ t ≤ k ∧
      T.card + 1 = k + Y.card ∧
      W G T x = (zf + 2 * om t * m) * W G (Y.erase u) x + p * W G Y x ∧
      0 ≤ p ∧ p ≤ S x (k + 1) ∧ 0 ≤ m ∧ m ≤ S x (k + 2 - t) ∧ h0 t * m ≤ zf ∧
      zf + x * p ≤ S x (k + 2) + S x t * S x (k + 2 - t) := by
  obtain ⟨hC, hCR, he, hR⟩ := hE
  obtain ⟨X, Y, rfl, hI, hXY, hX, hY⟩ := split G hCR he hP
  have huI : u ∈ X ∩ Y := by rw [hI]; exact mem_singleton_self u
  have huX := (mem_inter.1 huI).1
  have huY := (mem_inter.1 huI).2
  have huC : u ∈ C := by
    have : u ∈ C ∩ R := by rw [hCR]; exact mem_singleton_self u
    exact (mem_inter.1 this).1
  have hCX : C ⊆ X := BicLeaf.peel_sub (rpeel_peel G hX)
  have htX : t ≤ X.card := hC.2.1 ▸ card_le_card hCX
  have ht := hC.1
  have hPu : Peel G ∅ (X.erase u) := by
    have a := BicW.peelSub G (rpeel_peel G hX) (X.erase u) (erase_subset _ _)
    rw [BicLeaf.inter_erase hCX] at a
    exact BicW.peelTrans G (hC.2.2.2 u huC) a
  have hPm : Peel G ∅ (X \ C) := by
    have a := BicW.peelSub G (rpeel_peel G hX) (X \ C) sdiff_subset
    rwa [inter_sdiff_self] at a
  have Fp := forest_real G x hx _ hPu
  have Fm := forest_real G x hx _ hPm
  obtain ⟨zf, e, l, up⟩ := xpart G x hx hC huC X.card X rfl hX
  have c1 : (X.erase u).card + 2 = X.card + 1 := by
    have := card_erase_add_one huX
    omega
  have c2 : (X \ C).card + 2 = X.card + 2 - t := by
    have := card_sdiff_add_card_eq_card hCX
    have := hC.2.1
    omega
  refine ⟨Y, (W G (X.erase u) x).re, (W G (X \ C) x).re, zf, X.card, BicW.peelTrans G hR hY, huY, htX, ?_, ?_,
    Fp.2.1, c1 ▸ Fp.2.2, Fm.2.1, c2 ▸ Fm.2.2, l, up⟩
  · have := card_union_add_card_inter X Y
    rw [hI, card_singleton] at this
    exact this
  · rw [TriCut.glue G X Y u x hI hXY, e, ← Fp.1, ← Fm.1]
    ring
theorem combine {x p m zf α β γ δ D E Aq Bq : ℝ} {t k : ℕ} (hx : 0 < x)
    (h1 : |α| ≤ Aq) (h2 : |β| ≤ Bq) (h3 : |γ| ≤ D) (h4 : |δ| ≤ E)
    (hp : 0 ≤ p) (hp' : p ≤ S x (k + 1)) (hm : 0 ≤ m) (hm' : m ≤ S x (k + 2 - t)) (hl : h0 t * m ≤ zf)
    (up : zf + x * p ≤ S x (k + 2) + S x t * S x (k + 2 - t)) (hD : x * D ≤ Aq) (hE : x * E ≤ Bq) (hk : 1 ≤ k) :
    |((zf : ℂ) + 2 * om t * m).re| ≤ zf + f2 t * m ∧ |((zf : ℂ) + 2 * om t * m).im| = g2 t * m ∧ 0 ≤ zf ∧
    (zf + f2 t * m) * D + p * Aq ≤ S x (k + 1) * Aq + S x k * D + (S x t + f2 t) * (S x (k + 2 - t) * D) ∧
    (zf + f2 t * m) * E + p * Bq ≤ S x (k + 1) * Bq + S x k * E + (S x t + f2 t) * (S x (k + 2 - t) * E) ∧
    g2 t * m * E ≤ g2 t * (S x (k + 2 - t) * E) ∧ g2 t * m * D ≤ g2 t * (S x (k + 2 - t) * D) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h3
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h4
  have h0m := mul_nonneg (h0_nn t) hm
  have f2m := mul_nonneg (f2_nn t) hm
  have zf0 : 0 ≤ zf := h0m.trans hl
  have rec_k : S x (k + 2) = x * S x (k + 1) + S x k := S_rec x k
  have main : ∀ D Aq : ℝ, 0 ≤ D → x * D ≤ Aq →
      (zf + f2 t * m) * D + p * Aq ≤ S x (k + 1) * Aq + S x k * D + (S x t + f2 t) * (S x (k + 2 - t) * D) := by
    intro D Aq hD0 hD
    have a := mul_le_mul_of_nonneg_right hp' (sub_nonneg.2 hD)
    have b := mul_le_mul_of_nonneg_right up hD0
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hD0) (f2_nn t)
    rw [rec_k] at b
    linear_combination a + b + c
  refine ⟨?_, ?_, zf0, main D Aq hD0 hD, main E Bq hE0 hE, ?_, ?_⟩
  · have e : ((zf : ℂ) + 2 * om t * m).re = zf + (f2 t - h0 t) * m := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.mul_re, om_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [e, abs_le]
    constructor <;> nlinarith
  · have e : ((zf : ℂ) + 2 * om t * m).im = 2 * (om t).im * m := by simp [Complex.mul_im]
    rw [e, abs_mul, abs_mul, abs_two, om_im, abs_of_nonneg hm]
    ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hE0) (g2_nn t)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hD0) (g2_nn t)
theorem re_le (Z a b : ℂ) (p : ℝ) (hp : 0 ≤ p) :
    |(Z * a + p * b).re| ≤ |Z.re| * |a.re| + |Z.im| * |a.im| + p * |b.re| ∧
    |(Z * a + p * b).im| ≤ |Z.re| * |a.im| + |Z.im| * |a.re| + p * |b.im| := by
  constructor
  · rw [Complex.add_re, Complex.mul_re, Complex.re_ofReal_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
    · rw [abs_mul, abs_of_nonneg hp]
  · rw [Complex.add_im, Complex.mul_im, Complex.im_ofReal_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
    · rw [abs_mul, abs_of_nonneg hp]
theorem main (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} {t : ℕ} (hE : EndCyc G C R K0 u t)
    (hP : Peel G (C ∪ R) T) {c : ℕ} (hc : c ≤ K0.card) (hc1 : 2 ≤ c) {A B : ℕ → ℝ}
    (gA : Good x c A) (gB : Good x c B) (nA : ∀ m, c ≤ m + 1 → 0 ≤ A m) (nB : ∀ m, c ≤ m + 1 → 0 ≤ B m)
    (hY : ∀ U, Peel G K0 U → |(W G U x).re| ≤ A U.card ∧ |(W G U x).im| ≤ B U.card)
    (hdel : ∀ z ∈ K0, ∀ U, Peel G (K0.erase z) U → ∃ D E : ℕ → ℝ, |(W G U x).re| ≤ D U.card ∧
      |(W G U x).im| ≤ E U.card ∧ Sub x A D U.card ∧ Sub x B E U.card) :
    |(W G T x).re| ≤ A T.card + zp x t * A (T.card - t) + g2 t * B (T.card - t) ∧
    |(W G T x).im| ≤ B T.card + zp x t * B (T.card - t) + g2 t * A (T.card - t) := by
  have ht := hE.1.1
  obtain ⟨Y, p, m, zf, k, hY', huY, htk, hcard, e, hp, hp', hm, hm', hl, up⟩ := sides G x hx hE hP
  have hq : K0.card ≤ Y.card := card_le_card (BicLeaf.peel_sub hY')
  have hV : (Y.erase u).card + 1 = Y.card := card_erase_add_one huY
  set q := (Y.erase u).card with hqd
  have hPV : Peel G (K0.erase u) (Y.erase u) := by
    have a := BicW.peelSub G hY' (Y.erase u) (erase_subset _ _)
    rwa [BicLeaf.inter_erase (BicLeaf.peel_sub hY')] at a
  have V' : ∃ D E : ℕ → ℝ, |(W G (Y.erase u) x).re| ≤ D q ∧ |(W G (Y.erase u) x).im| ≤ E q ∧
      Sub x A D q ∧ Sub x B E q := by
    by_cases huK : u ∈ K0
    · exact hdel u huK _ hPV
    · rw [erase_eq_of_notMem huK] at hPV
      have h1 : K0.card ≤ q := card_le_card (BicLeaf.peel_sub hPV)
      exact ⟨A, B, (hY _ hPV).1, (hY _ hPV).2, sub_self hx gA nA (by omega) (by omega),
        sub_self hx gB nB (by omega) (by omega)⟩
  obtain ⟨D, E, vr, vi, sD, sE⟩ := V'
  have W' := hY Y hY'
  have eq : Y.card = q + 1 := hV.symm
  have hxS : S x (1 + 2) = x := by simp [S]
  have hD : x * D q ≤ A Y.card := by
    have a := sD.1 q 1 le_rfl
    rw [hxS] at a
    exact a.trans (eq ▸ sD.2 _ (by omega))
  have hE' : x * E q ≤ B Y.card := by
    have a := sE.1 q 1 le_rfl
    rw [hxS] at a
    exact a.trans (eq ▸ sE.2 _ (by omega))
  have K := combine hx W'.1 W'.2 vr vi hp hp' hm hm' hl up hD hE' (by omega)
  obtain ⟨zr, zi, zf0, mA, mB, gE, gD⟩ := K
  have hn : T.card = q + 1 + (k - 1) := by omega
  have hnt : T.card - t = q + (k - t) := by omega
  have hrec : ∀ (A : ℕ → ℝ) (g : Good x c A), (∀ m, c ≤ m + 1 → 0 ≤ A m) →
      A T.card = S x (k + 1) * A Y.card + S x k * A q := by
    intro A g nn
    rw [hn, shift_of_good hx g nn q (by omega), eq, show k - 1 + 2 = k + 1 by omega,
      show k - 1 + 1 = k by omega]
  have sh : ∀ (A D : ℕ → ℝ), Sub x A D q → S x (k + 2 - t) * D q ≤ D (T.card - t) ∧ D (T.card - t) ≤ A (T.card - t) := by
    intro A D s
    have a := s.1 q (k - t) le_rfl
    rw [show k - t + 2 = k + 2 - t by omega, ← hnt] at a
    exact ⟨a, s.2 _ (by omega)⟩
  have tail : ∀ (A D : ℕ → ℝ), Sub x A D q → S x k * D q ≤ S x k * A q ∧
      (S x t + f2 t) * (S x (k + 2 - t) * D q) ≤ zp x t * A (T.card - t) ∧
      g2 t * (S x (k + 2 - t) * D q) ≤ g2 t * A (T.card - t) := by
    intro A D s
    have a := sh A D s
    exact ⟨mul_le_mul_of_nonneg_left (s.2 _ le_rfl) (S_nn hx k),
      mul_le_mul_of_nonneg_left (a.1.trans a.2) (zp_nn hx t),
      mul_le_mul_of_nonneg_left (a.1.trans a.2) (g2_nn t)⟩
  have tA := tail A D sD
  have tB := tail B E sE
  have R' := re_le ((zf : ℂ) + 2 * om t * m) (W G (Y.erase u) x) (W G Y x) p hp
  rw [← e] at R'
  have f2m := mul_nonneg (f2_nn t) hm
  have g2m := mul_nonneg (g2_nn t) hm
  have D0 : 0 ≤ D q := (abs_nonneg _).trans vr
  have E0 : 0 ≤ E q := (abs_nonneg _).trans vi
  have zz : 0 ≤ zf + f2 t * m := add_nonneg zf0 f2m
  constructor
  · have a := mul_le_mul zr vr (abs_nonneg _) zz
    have b := mul_le_mul_of_nonneg_left vi g2m
    have d := mul_le_mul_of_nonneg_left W'.1 hp
    rw [← zi] at b gE
    rw [hrec A gA nA]
    linarith [R'.1, tA.1, tA.2.1, tB.2.2]
  · have a := mul_le_mul zr vi (abs_nonneg _) zz
    have b := mul_le_mul_of_nonneg_left vr g2m
    have d := mul_le_mul_of_nonneg_left W'.2 hp
    rw [← zi] at b gD
    rw [hrec B gB nB]
    linarith [R'.2, tB.1, tB.2.1, tA.2.2]
theorem sub_forest_S {x : ℝ} (hx : 0 < x) {A : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (h : ∀ m, k ≤ m → S x (m + 2) ≤ A m) :
    Sub x A (fun m => S x (m + 2)) k := by
  refine ⟨fun m j _ => ?_, h⟩
  have := shift_S hx 0 m j (by omega)
  simpa using this
theorem sub_zero {x : ℝ} {A : ℕ → ℝ} {k : ℕ} (h : ∀ m, k ≤ m → 0 ≤ A m) : Sub x A (fun _ => 0) k :=
  ⟨fun _ _ _ => by simp, h⟩
theorem sub_cyc {x : ℝ} (hx : 0 < x) {A : ℕ → ℝ} {k l : ℕ} (hk : l ≤ k + 1)
    (h : ∀ m, k ≤ m → S x (m + 2) + zp x l * S x (m + 2 - l) ≤ A m) :
    Sub x A (fun m => S x (m + 2) + zp x l * S x (m + 2 - l)) k := by
  refine ⟨fun m j hm => ?_, h⟩
  have a := shift_S hx 0 m j (by omega)
  have b := mul_le_mul_of_nonneg_left (shift_S hx l m j (by omega)) (zp_nn hx l)
  simp only [Nat.sub_zero] at a
  linear_combination a + b
theorem sub_cycB {x : ℝ} (hx : 0 < x) {A : ℕ → ℝ} {k l : ℕ} (hk : l ≤ k + 1)
    (h : ∀ m, k ≤ m → g2 l * S x (m + 2 - l) ≤ A m) : Sub x A (fun m => g2 l * S x (m + 2 - l)) k := by
  refine ⟨fun m j hm => ?_, h⟩
  have b := mul_le_mul_of_nonneg_left (shift_S hx l m j (by omega)) (g2_nn l)
  linear_combination b
theorem thA_nn {x : ℝ} (hx : 0 < x) (a b c m : ℕ) : 0 ≤ thA a b c m x :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (S_nn hx _) (mul_nonneg (S_nn hx _) (S_nn hx _)))
    (S_nn hx _)) (mul_nonneg (f2_nn _) (S_nn hx _))) (mul_nonneg (f2_nn _) (S_nn hx _)))
    (mul_nonneg (f2_nn _) (S_nn hx _))
theorem thB_nn {x : ℝ} (hx : 0 < x) (a b c m : ℕ) : 0 ≤ thB a b c m x :=
  add_nonneg (add_nonneg (mul_nonneg (g2_nn _) (S_nn hx _)) (mul_nonneg (g2_nn _) (S_nn hx _)))
    (mul_nonneg (g2_nn _) (S_nn hx _))
theorem good_thA {x : ℝ} (hx : 0 < x) {a b c k : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (hk : b + c ≤ k + 1) (hk1 : 1 ≤ k) :
    Good x k (fun n => thA a b c n x) := by
  unfold thA
  exact (((((good_S hx 2 0 (by omega)).add ((good_S hx 2 (a + b) (by omega)).mul (S_nn hx _))).add
    (good_S hx 0 0 (by omega))).add ((good_S hx 2 (a + b) (by omega)).mul (f2_nn _))).add
    ((good_S hx 2 (a + c) (by omega)).mul (f2_nn _))).add ((good_S hx 2 (b + c) (by omega)).mul (f2_nn _))
theorem good_thB {x : ℝ} (hx : 0 < x) {a b c k : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (hk : b + c ≤ k + 1) (hk1 : 1 ≤ k) :
    Good x k (fun n => thB a b c n x) := by
  unfold thB
  exact (((good_S hx 2 (a + b) (by omega)).mul (g2_nn _)).add ((good_S hx 2 (a + c) (by omega)).mul (g2_nn _))).add
    ((good_S hx 2 (b + c) (by omega)).mul (g2_nn _))
theorem forest_le_thA {x : ℝ} (hx : 0 < x) (a b c m : ℕ) : S x (m + 2) ≤ thA a b c m x := by
  unfold thA
  have p1 := mul_nonneg (S_nn hx (a + b)) (S_nn hx (m + 2 - (a + b)))
  have p2 := S_nn hx m
  have q1 := mul_nonneg (f2_nn (a + b)) (S_nn hx (m + 2 - (a + b)))
  have q2 := mul_nonneg (f2_nn (a + c)) (S_nn hx (m + 2 - (a + c)))
  have q3 := mul_nonneg (f2_nn (b + c)) (S_nn hx (m + 2 - (b + c)))
  linarith
theorem cyc_le_thA {x : ℝ} (hx : 0 < x) {a b c m l : ℕ} (hl : l = a + b ∨ l = a + c ∨ l = b + c)
    (hl1 : 1 ≤ l) (hm : l ≤ m + 1) : S x (m + 2) + zp x l * S x (m + 2 - l) ≤ thA a b c m x := by
  have p1 := mul_nonneg (S_nn hx (a + b)) (S_nn hx (m + 2 - (a + b)))
  have p2 := S_nn hx m
  have q1 := mul_nonneg (f2_nn (a + b)) (S_nn hx (m + 2 - (a + b)))
  have q2 := mul_nonneg (f2_nn (a + c)) (S_nn hx (m + 2 - (a + c)))
  have q3 := mul_nonneg (f2_nn (b + c)) (S_nn hx (m + 2 - (b + c)))
  have s := S_mul hx (show 1 ≤ l by omega) (show 1 ≤ m + 2 - l by omega)
  rw [show l + (m + 2 - l) - 2 = m by omega] at s
  unfold thA zp
  rcases hl with rfl | rfl | rfl <;> linarith
theorem cyc_le_thB {x : ℝ} (hx : 0 < x) {a b c m l : ℕ} (hl : l = a + b ∨ l = a + c ∨ l = b + c) :
    g2 l * S x (m + 2 - l) ≤ thB a b c m x := by
  have q1 := mul_nonneg (g2_nn (a + b)) (S_nn hx (m + 2 - (a + b)))
  have q2 := mul_nonneg (g2_nn (a + c)) (S_nn hx (m + 2 - (a + c)))
  have q3 := mul_nonneg (g2_nn (b + c)) (S_nn hx (m + 2 - (b + c)))
  unfold thB
  rcases hl with rfl | rfl | rfl <;> linarith
theorem th_del (x : ℝ) (hx : 0 < x) {K0 : Finset V} {a b c : ℕ} (hK : IsTheta G K0 a b c) {A B : ℕ → ℝ}
    (hf : ∀ m, a + b + c ≤ m + 2 → S x (m + 2) ≤ A m) (hB : ∀ m, a + b + c ≤ m + 2 → 0 ≤ B m)
    (hA : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) → ∀ m, a + b + c ≤ m + 2 →
      S x (m + 2) + zp x l * S x (m + 2 - l) ≤ A m ∧ g2 l * S x (m + 2 - l) ≤ B m) :
    ∀ z ∈ K0, ∀ U, Peel G (K0.erase z) U → ∃ D E : ℕ → ℝ, |(W G U x).re| ≤ D U.card ∧
      |(W G U x).im| ≤ E U.card ∧ Sub x A D U.card ∧ Sub x B E U.card := by
  obtain ⟨ha, hab, hbc, hb, hcard, _, hdel⟩ := hK
  intro z hz U hU
  have hc : a + b + c ≤ U.card + 2 := by
    have := card_le_card (BicLeaf.peel_sub hU)
    rw [card_erase_of_mem hz] at this
    omega
  have hT := BicW.peelTransI
  rcases hdel z hz with h | ⟨C', l, hl, hC', h⟩
  · have hF := hT V G _ _ _ h hU
    have F := forest_real G x hx U hF
    have F0 := BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx U hF
    refine ⟨fun m => S x (m + 2), fun _ => 0, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg F.2.1]; exact F.2.2
    · rw [F0.2.2, abs_zero]
    · exact sub_forest_S hx (by omega) (fun m hm => hf m (by omega))
    · exact sub_zero (fun m hm => hB m (by omega))
  · have h' := hT V G _ _ _ h hU
    have F := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI hT x hx C' l hC' U h'
    have hlU : l ≤ U.card := hC'.2.1 ▸ card_le_card (BicLeaf.peel_sub h')
    refine ⟨fun m => S x (m + 2) + zp x l * S x (m + 2 - l), fun m => g2 l * S x (m + 2 - l), ?_, F.2.2, ?_, ?_⟩
    · rw [abs_of_nonneg F.1]; exact F.2.1
    · exact sub_cyc hx (by omega) (fun m hm => (hA l hl m (by omega)).1)
    · exact sub_cycB hx (by omega) (fun m hm => (hA l hl m (by omega)).2)
theorem th_plain (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} {a b c t : ℕ} (hE : EndCyc G C R K0 u t)
    (hK : IsTheta G K0 a b c) (hP : Peel G (C ∪ R) T) :
    |(W G T x).re| ≤ cA (thA a b c) (thB a b c) t T.card x ∧ |(W G T x).im| ≤ cB (thA a b c) (thB a b c) t T.card x := by
  have h := hK
  obtain ⟨ha, hab, hbc, hb, hcard, _, _⟩ := h
  have th := BicLeaf.lTheta BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI
  exact main G x hx hE hP (c := K0.card) le_rfl (by omega)
    (A := fun n => thA a b c n x) (B := fun n => thB a b c n x)
    (good_thA hx hab hbc (by omega) (by omega)) (good_thB hx hab hbc (by omega) (by omega))
    (fun m _ => thA_nn hx a b c m) (fun m _ => thB_nn hx a b c m)
    (fun U hU => th V G K0 U a b c hK hU x hx)
    (th_del G x hx hK (fun m _ => forest_le_thA hx a b c m) (fun m _ => thB_nn hx a b c m)
      (fun l hl m hm => ⟨cyc_le_thA hx hl (by omega) (by omega), cyc_le_thB hx hl⟩))
theorem th_exc (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} {a b c t n0 : ℕ} {p q pB qB : ℝ}
    (hE : EndCyc G C R K0 u t) (hK : IsTheta G K0 a b c) (hP : Peel G (C ∪ R) T) (hX : Exc a b c)
    (hn0 : a + b + c = n0 + 1) (hn2 : 2 ≤ n0) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpB : 0 ≤ pB) (hqB : 0 ≤ qB)
    (eA_eq : ∀ n, n0 ≤ n + 1 → eA a b c n x = BicLeaf.cmp x p q n0 n)
    (eB_eq : ∀ n, n0 ≤ n + 1 → eB a b c n x = BicLeaf.cmp x pB qB n0 n)
    (cyc : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) →
      S x (n0 + 1) + zp x l * S x (n0 + 1 - l) ≤ p ∧ S x (n0 + 2) + zp x l * S x (n0 + 2 - l) ≤ q ∧
      g2 l * S x (n0 + 1 - l) ≤ pB ∧ g2 l * S x (n0 + 2 - l) ≤ qB) :
    |(W G T x).re| ≤ cA (eA a b c) (eB a b c) t T.card x ∧ |(W G T x).im| ≤ cB (eA a b c) (eB a b c) t T.card x := by
  have h := hK
  obtain ⟨ha, hab, hbc, hb, hcard, _, _⟩ := h
  have e : K0.card = n0 := by omega
  have tx := BicLeaf.lThetaX BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI
  have good : ∀ (f : ℕ → ℝ) (p q : ℝ), 0 ≤ p → 0 ≤ q → (∀ n, n0 ≤ n + 1 → f n = BicLeaf.cmp x p q n0 n) →
      Good x n0 f ∧ ∀ m, n0 ≤ m + 1 → 0 ≤ f m := by
    intro f p q hp hq hf
    have g := BicLeaf.good_cmp hx hp hq n0
    refine ⟨⟨fun n hn => ?_, fun n hn => ?_⟩, fun m hm => ?_⟩
    · rw [hf (n + 2) (by omega), hf (n + 1) (by omega), hf n hn]
      exact g.1 n hn
    · rw [hf n (by omega), hf (n + 1) (by omega)]
      exact g.2 n hn
    · rw [hf m hm]
      exact add_nonneg (mul_nonneg hq (S_nn hx _)) (mul_nonneg hp (S_nn hx _))
  have gA := good _ p q hp hq eA_eq
  have gB := good _ pB qB hpB hqB eB_eq
  have dom : ∀ l, (l = a + b ∨ l = a + c ∨ l = b + c) → ∀ m, a + b + c ≤ m + 2 →
      S x (m + 2) + zp x l * S x (m + 2 - l) ≤ eA a b c m x ∧ g2 l * S x (m + 2 - l) ≤ eB a b c m x := by
    intro l hl m hm
    have c' := cyc l hl
    rw [eA_eq m (by omega), eB_eq m (by omega)]
    constructor
    · have := cmp_dom hx (show 1 ≤ n0 by omega) hp hq 2 2 l 1 (zp x l) 0 (by omega) (by omega)
        (by rw [one_mul, show n0 - 1 + 2 - 0 = n0 + 1 by omega, show n0 - 1 + 2 - l = n0 + 1 - l by omega]; exact c'.1)
        (by rw [one_mul, Nat.sub_zero]; exact c'.2.1) zero_le_one (zp_nn hx l) m (by omega)
      rwa [one_mul, Nat.sub_zero] at this
    · have := cmp_dom hx (show 1 ≤ n0 by omega) hpB hqB 2 2 l 0 (g2 l) 0 (by omega) (by omega)
        (by rw [zero_mul, zero_add, show n0 - 1 + 2 - l = n0 + 1 - l by omega]; exact c'.2.2.1)
        (by rw [zero_mul, zero_add]; exact c'.2.2.2) le_rfl (g2_nn l) m (by omega)
      rwa [zero_mul, zero_add] at this
  refine main G x hx hE hP (c := n0) (by omega) hn2
    (A := fun n => eA a b c n x) (B := fun n => eB a b c n x) gA.1 gB.1 gA.2 gB.2 ?_
    (th_del G x hx hK (fun m hm => ?_) (fun m hm => gB.2 m (by omega)) dom)
  · intro U hU
    have hUc : n0 ≤ U.card := e ▸ card_le_card (BicLeaf.peel_sub hU)
    have ne : U.card + 2 ≠ a + b + c := by omega
    have := tx V G K0 U a b c hK hX hU x hx
    simp only [eA, eB, if_neg ne]
    exact this
  · have a1 := (dom (a + b) (Or.inl rfl) m hm).1
    have := mul_nonneg (zp_nn hx (a + b)) (S_nn hx (m + 2 - (a + b)))
    linarith
theorem eA_cmp {a b c n0 : ℕ} {x p q : ℝ} (h : a + b + c = n0 + 1)
    (hu : exU a b c x = p) (hv : ∀ n, n0 ≤ n → exA a b c n x = BicLeaf.cmp x p q n0 n) (n : ℕ) (hn : n0 ≤ n + 1) :
    eA a b c n x = BicLeaf.cmp x p q n0 n := by
  unfold eA
  split_ifs with h'
  · rw [hu]
    unfold BicLeaf.cmp
    rw [show n + 2 - n0 = 1 by omega, show n + 1 - n0 = 0 by omega]
    simp [S]
  · exact hv n (by omega)
theorem eB_cmp {a b c n0 : ℕ} {x p q : ℝ} (h : a + b + c = n0 + 1)
    (hu : g2 (a + b) = p) (hv : ∀ n, n0 ≤ n → exB a b c n x = BicLeaf.cmp x p q n0 n) (n : ℕ) (hn : n0 ≤ n + 1) :
    eB a b c n x = BicLeaf.cmp x p q n0 n := by
  unfold eB
  split_ifs with h'
  · rw [hu]
    unfold BicLeaf.cmp
    rw [show n + 2 - n0 = 1 by omega, show n + 1 - n0 = 0 by omega]
    simp [S]
  · exact hv n (by omega)
theorem cmp_zero (x : ℝ) (n0 n : ℕ) : BicLeaf.cmp x 0 0 n0 n = 0 := by simp [BicLeaf.cmp]
theorem th_five (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} {a b c t : ℕ}
    (hE : EndCyc G C R K0 u t) (hK : IsTheta G K0 a b c) (hP : Peel G (C ∪ R) T) (hX : Exc a b c) :
    |(W G T x).re| ≤ cA (eA a b c) (eB a b c) t T.card x ∧ |(W G T x).im| ≤ cB (eA a b c) (eB a b c) t T.card x := by
  have p : ∀ k : ℕ, 0 ≤ x ^ k := fun k => pow_nonneg hx.le k
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p7 := p 7
  have p8 := p 8
  have p9 := p 9
  have p10 := p 10
  rw [pow_one] at p1
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  have hX' := hX
  rcases hX with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine th_exc G x hx (n0 := 4) (p := x ^ 3 + 3 * x) (q := x ^ 4 + 5 * x ^ 2 + 2) (pB := 2) (qB := 4 * x)
      hE hK hP hX' rfl (by omega) (by positivity) (by positivity) (by positivity) (by positivity)
      (eA_cmp rfl rfl (fun n hn => (fibc_cmp hn).symm)) (eB_cmp rfl (by norm_num [g2]) (fun n hn => (fibc_cmp hn).symm)) ?_
    intro l hl
    have hl' : l = 3 ∨ l = 4 := by omega
    rcases hl' with rfl | rfl <;>
      norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6] <;>
      (repeat' apply And.intro) <;> linarith
  · refine th_exc G x hx (n0 := 10) (p := x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x)
      (q := x ^ 10 + 11 * x ^ 8 + 41 * x ^ 6 + 65 * x ^ 4 + 43 * x ^ 2 + 9) (pB := 0) (qB := 0)
      hE hK hP hX' rfl (by omega) (by positivity) (by positivity) le_rfl le_rfl
      (eA_cmp rfl rfl (fun n hn => (fibc_cmp hn).symm))
      (eB_cmp rfl (by norm_num [g2]) (fun n _ => (cmp_zero x 10 n).symm)) ?_
    intro l hl
    have hl' : l = 6 ∨ l = 10 := by omega
    rcases hl' with rfl | rfl <;>
      norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11, s12] <;>
      (repeat' apply And.intro) <;> linarith
  · refine th_exc G x hx (n0 := 7) (p := x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4)
      (q := x ^ 7 + 8 * x ^ 5 + 15 * x ^ 3 + 8 * x) (pB := 0) (qB := 0)
      hE hK hP hX' rfl (by omega) (by positivity) (by positivity) le_rfl le_rfl
      (eA_cmp rfl rfl (fun n hn => (fibc_cmp hn).symm))
      (eB_cmp rfl (by norm_num [g2]) (fun n _ => (cmp_zero x 7 n).symm)) ?_
    intro l hl
    have hl' : l = 4 ∨ l = 6 := by omega
    rcases hl' with rfl | rfl <;>
      norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9] <;>
      (repeat' apply And.intro) <;> linarith
  · refine th_exc G x hx (n0 := 9) (p := x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4)
      (q := x ^ 9 + 10 * x ^ 7 + 32 * x ^ 5 + 40 * x ^ 3 + 16 * x) (pB := 0) (qB := 0)
      hE hK hP hX' rfl (by omega) (by positivity) (by positivity) le_rfl le_rfl
      (eA_cmp rfl rfl (fun n hn => (fibc_cmp hn).symm))
      (eB_cmp rfl (by norm_num [g2]) (fun n _ => (cmp_zero x 9 n).symm)) ?_
    intro l hl
    have hl' : l = 6 ∨ l = 8 := by omega
    rcases hl' with rfl | rfl <;>
      norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10, s11] <;>
      (repeat' apply And.intro) <;> linarith
  · refine th_exc G x hx (n0 := 8) (p := x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x)
      (q := x ^ 8 + 9 * x ^ 6 + 24 * x ^ 4 + 25 * x ^ 2 + 9) (pB := 0) (qB := 0)
      hE hK hP hX' rfl (by omega) (by positivity) (by positivity) le_rfl le_rfl
      (eA_cmp rfl rfl (fun n hn => (fibc_cmp hn).symm))
      (eB_cmp rfl (by norm_num [g2]) (fun n _ => (cmp_zero x 8 n).symm)) ?_
    intro l hl
    have hl' : l = 6 := by omega
    subst hl'
    norm_num [zp, f2, g2, s0, s1, S_two, S_three, s4, s5, s6, s7, s8, s9, s10]
    (repeat' apply And.intro) <;> linarith
theorem om3 : om 3 = -Complex.I := by rw [om_cases]; norm_num
theorem om5 : om 5 = Complex.I := by rw [om_cases]; norm_num
theorem om6 : om 6 = 1 := by rw [om_cases]; norm_num
theorem om7 : om 7 = -Complex.I := by rw [om_cases]; norm_num
theorem th124 (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} {t : ℕ} (hE : EndCyc G C R K0 u t)
    (hK : IsTheta G K0 1 2 4) (hP : Peel G (C ∪ R) T) :
    |(W G T x).re| ≤ cA (thA 1 2 4) h124 t T.card x ∧ |(W G T x).im| ≤ cB (thA 1 2 4) h124 t T.card x := by
  have h := hK
  obtain ⟨_, _, _, _, hcard, hW, _⟩ := h
  have e : K0.card = 6 := by omega
  have hS := BicW.peelSubI
  have hT := BicW.peelTransI
  have gB : Good x K0.card (fun n => h124 n x) := by
    unfold h124
    exact (good_S hx 0 1 (by omega)).mul (by norm_num)
  have nB : ∀ m, 0 ≤ h124 m x := fun m => mul_nonneg (by norm_num) (S_nn hx _)
  have mono : ∀ j, S x j ≤ S x (j + 2) := fun j => by
    rw [S_rec]
    have := mul_nonneg hx.le (S_nn hx (j + 1))
    linarith
  have cycB : ∀ l, (l = 1 + 2 ∨ l = 1 + 4 ∨ l = 2 + 4) → ∀ m, 5 ≤ m → g2 l * S x (m + 2 - l) ≤ h124 m x := by
    intro l hl m hm
    have hl' : l = 3 ∨ l = 5 ∨ l = 6 := by omega
    unfold h124
    rcases hl' with rfl | rfl | rfl
    · rw [show g2 3 = 2 by norm_num [g2], show m + 2 - 3 = m - 1 by omega]
    · rw [show g2 5 = 2 by norm_num [g2], show m + 2 - 5 = m - 3 by omega]
      have := mono (m - 3)
      rw [show m - 3 + 2 = m - 1 by omega] at this
      linarith
    · rw [show g2 6 = 0 by norm_num [g2], zero_mul]
      exact nB m
  have th := BicLeaf.lTheta BicW.wLeaf BicW.wIsol hS hT
  have del := th_del G x hx hK (A := fun n => thA 1 2 4 n x) (B := fun n => h124 n x)
    (fun m _ => forest_le_thA hx 1 2 4 m) (fun m _ => nB m)
    (fun l hl m hm => ⟨cyc_le_thA hx hl (by omega) (by omega), cycB l hl m (by omega)⟩)
  have base : |(W G K0 x).im| ≤ h124 K0.card x := by
    rw [hW x hx, theta_im, show (1 : ℕ) + 2 = 3 from rfl, show (1 : ℕ) + 4 = 5 from rfl,
      show (2 : ℕ) + 4 = 6 from rfl, om3, om5, om6, e]
    unfold h124
    simp only [Complex.neg_im, Complex.I_im, Complex.one_im, mul_zero, zero_mul, add_zero]
    have a := S_nn hx 3
    have b := mono 3
    rw [abs_le]
    change -(2 * S x 5) ≤ 2 * -1 * S x 5 + 2 * 1 * S x 3 ∧ 2 * -1 * S x 5 + 2 * 1 * S x 3 ≤ 2 * S x 5
    constructor <;> linarith
  have hY : ∀ U, Peel G K0 U → |(W G U x).re| ≤ thA 1 2 4 U.card x ∧ |(W G U x).im| ≤ h124 U.card x := by
    intro U hU
    refine ⟨(th V G K0 U 1 2 4 hK hU x hx).1, ?_⟩
    refine core_abs BicW.wLeaf BicW.wIsol hS K0 x hx Complex.imLm _ gB base (fun z hz U' hU' => ?_) U hU
    obtain ⟨D, E, _, vi, _, sE⟩ := del z hz U' hU'
    exact vi.trans (sE.2 _ le_rfl)
  exact main G x hx hE hP (c := K0.card) le_rfl (by omega)
    (A := fun n => thA 1 2 4 n x) (B := fun n => h124 n x)
    (good_thA hx (by omega) (by omega) (by omega) (by omega)) gB
    (fun m _ => thA_nn hx 1 2 4 m) (fun m _ => nB m) hY del
theorem sign125 (x : ℝ) (hx : 0 < x) {K0 : Finset V} (hK : IsTheta G K0 1 2 5) :
    (∀ U, Peel G K0 U → 0 ≤ (W G U x).re ∧ (W G U x).im ≤ 0) ∧
    (∀ z ∈ K0, ∀ U, Peel G (K0.erase z) U → 0 ≤ (W G U x).re ∧ (W G U x).im ≤ 0) := by
  have h := hK
  obtain ⟨_, _, _, _, hcard, hW, hdel⟩ := h
  have hL := BicW.wLeaf
  have hI := BicW.wIsol
  have hS := BicW.peelSubI
  have hT := BicW.peelTransI
  have cycim : ∀ (C' : Finset V) (l : ℕ), (l = 1 + 2 ∨ l = 1 + 5 ∨ l = 2 + 5) → IsCyc G C' l → ∀ U, Peel G C' U →
      (W G U x).im ≤ 0 := by
    intro C' l hl hC' U hU
    have hom : (om l).im ≤ 0 := by
      have hl' : l = 3 ∨ l = 6 ∨ l = 7 := by omega
      rcases hl' with rfl | rfl | rfl <;> simp [om3, om6, om7]
    have := core hL hI hS C' x hx Complex.imLm (fun _ => 0) (good_zero _ _)
      (by
        rw [hC'.2.2.1 x hx]
        simp [zc, Complex.mul_im]
        linarith)
      (fun z hz U' hU' => by
        have F := BicLeaf.forest (G := G) hL hI hS x hx U' (hT V G _ _ _ (hC'.2.2.2 z hz) hU')
        simp [F.2.2]) U hU
    simpa using this
  have del : ∀ z ∈ K0, ∀ U, Peel G (K0.erase z) U → 0 ≤ (W G U x).re ∧ (W G U x).im ≤ 0 := by
    intro z hz U hU
    rcases hdel z hz with h | ⟨C', l, hl, hC', h⟩
    · have F := BicLeaf.forest (G := G) hL hI hS x hx U (hT V G _ _ _ h hU)
      exact ⟨F.1, F.2.2.le⟩
    · have h' := hT V G _ _ _ h hU
      exact ⟨(BicLeaf.cycle hL hI hS hT x hx C' l hC' U h').1, cycim C' l hl hC' U h'⟩
  refine ⟨fun U hU => ?_, del⟩
  have re := core hL hI hS K0 x hx (-Complex.reLm) (fun _ => 0) (good_zero _ _)
    (by
      rw [hW x hx]
      simp only [LinearMap.neg_apply, Complex.reLm_coe, theta_re]
      rw [show (1 : ℕ) + 2 = 3 from rfl, show (1 : ℕ) + 5 = 6 from rfl, show (2 : ℕ) + 5 = 7 from rfl,
        show f2 3 = 0 by norm_num [f2], show h0 3 = 0 by norm_num [h0], show f2 6 = 2 by norm_num [f2],
        show h0 6 = 0 by norm_num [h0], show f2 7 = 0 by norm_num [f2], show h0 7 = 0 by norm_num [h0],
        show S x 1 = 0 by simp [S]]
      have a := S_nn hx (1 + 2 + 5 + 1)
      have b := mul_nonneg (S_nn hx 3) (S_nn hx (5 + 1))
      have c := S_nn hx (1 + 2 + 5 - 1)
      have d := S_nn hx (2 + 1)
      simp only [mul_zero, zero_mul, sub_zero, add_zero]
      linarith)
    (fun z hz U' hU' => by
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      linarith [(del z hz U' hU').1]) U hU
  have im := core hL hI hS K0 x hx Complex.imLm (fun _ => 0) (good_zero _ _)
    (by
      rw [hW x hx]
      simp only [Complex.imLm_coe, theta_im]
      rw [show (1 : ℕ) + 2 = 3 from rfl, show (1 : ℕ) + 5 = 6 from rfl, show (2 : ℕ) + 5 = 7 from rfl, om3, om6, om7]
      have a := S_nn hx (5 + 1)
      have b := S_nn hx (1 + 1)
      simp only [Complex.neg_im, Complex.I_im, Complex.one_im, mul_zero, zero_mul, add_zero]
      linarith)
    (fun z hz U' hU' => by
      simpa using (del z hz U' hU').2) U hU
  simp only [LinearMap.neg_apply, Complex.reLm_coe, Complex.imLm_coe] at re im
  exact ⟨by linarith, im⟩
theorem th125 (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} (hE : EndCyc G C R K0 u 3)
    (hK : IsTheta G K0 1 2 5) (hP : Peel G (C ∪ R) T) : |(W G T x).re| ≤ u125A T.card x := by
  have h := hK
  obtain ⟨_, _, _, _, hcard, _, _⟩ := h
  have e : K0.card = 7 := by omega
  have th := BicLeaf.lTheta BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI
  have gA : Good x K0.card (fun n => thA 1 2 5 n x) := good_thA hx (by omega) (by omega) (by omega) (by omega)
  have gB : Good x K0.card (fun n => thB 1 2 5 n x) := good_thB hx (by omega) (by omega) (by omega) (by omega)
  have del := th_del G x hx hK (A := fun n => thA 1 2 5 n x) (B := fun n => thB 1 2 5 n x)
    (fun m _ => forest_le_thA hx 1 2 5 m) (fun m _ => thB_nn hx 1 2 5 m)
    (fun l hl m hm => ⟨cyc_le_thA hx hl (by omega) (by omega), cyc_le_thB hx hl⟩)
  have sg := sign125 G x hx hK
  obtain ⟨Y, p, m, zf, k, hY', huY, htk, hcd, eq0, hp, hp', hm, hm', hl, up⟩ := sides G x hx hE hP
  have hq : K0.card ≤ Y.card := card_le_card (BicLeaf.peel_sub hY')
  have hV : (Y.erase u).card + 1 = Y.card := card_erase_add_one huY
  set q := (Y.erase u).card with hqd
  have hPV : Peel G (K0.erase u) (Y.erase u) := by
    have a := BicW.peelSub G hY' (Y.erase u) (erase_subset _ _)
    rwa [BicLeaf.inter_erase (BicLeaf.peel_sub hY')] at a
  have V' : (∃ D E : ℕ → ℝ, |(W G (Y.erase u) x).re| ≤ D q ∧ |(W G (Y.erase u) x).im| ≤ E q ∧
      Sub x (fun n => thA 1 2 5 n x) D q ∧ Sub x (fun n => thB 1 2 5 n x) E q) ∧
      0 ≤ (W G (Y.erase u) x).re ∧ (W G (Y.erase u) x).im ≤ 0 := by
    by_cases huK : u ∈ K0
    · exact ⟨del u huK _ hPV, sg.2 u huK _ hPV⟩
    · rw [erase_eq_of_notMem huK] at hPV
      have h1 : K0.card ≤ q := card_le_card (BicLeaf.peel_sub hPV)
      have a := th V G K0 _ 1 2 5 hK hPV x hx
      exact ⟨⟨_, _, a.1, a.2, sub_self hx gA (fun m _ => thA_nn hx 1 2 5 m) h1 (by omega),
        sub_self hx gB (fun m _ => thB_nn hx 1 2 5 m) h1 (by omega)⟩, sg.1 _ hPV⟩
  obtain ⟨⟨D, E, vr, vi, sD, sE⟩, vr0, vi0⟩ := V'
  have W' := th V G K0 Y 1 2 5 hK hY' x hx
  have Ws := sg.1 Y hY'
  have eqY : Y.card = q + 1 := hV.symm
  have hxS : S x (1 + 2) = x := by simp [S]
  have hD : x * D q ≤ thA 1 2 5 Y.card x := by
    have a := sD.1 q 1 le_rfl
    rw [hxS] at a
    exact a.trans (eqY ▸ sD.2 _ (by omega))
  have hE' : x * E q ≤ thB 1 2 5 Y.card x := by
    have a := sE.1 q 1 le_rfl
    rw [hxS] at a
    exact a.trans (eqY ▸ sE.2 _ (by omega))
  obtain ⟨_, _, zf0, mA, _, _, _⟩ := combine hx W'.1 W'.2 vr vi hp hp' hm hm' hl up hD hE' (by omega)
  have hn : T.card = q + 1 + (k - 1) := by omega
  have hnt : T.card - 3 = q + (k - 3) := by omega
  have hrec : thA 1 2 5 T.card x = S x (k + 1) * thA 1 2 5 Y.card x + S x k * thA 1 2 5 q x := by
    have a := shift_of_good hx gA (fun m _ => thA_nn hx 1 2 5 m) q (by omega) (k - 1)
    rw [← hn, ← eqY, show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at a
    exact a
  have sh : ∀ (A D : ℕ → ℝ), Sub x A D q → S x (k + 2 - 3) * D q ≤ A (T.card - 3) := by
    intro A D s
    have a := s.1 q (k - 3) le_rfl
    rw [show k - 3 + 2 = k + 2 - 3 by omega, ← hnt] at a
    exact a.trans (s.2 _ (by omega))
  have tD := sh _ D sD
  have tE := sh _ E sE
  have D0 : 0 ≤ D q := (abs_nonneg _).trans vr
  have E0 : 0 ≤ E q := (abs_nonneg _).trans vi
  set a := (W G (Y.erase u) x).re with ha
  set b := (W G (Y.erase u) x).im with hb
  set d := (W G Y x).re with hd
  have s3 : S x 3 = x := by simp [S]
  have f3 : f2 3 = 0 := by norm_num [f2]
  have eRe : (W G T x).re = (zf * a + p * d) - (-(2 * m * b)) := by
    rw [eq0, om3, ha, hb, hd]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [f3, zero_mul, add_zero, add_zero, s3] at mA
  have a' : a ≤ D q := (le_abs_self _).trans vr
  have b' : -E q ≤ b := (abs_le.1 vi).1
  have d' : d ≤ thA 1 2 5 Y.card x := (le_abs_self _).trans W'.1
  have first : zf * a + p * d ≤ thA 1 2 5 T.card x + x * thA 1 2 5 (T.card - 3) x := by
    have h1 := mul_le_mul_of_nonneg_left a' zf0
    have h2 := mul_le_mul_of_nonneg_left d' hp
    have h3 := mul_le_mul_of_nonneg_left tD hx.le
    have h4 := mul_le_mul_of_nonneg_left (sD.2 q le_rfl) (S_nn hx k)
    rw [hrec]
    linarith
  have second : -(2 * m * b) ≤ 2 * thB 1 2 5 (T.card - 3) x := by
    have h1 := mul_le_mul_of_nonneg_left b' hm
    have h2 := mul_le_mul_of_nonneg_right hm' E0
    linarith
  have first0 : 0 ≤ zf * a + p * d := add_nonneg (mul_nonneg zf0 vr0) (mul_nonneg hp Ws.1)
  have second0 : 0 ≤ -(2 * m * b) := by
    have := mul_nonpos_of_nonneg_of_nonpos hm vi0
    linarith
  rw [eRe]
  unfold u125A
  rw [abs_le]
  have m1 := le_max_left (thA 1 2 5 T.card x + x * thA 1 2 5 (T.card - 3) x) (2 * thB 1 2 5 (T.card - 3) x)
  have m2 := le_max_right (thA 1 2 5 T.card x + x * thA 1 2 5 (T.card - 3) x) (2 * thB 1 2 5 (T.card - 3) x)
  constructor <;> linarith
theorem lThC : LThC := by
  intro V _ G C R K0 T u a b c t hE hK hP x hx
  have plain := th_plain G x hx hE hK hP
  refine ⟨plain, fun hX => th_five G x hx hE hK hP hX, ?_, ?_⟩
  · intro ha hb hc
    subst ha hb hc
    exact th124 G x hx hE hK hP
  · intro ha hb hc ht
    subst ha hb hc ht
    exact ⟨th125 G x hx hE hK hP, plain.2⟩
end
end Tri.TriLeaf

end

section

namespace Tri.TriHex
open Bic Finset
def Z (x : ℝ) : ℝ := S x 6 + 2
def B (x : ℝ) (e : ℕ) : ℝ := S x (e + 6) + Z x * S x e
def T (x : ℝ) (n : ℕ) : ℝ := twA 6 6 n x
def Fu (x : ℝ) (n : ℕ) : ℝ := T x n + Z x * T x (n - 6)
variable {x : ℝ}
theorem s0 (x : ℝ) : S x 0 = 1 := by simp [S]
theorem s1 (x : ℝ) : S x 1 = 0 := by simp [S]
theorem Sg (x : ℝ) (p q : ℕ) : S x (p + q) = S x (p + 1) * S x (q + 1) + S x p * S x q := by
  rcases p with _ | a
  · simp [s0, s1]
  rcases q with _ | b
  · simp [s0, s1]
  rw [show a + 1 + (b + 1) = a + b + 2 by ring, S_add]
theorem B_rec (x : ℝ) (e : ℕ) : B x (e + 2) = x * B x (e + 1) + B x e := by
  unfold B
  rw [show e + 2 + 6 = (e + 6) + 2 by ring, show e + 1 + 6 = (e + 6) + 1 by ring, S_rec x (e + 6), S_rec x e]
  ring
theorem B1S (x : ℝ) : B x 1 = S x 7 := by
  unfold B
  rw [s1, mul_zero, add_zero]
theorem T_eq (x : ℝ) (n : ℕ) : T x n = S x (n + 2) + 2 * Z x * S x (n - 4) + Z x ^ 2 * S x (n - 10) := by
  have hz : zp x 6 = Z x := by simp [zp, f2, Z]
  have hg : g2 6 = 0 := by simp [g2]
  unfold T twA
  rw [hz, hg, show n + 2 - 6 = n - 4 by omega, show n - 4 - 6 = n - 10 by omega]
  ring
theorem T_rec (hx : 0 < x) (n : ℕ) (hn : 10 ≤ n) : T x (n + 2) = x * T x (n + 1) + T x n :=
  (BicLeaf.good_twA hx (r := 6) (s := 6) (c := 11) (by omega) (by omega) (by omega)).1 n (by omega)
theorem shift (x : ℝ) (f : ℕ → ℝ) (m : ℕ) (h : ∀ n, m ≤ n → f (n + 2) = x * f (n + 1) + f n) (n : ℕ) (hn : m ≤ n) :
    ∀ b, f (n + b + 1) = S x (b + 2) * f (n + 1) + S x (b + 1) * f n := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    match b with
    | 0 => simp [S_two, s1]
    | 1 => rw [show n + 1 + 1 = n + 2 by ring, h n hn, S_three, S_two]; ring
    | (b + 2) =>
      rw [show n + (b + 2) + 1 = (n + b + 1) + 2 by ring, h _ (by omega), show n + b + 1 + 1 = n + (b + 1) + 1 by ring,
        ih (b + 1) (by omega), ih b (by omega), S_rec x (b + 2), show b + 2 + 1 = (b + 1) + 2 by ring, S_rec x (b + 1)]
      ring
theorem T_pair (x : ℝ) (a c : ℕ) : B x (a + 1) * B x (c + 1) + B x a * B x c = T x (a + c + 10) := by
  have key : ∀ p q : ℕ, S x (p + 1) * S x (q + 1) + S x p * S x q = S x (p + q) := fun p q => (Sg x p q).symm
  have k1 := key (a + 6) (c + 6)
  have k2 := key (a + 6) c
  have k3 := key a (c + 6)
  have k4 := key a c
  rw [T_eq, show a + c + 10 + 2 = a + 6 + (c + 6) by omega, show a + c + 10 - 4 = a + c + 6 by omega,
    show a + c + 10 - 10 = a + c by omega]
  rw [show a + 6 + c = a + c + 6 by ring] at k2
  rw [show a + (c + 6) = a + c + 6 by ring] at k3
  unfold B
  rw [show a + 1 + 6 = a + 6 + 1 by ring, show c + 1 + 6 = c + 6 + 1 by ring]
  linear_combination k1 + (Z x) * k2 + (Z x) * k3 + (Z x) ^ 2 * k4
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
theorem loop_adj {B ι : Type} (k : ι → ℕ) (s t : ι → B) (c : ι) (hk : k c = 5) (hc : t c = s c) :
    ∃ g : Fin 6 → B ⊕ Σ i, Fin (k i), g 0 = .inl (s c) ∧ Function.Injective g ∧
      (∀ i j, (Chain k s t).Adj (g i) (g j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ i, g i = .inl (s c) ∨ ∃ a : Fin (k c), g i = .inr ⟨c, a⟩) ∧
      (∀ a : Fin (k c), ∃ i, g i = .inr ⟨c, a⟩) := by
  let g : Fin 6 → B ⊕ Σ i, Fin (k i) := Fin.cases (.inl (s c)) (fun j => .inr ⟨c, Fin.cast hk.symm j⟩)
  have g0 : g 0 = .inl (s c) := rfl
  have gs : ∀ j : Fin 5, g j.succ = .inr ⟨c, Fin.cast hk.symm j⟩ := fun j => rfl
  have inr_inj : ∀ a b : Fin 5, (.inr ⟨c, Fin.cast hk.symm a⟩ : B ⊕ Σ i, Fin (k i)) = .inr ⟨c, Fin.cast hk.symm b⟩ → a = b := by
    intro a b h
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
    exact Fin.ext this
  have mixed : ∀ j : Fin 5, (Chain k s t).Adj (.inl (s c)) (.inr ⟨c, Fin.cast hk.symm j⟩) ↔ j.val = 0 ∨ j.val = 4 := by
    intro j
    have := j.isLt
    simp only [Chain, SimpleGraph.fromRel_adj, chainRel, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      or_false, hc, Fin.val_cast, hk]
    omega
  have both : ∀ a b : Fin 5, (Chain k s t).Adj (.inr ⟨c, Fin.cast hk.symm a⟩) (.inr ⟨c, Fin.cast hk.symm b⟩) ↔
      b.val = a.val + 1 ∨ a.val = b.val + 1 := by
    intro a b
    simp only [Chain, SimpleGraph.fromRel_adj, chainRel, true_and, Fin.val_cast]
    refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
    have := congrArg Fin.val (inr_inj a b (Sum.inr.inj e ▸ rfl))
    omega
  have v1 : ∀ i : Fin 6, (i + 1).val = (i.val + 1) % 6 := fun i => by rw [Fin.val_add]; rfl
  refine ⟨g, g0, ?_, ?_, ?_, ?_⟩
  · intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [g0, gs] at h
        exact absurd h (by simp)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [g0, gs] at h
        exact absurd h (by simp)
      | succ j =>
        rw [gs, gs] at h
        rw [inr_inj i j h]
  · intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        have z : ¬ ((0 : Fin 6) = 0 + 1) := by decide
        exact ⟨fun h => absurd h (SimpleGraph.irrefl _), fun h => absurd (h.elim id id) z⟩
      | succ j =>
        have := j.isLt
        rw [g0, gs, mixed, Fin.ext_iff, Fin.ext_iff, v1, v1, Fin.val_succ, Fin.val_zero]
        omega
    | succ i =>
      have := i.isLt
      induction j using Fin.cases with
      | zero =>
        rw [g0, gs, SimpleGraph.adj_comm, mixed, Fin.ext_iff, Fin.ext_iff, v1, v1, Fin.val_succ, Fin.val_zero]
        omega
      | succ j =>
        have := j.isLt
        rw [gs, gs, both, Fin.ext_iff, Fin.ext_iff, v1, v1, Fin.val_succ, Fin.val_succ]
        omega
  · intro i
    induction i using Fin.cases with
    | zero => exact Or.inl g0
    | succ j => exact Or.inr ⟨_, gs j⟩
  · intro a
    refine ⟨(Fin.cast hk a).succ, ?_⟩
    rw [gs]
    rfl
structure Hx (G : SimpleGraph V) (g : Fin 6 → V) : Prop where
  inj : Function.Injective g
  adj : ∀ i j, G.Adj (g i) (g j) ↔ j = i + 1 ∨ i = j + 1
theorem cyc_equiv : ∃ e : Fin 6 ≃ (Fin 1 ⊕ Σ i : Fin 1, Fin ((fun _ : Fin 1 => 6 - 1) i)),
    ∀ i j, (cyc1 6).Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1 := by
  obtain ⟨g, g0, inj, adj, -, sur⟩ := loop_adj (B := Fin 1) (ι := Fin 1) (fun _ => 6 - 1) (fun _ => 0) (fun _ => 0) 0 rfl rfl
  have surj : Function.Surjective g := by
    rintro (b | ⟨i, a⟩)
    · exact ⟨0, by rw [g0, Subsingleton.elim b 0]⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact sur a
  exact ⟨Equiv.ofBijective g ⟨inj, surj⟩, adj⟩
theorem hx_emb (g : Fin 6 → V) (hg : Hx G g) : ∃ φ : cyc1 6 ↪g G, rng φ = univ.image g := by
  obtain ⟨e, he⟩ := cyc_equiv
  let φ : cyc1 6 ↪g G :=
    { toFun := fun v => g (e.symm v)
      inj' := fun a b h => e.symm.injective (hg.inj h)
      map_rel_iff' := by
        intro a b
        show G.Adj (g (e.symm a)) (g (e.symm b)) ↔ (cyc1 6).Adj a b
        rw [hg.adj, ← he, e.apply_symm_apply, e.apply_symm_apply] }
  refine ⟨φ, ?_⟩
  ext a
  simp only [rng, mem_map, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨e.symm v, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e i, by show g (e.symm (e i)) = g i; rw [e.symm_apply_apply]⟩
theorem hx_isCyc (g : Fin 6 → V) (hg : Hx G g) : IsCyc G (univ.image g) 6 := by
  obtain ⟨φ, hφ⟩ := hx_emb g hg
  rw [← hφ]
  exact Bic.Core.cyc1_isCyc G BicW.wEmb BicW.peelCoreI BicVal.valCyc 6 (by omega) φ
structure Db (G : SimpleGraph V) (d : ℕ) where
  g0 : Fin 6 → V
  g1 : Fin 6 → V
  br : ℕ → V
  hd : 2 ≤ d
  h0 : Hx G g0
  h1 : Hx G g1
  e0 : br 0 = g0 0
  e1 : br d = g1 0
  ab : ∀ m, m < d → G.Adj (br m) (br (m + 1))
  nb : ∀ m, 0 < m → m < d → ∀ a ∈ univ.image g0 ∪ univ.image g1 ∪ (Ioo 0 d).image br,
    G.Adj (br m) a → a = br (m - 1) ∨ a = br (m + 1)
  inj : ∀ i j, i ≤ d → j ≤ d → br i = br j → i = j
  out : ∀ m, 0 < m → m < d → br m ∉ univ.image g0 ∧ br m ∉ univ.image g1
  dis : Disjoint (univ.image g0) (univ.image g1)
  ne : ∀ a ∈ univ.image g0, ∀ b ∈ univ.image g1, ¬ G.Adj a b
variable {d : ℕ}
def Db.K (D : Db G d) : Finset V := univ.image D.g0 ∪ univ.image D.g1 ∪ (Ioo 0 d).image D.br
def Db.H (D : Db G d) (m : ℕ) : Finset V := univ.image D.g0 ∪ (Ioc 0 m).image D.br
def Db.rev (D : Db G d) : Db G d where
  g0 := D.g1
  g1 := D.g0
  br m := D.br (d - m)
  hd := D.hd
  h0 := D.h1
  h1 := D.h0
  e0 := by rw [Nat.sub_zero]; exact D.e1
  e1 := by rw [Nat.sub_self]; exact D.e0
  ab m hm := by
    have := (D.ab (d - (m + 1)) (by omega)).symm
    rwa [show d - (m + 1) + 1 = d - m by omega] at this
  nb m h1 h2 a ha hadj := by
    have ha' : a ∈ univ.image D.g0 ∪ univ.image D.g1 ∪ (Ioo 0 d).image D.br := by
      rcases mem_union.1 ha with ha | ha
      · rw [union_comm] at ha
        exact mem_union_left _ ha
      · obtain ⟨j, hj, q⟩ := mem_image.1 ha
        rw [mem_Ioo] at hj
        exact mem_union_right _ (mem_image.2 ⟨d - j, mem_Ioo.2 (by omega), q⟩)
    rcases D.nb (d - m) (by omega) (by omega) a ha' hadj with h | h
    · exact Or.inr (by rw [h, show d - m - 1 = d - (m + 1) by omega])
    · exact Or.inl (by rw [h, show d - m + 1 = d - (m - 1) by omega])
  inj i j hi hj h := by
    have := D.inj (d - i) (d - j) (by omega) (by omega) h
    omega
  out m h1 h2 := (D.out (d - m) (by omega) (by omega)).symm
  dis := D.dis.symm
  ne a ha b hb h := D.ne b hb a ha h.symm
theorem Db.mem_br (D : Db G d) {a : V} {m : ℕ} : a ∈ (Ioc 0 m).image D.br ↔ ∃ j, (0 < j ∧ j ≤ m) ∧ D.br j = a := by
  simp [mem_image, mem_Ioc]
theorem Db.mem_int (D : Db G d) {a : V} : a ∈ (Ioo 0 d).image D.br ↔ ∃ j, (0 < j ∧ j < d) ∧ D.br j = a := by
  simp [mem_image, mem_Ioo]
theorem Db.g0_mem (D : Db G d) (i : Fin 6) : D.g0 i ∈ univ.image D.g0 := mem_image_of_mem _ (mem_univ _)
theorem Db.br0 (D : Db G d) : D.br 0 ∈ univ.image D.g0 := by rw [D.e0]; exact D.g0_mem 0
theorem Db.brd (D : Db G d) : D.br d ∈ univ.image D.g1 := by rw [D.e1]; exact mem_image_of_mem _ (mem_univ _)
theorem Db.next (D : Db G d) (m : ℕ) (hm : m + 1 < d) :
    D.br (m + 1) ∉ D.H m ∧ D.br m ∈ D.H m ∧ G.Adj (D.br (m + 1)) (D.br m) ∧
      (∀ a ∈ D.H m, G.Adj (D.br (m + 1)) a → a = D.br m) ∧ D.H (m + 1) = insert (D.br (m + 1)) (D.H m) := by
  have new : ∀ j, m < j → j ≤ d → D.br j ∉ D.H m := by
    intro j h1 h2 h
    rcases mem_union.1 h with h | h
    · by_cases hj : j = d
      · exact disjoint_left.1 D.dis h (hj ▸ D.brd)
      · exact (D.out j (by omega) (by omega)).1 h
    · obtain ⟨i, hi, e⟩ := D.mem_br.1 h
      have := D.inj i j (by omega) h2 e
      omega
  refine ⟨new _ (by omega) (by omega), ?_, (D.ab m (by omega)).symm, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact mem_union_left _ D.br0
    · exact mem_union_right _ (D.mem_br.2 ⟨m, ⟨h, le_rfl⟩, rfl⟩)
  · intro a ha hadj
    have aK : a ∈ univ.image D.g0 ∪ univ.image D.g1 ∪ (Ioo 0 d).image D.br := by
      rcases mem_union.1 ha with h | h
      · exact mem_union_left _ (mem_union_left _ h)
      · obtain ⟨j, hj, q⟩ := D.mem_br.1 h
        exact mem_union_right _ (D.mem_int.2 ⟨j, by omega, q⟩)
    rcases D.nb (m + 1) (by omega) hm a aK hadj with h | h
    · rwa [Nat.add_sub_cancel] at h
    · exact absurd (h ▸ ha) (new (m + 1 + 1) (by omega) (by omega))
  · have e : (Ioc 0 (m + 1)).image D.br = insert (D.br (m + 1)) ((Ioc 0 m).image D.br) := by
      rw [← image_insert, show insert (m + 1) (Ioc 0 m) = Ioc 0 (m + 1) by ext a; simp; omega]
    unfold Db.H
    rw [e, union_insert]
theorem Db.H0 (D : Db G d) : D.H 0 = univ.image D.g0 := by
  unfold Db.H
  simp
theorem Db.H_erase (D : Db G d) (m : ℕ) (hm : m + 1 < d) : (D.H (m + 1)).erase (D.br (m + 1)) = D.H m := by
  obtain ⟨h1, -, -, -, h5⟩ := D.next m hm
  rw [h5, erase_insert h1]
theorem zc6 (x : ℝ) : zc x 6 = (Z x : ℂ) := by
  have : om 6 = 1 := by rw [BicLeaf.om_cases]; norm_num
  rw [zc, this, Z]
  push_cast
  ring
theorem hx_W (g : Fin 6 → V) (hg : Hx G g) (hx : 0 < x) : W G (univ.image g) x = (B x 2 : ℂ) := by
  rw [(hx_isCyc g hg).2.2.1 x hx, zc6]
  unfold B
  rw [S_two, mul_one]
  push_cast
  rfl
theorem Db.H_W (D : Db G d) (hx : 0 < x) : ∀ m, m < d →
    W G (D.H m) x = (B x (m + 2) : ℂ) ∧ W G ((D.H m).erase (D.br m)) x = (B x (m + 1) : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [D.H0]
    refine ⟨hx_W _ D.h0 hx, ?_⟩
    rw [TriCut.cyc_path G _ 6 (hx_isCyc _ D.h0) (D.br 0) D.br0 x hx, B1S]
  | succ m ih =>
    intro hm
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := D.next m hm
    refine ⟨?_, ?_⟩
    · rw [h5, BicW.leaf G _ _ (D.br m) x h1 h2 h3 h4, a, b, show m + 1 + 2 = (m + 1) + 2 from rfl, B_rec x (m + 1)]
      push_cast
      rfl
    · rw [D.H_erase m hm, a]
theorem Db.K_split (D : Db G d) : D.K = univ.image D.g0 ∪ insert (D.br 0) (D.rev.H (d - 1)) := by
  rw [union_insert, insert_eq_of_mem (mem_union_left _ D.br0)]
  have e : (Ioc 0 (d - 1)).image (fun m => D.br (d - m)) = (Ioo 0 d).image D.br := by
    ext a
    simp only [mem_image, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨d - m, by omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨d - m, by omega, by rw [show d - (d - m) = m by omega]⟩
  show D.K = univ.image D.g0 ∪ (univ.image D.g1 ∪ (Ioc 0 (d - 1)).image (fun m => D.br (d - m)))
  rw [e, ← union_assoc]
  rfl
theorem Db.R_facts (D : Db G d) :
    D.br 0 ∉ D.rev.H (d - 1) ∧ D.br 1 ∈ D.rev.H (d - 1) ∧
    (∀ a ∈ D.rev.H (d - 1), G.Adj (D.br 0) a → a = D.br 1) ∧
    univ.image D.g0 ∩ insert (D.br 0) (D.rev.H (d - 1)) = {D.br 0} ∧
    (∀ a ∈ univ.image D.g0, ∀ b ∈ insert (D.br 0) (D.rev.H (d - 1)), G.Adj a b → a = D.br 0 ∨ b = D.br 0) := by
  have hd := D.hd
  have mem : ∀ a ∈ D.rev.H (d - 1), a ∈ univ.image D.g1 ∨ ∃ j, (0 < j ∧ j < d) ∧ D.br j = a := by
    intro a ha
    rcases mem_union.1 ha with h | h
    · exact Or.inl h
    · obtain ⟨j, hj, e⟩ := D.rev.mem_br.1 h
      exact Or.inr ⟨d - j, by omega, e⟩
  have n0 : D.br 0 ∉ D.rev.H (d - 1) := by
    intro h
    rcases mem _ h with h | ⟨j, hj, e⟩
    · exact disjoint_left.1 D.dis D.br0 h
    · have := D.inj j 0 (by omega) (by omega) e
      omega
  have m1 : D.br 1 ∈ D.rev.H (d - 1) :=
    mem_union_right _ (D.rev.mem_br.2 ⟨d - 1, by omega, by show D.br (d - (d - 1)) = D.br 1; rw [show d - (d - 1) = 1 by omega]⟩)
  have g0int : ∀ a ∈ univ.image D.g0, ∀ j, 0 < j → j < d → D.br j = a → False := by
    intro a ha j h1 h2 e
    exact (D.out j h1 h2).1 (e ▸ ha)
  refine ⟨n0, m1, ?_, ?_, ?_⟩
  · intro a ha h
    rcases mem a ha with ha | ⟨j, hj, rfl⟩
    · exact absurd h (D.ne _ D.br0 a ha)
    rcases D.nb j hj.1 hj.2 (D.br 0) (mem_union_left _ (mem_union_left _ D.br0)) h.symm with e | e
    · have := D.inj 0 (j - 1) (by omega) (by omega) e
      rw [show j = 1 by omega]
    · have := D.inj 0 (j + 1) (by omega) (by omega) e
      omega
  · ext a
    rw [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha, h | h⟩
      · exact h
      rcases mem a h with h | ⟨j, hj, e⟩
      · exact (disjoint_left.1 D.dis ha h).elim
      · exact (g0int a ha j hj.1 hj.2 e).elim
    · rintro rfl
      exact ⟨D.br0, Or.inl rfl⟩
  · intro a ha b hb h
    rcases mem_insert.1 hb with hb | hb
    · exact Or.inr hb
    rcases mem b hb with hb | ⟨j, hj, rfl⟩
    · exact absurd h (D.ne a ha b hb)
    rcases D.nb j hj.1 hj.2 a (mem_union_left _ (mem_union_left _ ha)) h.symm with e | e
    · by_cases hj1 : j = 1
      · left; rw [e, hj1]
      · exact (g0int a ha (j - 1) (by omega) (by omega) e.symm).elim
    · by_cases hjd : j + 1 = d
      · rw [hjd] at e
        exact (disjoint_left.1 D.dis ha (e ▸ D.brd)).elim
      · exact (g0int a ha (j + 1) (by omega) (by omega) e.symm).elim
theorem Db.K_W (D : Db G d) (hx : 0 < x) : W G D.K x = (T x (d + 11) : ℂ) := by
  have hd := D.hd
  obtain ⟨n0, m1, un, hi, he⟩ := D.R_facts
  have hW := D.rev.H_W hx (d - 1) (by omega)
  have e1 : D.rev.br (d - 1) = D.br 1 := by
    show D.br (d - (d - 1)) = D.br 1
    rw [show d - (d - 1) = 1 by omega]
  have hR : W G (insert (D.br 0) (D.rev.H (d - 1))) x = (B x (d + 2) : ℂ) := by
    rw [BicW.leaf G _ _ (D.br 1) x n0 m1 (D.ab 0 (by omega)) un, ← e1, hW.1, hW.2,
      show d - 1 + 2 = d + 1 by omega, show d - 1 + 1 = d by omega, B_rec]
    push_cast
    rfl
  rw [D.K_split, TriCut.cut G _ _ (D.br 0) 6 (hx_isCyc _ D.h0) hi he x hx, erase_insert n0, hR, hW.1,
    zc6, show d - 1 + 2 = d + 1 by omega]
  have key : (Z x + S x 6) * B x (d + 1) + S x 7 * B x (d + 2) = T x (d + 11) := by
    have sh := shift x (B x) 0 (fun n _ => B_rec x n) (d + 1) (Nat.zero_le _) 5
    rw [show d + 1 + 5 + 1 = d + 7 by ring, show d + 1 + 1 = d + 2 by ring] at sh
    have : B x (d + 7) + Z x * B x (d + 1) = T x (d + 11) := by
      rw [T_eq, show d + 11 - 4 = d + 7 by omega, show d + 11 - 10 = d + 1 by omega]
      unfold B
      rw [show d + 7 + 6 = d + 11 + 2 by ring, show d + 1 + 6 = d + 7 by ring]
      ring
    rw [← this, sh]
    ring
  rw [← key]
  push_cast
  rfl
theorem Db.erase_int (D : Db G d) (hx : 0 < x) (e : ℕ) (h1 : 0 < e) (h2 : e < d) :
    W G (D.K.erase (D.br e)) x = ((B x (e + 1) * B x (d - e + 1) : ℝ) : ℂ) := by
  have hd := D.hd
  have left : ∀ a ∈ D.H (e - 1), a ∈ univ.image D.g0 ∨ ∃ j, (0 < j ∧ j < e) ∧ D.br j = a := by
    intro a ha
    rcases mem_union.1 ha with h | h
    · exact Or.inl h
    · obtain ⟨j, hj, q⟩ := D.mem_br.1 h
      exact Or.inr ⟨j, by omega, q⟩
  have right : ∀ a ∈ D.rev.H (d - e - 1), a ∈ univ.image D.g1 ∨ ∃ j, (e < j ∧ j < d) ∧ D.br j = a := by
    intro a ha
    rcases mem_union.1 ha with h | h
    · exact Or.inl h
    · obtain ⟨j, hj, q⟩ := D.rev.mem_br.1 h
      exact Or.inr ⟨d - j, by omega, q⟩
  have int_ne : ∀ i j, 0 < i → i < d → j ≤ d → D.br i = D.br j → i = j := fun i j _ hi hj q =>
    D.inj i j (by omega) hj q
  have set : D.K.erase (D.br e) = D.H (e - 1) ∪ D.rev.H (d - e - 1) := by
    ext a
    rw [mem_erase]
    constructor
    · rintro ⟨hne, ha⟩
      rcases mem_union.1 ha with ha | ha
      · rcases mem_union.1 ha with ha | ha
        · exact mem_union_left _ (mem_union_left _ ha)
        · exact mem_union_right _ (mem_union_left _ ha)
      · obtain ⟨j, hj, rfl⟩ := D.mem_int.1 ha
        have hje : j ≠ e := fun q => hne (by rw [q])
        by_cases h : j < e
        · exact mem_union_left _ (mem_union_right _ (D.mem_br.2 ⟨j, by omega, rfl⟩))
        · refine mem_union_right _ (mem_union_right _ (D.rev.mem_br.2 ⟨d - j, by omega, ?_⟩))
          show D.br (d - (d - j)) = D.br j
          rw [show d - (d - j) = j by omega]
    · intro ha
      rcases mem_union.1 ha with ha | ha
      · rcases left a ha with h | ⟨j, hj, rfl⟩
        · exact ⟨fun q => (D.out e h1 h2).1 (q ▸ h), mem_union_left _ (mem_union_left _ h)⟩
        · refine ⟨fun q => ?_, mem_union_right _ (D.mem_int.2 ⟨j, by omega, rfl⟩)⟩
          have := int_ne j e (by omega) (by omega) (by omega) q
          omega
      · rcases right a ha with h | ⟨j, hj, rfl⟩
        · exact ⟨fun q => (D.out e h1 h2).2 (q ▸ h), mem_union_left _ (mem_union_right _ h)⟩
        · refine ⟨fun q => ?_, mem_union_right _ (D.mem_int.2 ⟨j, by omega, rfl⟩)⟩
          have := int_ne j e (by omega) (by omega) (by omega) q
          omega
  have nadj : ∀ a ∈ D.H (e - 1), ∀ b ∈ D.rev.H (d - e - 1), a ≠ b ∧ ¬ G.Adj a b := by
    intro a ha b hb
    rcases left a ha with ha | ⟨i, hi, rfl⟩ <;> rcases right b hb with hb | ⟨j, hj, rfl⟩
    · exact ⟨fun q => disjoint_left.1 D.dis ha (q ▸ hb), D.ne a ha b hb⟩
    · refine ⟨fun q => (D.out j (by omega) hj.2).1 (q ▸ ha), fun h => ?_⟩
      rcases D.nb j (by omega) hj.2 a (mem_union_left _ (mem_union_left _ ha)) h.symm with q | q
      · by_cases hj1 : j - 1 = 0
        · omega
        · exact (D.out (j - 1) (by omega) (by omega)).1 (q ▸ ha)
      · by_cases hjd : j + 1 = d
        · rw [hjd] at q
          exact disjoint_left.1 D.dis ha (q ▸ D.brd)
        · exact (D.out (j + 1) (by omega) (by omega)).1 (q ▸ ha)
    · refine ⟨fun q => (D.out i (by omega) (by omega)).2 (q ▸ hb), fun h => ?_⟩
      rcases D.nb i (by omega) (by omega) b (mem_union_left _ (mem_union_right _ hb)) h with q | q
      · by_cases hi1 : i - 1 = 0
        · rw [hi1] at q
          exact disjoint_left.1 D.dis (q ▸ D.br0) hb
        · exact (D.out (i - 1) (by omega) (by omega)).2 (q ▸ hb)
      · exact (D.out (i + 1) (by omega) (by omega)).2 (q ▸ hb)
    · refine ⟨fun q => ?_, fun h => ?_⟩
      · have := int_ne i j (by omega) (by omega) (by omega) q
        omega
      · rcases D.nb i (by omega) (by omega) _ (mem_union_right _ (D.mem_int.2 ⟨j, by omega, rfl⟩)) h with q | q
        · have := int_ne j (i - 1) (by omega) (by omega) (by omega) q
          omega
        · have := int_ne j (i + 1) (by omega) (by omega) (by omega) q
          omega
  rw [set, BicW.disj G _ _ x (disjoint_left.2 fun a ha hb => (nadj a ha a hb).1 rfl) (fun a ha b hb => (nadj a ha b hb).2),
    (D.H_W hx (e - 1) (by omega)).1, (D.rev.H_W hx (d - e - 1) (by omega)).1,
    show e - 1 + 2 = e + 1 by omega, show d - e - 1 + 2 = d - e + 1 by omega]
  push_cast
  rfl
structure Tl (G : SimpleGraph V) (K X : Finset V) (w : ℕ → V) (p : ℕ) : Prop where
  z : w 0 ∈ K
  out : ∀ j, 0 < j → j ≤ p → w j ∉ K
  inj : ∀ i j, i ≤ p → j ≤ p → w i = w j → i = j
  eq : X = K ∪ (Ioc 0 p).image w
  ab : ∀ j, j < p → G.Adj (w j) (w (j + 1))
  nb : ∀ i, 0 < i → i ≤ p → ∀ a ∈ X, G.Adj (w i) a → a = w (i - 1) ∨ (i < p ∧ a = w (i + 1))
theorem mem_tail {w : ℕ → V} {p : ℕ} {a : V} : a ∈ (Ioc 0 p).image w ↔ ∃ j, (0 < j ∧ j ≤ p) ∧ w j = a := by
  simp [mem_image, mem_Ioc]
theorem Tl.mem {K X : Finset V} {w : ℕ → V} {p : ℕ} (h : Tl G K X w p) (i : ℕ) (hi : i ≤ p) : w i ∈ X := by
  rw [h.eq]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; exact mem_union_left _ h.z
  · exact mem_union_right _ (mem_tail.2 ⟨i, ⟨h0, hi⟩, rfl⟩)
theorem Tl.restrict {K X : Finset V} {w : ℕ → V} {p : ℕ} (h : Tl G K X w p) (j : ℕ) (hj : j ≤ p) :
    Tl G K (K ∪ (Ioc 0 j).image w) w j := by
  refine ⟨h.z, fun i h1 h2 => h.out i h1 (by omega), fun a b ha hb => h.inj a b (by omega) (by omega), rfl,
    fun i hi => h.ab i (by omega), fun i h1 h2 a ha hadj => ?_⟩
  have sub : K ∪ (Ioc 0 j).image w ⊆ X := by
    rw [h.eq]
    exact union_subset_union Subset.rfl (image_subset_image (Ioc_subset_Ioc le_rfl hj))
  rcases h.nb i h1 (by omega) a (sub ha) hadj with q | ⟨q1, q⟩
  · exact Or.inl q
  · refine Or.inr ⟨?_, q⟩
    by_contra hc
    have hij : i = j := by omega
    rcases mem_union.1 ha with ha | ha
    · exact h.out (i + 1) (by omega) (by omega) (q ▸ ha)
    · obtain ⟨l, hl, e⟩ := mem_tail.1 ha
      have := h.inj l (i + 1) (by omega) (by omega) (e.trans q)
      omega
theorem Tl.card {K X : Finset V} {w : ℕ → V} {p : ℕ} (h : Tl G K X w p) : X.card = K.card + p := by
  have d : Disjoint K ((Ioc 0 p).image w) := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨j, hj, rfl⟩ := mem_tail.1 hb
    exact h.out j hj.1 hj.2 ha
  have i : ((Ioc 0 p).image w).card = p := by
    rw [card_image_of_injOn, Nat.card_Ioc, Nat.sub_zero]
    intro a ha b hb e
    rw [coe_Ioc, Set.mem_Ioc] at ha hb
    exact h.inj a b ha.2 hb.2 e
  rw [h.eq, card_union_of_disjoint d, i]
theorem Tl.last {K X : Finset V} {w : ℕ → V} {p : ℕ} (h : Tl G K X w (p + 1)) :
    w (p + 1) ∉ K ∪ (Ioc 0 p).image w ∧ w p ∈ K ∪ (Ioc 0 p).image w ∧ G.Adj (w (p + 1)) (w p) ∧
    (∀ a ∈ K ∪ (Ioc 0 p).image w, G.Adj (w (p + 1)) a → a = w p) ∧
    X = insert (w (p + 1)) (K ∪ (Ioc 0 p).image w) := by
  have r := h.restrict p (by omega)
  have new : w (p + 1) ∉ K ∪ (Ioc 0 p).image w := by
    intro k
    rcases mem_union.1 k with k | k
    · exact h.out (p + 1) (by omega) le_rfl k
    · obtain ⟨j, hj, e⟩ := mem_tail.1 k
      have := h.inj j (p + 1) (by omega) le_rfl e
      omega
  have hX : X = insert (w (p + 1)) (K ∪ (Ioc 0 p).image w) := by
    have e : (Ioc 0 (p + 1)).image w = insert (w (p + 1)) ((Ioc 0 p).image w) := by
      rw [← image_insert, show insert (p + 1) (Ioc 0 p) = Ioc 0 (p + 1) by ext a; simp; omega]
    rw [h.eq, e, union_insert]
  refine ⟨new, r.mem p le_rfl, (h.ab p (by omega)).symm, fun a ha hadj => ?_, hX⟩
  have aX : a ∈ X := by rw [hX]; exact mem_insert_of_mem ha
  rcases h.nb (p + 1) (by omega) le_rfl a aX hadj with q | ⟨q, -⟩
  · rwa [Nat.add_sub_cancel] at q
  · omega
theorem Db.tail_W (D : Db G d) (hx : 0 < x) (e : ℕ) (h1 : 0 < e) (h2 : e < d) (w : ℕ → V) (hw : w 0 = D.br e) :
    ∀ p X, Tl G D.K X w p →
      W G X x = ((T x (d + 11 + p) - B x e * B x (d - e) * S x (p + 1) : ℝ) : ℂ) ∧
      W G (X.erase (w p)) x = ((T x (d + 10 + p) - B x e * B x (d - e) * S x p : ℝ) : ℂ) := by
  have hd := D.hd
  intro p
  induction p with
  | zero =>
    intro X h
    have hX : X = D.K := by rw [h.eq]; simp
    rw [hX, hw]
    refine ⟨?_, ?_⟩
    · rw [D.K_W hx, Nat.add_zero, zero_add, s1, mul_zero, sub_zero]
    · rw [D.erase_int hx e h1 h2, Nat.add_zero, s0, mul_one]
      congr 1
      have := T_pair x e (d - e)
      rw [show e + (d - e) + 10 = d + 10 by omega] at this
      linarith
  | succ p ih =>
    intro X h
    obtain ⟨n, m, a, un, hX⟩ := h.last
    obtain ⟨i1, i2⟩ := ih _ (h.restrict p (by omega))
    rw [hX, erase_insert n]
    refine ⟨?_, ?_⟩
    · rw [BicW.leaf G _ _ (w p) x n m a un, i1, i2]
      have tr := T_rec hx (d + 10 + p) (by omega)
      rw [show d + 10 + p + 2 = d + 11 + (p + 1) by ring, show d + 10 + p + 1 = d + 11 + p by ring] at tr
      rw [tr, show p + 1 + 1 = p + 2 from rfl, S_rec x p]
      push_cast
      ring
    · rw [i1, show d + 10 + (p + 1) = d + 11 + p by ring]
section
variable {K0 : Finset V}
variable {d : ℕ}
end
end
theorem F_eq (x : ℝ) (n : ℕ) (hn : 18 ≤ n) : Tri.F n x = Fu x n - B x 1 ^ 2 * B x (n - 18) := by
  rw [B1S]
  unfold Tri.F Fu B
  rw [T_eq, T_eq, show n - 6 + 2 = n - 4 by omega, show n - 6 - 4 = n - 10 by omega,
    show n - 6 - 10 = n - 16 by omega, show n - 18 + 6 = n - 12 by omega]
  unfold Z
  ring
theorem P_adj (n : ℕ) (a b : Fin n) : (Tri.P n).Adj a b ↔ a.val ≠ b.val ∧ (Tri.rel n a b ∨ Tri.rel n b a) := by
  rw [Tri.P, SimpleGraph.fromRel_adj, Ne, Fin.ext_iff]
set_option maxHeartbeats 1000000 in
theorem wp : Tri.WP := by
  intro n hn x hx
  have n0 : 0 < n := by omega
  let v : ℕ → Fin n := fun i => ⟨i % n, Nat.mod_lt _ n0⟩
  have vv : ∀ i, i < n → (v i).val = i := fun i hi => Nat.mod_eq_of_lt hi
  have hex : ∀ c, c = 0 ∨ c = 6 ∨ c = 12 → Hx (Tri.P n) (fun i : Fin 6 => v (c + i.val)) := by
    intro c hc
    have val : ∀ i : Fin 6, (v (c + i.val)).val = c + i.val := fun i => vv _ (by have := i.isLt; omega)
    refine ⟨fun i j h => ?_, fun i j => ?_⟩
    · have := congrArg Fin.val h
      rw [val, val] at this
      exact Fin.ext (by omega)
    · have hi := i.isLt
      have hj := j.isLt
      have e : ∀ a b : Fin 6, (b = a + 1) ↔ b.val = (a.val + 1) % 6 := fun a b => by
        rw [Fin.ext_iff, Fin.val_add]; rfl
      rw [P_adj, e, e, val, val]
      constructor
      · rintro ⟨-, h⟩
        unfold Tri.rel at h
        rw [val, val] at h
        rcases hc with rfl | rfl | rfl <;> rcases h with h | h <;> rcases h with h | h | h | h | h | h | h <;> omega
      · intro h
        refine ⟨by omega, ?_⟩
        unfold Tri.rel
        rw [val, val]
        rcases hc with rfl | rfl | rfl <;> rcases h with h | h
        · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  have mem_hex : ∀ c, c = 0 ∨ c = 6 ∨ c = 12 → ∀ a : Fin n,
      a ∈ univ.image (fun i : Fin 6 => v (c + i.val)) ↔ c ≤ a.val ∧ a.val < c + 6 := by
    intro c hc a
    rw [mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      have := i.isLt
      rw [vv _ (by omega)]
      omega
    · intro h
      refine ⟨⟨a.val - c, by omega⟩, mem_univ _, Fin.ext ?_⟩
      show (v (c + (a.val - c))).val = a.val
      rw [vv _ (by omega)]
      omega
  let br : ℕ → Fin n := fun m => if m = 0 then v 0 else if m = 1 then v 18 else v 6
  have b0 : (br 0).val = 0 := vv 0 n0
  have b1 : (br 1).val = 18 := vv 18 (by omega)
  have b2 : (br 2).val = 6 := vv 6 (by omega)
  have adjv : ∀ a b : Fin n, a.val ≠ b.val → (Tri.rel n a b ∨ Tri.rel n b a) → (Tri.P n).Adj a b :=
    fun a b h1 h2 => (P_adj n a b).2 ⟨h1, h2⟩
  let D : Db (Tri.P n) 2 :=
    { g0 := fun i => v (0 + i.val)
      g1 := fun i => v (6 + i.val)
      br := br
      hd := le_rfl
      h0 := hex 0 (Or.inl rfl)
      h1 := hex 6 (Or.inr (Or.inl rfl))
      e0 := rfl
      e1 := rfl
      ab := fun m hm => by
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · refine adjv _ _ (by rw [zero_add, b0, b1]; omega) (Or.inl ?_)
          unfold Tri.rel; rw [zero_add, b0, b1]; omega
        · refine adjv _ _ (by rw [show 1 + 1 = 2 from rfl, b1, b2]; omega) (Or.inr ?_)
          unfold Tri.rel; rw [show 1 + 1 = 2 from rfl, b1, b2]; omega
      nb := fun m m0 m2 a aK ha => by
        have hm : m = 1 := by omega
        subst hm
        have aK' : a.val < 12 ∨ a.val = 18 := by
          rw [mem_union, mem_union, mem_hex 0 (Or.inl rfl), mem_hex 6 (Or.inr (Or.inl rfl)),
            show Ioo 0 2 = {1} from rfl, image_singleton, mem_singleton, Fin.ext_iff, b1] at aK
          omega
        rw [P_adj] at ha
        unfold Tri.rel at ha
        rw [b1] at ha
        have := a.isLt
        have : a.val = 0 ∨ a.val = 6 := by omega
        rcases this with h | h
        · exact Or.inl (Fin.ext (h.trans b0.symm))
        · exact Or.inr (Fin.ext (h.trans b2.symm))
      inj := fun i j hi hj h => by
        have := congrArg Fin.val h
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
          simp only [b0, b1, b2] at this <;> omega
      out := fun m m0 m2 => by
        have hm : m = 1 := by omega
        subst hm
        rw [mem_hex 0 (Or.inl rfl), mem_hex 6 (Or.inr (Or.inl rfl)), b1]
        omega
      dis := disjoint_left.2 fun a ha hb => by
        rw [mem_hex 0 (Or.inl rfl)] at ha
        rw [mem_hex 6 (Or.inr (Or.inl rfl))] at hb
        omega
      ne := fun a ha b hb h => by
        rw [mem_hex 0 (Or.inl rfl)] at ha
        rw [mem_hex 6 (Or.inr (Or.inl rfl))] at hb
        rw [P_adj] at h
        unfold Tri.rel at h
        omega }
  have memK : ∀ a : Fin n, a ∈ D.K ↔ a.val < 12 ∨ a.val = 18 := by
    intro a
    show a ∈ univ.image (fun i : Fin 6 => v (0 + i.val)) ∪ univ.image (fun i : Fin 6 => v (6 + i.val))
      ∪ (Ioo 0 2).image br ↔ _
    rw [mem_union, mem_union, mem_hex 0 (Or.inl rfl), mem_hex 6 (Or.inr (Or.inl rfl)),
      show Ioo 0 2 = {1} from rfl, image_singleton, mem_singleton, Fin.ext_iff, b1]
    omega
  obtain ⟨p, hp⟩ : ∃ p, n = p + 18 := ⟨n - 18, by omega⟩
  let w : ℕ → Fin n := fun j => if j < p then v (18 + j) else v 12
  have wl : ∀ j, j < p → (w j).val = 18 + j := fun j hj => by
    show (if j < p then v (18 + j) else v 12).val = _
    rw [if_pos hj, vv _ (by omega)]
  have wp' : (w p).val = 12 := by
    show (if p < p then v (18 + p) else v 12).val = _
    rw [if_neg (lt_irrefl p), vv _ (by omega)]
  have wv : ∀ j, j ≤ p → (j < p ∧ (w j).val = 18 + j) ∨ (j = p ∧ (w j).val = 12) := by
    intro j hj
    by_cases h : j < p
    · exact Or.inl ⟨h, wl j h⟩
    · have : j = p := by omega
      exact Or.inr ⟨this, this ▸ wp'⟩
  have memR : ∀ a : Fin n, a ∈ D.K ∪ (Ioc 0 p).image w ↔ a.val < 12 ∨ 18 ≤ a.val ∨ a.val = 12 := by
    intro a
    have ha := a.isLt
    rw [mem_union, memK, mem_tail]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · omega
      · rcases wv j hj.2 with h | h <;> omega
    · intro h
      by_cases h1 : a.val < 12 ∨ a.val = 18
      · exact Or.inl h1
      refine Or.inr ?_
      by_cases h2 : a.val = 12
      · exact ⟨p, by omega, Fin.ext (wp'.trans h2.symm)⟩
      · refine ⟨a.val - 18, by omega, Fin.ext ?_⟩
        rw [wl _ (by omega)]
        omega
  have w0 : w 0 = D.br 1 := Fin.ext (by rw [wl 0 (by omega)]; exact b1.symm)
  have tl : Tl (Tri.P n) D.K (D.K ∪ (Ioc 0 p).image w) w p := by
    refine ⟨(memK _).2 (Or.inr (by rw [wl 0 (by omega)])), fun j j0 jp h => ?_, fun i j hi hj h => ?_, rfl,
      fun j jp => ?_, fun i i0 ip a aX hab => ?_⟩
    · rw [memK] at h
      rcases wv j jp with q | q <;> omega
    · have := congrArg Fin.val h
      rcases wv i hi with q | q <;> rcases wv j hj with r | r <;> omega
    · have h1 := wl j jp
      rcases wv (j + 1) (by omega) with q | q
      · refine adjv _ _ (by omega) (Or.inl ?_)
        unfold Tri.rel; omega
      · refine adjv _ _ (by omega) (Or.inr ?_)
        unfold Tri.rel; omega
    · rw [P_adj] at hab
      unfold Tri.rel at hab
      have ha := a.isLt
      have h1 := wl (i - 1) (by omega)
      rcases wv i ip with q | q
      · by_cases h : a.val = 18 + (i - 1)
        · exact Or.inl (Fin.ext (h.trans h1.symm))
        right
        refine ⟨q.1, Fin.ext ?_⟩
        rcases wv (i + 1) (by omega) with r | r <;> omega
      · rw [memR] at aX
        exact Or.inl (Fin.ext (by omega))
  have hC := hex 12 (Or.inr (Or.inr rfl))
  have inter : univ.image (fun i : Fin 6 => v (12 + i.val)) ∩ (D.K ∪ (Ioc 0 p).image w) = {w p} := by
    ext a
    rw [mem_inter, mem_hex 12 (Or.inr (Or.inr rfl)), memR, mem_singleton, Fin.ext_iff, wp']
    omega
  have edge : ∀ a ∈ univ.image (fun i : Fin 6 => v (12 + i.val)), ∀ b ∈ D.K ∪ (Ioc 0 p).image w,
      (Tri.P n).Adj a b → a = w p ∨ b = w p := by
    intro a ha b hb h
    rw [mem_hex 12 (Or.inr (Or.inr rfl))] at ha
    rw [memR] at hb
    rw [P_adj] at h
    unfold Tri.rel at h
    rw [Fin.ext_iff, Fin.ext_iff, wp']
    have := b.isLt
    omega
  have all : univ.image (fun i : Fin 6 => v (12 + i.val)) ∪ (D.K ∪ (Ioc 0 p).image w) = univ := by
    rw [eq_univ_iff_forall]
    intro a
    rw [mem_union, mem_hex 12 (Or.inr (Or.inr rfl)), memR]
    omega
  have cut := TriCut.cut (Tri.P n) _ _ (w p) 6 (hx_isCyc _ hC) inter edge x hx
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have v1 := (D.tail_W hx 1 (by omega) (by omega) w w0 p _ tl)
  rw [all, zc6, v1.1, v1.2] at cut
  rw [cut, F_eq x n (by omega), show n - 18 = p by omega]
  have sh := shift x (T x) 10 (fun n hn => T_rec hx n hn) (12 + p) (by omega) 5
  rw [show 12 + p + 5 + 1 = n by omega, show 12 + p + 1 = 2 + 11 + p by ring,
    show 12 + p = 2 + 10 + p by ring, show (5 : ℕ) + 2 = 7 from rfl, show (5 : ℕ) + 1 = 6 from rfl] at sh
  have bs : B x p = S x 7 * S x (p + 1) + S x 6 * S x p + Z x * S x p := by
    unfold B
    rw [show p + 6 = 6 + p by ring, Sg x 6 p]
  have key : Fu x n - B x 1 ^ 2 * B x p
      = (Z x + S x 6) * (T x (2 + 10 + p) - B x 1 * B x (2 - 1) * S x p)
        + S x 7 * (T x (2 + 11 + p) - B x 1 * B x (2 - 1) * S x (p + 1)) := by
    unfold Fu
    rw [show n - 6 = 2 + 10 + p by omega, sh, bs, show (2 : ℕ) - 1 = 1 from rfl]
    ring
  rw [key]
  push_cast
  ring
end Tri.TriHex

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
theorem smono {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i + 2 ≤ j) (hi : 1 ≤ i) (hp : (j - i) % 2 = 0) : S x i < S x j := by
  refine lt_of_lt_of_le ?_ (mono' hx h (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [S_rec]
  have := mul_pos hx (S_pos hx k)
  linarith
theorem one_le {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 2 ≤ j) (hp : j % 2 = 0) : 1 ≤ S x j := by
  rw [← S_two x]; exact mono' hx h (by omega)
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
theorem Q6le {x : ℝ} (hx : 0 < x) (p t : ℕ) : S x (p + 8) * S x (t + 5) ≤ S x 6 * S x (p + t + 7) := by
  have h1 := red x (p + 5) (t + 2)
  have h2 := red x (p + 3) t
  have h3 := red x 3 (p + t + 4)
  have h4 := red x 1 (p + t + 2)
  have key : S x (p + 4) * S x (t + 1) ≤ S x (p + t + 3) := by
    cases t with
    | zero => simpa [S] using S_nn hx (p + 3)
    | succ t =>
      have h := S_add x (p + 2) t
      rw [show p + 2 + t + 2 = p + (t + 1) + 3 by ring, show p + 2 + 2 = p + 4 by ring,
        show p + 2 + 1 = p + 3 by ring] at h
      rw [show t + 1 + 1 = t + 2 by ring]
      have := mul_nonneg (S_nn hx (p + 3)) (S_nn hx (t + 1))
      linarith
  rw [show p + 5 + 3 = p + 8 by ring, show t + 2 + 3 = t + 5 by ring, show p + 5 + (t + 2) + 2 = p + t + 9 by ring,
    show p + 5 + (t + 2) + 4 = p + t + 11 by ring, show p + 5 + 1 = p + 6 by ring, show t + 2 + 1 = t + 3 by ring] at h1
  rw [show p + 3 + 3 = p + 6 by ring, show p + 3 + t + 2 = p + t + 5 by ring, show p + 3 + t + 4 = p + t + 7 by ring,
    show p + 3 + 1 = p + 4 by ring] at h2
  rw [show 3 + 3 = 6 by rfl, show p + t + 4 + 3 = p + t + 7 by ring, show 3 + (p + t + 4) + 2 = p + t + 9 by ring,
    show 3 + (p + t + 4) + 4 = p + t + 11 by ring, show 3 + 1 = 4 by rfl,
    show p + t + 4 + 1 = p + t + 5 by ring] at h3
  rw [show 1 + 3 = 4 by rfl, show p + t + 2 + 3 = p + t + 5 by ring, show 1 + (p + t + 2) + 2 = p + t + 5 by ring,
    show 1 + (p + t + 2) + 4 = p + t + 7 by ring, show 1 + 1 = 2 by rfl,
    show p + t + 2 + 1 = p + t + 3 by ring, S_two] at h4
  linarith
theorem zp_le {x : ℝ} (r : ℕ) : zp x r ≤ S x r + 2 := by
  unfold zp f2; split <;> linarith
theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := by
  have := S_nn hx r
  unfold zp f2; split <;> linarith
theorem zp_four (x : ℝ) : zp x 4 = S x 4 := by simp [zp, f2]
theorem zp_six (x : ℝ) : zp x 6 = S x 6 + 2 := by simp [zp, f2]
theorem E_strict {x : ℝ} (hx : 0 < x) (r M : ℕ) (hr : r % 2 = 0) (hr4 : 4 ≤ r) (hr6 : r ≠ 6) (hM : 9 ≤ M)
    (h : r + 1 = M ∨ r + 3 ≤ M) : zp x r * S x (M - r) < (S x 6 + 2) * S x (M - 6) := by
  have hz : 0 < S x 6 + 2 := by have := S_nn hx 6; linarith
  have hpos : ∀ j, 2 ≤ j → 0 < S x j := by
    intro j hj
    have := S_pos hx (j - 2)
    rwa [show j - 2 + 2 = j by omega] at this
  rcases h with h | h
  · rw [show M - r = 1 by omega, show S x 1 = 0 by simp [S], mul_zero]
    exact mul_pos hz (hpos _ (by omega))
  by_cases h4 : r = 4
  · subst h4
    obtain ⟨t, rfl⟩ : ∃ t, M = t + 9 := ⟨M - 9, by omega⟩
    rw [zp_four, show t + 9 - 4 = t + 5 by omega, show t + 9 - 6 = t + 3 by omega]
    have h1 := red x 1 (t + 2)
    have h2 := red x 3 t
    rw [show 1 + 3 = 4 by rfl, show t + 2 + 3 = t + 5 by ring, show 1 + (t + 2) + 2 = t + 5 by ring,
      show 1 + (t + 2) + 4 = t + 7 by ring, show 1 + 1 = 2 by rfl, show t + 2 + 1 = t + 3 by ring, S_two] at h1
    rw [show 3 + 3 = 6 by rfl, show 3 + t + 2 = t + 5 by ring, show 3 + t + 4 = t + 7 by ring,
      show 3 + 1 = 4 by rfl] at h2
    have p1 := hpos (t + 3) (by omega)
    have p2 := mul_nonneg (S_nn hx 4) (S_nn hx (t + 1))
    linarith
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 8 := ⟨r - 8, by omega⟩
  have hlt : S x (M - (p + 8)) < S x (M - 6) := smono hx (by omega) (by omega) (by omega)
  have hQ : S x (p + 8) * S x (M - (p + 8)) + 2 * S x (M - (p + 8)) < (S x 6 + 2) * S x (M - 6)
      ∨ S x (p + 8) * S x (M - (p + 8)) ≤ S x 6 * S x (M - 6) := by
    by_cases c3 : M = p + 11
    · right
      subst c3
      rw [show p + 11 - (p + 8) = 3 by omega, show p + 11 - 6 = p + 5 by omega]
      have h1 := red x (p + 5) 0
      have h2 := red x 3 (p + 2)
      rw [show p + 5 + 3 = p + 8 by ring, show 0 + 3 = 3 by rfl, show p + 5 + 0 + 2 = p + 7 by ring,
        show p + 5 + 0 + 4 = p + 9 by ring, show 0 + 1 = 1 by rfl, show S x 1 = 0 by simp [S], mul_zero] at h1
      rw [show 3 + 3 = 6 by rfl, show p + 2 + 3 = p + 5 by ring, show 3 + (p + 2) + 2 = p + 7 by ring,
        show 3 + (p + 2) + 4 = p + 9 by ring, show 3 + 1 = 4 by rfl, show p + 2 + 1 = p + 3 by ring] at h2
      have := mul_nonneg (S_nn hx 4) (S_nn hx (p + 3))
      linarith
    by_cases c4 : M = p + 12
    · left
      subst c4
      rw [show p + 12 - (p + 8) = 4 by omega, show p + 12 - 6 = p + 6 by omega]
      have h1 := red x 1 (p + 5)
      have h2 := red x 3 (p + 3)
      rw [show 1 + 3 = 4 by rfl, show p + 5 + 3 = p + 8 by ring, show 1 + (p + 5) + 2 = p + 8 by ring,
        show 1 + (p + 5) + 4 = p + 10 by ring, show 1 + 1 = 2 by rfl, show p + 5 + 1 = p + 6 by ring, S_two] at h1
      rw [show 3 + 3 = 6 by rfl, show p + 3 + 3 = p + 6 by ring, show 3 + (p + 3) + 2 = p + 8 by ring,
        show 3 + (p + 3) + 4 = p + 10 by ring, show 3 + 1 = 4 by rfl, show p + 3 + 1 = p + 4 by ring] at h2
      have q1 : S x 4 ≤ S x (p + 4) := mono' hx (by omega) (by omega)
      have q2 : 1 ≤ S x 4 := one_le hx (by omega) (by omega)
      have q3 : S x 4 < S x (p + 6) := smono hx (by omega) (by omega) (by omega)
      have q4 : S x 4 ≤ S x 4 * S x (p + 4) :=
        le_mul_of_one_le_right (S_nn hx 4) (q2.trans q1)
      linarith
    right
    obtain ⟨t, rfl⟩ : ∃ t, M = p + t + 13 := ⟨M - p - 13, by omega⟩
    rw [show p + t + 13 - (p + 8) = t + 5 by omega, show p + t + 13 - 6 = p + t + 7 by omega]
    exact Q6le hx p t
  rcases hQ with hQ | hQ
  · refine lt_of_le_of_lt ?_ hQ
    have := mul_le_mul_of_nonneg_right (zp_le (x := x) (p + 8)) (S_nn hx (M - (p + 8)))
    linarith
  · have := mul_le_mul_of_nonneg_right (zp_le (x := x) (p + 8)) (S_nn hx (M - (p + 8)))
    linarith
theorem E_le {x : ℝ} (hx : 0 < x) (r M : ℕ) (hr : r % 2 = 0) (hr4 : 4 ≤ r) (hM : 9 ≤ M)
    (h : r + 1 = M ∨ r + 3 ≤ M) : zp x r * S x (M - r) ≤ (S x 6 + 2) * S x (M - 6) := by
  by_cases h6 : r = 6
  · subst h6; rw [zp_six]
  exact (E_strict hx r M hr hr4 h6 hM h).le
end Bic.BicEven

end

section

namespace Bic.BicOdd
open Bic
theorem mono {x : ℝ} (hx : 0 < x) (m n : ℕ) (h : m ≤ n) (hp : (n - m) % 2 = 0) : S x m ≤ S x n := by
  have key : ∀ k, S x m ≤ S x (m + 2 * k) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine le_trans ih ?_
      rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by ring, S_rec]
      have := mul_nonneg hx.le (S_nn hx (m + 2 * k + 1))
      linarith
  have := key ((n - m) / 2)
  rwa [show m + 2 * ((n - m) / 2) = n by omega] at this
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
theorem q6 {x : ℝ} (hx : 0 < x) (a b m : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (ha4 : a ≠ 4) (hb4 : b ≠ 4)
    (hm : m + 6 = a + b) (h12 : 12 ≤ a + b) : S x a * S x b ≤ S x 6 * S x m := by
  have key : ∀ a b m : ℕ, 3 ≤ a → a ≤ b → a ≠ 4 → m + 6 = a + b → 12 ≤ a + b → S x a * S x b ≤ S x 6 * S x m := by
    intro a b m ha hab ha4 hm h12
    by_cases h : 6 ≤ a
    · have := qe hx (a - 6) (b - 6) 2
      rwa [show a - 6 + 2 * 2 + 2 = a by omega, show b - 6 + 2 * 2 + 2 = b by omega,
        show a - 6 + (b - 6) + 2 * 2 + 2 = m by omega] at this
    · have h35 : a = 3 ∨ a = 5 := by omega
      rcases h35 with rfl | rfl
      · have := qo hx 3 (b - 6) 0
        rw [show 3 + (b - 6) + 2 * 0 + 3 = b by omega, show 3 + 2 * 0 + 3 = 6 by omega,
          show b - 6 + 2 * 0 + 3 = m by omega, show 2 * 0 + 3 = 3 by omega] at this
        exact this
      · have := qo hx 1 (b - 6) 1
        rw [show 1 + (b - 6) + 2 * 1 + 3 = b by omega, show 1 + 2 * 1 + 3 = 6 by omega,
          show b - 6 + 2 * 1 + 3 = m by omega, show 2 * 1 + 3 = 5 by omega] at this
        exact this
  rcases Nat.le_total a b with h | h
  · exact key a b m ha h ha4 hm h12
  · rw [mul_comm]
    exact key b a m hb h hb4 (by omega) (by omega)
theorem zpe {x : ℝ} (hx : 0 < x) (r : ℕ) (hr : r % 2 = 0) : zp x r ≤ S x r + 2 ∧ 0 ≤ zp x r ∧ g2 r = 0 := by
  have := S_nn hx r
  have hg : g2 r = 0 := by
    unfold g2
    rw [if_neg (by omega)]
  refine ⟨?_, ?_, hg⟩
  · unfold zp f2
    split <;> linarith
  · unfold zp f2
    split <;> linarith
theorem E {x : ℝ} (hx : 0 < x) (s m k : ℕ) (hs : 4 ≤ s) (he : s % 2 = 0) (hm : 4 ≤ m) (hk : k + 6 = s + m) :
    zp x s * S x m ≤ (S x 6 + 2) * S x k := by
  have hz := (zpe hx s he).1
  have e4 : zp x 4 = S x 4 := by simp [zp, f2]
  have e6 : zp x 6 = S x 6 + 2 := by simp [zp, f2]
  have h4 : ∀ m k : ℕ, 4 ≤ m → k + 2 = m → S x 4 * S x m + (x * x + 2) * S x (m - 4) ≤ (S x 6 + 2) * S x k := by
    intro m k hm hk
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
    obtain rfl : k = j + 2 := by omega
    rw [show j + 4 - 4 = j by omega]
    have a4 : S x 4 = x * x + 1 := by rw [S_rec, S_three, S_two]
    have a5 : S x 5 = x * (x * x + 1) + x := by rw [S_rec, a4, S_three]
    have a6 : S x 6 = x * (x * (x * x + 1) + x) + (x * x + 1) := by rw [S_rec, a5, a4]
    have d : (S x 6 + 2) * S x (j + 2) - S x 4 * S x (j + 4) = x * S x (j + 1) + (x * x + 2) * S x j := by
      rw [show j + 4 = (j + 2) + 2 by ring, S_rec x (j + 2), show j + 2 + 1 = (j + 1) + 2 by ring, S_rec x (j + 1),
        show j + 1 + 1 = j + 2 by ring, S_rec x j, a6, a4]
      ring
    have p1 := mul_nonneg hx.le (S_nn hx (j + 1))
    linarith
  rcases (by omega : s = 4 ∨ s = 6 ∨ 8 ≤ s) with rfl | rfl | h8
  · rw [e4]
    have a := h4 m k hm (by omega)
    have p : 0 ≤ (x * x + 2) * S x (m - 4) := mul_nonneg (by positivity) (S_nn hx _)
    linarith
  · rw [e6]
    obtain rfl : k = m := by omega
    exact le_rfl
  · have h1 : zp x s * S x m ≤ (S x s + 2) * S x m := mul_le_mul_of_nonneg_right hz (S_nn hx m)
    refine le_trans h1 ?_
    by_cases hm4 : m = 4
    · subst hm4
      obtain rfl : s = k + 2 := by omega
      have a := h4 (k + 2) k (by omega) rfl
      have b : S x 4 ≤ S x (k + 2 - 4) := mono hx _ _ (by omega) (by omega)
      have c : 2 * S x 4 ≤ (x * x + 2) * S x (k + 2 - 4) :=
        mul_le_mul (by nlinarith) b (S_nn hx 4) (by positivity)
      nlinarith
    · have a := q6 hx s m k (by omega) (by omega) (by omega) hm4 (by omega) (by omega)
      have b : S x m ≤ S x k := mono hx m k (by omega) (by omega)
      nlinarith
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
theorem rMono {m m' : ℕ} {A : ℕ → ℝ → ℝ} (h : m ≤ m') (hA : RecF m A) : RecF m' A :=
  fun x j hj => hA x j (le_trans h hj)
theorem rShift {m0 m t : ℕ} {A : ℕ → ℝ → ℝ} (hA : RecF m0 A) (h : m0 + t ≤ m) : RecF m (fun n x => A (n - t) x) := by
  intro x j hj
  have := hA x (j - t) (by omega)
  simp only at this ⊢
  rw [show j + 2 - t = (j - t) + 2 by omega, show j + 1 - t = (j - t) + 1 by omega]
  exact this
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
theorem pAdd {A B P Q} (hA : Poly A P) (hB : Poly B Q) : Poly (fun n x => A n x + B n x) (fun n => padd (P n) (Q n)) :=
  fun n x => by simp only [hA n x, hB n x, ev_add]
theorem pMul {A B P Q} (hA : Poly A P) (hB : Poly B Q) : Poly (fun n x => A n x * B n x) (fun n => pmul (P n) (Q n)) :=
  fun n x => by simp only [hA n x, hB n x, ev_mul]
theorem pShift {A P} (hA : Poly A P) (g : ℕ → ℕ) : Poly (fun n x => A (g n) x) (fun n => P (g n)) :=
  fun n x => hA (g n) x
theorem pX : Poly (fun _ x => x) (fun _ => [0, 1]) := fun _ x => by simp
theorem pK (c : ℤ) : Poly (fun _ _ => (c : ℝ)) (fun _ => [c]) := fun _ x => by simp
theorem g2_nn (t : ℕ) : 0 ≤ g2 t := by
  unfold g2
  split <;> norm_num
def zP (t : ℕ) : List ℤ := padd (Sp t) [if t % 4 = 2 then 2 else 0]
def gP (t : ℕ) : List ℤ := [if t % 2 = 1 then 2 else 0]
def fP (t : ℕ) : List ℤ := [if t % 4 = 2 then 2 else 0]
theorem ev_fP (x : ℝ) (t : ℕ) : ev (fP t) x = f2 t := by
  simp only [fP, f2, ev_cons, ev_nil, mul_zero, add_zero]
  split <;> simp
theorem ev_gP (x : ℝ) (t : ℕ) : ev (gP t) x = g2 t := by
  simp only [gP, g2, ev_cons, ev_nil, mul_zero, add_zero]
  split <;> simp
theorem ev_zP (x : ℝ) (t : ℕ) : ev (zP t) x = zp x t := by
  have e : ev (zP t) x = S x t + ev (fP t) x := by rw [zP, ev_add, ev_Sp]; rfl
  rw [e, ev_fP, zp]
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
theorem ineq_mono {p q a b A B F : ℝ} (hq : 0 ≤ q) (h : q * (A ^ 2 + B ^ 2) ≤ p * F) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    q * (a ^ 2 + b ^ 2) ≤ p * F := by
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hq) h
  · exact sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  · exact sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
theorem ev_wp_nn (Q : ℕ) (l : List ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev (wp Q l) x := by
  induction l with
  | nil => simp [wp]
  | cons t l ih =>
    rw [wp, ev_mul]
    refine mul_nonneg ?_ ih
    simp only [ev_cons, ev_nil, mul_zero, add_zero, Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_add]
    positivity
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
def cAP (PA PB : ℕ → List ℤ) (t n : ℕ) : List ℤ := padd (padd (PA n) (pmul (zP t) (PA (n - t)))) (pmul (gP t) (PB (n - t)))
def cBP (PA PB : ℕ → List ℤ) (t n : ℕ) : List ℤ := padd (padd (PB n) (pmul (zP t) (PB (n - t)))) (pmul (gP t) (PA (n - t)))
def thAP (a b c n : ℕ) : List ℤ :=
  padd (padd (padd (padd (padd (Sp (n + 2)) (pmul (Sp (a + b)) (Sp (n + 2 - (a + b))))) (Sp n))
    (pmul (fP (a + b)) (Sp (n + 2 - (a + b))))) (pmul (fP (a + c)) (Sp (n + 2 - (a + c)))))
    (pmul (fP (b + c)) (Sp (n + 2 - (b + c))))
def thBP (a b c n : ℕ) : List ℤ :=
  padd (padd (pmul (gP (a + b)) (Sp (n + 2 - (a + b)))) (pmul (gP (a + c)) (Sp (n + 2 - (a + c)))))
    (pmul (gP (b + c)) (Sp (n + 2 - (b + c))))
def h124P (n : ℕ) : List ℤ := psm 2 (Sp (n - 1))
theorem p_cA {A B PA PB} (hA : Poly A PA) (hB : Poly B PB) (t : ℕ) : Poly (cA A B t) (cAP PA PB t) := by
  intro n x
  simp only [cA, cAP, ev_add, ev_mul, ev_zP, ev_gP, ← hA _ x, ← hB _ x]
theorem p_cB {A B PA PB} (hA : Poly A PA) (hB : Poly B PB) (t : ℕ) : Poly (cB A B t) (cBP PA PB t) := by
  intro n x
  simp only [cB, cBP, ev_add, ev_mul, ev_zP, ev_gP, ← hA _ x, ← hB _ x]
theorem p_thA (a b c : ℕ) : Poly (thA a b c) (thAP a b c) := by
  intro n x
  simp only [thA, thAP, ev_add, ev_mul, ev_fP, ev_Sp]
theorem p_thB (a b c : ℕ) : Poly (thB a b c) (thBP a b c) := by
  intro n x
  simp only [thB, thBP, ev_add, ev_mul, ev_gP, ev_Sp]
theorem p_h124 : Poly h124 h124P := by
  intro n x
  simp only [h124, h124P, ev_sm, ev_Sp]
  push_cast
  ring
theorem r_cA {m0 m t : ℕ} {A B : ℕ → ℝ → ℝ} (hA : RecF m0 A) (hB : RecF m0 B) (h : m0 + t ≤ m) : RecF m (cA A B t) :=
  rAdd (rAdd (rMono (by omega) hA) (rMul (fun x => zp x t) (rShift hA h))) (rMul (fun _ => g2 t) (rShift hB h))
theorem r_cB {m0 m t : ℕ} {A B : ℕ → ℝ → ℝ} (hA : RecF m0 A) (hB : RecF m0 B) (h : m0 + t ≤ m) : RecF m (cB A B t) :=
  rAdd (rAdd (rMono (by omega) hB) (rMul (fun x => zp x t) (rShift hB h))) (rMul (fun _ => g2 t) (rShift hA h))
theorem r_thA {m a b c : ℕ} (h1 : a + b ≤ m + 2) (h2 : a + c ≤ m + 2) (h3 : b + c ≤ m + 2) : RecF m (thA a b c) := by
  have s0 : RecF m (fun n x => S x n) := rSm (b := 0) (Nat.zero_le m)
  exact rAdd (rAdd (rAdd (rAdd (rAdd rSp (rMul (fun x => S x (a + b)) (rS h1))) s0)
    (rMul (fun _ => f2 (a + b)) (rS h1))) (rMul (fun _ => f2 (a + c)) (rS h2))) (rMul (fun _ => f2 (b + c)) (rS h3))
theorem r_thB {m a b c : ℕ} (h1 : a + b ≤ m + 2) (h2 : a + c ≤ m + 2) (h3 : b + c ≤ m + 2) : RecF m (thB a b c) :=
  rAdd (rAdd (rMul (fun _ => g2 (a + b)) (rS h1)) (rMul (fun _ => g2 (a + c)) (rS h2)))
    (rMul (fun _ => g2 (b + c)) (rS h3))
theorem r_h124 {m : ℕ} (h : 1 ≤ m) : RecF m h124 := rMul (fun _ => 2) (rSm h)
def fibP (u v : List ℤ) (j : ℕ) : List ℤ := padd (pmul v (Sp (j + 2))) (pmul u (Sp (j + 1)))
def exAP : ℕ → ℕ → ℕ → ℕ → List ℤ
  | 1, 2, 2, n => fibP [0, 3, 0, 1] [2, 0, 5, 0, 1] (n - 4)
  | 1, 5, 5, n => fibP [0, 11, 0, 29, 0, 26, 0, 9, 0, 1] [9, 0, 43, 0, 65, 0, 41, 0, 11, 0, 1] (n - 10)
  | 2, 2, 4, n => fibP [4, 0, 9, 0, 6, 0, 1] [0, 8, 0, 15, 0, 8, 0, 1] (n - 7)
  | 2, 4, 4, n => fibP [4, 0, 16, 0, 20, 0, 8, 0, 1] [0, 16, 0, 40, 0, 32, 0, 10, 0, 1] (n - 9)
  | 3, 3, 3, n => fibP [0, 7, 0, 13, 0, 7, 0, 1] [9, 0, 25, 0, 24, 0, 9, 0, 1] (n - 8)
  | _, _, _, _ => []
def exBP : ℕ → ℕ → ℕ → ℕ → List ℤ
  | 1, 2, 2, n => fibP [2] [0, 4] (n - 4)
  | _, _, _, _ => []
def exUP : ℕ → ℕ → ℕ → List ℤ
  | 1, 2, 2 => [0, 3, 0, 1]
  | 1, 5, 5 => [0, 11, 0, 29, 0, 26, 0, 9, 0, 1]
  | 2, 2, 4 => [4, 0, 9, 0, 6, 0, 1]
  | 2, 4, 4 => [4, 0, 16, 0, 20, 0, 8, 0, 1]
  | 3, 3, 3 => [0, 7, 0, 13, 0, 7, 0, 1]
  | _, _, _ => []
def eAP (a b c n : ℕ) : List ℤ := if n + 2 = a + b + c then exUP a b c else exAP a b c n
def eBP (a b c n : ℕ) : List ℤ := if n + 2 = a + b + c then gP (a + b) else exBP a b c n
theorem ev_fibP (x : ℝ) (u v : List ℤ) (j : ℕ) : ev (fibP u v j) x = fibc x (ev u x) (ev v x) j := by
  simp only [fibP, fibc, ev_add, ev_mul, ev_Sp]
theorem p_eA (a b c : ℕ) (h : Exc a b c) : Poly (eA a b c) (eAP a b c) := by
  intro n x
  unfold eA eAP
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    split <;> simp only [exU, exUP, exA, exAP, ev_fibP, ev_cons, ev_nil] <;> push_cast <;> ring_nf
theorem p_eB (a b c : ℕ) (h : Exc a b c) : Poly (eB a b c) (eBP a b c) := by
  intro n x
  unfold eB eBP
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    split <;> simp only [ev_gP, exB, exBP, ev_fibP, ev_cons, ev_nil] <;> push_cast <;> ring_nf
theorem fib_rec (x u v : ℝ) {k j : ℕ} (h : k ≤ j) :
    fibc x u v (j + 2 - k) = x * fibc x u v (j + 1 - k) + fibc x u v (j - k) := by
  rw [show j + 2 - k = (j - k) + 2 by omega, show j + 1 - k = (j - k) + 1 by omega]
  simp only [fibc]
  rw [show S x (j - k + 2 + 2) = x * S x (j - k + 1 + 2) + S x (j - k + 2) from S_rec x (j - k + 2),
    show S x (j - k + 2 + 1) = x * S x (j - k + 1 + 1) + S x (j - k + 1) from S_rec x (j - k + 1)]
  ring
theorem r_eA {m a b c : ℕ} (h : Exc a b c) (hm : 12 ≤ m) : RecF m (eA a b c) := by
  intro x j hj
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [eA] <;> rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] <;> simp only [exA] <;>
    (refine fib_rec x _ _ ?_; omega)
theorem r_eB {m a b c : ℕ} (h : Exc a b c) (hm : 12 ≤ m) : RecF m (eB a b c) := by
  intro x j hj
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [eB] <;> rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] <;> simp only [exB]
  · refine fib_rec x _ _ ?_
    omega
  all_goals simp
theorem S_mono {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i ≤ j) (hp : (j - i) % 2 = 0) : S x i ≤ S x j :=
  Bic.BicEven.mono' hx h hp
theorem S_exchange (x : ℝ) (c i j : ℕ) :
    S x c * S x (c + i + j) = S x (c + i) * S x (c + j) + (-1) ^ c * (S x (i + 1) * S x (j + 1)) := by
  have one : ∀ c, S x c * S x (c + i + 1) - S x (c + i) * S x (c + 1) = (-1) ^ c * S x (i + 1) := by
    intro c
    induction c with
    | zero => simp [S]
    | succ c ih =>
      rw [show c + 1 + i + 1 = (c + i) + 2 by ring, show c + 1 + i = c + i + 1 by ring,
        show c + 1 + 1 = c + 2 by ring, S_rec x (c + i), S_rec x c, pow_succ]
      linear_combination -ih
  have key : ∀ j, (S x c * S x (c + i + j) = S x (c + i) * S x (c + j) + (-1) ^ c * (S x (i + 1) * S x (j + 1))) ∧
      (S x c * S x (c + i + (j + 1)) = S x (c + i) * S x (c + (j + 1)) + (-1) ^ c * (S x (i + 1) * S x (j + 2))) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [S, mul_comm]
      · rw [show c + i + (0 + 1) = c + i + 1 by ring, show c + (0 + 1) = c + 1 by ring, S_two, mul_one]
        linear_combination one c
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show c + i + (j + 1 + 1) = (c + i + j) + 2 by ring, show c + (j + 1 + 1) = (c + j) + 2 by ring,
        show j + 1 + 2 = (j + 1) + 2 from rfl, S_rec x (c + i + j), S_rec x (c + j), S_rec x (j + 1),
        show c + i + j + 1 = c + i + (j + 1) by ring, show c + j + 1 = c + (j + 1) by ring,
        show j + 1 + 1 = j + 2 by ring]
      linear_combination x * ih.2 + ih.1
  exact (key j).1
theorem S_M_odd (x : ℝ) {a b c d : ℕ} (hb : b % 2 = 1) (hc : b ≤ c) (hd : b ≤ d) (h : c + d = a + b) :
    S x c * S x d = S x a * S x b + S x (c - b + 1) * S x (d - b + 1) := by
  have e := S_exchange x b (c - b) (d - b)
  rw [show b + (c - b) + (d - b) = a by omega, show b + (c - b) = c by omega,
    show b + (d - b) = d by omega, (Nat.odd_iff.2 hb).neg_one_pow] at e
  linear_combination -e
theorem S_le_M_odd {x : ℝ} (hx : 0 < x) {a b c d : ℕ} (hb : b % 2 = 1) (hc : b ≤ c) (hd : b ≤ d) (h : c + d = a + b) :
    S x a * S x b ≤ S x c * S x d := by
  rw [S_M_odd x hb hc hd h]
  exact le_add_of_nonneg_right (mul_nonneg (S_nn hx _) (S_nn hx _))
theorem S_prod_le {x : ℝ} (hx : 0 < x) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : S x a * S x b ≤ S x (a + b - 2) :=
  Bic.BicEven.prod_le hx a b ha hb
theorem Q_le_Q4 {x : ℝ} (hx : 0 < x) {k j M : ℕ} (hk : 3 ≤ k) (hj : j = 1 ∨ 3 ≤ j) (hM : M + 4 = k + j) :
    S x k * S x j ≤ S x 4 * S x M := by
  rcases hj with rfl | hj
  · have e : S x 1 = 0 := by simp [S]
    rw [e, mul_zero]
    exact mul_nonneg (S_nn hx 4) (S_nn hx M)
  · exact Bic.BicEven.Q4le hx k j M hk hj hM
theorem Q_le_Q6 {x : ℝ} (hx : 0 < x) {k j M : ℕ} (hk : 3 ≤ k) (hj : j = 1 ∨ 3 ≤ j) (hk4 : k ≠ 4) (hj4 : j ≠ 4)
    (hM : M + 6 = k + j) (h12 : 12 ≤ k + j) : S x k * S x j ≤ S x 6 * S x M := by
  rcases hj with rfl | hj
  · have e : S x 1 = 0 := by simp [S]
    rw [e, mul_zero]
    exact mul_nonneg (S_nn hx 6) (S_nn hx M)
  · exact Bic.BicOdd.q6 hx k j M hk hj hk4 hj4 hM h12
theorem E_le {x : ℝ} (hx : 0 < x) {s m k : ℕ} (hs : 4 ≤ s) (he : s % 2 = 0) (hm : 4 ≤ m) (hk : k + 6 = s + m) :
    zp x s * S x m ≤ (S x 6 + 2) * S x k :=
  Bic.BicOdd.E hx s m k hs he hm hk
theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := Bic.BicEven.zp_nn hx r
theorem zp_le (x : ℝ) (r : ℕ) : zp x r ≤ S x r + 2 := Bic.BicEven.zp_le r
end Tri.TriStep

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
def LT3eA : List Tm := [(1, [], 0, 0), (1, [3], 3, 0), (1, [], 2, 0), (1, [6], 6, 0), (2, [], 6, 0), (1, [6], 8, 0), (2, [], 8, 0), (1, [3, 6], 9, 0), (2, [3], 9, 0), (2, [], 6, 0), (2, [], 8, 0), (4, [], 12, 0)]
def LT3eB : List Tm := [(2, [], 3, 0), (1, [6], 9, 0), (2, [], 9, 0), (1, [6], 9, 0), (2, [], 9, 0), (2, [], 5, 0), (2, [], 7, 0), (4, [], 11, 0)]
def LT5eA : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (1, [], 2, 0), (1, [6], 6, 0), (2, [], 6, 0), (1, [6], 8, 0), (2, [], 8, 0), (1, [4, 6], 10, 0), (2, [4], 10, 0), (2, [], 6, 0), (2, [], 8, 0), (4, [], 12, 0)]
def LT5eB : List Tm := [(2, [], 5, 0), (2, [], 7, 0), (4, [], 11, 0), (2, [], 5, 0), (2, [], 7, 0), (4, [], 11, 0)]
def LBIeA : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (1, [], 2, 0), (1, [6], 6, 0), (2, [], 6, 0), (1, [6], 8, 0), (2, [], 8, 0), (1, [4, 6], 10, 0), (2, [4], 10, 0), (2, [], 6, 0), (2, [], 8, 0), (4, [], 12, 0), (2, [], 10, 0), (2, [], 12, 0), (4, [], 16, 0), (2, [], 10, 0), (2, [], 12, 0), (4, [], 16, 0)]
def LBIeB : List Tm := []
def LBXeA : List Tm := [(1, [], 0, 0), (1, [6], 6, 0), (1, [], 2, 0), (1, [6], 6, 0), (2, [], 6, 0), (1, [6], 8, 0), (2, [], 8, 0), (1, [6, 6], 12, 0), (2, [6], 12, 0), (2, [], 6, 0), (2, [], 8, 0), (4, [], 12, 0), (2, [], 6, 0), (2, [], 8, 0), (4, [], 12, 0), (2, [], 10, 0), (2, [], 12, 0), (4, [], 16, 0)]
def LBXeB : List Tm := []
def LT3oA : List Tm := [(1, [], 0, 0), (1, [3], 3, 0), (1, [], 2, 0), (1, [6], 6, 0), (1, [4], 6, 0), (1, [3, 4], 7, 0), (2, [], 6, 0), (2, [], 8, 0), (4, [], 8, 0), (4, [], 10, 0)]
def LT3oB : List Tm := [(2, [], 5, 0), (2, [3], 8, 0), (2, [], 7, 0), (4, [], 11, 0), (2, [], 3, 0), (2, [4], 7, 0), (2, [], 5, 0), (2, [], 7, 0)]
def LT5oA : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (1, [], 2, 0), (1, [6], 6, 0), (1, [4], 6, 0), (1, [4, 4], 8, 0), (2, [], 6, 0), (2, [], 8, 0), (4, [], 10, 0), (4, [], 10, 0)]
def LT5oB : List Tm := [(2, [], 5, 0), (2, [4], 9, 0), (2, [], 7, 0), (4, [], 11, 0), (2, [], 5, 0), (2, [], 7, 0), (2, [], 5, 0), (2, [], 7, 0)]
def LBXoA : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (1, [], 2, 0), (1, [6], 6, 0), (1, [4], 6, 0), (1, [4, 4], 8, 0), (2, [], 6, 0), (2, [], 8, 0), (2, [], 6, 0), (2, [], 8, 0), (2, [], 10, 0), (2, [], 12, 0)]
def LBXoB : List Tm := [(2, [], 5, 0), (2, [4], 9, 0), (2, [], 7, 0), (4, [], 11, 0), (4, [], 11, 0), (4, [], 15, 0)]
def PT33aA : List Tm := [(1, [], 0, 0), (1, [3], 3, 0), (1, [], 2, 0)]
def PT33aB : List Tm := [(2, [], 3, 0), (2, [], 5, 0)]
def PT33bA : List Tm := [(1, [], 0, 0), (1, [3], 3, 0), (1, [], 2, 0), (2, [], 10, 0)]
def PT33bB : List Tm := [(2, [], 3, 0), (2, [], 7, 0)]
def PT53aA : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (1, [], 2, 0)]
def PT53aB : List Tm := [(2, [], 5, 0), (2, [], 5, 0)]
def PT53bA : List Tm := [(1, [], 0, 0), (1, [6], 6, 0), (1, [], 2, 0), (2, [], 6, 0)]
def PT53bB : List Tm := [(2, [], 5, 0), (2, [], 5, 0)]
def PBX3A : List Tm := [(1, [], 0, 0), (1, [4], 4, 0), (1, [], 2, 0), (2, [], 6, 0), (2, [], 6, 0), (2, [], 10, 0)]
def PBX3B : List Tm := []
def LGeA : List Tm := [(2, [], 4, 0), (5, [3, 3], 4, 0), (1, [3, 3, 3, 3], 4, 0), (3, [3], 5, 0), (1, [3, 3, 3], 5, 0), (2, [], 6, 0), (5, [3, 3], 6, 0), (1, [3, 3, 3, 3], 6, 0), (3, [3], 7, 0), (1, [3, 3, 3], 7, 0), (4, [], 10, 0), (10, [3, 3], 10, 0), (2, [3, 3, 3, 3], 10, 0), (6, [3], 11, 0), (2, [3, 3, 3], 11, 0)]
def LGeB : List Tm := [(4, [3], 4, 0), (2, [], 5, 0), (4, [3], 6, 0), (2, [], 7, 0), (8, [3], 10, 0), (4, [], 11, 0)]
def LGoA : List Tm := [(2, [], 4, 0), (5, [3, 3], 4, 0), (1, [3, 3, 3, 3], 4, 0), (3, [3], 5, 0), (1, [3, 3, 3], 5, 0), (2, [], 6, 0), (5, [3, 3], 6, 0), (1, [3, 3, 3, 3], 6, 0), (3, [3], 7, 0), (1, [3, 3, 3], 7, 0), (8, [3], 9, 0), (4, [], 10, 0)]
def LGoB : List Tm := [(4, [3], 4, 0), (2, [], 5, 0), (4, [3], 6, 0), (2, [], 7, 0), (4, [], 9, 0), (10, [3, 3], 9, 0), (2, [3, 3, 3, 3], 9, 0), (6, [3], 10, 0), (2, [3, 3, 3], 10, 0)]
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
set_option maxRecDepth 20000 in
theorem cT3e_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LT3eA) n x ^ 2 + (cmp LT3eB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LT3eA) (p_cmp LT3eB) (m := 20) (by omega) (r_cmp (m := 20) LT3eA (by decide)) (r_cmp (m := 20) LT3eB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cBIe_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 704, 811, 2548]) x * ((cmp LBIeA) n x ^ 2 + (cmp LBIeB) n x ^ 2) ≤ ev (wp 1000 [1, 377, 1227, 2454]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LBIeA) (p_cmp LBIeB) (m := 23) (by omega) (r_cmp (m := 23) LBIeA (by decide)) (r_cmp (m := 23) LBIeB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT5o_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LT5oA) n x ^ 2 + (cmp LT5oB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LT5oA) (p_cmp LT5oB) (m := 20) (by omega) (r_cmp (m := 20) LT5oA (by decide)) (r_cmp (m := 20) LT5oB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT33a_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 769, 769, 770, 770, 2273]) x * ((cA (cmp PT33aA) (cmp PT33aB) 3) n x ^ 2 + (cB (cmp PT33aA) (cmp PT33aB) 3) n x ^ 2) ≤ ev (wp 1000 [67, 276, 276, 1574, 1575, 1576]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PT33aA) (p_cmp PT33aB) 3) (p_cB (p_cmp PT33aA) (p_cmp PT33aB) 3) (m := 23) (by omega) (r_cA (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PT33aA (by decide)) (r_cmp (m := 20) PT33aB (by decide)) (by omega)) (r_cB (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PT33aA (by decide)) (r_cmp (m := 20) PT33aB (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT53b_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [845, 851, 978, 2146]) x * ((cA (cmp PT53bA) (cmp PT53bB) 3) n x ^ 2 + (cB (cmp PT53bA) (cmp PT53bB) 3) n x ^ 2) ≤ ev (wp 1000 [253, 1411, 1528, 1621]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PT53bA) (p_cmp PT53bB) 3) (p_cB (p_cmp PT53bA) (p_cmp PT53bB) 3) (m := 20) (by omega) (r_cA (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PT53bA (by decide)) (r_cmp (m := 17) PT53bB (by decide)) (by omega)) (r_cB (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PT53bA (by decide)) (r_cmp (m := 17) PT53bB (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cG3_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 769, 769, 770, 770, 2273]) x * ((cA (eA 1 2 2) (eB 1 2 2) 3) n x ^ 2 + (cB (eA 1 2 2) (eB 1 2 2) 3) n x ^ 2) ≤ ev (wp 1000 [67, 276, 276, 1574, 1575, 1576]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_eA 1 2 2 (show Exc 1 2 2 by simp [Exc])) (p_eB 1 2 2 (show Exc 1 2 2 by simp [Exc])) 3) (p_cB (p_eA 1 2 2 (show Exc 1 2 2 by simp [Exc])) (p_eB 1 2 2 (show Exc 1 2 2 by simp [Exc])) 3) (m := 23) (by omega) (r_cA (m0 := 20) (m := 23) (t := 3) (r_eA (m := 20) (show Exc 1 2 2 by simp [Exc]) (by omega)) (r_eB (m := 20) (show Exc 1 2 2 by simp [Exc]) (by omega)) (by omega)) (r_cB (m0 := 20) (m := 23) (t := 3) (r_eA (m := 20) (show Exc 1 2 2 by simp [Exc]) (by omega)) (r_eB (m := 20) (show Exc 1 2 2 by simp [Exc]) (by omega)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT43_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [845, 851, 978, 2146]) x * ((cA (thA 1 2 4) h124 3) n x ^ 2 + (cB (thA 1 2 4) h124 3) n x ^ 2) ≤ ev (wp 1000 [253, 1411, 1528, 1621]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_thA 1 2 4) p_h124 3) (p_cB (p_thA 1 2 4) p_h124 3) (m := 20) (by omega) (r_cA (m0 := 17) (m := 20) (t := 3) (r_thA (m := 17) (by omega) (by omega) (by omega)) (r_h124 (m := 17) (by omega)) (by omega)) (r_cB (m0 := 17) (m := 20) (t := 3) (r_thA (m := 17) (by omega) (by omega) (by omega)) (r_h124 (m := 17) (by omega)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cU31_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 626, 629, 635, 2104]) x * ((fun n x => ((2 : ℤ) : ℝ) * (fun n x => (thB 1 2 5) (n - 3) x) n x) n x ^ 2 + (cB (thA 1 2 5) (thB 1 2 5) 3) n x ^ 2) ≤ ev (wp 1000 [90, 299, 300, 1648, 1651]) x * Tri.F n x ^ 2 :=
  cone_ineq (pMul (pK 2) (pShift (p_thB 1 2 5) (fun n => n - 3))) (p_cB (p_thA 1 2 5) (p_thB 1 2 5) 3) (m := 23) (by omega) (rMul (fun x => ((2 : ℤ) : ℝ)) (rShift (m0 := 20) (m := 23) (t := 3) (r_thB (m := 20) (by omega) (by omega) (by omega)) (by omega))) (r_cB (m0 := 20) (m := 23) (t := 3) (r_thA (m := 20) (by omega) (by omega) (by omega)) (r_thB (m := 20) (by omega) (by omega) (by omega)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
set_option maxRecDepth 20000 in
theorem cT3e_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 569, 570, 571, 2284, 3366]) x * ((cmp LT3eA) n x ^ 2 + (cmp LT3eB) n x ^ 2) ≤ ev (wp 1000 [93, 305, 305, 1057, 2258, 3337]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LT3eA) (p_cmp LT3eB) (m := 23) (by omega) (r_cmp (m := 23) LT3eA (by decide)) (r_cmp (m := 23) LT3eB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cBXe_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LBXeA) n x ^ 2 + (cmp LBXeB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LBXeA) (p_cmp LBXeB) (m := 20) (by omega) (r_cmp (m := 20) LBXeA (by decide)) (r_cmp (m := 20) LBXeB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT5o_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 479, 1700, 2600]) x * ((cmp LT5oA) n x ^ 2 + (cmp LT5oB) n x ^ 2) ≤ ev (wp 1000 [97, 240, 2218, 2218]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LT5oA) (p_cmp LT5oB) (m := 23) (by omega) (r_cmp (m := 23) LT5oA (by decide)) (r_cmp (m := 23) LT5oB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT33b_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [845, 851, 978, 2146]) x * ((cA (cmp PT33bA) (cmp PT33bB) 3) n x ^ 2 + (cB (cmp PT33bA) (cmp PT33bB) 3) n x ^ 2) ≤ ev (wp 1000 [253, 1411, 1528, 1621]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PT33bA) (p_cmp PT33bB) 3) (p_cB (p_cmp PT33bA) (p_cmp PT33bB) 3) (m := 20) (by omega) (r_cA (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PT33bA (by decide)) (r_cmp (m := 17) PT33bB (by decide)) (by omega)) (r_cB (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PT33bA (by decide)) (r_cmp (m := 17) PT33bB (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT53b_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 626, 629, 635, 2104]) x * ((cA (cmp PT53bA) (cmp PT53bB) 3) n x ^ 2 + (cB (cmp PT53bA) (cmp PT53bB) 3) n x ^ 2) ≤ ev (wp 1000 [90, 299, 300, 1648, 1651]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PT53bA) (p_cmp PT53bB) 3) (p_cB (p_cmp PT53bA) (p_cmp PT53bB) 3) (m := 23) (by omega) (r_cA (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PT53bA (by decide)) (r_cmp (m := 20) PT53bB (by decide)) (by omega)) (r_cB (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PT53bA (by decide)) (r_cmp (m := 20) PT53bB (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cGe_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LGeA) n x ^ 2 + (cmp LGeB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LGeA) (p_cmp LGeB) (m := 20) (by omega) (r_cmp (m := 20) LGeA (by decide)) (r_cmp (m := 20) LGeB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT43_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 653, 654, 654, 2320]) x * ((cA (thA 1 2 4) h124 3) n x ^ 2 + (cB (thA 1 2 4) h124 3) n x ^ 2) ≤ ev (wp 1000 [83, 293, 293, 1803, 1803]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_thA 1 2 4) p_h124 3) (p_cB (p_thA 1 2 4) p_h124 3) (m := 23) (by omega) (r_cA (m0 := 20) (m := 23) (t := 3) (r_thA (m := 20) (by omega) (by omega) (by omega)) (r_h124 (m := 20) (by omega)) (by omega)) (r_cB (m0 := 20) (m := 23) (t := 3) (r_thA (m := 20) (by omega) (by omega) (by omega)) (r_h124 (m := 20) (by omega)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
set_option maxRecDepth 20000 in
theorem cT5e_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LT5eA) n x ^ 2 + (cmp LT5eB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LT5eA) (p_cmp LT5eB) (m := 20) (by omega) (r_cmp (m := 20) LT5eA (by decide)) (r_cmp (m := 20) LT5eB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cBXe_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 704, 811, 2548]) x * ((cmp LBXeA) n x ^ 2 + (cmp LBXeB) n x ^ 2) ≤ ev (wp 1000 [1, 377, 1227, 2454]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LBXeA) (p_cmp LBXeB) (m := 23) (by omega) (r_cmp (m := 23) LBXeA (by decide)) (r_cmp (m := 23) LBXeB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cBXo_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LBXoA) n x ^ 2 + (cmp LBXoB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LBXoA) (p_cmp LBXoB) (m := 20) (by omega) (r_cmp (m := 20) LBXoA (by decide)) (r_cmp (m := 20) LBXoB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT33b_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 626, 629, 635, 2104]) x * ((cA (cmp PT33bA) (cmp PT33bB) 3) n x ^ 2 + (cB (cmp PT33bA) (cmp PT33bB) 3) n x ^ 2) ≤ ev (wp 1000 [90, 299, 300, 1648, 1651]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PT33bA) (p_cmp PT33bB) 3) (p_cB (p_cmp PT33bA) (p_cmp PT33bB) 3) (m := 23) (by omega) (r_cA (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PT33bA (by decide)) (r_cmp (m := 20) PT33bB (by decide)) (by omega)) (r_cB (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PT33bA (by decide)) (r_cmp (m := 20) PT33bB (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cBX3_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cA (cmp PBX3A) (cmp PBX3B) 3) n x ^ 2 + (cB (cmp PBX3A) (cmp PBX3B) 3) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PBX3A) (p_cmp PBX3B) 3) (p_cB (p_cmp PBX3A) (p_cmp PBX3B) 3) (m := 20) (by omega) (r_cA (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PBX3A (by decide)) (r_cmp (m := 17) PBX3B (by decide)) (by omega)) (r_cB (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PBX3A (by decide)) (r_cmp (m := 17) PBX3B (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cGe_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 653, 654, 654, 2320]) x * ((cmp LGeA) n x ^ 2 + (cmp LGeB) n x ^ 2) ≤ ev (wp 1000 [83, 293, 293, 1803, 1803]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LGeA) (p_cmp LGeB) (m := 23) (by omega) (r_cmp (m := 23) LGeA (by decide)) (r_cmp (m := 23) LGeB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cU30_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((fun n x => (thA 1 2 5) n x + (fun n x => x * (fun n x => (thA 1 2 5) (n - 3) x) n x) n x) n x ^ 2 + (cB (thA 1 2 5) (thB 1 2 5) 3) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (pAdd (p_thA 1 2 5) (pMul pX (pShift (p_thA 1 2 5) (fun n => n - 3)))) (p_cB (p_thA 1 2 5) (p_thB 1 2 5) 3) (m := 20) (by omega) (rAdd (r_thA (m := 20) (by omega) (by omega) (by omega)) (rMul (fun x => x) (rShift (m0 := 17) (m := 20) (t := 3) (r_thA (m := 17) (by omega) (by omega) (by omega)) (by omega)))) (r_cB (m0 := 17) (m := 20) (t := 3) (r_thA (m := 17) (by omega) (by omega) (by omega)) (r_thB (m := 17) (by omega) (by omega) (by omega)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
set_option maxRecDepth 20000 in
theorem cT5e_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 479, 1700, 2600]) x * ((cmp LT5eA) n x ^ 2 + (cmp LT5eB) n x ^ 2) ≤ ev (wp 1000 [97, 240, 2218, 2218]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LT5eA) (p_cmp LT5eB) (m := 23) (by omega) (r_cmp (m := 23) LT5eA (by decide)) (r_cmp (m := 23) LT5eB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT3o_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LT3oA) n x ^ 2 + (cmp LT3oB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LT3oA) (p_cmp LT3oB) (m := 20) (by omega) (r_cmp (m := 20) LT3oA (by decide)) (r_cmp (m := 20) LT3oB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cBXo_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 479, 1700, 2600]) x * ((cmp LBXoA) n x ^ 2 + (cmp LBXoB) n x ^ 2) ≤ ev (wp 1000 [97, 240, 2218, 2218]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LBXoA) (p_cmp LBXoB) (m := 23) (by omega) (r_cmp (m := 23) LBXoA (by decide)) (r_cmp (m := 23) LBXoB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT53a_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cA (cmp PT53aA) (cmp PT53aB) 3) n x ^ 2 + (cB (cmp PT53aA) (cmp PT53aB) 3) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PT53aA) (p_cmp PT53aB) 3) (p_cB (p_cmp PT53aA) (p_cmp PT53aB) 3) (m := 20) (by omega) (r_cA (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PT53aA (by decide)) (r_cmp (m := 17) PT53aB (by decide)) (by omega)) (r_cB (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PT53aA (by decide)) (r_cmp (m := 17) PT53aB (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cBX3_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 479, 1700, 2600]) x * ((cA (cmp PBX3A) (cmp PBX3B) 3) n x ^ 2 + (cB (cmp PBX3A) (cmp PBX3B) 3) n x ^ 2) ≤ ev (wp 1000 [97, 240, 2218, 2218]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PBX3A) (p_cmp PBX3B) 3) (p_cB (p_cmp PBX3A) (p_cmp PBX3B) 3) (m := 23) (by omega) (r_cA (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PBX3A (by decide)) (r_cmp (m := 20) PBX3B (by decide)) (by omega)) (r_cB (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PBX3A (by decide)) (r_cmp (m := 20) PBX3B (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cGo_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LGoA) n x ^ 2 + (cmp LGoB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LGoA) (p_cmp LGoB) (m := 20) (by omega) (r_cmp (m := 20) LGoA (by decide)) (r_cmp (m := 20) LGoB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cU30_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 626, 629, 635, 2104]) x * ((fun n x => (thA 1 2 5) n x + (fun n x => x * (fun n x => (thA 1 2 5) (n - 3) x) n x) n x) n x ^ 2 + (cB (thA 1 2 5) (thB 1 2 5) 3) n x ^ 2) ≤ ev (wp 1000 [90, 299, 300, 1648, 1651]) x * Tri.F n x ^ 2 :=
  cone_ineq (pAdd (p_thA 1 2 5) (pMul pX (pShift (p_thA 1 2 5) (fun n => n - 3)))) (p_cB (p_thA 1 2 5) (p_thB 1 2 5) 3) (m := 23) (by omega) (rAdd (r_thA (m := 23) (by omega) (by omega) (by omega)) (rMul (fun x => x) (rShift (m0 := 20) (m := 23) (t := 3) (r_thA (m := 20) (by omega) (by omega) (by omega)) (by omega)))) (r_cB (m0 := 20) (m := 23) (t := 3) (r_thA (m := 20) (by omega) (by omega) (by omega)) (r_thB (m := 20) (by omega) (by omega) (by omega)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
set_option maxRecDepth 20000 in
theorem cBIe_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((cmp LBIeA) n x ^ 2 + (cmp LBIeB) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LBIeA) (p_cmp LBIeB) (m := 20) (by omega) (r_cmp (m := 20) LBIeA (by decide)) (r_cmp (m := 20) LBIeB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT3o_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 569, 570, 571, 2284, 3366]) x * ((cmp LT3oA) n x ^ 2 + (cmp LT3oB) n x ^ 2) ≤ ev (wp 1000 [93, 305, 305, 1057, 2258, 3337]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LT3oA) (p_cmp LT3oB) (m := 23) (by omega) (r_cmp (m := 23) LT3oA (by decide)) (r_cmp (m := 23) LT3oB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT33a_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [930, 930, 931, 2364]) x * ((cA (cmp PT33aA) (cmp PT33aB) 3) n x ^ 2 + (cB (cmp PT33aA) (cmp PT33aB) 3) n x ^ 2) ≤ ev (wp 1000 [195, 1642, 1654, 1658]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PT33aA) (p_cmp PT33aB) 3) (p_cB (p_cmp PT33aA) (p_cmp PT33aB) 3) (m := 20) (by omega) (r_cA (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PT33aA (by decide)) (r_cmp (m := 17) PT33aB (by decide)) (by omega)) (r_cB (m0 := 17) (m := 20) (t := 3) (r_cmp (m := 17) PT33aA (by decide)) (r_cmp (m := 17) PT33aB (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cT53a_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 569, 570, 571, 2284, 3366]) x * ((cA (cmp PT53aA) (cmp PT53aB) 3) n x ^ 2 + (cB (cmp PT53aA) (cmp PT53aB) 3) n x ^ 2) ≤ ev (wp 1000 [93, 305, 305, 1057, 2258, 3337]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_cmp PT53aA) (p_cmp PT53aB) 3) (p_cB (p_cmp PT53aA) (p_cmp PT53aB) 3) (m := 23) (by omega) (r_cA (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PT53aA (by decide)) (r_cmp (m := 20) PT53aB (by decide)) (by omega)) (r_cB (m0 := 20) (m := 23) (t := 3) (r_cmp (m := 20) PT53aA (by decide)) (r_cmp (m := 20) PT53aB (by decide)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cG3_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [930, 930, 931, 2364]) x * ((cA (eA 1 2 2) (eB 1 2 2) 3) n x ^ 2 + (cB (eA 1 2 2) (eB 1 2 2) 3) n x ^ 2) ≤ ev (wp 1000 [195, 1642, 1654, 1658]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cA (p_eA 1 2 2 (show Exc 1 2 2 by simp [Exc])) (p_eB 1 2 2 (show Exc 1 2 2 by simp [Exc])) 3) (p_cB (p_eA 1 2 2 (show Exc 1 2 2 by simp [Exc])) (p_eB 1 2 2 (show Exc 1 2 2 by simp [Exc])) 3) (m := 20) (by omega) (r_cA (m0 := 17) (m := 20) (t := 3) (r_eA (m := 17) (show Exc 1 2 2 by simp [Exc]) (by omega)) (r_eB (m := 17) (show Exc 1 2 2 by simp [Exc]) (by omega)) (by omega)) (r_cB (m0 := 17) (m := 20) (t := 3) (r_eA (m := 17) (show Exc 1 2 2 by simp [Exc]) (by omega)) (r_eB (m := 17) (show Exc 1 2 2 by simp [Exc]) (by omega)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cGo_o (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [0, 626, 629, 635, 2104]) x * ((cmp LGoA) n x ^ 2 + (cmp LGoB) n x ^ 2) ≤ ev (wp 1000 [90, 299, 300, 1648, 1651]) x * Tri.F n x ^ 2 :=
  cone_ineq (p_cmp LGoA) (p_cmp LGoB) (m := 23) (by omega) (r_cmp (m := 23) LGoA (by decide)) (r_cmp (m := 23) LGoB (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
set_option maxRecDepth 20000 in
theorem cU31_e (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) (x : ℝ) (hx : 0 < x) :
    ev (wp 1000 [435, 1439, 1493, 2405]) x * ((fun n x => ((2 : ℤ) : ℝ) * (fun n x => (thB 1 2 5) (n - 3) x) n x) n x ^ 2 + (cB (thA 1 2 5) (thB 1 2 5) 3) n x ^ 2) ≤ ev (wp 1000 [273, 1514, 1969, 2010]) x * Tri.F n x ^ 2 :=
  cone_ineq (pMul (pK 2) (pShift (p_thB 1 2 5) (fun n => n - 3))) (p_cB (p_thA 1 2 5) (p_thB 1 2 5) 3) (m := 20) (by omega) (rMul (fun x => ((2 : ℤ) : ℝ)) (rShift (m0 := 17) (m := 20) (t := 3) (r_thB (m := 17) (by omega) (by omega) (by omega)) (by omega))) (r_cB (m0 := 17) (m := 20) (t := 3) (r_thA (m := 17) (by omega) (by omega) (by omega)) (r_thB (m := 17) (by omega) (by omega) (by omega)) (by omega)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0
    (by decide) (by decide) n hn (by omega) x hx
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
set_option maxRecDepth 20000 in
theorem beat_T3e (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LT3eA) n x ∧ |B x| ≤ (cmp LT3eB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cT3e_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [93, 305, 305, 1057, 2258, 3337] [0, 569, 570, 571, 2284, 3366] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 569, 570, 571, 2284, 3366] hx.le) (cT3e_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_T5e (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LT5eA) n x ∧ |B x| ≤ (cmp LT5eB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cT5e_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [97, 240, 2218, 2218] [0, 479, 1700, 2600] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 479, 1700, 2600] hx.le) (cT5e_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_BIe (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LBIeA) n x ∧ |B x| ≤ (cmp LBIeB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cBIe_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [1, 377, 1227, 2454] [0, 704, 811, 2548] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 704, 811, 2548] hx.le) (cBIe_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_BXe (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LBXeA) n x ∧ |B x| ≤ (cmp LBXeB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cBXe_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [1, 377, 1227, 2454] [0, 704, 811, 2548] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 704, 811, 2548] hx.le) (cBXe_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_T3o (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LT3oA) n x ∧ |B x| ≤ (cmp LT3oB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cT3o_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [93, 305, 305, 1057, 2258, 3337] [0, 569, 570, 571, 2284, 3366] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 569, 570, 571, 2284, 3366] hx.le) (cT3o_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_T5o (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LT5oA) n x ∧ |B x| ≤ (cmp LT5oB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cT5o_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [97, 240, 2218, 2218] [0, 479, 1700, 2600] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 479, 1700, 2600] hx.le) (cT5o_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_BXo (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LBXoA) n x ∧ |B x| ≤ (cmp LBXoB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cBXo_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [97, 240, 2218, 2218] [0, 479, 1700, 2600] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 479, 1700, 2600] hx.le) (cBXo_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_T33a (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cA (cmp PT33aA) (cmp PT33aB) 3) n x ∧ |B x| ≤ (cB (cmp PT33aA) (cmp PT33aB) 3) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [195, 1642, 1654, 1658] [930, 930, 931, 2364] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [930, 930, 931, 2364] hx.le) (cT33a_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [67, 276, 276, 1574, 1575, 1576] [0, 769, 769, 770, 770, 2273] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 769, 769, 770, 770, 2273] hx.le) (cT33a_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_T33b (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cA (cmp PT33bA) (cmp PT33bB) 3) n x ∧ |B x| ≤ (cB (cmp PT33bA) (cmp PT33bB) 3) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [253, 1411, 1528, 1621] [845, 851, 978, 2146] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [845, 851, 978, 2146] hx.le) (cT33b_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [90, 299, 300, 1648, 1651] [0, 626, 629, 635, 2104] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 626, 629, 635, 2104] hx.le) (cT33b_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_T53a (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cA (cmp PT53aA) (cmp PT53aB) 3) n x ∧ |B x| ≤ (cB (cmp PT53aA) (cmp PT53aB) 3) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cT53a_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [93, 305, 305, 1057, 2258, 3337] [0, 569, 570, 571, 2284, 3366] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 569, 570, 571, 2284, 3366] hx.le) (cT53a_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_T53b (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cA (cmp PT53bA) (cmp PT53bB) 3) n x ∧ |B x| ≤ (cB (cmp PT53bA) (cmp PT53bB) 3) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [253, 1411, 1528, 1621] [845, 851, 978, 2146] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [845, 851, 978, 2146] hx.le) (cT53b_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [90, 299, 300, 1648, 1651] [0, 626, 629, 635, 2104] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 626, 629, 635, 2104] hx.le) (cT53b_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_BX3 (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cA (cmp PBX3A) (cmp PBX3B) 3) n x ∧ |B x| ≤ (cB (cmp PBX3A) (cmp PBX3B) 3) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cBX3_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [97, 240, 2218, 2218] [0, 479, 1700, 2600] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 479, 1700, 2600] hx.le) (cBX3_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_G3 (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cA (eA 1 2 2) (eB 1 2 2) 3) n x ∧ |B x| ≤ (cB (eA 1 2 2) (eB 1 2 2) 3) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [195, 1642, 1654, 1658] [930, 930, 931, 2364] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [930, 930, 931, 2364] hx.le) (cG3_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [67, 276, 276, 1574, 1575, 1576] [0, 769, 769, 770, 770, 2273] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 769, 769, 770, 770, 2273] hx.le) (cG3_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_Ge (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LGeA) n x ∧ |B x| ≤ (cmp LGeB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cGe_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [83, 293, 293, 1803, 1803] [0, 653, 654, 654, 2320] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 653, 654, 654, 2320] hx.le) (cGe_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_Go (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cmp LGoA) n x ∧ |B x| ≤ (cmp LGoB) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cGo_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [90, 299, 300, 1648, 1651] [0, 626, 629, 635, 2104] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 626, 629, 635, 2104] hx.le) (cGo_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_T43 (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → |A x| ≤ (cA (thA 1 2 4) h124 3) n x ∧ |B x| ≤ (cB (thA 1 2 4) h124 3) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [253, 1411, 1528, 1621] [845, 851, 978, 2146] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [845, 851, 978, 2146] hx.le) (cT43_e n (by omega) hp x hx) (h x hx).1 (h x hx).2
  · refine beat_of_ineq 1000 [83, 293, 293, 1803, 1803] [0, 653, 654, 654, 2320] (by norm_num) rfl (by decide) (fun x hx => ?_)
    exact ineq_mono (ev_wp_nn 1000 [0, 653, 654, 654, 2320] hx.le) (cT43_o n (by omega) hp x hx) (h x hx).1 (h x hx).2
set_option maxRecDepth 20000 in
theorem beat_U3 (n : ℕ) (hn : Rg n) (A B : ℝ → ℝ)
    (hA : ∀ x : ℝ, 0 < x → A x = max ((fun n x => (thA 1 2 5) n x + (fun n x => x * (fun n x => (thA 1 2 5) (n - 3) x) n x) n x) n x) ((fun n x => ((2 : ℤ) : ℝ) * (fun n x => (thB 1 2 5) (n - 3) x) n x) n x))
    (hB : ∀ x : ℝ, 0 < x → |B x| ≤ (cB (thA 1 2 5) (thB 1 2 5) 3) n x) (hA0 : ∀ x : ℝ, 0 < x → 0 ≤ (fun n x => (thA 1 2 5) n x + (fun n x => x * (fun n x => (thA 1 2 5) (n - 3) x) n x) n x) n x ∧ 0 ≤ (fun n x => ((2 : ℤ) : ℝ) * (fun n x => (thB 1 2 5) (n - 3) x) n x) n x) : Beat n A B := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_of_ineq 1000 [273, 1514, 1969, 2010] [435, 1439, 1493, 2405] (by norm_num) rfl (by decide) (fun x hx => ?_)
    have h0 := hA0 x hx
    have hb := hB x hx
    rcases max_choice ((fun n x => (thA 1 2 5) n x + (fun n x => x * (fun n x => (thA 1 2 5) (n - 3) x) n x) n x) n x) ((fun n x => ((2 : ℤ) : ℝ) * (fun n x => (thB 1 2 5) (n - 3) x) n x) n x) with h | h <;> rw [hA x hx, h]
    · exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cU30_e n (by omega) hp x hx) (abs_of_nonneg h0.1).le hb
    · exact ineq_mono (ev_wp_nn 1000 [435, 1439, 1493, 2405] hx.le) (cU31_e n (by omega) hp x hx) (abs_of_nonneg h0.2).le hb
  · refine beat_of_ineq 1000 [90, 299, 300, 1648, 1651] [0, 626, 629, 635, 2104] (by norm_num) rfl (by decide) (fun x hx => ?_)
    have h0 := hA0 x hx
    have hb := hB x hx
    rcases max_choice ((fun n x => (thA 1 2 5) n x + (fun n x => x * (fun n x => (thA 1 2 5) (n - 3) x) n x) n x) n x) ((fun n x => ((2 : ℤ) : ℝ) * (fun n x => (thB 1 2 5) (n - 3) x) n x) n x) with h | h <;> rw [hA x hx, h]
    · exact ineq_mono (ev_wp_nn 1000 [0, 626, 629, 635, 2104] hx.le) (cU30_o n (by omega) hp x hx) (abs_of_nonneg h0.1).le hb
    · exact ineq_mono (ev_wp_nn 1000 [0, 626, 629, 635, 2104] hx.le) (cU31_o n (by omega) hp x hx) (abs_of_nonneg h0.2).le hb
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
def thG (l p q r n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + S x l * S x (n + 2 - l) + S x n + ((if p % 4 = 2 then 2 * S x (n + 2 - p) else 0)
    + (if q % 4 = 2 then 2 * S x (n + 2 - q) else 0) + (if r % 4 = 2 then 2 * S x (n + 2 - r) else 0))
def thH (p q r n : ℕ) (x : ℝ) : ℝ :=
  (if p % 2 = 1 then 2 * S x (n + 2 - p) else 0) + (if q % 2 = 1 then 2 * S x (n + 2 - q) else 0)
    + (if r % 2 = 1 then 2 * S x (n + 2 - r) else 0)
theorem thA_eq (a b c : ℕ) : thA a b c = thG (a + b) (a + b) (a + c) (b + c) := by
  funext n x
  unfold thA thG f2
  split_ifs <;> ring
theorem thB_eq (a b c : ℕ) : thB a b c = thH (a + b) (a + c) (b + c) := by
  funext n x
  unfold thB thH g2
  split_ifs <;> ring
theorem h124_eq (n : ℕ) (x : ℝ) : h124 n x = thH 3 0 0 n x := by
  have e : n + 2 - 3 = n - 1 := by omega
  simp [h124, thH, e]
def base (l n t : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + S x l * S x (n + 2 - l) + S x n
    + zp x t * (S x (n + 2 - t) + S x l * S x (n + 2 - t - l) + S x (n - t))
def Phi (t c n : ℕ) (x : ℝ) : ℝ := 2 * S x (n + 2 - c) + 2 * zp x t * S x (n + 2 - t - c)
def Ph (t c n : ℕ) (x : ℝ) : ℝ := 4 * S x (n + 2 - t - c)
def sA (t p q r n : ℕ) (x : ℝ) : ℝ :=
  (if p % 4 = 2 then Phi t p n x else 0) + (if q % 4 = 2 then Phi t q n x else 0) + (if r % 4 = 2 then Phi t r n x else 0)
def sB (t p q r n : ℕ) (x : ℝ) : ℝ :=
  (if p % 2 = 1 then Phi t p n x else 0) + (if q % 2 = 1 then Phi t q n x else 0) + (if r % 2 = 1 then Phi t r n x else 0)
def yA (t p q r n : ℕ) (x : ℝ) : ℝ :=
  (if p % 4 = 2 then Ph t p n x else 0) + (if q % 4 = 2 then Ph t q n x else 0) + (if r % 4 = 2 then Ph t r n x else 0)
def yB (t p q r n : ℕ) (x : ℝ) : ℝ :=
  (if p % 2 = 1 then Ph t p n x else 0) + (if q % 2 = 1 then Ph t q n x else 0) + (if r % 2 = 1 then Ph t r n x else 0)
theorem even_id {t n : ℕ} (l p q r u v w : ℕ) (ht : t % 2 = 0) (htn : t ≤ n) (x : ℝ) :
    cA (thG l p q r) (thH u v w) t n x = base l n t x + sA t p q r n x ∧
    cB (thG l p q r) (thH u v w) t n x = sB t u v w n x := by
  have e : ∀ c, n - t + 2 - c = n + 2 - t - c := fun c => by omega
  have e2 : n - t + 2 = n + 2 - t := by omega
  have eg : g2 t = 0 := by rw [g2, if_neg (by omega)]
  refine ⟨?_, ?_⟩
  · simp only [cA, thG, thH, base, sA, Phi, e, eg]
    rw [e2]
    split_ifs <;> ring
  · simp only [cB, thG, thH, sB, Phi, e, eg]
    split_ifs <;> ring
theorem odd_id {t n : ℕ} (l p q r u v w : ℕ) (ht : t % 2 = 1) (htn : t ≤ n) (x : ℝ) :
    cA (thG l p q r) (thH u v w) t n x = base l n t x + sA t p q r n x + yB t u v w n x ∧
    cB (thG l p q r) (thH u v w) t n x
      = 2 * (S x (n + 2 - t) + S x l * S x (n + 2 - t - l) + S x (n - t)) + sB t u v w n x + yA t p q r n x := by
  have e : ∀ c, n - t + 2 - c = n + 2 - t - c := fun c => by omega
  have e2 : n - t + 2 = n + 2 - t := by omega
  have eg : g2 t = 2 := by rw [g2, if_pos ht]
  refine ⟨?_, ?_⟩
  · simp only [cA, thG, thH, base, sA, yB, Phi, Ph, e, eg]
    rw [e2]
    split_ifs <;> ring
  · simp only [cB, thG, thH, sB, yA, Phi, Ph, e, eg]
    rw [e2]
    split_ifs <;> ring
theorem slots3 (F : ℕ → Prop) [DecidablePred F] (V : ℕ → ℝ) (M p q r e1 e2 e3 : ℕ) (W1 W2 W3 : ℝ)
    (hp : p ≤ M) (hq : q ≤ M) (hr : r ≤ M) (n1 : 0 ≤ W1) (n2 : 0 ≤ W2) (n3 : 0 ≤ W3)
    (h1 : ∀ c, F c → e1 ≤ c → c ≤ M → V c ≤ W1) (h2 : ∀ c, F c → e2 ≤ c → c ≤ M → V c ≤ W2)
    (h3 : ∀ c, F c → e3 ≤ c → c ≤ M → V c ≤ W3)
    (c1 : F p → e1 ≤ p) (c2 : F q → F p → e2 ≤ q) (c2' : F q → ¬ F p → e1 ≤ q)
    (c3 : F r → F p → F q → e3 ≤ r) (c3a : F r → F p → ¬ F q → e2 ≤ r) (c3b : F r → ¬ F p → F q → e2 ≤ r)
    (c3c : F r → ¬ F p → ¬ F q → e1 ≤ r) :
    (if F p then V p else 0) + (if F q then V q else 0) + (if F r then V r else 0) ≤ W1 + W2 + W3 := by
  by_cases P : F p <;> by_cases Q : F q <;> by_cases R : F r <;> simp only [P, Q, R, if_true, if_false]
  · linarith [h1 p P (c1 P) hp, h2 q Q (c2 Q P) hq, h3 r R (c3 R P Q) hr]
  · linarith [h1 p P (c1 P) hp, h2 q Q (c2 Q P) hq]
  · linarith [h1 p P (c1 P) hp, h2 r R (c3a R P Q) hr]
  · linarith [h1 p P (c1 P) hp]
  · linarith [h1 q Q (c2' Q P) hq, h2 r R (c3b R P Q) hr]
  · linarith [h1 q Q (c2' Q P) hq]
  · linarith [h1 r R (c3c R P Q) hr]
  · linarith
theorem slots2 (F : ℕ → Prop) [DecidablePred F] (V : ℕ → ℝ) (M p q r e1 e2 : ℕ) (W1 W2 : ℝ)
    (hp : p ≤ M) (hq : q ≤ M) (hr : r ≤ M) (n1 : 0 ≤ W1) (n2 : 0 ≤ W2)
    (h1 : ∀ c, F c → e1 ≤ c → c ≤ M → V c ≤ W1) (h2 : ∀ c, F c → e2 ≤ c → c ≤ M → V c ≤ W2)
    (c1 : F p → e1 ≤ p) (c2 : F q → F p → e2 ≤ q) (c2' : F q → ¬ F p → e1 ≤ q)
    (c3 : F r → F p → F q → False) (c3a : F r → F p → ¬ F q → e2 ≤ r) (c3b : F r → ¬ F p → F q → e2 ≤ r)
    (c3c : F r → ¬ F p → ¬ F q → e1 ≤ r) :
    (if F p then V p else 0) + (if F q then V q else 0) + (if F r then V r else 0) ≤ W1 + W2 := by
  by_cases P : F p <;> by_cases Q : F q <;> by_cases R : F r <;> simp only [P, Q, R, if_true, if_false]
  · exact (c3 R P Q).elim
  · linarith [h1 p P (c1 P) hp, h2 q Q (c2 Q P) hq]
  · linarith [h1 p P (c1 P) hp, h2 r R (c3a R P Q) hr]
  · linarith [h1 p P (c1 P) hp]
  · linarith [h1 q Q (c2' Q P) hq, h2 r R (c3b R P Q) hr]
  · linarith [h1 q Q (c2' Q P) hq]
  · linarith [h1 r R (c3c R P Q) hr]
  · linarith
theorem slots1 (F : ℕ → Prop) [DecidablePred F] (V : ℕ → ℝ) (M p q r e1 : ℕ) (W1 : ℝ)
    (hp : p ≤ M) (hq : q ≤ M) (hr : r ≤ M) (n1 : 0 ≤ W1)
    (h1 : ∀ c, F c → e1 ≤ c → c ≤ M → V c ≤ W1)
    (c1 : F p → e1 ≤ p) (c2 : F q → F p → False) (c2' : F q → e1 ≤ q)
    (c3 : F r → F p → False) (c3a : F r → F q → False) (c3c : F r → e1 ≤ r) :
    (if F p then V p else 0) + (if F q then V q else 0) + (if F r then V r else 0) ≤ W1 := by
  by_cases P : F p <;> by_cases Q : F q <;> by_cases R : F r <;> simp only [P, Q, R, if_true, if_false]
  · exact (c2 Q P).elim
  · exact (c2 Q P).elim
  · exact (c3 R P).elim
  · linarith [h1 p P (c1 P) hp]
  · exact (c3a R Q).elim
  · linarith [h1 q Q (c2' Q) hq]
  · linarith [h1 r R (c3c R) hr]
  · linarith
theorem slots0 (F : ℕ → Prop) [DecidablePred F] (V : ℕ → ℝ) (p q r : ℕ) (hp : ¬ F p) (hq : ¬ F q) (hr : ¬ F r) :
    (if F p then V p else 0) + (if F q then V q else 0) + (if F r then V r else 0) = 0 := by
  simp [hp, hq, hr]
theorem prod1 {x : ℝ} (hx : 0 < x) {a b k : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hk : k + 2 = a + b) : S x a * S x b ≤ S x k := by
  rcases Nat.lt_or_ge b 2 with h | h
  · obtain rfl : b = 1 := by omega
    have e : S x 1 = 0 := by simp [S]
    rw [e, mul_zero]
    exact S_nn hx _
  · have := S_prod_le hx ha h
    rwa [show a + b - 2 = k by omega] at this
theorem mono2 {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i ≤ j) (hp : (j - i) % 2 = 0) : 2 * S x i ≤ 2 * S x j :=
  mul_le_mul_of_nonneg_left (S_mono hx h hp) (by norm_num)
theorem zpS {x : ℝ} (hx : 0 < x) {t m k : ℕ} (ht : 4 ≤ t) (he : t % 2 = 0) (h8 : m ≤ 3 → 8 ≤ t)
    (hm : m = 1 ∨ 3 ≤ m) (hk : k + 6 = t + m) : zp x t * S x m ≤ (S x 6 + 2) * S x k := by
  have hr : 0 ≤ (S x 6 + 2) * S x k := mul_nonneg (by linarith [S_nn hx 6]) (S_nn hx _)
  rcases hm with rfl | hm
  · have e : S x 1 = 0 := by simp [S]
    rw [e, mul_zero]
    exact hr
  rcases Nat.lt_or_ge m 4 with h | h
  · obtain rfl : m = 3 := by omega
    have ht8 := h8 le_rfl
    have h1 : S x t * S x 3 ≤ S x 6 * S x k :=
      S_le_M_odd hx (a := t) (b := 3) (c := 6) (d := k) (by norm_num) (by norm_num) (by omega) (by omega)
    have h2 : f2 t * S x 3 ≤ 2 * S x k := by
      unfold f2
      split
      · exact mono2 hx (by omega) (by omega)
      · rw [zero_mul]; linarith [S_nn hx k]
    have e : zp x t * S x 3 = S x t * S x 3 + f2 t * S x 3 := by unfold zp; ring
    rw [e, add_mul]
    exact add_le_add h1 h2
  · exact E_le hx ht he h hk
def WE (e n : ℕ) (x : ℝ) : ℝ := 2 * S x (n + 2 - e) + 2 * S x (n + 2 - (e + 2)) + 4 * S x (n + 2 - (e + 6))
def WE3 (n : ℕ) (x : ℝ) : ℝ := 2 * S x (n + 2 - 3) + 2 * ((S x 6 + 2) * S x (n + 2 - 9))
def WX (e n : ℕ) (x : ℝ) : ℝ := 2 * S x (n + 2 - e) + 2 * S x (n + 2 - (e + 2))
def WX3 (n : ℕ) (x : ℝ) : ℝ := 2 * S x (n + 2 - 3) + 2 * (S x 4 * S x (n + 2 - 7))
def WY (e n : ℕ) (x : ℝ) : ℝ := 4 * S x (n + 2 - (e + 5))
theorem WE_nn {x : ℝ} (hx : 0 < x) (e n : ℕ) : 0 ≤ WE e n x := by
  unfold WE; linarith [S_nn hx (n + 2 - e), S_nn hx (n + 2 - (e + 2)), S_nn hx (n + 2 - (e + 6))]
theorem WX_nn {x : ℝ} (hx : 0 < x) (e n : ℕ) : 0 ≤ WX e n x := by
  unfold WX; linarith [S_nn hx (n + 2 - e), S_nn hx (n + 2 - (e + 2))]
theorem WY_nn {x : ℝ} (hx : 0 < x) (e n : ℕ) : 0 ≤ WY e n x := by
  unfold WY; linarith [S_nn hx (n + 2 - (e + 5))]
theorem phiE {x : ℝ} (hx : 0 < x) {t c n e : ℕ} (ht : 4 ≤ t) (he : t % 2 = 0) (hn : 20 ≤ n) (hct : c + t ≤ n + 1)
    (hec : e ≤ c) (hpar : (c - e) % 2 = 0) (h10 : e ≤ 10) : Phi t c n x ≤ WE e n x := by
  have h1 : S x t * S x (n + 2 - t - c) ≤ S x (n + 2 - (e + 2)) :=
    (prod1 hx (k := n + 2 - (c + 2)) (by omega) (by omega) (by omega)).trans (S_mono hx (by omega) (by omega))
  have h2 : f2 t * S x (n + 2 - t - c) ≤ 2 * S x (n + 2 - (e + 6)) := by
    unfold f2
    split
    · exact mono2 hx (by omega) (by omega)
    · rw [zero_mul]; linarith [S_nn hx (n + 2 - (e + 6))]
  have h3 : 2 * S x (n + 2 - c) ≤ 2 * S x (n + 2 - e) := mono2 hx (by omega) (by omega)
  have e1 : Phi t c n x = 2 * S x (n + 2 - c) + 2 * (S x t * S x (n + 2 - t - c)) + 2 * (f2 t * S x (n + 2 - t - c)) := by
    unfold Phi zp; ring
  rw [e1, WE]
  linarith
theorem phiE3 {x : ℝ} (hx : 0 < x) {t n : ℕ} (ht : 4 ≤ t) (he : t % 2 = 0) (hn : 20 ≤ n) (hct : 3 + t ≤ n + 1)
    (h2 : t + 5 ≠ n + 2) : Phi t 3 n x ≤ WE3 n x := by
  have h := zpS hx (t := t) (m := n + 2 - t - 3) (k := n + 2 - 9) ht he (by omega) (by omega) (by omega)
  have e1 : Phi t 3 n x = 2 * S x (n + 2 - 3) + 2 * (zp x t * S x (n + 2 - t - 3)) := by unfold Phi; ring
  rw [e1, WE3]
  linarith
theorem zp_odd (x : ℝ) {t : ℕ} (ht : t % 2 = 1) : zp x t = S x t := by
  rw [zp, f2, if_neg (by omega), add_zero]
theorem phiX {x : ℝ} (hx : 0 < x) {t c n e : ℕ} (ht : 5 ≤ t) (ho : t % 2 = 1) (hn : 20 ≤ n) (hct : c + t ≤ n + 1)
    (hec : e ≤ c) (hpar : (c - e) % 2 = 0) : Phi t c n x ≤ WX e n x := by
  have h1 : S x t * S x (n + 2 - t - c) ≤ S x (n + 2 - (e + 2)) :=
    (prod1 hx (k := n + 2 - (c + 2)) (by omega) (by omega) (by omega)).trans (S_mono hx (by omega) (by omega))
  have h3 : 2 * S x (n + 2 - c) ≤ 2 * S x (n + 2 - e) := mono2 hx (by omega) (by omega)
  have e1 : Phi t c n x = 2 * S x (n + 2 - c) + 2 * (S x t * S x (n + 2 - t - c)) := by
    unfold Phi; rw [zp_odd x ho]; ring
  rw [e1, WX]
  linarith
theorem phiX3 {x : ℝ} (hx : 0 < x) {t n : ℕ} (ht : 5 ≤ t) (ho : t % 2 = 1) (hn : 20 ≤ n) (hct : 3 + t ≤ n + 1)
    (h2 : t + 5 ≠ n + 2) : Phi t 3 n x ≤ WX3 n x := by
  have h := Q_le_Q4 hx (k := t) (j := n + 2 - t - 3) (M := n + 2 - 7) (by omega) (by omega) (by omega)
  have e1 : Phi t 3 n x = 2 * S x (n + 2 - 3) + 2 * (S x t * S x (n + 2 - t - 3)) := by
    unfold Phi; rw [zp_odd x ho]; ring
  rw [e1, WX3]
  linarith
theorem phiY {x : ℝ} (hx : 0 < x) {t c n e : ℕ} (ht : 5 ≤ t) (ho : t % 2 = 1) (hn : 20 ≤ n) (hct : c + t ≤ n + 1)
    (hec : e ≤ c) (hpar : (c - e) % 2 = 0) (h10 : e ≤ 10) : Ph t c n x ≤ WY e n x :=
  mul_le_mul_of_nonneg_left (S_mono hx (by omega) (by omega)) (by norm_num)
theorem comE {x : ℝ} (hx : 0 < x) {k l n t : ℕ} (ht : 4 ≤ t) (he : t % 2 = 0) (hn : 20 ≤ n) (h6 : t + 4 ≤ n)
    (hk : 3 ≤ k) (hk6 : k ≤ 6) (hm : n + 2 - t - k = 1 ∨ 3 ≤ n + 2 - t - k)
    (hQ0 : S x l * S x (n + 2 - l) ≤ S x k * S x (n + 2 - k))
    (hQ : S x l * S x (n + 2 - t - l) ≤ S x k * S x (n + 2 - t - k)) :
    base l n t x ≤ S x (n + 2) + S x k * S x (n + 2 - k) + S x n + (S x 6 + 2) * S x (n + 2 - 6)
      + (S x 6 + 2) * S x (n + 2 - 8) + S x k * ((S x 6 + 2) * S x (n + 2 - (k + 6))) := by
  have h1 := zpS hx (t := t) (m := n + 2 - t) (k := n + 2 - 6) ht he (by omega) (by omega) (by omega)
  have h2 := zpS hx (t := t) (m := n - t) (k := n + 2 - 8) ht he (by omega) (by omega) (by omega)
  have h3 := zpS hx (t := t) (m := n + 2 - t - k) (k := n + 2 - (k + 6)) ht he (by omega) hm (by omega)
  have h4 := mul_le_mul_of_nonneg_left hQ (zp_nn hx t)
  have h5 := mul_le_mul_of_nonneg_left h3 (S_nn hx k)
  unfold base
  linear_combination hQ0 + h1 + h2 + h4 + h5
theorem comO {x : ℝ} (hx : 0 < x) {k l n t : ℕ} (ht : 5 ≤ t) (ho : t % 2 = 1) (hn : 20 ≤ n) (h6 : t + 4 ≤ n)
    (hk : 3 ≤ k) (hk6 : k ≤ 6) (hm : n + 2 - t - k = 1 ∨ 3 ≤ n + 2 - t - k)
    (hQ0 : S x l * S x (n + 2 - l) ≤ S x k * S x (n + 2 - k))
    (hQ : S x l * S x (n + 2 - t - l) ≤ S x k * S x (n + 2 - t - k)) :
    base l n t x ≤ S x (n + 2) + S x k * S x (n + 2 - k) + S x n + S x 6 * S x (n + 2 - 6)
      + S x 4 * S x (n + 2 - 6) + S x k * (S x 4 * S x (n + 2 - (k + 4))) := by
  have h1 := Q_le_Q6 hx (k := t) (j := n + 2 - t) (M := n + 2 - 6) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have h2 := Q_le_Q4 hx (k := t) (j := n - t) (M := n + 2 - 6) (by omega) (by omega) (by omega)
  have h3 := Q_le_Q4 hx (k := t) (j := n + 2 - t - k) (M := n + 2 - (k + 4)) (by omega) hm (by omega)
  have h4 := mul_le_mul_of_nonneg_left hQ (S_nn hx t)
  have h5 := mul_le_mul_of_nonneg_left h3 (S_nn hx k)
  unfold base
  rw [zp_odd x ho]
  linear_combination hQ0 + h1 + h2 + h4 + h5
theorem comB {x : ℝ} (hx : 0 < x) {k l n t : ℕ} (ht : 5 ≤ t) (ho : t % 2 = 1) (hn : 20 ≤ n) (h6 : t + 4 ≤ n)
    (hk6 : k ≤ 6) (hm : n + 2 - t - k = 1 ∨ 3 ≤ n + 2 - t - k)
    (hQ : S x l * S x (n + 2 - t - l) ≤ S x k * S x (n + 2 - t - k)) :
    2 * (S x (n + 2 - t) + S x l * S x (n + 2 - t - l) + S x (n - t))
      ≤ 2 * S x (n + 2 - 5) + 2 * (S x k * S x (n + 2 - (k + 5))) + 2 * S x (n + 2 - 7) := by
  have h1 : S x (n + 2 - t) ≤ S x (n + 2 - 5) := S_mono hx (by omega) (by omega)
  have h2 : S x (n - t) ≤ S x (n + 2 - 7) := S_mono hx (by omega) (by omega)
  have h3 : S x (n + 2 - t - k) ≤ S x (n + 2 - (k + 5)) := S_mono hx (by omega) (by omega)
  have h4 := mul_le_mul_of_nonneg_left h3 (S_nn hx k)
  linarith
theorem Q4l {x : ℝ} (hx : 0 < x) {a b c M : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hl : 4 ≤ a + b)
    (hM : a + b + c ≤ M) : S x (a + b) * S x (M - (a + b)) ≤ S x 4 * S x (M - 4) := by
  rcases Nat.lt_or_ge (a + b) 5 with h | h
  · rw [show a + b = 4 by omega]
  · exact Q_le_Q4 hx (by omega) (by omega) (by omega)
theorem Q6l {x : ℝ} (hx : 0 < x) {a b c M : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hl : 5 ≤ a + b)
    (hM : a + b + c ≤ M) (h17 : 17 ≤ M) : S x (a + b) * S x (M - (a + b)) ≤ S x 6 * S x (M - 6) :=
  Q_le_Q6 hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem thG_nn {x : ℝ} (hx : 0 < x) (l p q r n : ℕ) : 0 ≤ thG l p q r n x := by
  have h := S_nn hx
  have i : ∀ (P : Prop) [Decidable P] (k : ℕ), 0 ≤ (if P then 2 * S x k else 0) := by
    intro P _ k; split <;> linarith [h k]
  unfold thG
  exact add_nonneg (add_nonneg (add_nonneg (h _) (mul_nonneg (h _) (h _))) (h _))
    (add_nonneg (add_nonneg (i _ _) (i _ _)) (i _ _))
theorem thH_nn {x : ℝ} (hx : 0 < x) (p q r n : ℕ) : 0 ≤ thH p q r n x := by
  have i : ∀ (P : Prop) [Decidable P] (k : ℕ), 0 ≤ (if P then 2 * S x k else 0) := by
    intro P _ k; split <;> linarith [S_nn hx k]
  unfold thH
  exact add_nonneg (add_nonneg (i _ _) (i _ _)) (i _ _)
theorem cdom {x : ℝ} (hx : 0 < x) {A B A' B' : ℕ → ℝ → ℝ} {t n : ℕ}
    (h1 : 0 ≤ A n x ∧ A n x ≤ A' n x) (h2 : 0 ≤ B n x ∧ B n x ≤ B' n x)
    (h3 : 0 ≤ A (n - t) x ∧ A (n - t) x ≤ A' (n - t) x) (h4 : 0 ≤ B (n - t) x ∧ B (n - t) x ≤ B' (n - t) x) :
    |cA A B t n x| ≤ cA A' B' t n x ∧ |cB A B t n x| ≤ cB A' B' t n x := by
  have z := zp_nn hx t
  have g := g2_nn t
  have a0 : 0 ≤ cA A B t n x := add_nonneg (add_nonneg h1.1 (mul_nonneg z h3.1)) (mul_nonneg g h4.1)
  have b0 : 0 ≤ cB A B t n x := add_nonneg (add_nonneg h2.1 (mul_nonneg z h4.1)) (mul_nonneg g h3.1)
  rw [abs_of_nonneg a0, abs_of_nonneg b0]
  exact ⟨add_le_add (add_le_add h1.2 (mul_le_mul_of_nonneg_left h3.2 z)) (mul_le_mul_of_nonneg_left h4.2 g),
    add_le_add (add_le_add h2.2 (mul_le_mul_of_nonneg_left h4.2 z)) (mul_le_mul_of_nonneg_left h3.2 g)⟩
theorem cnn {x : ℝ} (hx : 0 < x) {A B : ℕ → ℝ → ℝ} {t n : ℕ} (h1 : 0 ≤ A n x) (h2 : 0 ≤ B n x)
    (h3 : 0 ≤ A (n - t) x) (h4 : 0 ≤ B (n - t) x) : 0 ≤ cA A B t n x ∧ 0 ≤ cB A B t n x :=
  ⟨add_nonneg (add_nonneg h1 (mul_nonneg (zp_nn hx t) h3)) (mul_nonneg (g2_nn t) h4),
    add_nonneg (add_nonneg h2 (mul_nonneg (zp_nn hx t) h4)) (mul_nonneg (g2_nn t) h3)⟩
theorem rec_ge {x : ℝ} (hx : 0 < x) {m : ℕ} {R : ℕ → ℝ} {κ : ℝ} (hR : Rec x m R) (hk : 0 ≤ κ) (h0 : κ ≤ R m)
    (h1 : 0 ≤ R (m + 1)) (n : ℕ) (hn : m ≤ n) (hp : (n - m) % 2 = 0) : κ ≤ R n := by
  have key : ∀ i, 0 ≤ R (m + i) ∧ 0 ≤ R (m + (i + 1)) := by
    intro i
    induction i with
    | zero => exact ⟨le_trans hk h0, h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + (i + 1 + 1) = (m + i) + 2 by ring, hR (m + i) (by omega)]
      exact add_nonneg (mul_nonneg hx.le ih.2) ih.1
  have even : ∀ j, κ ≤ R (m + 2 * j) := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [show m + 2 * (j + 1) = (m + 2 * j) + 2 by ring, hR (m + 2 * j) (by omega)]
      have := mul_nonneg hx.le (key (2 * j + 1)).1
      rw [show m + (2 * j + 1) = m + 2 * j + 1 by ring] at this
      linarith
  have := even ((n - m) / 2)
  rwa [show m + 2 * ((n - m) / 2) = n by omega] at this
theorem cmp_nn {x : ℝ} (hx : 0 < x) (n : ℕ) : ∀ L : List Tm,
    (L.all fun t => decide (0 ≤ t.1) && decide (t.2.2.2 = 0)) = true → 0 ≤ cmp L n x
  | [], _ => by simp [TriStep.cmp]
  | t :: L, h => by
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have ih := cmp_nn hx n L h.2
    have e : cmp (t :: L) n x = tm t n x + cmp L n x := by simp [TriStep.cmp]
    have h1 : (0 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast h.1.1
    have h2 : 0 ≤ (t.2.1.map (S x)).prod := by
      induction t.2.1 with
      | nil => simp
      | cons a l ih2 =>
        rw [List.map_cons, List.prod_cons]
        exact mul_nonneg (S_nn hx a) ih2
    rw [e, tm, h.1.2, pow_zero, mul_one]
    exact add_nonneg (mul_nonneg (mul_nonneg h1 h2) (S_nn hx _)) ih
theorem fix_even {A B : ℕ → ℝ → ℝ} {PA : ℕ → List ℤ} (hA : Poly A PA) (hB : ∀ j x, B j x = 0) {n0 M : ℕ}
    (rA : RecF n0 A) (LA LB : List Tm) (h0 : M ≤ n0 + 2) (kA : ∀ t ∈ LA, t.2.2.1 ≤ n0 + 2)
    (kB : (LB.all fun t => decide (0 ≤ t.1) && decide (t.2.2.2 = 0)) = true)
    (c0 : pnn (psub (psub (psub (cmpP LA n0) (PA n0)) (pmul (Sp (n0 + 2 - M)) (PA (M - 2)))) (psm 2 (PA (M - 2)))) = true)
    (c1 : pnn (psub (psub (cmpP LA (n0 + 1)) (PA (n0 + 1))) (pmul (Sp (n0 + 1 + 2 - M)) (PA (M - 2)))) = true)
    (a0 : ∀ j (x : ℝ), 0 < x → 0 ≤ A j x)
    (n t : ℕ) (hn : n0 ≤ n) (hp : (n - n0) % 2 = 0) (ht : t + M = n + 2) (he : t % 2 = 0) (x : ℝ) (hx : 0 < x) :
    |cA A B t n x| ≤ cmp LA n x ∧ |cB A B t n x| ≤ cmp LB n x := by
  have e1 : n - t = M - 2 := by omega
  have eg : g2 t = 0 := by rw [g2, if_neg (by omega)]
  have hu := a0 (M - 2) x hx
  have eA : cA A B t n x = A n x + zp x t * A (M - 2) x := by simp [cA, e1, eg, hB]
  have eB : cB A B t n x = 0 := by simp [cB, e1, eg, hB]
  have hR : Rec x n0 (fun n => cmp LA n x - A n x - A (M - 2) x * S x (n + 2 - M)) :=
    fun j hj => by
      have r1 := r_cmp LA kA x j hj
      have r2 := rA x j hj
      have r3 := rS (m := n0) (a := 2) (b := M) h0 x j hj
      simp only at r1 r2 r3 ⊢
      rw [r1, r2, r3]; ring
  have d0 := ev_nn hx.le _ c0
  have d1 := ev_nn hx.le _ c1
  simp only [ev_sub, ev_mul, ev_sm, ev_Sp, ← p_cmp LA _ x, ← hA _ x] at d0 d1
  push_cast at d0
  have key := rec_ge hx (κ := 2 * A (M - 2) x) hR (by linarith) (by linear_combination d0)
    (by linear_combination d1) n hn hp
  have hz : zp x t ≤ S x t + 2 := zp_le x t
  have hz2 := mul_le_mul_of_nonneg_right hz hu
  have hz0 := mul_nonneg (zp_nn hx t) hu
  rw [eA, eB, abs_of_nonneg (add_nonneg (a0 n x hx) hz0), abs_zero]
  refine ⟨?_, cmp_nn hx n LB kB⟩
  rw [show n + 2 - M = t by omega] at key
  linear_combination hz2 + key
theorem fix_odd {A B : ℕ → ℝ → ℝ} {PA : ℕ → List ℤ} (hA : Poly A PA) (hB : ∀ j x, B j x = 0) {n0 M : ℕ}
    (rA : RecF n0 A) (LA LB : List Tm) (h0 : M ≤ n0 + 2) (kA : ∀ t ∈ LA, t.2.2.1 ≤ n0 + 2)
    (kB : ∀ t ∈ LB, t.2.2.1 ≤ n0 + 2)
    (c0 : pnn (psub (psub (cmpP LA n0) (PA n0)) (pmul (Sp (n0 + 2 - M)) (PA (M - 2)))) = true)
    (c1 : pnn (psub (psub (cmpP LA (n0 + 1)) (PA (n0 + 1))) (pmul (Sp (n0 + 1 + 2 - M)) (PA (M - 2)))) = true)
    (d0 : pnn (psub (cmpP LB n0) (psm 2 (PA (M - 2)))) = true) (d1 : pnn (cmpP LB (n0 + 1)) = true)
    (a0 : ∀ j (x : ℝ), 0 < x → 0 ≤ A j x)
    (n t : ℕ) (hn : n0 ≤ n) (hp : (n - n0) % 2 = 0) (ht : t + M = n + 2) (ho : t % 2 = 1) (x : ℝ) (hx : 0 < x) :
    |cA A B t n x| ≤ cmp LA n x ∧ |cB A B t n x| ≤ cmp LB n x := by
  have e1 : n - t = M - 2 := by omega
  have eg : g2 t = 2 := by rw [g2, if_pos ho]
  have hu := a0 (M - 2) x hx
  have eA : cA A B t n x = A n x + S x t * A (M - 2) x := by simp [cA, e1, hB, zp_odd x ho]
  have eB : cB A B t n x = 2 * A (M - 2) x := by simp [cB, e1, eg, hB]
  have hR : Rec x n0 (fun n => cmp LA n x - A n x - A (M - 2) x * S x (n + 2 - M)) :=
    fun j hj => by
      have r1 := r_cmp LA kA x j hj
      have r2 := rA x j hj
      have r3 := rS (m := n0) (a := 2) (b := M) h0 x j hj
      simp only at r1 r2 r3 ⊢
      rw [r1, r2, r3]; ring
  have p0 := ev_nn hx.le _ c0
  have p1 := ev_nn hx.le _ c1
  have q0 := ev_nn hx.le _ d0
  have q1 := ev_nn hx.le _ d1
  simp only [ev_sub, ev_mul, ev_sm, ev_Sp, ← p_cmp LA _ x, ← p_cmp LB _ x, ← hA _ x] at p0 p1 q0 q1
  push_cast at q0
  have key := rec_ge hx (κ := 0) hR le_rfl (by linear_combination p0) (by linear_combination p1) n hn hp
  have keyB := rec_ge hx (κ := 2 * A (M - 2) x) (r_cmp LB kB x) (by linarith) (by linear_combination q0) q1 n hn hp
  have hz0 := mul_nonneg (S_nn hx t) hu
  rw [eA, eB, abs_of_nonneg (add_nonneg (a0 n x hx) hz0), abs_of_nonneg (by linarith : 0 ≤ 2 * A (M - 2) x)]
  refine ⟨?_, keyB⟩
  rw [show n + 2 - M = t by omega] at key
  linear_combination key
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
set_option maxRecDepth 20000 in
theorem thA_nn (a b c j : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ thA a b c j x := by
  rw [thA_eq]; exact thG_nn hx _ _ _ _ _
set_option maxRecDepth 20000 in
theorem thB222 (j : ℕ) (x : ℝ) : thB 2 2 2 j x = 0 := by
  simp [thB, g2]
set_option maxRecDepth 20000 in
theorem eB_zero (a b c : ℕ) (h : Exc a b c) (ha : a ≠ 1 ∨ b ≠ 2) (j : ℕ) (x : ℝ) : eB a b c j x = 0 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · omega
  all_goals (unfold eB; split <;> simp [g2, exB])
set_option maxRecDepth 20000 in
theorem eA_nn (a b c : ℕ) (h : Exc a b c) (j : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ eA a b c j x := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    unfold eA <;> split <;> simp only [exU, exA, fibc]
  all_goals
    first
      | positivity
      | exact add_nonneg (mul_nonneg (by positivity) (S_nn hx _)) (mul_nonneg (by positivity) (S_nn hx _))
set_option maxRecDepth 20000 in
theorem fix_222_6 (n t : ℕ) (hn : Rg n) (ht : t + 6 = n + 2) : Beat n (cA (thA 2 2 2) (thB 2 2 2) t n) (cB (thA 2 2 2) (thB 2 2 2) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BIe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_thA 2 2 2) thB222 (n0 := 20) (M := 6) (r_thA (by omega) (by omega) (by omega)) LBIeA LBIeB (by omega) (by decide) (by decide) (by decide) (by decide) (thA_nn 2 2 2)
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_thA 2 2 2) thB222 (n0 := 23) (M := 6) (r_thA (by omega) (by omega) (by omega)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (thA_nn 2 2 2)
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_155_11 (n t : ℕ) (hn : Rg n) (ht : t + 11 = n + 2) : Beat n (cA (eA 1 5 5) (eB 1 5 5) t n) (cB (eA 1 5 5) (eB 1 5 5) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 1 5 5 (show Exc 1 5 5 by simp [Exc])) (eB_zero 1 5 5 (show Exc 1 5 5 by simp [Exc]) (by omega)) (n0 := 20) (M := 11) (rMono (by omega) (r_eA (m := 12) (show Exc 1 5 5 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 1 5 5 (show Exc 1 5 5 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 1 5 5 (show Exc 1 5 5 by simp [Exc])) (eB_zero 1 5 5 (show Exc 1 5 5 by simp [Exc]) (by omega)) (n0 := 23) (M := 11) (rMono (by omega) (r_eA (m := 12) (show Exc 1 5 5 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 1 5 5 (show Exc 1 5 5 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_224_8 (n t : ℕ) (hn : Rg n) (ht : t + 8 = n + 2) : Beat n (cA (eA 2 2 4) (eB 2 2 4) t n) (cB (eA 2 2 4) (eB 2 2 4) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 2 2 4 (show Exc 2 2 4 by simp [Exc])) (eB_zero 2 2 4 (show Exc 2 2 4 by simp [Exc]) (by omega)) (n0 := 20) (M := 8) (rMono (by omega) (r_eA (m := 12) (show Exc 2 2 4 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 2 4 (show Exc 2 2 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 2 2 4 (show Exc 2 2 4 by simp [Exc])) (eB_zero 2 2 4 (show Exc 2 2 4 by simp [Exc]) (by omega)) (n0 := 23) (M := 8) (rMono (by omega) (r_eA (m := 12) (show Exc 2 2 4 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 2 4 (show Exc 2 2 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_224_9 (n t : ℕ) (hn : Rg n) (ht : t + 9 = n + 2) : Beat n (cA (eA 2 2 4) (eB 2 2 4) t n) (cB (eA 2 2 4) (eB 2 2 4) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 2 2 4 (show Exc 2 2 4 by simp [Exc])) (eB_zero 2 2 4 (show Exc 2 2 4 by simp [Exc]) (by omega)) (n0 := 20) (M := 9) (rMono (by omega) (r_eA (m := 12) (show Exc 2 2 4 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 2 4 (show Exc 2 2 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 2 2 4 (show Exc 2 2 4 by simp [Exc])) (eB_zero 2 2 4 (show Exc 2 2 4 by simp [Exc]) (by omega)) (n0 := 23) (M := 9) (rMono (by omega) (r_eA (m := 12) (show Exc 2 2 4 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 2 4 (show Exc 2 2 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_224_10 (n t : ℕ) (hn : Rg n) (ht : t + 10 = n + 2) : Beat n (cA (eA 2 2 4) (eB 2 2 4) t n) (cB (eA 2 2 4) (eB 2 2 4) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 2 2 4 (show Exc 2 2 4 by simp [Exc])) (eB_zero 2 2 4 (show Exc 2 2 4 by simp [Exc]) (by omega)) (n0 := 20) (M := 10) (rMono (by omega) (r_eA (m := 12) (show Exc 2 2 4 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 2 4 (show Exc 2 2 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 2 2 4 (show Exc 2 2 4 by simp [Exc])) (eB_zero 2 2 4 (show Exc 2 2 4 by simp [Exc]) (by omega)) (n0 := 23) (M := 10) (rMono (by omega) (r_eA (m := 12) (show Exc 2 2 4 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 2 4 (show Exc 2 2 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_224_11 (n t : ℕ) (hn : Rg n) (ht : t + 11 = n + 2) : Beat n (cA (eA 2 2 4) (eB 2 2 4) t n) (cB (eA 2 2 4) (eB 2 2 4) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 2 2 4 (show Exc 2 2 4 by simp [Exc])) (eB_zero 2 2 4 (show Exc 2 2 4 by simp [Exc]) (by omega)) (n0 := 20) (M := 11) (rMono (by omega) (r_eA (m := 12) (show Exc 2 2 4 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 2 4 (show Exc 2 2 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 2 2 4 (show Exc 2 2 4 by simp [Exc])) (eB_zero 2 2 4 (show Exc 2 2 4 by simp [Exc]) (by omega)) (n0 := 23) (M := 11) (rMono (by omega) (r_eA (m := 12) (show Exc 2 2 4 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 2 4 (show Exc 2 2 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_244_10 (n t : ℕ) (hn : Rg n) (ht : t + 10 = n + 2) : Beat n (cA (eA 2 4 4) (eB 2 4 4) t n) (cB (eA 2 4 4) (eB 2 4 4) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 2 4 4 (show Exc 2 4 4 by simp [Exc])) (eB_zero 2 4 4 (show Exc 2 4 4 by simp [Exc]) (by omega)) (n0 := 20) (M := 10) (rMono (by omega) (r_eA (m := 12) (show Exc 2 4 4 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 4 4 (show Exc 2 4 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 2 4 4 (show Exc 2 4 4 by simp [Exc])) (eB_zero 2 4 4 (show Exc 2 4 4 by simp [Exc]) (by omega)) (n0 := 23) (M := 10) (rMono (by omega) (r_eA (m := 12) (show Exc 2 4 4 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 4 4 (show Exc 2 4 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_244_11 (n t : ℕ) (hn : Rg n) (ht : t + 11 = n + 2) : Beat n (cA (eA 2 4 4) (eB 2 4 4) t n) (cB (eA 2 4 4) (eB 2 4 4) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 2 4 4 (show Exc 2 4 4 by simp [Exc])) (eB_zero 2 4 4 (show Exc 2 4 4 by simp [Exc]) (by omega)) (n0 := 20) (M := 11) (rMono (by omega) (r_eA (m := 12) (show Exc 2 4 4 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 4 4 (show Exc 2 4 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 2 4 4 (show Exc 2 4 4 by simp [Exc])) (eB_zero 2 4 4 (show Exc 2 4 4 by simp [Exc]) (by omega)) (n0 := 23) (M := 11) (rMono (by omega) (r_eA (m := 12) (show Exc 2 4 4 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 2 4 4 (show Exc 2 4 4 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_333_9 (n t : ℕ) (hn : Rg n) (ht : t + 9 = n + 2) : Beat n (cA (eA 3 3 3) (eB 3 3 3) t n) (cB (eA 3 3 3) (eB 3 3 3) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 3 3 3 (show Exc 3 3 3 by simp [Exc])) (eB_zero 3 3 3 (show Exc 3 3 3 by simp [Exc]) (by omega)) (n0 := 20) (M := 9) (rMono (by omega) (r_eA (m := 12) (show Exc 3 3 3 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 3 3 3 (show Exc 3 3 3 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 3 3 3 (show Exc 3 3 3 by simp [Exc])) (eB_zero 3 3 3 (show Exc 3 3 3 by simp [Exc]) (by omega)) (n0 := 23) (M := 9) (rMono (by omega) (r_eA (m := 12) (show Exc 3 3 3 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 3 3 3 (show Exc 3 3 3 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_333_10 (n t : ℕ) (hn : Rg n) (ht : t + 10 = n + 2) : Beat n (cA (eA 3 3 3) (eB 3 3 3) t n) (cB (eA 3 3 3) (eB 3 3 3) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 3 3 3 (show Exc 3 3 3 by simp [Exc])) (eB_zero 3 3 3 (show Exc 3 3 3 by simp [Exc]) (by omega)) (n0 := 20) (M := 10) (rMono (by omega) (r_eA (m := 12) (show Exc 3 3 3 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 3 3 3 (show Exc 3 3 3 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 3 3 3 (show Exc 3 3 3 by simp [Exc])) (eB_zero 3 3 3 (show Exc 3 3 3 by simp [Exc]) (by omega)) (n0 := 23) (M := 10) (rMono (by omega) (r_eA (m := 12) (show Exc 3 3 3 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 3 3 3 (show Exc 3 3 3 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
set_option maxRecDepth 20000 in
theorem fix_333_11 (n t : ℕ) (hn : Rg n) (ht : t + 11 = n + 2) : Beat n (cA (eA 3 3 3) (eB 3 3 3) t n) (cB (eA 3 3 3) (eB 3 3 3) t n) := by
  unfold Rg at hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine beat_BXo n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_odd (p_eA 3 3 3 (show Exc 3 3 3 by simp [Exc])) (eB_zero 3 3 3 (show Exc 3 3 3 by simp [Exc]) (by omega)) (n0 := 20) (M := 11) (rMono (by omega) (r_eA (m := 12) (show Exc 3 3 3 by simp [Exc]) le_rfl)) LBXoA LBXoB (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (eA_nn 3 3 3 (show Exc 3 3 3 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
  · refine beat_BXe n (by unfold Rg; omega) _ _ (fun x hx => ?_)
    exact fix_even (p_eA 3 3 3 (show Exc 3 3 3 by simp [Exc])) (eB_zero 3 3 3 (show Exc 3 3 3 by simp [Exc]) (by omega)) (n0 := 23) (M := 11) (rMono (by omega) (r_eA (m := 12) (show Exc 3 3 3 by simp [Exc]) le_rfl)) LBXeA LBXeB (by omega) (by decide) (by decide) (by decide) (by decide) (eA_nn 3 3 3 (show Exc 3 3 3 by simp [Exc]))
      n t (by omega) (by omega) ht (by omega) x hx
end Tri.TriNum4

end

section

namespace Tri.TriNum4
open Bic Tri Tri.TriStep
def Le2 (A B A' B' : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : Prop :=
  (0 ≤ A m x ∧ A m x ≤ A' m x) ∧ (0 ≤ B m x ∧ B m x ≤ B' m x)
theorem at3 {A B A' B' : ℕ → ℝ → ℝ} {n : ℕ} {x : ℝ} (hx : 0 < x) (h : Le2 A B A' B' n x) (h' : Le2 A B A' B' (n - 3) x) :
    |cA A B 3 n x| ≤ cA A' B' 3 n x ∧ |cB A B 3 n x| ≤ cB A' B' 3 n x :=
  cdom hx h.1 h.2 h'.1 h'.2
theorem lvl {x : ℝ} (hx : 0 < x) {c e N : ℕ} (h : e ≤ c) (hc : c ≤ N) (hp : (c - e) % 2 = 0) :
    2 * S x (N - c) ≤ 2 * S x (N - e) :=
  mono2 hx (by omega) (by omega)
theorem lvl_nn {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 ≤ 2 * S x j := by linarith [S_nn hx j]
def lA (p q r m : ℕ) (x : ℝ) : ℝ := (if p % 4 = 2 then 2 * S x (m + 2 - p) else 0)
  + (if q % 4 = 2 then 2 * S x (m + 2 - q) else 0) + (if r % 4 = 2 then 2 * S x (m + 2 - r) else 0)
theorem thG_lA (l p q r m : ℕ) (x : ℝ) : thG l p q r m x = S x (m + 2) + S x l * S x (m + 2 - l) + S x m + lA p q r m x := rfl
theorem prof33a {x : ℝ} (hx : 0 < x) (m : ℕ) : Le2 (thA 1 2 3) (thB 1 2 3) (cmp PT33aA) (cmp PT33aB) m x := by
  have a0 := thA_nn 1 2 3 m x hx
  have b0 : 0 ≤ thB 1 2 3 m x := by rw [thB_eq]; exact thH_nn hx _ _ _ _
  refine ⟨⟨a0, le_of_eq ?_⟩, b0, le_of_eq ?_⟩
  · simp [thA, f2, TriStep.cmp, tm, PT33aA]
    ring
  · simp [thB, g2, TriStep.cmp, tm, PT33aB]
theorem prof33b {x : ℝ} (hx : 0 < x) (c m : ℕ) (hc : 6 ≤ c) (hm : c + 3 ≤ m + 2) :
    Le2 (thA 1 2 c) (thB 1 2 c) (cmp PT33bA) (cmp PT33bB) m x := by
  have a0 := thA_nn 1 2 c m x hx
  have b0 : 0 ≤ thB 1 2 c m x := by rw [thB_eq]; exact thH_nn hx _ _ _ _
  have hA : lA (1 + 2) (1 + c) (2 + c) m x ≤ 2 * S x (m + 2 - 10) :=
    slots1 (fun c => c % 4 = 2) (fun c => 2 * S x (m + 2 - c)) (m + 2) (1 + 2) (1 + c) (2 + c) 10 _
      (by omega) (by omega) (by omega) (lvl_nn hx _) (fun c h he hM => lvl hx he hM (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ => by omega)
  have hB : thH 0 (1 + c) (2 + c) m x ≤ 2 * S x (m + 2 - 7) :=
    slots1 (fun c => c % 2 = 1) (fun c => 2 * S x (m + 2 - c)) (m + 2) 0 (1 + c) (2 + c) 7 _
      (by omega) (by omega) (by omega) (lvl_nn hx _) (fun c h he hM => lvl hx he hM (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ => by omega)
  have eB : thH (1 + 2) (1 + c) (2 + c) m x = 2 * S x (m + 2 - 3) + thH 0 (1 + c) (2 + c) m x := by
    simp [thH, add_assoc]
  refine ⟨⟨a0, ?_⟩, b0, ?_⟩
  · rw [thA_eq, thG_lA]
    simp only [TriStep.cmp, tm, PT33bA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA ⊢
    push_cast
    linarith
  · rw [thB_eq, eB]
    simp only [TriStep.cmp, tm, PT33bB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hB ⊢
    push_cast
    linarith
theorem prof53a {x : ℝ} (hx : 0 < x) (p q r m : ℕ) (hp : p = 4) (hq : q % 2 = 1) (hr : r % 2 = 1) (hq5 : 5 ≤ q)
    (hr5 : 5 ≤ r) (hqm : q ≤ m + 2) (hrm : r ≤ m + 2) (hm : 2 ≤ m) :
    Le2 (thG p p q r) (thH p q r) (cmp PT53aA) (cmp PT53aB) m x := by
  subst hp
  have hA : lA 4 q r m x = 0 :=
    slots0 (fun c => c % 4 = 2) (fun c => 2 * S x (m + 2 - c)) 4 q r (by omega) (by omega) (by omega)
  have hB : thH 4 q r m x ≤ 2 * S x (m + 2 - 5) + 2 * S x (m + 2 - 5) :=
    slots2 (fun c => c % 2 = 1) (fun c => 2 * S x (m + 2 - c)) (m + 2) 4 q r 5 5 _ _
      (by omega) (by omega) (by omega) (lvl_nn hx _) (lvl_nn hx _)
      (fun c h he hM => lvl hx he hM (by omega)) (fun c h he hM => lvl hx he hM (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  refine ⟨⟨thG_nn hx _ _ _ _ _, ?_⟩, thH_nn hx _ _ _ _, ?_⟩
  · rw [thG_lA, hA]
    simp only [TriStep.cmp, tm, PT53aA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel]
    push_cast
    linarith
  · simp only [TriStep.cmp, tm, PT53aB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hB ⊢
    push_cast
    linarith
theorem prof53b {x : ℝ} (hx : 0 < x) (p q r m : ℕ) (hQ : S x p * S x (m + 2 - p) ≤ S x 6 * S x (m + 2 - 6))
    (hpq : p ≤ q) (hqr : q ≤ r) (hp5 : 5 ≤ p) (hodd : q % 2 = 1 ∨ r % 2 = 1) (hsum : (p + q + r) % 2 = 0)
    (hrm : r ≤ m + 2) (hm : 6 ≤ m) :
    Le2 (thG p p q r) (thH p q r) (cmp PT53bA) (cmp PT53bB) m x := by
  have hA : lA p q r m x ≤ 2 * S x (m + 2 - 6) :=
    slots1 (fun c => c % 4 = 2) (fun c => 2 * S x (m + 2 - c)) (m + 2) p q r 6 _
      (by omega) (by omega) (by omega) (lvl_nn hx _) (fun c h he hM => lvl hx he hM (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ => by omega)
  have hB : thH p q r m x ≤ 2 * S x (m + 2 - 5) + 2 * S x (m + 2 - 5) :=
    slots2 (fun c => c % 2 = 1) (fun c => 2 * S x (m + 2 - c)) (m + 2) p q r 5 5 _ _
      (by omega) (by omega) (by omega) (lvl_nn hx _) (lvl_nn hx _)
      (fun c h he hM => lvl hx he hM (by omega)) (fun c h he hM => lvl hx he hM (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  refine ⟨⟨thG_nn hx _ _ _ _ _, ?_⟩, thH_nn hx _ _ _ _, ?_⟩
  · rw [thG_lA]
    simp only [TriStep.cmp, tm, PT53bA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hQ ⊢
    push_cast
    linarith
  · simp only [TriStep.cmp, tm, PT53bB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hB ⊢
    push_cast
    linarith
theorem profBX {x : ℝ} (hx : 0 < x) (p q r m : ℕ) (hQ : S x p * S x (m + 2 - p) ≤ S x 4 * S x (m + 2 - 4))
    (hp : p % 2 = 0) (hq : q % 2 = 0) (hr : r % 2 = 0) (hpm : p ≤ m + 2) (hqm : q ≤ m + 2) (hrm : r ≤ m + 2)
    (c1 : p % 4 = 2 → 6 ≤ p) (c2 : q % 4 = 2 → 6 ≤ q) (c3 : r % 4 = 2 → 6 ≤ r)
    (c4 : p % 4 = 2 → q % 4 = 2 → r % 4 = 2 → 10 ≤ r) :
    Le2 (thG p p q r) (thH p q r) (cmp PBX3A) (cmp PBX3B) m x := by
  have hA : lA p q r m x ≤ 2 * S x (m + 2 - 6) + 2 * S x (m + 2 - 6) + 2 * S x (m + 2 - 10) :=
    slots3 (fun c => c % 4 = 2) (fun c => 2 * S x (m + 2 - c)) (m + 2) p q r 6 6 10 _ _ _
      hpm hqm hrm (lvl_nn hx _) (lvl_nn hx _) (lvl_nn hx _)
      (fun c h he hM => lvl hx he hM (by omega)) (fun c h he hM => lvl hx he hM (by omega))
      (fun c h he hM => lvl hx he hM (by omega))
      c1 (fun h _ => c2 h) (fun h _ => c2 h) (fun h h1 h2 => c4 h1 h2 h) (fun h _ _ => c3 h) (fun h _ _ => c3 h)
      (fun h _ _ => c3 h)
  have hB : thH p q r m x = 0 := by
    unfold thH
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  refine ⟨⟨thG_nn hx _ _ _ _ _, ?_⟩, thH_nn hx _ _ _ _, ?_⟩
  · rw [thG_lA]
    simp only [TriStep.cmp, tm, PBX3A, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hQ ⊢
    push_cast
    linarith
  · rw [hB]
    simp [TriStep.cmp, PBX3B]
theorem rec_nn {x : ℝ} (hx : 0 < x) {m : ℕ} {R : ℕ → ℝ} (hR : Rec x m R) (h0 : 0 ≤ R m) (h1 : 0 ≤ R (m + 1)) (n : ℕ)
    (hn : m ≤ n) : 0 ≤ R n := by
  have key : ∀ i, 0 ≤ R (m + i) ∧ 0 ≤ R (m + (i + 1)) := by
    intro i
    induction i with
    | zero => exact ⟨h0, h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + (i + 1 + 1) = (m + i) + 2 by ring, hR (m + i) (by omega)]
      exact add_nonneg (mul_nonneg hx.le ih.2) ih.1
  have := (key (n - m)).1
  rwa [show m + (n - m) = n by omega] at this
def PX6 : List Tm := [(1, [], 0, 0), (1, [6], 6, 0), (1, [], 2, 0), (2, [], 6, 0), (2, [], 6, 0), (2, [], 10, 0)]
theorem PX6_eq (m : ℕ) (x : ℝ) : cmp PX6 m x = thG 6 6 6 10 m x := by
  simp only [thG, TriStep.cmp, tm, PX6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, Nat.sub_zero, Nat.add_sub_cancel, Nat.reduceMod, if_true]
  push_cast
  ring
theorem exc_base {x : ℝ} (hx : 0 < x) {a b c : ℕ} (h : Exc a b c) {m : ℕ}
    (d : pnn (psub (cmpP PX6 m) (eAP a b c m)) = true) : eA a b c m x ≤ cmp PX6 m x := by
  have := ev_nn hx.le _ d
  rw [ev_sub, ← p_cmp PX6 m x, ← p_eA a b c h m x] at this
  linarith
theorem exc_le {x : ℝ} (hx : 0 < x) {a b c : ℕ} (h : Exc a b c) (ha : a ≠ 1 ∨ b ≠ 2) (m : ℕ) (hm : 10 ≤ m) :
    eA a b c m x ≤ thG 6 6 6 10 m x := by
  have base : ∀ j, 10 ≤ j → j ≤ 13 → eA a b c j x ≤ cmp PX6 j x := by
    intro j h1 h2
    have e : j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    refine exc_base hx h ?_
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · omega
    all_goals (rcases e with rfl | rfl | rfl | rfl <;> decide)
  rw [← PX6_eq]
  rcases Nat.lt_or_ge m 12 with h12 | h12
  · exact base m hm (by omega)
  have hR : Rec x 12 (fun n => cmp PX6 n x - eA a b c n x) := fun j hj => by
    have r1 := r_cmp (m := 12) PX6 (by decide) x j hj
    have r2 := r_eA h (m := 12) le_rfl x j hj
    simp only at r1 r2 ⊢
    rw [r1, r2]; ring
  have := rec_nn hx hR (sub_nonneg.2 (base 12 (by omega) (by omega))) (sub_nonneg.2 (base 13 (by omega) (by omega))) m h12
  linarith
theorem thG64 {x : ℝ} (hx : 0 < x) (m : ℕ) (hm : 10 ≤ m) : thG 6 6 6 10 m x ≤ thG 4 6 6 10 m x := by
  have h := Q_le_Q4 hx (k := 6) (j := m + 2 - 6) (M := m + 2 - 4) (by omega) (by omega) (by omega)
  unfold thG
  linarith
theorem thH6610 (m : ℕ) (x : ℝ) : thH 6 6 10 m x = 0 := by simp [thH]
theorem exc3 {x : ℝ} (hx : 0 < x) {a b c : ℕ} (h : Exc a b c) (ha : a ≠ 1 ∨ b ≠ 2) (m : ℕ) (hm : 10 ≤ m) :
    Le2 (eA a b c) (eB a b c) (cmp PBX3A) (cmp PBX3B) m x := by
  have p := (profBX hx 4 6 6 m (le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).1
  have e : thG 4 6 6 10 m x = cmp PBX3A m x := by
    simp only [thG, TriStep.cmp, tm, PBX3A, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.add_sub_cancel, Nat.reduceMod, if_true]
    push_cast
    ring
  refine ⟨⟨eA_nn a b c h m x hx, ?_⟩, ?_, ?_⟩
  · exact ((exc_le hx h ha m hm).trans (thG64 hx m hm)).trans e.le
  · rw [eB_zero a b c h ha]
  · rw [eB_zero a b c h ha]
    simp [TriStep.cmp, PBX3B]
theorem abs_pair {A B A' B' : ℕ → ℝ → ℝ} {t n : ℕ} {x : ℝ} (hx : 0 < x) (h1 : ∀ m, 0 ≤ A m x) (h2 : ∀ m, 0 ≤ B m x)
    (hA : cA A B t n x ≤ A' n x) (hB : cB A B t n x ≤ B' n x) :
    |cA A B t n x| ≤ A' n x ∧ |cB A B t n x| ≤ B' n x := by
  have c := cnn (t := t) (n := n) hx (h1 n) (h2 n) (h1 (n - t)) (h2 (n - t))
  rw [abs_of_nonneg c.1, abs_of_nonneg c.2]
  exact ⟨hA, hB⟩
theorem dom_T3e {x : ℝ} (hx : 0 < x) (q r v w n t : ℕ) (hn : 20 ≤ n) (ht : 4 ≤ t) (he : t % 2 = 0) (h6 : t + 4 ≤ n)
    (hq : q + t ≤ n + 1) (hr : r + t ≤ n + 1) (hv : v + t ≤ n + 1) (hw : w + t ≤ n + 1)
    (c1 : q % 4 = 2 → 6 ≤ q) (c2 : r % 4 = 2 → 6 ≤ r) (c3 : q % 4 = 2 → r % 4 = 2 → False)
    (d1 : v % 2 = 1 → 5 ≤ v) (d2 : w % 2 = 1 → 5 ≤ w) (d3 : v % 2 = 1 → w % 2 = 1 → False) :
    |cA (thG 3 3 q r) (thH 3 v w) t n x| ≤ cmp LT3eA n x ∧ |cB (thG 3 3 q r) (thH 3 v w) t n x| ≤ cmp LT3eB n x := by
  obtain ⟨e1, e2⟩ := even_id (n := n) 3 3 q r 3 v w he (by omega) x
  have hC := comE hx (k := 3) (l := 3) ht he hn h6 (by omega) (by omega) (by omega) le_rfl le_rfl
  have hA : sA t 3 q r n x ≤ WE 6 n x :=
    slots1 (fun c => c % 4 = 2) (fun c => Phi t c n x) (n + 1 - t) 3 q r 6 _ (by omega) (by omega) (by omega)
      (WE_nn hx _ _) (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) c1 (fun _ _ => by omega) (fun h h' => c3 h' h) c2
  have hB0 := phiE3 hx (n := n) ht he hn (by omega) (by omega)
  have hB : sB t 0 v w n x ≤ WE 5 n x :=
    slots1 (fun c => c % 2 = 1) (fun c => Phi t c n x) (n + 1 - t) 0 v w 5 _ (by omega) (by omega) (by omega)
      (WE_nn hx _ _) (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) d1 (fun _ _ => by omega) (fun h h' => d3 h' h) d2
  have eB : sB t 3 v w n x = Phi t 3 n x + sB t 0 v w n x := by simp [sB, add_assoc]
  refine abs_pair hx (fun _ => thG_nn hx _ _ _ _ _) (fun _ => thH_nn hx _ _ _ _) ?_ ?_
  · rw [e1]
    unfold WE at hA
    simp only [TriStep.cmp, tm, LT3eA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hC ⊢
    push_cast
    linarith
  · rw [e2, eB]
    unfold WE at hB
    unfold WE3 at hB0
    simp only [TriStep.cmp, tm, LT3eB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hB hB0 ⊢
    push_cast
    linarith
theorem dom_T5e {x : ℝ} (hx : 0 < x) (p q r n t : ℕ) (hn : 20 ≤ n) (ht : 4 ≤ t) (he : t % 2 = 0) (h7 : t + 5 ≤ n)
    (hQ0 : S x p * S x (n + 2 - p) ≤ S x 4 * S x (n + 2 - 4))
    (hQ : S x p * S x (n + 2 - t - p) ≤ S x 4 * S x (n + 2 - t - 4))
    (hpq : p ≤ q) (hqr : q ≤ r) (hp4 : 4 ≤ p) (hodd : q % 2 = 1 ∨ r % 2 = 1) (hsum : (p + q + r) % 2 = 0)
    (hr : r + t ≤ n + 1) :
    |cA (thG p p q r) (thH p q r) t n x| ≤ cmp LT5eA n x ∧ |cB (thG p p q r) (thH p q r) t n x| ≤ cmp LT5eB n x := by
  obtain ⟨e1, e2⟩ := even_id (n := n) p p q r p q r he (by omega) x
  have hC := comE hx (k := 4) (l := p) ht he hn (by omega) (by omega) (by omega) (by omega) hQ0 hQ
  have hA : sA t p q r n x ≤ WE 6 n x :=
    slots1 (fun c => c % 4 = 2) (fun c => Phi t c n x) (n + 1 - t) p q r 6 _ (by omega) (by omega) (by omega)
      (WE_nn hx _ _) (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ => by omega)
  have hB : sB t p q r n x ≤ WE 5 n x + WE 5 n x :=
    slots2 (fun c => c % 2 = 1) (fun c => Phi t c n x) (n + 1 - t) p q r 5 5 _ _ (by omega) (by omega) (by omega)
      (WE_nn hx _ _) (WE_nn hx _ _) (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  refine abs_pair hx (fun _ => thG_nn hx _ _ _ _ _) (fun _ => thH_nn hx _ _ _ _) ?_ ?_
  · rw [e1]
    unfold WE at hA
    simp only [TriStep.cmp, tm, LT5eA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hC ⊢
    push_cast
    linarith
  · rw [e2]
    unfold WE at hB
    simp only [TriStep.cmp, tm, LT5eB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hB ⊢
    push_cast
    linarith
theorem dom_BIe {x : ℝ} (hx : 0 < x) (p q r n t : ℕ) (hn : 20 ≤ n) (ht : 4 ≤ t) (he : t % 2 = 0) (h7 : t + 5 ≤ n)
    (hQ0 : S x p * S x (n + 2 - p) ≤ S x 4 * S x (n + 2 - 4))
    (hQ : S x p * S x (n + 2 - t - p) ≤ S x 4 * S x (n + 2 - t - 4))
    (hp : p % 2 = 0) (hq : q % 2 = 0) (hr' : r % 2 = 0) (hpm : p + t ≤ n + 1) (hqm : q + t ≤ n + 1) (hr : r + t ≤ n + 1)
    (c1 : p % 4 = 2 → 6 ≤ p) (c2 : q % 4 = 2 → 6 ≤ q) (c3 : r % 4 = 2 → 6 ≤ r)
    (c4 : p % 4 = 2 → q % 4 = 2 → 10 ≤ q) (c5 : p % 4 = 2 → r % 4 = 2 → 10 ≤ r) (c6 : q % 4 = 2 → r % 4 = 2 → 10 ≤ r) :
    |cA (thG p p q r) (thH p q r) t n x| ≤ cmp LBIeA n x ∧ |cB (thG p p q r) (thH p q r) t n x| ≤ cmp LBIeB n x := by
  obtain ⟨e1, e2⟩ := even_id (n := n) p p q r p q r he (by omega) x
  have hC := comE hx (k := 4) (l := p) ht he hn (by omega) (by omega) (by omega) (by omega) hQ0 hQ
  have hA : sA t p q r n x ≤ WE 6 n x + WE 10 n x + WE 10 n x :=
    slots3 (fun c => c % 4 = 2) (fun c => Phi t c n x) (n + 1 - t) p q r 6 10 10 _ _ _ (by omega) (by omega) (by omega)
      (WE_nn hx _ _) (WE_nn hx _ _) (WE_nn hx _ _)
      (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      c1 (fun h h' => c4 h' h) (fun h _ => c2 h) (fun h h1 _ => c5 h1 h) (fun h h1 _ => c5 h1 h) (fun h _ h2 => c6 h2 h)
      (fun h _ _ => c3 h)
  have hB : sB t p q r n x = 0 := by
    unfold sB
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  refine abs_pair hx (fun _ => thG_nn hx _ _ _ _ _) (fun _ => thH_nn hx _ _ _ _) ?_ ?_
  · rw [e1]
    unfold WE at hA
    simp only [TriStep.cmp, tm, LBIeA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hC ⊢
    push_cast
    linarith
  · rw [e2, hB]
    simp [TriStep.cmp, LBIeB]
theorem dom_BXe {x : ℝ} (hx : 0 < x) (n t : ℕ) (hn : 20 ≤ n) (ht : 4 ≤ t) (he : t % 2 = 0) (h10 : t + 10 ≤ n) :
    |cA (thG 6 6 6 10) (thH 6 6 10) t n x| ≤ cmp LBXeA n x ∧ |cB (thG 6 6 6 10) (thH 6 6 10) t n x| ≤ cmp LBXeB n x := by
  obtain ⟨e1, e2⟩ := even_id (n := n) 6 6 6 10 6 6 10 he (by omega) x
  have hC := comE hx (k := 6) (l := 6) ht he hn (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl
  have hA : sA t 6 6 10 n x ≤ WE 6 n x + WE 6 n x + WE 10 n x :=
    slots3 (fun c => c % 4 = 2) (fun c => Phi t c n x) (n + 1 - t) 6 6 10 6 6 10 _ _ _ (by omega) (by omega) (by omega)
      (WE_nn hx _ _) (WE_nn hx _ _) (WE_nn hx _ _)
      (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun c h hec hM => phiE hx ht he hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  have hB : sB t 6 6 10 n x = 0 := by simp [sB]
  refine abs_pair hx (fun _ => thG_nn hx _ _ _ _ _) (fun _ => thH_nn hx _ _ _ _) ?_ ?_
  · rw [e1]
    unfold WE at hA
    simp only [TriStep.cmp, tm, LBXeA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hC ⊢
    push_cast
    linarith
  · rw [e2, hB]
    simp [TriStep.cmp, LBXeB]
theorem dom_T3o {x : ℝ} (hx : 0 < x) (q r v w n t : ℕ) (hn : 20 ≤ n) (ht : 5 ≤ t) (ho : t % 2 = 1) (h6 : t + 4 ≤ n)
    (hq : q + t ≤ n + 1) (hr : r + t ≤ n + 1) (hv : v + t ≤ n + 1) (hw : w + t ≤ n + 1)
    (c1 : q % 4 = 2 → 6 ≤ q) (c2 : r % 4 = 2 → 6 ≤ r) (c3 : q % 4 = 2 → r % 4 = 2 → False)
    (d1 : v % 2 = 1 → 5 ≤ v) (d2 : w % 2 = 1 → 5 ≤ w) (d3 : v % 2 = 1 → w % 2 = 1 → False) :
    |cA (thG 3 3 q r) (thH 3 v w) t n x| ≤ cmp LT3oA n x ∧ |cB (thG 3 3 q r) (thH 3 v w) t n x| ≤ cmp LT3oB n x := by
  obtain ⟨e1, e2⟩ := odd_id (n := n) 3 3 q r 3 v w ho (by omega) x
  have hC := comO hx (k := 3) (l := 3) ht ho hn h6 (by omega) (by omega) (by omega) le_rfl le_rfl
  have hD := comB hx (k := 3) (l := 3) ht ho hn h6 (by omega) (by omega) le_rfl
  have hA : sA t 3 q r n x ≤ WX 6 n x :=
    slots1 (fun c => c % 4 = 2) (fun c => Phi t c n x) (n + 1 - t) 3 q r 6 _ (by omega) (by omega) (by omega)
      (WX_nn hx _ _) (fun c h hec hM => phiX hx ht ho hn (by omega) hec (by omega))
      (fun _ => by omega) (fun _ _ => by omega) c1 (fun _ _ => by omega) (fun h h' => c3 h' h) c2
  have hA' : yA t 3 q r n x ≤ WY 6 n x :=
    slots1 (fun c => c % 4 = 2) (fun c => Ph t c n x) (n + 1 - t) 3 q r 6 _ (by omega) (by omega) (by omega)
      (WY_nn hx _ _) (fun c h hec hM => phiY hx ht ho hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) c1 (fun _ _ => by omega) (fun h h' => c3 h' h) c2
  have hB0 := phiX3 hx (n := n) ht ho hn (by omega) (by omega)
  have hB0' := phiY hx (n := n) (c := 3) (e := 3) ht ho hn (by omega) le_rfl (by omega) (by omega)
  have hB : sB t 0 v w n x ≤ WX 5 n x :=
    slots1 (fun c => c % 2 = 1) (fun c => Phi t c n x) (n + 1 - t) 0 v w 5 _ (by omega) (by omega) (by omega)
      (WX_nn hx _ _) (fun c h hec hM => phiX hx ht ho hn (by omega) hec (by omega))
      (fun _ => by omega) (fun _ _ => by omega) d1 (fun _ _ => by omega) (fun h h' => d3 h' h) d2
  have hB' : yB t 0 v w n x ≤ WY 5 n x :=
    slots1 (fun c => c % 2 = 1) (fun c => Ph t c n x) (n + 1 - t) 0 v w 5 _ (by omega) (by omega) (by omega)
      (WY_nn hx _ _) (fun c h hec hM => phiY hx ht ho hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) d1 (fun _ _ => by omega) (fun h h' => d3 h' h) d2
  have eB : sB t 3 v w n x = Phi t 3 n x + sB t 0 v w n x := by simp [sB, add_assoc]
  have eB' : yB t 3 v w n x = Ph t 3 n x + yB t 0 v w n x := by simp [yB, add_assoc]
  refine abs_pair hx (fun _ => thG_nn hx _ _ _ _ _) (fun _ => thH_nn hx _ _ _ _) ?_ ?_
  · rw [e1, eB']
    unfold WX at hA
    unfold WY at hB' hB0'
    simp only [TriStep.cmp, tm, LT3oA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hB' hB0' hC ⊢
    push_cast
    linarith
  · rw [e2, eB]
    unfold WX at hB
    unfold WX3 at hB0
    unfold WY at hA'
    simp only [TriStep.cmp, tm, LT3oB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA' hB hB0 hD ⊢
    push_cast
    linarith
theorem dom_T5o {x : ℝ} (hx : 0 < x) (p q r n t : ℕ) (hn : 20 ≤ n) (ht : 5 ≤ t) (ho : t % 2 = 1) (h7 : t + 5 ≤ n)
    (hQ0 : S x p * S x (n + 2 - p) ≤ S x 4 * S x (n + 2 - 4))
    (hQ : S x p * S x (n + 2 - t - p) ≤ S x 4 * S x (n + 2 - t - 4))
    (hpq : p ≤ q) (hqr : q ≤ r) (hp4 : 4 ≤ p) (hodd : q % 2 = 1 ∨ r % 2 = 1) (hsum : (p + q + r) % 2 = 0)
    (hr : r + t ≤ n + 1) :
    |cA (thG p p q r) (thH p q r) t n x| ≤ cmp LT5oA n x ∧ |cB (thG p p q r) (thH p q r) t n x| ≤ cmp LT5oB n x := by
  obtain ⟨e1, e2⟩ := odd_id (n := n) p p q r p q r ho (by omega) x
  have hC := comO hx (k := 4) (l := p) ht ho hn (by omega) (by omega) (by omega) (by omega) hQ0 hQ
  have hD := comB hx (k := 4) (l := p) ht ho hn (by omega) (by omega) (by omega) hQ
  have hA : sA t p q r n x ≤ WX 6 n x :=
    slots1 (fun c => c % 4 = 2) (fun c => Phi t c n x) (n + 1 - t) p q r 6 _ (by omega) (by omega) (by omega)
      (WX_nn hx _ _) (fun c h hec hM => phiX hx ht ho hn (by omega) hec (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ => by omega)
  have hA' : yA t p q r n x ≤ WY 6 n x :=
    slots1 (fun c => c % 4 = 2) (fun c => Ph t c n x) (n + 1 - t) p q r 6 _ (by omega) (by omega) (by omega)
      (WY_nn hx _ _) (fun c h hec hM => phiY hx ht ho hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ => by omega)
  have hB : sB t p q r n x ≤ WX 5 n x + WX 5 n x :=
    slots2 (fun c => c % 2 = 1) (fun c => Phi t c n x) (n + 1 - t) p q r 5 5 _ _ (by omega) (by omega) (by omega)
      (WX_nn hx _ _) (WX_nn hx _ _) (fun c h hec hM => phiX hx ht ho hn (by omega) hec (by omega))
      (fun c h hec hM => phiX hx ht ho hn (by omega) hec (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  have hB' : yB t p q r n x ≤ WY 5 n x + WY 5 n x :=
    slots2 (fun c => c % 2 = 1) (fun c => Ph t c n x) (n + 1 - t) p q r 5 5 _ _ (by omega) (by omega) (by omega)
      (WY_nn hx _ _) (WY_nn hx _ _) (fun c h hec hM => phiY hx ht ho hn (by omega) hec (by omega) (by omega))
      (fun c h hec hM => phiY hx ht ho hn (by omega) hec (by omega) (by omega))
      (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  refine abs_pair hx (fun _ => thG_nn hx _ _ _ _ _) (fun _ => thH_nn hx _ _ _ _) ?_ ?_
  · rw [e1]
    unfold WX at hA
    unfold WY at hB'
    simp only [TriStep.cmp, tm, LT5oA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hB' hC ⊢
    push_cast
    linarith
  · rw [e2]
    unfold WX at hB
    unfold WY at hA'
    simp only [TriStep.cmp, tm, LT5oB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA' hB hD ⊢
    push_cast
    linarith
theorem dom_BXo {x : ℝ} (hx : 0 < x) (l p q r n t : ℕ) (hn : 20 ≤ n) (ht : 5 ≤ t) (ho : t % 2 = 1) (h7 : t + 5 ≤ n)
    (hQ0 : S x l * S x (n + 2 - l) ≤ S x 4 * S x (n + 2 - 4))
    (hQ : S x l * S x (n + 2 - t - l) ≤ S x 4 * S x (n + 2 - t - 4))
    (hp : p % 2 = 0) (hq : q % 2 = 0) (hr' : r % 2 = 0) (hpm : p + t ≤ n + 1) (hqm : q + t ≤ n + 1) (hr : r + t ≤ n + 1)
    (c1 : p % 4 = 2 → 6 ≤ p) (c2 : q % 4 = 2 → 6 ≤ q) (c3 : r % 4 = 2 → 6 ≤ r)
    (c4 : p % 4 = 2 → q % 4 = 2 → r % 4 = 2 → 10 ≤ r) :
    |cA (thG l p q r) (thH p q r) t n x| ≤ cmp LBXoA n x ∧ |cB (thG l p q r) (thH p q r) t n x| ≤ cmp LBXoB n x := by
  obtain ⟨e1, e2⟩ := odd_id (n := n) l p q r p q r ho (by omega) x
  have hC := comO hx (k := 4) (l := l) ht ho hn (by omega) (by omega) (by omega) (by omega) hQ0 hQ
  have hD := comB hx (k := 4) (l := l) ht ho hn (by omega) (by omega) (by omega) hQ
  have hA : sA t p q r n x ≤ WX 6 n x + WX 6 n x + WX 10 n x :=
    slots3 (fun c => c % 4 = 2) (fun c => Phi t c n x) (n + 1 - t) p q r 6 6 10 _ _ _ (by omega) (by omega) (by omega)
      (WX_nn hx _ _) (WX_nn hx _ _) (WX_nn hx _ _)
      (fun c h hec hM => phiX hx ht ho hn (by omega) hec (by omega))
      (fun c h hec hM => phiX hx ht ho hn (by omega) hec (by omega))
      (fun c h hec hM => phiX hx ht ho hn (by omega) hec (by omega))
      c1 (fun h _ => c2 h) (fun h _ => c2 h) (fun h h1 h2 => c4 h1 h2 h) (fun h _ _ => c3 h) (fun h _ _ => c3 h)
      (fun h _ _ => c3 h)
  have hA' : yA t p q r n x ≤ WY 6 n x + WY 6 n x + WY 10 n x :=
    slots3 (fun c => c % 4 = 2) (fun c => Ph t c n x) (n + 1 - t) p q r 6 6 10 _ _ _ (by omega) (by omega) (by omega)
      (WY_nn hx _ _) (WY_nn hx _ _) (WY_nn hx _ _)
      (fun c h hec hM => phiY hx ht ho hn (by omega) hec (by omega) (by omega))
      (fun c h hec hM => phiY hx ht ho hn (by omega) hec (by omega) (by omega))
      (fun c h hec hM => phiY hx ht ho hn (by omega) hec (by omega) (by omega))
      c1 (fun h _ => c2 h) (fun h _ => c2 h) (fun h h1 h2 => c4 h1 h2 h) (fun h _ _ => c3 h) (fun h _ _ => c3 h)
      (fun h _ _ => c3 h)
  have hB : sB t p q r n x = 0 := by
    unfold sB
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  have hB' : yB t p q r n x = 0 := by
    unfold yB
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  refine abs_pair hx (fun _ => thG_nn hx _ _ _ _ _) (fun _ => thH_nn hx _ _ _ _) ?_ ?_
  · rw [e1, hB']
    unfold WX at hA
    simp only [TriStep.cmp, tm, LBXoA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA hC ⊢
    push_cast
    linarith
  · rw [e2, hB]
    unfold WY at hA'
    simp only [TriStep.cmp, tm, LBXoB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_sub_cancel] at hA' hD ⊢
    push_cast
    linarith
def Gf (V U : ℝ) (j : ℕ) (x : ℝ) : ℝ := V * S x (j - 2) + U * S x (j - 3)
theorem eA122 (j : ℕ) (hj : 3 ≤ j) (x : ℝ) : eA 1 2 2 j x = Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) j x := by
  unfold eA Gf
  split
  · obtain rfl : j = 3 := by omega
    simp [exU, S]
  · rw [show j - 2 = (j - 4) + 2 by omega, show j - 3 = (j - 4) + 1 by omega]
    simp only [exA, fibc]
theorem eB122 (j : ℕ) (hj : 3 ≤ j) (x : ℝ) : eB 1 2 2 j x = Gf (4 * x) 2 j x := by
  unfold eB Gf
  split
  · obtain rfl : j = 3 := by omega
    simp [g2, S]
  · rw [show j - 2 = (j - 4) + 2 by omega, show j - 3 = (j - 4) + 1 by omega]
    simp only [exB, fibc]
theorem Gf_nn {x V U : ℝ} (hx : 0 < x) (hV : 0 ≤ V) (hU : 0 ≤ U) (j : ℕ) : 0 ≤ Gf V U j x :=
  add_nonneg (mul_nonneg hV (S_nn hx _)) (mul_nonneg hU (S_nn hx _))
theorem Gf_mono {x V U : ℝ} (hx : 0 < x) (hV : 0 ≤ V) (hU : 0 ≤ U) {i j : ℕ} (h : i ≤ j) (hi : 3 ≤ i)
    (hp : (j - i) % 2 = 0) : Gf V U i x ≤ Gf V U j x :=
  add_le_add (mul_le_mul_of_nonneg_left (S_mono hx (by omega) (by omega)) hV)
    (mul_le_mul_of_nonneg_left (S_mono hx (by omega) (by omega)) hU)
theorem Gp {x V U : ℝ} (hx : 0 < x) (hV : 0 ≤ V) (hU : 0 ≤ U) (hxU : x * U ≤ V) {n t : ℕ} (ht : 4 ≤ t)
    (h3 : t + 3 ≤ n) : S x t * Gf V U (n - t) x ≤ Gf V U (n - 2) x := by
  have a : S x t * S x (n - t - 2) ≤ S x (n - 2 - 2) := prod1 hx (by omega) (by omega) (by omega)
  have a' := mul_le_mul_of_nonneg_left a hV
  unfold Gf
  rcases Nat.lt_or_ge (n - t) 4 with h | h
  · have e0 : n - t - 3 = 0 := by omega
    have e1 : n - t - 2 = 1 := by omega
    have S1 : S x 1 = 0 := by simp [S]
    have S0 : S x 0 = 1 := by simp [S]
    rw [e0, e1, S1, S0]
    have er : S x t = x * S x (t - 1) + S x (t - 2) := by
      have := S_rec x (t - 2)
      rwa [show t - 2 + 2 = t by omega, show t - 2 + 1 = t - 1 by omega] at this
    rw [show n - 2 - 2 = t - 1 by omega, show n - 2 - 3 = t - 2 by omega]
    have p1 := mul_le_mul_of_nonneg_right hxU (S_nn hx (t - 1))
    have e : S x t * (V * 0 + U * 1) = x * U * S x (t - 1) + U * S x (t - 2) := by rw [er]; ring
    rw [e]
    linarith
  · have b : S x t * S x (n - t - 3) ≤ S x (n - 2 - 3) := by
      rcases Nat.lt_or_ge (n - t - 3) 1 with h' | h'
      · omega
      · exact prod1 hx (by omega) h' (by omega)
    have b' := mul_le_mul_of_nonneg_left b hU
    linear_combination a' + b'
theorem Gz {x V U : ℝ} (hx : 0 < x) (hV : 0 ≤ V) (hU : 0 ≤ U) (hxU : x * U ≤ V) {n t : ℕ} (ht : 4 ≤ t)
    (he : t % 2 = 0) (h3 : t + 3 ≤ n) (hn : 20 ≤ n) :
    zp x t * Gf V U (n - t) x ≤ Gf V U (n - 2) x + 2 * Gf V U (n - 6) x := by
  have a := Gp hx hV hU hxU ht h3
  have b : f2 t * Gf V U (n - t) x ≤ 2 * Gf V U (n - 6) x := by
    unfold f2
    split
    · exact mul_le_mul_of_nonneg_left (Gf_mono hx hV hU (by omega) (by omega) (by omega)) (by norm_num)
    · rw [zero_mul]; linarith [Gf_nn hx hV hU (n - 6)]
  unfold zp
  linear_combination a + b
theorem LGe_eq (n : ℕ) (hn : 20 ≤ n) (x : ℝ) :
    cmp LGeA n x = Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) n x + Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) (n - 2) x
      + 2 * Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) (n - 6) x ∧
    cmp LGeB n x = Gf (4 * x) 2 n x + Gf (4 * x) 2 (n - 2) x + 2 * Gf (4 * x) 2 (n - 6) x := by
  have e1 : n + 2 - 4 = n - 2 := by omega
  have e2 : n + 2 - 5 = n - 3 := by omega
  have e3 : n + 2 - 6 = n - 2 - 2 := by omega
  have e4 : n + 2 - 7 = n - 2 - 3 := by omega
  have e5 : n + 2 - 10 = n - 6 - 2 := by omega
  have e6 : n + 2 - 11 = n - 6 - 3 := by omega
  constructor <;>
  · simp only [TriStep.cmp, tm, LGeA, LGeB, Gf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.reduceAdd, e1, e2, e3, e4, e5, e6, S_three]
    push_cast
    ring
theorem LGo_eq (n : ℕ) (hn : 20 ≤ n) (x : ℝ) :
    cmp LGoA n x = Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) n x + Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) (n - 2) x
      + 2 * Gf (4 * x) 2 (n - 5) x ∧
    cmp LGoB n x = Gf (4 * x) 2 n x + Gf (4 * x) 2 (n - 2) x + 2 * Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) (n - 5) x := by
  have e1 : n + 2 - 4 = n - 2 := by omega
  have e2 : n + 2 - 5 = n - 3 := by omega
  have e3 : n + 2 - 6 = n - 2 - 2 := by omega
  have e4 : n + 2 - 7 = n - 2 - 3 := by omega
  have e5 : n + 2 - 9 = n - 5 - 2 := by omega
  have e6 : n + 2 - 10 = n - 5 - 3 := by omega
  constructor <;>
  · simp only [TriStep.cmp, tm, LGoA, LGoB, Gf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, Nat.reduceAdd, e1, e2, e3, e4, e5, e6, S_three]
    push_cast
    ring
theorem G_beat (n t : ℕ) (hn : Rg n) (ht : 4 ≤ t) (h3 : t + 3 ≤ n) :
    Beat n (cA (eA 1 2 2) (eB 1 2 2) t n) (cB (eA 1 2 2) (eB 1 2 2) t n) := by
  have hn20 : 20 ≤ n := by unfold Rg at hn; omega
  have key : ∀ x : ℝ, 0 < x →
      0 ≤ x ^ 4 + 5 * x ^ 2 + 2 ∧ 0 ≤ x ^ 3 + 3 * x ∧ x * (x ^ 3 + 3 * x) ≤ x ^ 4 + 5 * x ^ 2 + 2 ∧ 0 ≤ 4 * x ∧ x * 2 ≤ 4 * x := by
    intro x hx
    refine ⟨by positivity, by positivity, ?_, by positivity, by linarith⟩
    nlinarith [sq_nonneg x]
  rcases Nat.mod_two_eq_zero_or_one t with he | ho
  · refine beat_Ge n hn _ _ (fun x hx => ?_)
    obtain ⟨hV, hU, hxU, hB, hxB⟩ := key x hx
    have a := Gz hx hV hU hxU ht he h3 hn20
    have b := Gz hx hB (by norm_num : (0 : ℝ) ≤ 2) hxB ht he h3 hn20
    have eg : g2 t = 0 := by rw [g2, if_neg (by omega)]
    have eA' : cA (eA 1 2 2) (eB 1 2 2) t n x = Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) n x
        + zp x t * Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) (n - t) x := by
      simp only [cA, eg, zero_mul, add_zero, eA122 n (by omega), eA122 (n - t) (by omega)]
    have eB' : cB (eA 1 2 2) (eB 1 2 2) t n x = Gf (4 * x) 2 n x + zp x t * Gf (4 * x) 2 (n - t) x := by
      simp only [cB, eg, zero_mul, add_zero, eB122 n (by omega), eB122 (n - t) (by omega)]
    obtain ⟨l1, l2⟩ := LGe_eq n hn20 x
    have n1 := add_nonneg (Gf_nn hx hV hU n) (mul_nonneg (zp_nn hx t) (Gf_nn hx hV hU (n - t)))
    have n2 := add_nonneg (Gf_nn hx hB (by norm_num : (0 : ℝ) ≤ 2) n)
      (mul_nonneg (zp_nn hx t) (Gf_nn hx hB (by norm_num : (0 : ℝ) ≤ 2) (n - t)))
    rw [eA', eB', abs_of_nonneg n1, abs_of_nonneg n2, l1, l2]
    exact ⟨by linarith, by linarith⟩
  · refine beat_Go n hn _ _ (fun x hx => ?_)
    obtain ⟨hV, hU, hxU, hB, hxB⟩ := key x hx
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have ht5 : 5 ≤ t := by omega
    have a := Gp hx hV hU hxU ht h3
    have b := Gp hx hB h2 hxB ht h3
    have c := Gf_mono hx hV hU (i := n - t) (j := n - 5) (by omega) (by omega) (by omega)
    have d := Gf_mono hx hB h2 (i := n - t) (j := n - 5) (by omega) (by omega) (by omega)
    have eg : g2 t = 2 := by rw [g2, if_pos ho]
    have eA' : cA (eA 1 2 2) (eB 1 2 2) t n x = Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) n x
        + S x t * Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) (n - t) x + 2 * Gf (4 * x) 2 (n - t) x := by
      simp only [cA, eg, zp_odd x ho, eA122 n (by omega), eA122 (n - t) (by omega), eB122 (n - t) (by omega)]
    have eB' : cB (eA 1 2 2) (eB 1 2 2) t n x = Gf (4 * x) 2 n x + S x t * Gf (4 * x) 2 (n - t) x
        + 2 * Gf (x ^ 4 + 5 * x ^ 2 + 2) (x ^ 3 + 3 * x) (n - t) x := by
      simp only [cB, eg, zp_odd x ho, eB122 n (by omega), eB122 (n - t) (by omega), eA122 (n - t) (by omega)]
    obtain ⟨l1, l2⟩ := LGo_eq n hn20 x
    have n1 := add_nonneg (add_nonneg (Gf_nn hx hV hU n) (mul_nonneg (S_nn hx t) (Gf_nn hx hV hU (n - t))))
      (mul_nonneg h2 (Gf_nn hx hB h2 (n - t)))
    have n2 := add_nonneg (add_nonneg (Gf_nn hx hB h2 n) (mul_nonneg (S_nn hx t) (Gf_nn hx hB h2 (n - t))))
      (mul_nonneg h2 (Gf_nn hx hV hU (n - t)))
    rw [eA', eB', abs_of_nonneg n1, abs_of_nonneg n2, l1, l2]
    exact ⟨by linarith, by linarith⟩
theorem nthc_T3 (n c t : ℕ) (hn : Rg n) (ht : 3 ≤ t) (hb : 3 ≤ c) (hsum : c + t + 3 ≤ n + 2) (hc4 : c ≠ 4)
    (h125' : ¬ (c = 5 ∧ t = 3)) : Beat n (cA (thA 1 2 c) (thB 1 2 c) t n) (cB (thA 1 2 c) (thB 1 2 c) t n) := by
  have hn20 : 20 ≤ n := by unfold Rg at hn; omega
  by_cases ht3 : t = 3
  · subst ht3
    have hc5 : c ≠ 5 := fun h => h125' ⟨h, rfl⟩
    by_cases hc3 : c = 3
    · subst hc3
      exact beat_T33a n hn _ _ (fun x hx => at3 hx (prof33a hx n) (prof33a hx (n - 3)))
    · exact beat_T33b n hn _ _ (fun x hx => at3 hx (prof33b hx c n (by omega) (by omega))
        (prof33b hx c (n - 3) (by omega) (by omega)))
  · rw [thA_eq, thB_eq, show 1 + 2 = 3 by rfl]
    rcases Nat.mod_two_eq_zero_or_one t with he | ho
    · exact beat_T3e n hn _ _ (fun x hx => dom_T3e hx (1 + c) (2 + c) (1 + c) (2 + c) n t hn20 (by omega) he
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    · exact beat_T3o n hn _ _ (fun x hx => dom_T3o hx (1 + c) (2 + c) (1 + c) (2 + c) n t hn20 (by omega) ho
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
theorem nthc_T5 (n a b c t : ℕ) (hn : Rg n) (ht : 3 ≤ t) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h4 : 4 ≤ a + b)
    (hsum : a + b + c + t ≤ n + 2) (hodd : (a + b) % 2 = 1 ∨ (a + c) % 2 = 1) :
    Beat n (cA (thA a b c) (thB a b c) t n) (cB (thA a b c) (thB a b c) t n) := by
  have hn20 : 20 ≤ n := by unfold Rg at hn; omega
  by_cases ht3 : t = 3
  · subst ht3
    rw [thA_eq, thB_eq]
    by_cases hab4 : a + b = 4
    · exact beat_T53a n hn _ _ (fun x hx => at3 hx
        (prof53a hx (a + b) (a + c) (b + c) n hab4 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (prof53a hx (a + b) (a + c) (b + c) (n - 3) hab4 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)))
    · have p : ∀ x : ℝ, 0 < x → ∀ m, 17 ≤ m → a + b + c ≤ m + 2 →
          Le2 (thG (a + b) (a + b) (a + c) (b + c)) (thH (a + b) (a + c) (b + c)) (cmp PT53bA) (cmp PT53bB) m x :=
        fun x hx m hm hs => prof53b hx (a + b) (a + c) (b + c) m
          (Q6l hx ha hab hbc (by omega) hs (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      exact beat_T53b n hn _ _ (fun x hx => at3 hx (p x hx n (by omega) (by omega))
        (p x hx (n - 3) (by omega) (by omega)))
  · rw [thA_eq, thB_eq]
    have q0 : ∀ x : ℝ, 0 < x → S x (a + b) * S x (n + 2 - (a + b)) ≤ S x 4 * S x (n + 2 - 4) :=
      fun x hx => Q4l hx ha hab hbc h4 (by omega)
    have q1 : ∀ x : ℝ, 0 < x → S x (a + b) * S x (n + 2 - t - (a + b)) ≤ S x 4 * S x (n + 2 - t - 4) :=
      fun x hx => Q4l hx (M := n + 2 - t) ha hab hbc h4 (by omega)
    have h7 : t + 5 ≤ n := by omega
    rcases Nat.mod_two_eq_zero_or_one t with he | ho
    · exact beat_T5e n hn _ _ (fun x hx => dom_T5e hx (a + b) (a + c) (b + c) n t hn20 (by omega) he h7
        (q0 x hx) (q1 x hx) (by omega) (by omega) h4 (by omega) (by omega) (by omega))
    · exact beat_T5o n hn _ _ (fun x hx => dom_T5o hx (a + b) (a + c) (b + c) n t hn20 (by omega) ho h7
        (q0 x hx) (q1 x hx) (by omega) (by omega) h4 (by omega) (by omega) (by omega))
theorem nthc_BI (n a b c t : ℕ) (hn : Rg n) (ht : 3 ≤ t) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h4 : 4 ≤ a + b)
    (hsum : a + b + c + t ≤ n + 2) (e1 : (a + b) % 2 = 0) (e2 : (a + c) % 2 = 0) (e3 : (b + c) % 2 = 0)
    (c1 : (a + b) % 4 = 2 → 6 ≤ a + b) (c2 : (a + c) % 4 = 2 → 6 ≤ a + c) (c3 : (b + c) % 4 = 2 → 6 ≤ b + c)
    (c4 : (a + b) % 4 = 2 → (a + c) % 4 = 2 → 10 ≤ a + c) (c5 : (a + b) % 4 = 2 → (b + c) % 4 = 2 → 10 ≤ b + c)
    (c6 : (a + c) % 4 = 2 → (b + c) % 4 = 2 → 10 ≤ b + c) :
    Beat n (cA (thA a b c) (thB a b c) t n) (cB (thA a b c) (thB a b c) t n) := by
  have hn20 : 20 ≤ n := by unfold Rg at hn; omega
  by_cases ht3 : t = 3
  · subst ht3
    rw [thA_eq, thB_eq]
    have p : ∀ x : ℝ, 0 < x → ∀ m, 17 ≤ m → a + b + c ≤ m + 2 →
        Le2 (thG (a + b) (a + b) (a + c) (b + c)) (thH (a + b) (a + c) (b + c)) (cmp PBX3A) (cmp PBX3B) m x :=
      fun x hx m hm hs => profBX hx (a + b) (a + c) (b + c) m (Q4l hx ha hab hbc h4 hs) e1 e2 e3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact beat_BX3 n hn _ _ (fun x hx => at3 hx (p x hx n (by omega) (by omega)) (p x hx (n - 3) (by omega) (by omega)))
  by_cases h6 : (a = 2 ∧ b = 2 ∧ c = 2) ∧ t + 6 = n + 2
  · obtain ⟨⟨rfl, rfl, rfl⟩, h6⟩ := h6
    exact fix_222_6 n t hn h6
  have h7 : t + 5 ≤ n := by omega
  rw [thA_eq, thB_eq]
  have q0 : ∀ x : ℝ, 0 < x → S x (a + b) * S x (n + 2 - (a + b)) ≤ S x 4 * S x (n + 2 - 4) :=
    fun x hx => Q4l hx ha hab hbc h4 (by omega)
  have q1 : ∀ x : ℝ, 0 < x → S x (a + b) * S x (n + 2 - t - (a + b)) ≤ S x 4 * S x (n + 2 - t - 4) :=
    fun x hx => Q4l hx (M := n + 2 - t) ha hab hbc h4 (by omega)
  rcases Nat.mod_two_eq_zero_or_one t with he | ho
  · exact beat_BIe n hn _ _ (fun x hx => dom_BIe hx (a + b) (a + c) (b + c) n t hn20 (by omega) he h7
      (q0 x hx) (q1 x hx) e1 e2 e3 (by omega) (by omega) (by omega) c1 c2 c3 c4 c5 c6)
  · exact beat_BXo n hn _ _ (fun x hx => dom_BXo hx (a + b) (a + b) (a + c) (b + c) n t hn20 (by omega) ho h7
      (q0 x hx) (q1 x hx) e1 e2 e3 (by omega) (by omega) (by omega) c1 c2 c3 (fun _ h2 h3 => c6 h2 h3))
theorem nthc : NThC := by
  intro n a b c t hn ht ha hab hbc hb hsum hexc h124' h125'
  by_cases h3 : a + b = 3
  · obtain rfl : a = 1 := by omega
    obtain rfl : b = 2 := by omega
    have hc2 : c ≠ 2 := fun h => hexc (Or.inl ⟨rfl, rfl, h⟩)
    have hc4 : c ≠ 4 := fun h => h124' ⟨rfl, rfl, h⟩
    exact nthc_T3 n c t hn ht (by omega) (by omega) hc4 (fun h => h125' ⟨rfl, rfl, h.1, h.2⟩)
  have h4 : 4 ≤ a + b := by omega
  by_cases hodd : (a + b) % 2 = 1 ∨ (a + c) % 2 = 1
  · exact nthc_T5 n a b c t hn ht ha hab hbc h4 hsum hodd
  have e1 : (a + b) % 2 = 0 := by omega
  have e2 : (a + c) % 2 = 0 := by omega
  have e3 : (b + c) % 2 = 0 := by omega
  have key : ¬ (a + b = 6 ∧ a + c = 6) := by
    intro h
    refine hexc ?_
    unfold Exc
    omega
  have key2 : ¬ (a + b = 6 ∧ b + c = 6) := by omega
  have key3 : ¬ (a + c = 6 ∧ b + c = 6) := by
    intro h
    refine hexc ?_
    unfold Exc
    omega
  exact nthc_BI n a b c t hn ht ha hab hbc h4 hsum e1 e2 e3 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
theorem nthx : NThX := by
  intro n a b c t hn ht hsum hexc
  have hn20 : 20 ≤ n := by unfold Rg at hn; omega
  by_cases h122 : a = 1 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := h122
    have hc : c = 2 := by unfold Exc at hexc; omega
    subst hc
    by_cases ht3 : t = 3
    · subst ht3
      refine beat_G3 n hn _ _ (fun x hx => ?_)
      have a0 := fun m => eA_nn 1 2 2 hexc m x hx
      have b0 : ∀ m, 3 ≤ m → 0 ≤ eB 1 2 2 m x := fun m hm => by
        rw [eB122 m hm]
        exact Gf_nn hx (by positivity) (by norm_num) m
      have c := cnn (t := 3) (n := n) hx (a0 n) (b0 n (by omega)) (a0 (n - 3)) (b0 (n - 3) (by omega))
      rw [abs_of_nonneg c.1, abs_of_nonneg c.2]
      exact ⟨le_rfl, le_rfl⟩
    · exact G_beat n t hn (by omega) (by omega)
  have ha : a ≠ 1 ∨ b ≠ 2 := by omega
  by_cases ht3 : t = 3
  · subst ht3
    exact beat_BX3 n hn _ _ (fun x hx => at3 hx (exc3 hx hexc ha n (by omega)) (exc3 hx hexc ha (n - 3) (by omega)))
  by_cases hM : n + 2 - t ≤ 11
  · have hM' : t + (n + 2 - t) = n + 2 := by omega
    have hs : a + b + c ≤ n + 2 - t := by omega
    revert hM' hs hM
    generalize n + 2 - t = M
    intro hM hM' hs
    rcases hexc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · omega
    · obtain rfl : M = 11 := by omega
      exact fix_155_11 n t hn hM'
    · have e : M = 8 ∨ M = 9 ∨ M = 10 ∨ M = 11 := by omega
      rcases e with rfl | rfl | rfl | rfl
      · exact fix_224_8 n t hn hM'
      · exact fix_224_9 n t hn hM'
      · exact fix_224_10 n t hn hM'
      · exact fix_224_11 n t hn hM'
    · have e : M = 10 ∨ M = 11 := by omega
      rcases e with rfl | rfl
      · exact fix_244_10 n t hn hM'
      · exact fix_244_11 n t hn hM'
    · have e : M = 9 ∨ M = 10 ∨ M = 11 := by omega
      rcases e with rfl | rfl | rfl
      · exact fix_333_9 n t hn hM'
      · exact fix_333_10 n t hn hM'
      · exact fix_333_11 n t hn hM'
  have h10 : t + 10 ≤ n := by omega
  have le : ∀ (x : ℝ), 0 < x → ∀ (B : ℕ → ℝ → ℝ), (∀ m, 10 ≤ m → 0 ≤ eA a b c m x ∧ eA a b c m x ≤ B m x) →
      |cA (eA a b c) (eB a b c) t n x| ≤ cA B (thH 6 6 10) t n x ∧
      |cB (eA a b c) (eB a b c) t n x| ≤ cB B (thH 6 6 10) t n x := by
    intro x hx B hB
    have z : ∀ m, 0 ≤ eB a b c m x ∧ eB a b c m x ≤ thH 6 6 10 m x := fun m => by
      rw [eB_zero a b c hexc ha, thH6610]
      exact ⟨le_rfl, le_rfl⟩
    exact cdom hx (hB n (by omega)) (z n) (hB (n - t) (by omega)) (z (n - t))
  rcases Nat.mod_two_eq_zero_or_one t with he | ho
  · refine beat_BXe n hn _ _ (fun x hx => ?_)
    have h1 := le x hx (thG 6 6 6 10) (fun m hm => ⟨eA_nn a b c hexc m x hx, exc_le hx hexc ha m hm⟩)
    have h2 := dom_BXe hx n t hn20 (by omega) he h10
    exact ⟨h1.1.trans ((le_abs_self _).trans h2.1), h1.2.trans ((le_abs_self _).trans h2.2)⟩
  · refine beat_BXo n hn _ _ (fun x hx => ?_)
    have h1 := le x hx (thG 4 6 6 10) (fun m hm => ⟨eA_nn a b c hexc m x hx, (exc_le hx hexc ha m hm).trans (thG64 hx m hm)⟩)
    have h2 := dom_BXo hx 4 6 6 10 n t hn20 (by omega) ho (by omega) le_rfl le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨h1.1.trans ((le_abs_self _).trans h2.1), h1.2.trans ((le_abs_self _).trans h2.2)⟩
theorem nths : NThS := by
  intro n t hn ht
  have hn20 : 20 ≤ n := by unfold Rg at hn; omega
  constructor
  · intro h7
    have e : h124 = thH 3 0 0 := by
      funext m x
      exact h124_eq m x
    by_cases ht3 : t = 3
    · subst ht3
      refine beat_T43 n hn _ _ (fun x hx => ?_)
      have a0 := fun m => thA_nn 1 2 4 m x hx
      have b0 : ∀ m, 0 ≤ h124 m x := fun m => by rw [h124_eq]; exact thH_nn hx _ _ _ _
      have c := cnn (t := 3) (n := n) hx (a0 n) (b0 n) (a0 (n - 3)) (b0 (n - 3))
      rw [abs_of_nonneg c.1, abs_of_nonneg c.2]
      exact ⟨le_rfl, le_rfl⟩
    rw [thA_eq, e, show 1 + 2 = 3 by rfl, show 1 + 4 = 5 by rfl, show 2 + 4 = 6 by rfl]
    rcases Nat.mod_two_eq_zero_or_one t with he | ho
    · exact beat_T3e n hn _ _ (fun x hx => dom_T3e hx 5 6 0 0 n t hn20 (by omega) he (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · exact beat_T3o n hn _ _ (fun x hx => dom_T3o hx 5 6 0 0 n t hn20 (by omega) ho (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · have b0 : ∀ m x, 0 < x → 0 ≤ thB 1 2 5 m x := fun m x hx => by rw [thB_eq]; exact thH_nn hx _ _ _ _
    refine beat_U3 n hn _ _ (fun x _ => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · simp only [u125A, Int.cast_ofNat]
    · have c := cnn (t := 3) (n := n) hx (thA_nn 1 2 5 n x hx) (b0 n x hx) (thA_nn 1 2 5 (n - 3) x hx) (b0 (n - 3) x hx)
      rw [abs_of_nonneg c.2]
    · exact ⟨add_nonneg (thA_nn 1 2 5 n x hx) (mul_nonneg hx.le (thA_nn 1 2 5 (n - 3) x hx)),
        mul_nonneg (by norm_num) (b0 (n - 3) x hx)⟩
end Tri.TriNum4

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

namespace Tri.Glue
open Bic Finset
open scoped Classical
theorem attach {n : ℕ} (G : SimpleGraph (Fin n))
    (Ch : (v m : ℕ) → (k : Fin m → ℕ) → (Fin m → Fin v) → (Fin m → Fin v) → SimpleGraph (Fin v ⊕ Σ i, Fin (k i)))
    (hCh : ∀ v m k s t, Ch v m k s t = Chain k s t) (Pl : Finset (Fin n) → Finset (Fin n) → Prop)
    (hPl : ∀ K T, Pl K T → Peel G K T) (K0 : Finset (Fin n)) (t : ℕ) (ht : 3 ≤ t)
    (he : ∃ (ψ : Ch 1 1 (fun _ => t - 1) (fun _ => 0) (fun _ => 0) ↪g G) (u : Fin n) (R : Finset (Fin n)),
      univ.image ψ ∩ R = {u} ∧ (∀ a ∈ univ.image ψ, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧
      Pl K0 R ∧ Pl (univ.image ψ ∪ R) univ) :
    ∃ C R u, CycEmb G C t ∧ EndCyc G C R K0 u t ∧ Peel G (C ∪ R) univ := by
  obtain ⟨ψ0, u, R, h1, h2, h3, h4⟩ := he
  obtain ⟨ψ, hψ⟩ := emb_of (hCh _ _ _ _ _) ψ0
  rw [← hψ] at h1 h2 h4
  have isC : IsCyc G (rng ψ) t :=
    Bic.Core.cyc1_isCyc G Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc t ht ψ
  exact ⟨rng ψ, R, u, ⟨ψ, rfl⟩, ⟨isC, h1, h2, hPl _ _ h3⟩, hPl _ _ h4⟩
end Tri.Glue

end

section

open Bic Finset Tri Tri.Glue
open scoped Classical
theorem Tri.Glue.det_hex (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (e : H = Tri.P n) (x : ℝ) :
    (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + H.adjMatrix ℝ * H.adjMatrix ℝ).det =
      Complex.normSq (W (Tri.P n) univ x) := by
  subst e
  rw [← det_W (Tri.P n) x]
  congr!
theorem OMA.solution : OMA.R_tricyclic_graph_maximal_energy_R1.H3 := by
  intro n hn S F
  have hS : S = fun x m => Bic.S x m := funext fun x => funext fun m => congrArg Prod.fst (S_pair x m)
  have hF : ∀ x, F x = Tri.F n x := fun x => by simp only [F, hS, Tri.F]
  have h19 : 19 ≤ n := by omega
  refine ⟨fun x hx => ?_, ?_⟩
  · intro A
    refine (det_hex n _ (OMA.R_tricyclic_graph_maximal_energy_R1.p_eq n) x).trans ?_
    rw [Tri.TriHex.wp n h19 x hx, Complex.normSq_ofReal, hF, sq]
  intro G Ch Pl E D B a b c t h1 h2 h3 h4 h3t φ0 he
  have hCh : ∀ v m k s t, Ch v m k s t = Chain k s t := fun v m k s t => chain_eq v m k s t
  obtain ⟨φ, hφ⟩ := emb_of (hCh _ _ _ _ _) φ0
  rw [← hφ] at he
  have hK : IsTheta G (rng φ) a b c :=
    Bic.Core.coreTheta Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc Bic.BicVal.valTheta (Fin n) G a b c h1 h2 h3 h4 φ
  obtain ⟨C, R, u, -, hE, hP⟩ := attach G Ch hCh Pl (fun _ _ h => peel_of h) (rng φ) t h3t he
  obtain ⟨-, hc⟩ := card_end hE
  have hcard : (rng φ).card + 1 = a + b + c := hK.2.2.2.2.1
  have L := Tri.TriLeaf.lThC (Fin n) G C R (rng φ) univ u a b c t hE hK hP
  simp only [card_univ, Fintype.card_fin] at L
  by_cases hx : Exc a b c
  · exact toB G F hF (Tri.TriNum4.nthx n a b c t hn h3t (by omega) hx) fun x h0 => (L x h0).2.1 hx
  by_cases h124' : a = 1 ∧ b = 2 ∧ c = 4
  · obtain ⟨rfl, rfl, rfl⟩ := h124'
    exact toB G F hF ((Tri.TriNum4.nths n t hn h3t).1 (by omega)) fun x h0 => (L x h0).2.2.1 rfl rfl rfl
  by_cases h125 : a = 1 ∧ b = 2 ∧ c = 5 ∧ t = 3
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h125
    exact toB G F hF (Tri.TriNum4.nths n 3 hn le_rfl).2 fun x h0 => (L x h0).2.2.2 rfl rfl rfl rfl
  exact toB G F hF (Tri.TriNum4.nthc n a b c t hn h3t h1 h2 h3 h4 (by omega) hx h124' h125) fun x h0 => (L x h0).1

end
