import OMAReductions.R_tricyclic_graph_maximal_energy_R1
import Mathlib

/-!
Splits the step about two cycles with a third one hung on them (H4) by the cycle lengths `r, s, t`:
two of them are 3, two of them are 6, or neither.
-/

namespace OMA.R_tricyclic_graph_maximal_energy_R1_H4_R1

open Finset
open scoped Classical

def H1 : Prop :=
 ∀ n : ℕ, (n = 20 ∨ 22 ≤ n) → ∀ G : SimpleGraph (Fin n),
 let Ch := fun (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) => SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
 match p, q with
 | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
 | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
 | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
 | _, _ => False
 let Pl := fun K T : Finset (Fin n) => ∀ Q : Finset (Fin n) → Prop, Q K →
 (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T
 let E := fun (K : Finset (Fin n)) (t : ℕ) =>
 ∃ (ψ : Ch 1 1 (fun _ => t - 1) (fun _ => 0) (fun _ => 0) ↪g G) (u : Fin n) (R : Finset (Fin n)),
 univ.image ψ ∩ R = {u} ∧ (∀ a ∈ univ.image ψ, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧
 Pl K R ∧ Pl (univ.image ψ ∪ R) univ
 let S : ℝ → ℕ → ℝ := fun x m => (Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m).1
 let F : ℝ → ℝ := fun x => let z := S x 6 + 2
 S x (n + 2) + 3 * z * S x (n - 4) + 3 * z ^ 2 * S x (n - 10) + z ^ 3 * S x (n - 16) -
 S x 7 ^ 2 * (S x (n - 12) + z * S x (n - 18))
 let D : ℝ → ℝ := fun x => (x ^ 2 • (1 : Matrix _ _ ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det
 let B : Prop := (∀ x, 0 < x → D x < F x ^ 2) ∨ ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
 ∀ x, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * D x ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F x ^ 2
 ∀ (r s t : ℕ), 3 ≤ r → 3 ≤ s → 3 ≤ t → (r = 3 ∧ s = 3 ∨ r = 3 ∧ t = 3 ∨ s = 3 ∧ t = 3) →
 (∀ φ : Ch 1 2 ![r - 1, s - 1] (fun _ => 0) (fun _ => 0) ↪g G, E (univ.image φ) t → B) ∧
 (∀ d, 1 ≤ d → ∀ φ : Ch 2 3 ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1] ↪g G, E (univ.image φ) t → B)

def H2 : Prop :=
 ∀ n : ℕ, (n = 20 ∨ 22 ≤ n) → ∀ G : SimpleGraph (Fin n),
 let Ch := fun (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) => SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
 match p, q with
 | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
 | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
 | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
 | _, _ => False
 let Pl := fun K T : Finset (Fin n) => ∀ Q : Finset (Fin n) → Prop, Q K →
 (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T
 let E := fun (K : Finset (Fin n)) (t : ℕ) =>
 ∃ (ψ : Ch 1 1 (fun _ => t - 1) (fun _ => 0) (fun _ => 0) ↪g G) (u : Fin n) (R : Finset (Fin n)),
 univ.image ψ ∩ R = {u} ∧ (∀ a ∈ univ.image ψ, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧
 Pl K R ∧ Pl (univ.image ψ ∪ R) univ
 let S : ℝ → ℕ → ℝ := fun x m => (Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m).1
 let F : ℝ → ℝ := fun x => let z := S x 6 + 2
 S x (n + 2) + 3 * z * S x (n - 4) + 3 * z ^ 2 * S x (n - 10) + z ^ 3 * S x (n - 16) -
 S x 7 ^ 2 * (S x (n - 12) + z * S x (n - 18))
 let D : ℝ → ℝ := fun x => (x ^ 2 • (1 : Matrix _ _ ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det
 let B : Prop := (∀ x, 0 < x → D x < F x ^ 2) ∨ ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
 ∀ x, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * D x ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F x ^ 2
 let R : Prop := B ∨ Nonempty (G ≃g SimpleGraph.fromRel (fun i j : Fin n => (i.val < 18 ∧ j.val = i.val / 6 * 6 + (i.val % 6 + 1) % 6) ∨ (18 ≤ i.val ∧ j.val = i.val + 1) ∨
 (j.val = 18 ∧ (i.val = 0 ∨ i.val = 6)) ∨ (i.val = 12 ∧ j.val = n - 1)))
 ∀ (r s t : ℕ), 3 ≤ r → 3 ≤ s → 3 ≤ t → (r = 6 ∧ s = 6 ∨ r = 6 ∧ t = 6 ∨ s = 6 ∧ t = 6) →
 (∀ φ : Ch 1 2 ![r - 1, s - 1] (fun _ => 0) (fun _ => 0) ↪g G, E (univ.image φ) t → R) ∧
 (∀ d, 1 ≤ d → ∀ φ : Ch 2 3 ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1] ↪g G, E (univ.image φ) t → R)

def H3 : Prop :=
 ∀ n : ℕ, (n = 20 ∨ 22 ≤ n) → ∀ G : SimpleGraph (Fin n),
 let Ch := fun (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) => SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
 match p, q with
 | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
 | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
 | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
 | _, _ => False
 let Pl := fun K T : Finset (Fin n) => ∀ Q : Finset (Fin n) → Prop, Q K →
 (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T
 let E := fun (K : Finset (Fin n)) (t : ℕ) =>
 ∃ (ψ : Ch 1 1 (fun _ => t - 1) (fun _ => 0) (fun _ => 0) ↪g G) (u : Fin n) (R : Finset (Fin n)),
 univ.image ψ ∩ R = {u} ∧ (∀ a ∈ univ.image ψ, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧
 Pl K R ∧ Pl (univ.image ψ ∪ R) univ
 let S : ℝ → ℕ → ℝ := fun x m => (Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m).1
 let F : ℝ → ℝ := fun x => let z := S x 6 + 2
 S x (n + 2) + 3 * z * S x (n - 4) + 3 * z ^ 2 * S x (n - 10) + z ^ 3 * S x (n - 16) -
 S x 7 ^ 2 * (S x (n - 12) + z * S x (n - 18))
 let D : ℝ → ℝ := fun x => (x ^ 2 • (1 : Matrix _ _ ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det
 let B : Prop := (∀ x, 0 < x → D x < F x ^ 2) ∨ ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
 ∀ x, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * D x ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F x ^ 2
 ∀ (r s t : ℕ), 3 ≤ r → 3 ≤ s → 3 ≤ t → ¬(r = 3 ∧ s = 3 ∨ r = 3 ∧ t = 3 ∨ s = 3 ∧ t = 3) → ¬(r = 6 ∧ s = 6 ∨ r = 6 ∧ t = 6 ∨ s = 6 ∧ t = 6) →
 (∀ φ : Ch 1 2 ![r - 1, s - 1] (fun _ => 0) (fun _ => 0) ↪g G, E (univ.image φ) t → B) ∧
 (∀ d, 1 ≤ d → ∀ φ : Ch 2 3 ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1] ↪g G, E (univ.image φ) t → B)

theorem main : H1 → H2 → H3 → OMA.R_tricyclic_graph_maximal_energy_R1.H4 := by
  intro h1 h2 h3 n hn G
  intro Ch Pl E S F D B R r s t hr hs ht
  by_cases a : (r = 3 ∧ s = 3 ∨ r = 3 ∧ t = 3 ∨ s = 3 ∧ t = 3)
  · have h := h1 n hn G r s t hr hs ht a
    exact ⟨fun φ e => Or.inl (h.1 φ e), fun d hd φ e => Or.inl (h.2 d hd φ e)⟩
  by_cases b : (r = 6 ∧ s = 6 ∨ r = 6 ∧ t = 6 ∨ s = 6 ∧ t = 6)
  · exact h2 n hn G r s t hr hs ht b
  have h := h3 n hn G r s t hr hs ht a b
  exact ⟨fun φ e => Or.inl (h.1 φ e), fun d hd φ e => Or.inl (h.2 d hd φ e)⟩

end OMA.R_tricyclic_graph_maximal_energy_R1_H4_R1
