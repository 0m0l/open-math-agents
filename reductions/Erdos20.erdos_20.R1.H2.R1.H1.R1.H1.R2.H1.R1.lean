import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
# Crossing decompositions of the four-site matching tensors

Expand the source by its binary choices of matching. In each branch one
of the two matchings occurs at most half the time. Group the sites so only that
minority matching crosses the cut. Each such occurrence costs two
factors of the local dimension, so the product is at most the target
dimension. The first hypothesis asks for this expansion in coordinates.

The second hypothesis is a polynomial improvement over a linear lower
bound for the crossing partition rank. We prove that the restriction
maps preserve both kinds of summand, identify the diagonal coordinates
of the target by induction, and absorb the branch and copy counts.
-/

namespace OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2_H1_R1

open Finset

/-- A source expansion before applying any local linear maps. -/
def H1 : Prop :=
  let make {J : Type} [Fintype J] [DecidableEq J] (a b c e : J) (k C n : ℕ) :
      Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ :=
    let T := Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ
    let one : T := ⟨fun _ => 1, fun _ => 1⟩
    let zero : T := ⟨fun _ => 1, fun _ => 0⟩
    let mul (X Y : T) : T := ⟨fun j => X.1 j * Y.1 j, fun z =>
      X.2 (fun j => (finProdFinEquiv.symm (z j)).1) *
      Y.2 (fun j => (finProdFinEquiv.symm (z j)).2)⟩
    let add (X Y : T) : T := ⟨fun j => X.1 j + Y.1 j, fun z =>
      if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩)
      else if h' : ∀ j, X.1 j ≤ z j then
        Y.2 (fun j => ⟨z j - X.1 j, by
          have : (z j : ℕ) < X.1 j + Y.1 j := (z j).2
          have := h' j
          omega⟩) else 0⟩
    let wire (a b : J) : T := ⟨fun j => if j = a ∨ j = b then 2 else 1,
      fun z => if (z a : ℕ) = z b then 1 else 0⟩
    let power (X : T) (n : ℕ) := Nat.rec one (fun _ Z => mul Z X) n
    let copies (X : T) (c : ℕ) := Nat.rec zero (fun _ Z => add Z X) c
    let V := mul (wire a c) (wire b e)
    let W := mul (wire a e) (wire b c)
    copies (power (add (power V k) (power W k)) n) C
  ∀ k C n : ℕ, 2 ≤ k → 0 < C → 0 < n →
    let X := make (0 : Fin 4) 1 2 3 k C n
    let I := fun j => Fin (X.1 j)
    ∃ r s : ℕ, r + s ≤ C * 2 ^ n * (2 ^ k) ^ n ∧
      ∃ (f : Fin r → I 0 → I 2 → ℂ) (g : Fin r → I 1 → I 3 → ℂ)
        (u : Fin s → I 0 → I 3 → ℂ) (v : Fin s → I 1 → I 2 → ℂ),
      ∀ z, X.2 z = (∑ i, f i (z 0) (z 2) * g i (z 1) (z 3)) +
        ∑ i, u i (z 0) (z 3) * v i (z 1) (z 2)

/-- A power saving for the two crossing cuts over the complex numbers. -/
def H2 : Prop :=
  ∃ q N : ℕ, 1 ≤ q ∧ ∀ d r s : ℕ, N ≤ d →
    ∀ (f g : Fin r → Fin d → Fin d → ℂ) (u v : Fin s → Fin d → Fin d → ℂ),
    (∀ a b c e : Fin d, (if a = b ∧ c = e then (1 : ℂ) else 0) =
      (∑ i, f i a c * g i b e) + ∑ i, u i a e * v i b c) →
    d ^ (q + 1) ≤ (r + s) ^ q

lemma target :
    let T := Σ d : Fin 4 → ℕ, (∀ j, Fin (d j)) → ℂ
    let one : T := ⟨fun _ => 1, fun _ => 1⟩
    let mul (X Y : T) : T := ⟨fun j => X.1 j * Y.1 j, fun z =>
      X.2 (fun j => (finProdFinEquiv.symm (z j)).1) *
      Y.2 (fun j => (finProdFinEquiv.symm (z j)).2)⟩
    let wire (a b : Fin 4) : T := ⟨fun j => if j = a ∨ j = b then 2 else 1,
      fun z => if (z a : ℕ) = z b then 1 else 0⟩
    let pow (X : T) (n : ℕ) := Nat.rec one (fun _ Z => mul Z X) n
    let U := mul (wire 0 1) (wire 2 3)
    let diag (X : T) (d : ℕ) := ∃ E : ∀ j, Fin d → Fin (X.1 j),
      ∀ y : Fin 4 → Fin d, X.2 (fun j => E j (y j)) =
        if y 0 = y 1 ∧ y 2 = y 3 then (1 : ℂ) else 0
    ∀ k n : ℕ, diag (pow (pow U k) n) ((2 ^ k) ^ n) := by
  intro T one mul wire pow U diag
  have unit : diag one 1 := by
    refine ⟨fun _ _ => 0, fun y => ?_⟩
    rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  have times {X Y : T} {d e : ℕ} (hx : diag X d) (hy : diag Y e) :
      diag (mul X Y) (d * e) := by
    obtain ⟨E, hE⟩ := hx
    obtain ⟨F, hF⟩ := hy
    let p : Fin (d * e) ≃ Fin d × Fin e := finProdFinEquiv.symm
    refine ⟨fun j i => finProdFinEquiv (E j (p i).1, F j (p i).2), fun y => ?_⟩
    dsimp only [mul]
    simp only [Equiv.symm_apply_apply]
    rw [hE (fun j => (p (y j)).1), hF (fun j => (p (y j)).2)]
    have eq (i j : Fin (d * e)) : i = j ↔ (p i).1 = (p j).1 ∧ (p i).2 = (p j).2 :=
      p.injective.eq_iff.symm.trans Prod.ext_iff
    simp only [eq (y 0) (y 1), eq (y 2) (y 3)]
    split_ifs <;> simp_all only [one_mul, zero_mul, mul_zero] <;> tauto
  have powers {X : T} {d : ℕ} (h : diag X d) (n : ℕ) : diag (pow X n) (d ^ n) := by
    induction n with
    | zero => exact unit
    | succ n ih => rw [pow_succ]; exact times ih h
  have base : diag U 2 := by
    let L (a b j : Fin 4) (i : Fin 2) : Fin ((wire a b).1 j) :=
      ⟨if j = a ∨ j = b then i.val else 0, by
        dsimp only [wire]
        split <;> omega⟩
    refine ⟨fun j i => finProdFinEquiv (L 0 1 j i, L 2 3 j i), fun y => ?_⟩
    dsimp only [U, mul]
    simp only [Equiv.symm_apply_apply]
    change (if (y 0).val = (y 1).val then (1 : ℂ) else 0) *
      (if (y 2).val = (y 3).val then (1 : ℂ) else 0) = _
    simp only [Fin.val_inj]
    split_ifs <;> simp_all only [one_mul, zero_mul, mul_zero] <;> tauto
  exact fun k n => powers (powers base k) n

private lemma pairSums (I : Fin 4 → Type) [∀ j, Fintype (I j)]
    (w : ∀ j, I j → ℂ) :
    (∀ (f : I 0 → I 2 → ℂ) (g : I 1 → I 3 → ℂ),
      (∑ z : ∀ j, I j, (∏ j, w j (z j)) * (f (z 0) (z 2) * g (z 1) (z 3))) =
      (∑ p : I 0 × I 2, w 0 p.1 * w 2 p.2 * f p.1 p.2) *
        ∑ p : I 1 × I 3, w 1 p.1 * w 3 p.2 * g p.1 p.2) ∧
    (∀ (u : I 0 → I 3 → ℂ) (v : I 1 → I 2 → ℂ),
      (∑ z : ∀ j, I j, (∏ j, w j (z j)) * (u (z 0) (z 3) * v (z 1) (z 2))) =
      (∑ p : I 0 × I 3, w 0 p.1 * w 3 p.2 * u p.1 p.2) *
        ∑ p : I 1 × I 2, w 1 p.1 * w 2 p.2 * v p.1 p.2) := by
  let pack (a : I 0) (b : I 1) (c : I 2) (e : I 3) : ∀ j, I j :=
    Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons e (fun i => Fin.elim0 i))))
  have recov (z : ∀ j, I j) : pack (z 0) (z 1) (z 2) (z 3) = z := by
    funext j
    fin_cases j <;> rfl
  constructor
  · intro f g
    let E : (∀ j, I j) ≃ (I 0 × I 2) × (I 1 × I 3) :=
      ⟨fun z => ((z 0, z 2), (z 1, z 3)), fun p => pack p.1.1 p.2.1 p.1.2 p.2.2,
        recov, fun _ => rfl⟩
    rw [sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv E _ _ fun z => ?_
    rw [Fin.prod_univ_four]
    rw [show E z = ((z 0, z 2), (z 1, z 3)) from rfl]
    ring
  · intro u v
    let E : (∀ j, I j) ≃ (I 0 × I 3) × (I 1 × I 2) :=
      ⟨fun z => ((z 0, z 3), (z 1, z 2)), fun p => pack p.1.1 p.2.1 p.2.2 p.1.2,
        recov, fun _ => rfl⟩
    rw [sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv E _ _ fun z => ?_
    rw [Fin.prod_univ_four]
    rw [show E z = ((z 0, z 3), (z 1, z 2)) from rfl]
    ring

private lemma transport (I : Fin 4 → Type) [∀ j, Fintype (I j)]
    {d r s : ℕ} (A : ∀ j, Fin d → I j → ℂ) (X : (∀ j, I j) → ℂ)
    (f : Fin r → I 0 → I 2 → ℂ) (g : Fin r → I 1 → I 3 → ℂ)
    (u : Fin s → I 0 → I 3 → ℂ) (v : Fin s → I 1 → I 2 → ℂ)
    (expansion : ∀ z, X z = (∑ i, f i (z 0) (z 2) * g i (z 1) (z 3)) +
      ∑ i, u i (z 0) (z 3) * v i (z 1) (z 2))
    (image : ∀ y : Fin 4 → Fin d, (if y 0 = y 1 ∧ y 2 = y 3 then (1 : ℂ) else 0) =
      ∑ z : ∀ j, I j, (∏ j, A j (y j) (z j)) * X z) :
    ∃ (F G : Fin r → Fin d → Fin d → ℂ) (U V : Fin s → Fin d → Fin d → ℂ),
      ∀ a b c e : Fin d, (if a = b ∧ c = e then (1 : ℂ) else 0) =
        (∑ i, F i a c * G i b e) + ∑ i, U i a e * V i b c := by
  let act (j k : Fin 4) (h : I j → I k → ℂ) (a b : Fin d) :=
    ∑ p : I j × I k, A j a p.1 * A k b p.2 * h p.1 p.2
  refine ⟨fun i => act 0 2 (f i), fun i => act 1 3 (g i),
    fun i => act 0 3 (u i), fun i => act 1 2 (v i), ?_⟩
  intro a b c e
  let y : Fin 4 → Fin d := ![a, b, c, e]
  have h := image y
  simp only [expansion, mul_add, mul_sum, sum_add_distrib] at h
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => (pairSums I (fun j => A j (y j))).1 (f i) (g i)
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => (pairSums I (fun j => A j (y j))).2 (u i) (v i)

private lemma cost (q C n : ℕ) (h : C ^ q < 2 ^ n) :
    let d := (2 ^ (q + 1)) ^ n
    (C * 2 ^ n * d) ^ q < d ^ (q + 1) := by
  intro d
  have hd : d = (2 ^ n) ^ q * 2 ^ n := by
    dsimp [d]
    rw [← pow_mul, mul_comm, pow_mul, pow_succ]
  have hl : (C * 2 ^ n) ^ q < d := by
    rw [mul_pow, hd, mul_comm ((2 ^ n) ^ q)]
    exact Nat.mul_lt_mul_of_pos_right h (by positivity)
  rw [mul_pow, pow_succ, mul_comm (d ^ q)]
  exact Nat.mul_lt_mul_of_pos_right hl (by unfold d; positivity)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro source lower
  let make {J : Type} [Fintype J] [DecidableEq J] (a b c e : J) (k C n : ℕ) :
      Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ :=
    let T := Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ
    let one : T := ⟨fun _ => 1, fun _ => 1⟩
    let zero : T := ⟨fun _ => 1, fun _ => 0⟩
    let mul (X Y : T) : T := ⟨fun j => X.1 j * Y.1 j, fun z =>
      X.2 (fun j => (finProdFinEquiv.symm (z j)).1) *
      Y.2 (fun j => (finProdFinEquiv.symm (z j)).2)⟩
    let add (X Y : T) : T := ⟨fun j => X.1 j + Y.1 j, fun z =>
      if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩)
      else if h' : ∀ j, X.1 j ≤ z j then
        Y.2 (fun j => ⟨z j - X.1 j, by
          have : (z j : ℕ) < X.1 j + Y.1 j := (z j).2
          have := h' j
          omega⟩) else 0⟩
    let wire (a b : J) : T := ⟨fun j => if j = a ∨ j = b then 2 else 1,
      fun z => if (z a : ℕ) = z b then 1 else 0⟩
    let power (X : T) (n : ℕ) := Nat.rec one (fun _ Z => mul Z X) n
    let copies (X : T) (c : ℕ) := Nat.rec zero (fun _ Z => add Z X) c
    let V := mul (wire a c) (wire b e)
    let W := mul (wire a e) (wire b c)
    copies (power (add (power V k) (power W k)) n) C
  obtain ⟨q, N, hq, bound⟩ := lower
  let k := 1 + q
  have hk : 2 ≤ k := by omega
  refine ⟨k, hk, ?_⟩
  intro C hC
  let n := 1 + N + C ^ q
  have hn : 0 < n := by omega
  have hsize : n < 2 ^ n := Nat.lt_two_pow_self
  have hN : N ≤ (2 ^ k) ^ n := by
    rw [← pow_mul]
    exact (show N ≤ 2 ^ n by omega).trans
      (Nat.pow_le_pow_right (by decide) (by nlinarith))
  refine ⟨n, hn, ?_⟩
  let X := make (0 : Fin 4) 1 2 3 k C n
  rintro ⟨A, hA⟩
  obtain ⟨E, hE⟩ := target k n
  obtain ⟨r, s, hrs, f, g, u, v, hx⟩ := source k C n hk hC hn
  obtain ⟨F, G, U, V, h⟩ := transport (d := (2 ^ k) ^ n) (r := r) (s := s)
    (fun j => Fin (X.1 j)) (fun j a => A j (E j a)) X.2 f g u v hx
    (fun y => (hE y).symm.trans (hA (fun j => E j (y j))))
  have gap := cost q C n (by omega)
  have gap' : (C * 2 ^ n * (2 ^ k) ^ n) ^ q < ((2 ^ k) ^ n) ^ (q + 1) := by
    rw [show k = q + 1 by omega]
    exact gap
  exact gap'.not_ge
    ((bound _ r s hN F G U V h).trans (Nat.pow_le_pow_left hrs q))

end OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R2_H1_R1
