import OMAStatements.S_mo_284298

namespace OMA_mo_284298

open OMA.S_mo_284298

-- Basic Field helper lemmas

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ v : Fin 4, P v := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private lemma f_add_zero (K : Field) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private lemma f_mul_one (K : Field) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma f_add_left_cancel (K : Field) {a b c : K.Carrier} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg, K.zero_add, K.zero_add] at h1
  exact h1

private lemma f_mul_zero (K : Field) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, f_add_zero]
  exact f_add_left_cancel K h

private lemma f_zero_mul (K : Field) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

-- Part 1: Wildness & Coxeter / Auslander-Reiten duality

private lemma part1a : ∃ x : Fin 4 → Int, titsForm x < 0 := by
  refine ⟨fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2, by decide⟩

private lemma part1b (x : Fin 4 → Int) :
    coxeterMap (coxeterInv x) = x ∧ coxeterInv (coxeterMap x) = x := by
  constructor <;> (funext ⟨i, hi⟩; match i, hi with
    | 0, _ => simp [coxeterMap, coxeterInv]; omega
    | 1, _ => simp [coxeterMap, coxeterInv]; omega
    | 2, _ => simp [coxeterMap, coxeterInv]; omega
    | 3, _ => simp [coxeterMap, coxeterInv]; omega)

private lemma part1c (x y : Fin 4 → Int) :
    eulerForm x y = -eulerForm y (coxeterMap x) := by
  unfold eulerForm wildQ4Arrows coxeterMap
  dsimp only
  grind

-- Explicit representations M = S_2, M1 = τ M, M2 = τ² M, M3 = τ³ M over any field K

private def repM (K : Field) : Q4Rep K where
  dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
  f02 := fun _ j => Fin.elim0 j
  f12 := fun _ j => Fin.elim0 j
  f13 := fun i _ => Fin.elim0 i
  f23 := fun i _ => Fin.elim0 i

private def repM1 (K : Field) : Q4Rep K where
  dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  f02 := fun i _ => Fin.elim0 i
  f12 := fun i _ => Fin.elim0 i
  f13 := fun _ _ => K.one
  f23 := fun _ j => Fin.elim0 j

private def repM2 (K : Field) : Q4Rep K where
  dim := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
  f02 := fun _ _ => K.one
  f12 := fun _ j => Fin.elim0 j
  f13 := fun i _ => Fin.elim0 i
  f23 := fun i _ => Fin.elim0 i

private def repM3 (K : Field) : Q4Rep K where
  dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
  f02 := fun _ j => Fin.elim0 j
  f12 := fun _ j => if j.val = 1 then K.one else K.zero
  f13 := fun _ j => if j.val = 0 then K.one else K.zero
  f23 := fun _ _ => K.one

-- Strict regularity & Baer threshold t = 3

private lemma coxeter_fwd_inv (x : Fin 4 → Int)
    (h : 0 ≤ x 0 ∧ 1 ≤ x 1 ∧ 1 ≤ x 2 ∧ 1 ≤ x 3 ∧ x 3 ≤ 2 * x 1 ∧ x 3 < x 2 ∧ x 2 < x 0 + x 1) :
    let y := coxeterMap x
    0 ≤ y 0 ∧ 1 ≤ y 1 ∧ 1 ≤ y 2 ∧ 1 ≤ y 3 ∧ y 3 ≤ 2 * y 1 ∧ y 3 < y 2 ∧ y 2 < y 0 + y 1 := by
  dsimp only [coxeterMap]
  omega

private lemma coxeter_bwd_inv (x : Fin 4 → Int)
    (h : 0 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 0 ≤ x 2 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3) :
    let y := coxeterInv x
    0 ≤ y 0 ∧ 1 ≤ y 1 ∧ y 0 ≤ y 2 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3 := by
  dsimp only [coxeterInv]
  omega

private lemma dimVec_M (K : Field) : dimVec (repM K) = fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0 := by
  funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

private lemma fwd_ge4 (K : Field) (m : Nat) (hm : 4 ≤ m) :
    let y := iterMap coxeterMap m (dimVec (repM K))
    0 ≤ y 0 ∧ 1 ≤ y 1 ∧ 1 ≤ y 2 ∧ 1 ≤ y 3 ∧ y 3 ≤ 2 * y 1 ∧ y 3 < y 2 ∧ y 2 < y 0 + y 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  induction k with
  | zero =>
    rw [dimVec_M]
    decide
  | succ k ih =>
    exact coxeter_fwd_inv _ (ih (by omega))

private lemma bwd_ge1 (K : Field) (m : Nat) (hm : 1 ≤ m) :
    let y := iterMap coxeterInv m (dimVec (repM K))
    0 ≤ y 0 ∧ 1 ≤ y 1 ∧ y 0 ≤ y 2 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero =>
    rw [dimVec_M]
    decide
  | succ k ih =>
    exact coxeter_bwd_inv _ (ih (by omega))

private lemma M_regular (K : Field) (m : Nat) :
    (∀ v : Fin 4, 0 ≤ iterMap coxeterMap m (dimVec (repM K)) v) ∧
    (∀ v : Fin 4, 0 ≤ iterMap coxeterInv m (dimVec (repM K)) v) ∧
    0 < iterMap coxeterMap m (dimVec (repM K)) 0 + iterMap coxeterMap m (dimVec (repM K)) 1 +
        iterMap coxeterMap m (dimVec (repM K)) 2 + iterMap coxeterMap m (dimVec (repM K)) 3 ∧
    0 < iterMap coxeterInv m (dimVec (repM K)) 0 + iterMap coxeterInv m (dimVec (repM K)) 1 +
        iterMap coxeterInv m (dimVec (repM K)) 2 + iterMap coxeterInv m (dimVec (repM K)) 3 := by
  have hfwd : (∀ v : Fin 4, 0 ≤ iterMap coxeterMap m (dimVec (repM K)) v) ∧
      0 < iterMap coxeterMap m (dimVec (repM K)) 0 + iterMap coxeterMap m (dimVec (repM K)) 1 +
          iterMap coxeterMap m (dimVec (repM K)) 2 + iterMap coxeterMap m (dimVec (repM K)) 3 := by
    match m with
    | 0 => rw [dimVec_M]; exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | 1 => rw [dimVec_M]; exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | 2 => rw [dimVec_M]; exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | 3 => rw [dimVec_M]; exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | m + 4 =>
      have h := fwd_ge4 K (m + 4) (by omega)
      exact ⟨fin4_cases h.1 (by omega) (by omega) (by omega), by omega⟩
  have hbwd : (∀ v : Fin 4, 0 ≤ iterMap coxeterInv m (dimVec (repM K)) v) ∧
      0 < iterMap coxeterInv m (dimVec (repM K)) 0 + iterMap coxeterInv m (dimVec (repM K)) 1 +
          iterMap coxeterInv m (dimVec (repM K)) 2 + iterMap coxeterInv m (dimVec (repM K)) 3 := by
    match m with
    | 0 => rw [dimVec_M]; exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | m + 1 =>
      have h := bwd_ge1 K (m + 1) (by omega)
      exact ⟨fin4_cases h.1 (by omega) (by omega) (by omega), by omega⟩
  exact ⟨hfwd.1, hbwd.1, hfwd.2, hbwd.2⟩

-- Brick proofs for M, M1, M2, M3

private lemma brick_M (K : Field) : IsBrick K (repM K) := by
  refine ⟨⟨2, by show 0 < 1; decide⟩, fun h => ⟨h.map 2 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩, fun ⟨v, hv⟩ i j => ?_⟩⟩
  match v, hv with
  | 0, _ => exact Fin.elim0 i
  | 1, _ => exact Fin.elim0 i
  | 2, _ =>
    have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM] at this; omega)
    have hj : j = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := j.isLt; simp [repM] at this; omega)
    subst hi; subst hj; simp
  | 3, _ => exact Fin.elim0 i

private lemma brick_M1 (K : Field) : IsBrick K (repM1 K) := by
  refine ⟨⟨1, by show 0 < 1; decide⟩, fun h => ⟨h.map 1 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩, fun ⟨v, hv⟩ i j => ?_⟩⟩
  have heq : h.map 3 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩ = h.map 1 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩ := by
    have hc := congrFun (congrFun h.comm13 ⟨0, by show 0 < 1; decide⟩) ⟨0, by show 0 < 1; decide⟩
    simp only [matMul, sumFin, repM1, K.one_mul, f_mul_one, f_add_zero] at hc
    exact hc.symm
  match v, hv with
  | 0, _ => exact Fin.elim0 i
  | 1, _ =>
    have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM1] at this; omega)
    have hj : j = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := j.isLt; simp [repM1] at this; omega)
    subst hi; subst hj; simp
  | 2, _ => exact Fin.elim0 i
  | 3, _ =>
    have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM1] at this; omega)
    have hj : j = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := j.isLt; simp [repM1] at this; omega)
    subst hi; subst hj; simp [heq]

private lemma brick_M2 (K : Field) : IsBrick K (repM2 K) := by
  refine ⟨⟨0, by show 0 < 1; decide⟩, fun h => ⟨h.map 0 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩, fun ⟨v, hv⟩ i j => ?_⟩⟩
  have heq : h.map 2 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩ = h.map 0 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩ := by
    have hc := congrFun (congrFun h.comm02 ⟨0, by show 0 < 1; decide⟩) ⟨0, by show 0 < 1; decide⟩
    simp only [matMul, sumFin, repM2, K.one_mul, f_mul_one, f_add_zero] at hc
    exact hc.symm
  match v, hv with
  | 0, _ =>
    have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM2] at this; omega)
    have hj : j = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := j.isLt; simp [repM2] at this; omega)
    subst hi; subst hj; simp
  | 1, _ => exact Fin.elim0 i
  | 2, _ =>
    have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM2] at this; omega)
    have hj : j = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := j.isLt; simp [repM2] at this; omega)
    subst hi; subst hj; simp [heq]
  | 3, _ => exact Fin.elim0 i

private lemma brick_M3 (K : Field) : IsBrick K (repM3 K) := by
  refine ⟨⟨2, by show 0 < 1; decide⟩, fun h => ⟨h.map 2 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩, fun ⟨v, hv⟩ i j => ?_⟩⟩
  let c := h.map 2 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩
  have h3 : h.map 3 ⟨0, by show 0 < 1; decide⟩ ⟨0, by show 0 < 1; decide⟩ = c := by
    have hc := congrFun (congrFun h.comm23 ⟨0, by show 0 < 1; decide⟩) ⟨0, by show 0 < 1; decide⟩
    simp only [matMul, sumFin, repM3, K.one_mul, f_mul_one, f_add_zero] at hc
    exact hc.symm
  have h1_10 : h.map 1 ⟨1, by show 1 < 2; decide⟩ ⟨0, by show 0 < 2; decide⟩ = K.zero := by
    have hc := congrFun (congrFun h.comm12 ⟨0, by show 0 < 1; decide⟩) ⟨0, by show 0 < 2; decide⟩
    simp [matMul, sumFin, repM3, f_zero_mul, f_mul_zero, K.one_mul, K.zero_add, f_add_zero] at hc
    exact hc
  have h1_11 : h.map 1 ⟨1, by show 1 < 2; decide⟩ ⟨1, by show 1 < 2; decide⟩ = c := by
    have hc := congrFun (congrFun h.comm12 ⟨0, by show 0 < 1; decide⟩) ⟨1, by show 1 < 2; decide⟩
    simp [matMul, sumFin, repM3, f_zero_mul, K.one_mul, f_mul_one, K.zero_add, f_add_zero] at hc
    exact hc
  have h1_00 : h.map 1 ⟨0, by show 0 < 2; decide⟩ ⟨0, by show 0 < 2; decide⟩ = c := by
    have hc := congrFun (congrFun h.comm13 ⟨0, by show 0 < 1; decide⟩) ⟨0, by show 0 < 2; decide⟩
    simp [matMul, sumFin, repM3, f_zero_mul, K.one_mul, f_mul_one, K.zero_add, f_add_zero] at hc
    exact hc.trans h3
  have h1_01 : h.map 1 ⟨0, by show 0 < 2; decide⟩ ⟨1, by show 1 < 2; decide⟩ = K.zero := by
    have hc := congrFun (congrFun h.comm13 ⟨0, by show 0 < 1; decide⟩) ⟨1, by show 1 < 2; decide⟩
    simp [matMul, sumFin, repM3, f_zero_mul, f_mul_zero, K.one_mul, K.zero_add, f_add_zero] at hc
    exact hc
  match v, hv with
  | 0, _ => exact Fin.elim0 i
  | 1, _ =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [h1_00, c]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [h1_01]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [h1_10]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [h1_11, c]
  | 2, _ =>
    have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM3] at this; omega)
    have hj : j = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := j.isLt; simp [repM3] at this; omega)
    subst hi; subst hj; simp
  | 3, _ =>
    have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM3] at this; omega)
    have hj : j = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := j.isLt; simp [repM3] at this; omega)
    subst hi; subst hj; simp [h3, c]

-- Exactness helpers for IsARTranslate

private lemma exact000 (K : Field)
    (f : Fin 0 → Fin 0 → K.Carrier) (g : Fin 0 → Fin 0 → K.Carrier) :
    (∀ u, (∀ i, matVec f u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w, ∃ x, matVec g x = w) ∧
    (∀ x, (∀ i, matVec g x i = K.zero) ↔ ∃ u, matVec f u = x) :=
  ⟨fun _ _ j => Fin.elim0 j,
   fun _ => ⟨fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩,
   fun _ => ⟨fun _ => ⟨fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩, fun _ i => Fin.elim0 i⟩⟩

private lemma exact011 (K : Field)
    (f : Fin 1 → Fin 0 → K.Carrier) :
    (∀ u, (∀ i, matVec f u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w, ∃ x, matVec (fun (_ : Fin 1) (_ : Fin 1) => K.one) x = w) ∧
    (∀ x, (∀ i, matVec (fun (_ : Fin 1) (_ : Fin 1) => K.one) x i = K.zero) ↔ ∃ u, matVec f u = x) := by
  refine ⟨fun _ _ j => Fin.elim0 j,
          fun w => ⟨w, funext fun i => by
            have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
            rw [hi]; simp [matVec, sumFin, K.one_mul, f_add_zero]⟩,
          fun x => ⟨fun hx => ⟨fun j => Fin.elim0 j, funext fun i => by
            have h0 := hx i
            have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
            rw [hi] at h0 ⊢
            simp [matVec, sumFin, K.one_mul, f_add_zero] at h0 ⊢
            exact h0.symm⟩,
          fun ⟨_, hu⟩ i => by rw [← hu]; simp [matVec, sumFin, f_mul_zero, f_add_zero]⟩⟩

private lemma exact110 (K : Field)
    (g : Fin 0 → Fin 1 → K.Carrier) :
    (∀ u, (∀ i, matVec (fun (_ : Fin 1) (_ : Fin 1) => K.one) u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w, ∃ x, matVec g x = w) ∧
    (∀ x, (∀ i, matVec g x i = K.zero) ↔ ∃ u, matVec (fun (_ : Fin 1) (_ : Fin 1) => K.one) u = x) := by
  refine ⟨fun u hu k => by
            have h0 := hu k
            have hk : k = ⟨0, by decide⟩ := Fin.ext (by omega)
            rw [hk] at h0 ⊢
            simp [matVec, sumFin, K.one_mul, f_add_zero] at h0
            exact h0,
          fun _ => ⟨fun _ => K.zero, funext fun i => Fin.elim0 i⟩,
          fun x => ⟨fun _ => ⟨x, funext fun i => by
            have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
            rw [hi]; simp [matVec, sumFin, K.one_mul, f_add_zero]⟩,
          fun _ i => Fin.elim0 i⟩⟩

private lemma exact220 (K : Field)
    (g : Fin 0 → Fin 2 → K.Carrier) :
    (∀ u, (∀ i, matVec (fun (i k : Fin 2) => if i.val = k.val then K.one else K.zero) u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w, ∃ x, matVec g x = w) ∧
    (∀ x, (∀ i, matVec g x i = K.zero) ↔ ∃ u, matVec (fun (i k : Fin 2) => if i.val = k.val then K.one else K.zero) u = x) := by
  refine ⟨fun u hu k => by
            have h0 := hu k
            match k with
            | ⟨0, _⟩ => simp [matVec, sumFin, f_zero_mul, K.one_mul, K.zero_add, f_add_zero] at h0; exact h0
            | ⟨1, _⟩ => simp [matVec, sumFin, f_zero_mul, K.one_mul, K.zero_add, f_add_zero] at h0; exact h0,
          fun _ => ⟨fun _ => K.zero, funext fun i => Fin.elim0 i⟩,
          fun x => ⟨fun _ => ⟨x, funext fun i => by
            match i with
            | ⟨0, _⟩ => simp [matVec, sumFin, f_zero_mul, K.one_mul, K.zero_add, f_add_zero]
            | ⟨1, _⟩ => simp [matVec, sumFin, f_zero_mul, K.one_mul, K.zero_add, f_add_zero]⟩,
          fun _ i => Fin.elim0 i⟩⟩

private lemma ar_M_M1 (K : Field) : IsARTranslate K (repM K) (repM1 K) := by
  -- 0 → P_3 → P_2 → M → 0 and 0 → M1 → I_3 → I_2 → 0
  let ι : RepHom K (projRep K 3) (projRep K 2) :=
    { map := fun | ⟨0, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨1, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨2, _⟩ => fun _ j => Fin.elim0 j
                 | ⟨3, _⟩ => fun _ _ => K.one
      comm02 := by funext i j; exact Fin.elim0 j
      comm12 := by funext i j; exact Fin.elim0 j
      comm13 := by funext i j; exact Fin.elim0 j
      comm23 := by funext i j; exact Fin.elim0 j }
  let π : RepHom K (projRep K 2) (repM K) :=
    { map := fun | ⟨0, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨1, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨2, _⟩ => fun _ _ => K.one
                 | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := by funext i j; exact Fin.elim0 j
      comm12 := by funext i j; exact Fin.elim0 j
      comm13 := by funext i j; exact Fin.elim0 i
      comm23 := by funext i j; exact Fin.elim0 i }
  let j : RepHom K (repM1 K) (injRep K 3) :=
    { map := fun | ⟨0, _⟩ => fun _ k => Fin.elim0 k
                 | ⟨1, _⟩ => fun i _ => if i.val = 0 then K.one else K.zero
                 | ⟨2, _⟩ => fun _ k => Fin.elim0 k
                 | ⟨3, _⟩ => fun _ _ => K.one
      comm02 := by funext i k; exact Fin.elim0 k
      comm12 := by
        funext i k
        simp [matMul, sumFin, injRep, repM1, f_zero_mul, K.one_mul, K.zero_add]
      comm13 := by
        funext i k
        simp [matMul, sumFin, injRep, repM1, f_mul_zero, K.one_mul, K.zero_add, f_add_zero]
      comm23 := by funext i k; exact Fin.elim0 k }
  let ν : RepHom K (injRep K 3) (injRep K 2) :=
    { map := fun | ⟨0, _⟩ => fun _ _ => K.one
                 | ⟨1, _⟩ => fun _ k => if k.val = 1 then K.one else K.zero
                 | ⟨2, _⟩ => fun _ _ => K.one
                 | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := by
        funext i k
        simp [matMul, sumFin, injRep, K.one_mul, f_add_zero]
      comm12 := by
        funext i k
        match k with
        | ⟨0, _⟩ => simp [matMul, sumFin, injRep, K.one_mul, f_add_zero]
        | ⟨1, _⟩ => simp [matMul, sumFin, injRep, K.one_mul, f_add_zero]
      comm13 := by funext i k; exact Fin.elim0 i
      comm23 := by funext i k; exact Fin.elim0 i }
  refine ⟨3, 2, ι, π, j, ν, ?_, ?_⟩
  · refine fin4_cases ?_ ?_ ?_ ?_
    · exact exact000 K _ _
    · exact exact000 K _ _
    · exact exact011 K _
    · exact exact110 K _
  · refine fin4_cases ?_ ?_ ?_ ?_
    · exact exact011 K _
    · refine ⟨fun u hu k => by
                have h0 := hu ⟨0, by show 0 < 2; decide⟩
                simp [matVec, sumFin, j, repM1, K.one_mul, f_add_zero] at h0
                have hk : k = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := k.isLt; simp [repM1] at this; omega)
                rw [hk]; exact h0,
              fun w => ⟨fun i => if i.val = 1 then w ⟨0, by show 0 < 1; decide⟩ else K.zero, funext fun i => by
                have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [injRep] at this; omega)
                rw [hi]; simp [matVec, sumFin, ν, injRep, f_mul_zero, K.one_mul, K.zero_add, f_add_zero]⟩,
              fun x => ⟨fun hx => ⟨fun _ => x ⟨0, by show 0 < 2; decide⟩, funext fun i => by
                have h0 := hx ⟨0, by show 0 < 1; decide⟩
                simp [matVec, sumFin, ν, injRep, f_zero_mul, K.one_mul, K.zero_add, f_add_zero] at h0
                match i with
                | ⟨0, _⟩ => simp [matVec, sumFin, j, injRep, repM1, K.one_mul, f_add_zero]
                | ⟨1, _⟩ => simp [matVec, sumFin, j, injRep, repM1, f_zero_mul, f_add_zero, h0]⟩,
              fun ⟨u, hu⟩ i => by
                rw [← hu]; simp [matVec, sumFin, ν, j, injRep, repM1, f_zero_mul, K.one_mul, K.zero_add, f_add_zero]⟩⟩
    · exact exact011 K _
    · exact exact110 K _

private lemma ar_M1_M2 (K : Field) : IsARTranslate K (repM1 K) (repM2 K) := by
  -- 0 → P_2 → P_1 → M1 → 0 and 0 → M2 → I_2 → I_1 → 0
  let ι : RepHom K (projRep K 2) (projRep K 1) :=
    { map := fun | ⟨0, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨1, _⟩ => fun _ j => Fin.elim0 j
                 | ⟨2, _⟩ => fun _ _ => K.one
                 | ⟨3, _⟩ => fun i _ => if i.val = 1 then K.one else K.zero
      comm02 := by funext i j; exact Fin.elim0 j
      comm12 := by funext i j; exact Fin.elim0 j
      comm13 := by funext i j; exact Fin.elim0 j
      comm23 := by
        funext i j
        match i with
        | ⟨0, _⟩ => simp [matMul, sumFin, projRep, f_zero_mul, f_add_zero]
        | ⟨1, _⟩ => simp [matMul, sumFin, projRep, K.one_mul, f_add_zero] }
  let π : RepHom K (projRep K 1) (repM1 K) :=
    { map := fun | ⟨0, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨1, _⟩ => fun _ _ => K.one
                 | ⟨2, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨3, _⟩ => fun _ j => if j.val = 0 then K.one else K.zero
      comm02 := by funext i j; exact Fin.elim0 i
      comm12 := by funext i j; exact Fin.elim0 i
      comm13 := by
        funext i j
        simp [matMul, sumFin, projRep, repM1, f_mul_zero, K.one_mul, K.zero_add, f_add_zero]
      comm23 := by
        funext i j
        simp [matMul, sumFin, projRep, repM1, f_zero_mul, K.one_mul, K.zero_add] }
  let j : RepHom K (repM2 K) (injRep K 2) :=
    { map := fun | ⟨0, _⟩ => fun _ _ => K.one
                 | ⟨1, _⟩ => fun _ k => Fin.elim0 k
                 | ⟨2, _⟩ => fun _ _ => K.one
                 | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := by funext i k; simp [matMul, sumFin, injRep, repM2, K.one_mul, f_add_zero]
      comm12 := by funext i k; exact Fin.elim0 k
      comm13 := by funext i k; exact Fin.elim0 i
      comm23 := by funext i k; exact Fin.elim0 i }
  let ν : RepHom K (injRep K 2) (injRep K 1) :=
    { map := fun | ⟨0, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨1, _⟩ => fun _ _ => K.one
                 | ⟨2, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := by funext i k; exact Fin.elim0 i
      comm12 := by funext i k; exact Fin.elim0 i
      comm13 := by funext i k; exact Fin.elim0 i
      comm23 := by funext i k; exact Fin.elim0 i }
  refine ⟨2, 1, ι, π, j, ν, ?_, ?_⟩
  · refine fin4_cases ?_ ?_ ?_ ?_
    · exact exact000 K _ _
    · exact exact011 K _
    · exact exact110 K _
    · refine ⟨fun u hu k => by
                have h0 := hu ⟨1, by show 1 < 2; decide⟩
                simp [matVec, sumFin, ι, projRep, K.one_mul, f_add_zero] at h0
                have hk : k = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := k.isLt; simp [projRep] at this; omega)
                rw [hk]; exact h0,
              fun w => ⟨fun i => if i.val = 0 then w ⟨0, by show 0 < 1; decide⟩ else K.zero, funext fun i => by
                have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM1] at this; omega)
                rw [hi]; simp [matVec, sumFin, π, projRep, repM1, f_mul_zero, K.one_mul, K.zero_add, f_add_zero]⟩,
              fun x => ⟨fun hx => ⟨fun _ => x ⟨1, by show 1 < 2; decide⟩, funext fun i => by
                have h0 := hx ⟨0, by show 0 < 1; decide⟩
                simp [matVec, sumFin, π, projRep, f_zero_mul, K.one_mul, K.zero_add, f_add_zero] at h0
                match i with
                | ⟨0, _⟩ => simp [matVec, sumFin, ι, projRep, f_zero_mul, f_add_zero, h0]
                | ⟨1, _⟩ => simp [matVec, sumFin, ι, projRep, K.one_mul, f_add_zero]⟩,
              fun ⟨u, hu⟩ i => by
                rw [← hu]; simp [matVec, sumFin, π, ι, projRep, f_zero_mul, K.one_mul, K.zero_add, f_add_zero]⟩⟩
  · refine fin4_cases ?_ ?_ ?_ ?_
    · exact exact110 K _
    · exact exact011 K _
    · exact exact110 K _
    · exact exact000 K _ _

private lemma ar_M2_M3 (K : Field) : IsARTranslate K (repM2 K) (repM3 K) := by
  -- 0 → P_3 → P_0 → M2 → 0 and 0 → M3 → I_3 → I_0 → 0
  let ι : RepHom K (projRep K 3) (projRep K 0) :=
    { map := fun | ⟨0, _⟩ => fun _ k => Fin.elim0 k
                 | ⟨1, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨2, _⟩ => fun _ k => Fin.elim0 k
                 | ⟨3, _⟩ => fun _ _ => K.one
      comm02 := by funext i k; exact Fin.elim0 k
      comm12 := by funext i k; exact Fin.elim0 k
      comm13 := by funext i k; exact Fin.elim0 k
      comm23 := by funext i k; exact Fin.elim0 k }
  let π : RepHom K (projRep K 0) (repM2 K) :=
    { map := fun | ⟨0, _⟩ => fun _ _ => K.one
                 | ⟨1, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨2, _⟩ => fun _ _ => K.one
                 | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := by funext i k; simp [matMul, sumFin, projRep, repM2, K.one_mul, f_add_zero]
      comm12 := by funext i k; exact Fin.elim0 k
      comm13 := by funext i k; exact Fin.elim0 i
      comm23 := by funext i k; exact Fin.elim0 i }
  let j : RepHom K (repM3 K) (injRep K 3) :=
    { map := fun | ⟨0, _⟩ => fun _ k => Fin.elim0 k
                 | ⟨1, _⟩ => fun i k => if i.val = k.val then K.one else K.zero
                 | ⟨2, _⟩ => fun _ _ => K.one
                 | ⟨3, _⟩ => fun _ _ => K.one
      comm02 := by funext i k; exact Fin.elim0 k
      comm12 := by
        funext i k
        match k with
        | ⟨0, _⟩ => simp [matMul, sumFin, injRep, repM3, f_zero_mul, K.one_mul, K.zero_add]
        | ⟨1, _⟩ => simp [matMul, sumFin, injRep, repM3, f_mul_zero, K.one_mul, K.zero_add, f_add_zero]
      comm13 := by
        funext i k
        match k with
        | ⟨0, _⟩ => simp [matMul, sumFin, injRep, repM3, f_mul_zero, K.one_mul, K.zero_add, f_add_zero]
        | ⟨1, _⟩ => simp [matMul, sumFin, injRep, repM3, f_zero_mul, K.one_mul, K.zero_add]
      comm23 := by funext i k; simp [matMul, sumFin, injRep, repM3, K.one_mul, f_add_zero] }
  let ν : RepHom K (injRep K 3) (injRep K 0) :=
    { map := fun | ⟨0, _⟩ => fun _ _ => K.one
                 | ⟨1, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨2, _⟩ => fun i _ => Fin.elim0 i
                 | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := by funext i k; exact Fin.elim0 i
      comm12 := by funext i k; exact Fin.elim0 i
      comm13 := by funext i k; exact Fin.elim0 i
      comm23 := by funext i k; exact Fin.elim0 i }
  refine ⟨3, 0, ι, π, j, ν, ?_, ?_⟩
  · refine fin4_cases ?_ ?_ ?_ ?_
    · exact exact011 K _
    · exact exact000 K _ _
    · exact exact011 K _
    · exact exact110 K _
  · refine fin4_cases ?_ ?_ ?_ ?_
    · exact exact011 K _
    · exact exact220 K _
    · exact exact110 K _
    · exact exact110 K _

private lemma part234 (K : Field) :
    ∃ (M M1 M2 M3 : Q4Rep K),
      IsSimple K M ∧ IsBrick K M ∧ titsForm (dimVec M) = 1 ∧
      (∀ m : Nat,
        (∀ v : Fin 4, 0 ≤ iterMap coxeterMap m (dimVec M) v) ∧
        (∀ v : Fin 4, 0 ≤ iterMap coxeterInv m (dimVec M) v) ∧
        0 < iterMap coxeterMap m (dimVec M) 0 + iterMap coxeterMap m (dimVec M) 1 +
            iterMap coxeterMap m (dimVec M) 2 + iterMap coxeterMap m (dimVec M) 3 ∧
        0 < iterMap coxeterInv m (dimVec M) 0 + iterMap coxeterInv m (dimVec M) 1 +
            iterMap coxeterInv m (dimVec M) 2 + iterMap coxeterInv m (dimVec M) 3) ∧
      IsARTranslate K M M1 ∧ IsARTranslate K M1 M2 ∧ IsARTranslate K M2 M3 ∧
      IsBrick K M1 ∧ IsBrick K M2 ∧ IsBrick K M3 ∧
      dimVec M1 = coxeterMap (dimVec M) ∧
      dimVec M2 = coxeterMap (dimVec M1) ∧
      dimVec M3 = coxeterMap (dimVec M2) ∧
      ¬ HasNonzeroHom K M M1 ∧
      HasNonzeroHom K M M2 ∧
      titsForm (fun v => dimVec M v + coxeterInv (dimVec M) v) = 0 ∧
      ¬ HasNonzeroHom K M M3 ∧
      (∀ m : Nat, 4 ≤ m → 0 < eulerForm (dimVec M) (iterMap coxeterMap m (dimVec M))) := by
  refine ⟨repM K, repM1 K, repM2 K, repM3 K, rfl, brick_M K, rfl, M_regular K,
    ar_M_M1 K, ar_M1_M2 K, ar_M2_M3 K, brick_M1 K, brick_M2 K, brick_M3 K,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  · funext ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  · funext ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  · rintro ⟨_, ⟨v, hv⟩, i, j, _⟩
    match v, hv with
    | 0, _ => exact Fin.elim0 i
    | 1, _ => exact Fin.elim0 j
    | 2, _ => exact Fin.elim0 i
    | 3, _ => exact Fin.elim0 j
  · let h : RepHom K (repM K) (repM2 K) :=
      { map := fun | ⟨0, _⟩ => fun _ j => Fin.elim0 j
                   | ⟨1, _⟩ => fun i _ => Fin.elim0 i
                   | ⟨2, _⟩ => fun _ _ => K.one
                   | ⟨3, _⟩ => fun i _ => Fin.elim0 i
        comm02 := by funext i j; exact Fin.elim0 j
        comm12 := by funext i j; exact Fin.elim0 j
        comm13 := by funext i j; exact Fin.elim0 i
        comm23 := by funext i j; exact Fin.elim0 i }
    exact ⟨h, 2, ⟨0, by show 0 < 1; decide⟩, ⟨0, by show 0 < 1; decide⟩, Ne.symm K.zero_ne_one⟩
  · rfl
  · rintro ⟨h, ⟨v, hv⟩, i, j, hne⟩
    match v, hv with
    | 0, _ => exact Fin.elim0 i
    | 1, _ => exact Fin.elim0 j
    | 2, _ =>
      have hc := congrFun (congrFun h.comm23 ⟨0, by show 0 < 1; decide⟩) ⟨0, by show 0 < 1; decide⟩
      simp only [matMul, sumFin, repM, repM3, K.one_mul, f_add_zero] at hc
      have hi : i = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := i.isLt; simp [repM3] at this; omega)
      have hj : j = ⟨0, by show 0 < 1; decide⟩ := Fin.ext (by have := j.isLt; simp [repM] at this; omega)
      subst hi; subst hj; exact hne hc
    | 3, _ => exact Fin.elim0 j
  · intro m hm
    have h := fwd_ge4 K m hm
    rw [dimVec_M]
    unfold eulerForm wildQ4Arrows
    dsimp only
    rw [← dimVec_M K]
    grind

end OMA_mo_284298

theorem OMA.solution : type_of% @OMA.S_mo_284298.main :=
  ⟨OMA_mo_284298.part1a, OMA_mo_284298.part1b, OMA_mo_284298.part1c, OMA_mo_284298.part234⟩
