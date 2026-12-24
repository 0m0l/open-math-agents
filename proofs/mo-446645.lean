import OMAStatements.S_mo_446645

open OMA.S_mo_446645
open TriangleGrid TriangleTransfer TriangleWeighted TriangleRigidity Finset
open scoped Matrix

-- The rational projection erases all integral displacements but keeps the
-- irrational scale of a tilted triangle. Oriented area survives subdivision.
private theorem coordinateProjection :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 0 ∧ f (Real.sqrt 2 / 2) = 1 := by
  let p : Submodule ℚ ℝ := Submodule.span ℚ {1}
  have hn : Real.sqrt 2 / 2 ∉ p := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    apply irrational_sqrt_two
    refine ⟨2 * q, ?_⟩
    change (q : ℝ) * 1 = Real.sqrt 2 / 2 at hq
    push_cast
    linarith
  obtain ⟨f, hf, hs⟩ :=
    LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℚ) hn 1
  have h1 : (1 : ℝ) ∈ p := Submodule.subset_span (by simp)
  exact ⟨f, congrArg (fun g : p →ₗ[ℚ] ℚ => g ⟨1, h1⟩) hf, hs⟩

private noncomputable def reportArea (f : ℝ →ₗ[ℚ] ℚ) (e : Edge) : ℚ :=
  let a := atPoint e.line e.first
  let b := atPoint e.line e.last
  f a.1 * f b.2 - f a.2 * f b.1

private noncomputable def totalArea (f : ℝ →ₗ[ℚ] ℚ) (s : Multiset Edge) : ℚ :=
  (s.map (reportArea f)).sum

private theorem splitArea (f : ℝ →ₗ[ℚ] ℚ) {e : Edge} {s : Multiset Edge}
    (hs : Subdivides e s) : totalArea f s = reportArea f e := by
  induction hs with
  | keep e => simp [totalArea]
  | split line a b c _ _ ih₁ ih₂ =>
    rw [totalArea, Multiset.map_add, Multiset.sum_add]
    change totalArea f _ + totalArea f _ = _
    rw [ih₁, ih₂]
    rcases line with ⟨dir, off⟩
    cases dir <;> simp [reportArea, atPoint] <;> ring

private theorem cancellingArea (f : ℝ →ₗ[ℚ] ℚ) (s : Multiset Edge) :
    totalArea f s + totalArea f (s.map Edge.reverse) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [totalArea]
  | cons e s ih =>
    simp only [totalArea, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    have he : reportArea f e + reportArea f e.reverse = 0 := by
      simp [reportArea, Edge.reverse]
      ring
    linarith

private theorem tileArea (f : ℝ →ₗ[ℚ] ℚ) (h₁ : f 1 = 0)
    (h₂ : f (Real.sqrt 2 / 2) = 1) (t : Tile) :
    ∑ j : Fin 3, reportArea f (t.side j) = if t.kind.tilted then 2 else 0 := by
  have hroot : f (Real.sqrt 2) = 2 := by
    rw [show Real.sqrt 2 = Real.sqrt 2 / 2 + Real.sqrt 2 / 2 by ring, map_add, h₂]
    norm_num
  rcases t with ⟨⟨x, y⟩, k⟩
  cases k <;>
    simp [Fin.sum_univ_succ, Tile.side, Tile.advance, Edge.finish, reportArea, atPoint,
      param, edgeAt, through, Kind.code, Kind.tilted, Kind.scale, h₁, h₂, hroot, two_mul] <;>
    ring

private theorem rectangleArea (f : ℝ →ₗ[ℚ] ℚ) (hf : f 1 = 0) (m n : ℕ) :
    ∑ j : Fin 4, reportArea f (rectEdge m n j) = 0 := by
  have hn (k : ℕ) : f (k : ℝ) = 0 := by
    induction k with
    | zero => simp
    | succ k ih => push_cast; rw [map_add, ih, hf, add_zero]
  simp [Fin.sum_univ_succ, rectEdge, rectCode, edgeAt, reportArea, atPoint, through, param, hn]

private theorem rigidity (I : Type) [Fintype I] (t : I → Tile) (m n : ℕ)
    (pieces : I → Fin 3 → Multiset Edge) (boundary : Fin 4 → Multiset Edge)
    (hp : ∀ i j, Subdivides ((t i).side j) (pieces i j))
    (hb : ∀ j, Subdivides (rectEdge m n j) (boundary j))
    (hc : ∃ inside : Multiset Edge, (∑ i, ∑ j, pieces i j) =
      (∑ j, boundary j) + inside + inside.map Edge.reverse) :
    ∀ i, (t i).kind.tilted = false := by
  obtain ⟨f, h₁, h₂⟩ := coordinateProjection
  obtain ⟨inside, hi⟩ := hc
  let area : Multiset Edge →+ ℚ :=
    { toFun := totalArea f
      map_zero' := by simp [totalArea]
      map_add' := fun a b => by simp [totalArea, Multiset.map_add, Multiset.sum_add] }
  have h := congrArg area hi
  simp only [map_add, map_sum] at h
  change (∑ i, ∑ j, totalArea f (pieces i j)) =
    (∑ j, totalArea f (boundary j)) + totalArea f inside +
      totalArea f (inside.map Edge.reverse) at h
  simp_rw [fun i j => splitArea f (hp i j), fun j => splitArea f (hb j),
    tileArea f h₁ h₂, rectangleArea f h₁] at h
  have hz : (∑ i, if (t i).kind.tilted then (2 : ℚ) else 0) = 0 := by
    linarith [cancellingArea f inside]
  intro i
  by_contra hn
  have ht : (t i).kind.tilted = true := by
    cases ht : (t i).kind.tilted
    · exact (hn ht).elim
    · rfl
  have hl := Finset.single_le_sum
    (s := (Finset.univ : Finset I))
    (f := fun j => if (t j).kind.tilted then (2 : ℚ) else 0)
    (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
  rw [hz, ht] at hl
  norm_num at hl

private theorem maskWeight (q : Mask) (t : ℕ) :
    (∑ e ∈ (univ.filter fun e => legal q e), t ^ joins e) = factorAt t q := by
  rcases q with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Fintype.sum_prod_type, Finset.sum_filter, legal, joins, factorAt,
      Bool.toNat] <;> ring

private theorem weightProduct (m n t : ℕ) (d : Pattern m n) :
    (∑ e ∈ Fintype.piFinset (fun v : Vertex m n =>
      univ.filter (fun e => legal (boardMask d v) e)), t ^ (∑ v, joins (e v))) =
      ∏ v, factorAt t (boardMask d v) := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_univ_sum
    (fun v : Vertex m n => univ.filter (fun e => legal (boardMask d v) e))
    (fun _ e => t ^ joins e)]
  simp_rw [maskWeight]

private theorem zeroWeight (m n : ℕ) : partitionSum m n 0 = 2 ^ (m*n) := by
  simp [partitionSum, factorAt, pow_mul, Nat.mul_comm]

private theorem tilingCount (m n : ℕ) :
    Fintype.card (Tiling m n) =
      ∑ d : Pattern m n, ∏ v : Vertex m n, factor (boardMask d v) := by
  classical
  have hf (q : Mask) :
      Fintype.card {e : Mask // legal q e = true} = factor q := by
    have h := maskWeight q 1
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
    simpa only [one_pow, factorAt, factor, one_mul, mul_one, add_assoc] using h
  have cardChoices (d : Pattern m n) :
      Fintype.card {e : Vertex m n → Mask // ∀ v, legal (boardMask d v) (e v) = true} =
        ∏ v : Vertex m n, factor (boardMask d v) := by
    let E : {e : Vertex m n → Mask // ∀ v, legal (boardMask d v) (e v) = true} ≃
        ((v : Vertex m n) → {e : Mask // legal (boardMask d v) e = true}) :=
      { toFun := fun e v => ⟨e.1 v, e.2 v⟩
        invFun := fun e => ⟨fun v => (e v).1, fun v => (e v).2⟩
        left_inv := fun e => Subtype.ext rfl
        right_inv := fun e => funext fun v => Subtype.ext rfl }
    rw [Fintype.card_congr E, Fintype.card_pi]
    simp_rw [hf]
  unfold Tiling
  rw [Fintype.card_sigma]
  simp_rw [cardChoices]

private def chain {m n : ℕ} (a : Option (Row m)) (d : Pattern m n) : ℕ :=
  ∏ j : Fin (n+1), interface (if j = 0 then a else beforeRow d j) (afterRow d j)

private def rowSum (m n : ℕ) (a : Option (Row m)) : ℕ :=
  ∑ d : Pattern m n, chain a d

private theorem chainCons {m n : ℕ} (a : Option (Row m)) (b : Row m)
    (d : Pattern m n) :
    chain a (Fin.cons b d) = interface a (some b) * chain (some b) d := by
  unfold chain
  rw [Fin.prod_univ_succ]
  simp [afterRow]
  apply Or.inl
  apply Finset.prod_congr rfl
  intro j _
  refine congrArg₂ interface ?_ ?_
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [beforeRow]
    · simp [beforeRow, Fin.succ_ne_zero]
      exact @Fin.cons_succ n (fun _ => Row m) b d i
  · by_cases h : j.val < n
    · simp [h]
      exact @Fin.cons_succ n (fun _ => Row m) b d ⟨j.val, h⟩
    · simp [h]

private theorem rowStep (m n : ℕ) (a : Option (Row m)) :
    rowSum m (n+1) a = ∑ b : Row m, interface a (some b) * rowSum m n (some b) := by
  let E : (Row m × Pattern m n) ≃ Pattern m (n+1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun d => (d 0, Fin.tail d)
      left_inv := by rintro ⟨b,d⟩; simp
      right_inv := by intro d; exact Fin.cons_self_tail d }
  unfold rowSum
  rw [← E.sum_comp (chain a), Fintype.sum_prod_type]
  simp only [E, Equiv.coe_fn_mk, chainCons, Finset.mul_sum]

private theorem rowBase (m : ℕ) (a : Row m) : rowSum m 0 (some a) = top m a := by
  simp [rowSum, chain, afterRow, top]

private theorem rowPower (m n : ℕ) :
    (fun a : Row m => rowSum m n (some a)) = (matrix m)^n *ᵥ top m := by
  induction n with
  | zero => simpa using funext (rowBase m)
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    funext a
    rw [rowStep]
    rfl

private theorem transfer (m n : ℕ) :
    Fintype.card (Tiling m (n+1)) = (bottom m) ⬝ᵥ ((matrix m)^n *ᵥ top m) := by
  rw [tilingCount, ← rowPower]
  change (∑ d : Pattern m (n+1), _) =
    ∑ b : Row m, interface none (some b) * rowSum m n (some b)
  rw [← rowStep m n none]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.prod_prod_type]
  unfold chain
  apply Finset.prod_congr rfl
  intro j _
  have hb : (if j = 0 then none else beforeRow d j) = beforeRow d j := by
    split
    · subst j
      simp [beforeRow]
    · rfl
  rw [hb]
  rfl

private theorem iterApply (m n k : ℕ) :
    (matrix m)^(n+k) *ᵥ top m = (matrix m)^n *ᵥ ((matrix m)^k *ᵥ top m) := by
  rw [pow_add, Matrix.mulVec_mulVec]

-- Small-width certificates operate on row vectors, without enumerating tilings.
private theorem widthOne :
    matrix 1 *ᵥ top 1 = (3 : ℕ) • top 1 := by
  decide +kernel

private theorem widthTwo :
    ((matrix 2)^3 *ᵥ top 2) + (40 : ℕ) • top 2 =
      (9 : ℕ) • ((matrix 2)^2 *ᵥ top 2) + (28 : ℕ) • (matrix 2 *ᵥ top 2) := by
  decide +kernel

private theorem strip (n : ℕ) : Fintype.card (Tiling 1 (n+1)) = 2 * 3^n := by
  rw [transfer]
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [iterApply, pow_one, widthOne, Matrix.mulVec_smul, dotProduct_smul,
      ih, pow_succ, nsmul_eq_mul]
    ring

private theorem initialWidthTwo :
    Fintype.card (Tiling 2 1) = 6 ∧ Fintype.card (Tiling 2 2) = 69 ∧
      Fintype.card (Tiling 2 3) = 764 := by
  rw [transfer 2 0, transfer 2 1, transfer 2 2]
  decide +kernel

private theorem recWidthTwo (n : ℕ) :
    Fintype.card (Tiling 2 (n+4)) + 40*Fintype.card (Tiling 2 (n+1)) =
      9*Fintype.card (Tiling 2 (n+3)) + 28*Fintype.card (Tiling 2 (n+2)) := by
  let M := matrix 2
  let v := top 2
  let eval : (Row 2 → ℕ) →+ ℕ :=
    { toFun := fun x => bottom 2 ⬝ᵥ (M^n *ᵥ x)
      map_zero' := by simp
      map_add' := fun a b => by simp only [Matrix.mulVec_add, dotProduct_add] }
  have hp (k : ℕ) : eval (M^k *ᵥ v) = Fintype.card (Tiling 2 ((n+k)+1)) := by
    rw [transfer 2 (n+k), iterApply]
    rfl
  have h := congrArg eval widthTwo
  change eval ((M^3 *ᵥ v) + (40 : ℕ) • v) =
    eval ((9 : ℕ) • (M^2 *ᵥ v) + (28 : ℕ) • (M *ᵥ v)) at h
  simp only [map_add, map_nsmul] at h
  simp only [nsmul_eq_mul] at h
  have h0 : eval v = Fintype.card (Tiling 2 (n+1)) := by
    simpa only [pow_zero, Matrix.one_mulVec, Nat.add_zero] using hp 0
  have h1 : eval (M *ᵥ v) = Fintype.card (Tiling 2 (n+2)) := by
    simpa only [pow_one] using hp 1
  rw [hp 3, h0, hp 2, h1] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_446645.main :=
  ⟨transfer, weightProduct, zeroWeight, strip, initialWidthTwo, recWidthTwo, rigidity⟩
