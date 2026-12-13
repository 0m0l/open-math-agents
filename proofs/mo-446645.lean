import OMAStatements.S_mo_446645
import Mathlib

namespace E7
open OMA.S_mo_446645 OMA.S_mo_446645.TriangleGrid OMA.S_mo_446645.TriangleTransfer
open OMA.S_mo_446645.TriangleWeighted Finset
open scoped Matrix

lemma card_legal : ∀ q : Mask, Fintype.card {e : Mask // legal q e = true} = factor q := by
  decide +kernel

lemma card_tiling (m n : ℕ) : Fintype.card (Tiling m n) =
    ∑ d : Pattern m n, ∏ j : Fin (n+1), interface (beforeRow d j) (afterRow d j) := by
  have h0 : Fintype.card (Tiling m n) = Fintype.card (Σ d : Pattern m n,
      {e : Vertex m n → Mask // ∀ v, legal (boardMask d v) (e v) = true}) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h0, Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [show Fintype.card {e : Vertex m n → Mask // ∀ v, legal (boardMask d v) (e v) = true} =
      Fintype.card (∀ v, {e : Mask // legal (boardMask d v) e = true}) from
      Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ => Mask)
        (p := fun v e => legal (boardMask d v) e = true)), Fintype.card_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold interface
  refine Finset.prod_congr rfl (fun x _ => ?_)
  exact card_legal _

def chain (m : ℕ) : (n : ℕ) → Row m → (Fin n → Row m) → ℕ
  | 0, r, _ => top m r
  | n+1, r, d => matrix m r (d 0) * chain m n (d 0) (Fin.tail d)

lemma sum_cons {β : Type*} [Fintype β] {n : ℕ} (F : (Fin (n+1) → β) → ℕ) :
    ∑ d, F d = ∑ s : β, ∑ d' : Fin n → β, F (Fin.cons s d') := by
  rw [← (Fin.consEquiv (fun _ => β)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma chain_sum (m : ℕ) : ∀ (n : ℕ) (r : Row m),
    ∑ d : Fin n → Row m, chain m n r d = ((matrix m)^n *ᵥ top m) r
  | 0, r => by simp [chain]
  | n+1, r => by
    rw [sum_cons, pow_succ', ← Matrix.mulVec_mulVec]
    simp only [chain, Fin.cons_zero, Fin.tail_cons]
    simp only [Matrix.mulVec, dotProduct, ← Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [chain_sum m n s]; rfl

def nxt {m n : ℕ} (d : Fin (n+1) → Row m) (j : Fin (n+1)) : Option (Row m) :=
  if h : j.val + 1 < n + 1 then some (d ⟨j.val+1, h⟩) else none

lemma prodB (m : ℕ) : ∀ (n : ℕ) (d : Fin (n+1) → Row m),
    ∏ j : Fin (n+1), interface (some (d j)) (nxt d j) = chain m n (d 0) (Fin.tail d)
  | 0, d => by simp [nxt, chain, top]
  | n+1, d => by
    rw [Fin.prod_univ_succ]
    have : ∀ j : Fin (n+1), interface (some (d j.succ)) (nxt d j.succ) =
        interface (some (Fin.tail d j)) (nxt (Fin.tail d) j) := by
      intro j
      simp only [nxt, Fin.tail, Fin.val_succ]
      by_cases h : j.val + 1 < n + 1
      · rw [dif_pos (by omega), dif_pos h]; rfl
      · rw [dif_neg (by omega), dif_neg h]
    simp only [this, prodB m n (Fin.tail d)]
    simp only [chain, nxt, matrix, Fin.tail]
    rw [dif_pos (by simp)]
    rfl

lemma prodA (m n : ℕ) (d : Pattern m (n+1)) :
    ∏ j : Fin (n+2), interface (beforeRow d j) (afterRow d j) =
      bottom m (d 0) * chain m n (d 0) (Fin.tail d) := by
  rw [Fin.prod_univ_succ, ← prodB]
  congr 1

theorem part1 (m n : ℕ) : Fintype.card (Tiling m (n+1)) =
      (bottom m) ⬝ᵥ ((matrix m)^n *ᵥ top m) := by
  rw [card_tiling]
  simp only [prodA]
  rw [sum_cons]
  simp only [Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, chain_sum]
  rfl

theorem part2 (m n t : ℕ) (d : Pattern m n) :
    (∑ e ∈ Fintype.piFinset (fun v : Vertex m n => univ.filter (fun e => legal (boardMask d v) e)),
        t^(∑ v, joins (e v))) = ∏ v, factorAt t (boardMask d v) := by
  have hm : ∀ q : Mask, ∑ e ∈ (univ.filter (fun e => legal q e = true)), t ^ joins e = factorAt t q := by
    intro q
    rw [Finset.sum_filter]
    obtain ⟨a, b, c, d⟩ := q
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [Fintype.sum_prod_type, legal, joins, factorAt] <;> ring
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_univ_sum (fun v => univ.filter (fun e => legal (boardMask d v) e = true))
    (fun _ e => t ^ joins e)]
  exact Finset.prod_congr rfl (fun v _ => hm _)

theorem part3 (m n : ℕ) : partitionSum m n 0 = 2^(m*n) := by
  simp [partitionSum, factorAt, ← pow_mul, mul_comm]

lemma m1_top : (matrix 1) *ᵥ top 1 = 3 • top 1 := by
  funext r; revert r; decide +kernel

lemma m1_pow (n : ℕ) : (matrix 1)^n *ᵥ top 1 = 3^n • top 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, m1_top, smul_smul, pow_succ]

lemma b1t1 : bottom 1 ⬝ᵥ top 1 = 2 := by decide +kernel

theorem part4 (n : ℕ) : Fintype.card (Tiling 1 (n+1)) = 2*3^n := by
  rw [part1, m1_pow, dotProduct_smul, b1t1, smul_eq_mul, mul_comm]

lemma v0 : bottom 2 ⬝ᵥ top 2 = 6 := by decide +kernel
lemma v1 : bottom 2 ⬝ᵥ (matrix 2 *ᵥ top 2) = 69 := by decide +kernel
lemma v2 : bottom 2 ⬝ᵥ (matrix 2 *ᵥ (matrix 2 *ᵥ top 2)) = 764 := by decide +kernel

theorem part5 : Fintype.card (Tiling 2 1)=6 ∧ Fintype.card (Tiling 2 2)=69 ∧
    Fintype.card (Tiling 2 3)=764 := by
  refine ⟨?_, ?_, ?_⟩
  · have := part1 2 0; simp only [pow_zero, Matrix.one_mulVec] at this; rw [this, v0]
  · have := part1 2 1; simp only [pow_one] at this; rw [this, v1]
  · have := part1 2 2
    rw [pow_two, ← Matrix.mulVec_mulVec] at this; rw [this, v2]

def wv (n : ℕ) : Row 2 → ℕ := bottom 2 ᵥ* (matrix 2)^n

lemma wv_succ (n : ℕ) : wv (n+1) = wv n ᵥ* matrix 2 := by
  simp only [wv, pow_succ, Matrix.vecMul_vecMul]

lemma wbase : wv 3 + 40 • wv 0 = 9 • wv 2 + 28 • wv 1 := by
  funext r; revert r; decide +kernel

lemma wrec (n : ℕ) : wv (n+3) + 40 • wv n = 9 • wv (n+2) + 28 • wv (n+1) := by
  induction n with
  | zero => exact wbase
  | succ n ih =>
    have e := congrArg (fun v => v ᵥ* matrix 2) ih
    simp only [Matrix.add_vecMul, Matrix.smul_vecMul, ← wv_succ] at e
    exact e

lemma card2 (n : ℕ) : Fintype.card (Tiling 2 (n+1)) = wv n ⬝ᵥ top 2 := by
  rw [part1, Matrix.dotProduct_mulVec]; rfl

theorem part6 (n : ℕ) : Fintype.card (Tiling 2 (n+4))+40*Fintype.card (Tiling 2 (n+1)) =
      9*Fintype.card (Tiling 2 (n+3))+28*Fintype.card (Tiling 2 (n+2)) := by
  have e := congrArg (fun v => v ⬝ᵥ top 2) (wrec n)
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at e
  rw [card2 (n+3), card2 n, card2 (n+2), card2 (n+1)]
  exact e

/-! ## Part 7 -/
section P7
open OMA.S_mo_446645.TriangleRigidity

noncomputable def wt (f : ℝ →ₗ[ℚ] ℚ) (e : Edge) : ℚ :=
  (f (atPoint e.line e.first).1 + f (atPoint e.line e.last).1) *
    (f (atPoint e.line e.last).2 - f (atPoint e.line e.first).2)

lemma wt_split (f : ℝ →ₗ[ℚ] ℚ) (l : Line) (a b c : ℝ) :
    wt f ⟨l, a, b⟩ + wt f ⟨l, b, c⟩ = wt f ⟨l, a, c⟩ := by
  obtain ⟨d, k⟩ := l
  cases d <;> simp only [wt, atPoint, map_sub, map_neg] <;> ring

lemma wt_sub (f : ℝ →ₗ[ℚ] ℚ) {e : Edge} {S : Multiset Edge} (h : Subdivides e S) :
    (S.map (wt f)).sum = wt f e := by
  induction h with
  | keep e => simp
  | split l a b c _ _ ih1 ih2 => rw [Multiset.map_add, Multiset.sum_add, ih1, ih2, wt_split]

lemma wt_rev (f : ℝ →ₗ[ℚ] ℚ) (e : Edge) : wt f e.reverse = - wt f e := by
  simp only [wt, Edge.reverse]; ring

lemma wt_horiz (f : ℝ →ₗ[ℚ] ℚ) (p : Point) (L : ℝ) : wt f (edgeAt p .horiz L) = 0 := by
  simp [wt, edgeAt, through, param, atPoint]
lemma wt_vert (f : ℝ →ₗ[ℚ] ℚ) (p : Point) (L : ℝ) :
    wt f (edgeAt p .vert L) = 2 * f p.1 * f L := by
  simp only [wt, edgeAt, through, param, atPoint, map_add, map_sub, map_neg, ↓reduceIte, reduceCtorEq]; ring
lemma wt_rising (f : ℝ →ₗ[ℚ] ℚ) (p : Point) (L : ℝ) :
    wt f (edgeAt p .rising L) = (2 * f p.1 + f L) * f L := by
  simp only [wt, edgeAt, through, param, atPoint, map_add, map_sub, map_neg, ↓reduceIte, reduceCtorEq]; ring
lemma wt_falling (f : ℝ →ₗ[ℚ] ℚ) (p : Point) (L : ℝ) :
    wt f (edgeAt p .falling L) = -((2 * f p.1 + f L) * f L) := by
  simp only [wt, edgeAt, through, param, atPoint, map_add, map_sub, map_neg, ↓reduceIte, reduceCtorEq]; ring

lemma fin_horiz (p : Point) (L : ℝ) : (edgeAt p .horiz L).finish = (p.1 + L, p.2) := by
  ext <;> simp [Edge.finish, edgeAt, through, param, atPoint]
lemma fin_vert (p : Point) (L : ℝ) : (edgeAt p .vert L).finish = (p.1, p.2 + L) := by
  ext <;> simp [Edge.finish, edgeAt, through, param, atPoint]
lemma fin_rising (p : Point) (L : ℝ) : (edgeAt p .rising L).finish = (p.1 + L, p.2 + L) := by
  ext <;> simp [Edge.finish, edgeAt, through, param, atPoint]; ring
lemma fin_falling (p : Point) (L : ℝ) : (edgeAt p .falling L).finish = (p.1 + L, p.2 - L) := by
  ext <;> simp [Edge.finish, edgeAt, through, param, atPoint]; ring

lemma tile_wt (f : ℝ →ₗ[ℚ] ℚ) (h1 : f 1 = 0) (t : Tile) :
    ∑ j, wt f (t.side j) = if t.kind.tilted then 2 * f (Real.sqrt 2 / 2) ^ 2 else 0 := by
  have h2 : ∀ x, f (2 * x) = 2 * f x := fun x => by rw [two_mul, map_add, two_mul]
  obtain ⟨p, k⟩ := t
  cases k <;>
  simp [Fin.sum_univ_three, Tile.side, Tile.advance, Kind.code, Kind.scale, Kind.tilted,
    wt_horiz, wt_vert, wt_rising, wt_falling, fin_horiz, fin_vert, fin_rising, fin_falling,
    h1, h2, map_add, map_sub, map_neg] <;> ring

lemma exists_f : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 0 ∧ f (Real.sqrt 2 / 2) ≠ 0 := by
  let S : Submodule ℚ ℝ := Submodule.span ℚ {1}
  have hs : Real.sqrt 2 / 2 ∉ S := by
    intro h
    rw [Submodule.mem_span_singleton] at h
    obtain ⟨q, hq⟩ := h
    have hirr : Irrational (Real.sqrt 2 / 2) := by
      have := irrational_sqrt_two.div_natCast (m := 2) (by norm_num)
      simpa using this
    apply hirr
    exact ⟨q, by rw [← hq]; simp⟩
  have hne : S.mkQ (Real.sqrt 2 / 2) ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (ℝ ⧸ S), φ (S.mkQ (Real.sqrt 2 / 2)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp hcon)
  refine ⟨φ ∘ₗ S.mkQ, ?_, hφ⟩
  have : (1:ℝ) ∈ S := Submodule.subset_span rfl
  simp [(Submodule.Quotient.mk_eq_zero S).mpr this]

theorem part7 : ∀ (I : Type) [Fintype I] (t : I → Tile) (m n : ℕ)
      (pieces : I → Fin 3 → Multiset Edge) (boundary : Fin 4 → Multiset Edge),
      (∀ i j, Subdivides ((t i).side j) (pieces i j)) →
      (∀ j, Subdivides (rectEdge m n j) (boundary j)) →
      (∃ inside : Multiset Edge, (∑ i, ∑ j, pieces i j) =
        (∑ j, boundary j) + inside + inside.map Edge.reverse) →
      ∀ i, (t i).kind.tilted=false := by
  intro I _ t m n pieces boundary hp hb ⟨inside, hin⟩
  obtain ⟨f, hf1, hfs⟩ := exists_f
  let W : Multiset Edge →+ ℚ :=
    (Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom (wt f))
  have hW : ∀ S, W S = (S.map (wt f)).sum := fun S => rfl
  have key := congrArg W hin
  simp only [map_add, map_sum] at key
  have hins : W inside + W (inside.map Edge.reverse) = 0 := by
    simp only [hW, Multiset.map_map, Function.comp_def, wt_rev, Multiset.sum_map_neg]; ring
  have hnat : ∀ k : ℕ, f (k : ℝ) = 0 := by
    intro k
    have : (k : ℝ) = k • (1 : ℝ) := by simp
    rw [this, map_nsmul, hf1, smul_zero]
  have hrect : ∑ j, W (boundary j) = 0 := by
    simp only [hW, fun j => wt_sub f (hb j)]
    simp [Fin.sum_univ_four, rectEdge, rectCode, wt_horiz, wt_vert, hnat]
  have hlhs : ∀ i, ∑ j, W (pieces i j) =
      if (t i).kind.tilted then 2 * f (Real.sqrt 2 / 2) ^ 2 else 0 := by
    intro i
    simp only [hW, fun j => wt_sub f (hp i j)]
    exact tile_wt f hf1 (t i)
  rw [add_assoc, hins, hrect, add_zero] at key
  simp only [hlhs] at key
  have hpos : (0:ℚ) < 2 * f (Real.sqrt 2 / 2) ^ 2 := by positivity
  intro i
  by_contra hti
  have hti' : (t i).kind.tilted = true := by simpa using hti
  have hle : (if (t i).kind.tilted then 2 * f (Real.sqrt 2 / 2) ^ 2 else (0:ℚ)) ≤
      ∑ i, (if (t i).kind.tilted then 2 * f (Real.sqrt 2 / 2) ^ 2 else (0:ℚ)) :=
    Finset.single_le_sum (f := fun i => if (t i).kind.tilted then 2 * f (Real.sqrt 2 / 2) ^ 2
      else (0:ℚ)) (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  rw [key, if_pos hti'] at hle
  linarith

end P7

end E7

open OMA.S_mo_446645.TriangleGrid in
theorem OMA.solution : type_of% @OMA.S_mo_446645.main :=
  ⟨E7.part1, E7.part2, E7.part3, E7.part4, E7.part5, E7.part6, E7.part7⟩
