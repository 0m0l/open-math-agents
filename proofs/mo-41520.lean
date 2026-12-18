import OMAStatements.S_mo_41520
import Mathlib

open OMA.S_mo_41520

private lemma recover {f g : ℝ → ℝ} {x d : ℝ} (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g d x) (hd : d ≠ 0) : f x = (deriv (f * g) x - g x * deriv f x) / d := by
  rw [(hf.hasDerivAt.mul hg).deriv, eq_div_iff hd]; ring

private lemma gadgetNe {x : ℝ} (hx : x ≠ 0) : Real.exp x - Real.exp (-x) ≠ 0 := by
  intro h; apply hx; have := Real.exp_injective (sub_eq_zero.mp h); linarith

private lemma ps {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (J h : ℝ) : partition E J h = ∑ s : V → Bool, Real.exp (J * energy E s + h * magnetization s) := by
  unfold partition
  congr 2
  congr 1
  grind

private lemma isoVal (J h : ℝ) : partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  classical
  let e : Bool ≃ (Unit → Bool) := { toFun := fun b _ => b, invFun := fun f => f (), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [ps, ← e.sum_comp]
  simp [e, energy, magnetization, spin, add_comm, Fintype.sum_bool]

private lemma edgeVal (J : ℝ) : partition ({(false,true)} : Finset (Bool × Bool)) J 0 = 2 * Real.exp J + 2 * Real.exp (-J) := by
  classical
  let e : Bool × Bool ≃ (Bool → Bool) := { toFun := fun p b => if b then p.2 else p.1, invFun := fun f => (f false, f true), left_inv := fun _ => rfl, right_inv := fun f => by funext b; cases b <;> rfl }
  rw [ps, ← e.sum_comp, Fintype.sum_prod_type]
  simp [e, energy, spin, Fintype.sum_bool]; ring

private lemma gadgetDer (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp t + Real.exp (-t)) (Real.exp x - Real.exp (-x)) x := by
  have hn : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x := (Real.hasDerivAt_exp (-x)).comp x hn
  rw [show Real.exp x - Real.exp (-x) = Real.exp x + Real.exp (-x) * (-1) by ring]
  exact (Real.hasDerivAt_exp x).add he

private lemma factor {V W : Type} [Fintype V] [Fintype W] (E : Finset (V × V)) (F : Finset (W × W)) (J h : ℝ) : partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  let e : ((V ⊕ W) → Bool) ≃ ((V → Bool) × (W → Bool)) :=
    { toFun := fun s => (fun v => s (.inl v), fun w => s (.inr w))
      invFun := fun p => Sum.elim p.1 p.2
      left_inv := fun s => by funext i; cases i <;> rfl
      right_inv := fun p => rfl }
  simp only [ps, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type (fun p : (V → Bool) × (W → Bool) => Real.exp (J * energy E p.1 + h * magnetization p.1) * Real.exp (J * energy F p.2 + h * magnetization p.2))]
  refine Fintype.sum_equiv (M := ℝ) e _ _ ?_
  intro s
  change Real.exp (J * energy (disjoint E F) s + h * magnetization s) = Real.exp (J * energy E (fun v => s (.inl v)) + h * magnetization (fun v : V => s (.inl v))) * Real.exp (J * energy F (fun w => s (.inr w)) + h * magnetization (fun w : W => s (.inr w)))
  rw [← Real.exp_add]
  congr 1
  unfold energy disjoint magnetization
  rw [Finset.sum_union, Fintype.sum_sum_type]
  · simp [Finset.sum_map, Function.Embedding.prodMap]
    ring
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hb
    cases hy

theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  classical
  intro V _ E
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have he : partition (isolated E) J = partition E J * (fun x => Real.exp x + Real.exp (-x)) := by
      funext x; simp [isolated, factor, isoVal]
    rw [he]
    apply recover _ (gadgetDer h) (gadgetNe hh)
    unfold partition; fun_prop
  · intro J hJ
    let g := fun x : ℝ => 2 * Real.exp x + 2 * Real.exp (-x)
    have he : (fun x => partition (oneEdge E) x 0) = (fun x => partition E x 0) * g := by
      funext x; simp [oneEdge, factor, edgeVal, g]
    rw [he]
    have hg : HasDerivAt g (2 * Real.exp J - 2 * Real.exp (-J)) J := by
      simpa [g, mul_add, mul_sub] using (gadgetDer J).const_mul 2
    apply recover _ hg (by have := gadgetNe hJ; intro h; apply this; linarith)
    unfold partition; fun_prop
  · simp [partition]
