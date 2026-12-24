import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-
psi^3 on S^(2N) is multiplication by 3^N: reduction to Clifford bundles.

1. By H1 every bundle e on S^(2N) has a stable complement b + t, where b is the positive eigenbundle of
   a linear Clifford map.
2. The eigenbundles of the third tensor power satisfy A x (e + f) = A x e + A x f + C, and the mixed part C
   does not depend on the cube root of unity x. So psi^3 = A 1 - A w is additive.
3. H2 gives the relation for b. The bundle e + b + t is trivial, so the relation for e follows in the
   monoid of isomorphism classes. The ranks fix the trivial summands.

Remaining hypotheses:
* H1: Bott generation of K(S^(2N)) by Clifford bundles.
* H2: psi^3 on Clifford bundles.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1

open scoped BigOperators ContinuousMap Kronecker
open Matrix OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1

section
section mon
variable {X : Type} [TopologicalSpace X] {α β γ α' β' : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype α'] [DecidableEq α']
  [Fintype β'] [DecidableEq β']

lemma jsymm {e : X → Matrix α α ℂ} {f : X → Matrix β β ℂ} (h : (∃ (u : X → Matrix α β ℂ) (v : X → Matrix β α ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) : (∃ (u : X → Matrix β α ℂ) (v : X → Matrix α β ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ ∀ c, v c * u c = e c) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  exact ⟨v, u, hv, hu, h2, h1⟩

lemma jtrans {e : X → Matrix α α ℂ} {f : X → Matrix β β ℂ} {g : X → Matrix γ γ ℂ}
    (he : (∀ c, e c * e c = e c)) (hg : (∀ c, g c * g c = g c)) (h : (∃ (u : X → Matrix α β ℂ) (v : X → Matrix β α ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) (h' : (∃ (u : X → Matrix β γ ℂ) (v : X → Matrix γ β ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ ∀ c, v c * u c = g c)) : (∃ (u : X → Matrix α γ ℂ) (v : X → Matrix γ α ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = g c) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  obtain ⟨u', v', hu', hv', h1', h2'⟩ := h'
  refine ⟨fun a => u a * u' a, fun a => v' a * v a, hu.matrix_mul hu', hv'.matrix_mul hv,
    fun a => ?_, fun a => ?_⟩
  · calc _ = u a * (u' a * v' a) * v a := by simp only [Matrix.mul_assoc]
      _ = (u a * v a) * (u a * v a) := by rw [h1', ← h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, he]
  · calc _ = v' a * (v a * u a) * u' a := by simp only [Matrix.mul_assoc]
      _ = (v' a * u' a) * (v' a * u' a) := by rw [h2, ← h1']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2', hg]

lemma jsum {e : X → Matrix α α ℂ} {f : X → Matrix β β ℂ} {e' : X → Matrix α' α' ℂ}
    {f' : X → Matrix β' β' ℂ} (h : (∃ (u : X → Matrix α β ℂ) (v : X → Matrix β α ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) (h' : (∃ (u : X → Matrix α' β' ℂ) (v : X → Matrix β' α' ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e' c) ∧ ∀ c, v c * u c = f' c)) :
    (∃ (u : X → Matrix (α ⊕ α') (β ⊕ β') ℂ) (v : X → Matrix (β ⊕ β') (α ⊕ α') ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (e c) 0 0 (e' c))) ∧ ∀ c, v c * u c = (fromBlocks (f c) 0 0 (f' c))) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  obtain ⟨u', v', hu', hv', h1', h2'⟩ := h'
  refine ⟨fun a => fromBlocks (u a) 0 0 (u' a), fun a => fromBlocks (v a) 0 0 (v' a),
    hu.matrix_fromBlocks continuous_const continuous_const hu',
    hv.matrix_fromBlocks continuous_const continuous_const hv', fun a => ?_, fun a => ?_⟩
  · simp [fromBlocks_multiply, h1, h1']
  · simp [fromBlocks_multiply, h2, h2']

lemma jperm {e : X → Matrix α α ℂ} {f : X → Matrix β β ℂ} (hc : Continuous e) (he : (∀ c, e c * e c = e c))
    (σ : β ≃ α) (h : ∀ c, f c = (e c).submatrix σ σ) : (∃ (u : X → Matrix α β ℂ) (v : X → Matrix β α ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c) := by
  refine ⟨fun a => (e a).submatrix id σ, fun a => (e a).submatrix σ id, hc.matrix_submatrix _ _,
    hc.matrix_submatrix _ _, fun a => ?_, fun a => ?_⟩
  · beta_reduce
    rw [submatrix_mul_equiv, he, submatrix_id_id]
  · beta_reduce
    rw [h, ← submatrix_mul _ _ _ _ _ Function.bijective_id, he]

lemma jid {e : X → Matrix α α ℂ} {f : X → Matrix β β ℂ} (he : (∀ c, e c * e c = e c)) (hf : (∀ c, f c * f c = f c)) (c : X) :
    fromBlocks (e c) 0 0 (f c) * fromBlocks (e c) 0 0 (f c) = fromBlocks (e c) 0 0 (f c) :=
  blk_idem (he c) (hf c)

lemma jcont {e : X → Matrix α α ℂ} {f : X → Matrix β β ℂ} (he : Continuous e) (hf : Continuous f) :
    Continuous (fun c => fromBlocks (e c) 0 0 (f c)) :=
  he.matrix_fromBlocks continuous_const continuous_const hf

end mon

/-- The commutative monoid of isomorphism classes of vector bundles on a space. -/
lemma mon (X : Type) [TopologicalSpace X] : ∃ (M : Type) (_ : AddCommMonoid M)
    (cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℂ) → M),
    (∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℂ)
      (f : X → Matrix μ μ ℂ), Continuous e → (∀ c, e c * e c = e c) → Continuous f → (∀ c, f c * f c = f c) →
      (cl κ e = cl μ f ↔ (∃ (u : X → Matrix κ μ ℂ) (v : X → Matrix μ κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c))) ∧
    (∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℂ)
      (f : X → Matrix μ μ ℂ), Continuous e → (∀ c, e c * e c = e c) → Continuous f → (∀ c, f c * f c = f c) →
      cl (κ ⊕ μ) (fun c => fromBlocks (e c) 0 0 (f c)) = cl κ e + cl μ f) := by
  classical
  let B : Type := Σ n : ℕ, {e : X → Matrix (Fin n) (Fin n) ℂ // Continuous e ∧ (∀ c, e c * e c = e c)}
  let R : Setoid B :=
    { r := fun x y => (∃ (u : X → Matrix (Fin x.1) (Fin y.1) ℂ) (v : X → Matrix (Fin y.1) (Fin x.1) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = x.2.1 c) ∧ ∀ c, v c * u c = y.2.1 c)
      iseqv := ⟨fun x => jperm x.2.2.1 x.2.2.2 (Equiv.refl _) fun _ => rfl, fun h => jsymm h,
        fun {x y z} h h' => jtrans x.2.2.2 z.2.2.2 h h'⟩ }
  let mk : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : X → Matrix κ κ ℂ), Continuous e → (∀ c, e c * e c = e c) → B :=
    fun κ _ _ e hc hi => ⟨Fintype.card κ, fun a => (e a).submatrix (Fintype.equivFin κ).symm
      (Fintype.equivFin κ).symm, hc.matrix_submatrix _ _, fun a => by
        beta_reduce; rw [submatrix_mul_equiv, hi]⟩
  have hmk : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : X → Matrix κ κ ℂ) (hc : Continuous e)
      (hi : (∀ c, e c * e c = e c)), (∃ (u : X → Matrix κ (Fin (mk κ e hc hi).1) ℂ) (v : X → Matrix (Fin (mk κ e hc hi).1) κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = (mk κ e hc hi).2.1 c) := fun κ _ _ e hc hi =>
    jperm hc hi (Fintype.equivFin κ).symm fun _ => rfl
  let ad : B → B → B := fun x y => mk (Fin x.1 ⊕ Fin y.1) (fun c => fromBlocks (x.2.1 c) 0 0 (y.2.1 c))
    (jcont x.2.2.1 y.2.2.1) (jid x.2.2.2 y.2.2.2)
  have key : ∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      (e : X → Matrix κ κ ℂ) (f : X → Matrix μ μ ℂ) (h1 : Continuous e) (h2 : (∀ c, e c * e c = e c))
      (h3 : Continuous f) (h4 : (∀ c, f c * f c = f c)), (∃ (u : X → Matrix κ μ ℂ) (v : X → Matrix μ κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c) → R.r (mk κ e h1 h2) (mk μ f h3 h4) := by
    intro κ μ _ _ _ _ e f h1 h2 h3 h4 h
    exact jtrans (mk κ e h1 h2).2.2.2 (mk μ f h3 h4).2.2.2 (jsymm (hmk κ e h1 h2))
      (jtrans h2 (mk μ f h3 h4).2.2.2 h (hmk μ f h3 h4))
  have kad : ∀ x x' y y' : B, (∃ (u : X → Matrix (Fin x.1 ⊕ Fin y.1) (Fin x'.1 ⊕ Fin y'.1) ℂ) (v : X → Matrix (Fin x'.1 ⊕ Fin y'.1) (Fin x.1 ⊕ Fin y.1) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (x.2.1 c) 0 0 (y.2.1 c))) ∧ ∀ c, v c * u c = (fromBlocks (x'.2.1 c) 0 0 (y'.2.1 c))) →
      R.r (ad x y) (ad x' y') := fun x x' y y' h =>
    key _ _ _ _ (jcont x.2.2.1 y.2.2.1) (jid x.2.2.2 y.2.2.2) (jcont x'.2.2.1 y'.2.2.1)
      (jid x'.2.2.2 y'.2.2.2) h
  let z : B := mk (Fin 0) (fun _ => 1) continuous_const (fun _ => one_mul 1)
  let M := Quotient R
  let Ad : M → M → M := Quotient.map₂ ad fun x x' hx y y' hy =>
    kad _ _ _ _ (jsum hx hy)
  have hr : ∀ x : B, R.r x x := R.refl
  have jr : ∀ x : B, (∃ (u : X → Matrix (Fin x.1) (Fin x.1) ℂ) (v : X → Matrix (Fin x.1) (Fin x.1) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = x.2.1 c) ∧ ∀ c, v c * u c = x.2.1 c) := R.refl
  have a1 : ∀ x y w : M, Ad (Ad x y) w = Ad x (Ad y w) := by
    intro x y w
    induction x using Quotient.inductionOn with | _ x => ?_
    induction y using Quotient.inductionOn with | _ y => ?_
    induction w using Quotient.inductionOn with | _ w => ?_
    refine Quotient.sound (kad _ _ _ _ ?_)
    have i1 := jsum (jsymm (hmk _ _ (jcont x.2.2.1 y.2.2.1) (jid x.2.2.2 y.2.2.2))) (jr w)
    have i2 := jsum (jr x) (hmk _ _ (jcont y.2.2.1 w.2.2.1) (jid y.2.2.2 w.2.2.2))
    refine jtrans (jid (ad x y).2.2.2 w.2.2.2) (jid x.2.2.2 (ad y w).2.2.2) i1 ?_
    refine jtrans (jid (jid x.2.2.2 y.2.2.2) w.2.2.2) (jid x.2.2.2 (ad y w).2.2.2) ?_ i2
    refine jperm (jcont (jcont x.2.2.1 y.2.2.1) w.2.2.1) (jid (jid x.2.2.2 y.2.2.2) w.2.2.2)
      (Equiv.sumAssoc _ _ _).symm fun c => ?_
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> rfl
  have a2 : ∀ x y : M, Ad x y = Ad y x := by
    intro x y
    induction x using Quotient.inductionOn with | _ x => ?_
    induction y using Quotient.inductionOn with | _ y => ?_
    refine Quotient.sound (kad _ _ _ _ ?_)
    refine jperm (jcont x.2.2.1 y.2.2.1) (jid x.2.2.2 y.2.2.2) (Equiv.sumComm _ _) fun c => ?_
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have a3 : ∀ x : M, Ad (Quotient.mk R z) x = x := by
    intro x
    induction x using Quotient.inductionOn with | _ x => ?_
    refine Quotient.sound ?_
    refine jtrans (ad z x).2.2.2 x.2.2.2 (jsymm (hmk _ _ (jcont z.2.2.1 x.2.2.1) (jid z.2.2.2 x.2.2.2))) ?_
    have hz : IsEmpty (Fin z.1) := by
      change IsEmpty (Fin (Fintype.card (Fin 0)))
      rw [Fintype.card_fin]; infer_instance
    refine jperm (jcont z.2.2.1 x.2.2.1) (jid z.2.2.2 x.2.2.2) (Equiv.emptySum _ _).symm fun c => ?_
    ext i j
    rfl
  let I : AddCommMonoid M :=
    { add := Ad
      add_assoc := a1
      zero := Quotient.mk R z
      zero_add := a3
      add_zero := fun x => (a2 _ _).trans (a3 x)
      add_comm := a2
      nsmul := @nsmulRec M ⟨Quotient.mk R z⟩ ⟨Ad⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl }
  let cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℂ) → M := fun κ _ _ e =>
    if h : Continuous e ∧ (∀ c, e c * e c = e c) then Quotient.mk R (mk κ e h.1 h.2) else Quotient.mk R z
  have hcl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : X → Matrix κ κ ℂ) (h1 : Continuous e)
      (h2 : (∀ c, e c * e c = e c)), cl κ e = Quotient.mk R (mk κ e h1 h2) := fun κ _ _ e h1 h2 => dif_pos ⟨h1, h2⟩
  refine ⟨M, I, cl, ?_, ?_⟩
  · intro κ μ _ _ _ _ e f h1 h2 h3 h4
    rw [hcl κ e h1 h2, hcl μ f h3 h4]
    refine ⟨fun h => ?_, fun h => Quotient.sound (key _ _ _ _ h1 h2 h3 h4 h)⟩
    have h := Quotient.exact h
    exact jtrans h2 h4 (hmk κ e h1 h2) (jtrans (mk κ e h1 h2).2.2.2 h4 h (jsymm (hmk μ f h3 h4)))
  · intro κ μ _ _ _ _ e f h1 h2 h3 h4
    rw [hcl _ _ (jcont h1 h3) (jid h2 h4), hcl κ e h1 h2, hcl μ f h3 h4]
    exact Quotient.sound (key _ _ _ _ (jcont h1 h3) (jid h2 h4)
      (jcont (mk κ e h1 h2).2.2.1 (mk μ f h3 h4).2.2.1) (jid (mk κ e h1 h2).2.2.2 (mk μ f h3 h4).2.2.2)
      (jsum (hmk κ e h1 h2) (hmk μ f h3 h4)))

end

section
section add
variable {X : Type} [TopologicalSpace X] {κ μ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

lemma sum8 (F : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) → ℂ) (h : ∀ a b c, F (b, c, a) = F (a, b, c)) :
    ∑ r, F r = ((∑ i : κ × κ × κ, F (.inl i.1, .inl i.2.1, .inl i.2.2)) +
      ∑ i : μ × μ × μ, F (.inr i.1, .inr i.2.1, .inr i.2.2)) +
      ((∑ i : κ × κ × μ, 3 * F (.inl i.1, .inl i.2.1, .inr i.2.2)) +
      ∑ i : κ × μ × μ, 3 * F (.inl i.1, .inr i.2.1, .inr i.2.2)) := by
  have e1 : ∑ i : κ × μ × κ, F (.inl i.1, .inr i.2.1, .inl i.2.2) =
      ∑ i : κ × κ × μ, F (.inl i.1, .inl i.2.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.2, i.1, i.2.1), fun i => (i.2.1, i.2.2, i.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => h _ _ _
  have e2 : ∑ i : μ × κ × κ, F (.inr i.1, .inl i.2.1, .inl i.2.2) =
      ∑ i : κ × κ × μ, F (.inl i.1, .inl i.2.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.1, i.2.2, i.1), fun i => (i.2.2, i.1, i.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => (h _ _ _).symm
  have e3 : ∑ i : μ × κ × μ, F (.inr i.1, .inl i.2.1, .inr i.2.2) =
      ∑ i : κ × μ × μ, F (.inl i.1, .inr i.2.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.1, i.2.2, i.1), fun i => (i.2.2, i.1, i.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => (h _ _ _).symm
  have e4 : ∑ i : μ × μ × κ, F (.inr i.1, .inr i.2.1, .inl i.2.2) =
      ∑ i : κ × μ × μ, F (.inl i.1, .inr i.2.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.2, i.1, i.2.1), fun i => (i.2.1, i.2.2, i.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => h _ _ _
  simp only [← Finset.mul_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib] at *
  linear_combination e1 + e2 + e3 + e4

/-- The eigenbundles of the third tensor power of a direct sum. -/
lemma cub_add (x : ℂ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℂ) (f : X → Matrix μ μ ℂ)
    (hc : Continuous e) (hc' : Continuous f)
    (hi : ∀ c, (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℂ)) c * (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℂ)) c = (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℂ)) c) :
    (∃ (u : X → Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) ℂ) (v : X → Matrix (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℂ))) ∧ ∀ c, v c * u c = (fromBlocks (fromBlocks ((fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) c) 0 0 ((fun c => (Matrix.of fun p q : μ × μ × μ => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + x * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + x ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)) c)) 0 0 (fromBlocks (e c ⊗ₖ (e c ⊗ₖ f c)) 0 0 (e c ⊗ₖ (f c ⊗ₖ f c))))) := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r * r = 3 := ⟨((√3 : ℝ) : ℂ), by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num⟩
  let j : (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) → (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) :=
    Sum.elim (Sum.elim (fun i => (.inl i.1, .inl i.2.1, .inl i.2.2)) fun i => (.inr i.1, .inr i.2.1, .inr i.2.2))
      (Sum.elim (fun i => (.inl i.1, .inl i.2.1, .inr i.2.2)) fun i => (.inl i.1, .inr i.2.1, .inr i.2.2))
  let w : (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) → ℂ :=
    Sum.elim (fun _ => 1) fun _ => r
  have hg : Continuous (fun c => fromBlocks (e c) 0 0 (f c)) := hc.matrix_fromBlocks continuous_const continuous_const hc'
  let G : X → Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℂ := (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℂ))
  have hG : ∀ p q, Continuous fun c => G c p q := by
    intro p q
    have hh := fun i j => hg.matrix_elem i j
    exact (((((hh _ _).mul ((hh _ _).mul (hh _ _))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).div_const 3)
  refine ⟨fun c => Matrix.of fun p i => w i * G c p (j i), fun c => Matrix.of fun i p => w i * G c (j i) p,
    continuous_matrix fun p i => continuous_const.mul (hG _ _),
    continuous_matrix fun p i => continuous_const.mul (hG _ _), fun c => ?_, fun c => ?_⟩
  · refine Eq.trans ?_ (hi c)
    change _ = G c * G c
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_apply, sum8]
    · simp only [Fintype.sum_sum_type, of_apply, w, j, Sum.elim_inl, Sum.elim_inr]
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_) <;>
        refine Finset.sum_congr rfl fun i _ => ?_
      · ring
      · ring
      · rw [← hr]; ring
      · rw [← hr]; ring
    · intro a b d
      let g := fromBlocks (e c) 0 0 (f c)
      have k1 : G c p (b, d, a) = x ^ 2 * G c p (a, b, d) := by
        change (g p.1 b * (g p.2.1 d * g p.2.2 a) + x * (g p.1 d * (g p.2.1 a * g p.2.2 b)) + x ^ 2 * (g p.1 a * (g p.2.1 b * g p.2.2 d))) / 3 =
          x ^ 2 * ((g p.1 a * (g p.2.1 b * g p.2.2 d) + x * (g p.1 b * (g p.2.1 d * g p.2.2 a)) + x ^ 2 * (g p.1 d * (g p.2.1 a * g p.2.2 b))) / 3)
        linear_combination (-(g p.1 b * (g p.2.1 d * g p.2.2 a)) / 3 - x * (g p.1 d * (g p.2.1 a * g p.2.2 b)) / 3) * hx
      have k2 : G c (b, d, a) q = x * G c (a, b, d) q := by
        change (g b q.1 * (g d q.2.1 * g a q.2.2) + x * (g b q.2.1 * (g d q.2.2 * g a q.1)) + x ^ 2 * (g b q.2.2 * (g d q.1 * g a q.2.1))) / 3 =
          x * ((g a q.1 * (g b q.2.1 * g d q.2.2) + x * (g a q.2.1 * (g b q.2.2 * g d q.1)) + x ^ 2 * (g a q.2.2 * (g b q.1 * g d q.2.1))) / 3)
        linear_combination (-(g b q.1 * (g d q.2.1 * g a q.2.2)) / 3) * hx
      rw [k1, k2]
      linear_combination (G c p (a, b, d) * G c (a, b, d) q) * hx
  · have h1 : ∀ i i', ∑ p, w i * G c (j i) p * (w i' * G c p (j i')) = w i * w i' * G c (j i) (j i') := by
      intro i i'
      have h2 : ∑ p, G c (j i) p * G c p (j i') = G c (j i) (j i') := by
        have := congrFun (congrFun (hi c) (j i)) (j i')
        rw [Matrix.mul_apply] at this
        exact this
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    ext i i'
    rw [Matrix.mul_apply]
    refine (h1 i i').trans ?_
    rcases i with (i | i) | (i | i) <;> rcases i' with (i' | i') | (i' | i') <;>
      simp [G, w, j, kroneckerMap_apply]
    · linear_combination (e c i.1 i'.1 * (e c i.2.1 i'.2.1 * f c i.2.2 i'.2.2) / 3) * hr
    · linear_combination (e c i.1 i'.1 * (f c i.2.1 i'.2.1 * f c i.2.2 i'.2.2) / 3) * hr
end add

end

section
section cu
variable {X : Type} [TopologicalSpace X] {κ μ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

lemma cu_eq (x : ℂ) (e : X → Matrix κ κ ℂ) (c : X) : (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) c = ((e c) ⊗ₖ ((e c) ⊗ₖ (e c))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))) := by
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, mul_rot, mul_rot, Matrix.mul_one]
  ext p q
  change (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) +
      x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) +
      x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 =
    (1 / 3 : ℂ) * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) +
      x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) +
      x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1)))
  ring

lemma cu_id (x : ℂ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℂ) (he : (∀ c, e c * e c = e c)) : (∀ c, (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) c * (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) c = (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) c) := by
  intro c
  rw [cu_eq]
  exact cub_idem x hx (e c) (he c)

lemma cu_cont (x : ℂ) (e : X → Matrix κ κ ℂ) (he : Continuous e) : Continuous (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) := by
  have hh := fun i j => he.matrix_elem i j
  exact continuous_matrix fun p q => (((((hh _ _).mul ((hh _ _).mul (hh _ _))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).div_const 3)

lemma cu_key (x : ℂ) (hx : x ^ 3 = 1) (u : Matrix κ μ ℂ) (v : Matrix μ κ ℂ) :
    (u ⊗ₖ (u ⊗ₖ u)) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)))) * ((v ⊗ₖ (v ⊗ₖ v)) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ))))) = ((u * v) ⊗ₖ ((u * v) ⊗ₖ (u * v))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))) := by
  have a1 := eig_cube x v
  have a2 := eig_idem (κ := κ) x hx
  have a3 := cube_mul u v
  rw [← a3]
  generalize ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))) = P at *
  generalize ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)))) = P' at *
  generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
  generalize (v ⊗ₖ (v ⊗ₖ v)) = C' at *
  calc _ = C * (P' * C') * P := by simp only [Matrix.mul_assoc]
    _ = C * C' * (P * P) := by rw [a1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [a2]

lemma cu_iso (x : ℂ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℂ) (f : X → Matrix μ μ ℂ)
    (h : (∃ (u : X → Matrix κ μ ℂ) (v : X → Matrix μ κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) : (∃ (u : X → Matrix (κ × κ × κ) (μ × μ × μ) ℂ) (v : X → Matrix (μ × μ × μ) (κ × κ × κ) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ))) ∧ ∀ c, v c * u c = ((Matrix.of fun p q : μ × μ × μ => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + x * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + x ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ))) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  refine ⟨fun a => ((u a) ⊗ₖ ((u a) ⊗ₖ (u a))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)))), fun a => ((v a) ⊗ₖ ((v a) ⊗ₖ (v a))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))),
    (cube_cont hu).matrix_mul continuous_const, (cube_cont hv).matrix_mul continuous_const,
    fun a => ?_, fun a => ?_⟩
  · refine Eq.trans ?_ (cu_eq x e a).symm
    rw [← h1 a]; exact cu_key x hx _ _
  · refine Eq.trans ?_ (cu_eq x f a).symm
    rw [← h2 a]; exact cu_key x hx _ _

/-- The rank of an eigenbundle. -/
lemma cu_tr (x : ℂ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℂ) (c : X) (he : e c * e c = e c) :
    trace ((fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) c) = (1 / 3) * (trace (e c) ^ 3 + (x + x ^ 2) * trace (e c)) := by
  obtain ⟨n, u, v, uv, vu⟩ := factor (e c) he
  have t0 : trace (e c) = n := by rw [← uv, trace_mul_comm, vu, trace_one, Fintype.card_fin]
  have h1 := cu_key x hx u v
  have h2 := cu_key x hx v u
  rw [uv] at h1
  rw [cu_eq, ← h1, trace_mul_comm, h2, vu, t0]
  have h := tr_eig (κ := Fin n) (fun _ => 1) (by simp) x
  rw [diagonal_one] at h
  rw [h]
  simp

/-- A constant bundle is trivial. -/
lemma const_triv (e : Matrix κ κ ℂ) (he : e * e = e) :
    ∃ n : ℕ, (∃ (u : X → Matrix κ (Fin n) ℂ) (v : X → Matrix (Fin n) κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (e)) ∧ ∀ c, v c * u c = (1)) := by
  obtain ⟨n, u, v, uv, vu⟩ := factor e he
  exact ⟨n, fun _ => u, fun _ => v, continuous_const, continuous_const, fun _ => uv, fun _ => vu⟩

lemma kten (n : ℕ) (e : X → Matrix κ κ ℂ) (f : X → Matrix μ μ ℂ) (h : (∃ (u : X → Matrix κ μ ℂ) (v : X → Matrix μ κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) :
    (∃ (u : X → Matrix (κ × Fin n) (μ × Fin n) ℂ) (v : X → Matrix (μ × Fin n) (κ × Fin n) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((e c ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) ∧ ∀ c, v c * u c = ((f c ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  refine ⟨fun a => u a ⊗ₖ 1, fun a => v a ⊗ₖ 1,
    continuous_matrix fun i j => (hu.matrix_elem _ _).mul continuous_const,
    continuous_matrix fun i j => (hv.matrix_elem _ _).mul continuous_const, fun a => ?_, fun a => ?_⟩
  · beta_reduce
    rw [← mul_kronecker_mul, h1, Matrix.one_mul]
  · beta_reduce
    rw [← mul_kronecker_mul, h2, Matrix.one_mul]
end cu

end

section
/-- Bott generation: every complex vector bundle on S^(2N) has a stable complement that is the
positive eigenbundle of a linear Clifford map. -/
def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    let S := {a : Fin (2 * N + 1) → ℝ // dotProduct a a = 1}
    ∀ e : S → Matrix κ κ ℂ, Continuous e → (∀ a, e a * e a = e a) →
      ∃ (n t p : ℕ) (c : (Fin (2 * N + 1) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ),
        (∀ a, c a * c a = ((dotProduct a a : ℝ) : ℂ) • 1) ∧
        ∃ (u : S → Matrix (κ ⊕ (Fin n ⊕ Fin t)) (Fin p) ℂ) (v : S → Matrix (Fin p) (κ ⊕ (Fin n ⊕ Fin t)) ℂ),
          Continuous u ∧ Continuous v ∧
          (∀ a, u a * v a = fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℂ) • (1 + c a.val)) 0 0 1)) ∧
          ∀ a, v a * u a = 1

/-- Adams operation psi^3 on Clifford bundles: psi^3 b - s = 3^N (b - s) for the positive eigenbundle
b of a linear Clifford map on R^(2N+1), written as a stable isomorphism (u, v). -/
def H2 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ (n : ℕ) (c : (Fin (2 * N + 1) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ),
    (∀ a, c a * c a = ((dotProduct a a : ℝ) : ℂ) • 1) →
    let S := {a : Fin (2 * N + 1) → ℝ // dotProduct a a = 1}
    let e : S → Matrix (Fin n) (Fin n) ℂ := fun a => (1 / 2 : ℂ) • (1 + c a.val)
      ∃ (w : ℂ) (s m : ℕ), w ^ 2 + w + 1 = 0 ∧ (∀ a, trace (e a) = s) ∧
        let A : ℂ → S → Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℂ := fun x a p q =>
          (e a p.1 q.1 * (e a p.2.1 q.2.1 * e a p.2.2 q.2.2) +
            x * (e a p.1 q.2.1 * (e a p.2.1 q.2.2 * e a p.2.2 q.1)) +
            x ^ 2 * (e a p.1 q.2.2 * (e a p.2.1 q.1 * e a p.2.2 q.2.1))) / 3
        ∃ (u : S → Matrix ((Fin n × Fin n × Fin n) ⊕ Fin (3 ^ N * s + m))
              ((Fin n × Fin n × Fin n) ⊕ ((Fin n × Fin (3 ^ N)) ⊕ Fin (s + m))) ℂ)
          (v : S → Matrix ((Fin n × Fin n × Fin n) ⊕ ((Fin n × Fin (3 ^ N)) ⊕ Fin (s + m)))
              ((Fin n × Fin n × Fin n) ⊕ Fin (3 ^ N * s + m)) ℂ),
          Continuous u ∧ Continuous v ∧ (∀ a, u a * v a = fromBlocks (A 1 a) 0 0 1) ∧
          ∀ a, v a * u a = fromBlocks (A w a) 0 0 (fromBlocks (e a ⊗ₖ 1) 0 0 1)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma glue (X : Type) [TopologicalSpace X] (x0 : X) {κ μ : Type} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℂ) (b : X → Matrix μ μ ℂ) (ec : Continuous e)
    (ei : (∀ c, e c * e c = e c)) (bc : Continuous b) (bi : (∀ c, b c * b c = b c)) (t p q s' m : ℕ) (w : ℂ) (hw : w ^ 2 + w + 1 = 0)
    (hb : ∀ a, trace (b a) = s')
    (h : (∃ (u : X → Matrix (κ ⊕ (μ ⊕ Fin t)) (Fin p) ℂ) (v : X → Matrix (Fin p) (κ ⊕ (μ ⊕ Fin t)) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (e c) 0 0 (fromBlocks (b c) 0 0 1))) ∧ ∀ c, v c * u c = (1)))
    (k : (∃ (u : X → Matrix ((μ × μ × μ) ⊕ Fin (q * s' + m)) ((μ × μ × μ) ⊕ ((μ × Fin q) ⊕ Fin (s' + m))) ℂ) (v : X → Matrix ((μ × μ × μ) ⊕ ((μ × Fin q) ⊕ Fin (s' + m))) ((μ × μ × μ) ⊕ Fin (q * s' + m)) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks ((fun c => (Matrix.of fun p q : μ × μ × μ => (b c p.1 q.1 * (b c p.2.1 q.2.1 * b c p.2.2 q.2.2) + (1 : ℂ) * (b c p.1 q.2.1 * (b c p.2.1 q.2.2 * b c p.2.2 q.1)) + (1 : ℂ) ^ 2 * (b c p.1 q.2.2 * (b c p.2.1 q.1 * b c p.2.2 q.2.1))) / 3 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)) c) 0 0 1)) ∧ ∀ c, v c * u c = (fromBlocks ((fun c => (Matrix.of fun p q : μ × μ × μ => (b c p.1 q.1 * (b c p.2.1 q.2.1 * b c p.2.2 q.2.2) + w * (b c p.1 q.2.1 * (b c p.2.1 q.2.2 * b c p.2.2 q.1)) + w ^ 2 * (b c p.1 q.2.2 * (b c p.2.1 q.1 * b c p.2.2 q.2.1))) / 3 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)) c) 0 0 (fromBlocks (b c ⊗ₖ 1) 0 0 1)))) :
    ∃ (s m : ℕ), (∀ a, trace (e a) = s) ∧
      (∃ (u : X → Matrix ((κ × κ × κ) ⊕ Fin (q * s + m)) ((κ × κ × κ) ⊕ ((κ × Fin q) ⊕ Fin (s + m))) ℂ) (v : X → Matrix ((κ × κ × κ) ⊕ ((κ × Fin q) ⊕ Fin (s + m))) ((κ × κ × κ) ⊕ Fin (q * s + m)) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks ((fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + (1 : ℂ) * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + (1 : ℂ) ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) c) 0 0 1)) ∧ ∀ c, v c * u c = (fromBlocks ((fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + w * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + w ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) c) 0 0 (fromBlocks (e c ⊗ₖ 1) 0 0 1))) := by
  have o1 : (1 : ℂ) ^ 3 = 1 := one_pow 3
  have ow : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have oi : ∀ (α : Type) [Fintype α] [DecidableEq α], ∀ _ : X, (1 : Matrix α α ℂ) * 1 = 1 :=
    fun α _ _ _ => one_mul 1
  have oc : ∀ (α : Type) [Fintype α] [DecidableEq α], Continuous fun _ : X => (1 : Matrix α α ℂ) :=
    fun α _ _ => continuous_const
  have ki : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : X → Matrix α α ℂ), (∀ c, f c * f c = f c) →
      ∀ c, (f c ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (f c ⊗ₖ 1) = f c ⊗ₖ 1 := fun f hf c => kr_idem (hf c) (one_mul 1)
  have kc : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : X → Matrix α α ℂ), Continuous f →
      Continuous fun c => f c ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) := fun f hf =>
    continuous_matrix fun i j => (hf.matrix_elem _ _).mul continuous_const
  obtain ⟨M, I, cl, c1, c2⟩ := mon X
  let T : ℕ → M := fun n => cl (Fin n) fun _ => 1
  have hT : ∀ (α : Type) [Fintype α] [DecidableEq α] (n : ℕ), Fintype.card α = n →
      cl α (fun _ => 1) = T n := by
    intro α _ _ n hn
    subst hn
    exact (c1 _ _ _ _ (oc _) (oi _) (oc _) (oi _)).2 (jperm (oc _) (oi _) (Fintype.equivFin α).symm
      fun _ => (submatrix_one_equiv _).symm)
  have hTa : ∀ a b, T (a + b) = T a + T b := by
    intro a b
    rw [← hT (Fin a ⊕ Fin b) (a + b) (by simp), ← c2 _ _ _ _ (oc _) (oi _) (oc _) (oi _)]
    exact congrArg _ (funext fun _ => fromBlocks_one.symm)
  -- the three operations
  let E : ∀ (x : ℂ) {α : Type} [Fintype α] [DecidableEq α], (X → Matrix α α ℂ) → M :=
    fun x α _ _ f => cl (α × α × α) (fun c => (Matrix.of fun p q : α × α × α => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + x * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + x ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (α × α × α) (α × α × α) ℂ))
  have hEi : ∀ (x : ℂ), x ^ 3 = 1 → ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (f : X → Matrix α α ℂ) (g : X → Matrix β β ℂ), Continuous f → (∀ c, f c * f c = f c) → Continuous g → (∀ c, g c * g c = g c) →
      (∃ (u : X → Matrix α β ℂ) (v : X → Matrix β α ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ ∀ c, v c * u c = g c) → E x f = E x g := by
    intro x hx α β _ _ _ _ f g h1 h2 h3 h4 h
    exact (c1 _ _ _ _ (cu_cont x f h1) (cu_id x hx f h2) (cu_cont x g h3) (cu_id x hx g h4)).2 (cu_iso x hx f g h)
  have hE1 : ∀ (x : ℂ), x ^ 3 = 1 → ∀ n : ℕ, ∃ n' : ℕ, E x (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) = T n' := by
    intro x hx n
    have i1 := cu_id x hx (fun _ : X => (1 : Matrix (Fin n) (Fin n) ℂ)) (oi _)
    obtain ⟨n', h'⟩ := const_triv (X := X) (κ := Fin n × Fin n × Fin n) _ (i1 x0)
    exact ⟨n', (c1 _ _ _ _ (cu_cont x _ (oc _)) i1 (oc _) (oi _)).2 h'⟩
  have hE2 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (f : X → Matrix α α ℂ) (g : X → Matrix β β ℂ), Continuous f → (∀ c, f c * f c = f c) → Continuous g → (∀ c, g c * g c = g c) →
      ∃ C : M, ∀ x : ℂ, x ^ 3 = 1 → E x (fun c => fromBlocks (f c) 0 0 (g c)) = E x f + E x g + C := by
    intro α β _ _ _ _ f g h1 h2 h3 h4
    have j1 : ∀ c, (f c ⊗ₖ (f c ⊗ₖ g c)) * (f c ⊗ₖ (f c ⊗ₖ g c)) = f c ⊗ₖ (f c ⊗ₖ g c) :=
      fun c => kr_idem (h2 c) (kr_idem (h2 c) (h4 c))
    have j2 : ∀ c, (f c ⊗ₖ (g c ⊗ₖ g c)) * (f c ⊗ₖ (g c ⊗ₖ g c)) = f c ⊗ₖ (g c ⊗ₖ g c) :=
      fun c => kr_idem (h2 c) (kr_idem (h4 c) (h4 c))
    have q1 : Continuous fun c => f c ⊗ₖ (f c ⊗ₖ g c) := continuous_matrix fun i j =>
      (h1.matrix_elem _ _).mul ((h1.matrix_elem _ _).mul (h3.matrix_elem _ _))
    have q2 : Continuous fun c => f c ⊗ₖ (g c ⊗ₖ g c) := continuous_matrix fun i j =>
      (h1.matrix_elem _ _).mul ((h3.matrix_elem _ _).mul (h3.matrix_elem _ _))
    refine ⟨cl _ (fun c => f c ⊗ₖ (f c ⊗ₖ g c)) + cl _ (fun c => f c ⊗ₖ (g c ⊗ₖ g c)), fun x hx => ?_⟩
    have i1 := cu_id x hx _ (jid h2 h4)
    have i2 := cub_add x hx f g h1 h3 i1
    have f1 := cu_id x hx f h2
    have f2 := cu_id x hx g h4
    have g1 := cu_cont x f h1
    have g2 := cu_cont x g h3
    have i3 := (c1 _ _ _ _ (cu_cont x _ (jcont h1 h3)) i1 (jcont (jcont g1 g2) (jcont q1 q2))
      (jid (jid f1 f2) (jid j1 j2))).2 i2
    refine i3.trans ?_
    rw [c2 _ _ _ _ (jcont g1 g2) (jid f1 f2) (jcont q1 q2) (jid j1 j2), c2 _ _ _ _ g1 f1 g2 f2,
      c2 _ _ _ _ q1 j1 q2 j2]
  -- b plus a trivial bundle
  have gc := jcont bc (oc (Fin t))
  have gi := jid bi (oi (Fin t))
  obtain ⟨C, hC⟩ := hE2 e _ ec ei gc gi
  obtain ⟨C', hC'⟩ := hE2 b _ bc bi (oc (Fin t)) (oi (Fin t))
  obtain ⟨k1, hk1⟩ := hE1 1 o1 t
  obtain ⟨k2, hk2⟩ := hE1 w ow t
  obtain ⟨n1, hn1⟩ := hE1 1 o1 p
  obtain ⟨n2, hn2⟩ := hE1 w ow p
  have a1 := (hC 1 o1).symm.trans ((hEi 1 o1 _ _ (jcont ec gc) (jid ei gi) (oc _) (oi _) h).trans hn1)
  have a2 := (hC w ow).symm.trans ((hEi w ow _ _ (jcont ec gc) (jid ei gi) (oc _) (oi _) h).trans hn2)
  rw [hC' 1 o1, hk1] at a1
  rw [hC' w ow, hk2] at a2
  -- the tensor product with a trivial bundle
  let K : ∀ {α : Type} [Fintype α] [DecidableEq α], (X → Matrix α α ℂ) → M :=
    fun {α} _ _ f => cl (α × Fin q) fun c => f c ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)
  have hK2 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (f : X → Matrix α α ℂ) (g : X → Matrix β β ℂ), Continuous f → (∀ c, f c * f c = f c) → Continuous g → (∀ c, g c * g c = g c) →
      K (fun c => fromBlocks (f c) 0 0 (g c)) = K f + K g := by
    intro α β _ _ _ _ f g h1 h2 h3 h4
    refine Eq.trans ?_ (c2 _ _ _ _ (kc f h1) (ki f h2) (kc g h3) (ki g h4))
    refine (c1 _ _ _ _ (kc _ (jcont h1 h3)) (ki _ (jid h2 h4)) (jcont (kc f h1) (kc g h3))
      (jid (ki f h2) (ki g h4))).2 (jperm (kc _ (jcont h1 h3)) (ki _ (jid h2 h4))
        (Equiv.sumProdDistrib _ _ _).symm fun c => ?_)
    ext i j
    rcases i with ⟨i, i'⟩ | ⟨i, i'⟩ <;> rcases j with ⟨j, j'⟩ | ⟨j, j'⟩ <;>
      simp [kroneckerMap_apply]
  have hK1 : ∀ n : ℕ, K (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) = T (n * q) := by
    intro n
    refine Eq.trans ?_ (hT (Fin n × Fin q) (n * q) (by simp))
    exact congrArg _ (funext fun _ => one_kronecker_one)
  have a3 : K e + (K b + T (t * q)) = T (p * q) := by
    rw [← hK1 t, ← hK2 b _ bc bi (oc _) (oi _), ← hK2 e _ ec ei gc gi, ← hK1 p]
    exact (c1 _ _ _ _ (kc _ (jcont ec gc)) (ki _ (jid ei gi)) (kc _ (oc _)) (ki _ (oi _))).2 (kten q _ _ h)
  -- the relation for b
  have form : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : X → Matrix α α ℂ), Continuous f → (∀ c, f c * f c = f c) →
      ∀ y z : ℕ, (E 1 f + T y = E w f + (K f + T z) ↔ (∃ (u : X → Matrix ((α × α × α) ⊕ Fin y) ((α × α × α) ⊕ ((α × Fin q) ⊕ Fin z)) ℂ) (v : X → Matrix ((α × α × α) ⊕ ((α × Fin q) ⊕ Fin z)) ((α × α × α) ⊕ Fin y) ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks ((fun c => (Matrix.of fun p q : α × α × α => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + (1 : ℂ) * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + (1 : ℂ) ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (α × α × α) (α × α × α) ℂ)) c) 0 0 1)) ∧ ∀ c, v c * u c = (fromBlocks ((fun c => (Matrix.of fun p q : α × α × α => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + w * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + w ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (α × α × α) (α × α × α) ℂ)) c) 0 0 (fromBlocks (f c ⊗ₖ 1) 0 0 1)))) := by
    intro α _ _ f h1 h2 y z
    have f1 := cu_id 1 o1 f h2
    have f2 := cu_id w ow f h2
    have g1 := cu_cont 1 f h1
    have g2 := cu_cont w f h1
    have r1 := c2 _ _ _ _ g1 f1 (oc (Fin y)) (oi (Fin y))
    have r2 := c2 _ _ _ _ (kc f h1) (ki f h2) (oc (Fin z)) (oi (Fin z))
    have r3 := c2 _ _ _ _ g2 f2 (jcont (kc f h1) (oc (Fin z))) (jid (ki f h2) (oi (Fin z)))
    rw [r2] at r3
    refine Iff.trans (Eq.congr r1.symm r3.symm) ?_
    exact c1 _ _ _ _ (jcont g1 (oc _)) (jid f1 (oi _)) (jcont g2 (jcont (kc f h1) (oc _)))
      (jid f2 (jid (ki f h2) (oi _)))
  have a4 := (form b bc bi _ _).2 k
  -- ranks
  obtain ⟨s, us, vs, us1, us2⟩ := factor (e x0) (ei x0)
  have trs : trace (e x0) = s := by rw [← us1, trace_mul_comm, us2, trace_one, Fintype.card_fin]
  have tr1 : ∀ a, trace (e a) + (trace (b a) + t) = p := by
    intro a
    obtain ⟨u, v, _, _, h1, h2⟩ := h
    have := trace_mul_comm (u a) (v a)
    rw [h1, h2, tr_blk, tr_blk, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  have tr2 : ∀ a, trace (e a) = s := by
    intro a
    have h1 := tr1 a
    have h2 := tr1 x0
    rw [hb] at h1 h2
    rw [← trs]
    linear_combination h1 - h2
  let a := q * s' + m + k2 + t * q
  let d := n2 + p * q + (s' + m) + k1
  have a5 : E 1 e + T d = E w e + (K e + T (n1 + a)) := by
    have z1 : E w e + K e + (E 1 b + T k1 + C' + C) + T a = T d := by
      have : T d = (E w e + (E w b + T k2 + C') + C) + (K e + (K b + T (t * q))) + T (s' + m) + T k1 := by
        rw [a2, a3, ← hTa, ← hTa, ← hTa]
      rw [this]
      change _ + T (q * s' + m + k2 + t * q) = _
      rw [hTa _ (t * q), hTa _ k2]
      calc _ = (E 1 b + T (q * s' + m)) + (E w e + K e + T k1 + C' + C + T k2 + T (t * q)) := by abel
        _ = _ := by rw [a4]; abel
    rw [← z1, hTa n1 a, ← a1]
    abel
  have tr3 : s + d = q * s + (n1 + a) := by
    obtain ⟨u, v, _, _, h1, h2⟩ := (form e ec ei _ _).1 a5
    have h3 := trace_mul_comm (u x0) (v x0)
    rw [h1, h2, tr_blk, tr_blk, tr_blk, cu_tr 1 o1 e x0 (ei x0), cu_tr w ow e x0 (ei x0), trace_kronecker,
      trace_one, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, trs] at h3
    have h4 : (s : ℂ) + d = q * s + ((n1 + a : ℕ) : ℂ) := by
      linear_combination h3 + (1 / 3) * (s : ℂ) * hw
    exact_mod_cast h4
  refine ⟨s, d + (n1 + a), tr2, (form e ec ei _ _).1 ?_⟩
  have e1 : q * s + (d + (n1 + a)) = d + (n1 + a + q * s) := by ring
  have e2 : s + (d + (n1 + a)) = (n1 + a) + (n1 + a + q * s) := by omega
  rw [e1, e2, hTa, hTa _ (n1 + a + q * s), ← add_assoc, a5]
  simp only [add_assoc]

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 N hN κ _ _ S e ec ei
  obtain ⟨n, t, p, c, hc, u, v, hu, hv, uv, vu⟩ := h1 N hN κ e ec ei
  obtain ⟨w, s', m, hw, hs, u', v', hu', hv', uv', vu'⟩ := h2 N hN n c hc
  have cc : Continuous fun a : S => c a.val :=
    (LinearMap.continuous_of_finiteDimensional c).comp continuous_subtype_val
  have bi : ∀ a : S, ((1 / 2 : ℂ) • (1 + c a.val)) * ((1 / 2 : ℂ) • (1 + c a.val)) = (1 / 2 : ℂ) • (1 + c a.val) := by
    intro a
    have h := hc a.val
    rw [a.property, Complex.ofReal_one, one_smul] at h
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h, one_mul, one_mul, mul_one]
    module
  have bc : Continuous fun a : S => (1 / 2 : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) + c a.val) := by
    have h1 : Continuous fun a : S => (1 : Matrix (Fin n) (Fin n) ℂ) + c a.val :=
      Continuous.add continuous_const cc
    exact Continuous.const_smul h1 (1 / 2 : ℂ)
  have x0 : S := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨s, m', hs', U, V, hU, hV, UV, VU⟩ := glue S x0 e (fun a => (1 / 2 : ℂ) • (1 + c a.val)) ec ei
    bc bi t p (3 ^ N) s' m w hw hs ⟨u, v, hu, hv, uv, vu⟩
    ⟨u', v', hu', hv', uv', vu'⟩
  exact ⟨w, s, m', hw, hs', U, V, hU, hV, UV, VU⟩

end

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
