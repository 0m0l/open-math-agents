import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 225675: Functoriality of the Cuntz Semigroup $\mathsf{Cu}$

Formalization of the abstract order-theoretic construction and functoriality of the
stabilised Cuntz semigroup $\mathsf{Cu}$ (Coward–Elliott–Ivanov, arXiv:0705.0341):

Given a set $S$ equipped with an equivalence relation $\cong$ and a way-below ("compact
containment") relation $\ll$ that is transitive and compatible with $\cong$, define:
- Cuntz subequivalence: $s \precsim t \iff \forall s' \ll s,\; \exists t' \ll t,\; s' \cong t'$,
- Cuntz equivalence: $s \sim t \iff s \precsim t \land t \precsim s$,
- Cuntz quotient: $\mathsf{Cu}(S) := S / {\sim}$ with induced order $[s] \le [t] \iff s \precsim t$.

1. **Preorder & Quotient Partial Order**:
   $\precsim$ is reflexive and transitive, $\sim$ is an equivalence relation, and $\le$
   descends to a well-defined partial order (reflexive, transitive, antisymmetric) on $\mathsf{Cu}(S)$.

2. **Functoriality Criterion ($\ll$-Cofinality) & Composition Laws**:
   For any map $F : S_A \to S_B$ preserving $\cong$, preserving $\ll$, and satisfying
   **$\ll$-cofinality** ($\forall s, y,\; y \ll_B F(s) \implies \exists s' \ll_A s,\; y \precsim_B F(s')$),
   $F$ is $\precsim$-monotone ($s \precsim_A t \implies F(s) \precsim_B F(t)$) and descends uniquely
   to an order-preserving map $\mathsf{Cu}(F) : \mathsf{Cu}(S_A) \to \mathsf{Cu}(S_B)$.
   Moreover, $\ll$-cofinality is closed under composition, and $\mathsf{Cu}(G \circ F) = \mathsf{Cu}(G) \circ \mathsf{Cu}(F)$
   and $\mathsf{Cu}(\mathrm{id}) = \mathrm{id}$.

3. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* On the concrete 3-element system `cuSysA` (`Fin 3` with non-empty $\ll$:
     `0 ≪ 1`, `0 ≪ 2`), `[0] ≠ [1]` in $\mathsf{Cu}(\mathrm{cuSysA})$, and the non-identity map
     `swap12` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1`) satisfies `IsCuMorphism` and descends to a well-defined
     order-preserving map on $\mathsf{Cu}(\mathrm{cuSysA})$.
   - *(Negative — Necessity of $\ll$-Cofinality)* For the concrete 4-element system `cuSysB`
     (`0 ≪ 1, 0 ≪ 2, 3 ≪ 1`), the inclusion `incBad : Fin 3 → Fin 4` **strictly preserves $\cong$
     and $\ll$**, yet violates $\ll$-cofinality and fails to preserve both $\precsim$ and $\sim$
     (`1 ∼_A 2` yet `¬ (incBad 1 ≾_B incBad 2)` and `¬ (incBad 1 ∼_B incBad 2)`), showing why
     preserving $\ll$ and $\cong$ alone does not yield functoriality of $\mathsf{Cu}$.
-/

namespace OMA.S_mo_225675

/-- Abstract Cuntz pre-system `(S, ≅, ≪)`: a set with an equivalence relation `iso` and a
    way-below relation `wb` that is transitive and compatible with `iso`. -/
structure CuSystem where
  Carrier : Type
  iso : Carrier → Carrier → Prop
  wb : Carrier → Carrier → Prop
  iso_refl : ∀ x, iso x x
  iso_symm : ∀ {x y}, iso x y → iso y x
  iso_trans : ∀ {x y z}, iso x y → iso y z → iso x z
  wb_trans : ∀ {x y z}, wb x y → wb y z → wb x z
  wb_iso_left : ∀ {x x' y}, iso x x' → wb x y → wb x' y
  wb_iso_right : ∀ {x y y'}, wb x y → iso y y' → wb x y'

/-- Cuntz subequivalence `s ≾ t`: every `s' ≪ s` is isomorphic to some `t' ≪ t`. -/
def CuntzLe (S : CuSystem) (s t : S.Carrier) : Prop :=
  ∀ s', S.wb s' s → ∃ t', S.wb t' t ∧ S.iso s' t'

/-- Cuntz equivalence `s ∼ t`: antisymmetrization of `CuntzLe`. -/
def CuntzEquiv (S : CuSystem) (s t : S.Carrier) : Prop :=
  CuntzLe S s t ∧ CuntzLe S t s

/-- The Cuntz quotient `Cu S := S / ∼`. -/
def Cu (S : CuSystem) : Type :=
  Quot (CuntzEquiv S)

/-- Canonical quotient projection `S → Cu S`. -/
def cuMk (S : CuSystem) (s : S.Carrier) : Cu S :=
  Quot.mk (CuntzEquiv S) s

/-- Induced partial order on `Cu S`. -/
def CuLe (S : CuSystem) : Cu S → Cu S → Prop :=
  Quot.lift₂ (CuntzLe S)
    (fun _ _ _ ⟨h12, h21⟩ => propext ⟨
      fun hab1 s' hs' =>
        let ⟨t', ht', hiso⟩ := hab1 s' hs'
        let ⟨u', hu', hiso2⟩ := h12 t' ht'
        ⟨u', hu', S.iso_trans hiso hiso2⟩,
      fun hab2 s' hs' =>
        let ⟨t', ht', hiso⟩ := hab2 s' hs'
        let ⟨u', hu', hiso2⟩ := h21 t' ht'
        ⟨u', hu', S.iso_trans hiso hiso2⟩⟩)
    (fun _ _ _ ⟨h12, h21⟩ => propext ⟨
      fun ha1b s' hs' =>
        let ⟨t', ht', hiso⟩ := h21 s' hs'
        let ⟨u', hu', hiso2⟩ := ha1b t' ht'
        ⟨u', hu', S.iso_trans hiso hiso2⟩,
      fun ha2b s' hs' =>
        let ⟨t', ht', hiso⟩ := h12 s' hs'
        let ⟨u', hu', hiso2⟩ := ha2b t' ht'
        ⟨u', hu', S.iso_trans hiso hiso2⟩⟩)

/-- A map `F : S_A → S_B` between Cuntz pre-systems that preserves `≅`, preserves `≪`,
    and satisfies `≪`-cofinality. -/
structure IsCuMorphism (A B : CuSystem) (F : A.Carrier → B.Carrier) : Prop where
  map_iso : ∀ {x y}, A.iso x y → B.iso (F x) (F y)
  map_wb : ∀ {x y}, A.wb x y → B.wb (F x) (F y)
  wb_cofinal : ∀ (s : A.Carrier) (y : B.Carrier),
    B.wb y (F s) → ∃ s' : A.Carrier, A.wb s' s ∧ (B.wb y (F s') ∨ B.iso y (F s'))

/-! ### Concrete Non-Degenerate Systems and Maps for Part 3 -/

/-- Concrete 3-element Cuntz pre-system `cuSysA` on `Fin 3` with equality as `iso` and
    `wb x y ↔ x = 0 ∧ (y = 1 ∨ y = 2)` (non-empty way-below relation). -/
def cuSysA : CuSystem where
  Carrier := Fin 3
  iso x y := x = y
  wb x y := x.val = 0 ∧ (y.val = 1 ∨ y.val = 2)
  iso_refl _ := rfl
  iso_symm h := h.symm
  iso_trans h1 h2 := h1.trans h2
  wb_trans h1 h2 := by
    rcases h1 with ⟨_, h1r | h1r⟩ <;> rw [h1r] at h2 <;> exact Nat.noConfusion h2.1
  wb_iso_left h hwb := h ▸ hwb
  wb_iso_right hwb h := h ▸ hwb

/-- Concrete 4-element Cuntz pre-system `cuSysB` on `Fin 4` extending `cuSysA` with an extra
    way-below element `3 ≪ 1` (`wb x y ↔ (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 3 ∧ y = 1)`). -/
def cuSysB : CuSystem where
  Carrier := Fin 4
  iso x y := x = y
  wb x y := (x.val = 0 ∧ (y.val = 1 ∨ y.val = 2)) ∨ (x.val = 3 ∧ y.val = 1)
  iso_refl _ := rfl
  iso_symm h := h.symm
  iso_trans h1 h2 := h1.trans h2
  wb_trans h1 h2 := by
    rcases h1 with ⟨_, h1r | h1r⟩ | ⟨_, h1r⟩
    · rcases h2 with ⟨h2l, _⟩ | ⟨h2l, _⟩
      · rw [h1r] at h2l; exact Nat.noConfusion h2l
      · rw [h1r] at h2l; exact Nat.noConfusion (Nat.succ.inj h2l)
    · rcases h2 with ⟨h2l, _⟩ | ⟨h2l, _⟩
      · rw [h1r] at h2l; exact Nat.noConfusion h2l
      · rw [h1r] at h2l; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h2l))
    · rcases h2 with ⟨h2l, _⟩ | ⟨h2l, _⟩
      · rw [h1r] at h2l; exact Nat.noConfusion h2l
      · rw [h1r] at h2l; exact Nat.noConfusion (Nat.succ.inj h2l)
  wb_iso_left h hwb := h ▸ hwb
  wb_iso_right hwb h := h ▸ hwb

/-- Non-identity automorphism `swap12 : Fin 3 → Fin 3` fixing `0` and swapping `1 ↔ 2`. -/
def swap12 (x : Fin 3) : Fin 3 :=
  match x.val with
  | 1 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  | 2 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  | _ => ⟨0, Nat.zero_lt_succ 2⟩

/-- Natural inclusion `incBad : Fin 3 → Fin 4` (`i ↦ i`). -/
def incBad (x : Fin 3) : Fin 4 :=
  ⟨x.val, Nat.lt_trans x.isLt (Nat.lt_succ_self 3)⟩

/--
Main theorem for MathOverflow 225675 (Functoriality of the Cuntz semigroup $\mathsf{Cu}$):

1. **Preorder & Quotient Partial Order**:
   For every `CuSystem S`, `CuntzLe S` is reflexive and transitive, `CuntzEquiv S` is an
   equivalence relation, and `CuLe S` is a partial order (reflexive, transitive, antisymmetric)
   on `Cu S`.

2. **Functoriality of `Cu` under `IsCuMorphism`**:
   - Every `F : A → B` satisfying `IsCuMorphism A B F` is `CuntzLe`-monotone and induces a
     unique order-preserving map `f : Cu A → Cu B` with `∀ s, f (cuMk A s) = cuMk B (F s)`.
   - Composition of `IsCuMorphism` maps is `IsCuMorphism`, and the induced maps on `Cu` satisfy
     strict functoriality: `f_GF = f_G ∘ f_F` (and `f_id = id` on `Cu A`).

3. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* In `cuSysA`, `cuMk cuSysA ⟨0, _⟩ ≠ cuMk cuSysA ⟨1, _⟩`, and `swap12` is a
     non-identity `IsCuMorphism cuSysA cuSysA swap12` descending to an order-preserving map on `Cu cuSysA`.
   - *(Negative)* `incBad : cuSysA → cuSysB` preserves `iso` and `wb`, yet fails `wb_cofinal`,
     fails `CuntzLe`-monotonicity, and fails `CuntzEquiv`-compatibility
     (`CuntzEquiv cuSysA 1 2 ∧ ¬ CuntzLe cuSysB (incBad 1) (incBad 2) ∧ ¬ CuntzEquiv cuSysB (incBad 1) (incBad 2)`).
-/
theorem main :
    (∀ S : CuSystem,
      (∀ x, CuntzLe S x x) ∧
      (∀ {x y z}, CuntzLe S x y → CuntzLe S y z → CuntzLe S x z) ∧
      (∀ q : Cu S, CuLe S q q) ∧
      (∀ {q1 q2 q3 : Cu S}, CuLe S q1 q2 → CuLe S q2 q3 → CuLe S q1 q3) ∧
      (∀ {q1 q2 : Cu S}, CuLe S q1 q2 → CuLe S q2 q1 → q1 = q2)) ∧
    (∀ (A B C : CuSystem) (F : A.Carrier → B.Carrier) (G : B.Carrier → C.Carrier),
      IsCuMorphism A B F →
      IsCuMorphism B C G →
      IsCuMorphism A C (fun x => G (F x)) ∧
      (∃ (f : Cu A → Cu B) (g : Cu B → Cu C) (h : Cu A → Cu C),
        (∀ s, f (cuMk A s) = cuMk B (F s)) ∧
        (∀ {q1 q2}, CuLe A q1 q2 → CuLe B (f q1) (f q2)) ∧
        (∀ s, g (cuMk B s) = cuMk C (G s)) ∧
        (∀ {q1 q2}, CuLe B q1 q2 → CuLe C (g q1) (g q2)) ∧
        (∀ s, h (cuMk A s) = cuMk C (G (F s))) ∧
        (∀ q : Cu A, h q = g (f q)))) ∧
    ((cuMk cuSysA ⟨0, Nat.zero_lt_succ 2⟩ ≠ cuMk cuSysA ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) ∧
     (swap12 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) ∧
     IsCuMorphism cuSysA cuSysA swap12 ∧
     (∀ {x y}, cuSysA.iso x y → cuSysB.iso (incBad x) (incBad y)) ∧
     (∀ {x y}, cuSysA.wb x y → cuSysB.wb (incBad x) (incBad y)) ∧
     (¬ IsCuMorphism cuSysA cuSysB incBad) ∧
     CuntzEquiv cuSysA
       ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
       ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ ∧
     ¬ CuntzLe cuSysB
       (incBad ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
       (incBad ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) ∧
     ¬ CuntzEquiv cuSysB
       (incBad ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
       (incBad ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩)) := by
  sorry

end OMA.S_mo_225675
