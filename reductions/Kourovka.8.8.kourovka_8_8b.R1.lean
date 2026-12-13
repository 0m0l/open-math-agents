import FormalConjectures.Kourovka.«8_8»
import Mathlib.Data.List.OfFn

/-!
A local test inspects all signed words up to a given length. The distinguished
word and the finite presentation are part of the test model. Guba's published
finite-generation theorem implies local existence at every radius. The second lifts finite
lists of conjugacy equations to finitely presented nonabelian covers.
The open uniformity step asks for a bound on the presentation data needed
for feasible tests. The bound includes the distinguished word and permits a
different presentation at each radius.
-/

namespace OMA.R_Kourovka_8_8_kourovka_8_8b_R1

private theorem finite_pool_compact {I : Type*} [Finite I] (P : I → ℕ → Prop)
    (down : ∀ i {m n}, m ≤ n → P i n → P i m)
    (every : ∀ n, ∃ i, P i n) : ∃ i, ∀ n, P i n := by
  classical
  let := Fintype.ofFinite I
  by_contra h
  have bad : ∀ i, ∃ n, ¬ P i n := by
    intro i
    by_contra h'
    apply h
    refine ⟨i, ?_⟩
    intro n
    by_contra hn
    exact h' ⟨n, hn⟩
  let N := Finset.univ.sup fun i : I => (bad i).choose
  obtain ⟨i, hi⟩ := every N
  have leN : (bad i).choose ≤ N := Finset.le_sup (f := fun i : I => (bad i).choose) (Finset.mem_univ i)
  exact (bad i).choose_spec (down i leN hi)

/-- Arbitrarily large finite balls have nonabelian marked models. The generators,
distinguished word, and model may vary with the radius. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ (d : ℕ) (G : Type) (_ : Group G) (e : Fin d → G)
      (a : FreeGroup (Fin d)), Function.Surjective (FreeGroup.lift e) ∧
    (∃ x y : G, x * y ≠ y * x) ∧
    ∀ w : List (Fin d × Bool), w.length ≤ r →
      ∃ n : ℤ, IsConj (FreeGroup.lift e (FreeGroup.mk w)) ((FreeGroup.lift e a) ^ n)

/-- A nonabelian local model lifts to a finite presentation on the same
alphabet, with the same distinguished word and radius. -/
def H2 : Prop :=
  ∀ (d : ℕ) (G : Type) [Group G] (e : Fin d → G) (a : FreeGroup (Fin d)),
    Function.Surjective (FreeGroup.lift e) → (∃ x y : G, x * y ≠ y * x) →
    ∀ r : ℕ, (∀ w : List (Fin d × Bool), w.length ≤ r →
      ∃ n : ℤ, IsConj (FreeGroup.lift e (FreeGroup.mk w)) ((FreeGroup.lift e a) ^ n)) →
    ∃ (N : Subgroup (FreeGroup (Fin d))) (_ : N.Normal),
      N.IsFinitelyNormallyGenerated ∧
      (∃ x y : FreeGroup (Fin d) ⧸ N, x * y ≠ y * x) ∧
      ∀ w : List (Fin d × Bool), w.length ≤ r →
        ∃ n : ℤ, IsConj ((QuotientGroup.mk' N) (FreeGroup.mk w)) (((QuotientGroup.mk' N) a) ^ n)

/-- A finite list of marked presentations suffices to reproduce any feasible
radius test. Equivalently, the minimum description length for each feasible
radius has a common upper bound. Each code records the rank, distinguished
word, and finite set of relators. -/
def H3 : Prop :=
  let Code := Σ d : ℕ, FreeGroup (Fin d) × Finset (FreeGroup (Fin d))
  let passes (c : Code) (r : ℕ) : Prop :=
    let N := Subgroup.normalClosure (c.2.2 : Set (FreeGroup (Fin c.1)))
    let q := QuotientGroup.mk' N
    (∃ x y : FreeGroup (Fin c.1) ⧸ N, x * y ≠ y * x) ∧
      ∀ w : List (Fin c.1 × Bool), w.length ≤ r →
        ∃ n : ℤ, IsConj (q (FreeGroup.mk w)) (q c.2.1 ^ n)
  ∃ pool : Finset Code, ∀ r c, passes c r → ∃ k ∈ pool, passes k r

theorem main : H1 → H2 → H3 → type_of% @Kourovka.«8.8».kourovka_8_8b := by
  classical
  intro localModels lift uniform
  let Code := Σ d : ℕ, FreeGroup (Fin d) × Finset (FreeGroup (Fin d))
  let N (c : Code) := Subgroup.normalClosure (c.2.2 : Set (FreeGroup (Fin c.1)))
  let q (c : Code) := QuotientGroup.mk' (N c)
  let passes (c : Code) (r : ℕ) : Prop :=
    (∃ x y : FreeGroup (Fin c.1) ⧸ N c, x * y ≠ y * x) ∧
      ∀ w : List (Fin c.1 × Bool), w.length ≤ r →
        ∃ n : ℤ, IsConj (q c (FreeGroup.mk w)) (q c c.2.1 ^ n)
  obtain ⟨pool, compress⟩ := uniform
  have feasible (r : ℕ) : ∃ c : Code, passes c r := by
    obtain ⟨d, G, groupG, e, u, surj, noncomm, localCover⟩ := localModels r
    obtain ⟨K, normal, ⟨S, hS, hK⟩, nc, cov⟩ := lift d G e u surj noncomm r localCover
    have hK' : Subgroup.normalClosure (hS.toFinset : Set (FreeGroup (Fin d))) = K := by
      simpa using hK
    clear hK
    subst K
    exact ⟨⟨d, u, hS.toFinset⟩, nc, cov⟩
  have perRadius (r : ℕ) : ∃ k : pool, passes k.val r := by
    obtain ⟨c, hc⟩ := feasible r
    obtain ⟨k, hk, ok⟩ := compress r c hc
    exact ⟨⟨k, hk⟩, ok⟩
  obtain ⟨k, hk⟩ := finite_pool_compact (fun (k : pool) r => passes k.val r)
    (fun _ _ _ h h' => ⟨h'.1, fun w hw => h'.2 w (hw.trans h)⟩) perRadius
  let c : Code := k.val
  let Q := FreeGroup (Fin c.1) ⧸ N c
  have notCyclic : ¬ IsCyclic Q := by
    intro h
    let : IsCyclic Q := h
    let := IsCyclic.commGroup (α := Q)
    obtain ⟨x, y, hxy⟩ := (hk 0).1
    exact hxy (mul_comm (x : Q) y)
  have fp : Group.IsFinitelyPresented Q :=
    ⟨c.1, q c, QuotientGroup.mk'_surjective _, by
      rw [show (q c).ker = N c from QuotientGroup.ker_mk' _]
      exact ⟨_, c.2.2.finite_toSet, rfl⟩⟩
  refine ⟨Q, inferInstance, notCyclic, fp, q c c.2.1, ?_⟩
  intro x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (N c) x
  obtain ⟨w⟩ := v
  exact (hk w.length).2 w le_rfl

end OMA.R_Kourovka_8_8_kourovka_8_8b_R1
