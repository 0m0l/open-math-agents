import OMAStatements.S_opg_p_vs_np

/-!
# Pudlák's finite-domain conjectures imply `PClass ≠ NPClass`

Pudlák's program of incompleteness in the finite domain collects conjectures saying that a
natural class has no complete problem, or that a natural language has no optimal proof system.
Each of them implies `P ≠ NP`. This reduction takes as its open core the *disjunction* of the
following ones, so proving any single one of them suffices:

* `DisjNP`: no disjoint pair of `NPClass` languages is complete for disjoint `NPClass` pairs
  under polynomial-time many-one reductions of pairs.
* `DisjCoNP`: the same for disjoint pairs of `coNP` languages (complements in `NPClass`).
* `NP ∩ coNP` has no complete language under polynomial-time many-one reductions.
* `UP` has no complete language. Here `UP` is defined by polynomial-time verifiers that accept
  at most one witness per input.
* `CON` / `SAT` (generic form): some nonempty language in `NPClass` or in `coNP` has no
  p-optimal proof system. A proof system for `L` is a polynomial-time map onto `L`, and `Q` is
  p-optimal if every proof system for `L` factors through `Q` via a polynomial-time translation
  of proofs.

The statement's conventions are used throughout: decision problems are bitstring predicates with
the identity input encoding, verifiers read pairs through `encodeBitPair`, and a polynomial-time
map `f : List Bool → List Bool` is one computed by a multi-stack Turing machine with identity
input and output encodings (`Nonempty (TM2ComputableInPolyTime id id f)`).

The proof of `main`, assuming `PClass = NPClass`, shows that every disjunct fails:
* The languages `A = {[]}` and `B = {x | x ≠ []}` are complements of each other. Each lies in
  `NPClass` and in `UP` (the verifier accepts only the empty witness, `H4`), so each also lies
  in `coNP`.
* Every `NPClass` or `coNP` language `C` is then decided by a polynomial-time `D`. The map
  `x ↦ if D x then [] else [true]` (`H2`) reduces `C` to `A`. It also reduces every disjoint
  pair `(C, D')` to `(A, B)`. So `(A, B)` is complete for `DisjNP` and `DisjCoNP`, and `A` is
  complete for `NP ∩ coNP` and for `UP`.
* For a nonempty `L` with a polynomial-time decider `D` and some `a ∈ L`, the map
  `π ↦ if π ∉ L then a else π` (`H3`) is a proof system for `L` that fixes `L` pointwise. Any
  proof system `Q'` therefore factors as `Q ∘ Q'`, so `Q` is p-optimal.

`H2`, `H3` and `H4` are closure properties of the Turing-machine model.
-/

namespace OMA.R_opg_p_vs_np_R9

open Computability Turing OMA.S_opg_p_vs_np

/-- The disjunction of Pudlák's conjectures `DisjNP`, `DisjCoNP`, `NP ∩ coNP`, `UP` (no complete
problems) and the generic `CON`/`SAT` (some nonempty `NPClass` or `coNP` language has no
p-optimal proof system). -/
def H1 : Prop :=
  let poly := fun f : List Bool → List Bool => Nonempty (TM2ComputableInPolyTime id id f)
  let pairs := fun K : (List Bool → Bool) → Prop =>
    ¬ ∃ A B : List Bool → Bool, K A ∧ K B ∧ (∀ x, A x = false ∨ B x = false) ∧
      ∀ C D : List Bool → Bool, K C → K D → (∀ x, C x = false ∨ D x = false) →
        ∃ f : List Bool → List Bool, poly f ∧
          ∀ x, (C x = true → A (f x) = true) ∧ (D x = true → B (f x) = true)
  let langs := fun K : (List Bool → Bool) → Prop =>
    ¬ ∃ A : List Bool → Bool, K A ∧ ∀ C : List Bool → Bool, K C →
      ∃ f : List Bool → List Bool, poly f ∧ ∀ x, C x = A (f x)
  let sys := fun (L : List Bool → Bool) (Q : List Bool → List Bool) =>
    poly Q ∧ ∀ y, L y = true ↔ ∃ π, Q π = y
  pairs (· ∈ NPClass) ∨ pairs (fun A => (fun x => !A x) ∈ NPClass) ∨
  langs (fun A => A ∈ NPClass ∧ (fun x => !A x) ∈ NPClass) ∨
  langs (fun A => ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTimeVerifier V ∧
    ∀ x, (A x = true ↔ ∃ w, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
      ∀ w w', V (x, w) = true → V (x, w') = true → w = w') ∨
  ∃ L : List Bool → Bool, (L ∈ NPClass ∨ (fun x => !L x) ∈ NPClass) ∧ (∃ x, L x = true) ∧
    ¬ ∃ Q, sys L Q ∧ ∀ Q', sys L Q' → ∃ t : List Bool → List Bool, poly t ∧ ∀ π, Q (t π) = Q' π

/-- Mapping the accepted inputs of a polynomial-time decider to one fixed string and the rejected
inputs to another is computable in polynomial time. -/
def H2 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTimeDecision D → ∀ a b : List Bool,
    Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => if D x = true then a else b))

/-- Replacing the inputs on which a polynomial-time decider returns `b` by a fixed string, and
leaving the other inputs unchanged, is computable in polynomial time. -/
def H3 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTimeDecision D → ∀ (b : Bool) (a : List Bool),
    Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => if D x = b then a else x))

/-- The verifier that tests whether the input is empty (compared with `b`) and accepts only the
empty witness is polynomial-time. -/
def H4 : Prop :=
  ∀ b : Bool, IsPolyTimeVerifier (fun xw : List Bool × List Bool => (xw.1.isEmpty == b) && xw.2.isEmpty)

/-- The language `{x | x.isEmpty = b}` has a verifier with a unique (empty) witness. -/
lemma lang_up (h4 : H4) (b : Bool) :
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTimeVerifier V ∧
      ∀ x : List Bool, ((x.isEmpty == b) = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
        ∀ w w' : List Bool, V (x, w) = true → V (x, w') = true → w = w' := by
  refine ⟨0, fun xw : List Bool × List Bool => (xw.1.isEmpty == b) && xw.2.isEmpty, h4 b,
    fun x => ⟨⟨fun hx => ⟨[], by simp, by simp [hx]⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨w, _, hw⟩
    simp only [Bool.and_eq_true] at hw
    exact hw.1
  · intro w w' hw hw'
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hw hw'
    rw [hw.2, hw'.2]

/-- The language `{x | x.isEmpty = b}` is in `NPClass`. -/
lemma lang_np (h4 : H4) (b : Bool) : (fun x : List Bool => x.isEmpty == b) ∈ NPClass := by
  obtain ⟨p, V, hV, h⟩ := lang_up h4 b
  exact ⟨p, V, hV, fun x => (h x).1⟩

/-- Negating `x.isEmpty == b` is comparing with `!b`. -/
lemma lang_not (b : Bool) :
    (fun x : List Bool => !(x.isEmpty == b)) = (fun x : List Bool => x.isEmpty == !b) := by
  funext x
  cases x.isEmpty <;> cases b <;> rfl

/-- A language that is decided in polynomial time and has a member has a p-optimal proof system,
given the replacement map of `H3`. -/
lemma p_optimal (L D : List Bool → Bool) (b : Bool) (a : List Bool)
    (hD : ∀ y, D y = b ↔ L y = false) (ha : L a = true)
    (hQ : Nonempty (TM2ComputableInPolyTime id id
      (fun x : List Bool => if D x = b then a else x))) :
    ∃ Q : List Bool → List Bool, (Nonempty (TM2ComputableInPolyTime id id Q) ∧
      ∀ y, L y = true ↔ ∃ π, Q π = y) ∧
      ∀ Q' : List Bool → List Bool, (Nonempty (TM2ComputableInPolyTime id id Q') ∧
        ∀ y, L y = true ↔ ∃ π, Q' π = y) →
        ∃ t : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id t) ∧
          ∀ π, Q (t π) = Q' π := by
  have fix : ∀ y, L y = true → (if D y = b then a else y) = y := by
    intro y hy
    have : ¬ D y = b := by rw [hD, hy]; simp
    simp [this]
  refine ⟨fun x => if D x = b then a else x, ⟨hQ, fun y => ⟨fun hy => ⟨y, fix y hy⟩, ?_⟩⟩,
    fun Q' hQ' => ⟨Q', hQ'.1, fun π => ?_⟩⟩
  · rintro ⟨π, rfl⟩
    by_cases h : D π = b
    · simp only [h, if_true]
      exact ha
    · simp only [h, if_false]
      cases hπ : L π
      · exact absurd ((hD π).2 hπ) h
      · rfl
  · exact fix (Q' π) ((hQ'.2 _).2 ⟨π, rfl⟩)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_p_vs_np.main := by
  intro h1 h2 h3 h4 same
  have toP : ∀ L : List Bool → Bool, L ∈ NPClass → IsPolyTimeDecision L := fun L hL => by
    rw [← same] at hL
    exact hL
  -- `A = {[]}` and `B = {x | x ≠ []}`.
  have hA := lang_np h4 true
  have hB := lang_np h4 false
  have hA' : (fun x : List Bool => !(x.isEmpty == true)) ∈ NPClass := by
    rw [lang_not]; exact hB
  have hB' : (fun x : List Bool => !(x.isEmpty == false)) ∈ NPClass := by
    rw [lang_not]; exact hA
  have disjAB : ∀ x : List Bool, (x.isEmpty == true) = false ∨ (x.isEmpty == false) = false := by
    intro x
    cases x.isEmpty <;> simp
  -- The reduction of a polynomial-time `D` to `A`, sending accepted inputs to `[]`.
  have red : ∀ D : List Bool → Bool, IsPolyTimeDecision D →
      ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
        ∀ x, (D x = true → (f x).isEmpty == true) ∧ (D x = false → (f x).isEmpty == false) := by
    intro D hD
    refine ⟨_, h2 D hD [] [true], fun x => ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩
  -- Reductions of a pair `(C, D)` given a decider `E` of `C` (`E = C`) or of its complement.
  have pairRed : ∀ C D E : List Bool → Bool, IsPolyTimeDecision E →
      (∀ x, C x = false ∨ D x = false) → ∀ e : Bool, (∀ x, E x = (C x == e)) →
      ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧ ∀ x,
        (C x = true → (f x).isEmpty == true) ∧ (D x = true → (f x).isEmpty == false) := by
    intro C D E hE hCD e hEC
    refine ⟨_, h2 E hE (if e then [] else [true]) (if e then [true] else []),
      fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [hEC, h]; cases e <;> rfl
    · have hc : C x = false := by
        rcases hCD x with h' | h'
        · exact h'
        · rw [h'] at h; exact absurd h (by simp)
      rw [hEC, hc]; cases e <;> rfl
  dsimp only [H1] at h1
  rcases h1 with h | h | h | h | ⟨L, hL, ⟨a, ha⟩, h⟩
  · -- `DisjNP`
    refine h ⟨_, _, hA, hB, disjAB, fun C D hC _ hCD => ?_⟩
    obtain ⟨f, hf, hf'⟩ := pairRed C D C (toP C hC) hCD true (fun x => by cases C x <;> rfl)
    exact ⟨f, hf, fun x => hf' x⟩
  · -- `DisjCoNP`
    refine h ⟨_, _, hA', hB', ?_, fun C D hC _ hCD => ?_⟩
    · intro x
      cases x.isEmpty <;> simp
    · obtain ⟨f, hf, hf'⟩ := pairRed C D _ (toP _ hC) hCD false (fun x => by cases C x <;> rfl)
      refine ⟨f, hf, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
      · have := (hf' x).1 hx
        cases hfx : (f x).isEmpty <;> simp_all
      · have := (hf' x).2 hx
        cases hfx : (f x).isEmpty <;> simp_all
  · -- `NP ∩ coNP`
    refine h ⟨_, ⟨hA, hA'⟩, fun C ⟨hC, _⟩ => ?_⟩
    obtain ⟨f, hf, hf'⟩ := red C (toP C hC)
    refine ⟨f, hf, fun x => ?_⟩
    cases hx : C x
    · exact ((hf' x).2 hx).symm ▸ (by cases (f x).isEmpty <;> rfl)
    · exact ((hf' x).1 hx).symm
  · -- `UP`
    refine h ⟨_, lang_up h4 true, fun C ⟨p, V, hV, hC⟩ => ?_⟩
    have hCnp : C ∈ NPClass := ⟨p, V, hV, fun x => (hC x).1⟩
    obtain ⟨f, hf, hf'⟩ := red C (toP C hCnp)
    refine ⟨f, hf, fun x => ?_⟩
    cases hx : C x
    · exact ((hf' x).2 hx).symm ▸ (by cases (f x).isEmpty <;> rfl)
    · exact ((hf' x).1 hx).symm
  · -- generic `CON` / `SAT`
    apply h
    rcases hL with hL | hL
    · exact p_optimal L L false a (fun _ => Iff.rfl) ha (h3 L (toP L hL) false a)
    · refine p_optimal L _ true a (fun y => ?_) ha (h3 _ (toP _ hL) true a)
      cases L y <;> simp

end OMA.R_opg_p_vs_np_R9
