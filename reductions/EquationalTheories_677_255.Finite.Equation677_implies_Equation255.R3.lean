import FormalConjectures.Other.EquationalTheories_677_255

/-!
A point is marked when some left translation fixes it. The two questions ask for
one mark in each nonempty table having no proper nonempty submagma, and a
universal lower bound on the fraction of
row translations of marked inputs that remain marked. Coordinatewise powers
multiply the edge counts, so even an arbitrarily small uniform positive fraction
forces every such translation to stay marked. Equation 677 then transports a
mark to every point in three translations.

The identification of marks with the points satisfying E255 is Lemma 13.1 of
https://teorth.github.io/equational_theories/blueprint/677-chapter.html.
-/

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R3

open EquationalTheories_677_255

/-- A nonempty finite table with no proper nonempty submagma has at least
one row with a fixed point. -/
def H1 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G] [Nonempty G], Equation677 G →
    (∀ S : Set G, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
    ∃ a x : G, a ◇ x = x

/-- Among pairs consisting of a row and a marked input, a uniform positive
fraction have a marked output. The bound is independent of the table size. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    let marked := fun x : G => ∃ b : G, b ◇ x = x
    Nat.card {p : G × G // marked p.2} ≤
      C * Nat.card {p : G × G // marked p.2 ∧ marked (p.1 ◇ p.2)}

/-- A fixed pair in a submagma remains a fixed pair in the ambient magma. -/
lemma mark_from_minimal (seed : H1) (n : ℕ) : ∀ (G : Type) [Magma G] [Finite G]
    [Nonempty G], Nat.card G = n → Equation677 G → ∃ a x : G, a ◇ x = x := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G inst fin ne size law
    by_cases minimal : ∀ S : Set G, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ
    · exact seed G law minimal
    · push Not at minimal
      obtain ⟨S, occupied, closed, proper⟩ := minimal
      let : Magma S := ⟨fun a b => ⟨a.val ◇ b.val, closed _ a.property _ b.property⟩⟩
      let : Nonempty S := occupied.to_subtype
      have smaller : Nat.card S < n := by
        rw [← size]
        exact Set.ncard_lt_card proper
      have sublaw : Equation677 S := fun x y => Subtype.ext (law x.val y.val)
      obtain ⟨a, x, hx⟩ := ih _ smaller S rfl sublaw
      exact ⟨a.val, x.val, congrArg (fun z : S => z.val) hx⟩

/-- Even when slopes and intercepts depend arbitrarily on the row label,
H1 holds on a finite field. A nontranslation row can be solved for a fixed
point directly. If all rows translate, E677 makes their intercepts distinct,
so the identity translation occurs. -/
lemma affine_rows_have_a_mark {K : Type} [Field K] [Finite K] [Magma K]
    (h : Equation677 K) (rows : ∀ a : K, ∃ m b : K, ∀ x : K, a ◇ x = m * x + b) :
    ∃ a x : K, a ◇ x = x := by
  classical
  choose m b form using rows
  by_cases diff : ∃ a : K, m a ≠ 1
  · obtain ⟨a, ha⟩ := diff
    refine ⟨a, b a / (1 - m a), ?_⟩
    rw [form]
    field_simp [sub_ne_zero.mpr ha.symm]
    ring
  · push Not at diff
    have trans (a x : K) : a ◇ x = x + b a := by rw [form, diff, one_mul]
    have evaluate (a : K) : 0 = (a + b (b a) + b 0) + b a := by
      simpa only [trans, zero_add] using h 0 a
    have inj : Function.Injective b := by
      intro a a' same
      have eq := (evaluate a).symm.trans (evaluate a')
      rw [same] at eq
      exact add_right_cancel (add_right_cancel (add_right_cancel eq))
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp inj) 0
    exact ⟨a, 0, by simp [trans, ha]⟩

/-- A strict gap between two finite counts exceeds any specified factor in
an explicit positive power, including when the smaller count is zero. -/
lemma power_gap (a b C : ℕ) (h : b < a) :
    C * b ^ (C * b + 1) < a ^ (C * b + 1) := by
  by_cases hb : b = 0
  · subst b
    simpa using h
  have first_order (n : ℕ) : (b + n + 1) * b ^ n ≤ a ^ (n + 1) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      calc
        (b + (n + 1) + 1) * b ^ (n + 1) = ((b + (n + 1) + 1) * b) * b ^ n := by ring
        _ ≤ ((b + n + 1) * (b + 1)) * b ^ n :=
          Nat.mul_le_mul_right _ (by nlinarith)
        _ = ((b + n + 1) * b ^ n) * (b + 1) := by ring
        _ ≤ a ^ (n + 1) * a := Nat.mul_le_mul ih h
        _ = a ^ ((n + 1) + 1) := (pow_succ _ _).symm
  calc
    C * b ^ (C * b + 1) = (C * b) * b ^ (C * b) := by rw [pow_succ]; ac_rfl
    _ < (b + C * b + 1) * b ^ (C * b) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (Nat.pos_of_ne_zero hb) _)
    _ ≤ _ := first_order _

/-- Choosing two tuples satisfying a coordinatewise predicate is equivalent
to choosing a tuple of satisfying pairs. -/
lemma count_pairs_in_power {G : Type} (k : ℕ) (p : G → G → Prop) :
    Nat.card {u : (Fin k → G) × (Fin k → G) // ∀ i, p (u.1 i) (u.2 i)} =
      (Nat.card {v : G × G // p v.1 v.2}) ^ k := by
  let e : {u : (Fin k → G) × (Fin k → G) // ∀ i, p (u.1 i) (u.2 i)} ≃
      (Fin k → {v : G × G // p v.1 v.2}) :=
    { toFun := fun u i => ⟨(u.val.1 i, u.val.2 i), u.property i⟩
      invFun := fun f => ⟨(fun i => (f i).val.1, fun i => (f i).val.2), fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- The edge-retention estimate applied in a direct power. -/
lemma power_bound {G : Type} [Magma G] [Finite G] (h : Equation677 G)
    (C : ℕ) (estimate : ∀ (A : Type) [Magma A] [Finite A], Equation677 A →
      let P := fun x : A => ∃ b : A, b ◇ x = x
      Nat.card {p : A × A // P p.2} ≤ C * Nat.card {p : A × A // P p.2 ∧ P (p.1 ◇ p.2)})
    (k : ℕ) :
    let P := fun x : G => ∃ b : G, b ◇ x = x
    (Nat.card {p : G × G // P p.2}) ^ k ≤
      C * (Nat.card {p : G × G // P p.2 ∧ P (p.1 ◇ p.2)}) ^ k := by
  classical
  let P := fun x : G => ∃ b : G, b ◇ x = x
  let A := Fin k → G
  let : Magma A := ⟨fun a x i => a i ◇ x i⟩
  let Q := fun x : A => ∃ b : A, b ◇ x = x
  have hA : Equation677 A := fun x y => funext fun i => h (x i) (y i)
  have coord (x : A) : Q x ↔ ∀ i, P (x i) := by
    constructor
    · rintro ⟨b, hb⟩ i
      exact ⟨b i, congrFun hb i⟩
    · intro hx
      choose b hb using hx
      exact ⟨b, funext hb⟩
  have starts : Nat.card {p : A × A // Q p.2} = (Nat.card {p : G × G // P p.2}) ^ k :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun p : A × A => coord p.2)).trans
      (count_pairs_in_power k (fun _ x => P x))
  have stays : Nat.card {p : A × A // Q p.2 ∧ Q (p.1 ◇ p.2)} =
      (Nat.card {p : G × G // P p.2 ∧ P (p.1 ◇ p.2)}) ^ k := by
    have align (p : A × A) : (Q p.2 ∧ Q (p.1 ◇ p.2)) ↔
        ∀ i, P (p.2 i) ∧ P (p.1 i ◇ p.2 i) := by
      rw [coord, coord, forall_and]
      rfl
    exact (Nat.card_congr (Equiv.subtypeEquivRight align)).trans
      (count_pairs_in_power k (fun a x => P x ∧ P (a ◇ x)))
  have bound := estimate A hA
  change Nat.card {p : A × A // Q p.2} ≤ C * Nat.card {p : A × A // Q p.2 ∧ Q (p.1 ◇ p.2)} at bound
  rwa [starts, stays] at bound

/-- A uniform averaged estimate rules out even one escaping edge. -/
lemma marks_closed (bound : H2) {G : Type} [Magma G] [Finite G] (h : Equation677 G)
    (a x : G) (hx : ∃ b : G, b ◇ x = x) : ∃ b : G, b ◇ (a ◇ x) = a ◇ x := by
  classical
  let P := fun y : G => ∃ b : G, b ◇ y = y
  let Starts := {p : G × G // P p.2}
  let Stays := {p : G × G // P p.2 ∧ P (p.1 ◇ p.2)}
  obtain ⟨C, _, estimate⟩ := bound
  have le : Nat.card Starts ≤ Nat.card Stays := by
    by_contra! gap
    exact (power_gap _ _ C gap).not_ge (power_bound h C estimate (C * Nat.card Stays + 1))
  let forget : Stays → Starts := fun p => ⟨p.val, p.property.1⟩
  have injective : Function.Injective forget := fun _ _ e =>
    Subtype.ext (congrArg (fun v : Starts => v.val) e)
  obtain ⟨p, hp⟩ := (injective.bijective_of_nat_card_le le).2 ⟨(a, x), hx⟩
  have eq : p.val = (a, x) := congrArg Subtype.val hp
  have output := p.property.2
  rw [eq] at output
  exact output

/-- In a finite E677 table the label fixing a marked point is forced. -/
lemma fixer_label {G : Type} [Magma G] [Finite G] (h : Equation677 G)
    {b x : G} (hb : b ◇ x = x) : b = (x ◇ x) ◇ x := by
  have cancel (y : G) : Function.Injective (fun z : G => y ◇ z) :=
    Finite.injective_iff_surjective.mpr fun z => ⟨z ◇ ((y ◇ z) ◇ y), (h z y).symm⟩
  have step := h x b
  rw [hb] at step
  have twice : x ◇ (x ◇ b) = x := cancel b (step.symm.trans hb.symm)
  exact cancel x (cancel x (twice.trans (h x x)))

theorem main : H1 → H2 → type_of% @EquationalTheories_677_255.Finite.Equation677_implies_Equation255 := by
  intro seed bound G inst fin h x
  let : Nonempty G := ⟨x⟩
  obtain ⟨a, u, ha⟩ := mark_from_minimal seed _ G rfl h
  have hu : ∃ b : G, b ◇ u = u := ⟨a, ha⟩
  have all := marks_closed bound h u _ (marks_closed bound h x _ (marks_closed bound h (u ◇ x) u hu))
  rw [← h x u] at all
  obtain ⟨b, hb⟩ := all
  exact ((fixer_label h hb) ▸ hb).symm

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R3
