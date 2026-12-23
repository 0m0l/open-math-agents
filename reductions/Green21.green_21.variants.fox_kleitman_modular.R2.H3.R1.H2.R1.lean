import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R2_H3_R1

/-!
An affine progression gives a finite catalogue of possible forbidden pairs.
For each index pattern, the equation fixes the ratio of a suitable pair,
independently of the progression's offset and step.
-/

open Finset

namespace OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H3_R1_H2_R1

/-- A uniform palette excluding monochromatic solutions inside short affine progressions. -/
def H1 : Prop :=
  ∀ (k B p : ℕ), 0 < k → p.Prime → ∀ u : Fin k → (ZMod p)ˣ,
    (∑ i, (u i : ZMod p)) ≠ 0 →
    ∃ col : (ZMod p)ˣ → Fin (2 * B ^ k + 1), ∀ x : Fin k → (ZMod p)ˣ,
      (∀ i j, col (x i) = col (x j)) →
      (∃ a b : ZMod p, ∃ t : Fin k → Fin B,
        ∀ i, (x i : ZMod p) = a + b * ((t i).val : ZMod p)) →
      ∑ i, (u i : ZMod p) * (x i : ZMod p) ≠ 0

/-- The remaining injective-pattern problem for tuples outside the short progressions. -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ, ∀ (k p : ℕ) (hk : 4 ≤ k), p.Prime → 2 * k ^ 2 < p →
    ∀ u : Fin k → (ZMod p)ˣ, u ⟨0, by omega⟩ = 1 →
    (∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
    (∀ m : (ZMod p)ˣ, k ^ 2 < ∑ i : Fin k, min (((m * u i : (ZMod p)ˣ) : ZMod p).val)
      (p - ((m * u i : (ZMod p)ˣ) : ZMod p).val)) →
    ∀ π : Fin k → Fin k, ∃ col : (ZMod p)ˣ → Fin (f k), ∀ y : Fin k → (ZMod p)ˣ,
      3 ≤ (univ.image π).card → Set.InjOn y (Set.range π) →
      (∀ i j, col (y (π i)) = col (y (π j))) →
      (¬ ∃ a b : ZMod p, ∃ t : Fin k → Fin (k ^ 2),
        ∀ i, (y (π i) : ZMod p) = a + b * ((t i).val : ZMod p)) →
      ∑ i, (u i : ZMod p) * (y (π i) : ZMod p) ≠ 0

theorem main : H1 → H2 → OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H3_R1.H2 := by
  classical
  rintro ap ⟨f, hf⟩
  let palette (k : ℕ) := Fin (2 * (k ^ 2) ^ k + 1) × Fin (f k)
  refine ⟨fun k => Fintype.card (palette k), ?_⟩
  intro k p hk hp hpk u hu hzero hnorm π
  have hA : (∑ i, (u i : ZMod p)) ≠ 0 := hzero univ ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨c, hc⟩ := ap k (k ^ 2) p (by omega) hp u hA
  obtain ⟨d, hd⟩ := hf k p hk hp hpk u hu hzero hnorm π
  let enc := Fintype.equivFin (palette k)
  refine ⟨fun v => enc (c v, d v), ?_⟩
  intro y hcard hinj mono
  have pairs (i j : Fin k) : (c (y (π i)), d (y (π i))) = (c (y (π j)), d (y (π j))) :=
    enc.injective (mono i j)
  by_cases progressions : ∃ a b : ZMod p, ∃ t : Fin k → Fin (k ^ 2),
      ∀ i, (y (π i) : ZMod p) = a + b * ((t i).val : ZMod p)
  · exact hc (fun i => y (π i)) (fun i j => congrArg Prod.fst (pairs i j)) progressions
  · exact hd y hcard hinj (fun i j => congrArg Prod.snd (pairs i j)) progressions

-- Adapted from the greedy coloring lemma in the merged two-value proof by csjune.
private theorem colour_neighbours {α : Type*} [Fintype α] (B : α → Finset α) (D : ℕ)
    (degree : ∀ a, (B a).card ≤ D) (loopless : ∀ a, a ∉ B a)
    (symm : ∀ a b, b ∈ B a → a ∈ B b) :
    ∃ col : α → Fin (D + 1), ∀ a b, b ∈ B a → col a ≠ col b := by
  classical
  have paint (s : Finset α) : ∃ col : α → Fin (D + 1),
      ∀ a ∈ s, ∀ b ∈ s, b ∈ B a → col a ≠ col b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert z s _ ih =>
      obtain ⟨old, proper⟩ := ih
      have spare : ∃ c : Fin (D + 1), c ∉ (B z).image old := by
        by_contra! used
        have sub : univ ⊆ (B z).image old := fun a _ => used a
        have hle := (card_le_card sub).trans (card_image_le.trans (degree z))
        simp at hle
      obtain ⟨c, hc⟩ := spare
      refine ⟨fun a => if a = z then c else old a, ?_⟩
      intro a ha b hb hab
      by_cases haz : a = z
      · subst a
        have hbz : b ≠ z := fun eq => loopless z (eq ▸ hab)
        simp only [if_true, if_neg hbz]
        exact fun eq => hc (eq ▸ mem_image_of_mem old hab)
      · by_cases hbz : b = z
        · subst b
          simp only [if_neg haz, if_true]
          exact fun eq => hc (eq ▸ mem_image_of_mem old (symm a z hab))
        · simp only [if_neg haz, if_neg hbz]
          exact proper a ((mem_insert.mp ha).resolve_left haz) b ((mem_insert.mp hb).resolve_left hbz) hab
  obtain ⟨col, hcol⟩ := paint univ
  exact ⟨col, fun a b => hcol a (mem_univ _) b (mem_univ _)⟩

set_option maxHeartbeats 1000000 in
theorem affine_progression_colouring : H1 := by
  intro k B p hk hp u hnonzero
  classical
  let : Fact p.Prime := ⟨hp⟩
  let z : Fin k := ⟨0, hk⟩
  let Pattern := Fin k → Fin B
  let A : ZMod p := ∑ i, (u i : ZMod p)
  let T (t : Pattern) : ZMod p := ∑ i, (u i : ZMod p) * ((t i).val : ZMod p)
  let C (t : Pattern) (i : Fin k) : ZMod p := A * ((t i).val : ZMod p) - T t
  have hA : A ≠ 0 := hnonzero
  let pivot (t : Pattern) : Fin k :=
    if h : ∃ i, C t i ≠ C t z then Classical.choose h else z
  let left (v : Bool × Pattern) : ZMod p :=
    if v.1 then C v.2 (pivot v.2) else C v.2 z
  let right (v : Bool × Pattern) : ZMod p :=
    if v.1 then C v.2 z else C v.2 (pivot v.2)
  let Adj (a b : (ZMod p)ˣ) : Prop :=
    a ≠ b ∧ ∃ v, left v ≠ 0 ∧ right v ≠ 0 ∧ left v * (b : ZMod p) = right v * (a : ZMod p)
  let neighbours (a : (ZMod p)ˣ) := univ.filter (Adj a)
  have hadj (a b : (ZMod p)ˣ) : b ∈ neighbours a ↔ Adj a b := by
    simp only [neighbours, mem_filter, mem_univ, true_and]
  have symm (a b : (ZMod p)ˣ) (h : b ∈ neighbours a) : a ∈ neighbours b := by
    obtain ⟨hne, ⟨rev, t⟩, hl, hr, he⟩ := (hadj a b).mp h
    refine (hadj b a).mpr ⟨hne.symm, (!rev, t), ?_⟩
    cases rev <;> simpa [left, right] using And.intro hr (And.intro hl he.symm)
  have degree (a : (ZMod p)ˣ) : (neighbours a).card ≤ 2 * B ^ k := by
    let possible (v : Bool × Pattern) : ZMod p := right v * (a : ZMod p) / left v
    have sub : ((neighbours a).image (fun b : (ZMod p)ˣ => (b : ZMod p))) ⊆ univ.image possible := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      obtain ⟨_, v, hl, _, he⟩ := (hadj a b).mp hb
      refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
      change right v * (a : ZMod p) / left v = (b : ZMod p)
      exact (div_eq_iff hl).mpr (he.symm.trans (mul_comm (left v) (b : ZMod p)))
    calc
      (neighbours a).card = ((neighbours a).image (fun b : (ZMod p)ˣ => (b : ZMod p))).card :=
        (card_image_of_injective _ Units.val_injective).symm
      _ ≤ (univ.image possible).card := card_le_card sub
      _ ≤ (univ : Finset (Bool × Pattern)).card := card_image_le
      _ = _ := by simp [Pattern, Fintype.card_fun]
  obtain ⟨col, proper⟩ := colour_neighbours neighbours (2 * B ^ k) degree
    (fun a ha => ((hadj a a).mp ha).1 rfl) symm
  refine ⟨col, ?_⟩
  rintro x mono ⟨a, b, t, hx⟩ hsum
  have hab : a * A + b * T t = 0 := calc
    _ = ∑ i, (u i : ZMod p) * (x i : ZMod p) := by
      simp only [A, T, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [hx i]
      ring
    _ = 0 := hsum
  have scaled (i : Fin k) : A * (x i : ZMod p) = b * C t i := by
    rw [hx i]
    change A * (a + b * ((t i).val : ZMod p)) =
      b * (A * ((t i).val : ZMod p) - T t)
    linear_combination hab
  have hC (i : Fin k) : C t i ≠ 0 := by
    intro hz
    have he := scaled i
    rw [hz, mul_zero] at he
    exact mul_ne_zero hA (Units.ne_zero (x i)) he
  have hb : b ≠ 0 := by
    intro hz
    have he := scaled z
    rw [hz, zero_mul] at he
    exact mul_ne_zero hA (Units.ne_zero (x z)) he
  have distinct : ∃ i, C t i ≠ C t z := by
    by_contra! constant
    have he (i : Fin k) : (x i : ZMod p) = (x z : ZMod p) := by
      apply mul_left_cancel₀ hA
      rw [scaled i, scaled z, constant i]
    have hz : A * (x z : ZMod p) = 0 := calc
      _ = ∑ i, (u i : ZMod p) * (x z : ZMod p) := by
        dsimp [A]
        rw [sum_mul]
      _ = ∑ i, (u i : ZMod p) * (x i : ZMod p) := sum_congr rfl (fun i _ => by rw [he i])
      _ = 0 := hsum
    exact mul_ne_zero hA (Units.ne_zero (x z)) hz
  have hpivot : C t (pivot t) ≠ C t z := by
    simpa only [pivot, dif_pos distinct] using Classical.choose_spec distinct
  have hpair : x z ≠ x (pivot t) := by
    intro he
    apply hpivot
    apply mul_left_cancel₀ hb
    rw [← scaled (pivot t), ← scaled z, he]
  have hratio : C t z * (x (pivot t) : ZMod p) = C t (pivot t) * (x z : ZMod p) := by
    apply mul_left_cancel₀ hA
    linear_combination C t z * (scaled (pivot t)) - C t (pivot t) * (scaled z)
  have hneigh : x (pivot t) ∈ neighbours (x z) := by
    refine (hadj _ _).mpr ⟨hpair, (false, t), ?_⟩
    simpa [left, right] using And.intro (hC z) (And.intro (hC (pivot t)) hratio)
  exact proper _ _ hneigh (mono z (pivot t))

end OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H3_R1_H2_R1
