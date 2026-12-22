import OMAStatements.S_arxiv_2211_14482

namespace OMA.R_arxiv_2211_14482_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∃ growth : ℝ, 1 < growth ∧
    Tendsto (fun l : ℕ =>
      ({p : List (Fin (l + 1) × Fin (l + 1)) | p.Nodup ∧
        p.IsChain (fun a b =>
          ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs +
            ((a.2.val : ℤ) - (b.2.val : ℤ)).natAbs = 1) ∧
        p.head? = some (0, 0) ∧
        p.getLast? = some (Fin.last l, Fin.last l)}.ncard : ℝ) ^ (1 / (l : ℝ) ^ 2))
      atTop (𝓝 growth)

def H2 : Prop :=
  ∀ growth : ℝ, 1 < growth →
    Tendsto (fun l : ℕ =>
      ({p : List (Fin (l + 1) × Fin (l + 1)) | p.Nodup ∧
        p.IsChain (fun a b =>
          ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs +
            ((a.2.val : ℤ) - (b.2.val : ℤ)).natAbs = 1) ∧
        p.head? = some (0, 0) ∧
        p.getLast? = some (Fin.last l, Fin.last l)}.ncard : ℝ) ^ (1 / (l : ℝ) ^ 2))
      atTop (𝓝 growth) →
    ∃ linear amplitude : ℝ, 0 < linear ∧ 0 < amplitude ∧
      Tendsto (fun l : ℕ =>
        ({A : Set (Fin (2 * l) × Fin (2 * l)) | A.ncard = 2 * l ^ 2 ∧
          (∃ a ∈ A, a.1.val = 0 ∧ a.2.val = 0) ∧
          (∀ a ∈ A, ∀ b ∈ A,
            Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧
              ((x.1.val : ℤ) - (y.1.val : ℤ)).natAbs +
                ((x.2.val : ℤ) - (y.2.val : ℤ)).natAbs = 1) a b) ∧
          (∀ a ∈ Aᶜ, ∀ b ∈ Aᶜ,
            Relation.ReflTransGen (fun x y => x ∈ Aᶜ ∧ y ∈ Aᶜ ∧
              ((x.1.val : ℤ) - (y.1.val : ℤ)).natAbs +
                ((x.2.val : ℤ) - (y.2.val : ℤ)).natAbs = 1) a b)}.ncard : ℝ) /
          (growth ^ (4 * l ^ 2) * linear ^ l * (l : ℝ) ^ (3 / 4 : ℝ)))
        atTop (𝓝 amplitude)

section Helpers

private abbrev Grid' (s : ℕ) := Fin s × Fin s

private def adj' {s : ℕ} (a b : Grid' s) : Prop :=
  ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs +
    ((a.2.val : ℤ) - (b.2.val : ℤ)).natAbs = 1

private def rc' {s : ℕ} (A : Set (Grid' s)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A,
    Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ adj' x y) a b

private noncomputable def gCount' (l : ℕ) : ℕ :=
  if l = 0 then 1 else
    {A : Set (Grid' (2 * l)) | A.ncard = 2 * l ^ 2 ∧
      (∃ a ∈ A, a.1.val = 0 ∧ a.2.val = 0) ∧
      rc' A ∧ rc' Aᶜ}.ncard

private noncomputable def cwCount' (l : ℕ) : ℕ :=
  {p : List (Grid' (l + 1)) | p.Nodup ∧ p.IsChain adj' ∧
    p.head? = some (0, 0) ∧ p.getLast? = some (Fin.last l, Fin.last l)}.ncard

private theorem growth_unique {g1 g2 : ℝ}
    (h1 : Tendsto (fun l : ℕ => (cwCount' l : ℝ) ^ (1 / (l : ℝ) ^ 2)) atTop (𝓝 g1))
    (h2 : Tendsto (fun l : ℕ => (cwCount' l : ℝ) ^ (1 / (l : ℝ) ^ 2)) atTop (𝓝 g2)) :
    g1 = g2 :=
  tendsto_nhds_unique h1 h2

private theorem cwCount'_zero : cwCount' 0 = 1 := by
  have hset :
      {p : List (Grid' 1) | p.Nodup ∧ p.IsChain adj' ∧
        p.head? = some (0, 0) ∧ p.getLast? = some (Fin.last 0, Fin.last 0)} =
      {[(0, 0)]} := by
    ext p
    constructor
    · intro ⟨hnd, _, hhead, _⟩
      cases p with
      | nil => simp at hhead
      | cons x xs =>
        have hx : x = ((0 : Fin 1), (0 : Fin 1)) := by
          simpa using hhead
        subst hx
        cases xs with
        | nil => simp
        | cons y ys =>
          have hy : y = ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim _ _
          subst hy
          simp at hnd
    · intro hp
      subst hp
      refine ⟨by simp, by simp, by simp, by simp [Fin.last]⟩
  unfold cwCount'
  rw [hset]
  simp

private theorem gCount'_zero : gCount' 0 = 1 := by
  simp [gCount']

private theorem gCount'_eq_of_pos {l : ℕ} (hl : 1 ≤ l) :
    gCount' l =
      {A : Set (Grid' (2 * l)) | A.ncard = 2 * l ^ 2 ∧
        (∃ a ∈ A, a.1.val = 0 ∧ a.2.val = 0) ∧
        rc' A ∧ rc' Aᶜ}.ncard := by
  unfold gCount'
  have hne : l ≠ 0 := by omega
  rw [if_neg hne]

private theorem eventually_ratio_eq (growth linear : ℝ) :
    (fun l : ℕ =>
      ({A : Set (Grid' (2 * l)) | A.ncard = 2 * l ^ 2 ∧
        (∃ a ∈ A, a.1.val = 0 ∧ a.2.val = 0) ∧
        rc' A ∧ rc' Aᶜ}.ncard : ℝ) /
        (growth ^ (4 * l ^ 2) * linear ^ l * (l : ℝ) ^ (3 / 4 : ℝ))) =ᶠ[atTop]
    (fun l : ℕ =>
      (gCount' l : ℝ) /
        (growth ^ (4 * l ^ 2) * linear ^ l * (l : ℝ) ^ (3 / 4 : ℝ))) := by
  filter_upwards [eventually_ge_atTop 1] with l hl
  rw [gCount'_eq_of_pos hl]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2211_14482.main := by
  intro h1 h2
  rcases h1 with ⟨growth, hgrowth, htw⟩
  rcases h2 growth hgrowth htw with ⟨linear, amplitude, hlinear, hamplitude, htg⟩
  change ∃ growth linear amplitude : ℝ, 1 < growth ∧ 0 < linear ∧ 0 < amplitude ∧
    Tendsto (fun l : ℕ => (cwCount' l : ℝ) ^ (1 / (l : ℝ) ^ 2))
      atTop (𝓝 growth) ∧
    Tendsto (fun l : ℕ => (gCount' l : ℝ) /
      (growth ^ (4 * l ^ 2) * linear ^ l * (l : ℝ) ^ (3 / 4 : ℝ)))
      atTop (𝓝 amplitude)
  refine ⟨growth, linear, amplitude, hgrowth, hlinear, hamplitude, htw, ?_⟩
  exact htg.congr' (eventually_ratio_eq growth linear)

end OMA.R_arxiv_2211_14482_R1
