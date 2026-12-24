import OMAStatements.S_arxiv_2404_00468
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2404_00468

def r {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : Fin k :=
  ⟨(Finset.univ.filter (fun j => x j < x i)).card, by
    have h : (Finset.univ.filter (fun j => x j < x i)) ⊂ Finset.univ := by
      rw [Finset.filter_ssubset]
      exact ⟨i, Finset.mem_univ _, lt_irrefl _⟩
    simpa using Finset.card_lt_card h⟩

lemma r_lt {k : ℕ} (x : Fin k → ℕ) (i j : Fin k) : x i < x j ↔ r x i < r x j := by
  constructor
  · intro h
    change (Finset.univ.filter (fun a => x a < x i)).card < (Finset.univ.filter (fun a => x a < x j)).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simpa using h, by simp⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      omega
  · intro h
    by_contra hc
    have : (Finset.univ.filter (fun a => x a < x j)).card ≤ (Finset.univ.filter (fun a => x a < x i)).card := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      omega
    exact absurd h (not_lt.mpr this)

def q (k : ℕ) : Quotient (otSetoid k) → (Fin k → Fin k) :=
  Quotient.lift r (fun x y (h : orderEquiv x y) => by
    funext i
    apply Fin.ext
    change (Finset.univ.filter (fun a => x a < x i)).card = (Finset.univ.filter (fun a => y a < y i)).card
    congr 1
    apply Finset.filter_congr
    intro a _
    exact h.1 a i)

lemma q_inj (k : ℕ) : Function.Injective (q k) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      intro h
      change r x = r y at h
      apply Quotient.sound
      have hl : ∀ i j, x i < x j ↔ y i < y j := by
        intro i j
        rw [r_lt x, r_lt y, h]
      refine ⟨hl, fun i j => ?_⟩
      have h1 := hl i j
      have h2 := hl j i
      omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00468.main := by
  open OMA.S_arxiv_2404_00468 in
  have p4 : ∀ (k : ℕ) (hk : 1 ≤ k) (D : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℕ)
      (E : Finset ℕ) (hE : E.Nonempty),
      IsRegressivelyRegular hk D f E hE → ∀ x ∈ cubePow E, f x ∉ I1 hk E hE x := by
    intro k hk D f E hE h x hx hI
    have hr : orderEquiv x x := ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    obtain ⟨h1, h2⟩ := hI
    rcases h.2 x hx with c | c
    · have := (c x hx x hx hr hr).2
      omega
    · have := c x hx hr
      omega
  refine ⟨?_, ?_, ?_, p4, ?_⟩
  · intro k
    refine ⟨Finite.of_injective _ (OMA_H_S.q_inj k), ?_⟩
    have := Nat.card_le_card_of_injective _ (OMA_H_S.q_inj k)
    simpa using this
  · intro k hk
    have : Finite (Quotient (OMA.S_arxiv_2404_00468.otSetoid k)) := Finite.of_injective _ (OMA_H_S.q_inj k)
    have := Fintype.ofFinite (Quotient (OMA.S_arxiv_2404_00468.otSetoid k))
    have h := Fintype.card_lt_of_injective_of_notMem _ (OMA_H_S.q_inj k)
      (b := fun _ => (⟨1, by omega⟩ : Fin k)) (by
        rintro ⟨a, ha⟩
        induction a using Quotient.inductionOn with
        | h x =>
          change OMA_H_S.r x = _ at ha
          have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
          obtain ⟨i, hi⟩ := Finite.exists_min x
          have h0 : (Finset.univ.filter (fun a => x a < x i)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro a _
            exact not_lt.mpr (hi a)
          have := congrArg Fin.val (congrFun ha i)
          change (Finset.univ.filter (fun a => x a < x i)).card = 1 at this
          rw [h0] at this
          simp at this)
    simpa [Nat.card_eq_fintype_card] using h
  · intro k hk E hE x hx
    have hm : E.min' hE ≤ OMA.S_arxiv_2404_00468.tupleMin hk x := by
      apply Finset.le_min'
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.min'_le _ _ (Fintype.mem_piFinset.mp hx i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro n h1 h2
      change n < _ at h1
      have := h2.1
      omega
    · rw [Set.disjoint_left]
      intro n h1 h2
      change n < _ at h1
      change _ ≤ n at h2
      omega
    · rw [Set.disjoint_left]
      intro n h1 h2
      have := h1.2
      change _ ≤ n at h2
      omega
    · ext n
      simp only [OMA.S_arxiv_2404_00468.I0, OMA.S_arxiv_2404_00468.I1, OMA.S_arxiv_2404_00468.I2, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      omega
  · intro k hk p hp S _ _ _ h g0 g1 g2
    obtain ⟨D, f, E, hE, hS, hc, hR⟩ := h
    refine ⟨D, f, E, hE, hS, hc, hR.1, ?_⟩
    have h1 : OMA.S_arxiv_2404_00468.hitI1 (by omega : 1 ≤ k) E hE f = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro n ⟨x, hx, rfl, hI⟩
      exact p4 k _ D f E hE hR x hx hI
    simp [OMA.S_arxiv_2404_00468.Fset, OMA.S_arxiv_2404_00468.Hset, h1]
