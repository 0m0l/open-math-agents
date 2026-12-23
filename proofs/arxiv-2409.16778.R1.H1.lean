import OMAReductions.R_arxiv_2409_16778_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin

-- Step arxiv-2409.16778.R1.H1
-- Credit: @pmaster

/-!
# A singleton edge color on every four- and five-clique

We iterate Fredy Yip's amalgamation with the constant auxiliary coloring
(arXiv:2409.16778, Propositions 2.6 and 2.7). Write a vertex as a prefix and
one base-q digit. For different prefixes retain the old color and the order
of the two digits. For equal prefixes store the pair of digits itself.
There are at most 3m + q² colors if the old palette has size m.

The local checks below use the lexicographic order of edges on a sorted
clique. A string such as 00112 describes its ordered prefix fibers: the
first two prefixes coincide, then the next two, then a singleton. An edge
inside a fiber can only repeat at the same pair of digits in another fiber.
In the rectangle case the two diagonals have opposite signs. With a fifth
vertex in a third fiber, the three prefix edges cannot all have one color.

The base q is fixed after choosing ε. With q = 4^D and Dε ≥ 2, the factor
4 per appended digit and the initial q² are absorbed by n^ε.
-/

namespace CliqueLift

open OMA.S_arxiv_2409_16778

private def Single {C : Type} {k : ℕ} (f : Fin k → C) : Prop :=
  ∃ i, ∀ j, f j = f i → j = i

private theorem single_refine {C D : Type} {k : ℕ} {f : Fin k → C} {g : Fin k → D}
    (h : Single f) (proj : ∀ i j, g i = g j → f i = f j) : Single g := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun j e => hi j (proj j i e)⟩

private def sign {q : ℕ} (u v : Fin q) : Fin 3 :=
  if u < v then 0 else if u = v then 1 else 2

private theorem sign_info {q : ℕ} {a b c d : Fin q} (h : sign a b = sign c d) :
    (a < b ↔ c < d) ∧ (a = b ↔ c = d) := by
  unfold sign at h
  split_ifs at h <;> omega

private abbrev Palette (q m : ℕ) := (Fin q × Fin q) ⊕ (Fin m × Fin 3)

private def merge {q m : ℕ} (c : ℕ → ℕ → Fin m) (a b : ℕ) (u v : Fin q) : Palette q m :=
  if a = b then Sum.inl (u,v) else Sum.inr (c a b,sign u v)

private noncomputable def pack (q m : ℕ) : Palette q m ≃ Fin (q*q + m*3) :=
  Fintype.equivFinOfCardEq (by simp [Palette])

-- A comparison of two merged edges either distinguishes the two kinds
-- of edge, compares digit pairs, or compares an old color and a sign.
private theorem win3_0 {C : Type} {a0 a1 a2 : C} (h1 : a1 ≠ a0) (h2 : a2 ≠ a0) : Single ![a0, a1, a2] := by
  refine ⟨0, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win3_1 {C : Type} {a0 a1 a2 : C} (h0 : a0 ≠ a1) (h2 : a2 ≠ a1) : Single ![a0, a1, a2] := by
  refine ⟨1, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win3_2 {C : Type} {a0 a1 a2 : C} (h0 : a0 ≠ a2) (h1 : a1 ≠ a2) : Single ![a0, a1, a2] := by
  refine ⟨2, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private def edges3 : Fin 3 → Fin 3 × Fin 3 := ![(0,1), (0,2), (1,2)]
private theorem edges3_valid (i : Fin 3) : (edges3 i).1 < (edges3 i).2 := by decide +revert
private theorem edges3_cover (a b : Fin 3) (h : a < b) : ∃ i, edges3 i = (a,b) := by decide +revert
private theorem expand3 {C : Type} (f : Fin 3 → C) : f = ![f 0, f 1, f 2] := by funext i; fin_cases i <;> rfl
private def Good3 {m : ℕ} (B : ℕ) (c : ℕ → ℕ → Fin m) : Prop :=
  ∀ v : Fin 3 → ℕ, StrictMono v → (∀ i, v i < B) →
    Single (fun i => c (v (edges3 i).1) (v (edges3 i).2))

private theorem win6_0 {C : Type} {a0 a1 a2 a3 a4 a5 : C} (h1 : a1 ≠ a0) (h2 : a2 ≠ a0) (h3 : a3 ≠ a0) (h4 : a4 ≠ a0) (h5 : a5 ≠ a0) : Single ![a0, a1, a2, a3, a4, a5] := by
  refine ⟨0, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win6_1 {C : Type} {a0 a1 a2 a3 a4 a5 : C} (h0 : a0 ≠ a1) (h2 : a2 ≠ a1) (h3 : a3 ≠ a1) (h4 : a4 ≠ a1) (h5 : a5 ≠ a1) : Single ![a0, a1, a2, a3, a4, a5] := by
  refine ⟨1, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win6_2 {C : Type} {a0 a1 a2 a3 a4 a5 : C} (h0 : a0 ≠ a2) (h1 : a1 ≠ a2) (h3 : a3 ≠ a2) (h4 : a4 ≠ a2) (h5 : a5 ≠ a2) : Single ![a0, a1, a2, a3, a4, a5] := by
  refine ⟨2, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win6_3 {C : Type} {a0 a1 a2 a3 a4 a5 : C} (h0 : a0 ≠ a3) (h1 : a1 ≠ a3) (h2 : a2 ≠ a3) (h4 : a4 ≠ a3) (h5 : a5 ≠ a3) : Single ![a0, a1, a2, a3, a4, a5] := by
  refine ⟨3, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win6_4 {C : Type} {a0 a1 a2 a3 a4 a5 : C} (h0 : a0 ≠ a4) (h1 : a1 ≠ a4) (h2 : a2 ≠ a4) (h3 : a3 ≠ a4) (h5 : a5 ≠ a4) : Single ![a0, a1, a2, a3, a4, a5] := by
  refine ⟨4, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win6_5 {C : Type} {a0 a1 a2 a3 a4 a5 : C} (h0 : a0 ≠ a5) (h1 : a1 ≠ a5) (h2 : a2 ≠ a5) (h3 : a3 ≠ a5) (h4 : a4 ≠ a5) : Single ![a0, a1, a2, a3, a4, a5] := by
  refine ⟨5, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private def edges4 : Fin 6 → Fin 4 × Fin 4 := ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
private theorem edges4_valid (i : Fin 6) : (edges4 i).1 < (edges4 i).2 := by decide +revert
private theorem edges4_cover (a b : Fin 4) (h : a < b) : ∃ i, edges4 i = (a,b) := by decide +revert
private theorem expand6 {C : Type} (f : Fin 6 → C) : f = ![f 0, f 1, f 2, f 3, f 4, f 5] := by funext i; fin_cases i <;> rfl
private def Good4 {m : ℕ} (B : ℕ) (c : ℕ → ℕ → Fin m) : Prop :=
  ∀ v : Fin 4 → ℕ, StrictMono v → (∀ i, v i < B) →
    Single (fun i => c (v (edges4 i).1) (v (edges4 i).2))

private theorem win10_0 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h1 : a1 ≠ a0) (h2 : a2 ≠ a0) (h3 : a3 ≠ a0) (h4 : a4 ≠ a0) (h5 : a5 ≠ a0) (h6 : a6 ≠ a0) (h7 : a7 ≠ a0) (h8 : a8 ≠ a0) (h9 : a9 ≠ a0) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨0, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_1 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a1) (h2 : a2 ≠ a1) (h3 : a3 ≠ a1) (h4 : a4 ≠ a1) (h5 : a5 ≠ a1) (h6 : a6 ≠ a1) (h7 : a7 ≠ a1) (h8 : a8 ≠ a1) (h9 : a9 ≠ a1) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨1, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_2 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a2) (h1 : a1 ≠ a2) (h3 : a3 ≠ a2) (h4 : a4 ≠ a2) (h5 : a5 ≠ a2) (h6 : a6 ≠ a2) (h7 : a7 ≠ a2) (h8 : a8 ≠ a2) (h9 : a9 ≠ a2) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨2, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_3 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a3) (h1 : a1 ≠ a3) (h2 : a2 ≠ a3) (h4 : a4 ≠ a3) (h5 : a5 ≠ a3) (h6 : a6 ≠ a3) (h7 : a7 ≠ a3) (h8 : a8 ≠ a3) (h9 : a9 ≠ a3) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨3, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_4 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a4) (h1 : a1 ≠ a4) (h2 : a2 ≠ a4) (h3 : a3 ≠ a4) (h5 : a5 ≠ a4) (h6 : a6 ≠ a4) (h7 : a7 ≠ a4) (h8 : a8 ≠ a4) (h9 : a9 ≠ a4) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨4, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_5 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a5) (h1 : a1 ≠ a5) (h2 : a2 ≠ a5) (h3 : a3 ≠ a5) (h4 : a4 ≠ a5) (h6 : a6 ≠ a5) (h7 : a7 ≠ a5) (h8 : a8 ≠ a5) (h9 : a9 ≠ a5) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨5, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_6 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a6) (h1 : a1 ≠ a6) (h2 : a2 ≠ a6) (h3 : a3 ≠ a6) (h4 : a4 ≠ a6) (h5 : a5 ≠ a6) (h7 : a7 ≠ a6) (h8 : a8 ≠ a6) (h9 : a9 ≠ a6) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨6, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_7 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a7) (h1 : a1 ≠ a7) (h2 : a2 ≠ a7) (h3 : a3 ≠ a7) (h4 : a4 ≠ a7) (h5 : a5 ≠ a7) (h6 : a6 ≠ a7) (h8 : a8 ≠ a7) (h9 : a9 ≠ a7) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨7, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_8 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a8) (h1 : a1 ≠ a8) (h2 : a2 ≠ a8) (h3 : a3 ≠ a8) (h4 : a4 ≠ a8) (h5 : a5 ≠ a8) (h6 : a6 ≠ a8) (h7 : a7 ≠ a8) (h9 : a9 ≠ a8) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨8, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private theorem win10_9 {C : Type} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : C} (h0 : a0 ≠ a9) (h1 : a1 ≠ a9) (h2 : a2 ≠ a9) (h3 : a3 ≠ a9) (h4 : a4 ≠ a9) (h5 : a5 ≠ a9) (h6 : a6 ≠ a9) (h7 : a7 ≠ a9) (h8 : a8 ≠ a9) : Single ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  refine ⟨9, ?_⟩
  intro i e
  fin_cases i <;> simp_all

private def edges5 : Fin 10 → Fin 5 × Fin 5 := ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
private theorem edges5_valid (i : Fin 10) : (edges5 i).1 < (edges5 i).2 := by decide +revert
private theorem edges5_cover (a b : Fin 5) (h : a < b) : ∃ i, edges5 i = (a,b) := by decide +revert
private theorem expand10 {C : Type} (f : Fin 10 → C) : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] := by funext i; fin_cases i <;> rfl
private def Good5 {m : ℕ} (B : ℕ) (c : ℕ → ℕ → Fin m) : Prop :=
  ∀ v : Fin 5 → ℕ, StrictMono v → (∀ i, v i < B) →
    Single (fun i => c (v (edges5 i).1) (v (edges5 i).2))

private theorem pat3_000 {q m : ℕ} (y0 y1 y2 : Fin q)
    (_s0 : y0 < y1)
    (_s1 : y1 < y2)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inl (y0,y2) : Palette q m), (Sum.inl (y1,y2) : Palette q m)] := by
  apply win3_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat3_001 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 : Fin q)
    (_s0 : y0 < y1)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b01,sign y1 y2) : Palette q m)] := by
  apply win3_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat3_011 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 : Fin q)
    (_s1 : y1 < y2)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inl (y1,y2) : Palette q m)] := by
  apply win3_2 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat4_0000 {q m : ℕ} (y0 y1 y2 y3 : Fin q)
    (_s0 : y0 < y1)
    (_s1 : y1 < y2)
    (_s2 : y2 < y3)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inl (y0,y2) : Palette q m), (Sum.inl (y0,y3) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inl (y1,y3) : Palette q m), (Sum.inl (y2,y3) : Palette q m)] := by
  apply win6_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat4_0001 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 y3 : Fin q)
    (_s0 : y0 < y1)
    (_s1 : y1 < y2)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inl (y0,y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inr (b01,sign y1 y3) : Palette q m), (Sum.inr (b01,sign y2 y3) : Palette q m)] := by
  apply win6_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat4_0011 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 y3 : Fin q)
    (_s0 : y0 < y1)
    (_s2 : y2 < y3)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inr (b01,sign y1 y2) : Palette q m), (Sum.inr (b01,sign y1 y3) : Palette q m), (Sum.inl (y2,y3) : Palette q m)] := by
  by_cases h0 : y0 < y2
  · apply win6_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
  · by_cases h1 : y1 = y3
    · apply win6_2 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
    · apply win6_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat4_0012 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 : Fin q)
    (_s0 : y0 < y1)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inr (b01,sign y1 y2) : Palette q m), (Sum.inr (b02,sign y1 y3) : Palette q m), (Sum.inr (b12,sign y2 y3) : Palette q m)] := by
  apply win6_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat4_0111 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 y3 : Fin q)
    (_s1 : y1 < y2)
    (_s2 : y2 < y3)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inl (y1,y3) : Palette q m), (Sum.inl (y2,y3) : Palette q m)] := by
  apply win6_3 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat4_0112 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 : Fin q)
    (_s1 : y1 < y2)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inr (b12,sign y1 y3) : Palette q m), (Sum.inr (b12,sign y2 y3) : Palette q m)] := by
  apply win6_3 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat4_0122 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 : Fin q)
    (_s2 : y2 < y3)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b02,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inr (b12,sign y1 y2) : Palette q m), (Sum.inr (b12,sign y1 y3) : Palette q m), (Sum.inl (y2,y3) : Palette q m)] := by
  apply win6_5 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_00000 {q m : ℕ} (y0 y1 y2 y3 y4 : Fin q)
    (_s0 : y0 < y1)
    (_s1 : y1 < y2)
    (_s2 : y2 < y3)
    (_s3 : y3 < y4)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inl (y0,y2) : Palette q m), (Sum.inl (y0,y3) : Palette q m), (Sum.inl (y0,y4) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inl (y1,y3) : Palette q m), (Sum.inl (y1,y4) : Palette q m), (Sum.inl (y2,y3) : Palette q m), (Sum.inl (y2,y4) : Palette q m), (Sum.inl (y3,y4) : Palette q m)] := by
  apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_00001 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s0 : y0 < y1)
    (_s1 : y1 < y2)
    (_s2 : y2 < y3)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inl (y0,y2) : Palette q m), (Sum.inl (y0,y3) : Palette q m), (Sum.inr (b01,sign y0 y4) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inl (y1,y3) : Palette q m), (Sum.inr (b01,sign y1 y4) : Palette q m), (Sum.inl (y2,y3) : Palette q m), (Sum.inr (b01,sign y2 y4) : Palette q m), (Sum.inr (b01,sign y3 y4) : Palette q m)] := by
  apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_00011 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s0 : y0 < y1)
    (_s1 : y1 < y2)
    (_s3 : y3 < y4)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inl (y0,y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inr (b01,sign y0 y4) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inr (b01,sign y1 y3) : Palette q m), (Sum.inr (b01,sign y1 y4) : Palette q m), (Sum.inr (b01,sign y2 y3) : Palette q m), (Sum.inr (b01,sign y2 y4) : Palette q m), (Sum.inl (y3,y4) : Palette q m)] := by
  by_cases h0 : y0 < y3
  · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
  · apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_00012 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s0 : y0 < y1)
    (_s1 : y1 < y2)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inl (y0,y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inr (b02,sign y0 y4) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inr (b01,sign y1 y3) : Palette q m), (Sum.inr (b02,sign y1 y4) : Palette q m), (Sum.inr (b01,sign y2 y3) : Palette q m), (Sum.inr (b02,sign y2 y4) : Palette q m), (Sum.inr (b12,sign y3 y4) : Palette q m)] := by
  apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_00111 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s0 : y0 < y1)
    (_s2 : y2 < y3)
    (_s3 : y3 < y4)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inr (b01,sign y0 y4) : Palette q m), (Sum.inr (b01,sign y1 y2) : Palette q m), (Sum.inr (b01,sign y1 y3) : Palette q m), (Sum.inr (b01,sign y1 y4) : Palette q m), (Sum.inl (y2,y3) : Palette q m), (Sum.inl (y2,y4) : Palette q m), (Sum.inl (y3,y4) : Palette q m)] := by
  by_cases h0 : y1 < y4
  · apply win10_8 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
  · apply win10_7 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_00112 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s0 : y0 < y1)
    (_s2 : y2 < y3)
    (hb : ¬ (b01 = b02 ∧ b02 = b12))
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inr (b02,sign y0 y4) : Palette q m), (Sum.inr (b01,sign y1 y2) : Palette q m), (Sum.inr (b01,sign y1 y3) : Palette q m), (Sum.inr (b02,sign y1 y4) : Palette q m), (Sum.inl (y2,y3) : Palette q m), (Sum.inr (b12,sign y2 y4) : Palette q m), (Sum.inr (b12,sign y3 y4) : Palette q m)] := by
  by_cases h0 : y0 < y2
  · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
  · by_cases h1 : y0 = y2
    · by_cases h2 : y1 < y3
      · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
      · by_cases h3 : y1 = y3
        · by_cases h4 : y0 < y4
          · by_cases h5 : y1 = y4
            · apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
            · by_cases h6 : y1 < y4
              · apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
              · by_cases h7 : b01 = b02
                · apply win10_8 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
                · by_cases h8 : b01 = b12
                  · apply win10_3 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
                  · apply win10_2 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
          · apply win10_2 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
        · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
    · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_00122 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s0 : y0 < y1)
    (_s3 : y3 < y4)
    (hb : ¬ (b01 = b02 ∧ b02 = b12))
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inr (b02,sign y0 y4) : Palette q m), (Sum.inr (b01,sign y1 y2) : Palette q m), (Sum.inr (b02,sign y1 y3) : Palette q m), (Sum.inr (b02,sign y1 y4) : Palette q m), (Sum.inr (b12,sign y2 y3) : Palette q m), (Sum.inr (b12,sign y2 y4) : Palette q m), (Sum.inl (y3,y4) : Palette q m)] := by
  by_cases h0 : y0 < y3
  · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
  · by_cases h1 : y0 = y3
    · by_cases h2 : y1 < y4
      · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
      · by_cases h3 : y1 = y4
        · by_cases h4 : b01 = b12
          · apply win10_3 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
          · by_cases h5 : y0 < y2
            · by_cases h6 : y1 = y2
              · by_cases h7 : b01 = b02
                · apply win10_5 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
                · apply win10_1 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
              · by_cases h7 : y1 < y2
                · by_cases h8 : b01 = b02
                  · apply win10_5 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
                  · apply win10_3 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
                · by_cases h8 : b01 = b02
                  · apply win10_7 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
                  · apply win10_1 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
            · by_cases h6 : b01 = b02
              · apply win10_3 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
              · apply win10_5 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
        · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
    · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_00123 {q m : ℕ} (b01 b02 b03 b12 b13 b23 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s0 : y0 < y1)
    : Single ![(Sum.inl (y0,y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inr (b03,sign y0 y4) : Palette q m), (Sum.inr (b01,sign y1 y2) : Palette q m), (Sum.inr (b02,sign y1 y3) : Palette q m), (Sum.inr (b03,sign y1 y4) : Palette q m), (Sum.inr (b12,sign y2 y3) : Palette q m), (Sum.inr (b13,sign y2 y4) : Palette q m), (Sum.inr (b23,sign y3 y4) : Palette q m)] := by
  apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_01111 {q m : ℕ} (b01 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s1 : y1 < y2)
    (_s2 : y2 < y3)
    (_s3 : y3 < y4)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inr (b01,sign y0 y4) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inl (y1,y3) : Palette q m), (Sum.inl (y1,y4) : Palette q m), (Sum.inl (y2,y3) : Palette q m), (Sum.inl (y2,y4) : Palette q m), (Sum.inl (y3,y4) : Palette q m)] := by
  apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_01112 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s1 : y1 < y2)
    (_s2 : y2 < y3)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b01,sign y0 y3) : Palette q m), (Sum.inr (b02,sign y0 y4) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inl (y1,y3) : Palette q m), (Sum.inr (b12,sign y1 y4) : Palette q m), (Sum.inl (y2,y3) : Palette q m), (Sum.inr (b12,sign y2 y4) : Palette q m), (Sum.inr (b12,sign y3 y4) : Palette q m)] := by
  apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_01122 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s1 : y1 < y2)
    (_s3 : y3 < y4)
    (hb : ¬ (b01 = b02 ∧ b02 = b12))
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inr (b02,sign y0 y4) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inr (b12,sign y1 y3) : Palette q m), (Sum.inr (b12,sign y1 y4) : Palette q m), (Sum.inr (b12,sign y2 y3) : Palette q m), (Sum.inr (b12,sign y2 y4) : Palette q m), (Sum.inl (y3,y4) : Palette q m)] := by
  by_cases h0 : y1 < y3
  · apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
  · by_cases h1 : y1 = y3
    · by_cases h2 : y2 < y4
      · apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
      · by_cases h3 : y2 = y4
        · by_cases h4 : y0 < y2
          · by_cases h5 : y0 = y1
            · apply win10_7 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
            · by_cases h6 : y0 < y1
              · apply win10_7 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
              · by_cases h7 : b01 = b02
                · apply win10_6 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
                · by_cases h8 : b01 = b12
                  · apply win10_2 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
                  · apply win10_0 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
          · apply win10_6 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
        · apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))
    · apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_01123 {q m : ℕ} (b01 b02 b03 b12 b13 b23 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s1 : y1 < y2)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b01,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inr (b03,sign y0 y4) : Palette q m), (Sum.inl (y1,y2) : Palette q m), (Sum.inr (b12,sign y1 y3) : Palette q m), (Sum.inr (b13,sign y1 y4) : Palette q m), (Sum.inr (b12,sign y2 y3) : Palette q m), (Sum.inr (b13,sign y2 y4) : Palette q m), (Sum.inr (b23,sign y3 y4) : Palette q m)] := by
  apply win10_4 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_01222 {q m : ℕ} (b01 b02 b12 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s2 : y2 < y3)
    (_s3 : y3 < y4)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b02,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inr (b02,sign y0 y4) : Palette q m), (Sum.inr (b12,sign y1 y2) : Palette q m), (Sum.inr (b12,sign y1 y3) : Palette q m), (Sum.inr (b12,sign y1 y4) : Palette q m), (Sum.inl (y2,y3) : Palette q m), (Sum.inl (y2,y4) : Palette q m), (Sum.inl (y3,y4) : Palette q m)] := by
  apply win10_7 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_01223 {q m : ℕ} (b01 b02 b03 b12 b13 b23 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s2 : y2 < y3)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b02,sign y0 y2) : Palette q m), (Sum.inr (b02,sign y0 y3) : Palette q m), (Sum.inr (b03,sign y0 y4) : Palette q m), (Sum.inr (b12,sign y1 y2) : Palette q m), (Sum.inr (b12,sign y1 y3) : Palette q m), (Sum.inr (b13,sign y1 y4) : Palette q m), (Sum.inl (y2,y3) : Palette q m), (Sum.inr (b23,sign y2 y4) : Palette q m), (Sum.inr (b23,sign y3 y4) : Palette q m)] := by
  apply win10_7 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))

private theorem pat5_01233 {q m : ℕ} (b01 b02 b03 b12 b13 b23 : Fin m) (y0 y1 y2 y3 y4 : Fin q)
    (_s3 : y3 < y4)
    : Single ![(Sum.inr (b01,sign y0 y1) : Palette q m), (Sum.inr (b02,sign y0 y2) : Palette q m), (Sum.inr (b03,sign y0 y3) : Palette q m), (Sum.inr (b03,sign y0 y4) : Palette q m), (Sum.inr (b12,sign y1 y2) : Palette q m), (Sum.inr (b13,sign y1 y3) : Palette q m), (Sum.inr (b13,sign y1 y4) : Palette q m), (Sum.inr (b23,sign y2 y3) : Palette q m), (Sum.inr (b23,sign y2 y4) : Palette q m), (Sum.inl (y3,y4) : Palette q m)] := by
  apply win10_9 <;> (first | (solve | simp) | (intro he; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he; first | omega | (have hs := sign_info he.2; omega)))


private theorem base_triangle {m B : ℕ} {c : ℕ → ℕ → Fin m} (h : Good3 B c)
    {a b d : ℕ} (hab : a < b) (hbd : b < d) (hd : d < B) :
    ¬ (c a b = c a d ∧ c a d = c b d) := by
  let v : Fin 3 → ℕ := ![a,b,d]
  have hv : StrictMono v := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [v, *]
  have hvb : ∀ i, v i < B := by intro i; fin_cases i <;> simp [v] <;> omega
  obtain ⟨i, hi⟩ := h v hv hvb
  rintro ⟨e, e'⟩
  have hall (j : Fin 3) : c (v (edges3 j).1) (v (edges3 j).2) = c a b := by
    fin_cases j <;> simp [edges3, v, e, e']
  have h0 := hi 0 ((hall 0).trans (hall i).symm)
  have h1 := hi 1 ((hall 1).trans (hall i).symm)
  omega

private theorem project3 {q m B : ℕ} (c : ℕ → ℕ → Fin m) (p : Fin 3 → ℕ) (y : Fin 3 → Fin q)
    (hp : Monotone p) (inside : ∀ i j, i < j → p i = p j → y i < y j)
    (pb : ∀ i, p i < B) (h : Good3 B c)
    : Single (fun i : Fin 3 => merge c (p (edges3 i).1) (p (edges3 i).2) (y (edges3 i).1) (y (edges3 i).2)) := by
  have h0 : p 0 ≤ p 1 := hp (by decide : (0:Fin 3) ≤ 1)
  have h1 : p 1 ≤ p 2 := hp (by decide : (1:Fin 3) ≤ 2)
  rcases lt_or_eq_of_le h0 with e0 | e0
  · rcases lt_or_eq_of_le h1 with e1 | e1
    · have hmono : StrictMono p := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i; fin_cases i <;> assumption
      apply single_refine (h p hmono pb)
      intro i j he
      have hi := (hmono (edges3_valid i)).ne
      have hj := (hmono (edges3_valid j)).ne
      simp only [merge, if_neg hi, if_neg hj, Sum.inr.injEq, Prod.mk.injEq] at he
      exact he.1
    · have z2 : p 2 = p 1 := by omega
      have n01 : p 0 ≠ p 1 := by omega
      rw [expand3 (fun i : Fin 3 => merge c (p (edges3 i).1) (p (edges3 i).2) (y (edges3 i).1) (y (edges3 i).2))]
      change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 1) (p 2) (y 1) (y 2)]
      simpa only [merge, z2, n01, if_pos rfl, ↓reduceIte] using pat3_011 (q := q) (m := m) (c (p 0) (p 1)) (y 0) (y 1) (y 2) (inside 1 2 (by decide) e1)
  · rcases lt_or_eq_of_le h1 with e1 | e1
    · have z1 : p 1 = p 0 := by omega
      have n02 : p 0 ≠ p 2 := by omega
      rw [expand3 (fun i : Fin 3 => merge c (p (edges3 i).1) (p (edges3 i).2) (y (edges3 i).1) (y (edges3 i).2))]
      change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 1) (p 2) (y 1) (y 2)]
      simpa only [merge, z1, n02, if_pos rfl, ↓reduceIte] using pat3_001 (q := q) (m := m) (c (p 0) (p 2)) (y 0) (y 1) (y 2) (inside 0 1 (by decide) e0)
    · have z1 : p 1 = p 0 := by omega
      have z2 : p 2 = p 0 := by omega
      rw [expand3 (fun i : Fin 3 => merge c (p (edges3 i).1) (p (edges3 i).2) (y (edges3 i).1) (y (edges3 i).2))]
      change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 1) (p 2) (y 1) (y 2)]
      simpa only [merge, z1, z2, if_pos rfl, ↓reduceIte] using pat3_000 (q := q) (m := m) (y 0) (y 1) (y 2) (inside 0 1 (by decide) e0) (inside 1 2 (by decide) e1)

private theorem project4 {q m B : ℕ} (c : ℕ → ℕ → Fin m) (p : Fin 4 → ℕ) (y : Fin 4 → Fin q)
    (hp : Monotone p) (inside : ∀ i j, i < j → p i = p j → y i < y j)
    (pb : ∀ i, p i < B) (h : Good4 B c)
    : Single (fun i : Fin 6 => merge c (p (edges4 i).1) (p (edges4 i).2) (y (edges4 i).1) (y (edges4 i).2)) := by
  have h0 : p 0 ≤ p 1 := hp (by decide : (0:Fin 4) ≤ 1)
  have h1 : p 1 ≤ p 2 := hp (by decide : (1:Fin 4) ≤ 2)
  have h2 : p 2 ≤ p 3 := hp (by decide : (2:Fin 4) ≤ 3)
  rcases lt_or_eq_of_le h0 with e0 | e0
  · rcases lt_or_eq_of_le h1 with e1 | e1
    · rcases lt_or_eq_of_le h2 with e2 | e2
      · have hmono : StrictMono p := by
          apply Fin.strictMono_iff_lt_succ.mpr
          intro i; fin_cases i <;> assumption
        apply single_refine (h p hmono pb)
        intro i j he
        have hi := (hmono (edges4_valid i)).ne
        have hj := (hmono (edges4_valid j)).ne
        simp only [merge, if_neg hi, if_neg hj, Sum.inr.injEq, Prod.mk.injEq] at he
        exact he.1
      · have z3 : p 3 = p 2 := by omega
        have n01 : p 0 ≠ p 1 := by omega
        have n02 : p 0 ≠ p 2 := by omega
        have n12 : p 1 ≠ p 2 := by omega
        rw [expand6 (fun i : Fin 6 => merge c (p (edges4 i).1) (p (edges4 i).2) (y (edges4 i).1) (y (edges4 i).2))]
        change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 2) (p 3) (y 2) (y 3)]
        simpa only [merge, z3, n01, n02, n12, if_pos rfl, ↓reduceIte] using pat4_0122 (q := q) (m := m) (c (p 0) (p 1)) (c (p 0) (p 2)) (c (p 1) (p 2)) (y 0) (y 1) (y 2) (y 3) (inside 2 3 (by decide) e2)
    · rcases lt_or_eq_of_le h2 with e2 | e2
      · have z2 : p 2 = p 1 := by omega
        have n01 : p 0 ≠ p 1 := by omega
        have n03 : p 0 ≠ p 3 := by omega
        have n13 : p 1 ≠ p 3 := by omega
        rw [expand6 (fun i : Fin 6 => merge c (p (edges4 i).1) (p (edges4 i).2) (y (edges4 i).1) (y (edges4 i).2))]
        change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 2) (p 3) (y 2) (y 3)]
        simpa only [merge, z2, n01, n03, n13, if_pos rfl, ↓reduceIte] using pat4_0112 (q := q) (m := m) (c (p 0) (p 1)) (c (p 0) (p 3)) (c (p 1) (p 3)) (y 0) (y 1) (y 2) (y 3) (inside 1 2 (by decide) e1)
      · have z2 : p 2 = p 1 := by omega
        have z3 : p 3 = p 1 := by omega
        have n01 : p 0 ≠ p 1 := by omega
        rw [expand6 (fun i : Fin 6 => merge c (p (edges4 i).1) (p (edges4 i).2) (y (edges4 i).1) (y (edges4 i).2))]
        change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 2) (p 3) (y 2) (y 3)]
        simpa only [merge, z2, z3, n01, if_pos rfl, ↓reduceIte] using pat4_0111 (q := q) (m := m) (c (p 0) (p 1)) (y 0) (y 1) (y 2) (y 3) (inside 1 2 (by decide) e1) (inside 2 3 (by decide) e2)
  · rcases lt_or_eq_of_le h1 with e1 | e1
    · rcases lt_or_eq_of_le h2 with e2 | e2
      · have z1 : p 1 = p 0 := by omega
        have n02 : p 0 ≠ p 2 := by omega
        have n03 : p 0 ≠ p 3 := by omega
        have n23 : p 2 ≠ p 3 := by omega
        rw [expand6 (fun i : Fin 6 => merge c (p (edges4 i).1) (p (edges4 i).2) (y (edges4 i).1) (y (edges4 i).2))]
        change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 2) (p 3) (y 2) (y 3)]
        simpa only [merge, z1, n02, n03, n23, if_pos rfl, ↓reduceIte] using pat4_0012 (q := q) (m := m) (c (p 0) (p 2)) (c (p 0) (p 3)) (c (p 2) (p 3)) (y 0) (y 1) (y 2) (y 3) (inside 0 1 (by decide) e0)
      · have z1 : p 1 = p 0 := by omega
        have z3 : p 3 = p 2 := by omega
        have n02 : p 0 ≠ p 2 := by omega
        rw [expand6 (fun i : Fin 6 => merge c (p (edges4 i).1) (p (edges4 i).2) (y (edges4 i).1) (y (edges4 i).2))]
        change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 2) (p 3) (y 2) (y 3)]
        simpa only [merge, z1, z3, n02, if_pos rfl, ↓reduceIte] using pat4_0011 (q := q) (m := m) (c (p 0) (p 2)) (y 0) (y 1) (y 2) (y 3) (inside 0 1 (by decide) e0) (inside 2 3 (by decide) e2)
    · rcases lt_or_eq_of_le h2 with e2 | e2
      · have z1 : p 1 = p 0 := by omega
        have z2 : p 2 = p 0 := by omega
        have n03 : p 0 ≠ p 3 := by omega
        rw [expand6 (fun i : Fin 6 => merge c (p (edges4 i).1) (p (edges4 i).2) (y (edges4 i).1) (y (edges4 i).2))]
        change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 2) (p 3) (y 2) (y 3)]
        simpa only [merge, z1, z2, n03, if_pos rfl, ↓reduceIte] using pat4_0001 (q := q) (m := m) (c (p 0) (p 3)) (y 0) (y 1) (y 2) (y 3) (inside 0 1 (by decide) e0) (inside 1 2 (by decide) e1)
      · have z1 : p 1 = p 0 := by omega
        have z2 : p 2 = p 0 := by omega
        have z3 : p 3 = p 0 := by omega
        rw [expand6 (fun i : Fin 6 => merge c (p (edges4 i).1) (p (edges4 i).2) (y (edges4 i).1) (y (edges4 i).2))]
        change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 2) (p 3) (y 2) (y 3)]
        simpa only [merge, z1, z2, z3, if_pos rfl, ↓reduceIte] using pat4_0000 (q := q) (m := m) (y 0) (y 1) (y 2) (y 3) (inside 0 1 (by decide) e0) (inside 1 2 (by decide) e1) (inside 2 3 (by decide) e2)

private theorem project5 {q m B : ℕ} (c : ℕ → ℕ → Fin m) (p : Fin 5 → ℕ) (y : Fin 5 → Fin q)
    (hp : Monotone p) (inside : ∀ i j, i < j → p i = p j → y i < y j)
    (pb : ∀ i, p i < B) (h : Good5 B c) (htri : Good3 B c)
    : Single (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2)) := by
  have h0 : p 0 ≤ p 1 := hp (by decide : (0:Fin 5) ≤ 1)
  have h1 : p 1 ≤ p 2 := hp (by decide : (1:Fin 5) ≤ 2)
  have h2 : p 2 ≤ p 3 := hp (by decide : (2:Fin 5) ≤ 3)
  have h3 : p 3 ≤ p 4 := hp (by decide : (3:Fin 5) ≤ 4)
  rcases lt_or_eq_of_le h0 with e0 | e0
  · rcases lt_or_eq_of_le h1 with e1 | e1
    · rcases lt_or_eq_of_le h2 with e2 | e2
      · rcases lt_or_eq_of_le h3 with e3 | e3
        · have hmono : StrictMono p := by
            apply Fin.strictMono_iff_lt_succ.mpr
            intro i; fin_cases i <;> assumption
          apply single_refine (h p hmono pb)
          intro i j he
          have hi := (hmono (edges5_valid i)).ne
          have hj := (hmono (edges5_valid j)).ne
          simp only [merge, if_neg hi, if_neg hj, Sum.inr.injEq, Prod.mk.injEq] at he
          exact he.1
        · have z4 : p 4 = p 3 := by omega
          have n01 : p 0 ≠ p 1 := by omega
          have n02 : p 0 ≠ p 2 := by omega
          have n03 : p 0 ≠ p 3 := by omega
          have n12 : p 1 ≠ p 2 := by omega
          have n13 : p 1 ≠ p 3 := by omega
          have n23 : p 2 ≠ p 3 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z4, n01, n02, n03, n12, n13, n23, if_pos rfl, ↓reduceIte] using pat5_01233 (q := q) (m := m) (c (p 0) (p 1)) (c (p 0) (p 2)) (c (p 0) (p 3)) (c (p 1) (p 2)) (c (p 1) (p 3)) (c (p 2) (p 3)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 3 4 (by decide) e3)
      · rcases lt_or_eq_of_le h3 with e3 | e3
        · have z3 : p 3 = p 2 := by omega
          have n01 : p 0 ≠ p 1 := by omega
          have n02 : p 0 ≠ p 2 := by omega
          have n04 : p 0 ≠ p 4 := by omega
          have n12 : p 1 ≠ p 2 := by omega
          have n14 : p 1 ≠ p 4 := by omega
          have n24 : p 2 ≠ p 4 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z3, n01, n02, n04, n12, n14, n24, if_pos rfl, ↓reduceIte] using pat5_01223 (q := q) (m := m) (c (p 0) (p 1)) (c (p 0) (p 2)) (c (p 0) (p 4)) (c (p 1) (p 2)) (c (p 1) (p 4)) (c (p 2) (p 4)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 2 3 (by decide) e2)
        · have z3 : p 3 = p 2 := by omega
          have z4 : p 4 = p 2 := by omega
          have n01 : p 0 ≠ p 1 := by omega
          have n02 : p 0 ≠ p 2 := by omega
          have n12 : p 1 ≠ p 2 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z3, z4, n01, n02, n12, if_pos rfl, ↓reduceIte] using pat5_01222 (q := q) (m := m) (c (p 0) (p 1)) (c (p 0) (p 2)) (c (p 1) (p 2)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 2 3 (by decide) e2) (inside 3 4 (by decide) e3)
    · rcases lt_or_eq_of_le h2 with e2 | e2
      · rcases lt_or_eq_of_le h3 with e3 | e3
        · have z2 : p 2 = p 1 := by omega
          have n01 : p 0 ≠ p 1 := by omega
          have n03 : p 0 ≠ p 3 := by omega
          have n04 : p 0 ≠ p 4 := by omega
          have n13 : p 1 ≠ p 3 := by omega
          have n14 : p 1 ≠ p 4 := by omega
          have n34 : p 3 ≠ p 4 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z2, n01, n03, n04, n13, n14, n34, if_pos rfl, ↓reduceIte] using pat5_01123 (q := q) (m := m) (c (p 0) (p 1)) (c (p 0) (p 3)) (c (p 0) (p 4)) (c (p 1) (p 3)) (c (p 1) (p 4)) (c (p 3) (p 4)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 1 2 (by decide) e1)
        · have z2 : p 2 = p 1 := by omega
          have z4 : p 4 = p 3 := by omega
          have n01 : p 0 ≠ p 1 := by omega
          have n03 : p 0 ≠ p 3 := by omega
          have n13 : p 1 ≠ p 3 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z2, z4, n01, n03, n13, if_pos rfl, ↓reduceIte] using pat5_01122 (q := q) (m := m) (c (p 0) (p 1)) (c (p 0) (p 3)) (c (p 1) (p 3)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 1 2 (by decide) e1) (inside 3 4 (by decide) e3) (base_triangle htri (a := p 0) (b := p 1) (d := p 3) (by omega) (by omega) (pb 3))
      · rcases lt_or_eq_of_le h3 with e3 | e3
        · have z2 : p 2 = p 1 := by omega
          have z3 : p 3 = p 1 := by omega
          have n01 : p 0 ≠ p 1 := by omega
          have n04 : p 0 ≠ p 4 := by omega
          have n14 : p 1 ≠ p 4 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z2, z3, n01, n04, n14, if_pos rfl, ↓reduceIte] using pat5_01112 (q := q) (m := m) (c (p 0) (p 1)) (c (p 0) (p 4)) (c (p 1) (p 4)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 1 2 (by decide) e1) (inside 2 3 (by decide) e2)
        · have z2 : p 2 = p 1 := by omega
          have z3 : p 3 = p 1 := by omega
          have z4 : p 4 = p 1 := by omega
          have n01 : p 0 ≠ p 1 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z2, z3, z4, n01, if_pos rfl, ↓reduceIte] using pat5_01111 (q := q) (m := m) (c (p 0) (p 1)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 1 2 (by decide) e1) (inside 2 3 (by decide) e2) (inside 3 4 (by decide) e3)
  · rcases lt_or_eq_of_le h1 with e1 | e1
    · rcases lt_or_eq_of_le h2 with e2 | e2
      · rcases lt_or_eq_of_le h3 with e3 | e3
        · have z1 : p 1 = p 0 := by omega
          have n02 : p 0 ≠ p 2 := by omega
          have n03 : p 0 ≠ p 3 := by omega
          have n04 : p 0 ≠ p 4 := by omega
          have n23 : p 2 ≠ p 3 := by omega
          have n24 : p 2 ≠ p 4 := by omega
          have n34 : p 3 ≠ p 4 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z1, n02, n03, n04, n23, n24, n34, if_pos rfl, ↓reduceIte] using pat5_00123 (q := q) (m := m) (c (p 0) (p 2)) (c (p 0) (p 3)) (c (p 0) (p 4)) (c (p 2) (p 3)) (c (p 2) (p 4)) (c (p 3) (p 4)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 0 1 (by decide) e0)
        · have z1 : p 1 = p 0 := by omega
          have z4 : p 4 = p 3 := by omega
          have n02 : p 0 ≠ p 2 := by omega
          have n03 : p 0 ≠ p 3 := by omega
          have n23 : p 2 ≠ p 3 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z1, z4, n02, n03, n23, if_pos rfl, ↓reduceIte] using pat5_00122 (q := q) (m := m) (c (p 0) (p 2)) (c (p 0) (p 3)) (c (p 2) (p 3)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 0 1 (by decide) e0) (inside 3 4 (by decide) e3) (base_triangle htri (a := p 0) (b := p 2) (d := p 3) (by omega) (by omega) (pb 3))
      · rcases lt_or_eq_of_le h3 with e3 | e3
        · have z1 : p 1 = p 0 := by omega
          have z3 : p 3 = p 2 := by omega
          have n02 : p 0 ≠ p 2 := by omega
          have n04 : p 0 ≠ p 4 := by omega
          have n24 : p 2 ≠ p 4 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z1, z3, n02, n04, n24, if_pos rfl, ↓reduceIte] using pat5_00112 (q := q) (m := m) (c (p 0) (p 2)) (c (p 0) (p 4)) (c (p 2) (p 4)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 0 1 (by decide) e0) (inside 2 3 (by decide) e2) (base_triangle htri (a := p 0) (b := p 2) (d := p 4) (by omega) (by omega) (pb 4))
        · have z1 : p 1 = p 0 := by omega
          have z3 : p 3 = p 2 := by omega
          have z4 : p 4 = p 2 := by omega
          have n02 : p 0 ≠ p 2 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z1, z3, z4, n02, if_pos rfl, ↓reduceIte] using pat5_00111 (q := q) (m := m) (c (p 0) (p 2)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 0 1 (by decide) e0) (inside 2 3 (by decide) e2) (inside 3 4 (by decide) e3)
    · rcases lt_or_eq_of_le h2 with e2 | e2
      · rcases lt_or_eq_of_le h3 with e3 | e3
        · have z1 : p 1 = p 0 := by omega
          have z2 : p 2 = p 0 := by omega
          have n03 : p 0 ≠ p 3 := by omega
          have n04 : p 0 ≠ p 4 := by omega
          have n34 : p 3 ≠ p 4 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z1, z2, n03, n04, n34, if_pos rfl, ↓reduceIte] using pat5_00012 (q := q) (m := m) (c (p 0) (p 3)) (c (p 0) (p 4)) (c (p 3) (p 4)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 0 1 (by decide) e0) (inside 1 2 (by decide) e1)
        · have z1 : p 1 = p 0 := by omega
          have z2 : p 2 = p 0 := by omega
          have z4 : p 4 = p 3 := by omega
          have n03 : p 0 ≠ p 3 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z1, z2, z4, n03, if_pos rfl, ↓reduceIte] using pat5_00011 (q := q) (m := m) (c (p 0) (p 3)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 0 1 (by decide) e0) (inside 1 2 (by decide) e1) (inside 3 4 (by decide) e3)
      · rcases lt_or_eq_of_le h3 with e3 | e3
        · have z1 : p 1 = p 0 := by omega
          have z2 : p 2 = p 0 := by omega
          have z3 : p 3 = p 0 := by omega
          have n04 : p 0 ≠ p 4 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z1, z2, z3, n04, if_pos rfl, ↓reduceIte] using pat5_00001 (q := q) (m := m) (c (p 0) (p 4)) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 0 1 (by decide) e0) (inside 1 2 (by decide) e1) (inside 2 3 (by decide) e2)
        · have z1 : p 1 = p 0 := by omega
          have z2 : p 2 = p 0 := by omega
          have z3 : p 3 = p 0 := by omega
          have z4 : p 4 = p 0 := by omega
          rw [expand10 (fun i : Fin 10 => merge c (p (edges5 i).1) (p (edges5 i).2) (y (edges5 i).1) (y (edges5 i).2))]
          change Single ![merge c (p 0) (p 1) (y 0) (y 1), merge c (p 0) (p 2) (y 0) (y 2), merge c (p 0) (p 3) (y 0) (y 3), merge c (p 0) (p 4) (y 0) (y 4), merge c (p 1) (p 2) (y 1) (y 2), merge c (p 1) (p 3) (y 1) (y 3), merge c (p 1) (p 4) (y 1) (y 4), merge c (p 2) (p 3) (y 2) (y 3), merge c (p 2) (p 4) (y 2) (y 4), merge c (p 3) (p 4) (y 3) (y 4)]
          simpa only [merge, z1, z2, z3, z4, if_pos rfl, ↓reduceIte] using pat5_00000 (q := q) (m := m) (y 0) (y 1) (y 2) (y 3) (y 4) (inside 0 1 (by decide) e0) (inside 1 2 (by decide) e1) (inside 2 3 (by decide) e2) (inside 3 4 (by decide) e3)


private def digit (q : ℕ) (hq : 0 < q) (x : ℕ) : Fin q := ⟨x % q, Nat.mod_lt _ hq⟩

private noncomputable def addDigit {q m : ℕ} (hq : 0 < q) (c : ℕ → ℕ → Fin m)
    (x y : ℕ) : Fin (q*q+m*3) :=
  pack q m (merge c (x/q) (y/q) (digit q hq x) (digit q hq y))

private theorem digit_strict {q : ℕ} (hq : 0 < q) {a b : ℕ} (h : a < b)
    (e : a/q = b/q) : digit q hq a < digit q hq b := by
  have ha := Nat.mod_add_div a q
  have hb := Nat.mod_add_div b q
  rw [e] at ha
  change a%q < b%q
  omega

private theorem lift3 {q m B : ℕ} (hq : 0 < q) {c : ℕ → ℕ → Fin m} (h : Good3 B c)
    : Good3 (B*q) (addDigit hq c) := by
  intro v hv hb
  let p : Fin 3 → ℕ := fun i => v i / q
  let y : Fin 3 → Fin q := fun i => digit q hq (v i)
  have hp : Monotone p := fun _ _ e => Nat.div_le_div_right (hv.monotone e)
  have hi : ∀ i j, i < j → p i = p j → y i < y j := fun _ _ e => digit_strict hq (hv e)
  have hB : ∀ i, p i < B := fun i => (Nat.div_lt_iff_lt_mul hq).mpr (hb i)
  apply single_refine (project3 c p y hp hi hB h)
  intro i j e
  exact (pack q m).injective e

private theorem lift4 {q m B : ℕ} (hq : 0 < q) {c : ℕ → ℕ → Fin m} (h : Good4 B c)
    : Good4 (B*q) (addDigit hq c) := by
  intro v hv hb
  let p : Fin 4 → ℕ := fun i => v i / q
  let y : Fin 4 → Fin q := fun i => digit q hq (v i)
  have hp : Monotone p := fun _ _ e => Nat.div_le_div_right (hv.monotone e)
  have hi : ∀ i j, i < j → p i = p j → y i < y j := fun _ _ e => digit_strict hq (hv e)
  have hB : ∀ i, p i < B := fun i => (Nat.div_lt_iff_lt_mul hq).mpr (hb i)
  apply single_refine (project4 c p y hp hi hB h)
  intro i j e
  exact (pack q m).injective e

private theorem lift5 {q m B : ℕ} (hq : 0 < q) {c : ℕ → ℕ → Fin m} (h : Good5 B c) (htri : Good3 B c)
    : Good5 (B*q) (addDigit hq c) := by
  intro v hv hb
  let p : Fin 5 → ℕ := fun i => v i / q
  let y : Fin 5 → Fin q := fun i => digit q hq (v i)
  have hp : Monotone p := fun _ _ e => Nat.div_le_div_right (hv.monotone e)
  have hi : ∀ i j, i < j → p i = p j → y i < y j := fun _ _ e => digit_strict hq (hv e)
  have hB : ∀ i, p i < B := fun i => (Nat.div_lt_iff_lt_mul hq).mpr (hb i)
  apply single_refine (project5 c p y hp hi hB h htri)
  intro i j e
  exact (pack q m).injective e


private def paletteSize (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => q*q + paletteSize q k * 3

private theorem words {q : ℕ} (hq : 0 < q) (d : ℕ) :
    ∃ c : ℕ → ℕ → Fin (paletteSize q d),
      Good3 (q^d) c ∧ Good4 (q^d) c ∧ Good5 (q^d) c := by
  induction d with
  | zero =>
    refine ⟨fun _ _ => ⟨0, by simp [paletteSize]⟩, ?_, ?_, ?_⟩
    all_goals
      intro v hv hb
      have h := hv (show 0 < 1 by decide)
      have hh := hb 1
      simp only [pow_zero] at hh
      omega
  | succ d ih =>
    obtain ⟨c, h3, h4, h5⟩ := ih
    exact ⟨addDigit hq c, lift3 hq h3, lift4 hq h4, lift5 hq h5 h3⟩

private theorem palette_le {q : ℕ} (hq : 0 < q) (d : ℕ) :
    paletteSize q d ≤ q*q * 4^d := by
  induction d with
  | zero => simp only [paletteSize, pow_zero, Nat.mul_one]; exact Nat.mul_pos hq hq
  | succ d ih =>
    have hpos : 0 < 4^d := by positivity
    have hle : q*q ≤ q*q * 4^d := Nat.le_mul_of_pos_right _ hpos
    simp only [paletteSize, pow_succ]
    linarith

private theorem budget (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∃ q d : ℕ,
      0 < q ∧ n ≤ q^d ∧ (paletteSize q d : ℝ) ≤ (n : ℝ)^ε := by
  obtain ⟨D, hD⟩ := exists_nat_ge (max 1 (2/ε))
  have hD1 : (1:ℝ) ≤ D := (le_max_left _ _).trans hD
  have hD2 : (2:ℝ) ≤ (D:ℝ)*ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hD)
  have hDpos : 0 < D := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hD1)
  let q : ℕ := 4^D
  have hq : 1 < q := Nat.one_lt_pow (by omega) (by decide)
  let N := q^(2*D+1)
  have hN : 2 ≤ N := Nat.one_lt_pow (by omega) hq
  refine ⟨N, hN, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  let l := Nat.log q n
  have hl : 2*D+1 ≤ l := (Nat.le_log_iff_pow_le hq hn0).mpr hn
  have hpow : q^l ≤ n := Nat.pow_log_le_self q hn0
  refine ⟨q, l+1, by omega, (Nat.lt_pow_succ_log_self hq n).le, ?_⟩
  have hpalette : paletteSize q (l+1) ≤ 4^(2*l) := calc
    paletteSize q (l+1) ≤ q*q*4^(l+1) := palette_le (by omega) _
    _ = 4^(D+D+(l+1)) := by simp only [q, pow_add]
    _ ≤ 4^(2*l) := Nat.pow_le_pow_right (by decide) (by omega)
  have hnreal : (4:ℝ)^(D*l) ≤ (n:ℝ) := by
    rw [pow_mul]
    exact_mod_cast hpow
  calc
    (paletteSize q (l+1) : ℝ) ≤ (4:ℝ)^(2*l) := by exact_mod_cast hpalette
    _ = (4:ℝ)^((↑(2*l) : ℝ)) := (Real.rpow_natCast _ _).symm
    _ ≤ (4:ℝ)^((↑(D*l) : ℝ)*ε) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hm := mul_le_mul_of_nonneg_right hD2 (show 0 ≤ (l:ℝ) by positivity)
      linarith
    _ = ((4:ℝ)^(D*l))^ε := Real.rpow_natCast_mul (by norm_num) _ _
    _ ≤ (n:ℝ)^ε := Real.rpow_le_rpow (by positivity) hnreal hε.le


private theorem restrictClique {t k m n B : ℕ} (es : Fin k → Fin t × Fin t)
    (valid : ∀ i, (es i).1 < (es i).2)
    (cover : ∀ a b, a < b → ∃ i, es i = (a,b))
    (c : ℕ → ℕ → Fin m) (hn : n ≤ B)
    (h : ∀ v : Fin t → ℕ, StrictMono v → (∀ i, v i < B) →
      Single (fun i => c (v (es i).1) (v (es i).2))) :
    UniqueOnCliques t (fun x y : Fin n => c x.val y.val) := by
  intro S hS
  let e := S.orderEmbOfFin hS
  let v : Fin t → ℕ := fun i => (e i).val
  have hv : StrictMono v := fun _ _ hij => e.strictMono hij
  have hvB : ∀ i, v i < B := fun i => (e i).isLt.trans_le hn
  obtain ⟨i, hi⟩ := h v hv hvB
  refine ⟨e (es i).1, S.orderEmbOfFin_mem hS _, e (es i).2, S.orderEmbOfFin_mem hS _,
    e.strictMono (valid i), ?_⟩
  have pre (x : Fin n) (hx : x ∈ S) : ∃ a, e a = x := by
    change x ∈ Set.range (S.orderEmbOfFin hS)
    rw [S.range_orderEmbOfFin hS]
    exact hx
  intro x hx y hy hxy hc
  obtain ⟨a, rfl⟩ := pre x hx
  obtain ⟨b, rfl⟩ := pre y hy
  obtain ⟨j, hj⟩ := cover a b (e.lt_iff_lt.mp hxy)
  have hcol : c (v (es j).1) (v (es j).2) = c (v (es i).1) (v (es i).2) := by
    rw [hj]
    exact hc
  have hji := hi j hcol
  rw [← hji, hj]
  exact ⟨rfl,rfl⟩

private theorem solvedClique : OMA.R_arxiv_2409_16778_R1.H1 := by
  intro t ht ε hε
  obtain ⟨N, hN, hbound⟩ := budget ε hε
  refine ⟨N, hN, ?_⟩
  intro n hn
  obtain ⟨q, d, hq, hnq, hm⟩ := hbound n hn
  obtain ⟨c, _, h4, h5⟩ := words hq d
  have hpos : 0 < paletteSize q d := (Nat.zero_le _).trans_lt (c 0 0).isLt
  refine ⟨paletteSize q d, hpos, hm, fun x y => c x.val y.val, ?_⟩
  rcases ht with rfl | rfl
  · exact restrictClique edges4 edges4_valid edges4_cover c hnq h4
  · exact restrictClique edges5 edges5_valid edges5_cover c hnq h5

end CliqueLift

theorem OMA.solution : OMA.R_arxiv_2409_16778_R1.H1 := CliqueLift.solvedClique
