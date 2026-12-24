import OMAReductions.R_opg_kriesells_conjecture_R2
import Mathlib

namespace OMA.KriesellH1

open SimpleGraph
open scoped Classical
open OMA.S_opg_kriesells_conjecture
open OMA.R_opg_kriesells_conjecture_R2

/-!
## Section 1: Finite Multigraphs, Cut Calculus, Splitting-Off, and Steiner Packings
-/

/-- A loopless finite multigraph on `V`, encoded by edge multiplicities on `Sym2 V`. -/
structure MGraph (V : Type*) where
  wt : Sym2 V → ℕ
  loopless : ∀ v : V, wt s(v, v) = 0

section MGraphBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma MGraph.wt_symm (M : MGraph V) (u v : V) : M.wt s(u, v) = M.wt s(v, u) := by rw [Sym2.eq_swap]
def between (M : MGraph V) (A B : Finset V) : ℕ := ∑ u ∈ A, ∑ v ∈ B, M.wt s(u, v)
def cut (M : MGraph V) (S : Finset V) : ℕ := between M S Sᶜ
def mdeg (M : MGraph V) (w : V) : ℕ := ∑ u ∈ Finset.univ, M.wt s(w, u)
def twiceEdges (M : MGraph V) : ℕ := ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, M.wt s(u, v)
def mnbrs (M : MGraph V) (w : V) : Finset V := Finset.univ.filter (fun u => 0 < M.wt s(w, u))
lemma mem_mnbrs {M : MGraph V} {w u : V} : u ∈ mnbrs M w ↔ 0 < M.wt s(w, u) := by simp [mnbrs]
lemma ne_of_wt_pos {M : MGraph V} {u v : V} (h : 0 < M.wt s(u, v)) : u ≠ v := by rintro rfl; rw [M.loopless] at h; omega
lemma ne_of_mem_mnbrs {M : MGraph V} {w u : V} (h : u ∈ mnbrs M w) : u ≠ w := (ne_of_wt_pos (mem_mnbrs.mp h)).symm
lemma between_comm (M : MGraph V) (A B : Finset V) : between M A B = between M B A := by
  unfold between; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Sym2.eq_swap]
lemma cut_compl (M : MGraph V) (S : Finset V) : cut M Sᶜ = cut M S := by unfold cut; rw [compl_compl, between_comm]
lemma cut_singleton (M : MGraph V) (w : V) : cut M {w} = mdeg M w := by
  unfold cut between mdeg; rw [Finset.sum_singleton]
  have h1 : ∑ v ∈ ({w} : Finset V)ᶜ, M.wt s(w, v) + M.wt s(w, w) = ∑ v ∈ Finset.univ, M.wt s(w, v) := by
    have hcompl : ({w} : Finset V)ᶜ = Finset.univ.erase w := by ext x; simp
    rw [hcompl, Finset.sum_erase_add _ _ (Finset.mem_univ w)]
  rw [M.loopless w, add_zero] at h1; exact h1
lemma mdeg_eq_between_singleton (M : MGraph V) (w : V) : mdeg M w = between M {w} Finset.univ := by simp [mdeg, between]
lemma between_singleton_left (M : MGraph V) (w : V) (S : Finset V) : between M {w} S = ∑ u ∈ S, M.wt s(w, u) := by simp [between]
lemma mdeg_eq_sum_mnbrs (M : MGraph V) (w : V) : mdeg M w = ∑ u ∈ mnbrs M w, M.wt s(w, u) := by
  unfold mdeg; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => 0 < M.wt s(w, u))]
  have hzero : ∑ u ∈ Finset.univ.filter (fun u => ¬ 0 < M.wt s(w, u)), M.wt s(w, u) = 0 :=
    Finset.sum_eq_zero fun u hu => by rw [Finset.mem_filter] at hu; omega
  rw [hzero, add_zero]; rfl
lemma between_union_disjoint_right (M : MGraph V) (A B C : Finset V) (hBC : Disjoint B C) :
    between M A (B ∪ C) = between M A B + between M A C := by
  unfold between; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_union hBC
lemma between_union_disjoint_left (M : MGraph V) (A B C : Finset V) (hAB : Disjoint A B) :
    between M (A ∪ B) C = between M A C + between M B C := Finset.sum_union hAB
lemma between_mono_right (M : MGraph V) (A : Finset V) {B₁ B₂ : Finset V} (h : B₁ ⊆ B₂) :
    between M A B₁ ≤ between M A B₂ := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset h
lemma between_mono_left (M : MGraph V) {A₁ A₂ : Finset V} (h : A₁ ⊆ A₂) (B : Finset V) :
    between M A₁ B ≤ between M A₂ B := by rw [between_comm M A₁ B, between_comm M A₂ B]; exact between_mono_right M B h
lemma wt_le_between {M : MGraph V} {A B : Finset V} {u v : V} (hu : u ∈ A) (hv : v ∈ B) :
    M.wt s(u, v) ≤ between M A B :=
  (Finset.single_le_sum (f := fun y => M.wt s(u, y)) (fun _ _ => Nat.zero_le _) hv).trans
    (Finset.single_le_sum (f := fun x => ∑ y ∈ B, M.wt s(x, y)) (fun _ _ => Nat.zero_le _) hu)

lemma cut_eq_sum_ite (M : MGraph V) (S : Finset V) :
    cut M S = ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
      if u ∈ S ∧ v ∉ S then M.wt s(u, v) else 0 := by
  unfold cut between
  have hS : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
  calc ∑ u ∈ S, ∑ v ∈ Sᶜ, M.wt s(u, v)
      = ∑ u ∈ S, ∑ v ∈ Finset.univ, if v ∉ S then M.wt s(u, v) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext v; simp
    _ = ∑ u ∈ Finset.univ, if u ∈ S then (∑ v ∈ Finset.univ, if v ∉ S then M.wt s(u, v) else 0) else 0 := by
        rw [← Finset.sum_filter, hS]
    _ = ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, if u ∈ S ∧ v ∉ S then M.wt s(u, v) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ S <;> simp [hu]

lemma twice_cut_eq_sum_ite (M : MGraph V) (S : Finset V) :
    2 * cut M S = ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
      if (decide (u ∈ S) != decide (v ∈ S)) then M.wt s(u, v) else 0 := by
  have h1 : 2 * cut M S = cut M S + cut M Sᶜ := by rw [cut_compl]; omega
  rw [h1, cut_eq_sum_ite, cut_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

lemma between_eq_sum_ite (M : MGraph V) (A B : Finset V) :
    between M A B = ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
      if u ∈ A ∧ v ∈ B then M.wt s(u, v) else 0 := by
  unfold between
  have hA : Finset.univ.filter (fun u => u ∈ A) = A := by ext u; simp
  calc ∑ u ∈ A, ∑ v ∈ B, M.wt s(u, v)
      = ∑ u ∈ A, ∑ v ∈ Finset.univ, if v ∈ B then M.wt s(u, v) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext v; simp
    _ = ∑ u ∈ Finset.univ, if u ∈ A then (∑ v ∈ Finset.univ, if v ∈ B then M.wt s(u, v) else 0) else 0 := by
        rw [← Finset.sum_filter, hA]
    _ = ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, if u ∈ A ∧ v ∈ B then M.wt s(u, v) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ A <;> simp [hu]

/-- Exact submodularity identity for cut capacities in a multigraph. -/
lemma cut_submodular_eq (M : MGraph V) (A B : Finset V) :
    cut M A + cut M B =
      cut M (A ∩ B) + cut M (A ∪ B) + between M (A \ B) (B \ A) + between M (B \ A) (A \ B) := by
  simp only [cut_eq_sum_ite, between_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hua : u ∈ A <;> by_cases hub : u ∈ B <;>
    by_cases hva : v ∈ A <;> by_cases hvb : v ∈ B <;>
    simp [hua, hub, hva, hvb]

lemma cut_submodular (M : MGraph V) (A B : Finset V) :
    cut M A + cut M B = cut M (A ∩ B) + cut M (A ∪ B) + 2 * between M (A \ B) (B \ A) := by
  have h := cut_submodular_eq M A B
  rw [between_comm M (B \ A) (A \ B)] at h
  omega

/-- Co-submodularity (posimodularity) identity for cut capacities. -/
lemma cut_cosubmodular (M : MGraph V) (A B : Finset V) :
    cut M A + cut M B = cut M (A \ B) + cut M (B \ A) + 2 * between M (A ∩ B) (A ∪ B)ᶜ := by
  have h := cut_submodular M A Bᶜ
  rw [cut_compl M B] at h
  have h1 : A ∩ Bᶜ = A \ B := by ext x; simp
  have h2 : (A ∪ Bᶜ)ᶜ = B \ A := by ext x; simp [and_comm]
  have h3 : A \ Bᶜ = A ∩ B := by ext x; simp
  have h4 : Bᶜ \ A = (A ∪ B)ᶜ := by ext x; simp [and_comm]
  rw [← cut_compl M (A ∪ Bᶜ), h1, h2, h3, h4] at h
  exact h

/-- Disjoint union formula for cuts. -/
lemma cut_union_disjoint (M : MGraph V) {A B : Finset V} (hAB : Disjoint A B) :
    cut M (A ∪ B) + 2 * between M A B = cut M A + cut M B := by
  have h := cut_submodular M A B
  have h1 : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hAB
  have h2 : A \ B = A := Finset.sdiff_eq_self_of_disjoint hAB
  have h3 : B \ A = B := Finset.sdiff_eq_self_of_disjoint hAB.symm
  have h0 : cut M ∅ = 0 := by simp [cut, between]
  rw [h1, h2, h3, h0, zero_add] at h
  omega

/-- Adding a single vertex `w ∉ X` to `X` changes `cut M X` by `mdeg M w - 2 * between M {w} X`. -/
lemma cut_insert_eq (M : MGraph V) {X : Finset V} {w : V} (hw : w ∉ X) :
    cut M (insert w X) + 2 * between M {w} X = cut M X + mdeg M w := by
  have hdisj : Disjoint ({w} : Finset V) X := Finset.disjoint_singleton_left.mpr hw
  have hunion : ({w} : Finset V) ∪ X = insert w X := Finset.singleton_union w X
  have h := cut_union_disjoint M hdisj
  rw [hunion, cut_singleton] at h
  omega

lemma cut_erase_eq (M : MGraph V) {B : Finset V} {u : V} (hu : u ∈ B) :
    cut M B + 2 * between M {u} (B.erase u) = cut M (B.erase u) + mdeg M u := by
  have h := cut_insert_eq M (X := B.erase u) (w := u) (Finset.notMem_erase u B)
  rwa [Finset.insert_erase hu] at h

private lemma bool_three_set_ineq (ux uy uz vx vy vz : Bool) :
    (if ((ux || uy || uz) != (vx || vy || vz)) then 1 else 0) +
    (if ((ux && uy && !uz) != (vx && vy && !vz)) then 1 else 0) +
    (if ((ux && uz && !uy) != (vx && vz && !vy)) then 1 else 0) +
    (if ((uy && uz && !ux) != (vy && vz && !vx)) then 1 else 0) ≤
    (if (ux != vx) then 1 else 0) + (if (uy != vy) then 1 else 0) + (if (uz != vz) then 1 else 0) := by
  revert ux uy uz vx vy vz; decide

lemma cut_three_sets_le (M : MGraph V) (X Y Z : Finset V) :
    cut M (X ∪ Y ∪ Z) + cut M ((X ∩ Y) \ Z) + cut M ((X ∩ Z) \ Y) + cut M ((Y ∩ Z) \ X) ≤
      cut M X + cut M Y + cut M Z := by
  have h2 : 2 * cut M (X ∪ Y ∪ Z) + 2 * cut M ((X ∩ Y) \ Z) +
      2 * cut M ((X ∩ Z) \ Y) + 2 * cut M ((Y ∩ Z) \ X) ≤
      2 * cut M X + 2 * cut M Y + 2 * cut M Z := by
    simp only [twice_cut_eq_sum_ite, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have hmul := Nat.mul_le_mul_right (M.wt s(u, v))
      (bool_three_set_ineq (decide (u ∈ X)) (decide (u ∈ Y)) (decide (u ∈ Z))
        (decide (v ∈ X)) (decide (v ∈ Y)) (decide (v ∈ Z)))
    by_cases hux : u ∈ X <;> by_cases huy : u ∈ Y <;> by_cases huz : u ∈ Z <;>
      by_cases hvx : v ∈ X <;> by_cases hvy : v ∈ Y <;> by_cases hvz : v ∈ Z <;>
      simp [hux, huy, huz, hvx, hvy, hvz] at hmul ⊢
  omega

private lemma sum_ite_pair_eq (p q : V) :
    ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ, (if a = p ∧ b = q then (1 : ℕ) else 0) = 1 := by
  calc ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ, (if a = p ∧ b = q then (1 : ℕ) else 0)
      = ∑ a ∈ Finset.univ, if a = p then (∑ b ∈ Finset.univ, if b = q then (1 : ℕ) else 0) else 0 :=
        Finset.sum_congr rfl fun a _ => by by_cases ha : a = p <;> simp [ha]
    _ = 1 := by simp

lemma sum_ite_sym2_eq (x y : V) (hxy : x ≠ y) :
    ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ, (if s(a, b) = s(x, y) then (1 : ℕ) else 0) = 2 := by
  have hsplit : ∀ a b : V, (if s(a, b) = s(x, y) then (1 : ℕ) else 0) =
      (if a = x ∧ b = y then 1 else 0) + (if a = y ∧ b = x then 1 else 0) := by
    intro a b
    by_cases h1 : a = x ∧ b = y
    · have h2 : ¬ (a = y ∧ b = x) := fun h => hxy (h1.1.symm.trans h.1)
      rcases h1 with ⟨rfl, rfl⟩; simp [h2]
    · by_cases h2 : a = y ∧ b = x
      · rcases h2 with ⟨rfl, rfl⟩; simp [h1, Sym2.eq_swap]
      · have hne : s(a, b) ≠ s(x, y) := fun h => (Sym2.eq_iff.mp h).elim h1 h2
        simp [h1, h2, hne]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_ite_pair_eq]

lemma sum_ite_cut_sym2_eq (S : Finset V) (x y : V) (hxy : x ≠ y) :
    ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
      (if (a ∈ S ∧ b ∉ S) ∧ s(a, b) = s(x, y) then (1 : ℕ) else 0) =
    if (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) then 1 else 0 := by
  have hsplit : ∀ a b : V,
      (if (a ∈ S ∧ b ∉ S) ∧ s(a, b) = s(x, y) then (1 : ℕ) else 0) =
      (if (x ∈ S ∧ y ∉ S) ∧ a = x ∧ b = y then 1 else 0) +
      (if (y ∈ S ∧ x ∉ S) ∧ a = y ∧ b = x then 1 else 0) := by
    intro a b
    by_cases h1 : a = x ∧ b = y
    · have h2 : ¬ (a = y ∧ b = x) := fun h => hxy (h1.1.symm.trans h.1)
      rcases h1 with ⟨rfl, rfl⟩; by_cases hs : a ∈ S ∧ b ∉ S <;> simp [h2, hs]
    · by_cases h2 : a = y ∧ b = x
      · rcases h2 with ⟨rfl, rfl⟩; by_cases hs : a ∈ S ∧ b ∉ S <;> simp [h1, hs, Sym2.eq_swap]
      · have hne : s(a, b) ≠ s(x, y) := fun h => (Sym2.eq_iff.mp h).elim h1 h2
        simp [h1, h2, hne]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs : ∀ (P : Prop) [Decidable P] (p q : V), ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
      (if P ∧ a = p ∧ b = q then (1 : ℕ) else 0) = if P then 1 else 0 := by
    intro P _ p q; by_cases hP : P
    · simp only [hP, true_and, ↓reduceIte]; exact sum_ite_pair_eq p q
    · simp [hP]
  have h1s := hs (x ∈ S ∧ y ∉ S) x y
  have h2s := hs (y ∈ S ∧ x ∉ S) y x
  have heq1 : (∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
      if (x ∈ S ∧ y ∉ S) ∧ a = x ∧ b = y then (1 : ℕ) else 0) = if x ∈ S ∧ y ∉ S then 1 else 0 := by
    convert h1s using 2
  have heq2 : (∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
      if (y ∈ S ∧ x ∉ S) ∧ a = y ∧ b = x then (1 : ℕ) else 0) = if y ∈ S ∧ x ∉ S then 1 else 0 := by
    convert h2s using 2
  rw [heq1, heq2]
  by_cases h1 : x ∈ S ∧ y ∉ S
  · simp [h1]
  · by_cases h2 : y ∈ S ∧ x ∉ S <;> simp [h1, h2]

def IsTSep (T S : Finset V) : Prop := (S ∩ T).Nonempty ∧ (T \ S).Nonempty

lemma isTSep_compl {T S : Finset V} (h : IsTSep T S) : IsTSep T Sᶜ :=
  ⟨let ⟨y, hy⟩ := h.2; let ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
    ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hy2, hy1⟩⟩,
   let ⟨x, hx⟩ := h.1; let ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    ⟨x, Finset.mem_sdiff.mpr ⟨hx2, by simp [hx1]⟩⟩⟩

lemma isTSep_insert_nonterm {T S : Finset V} {w : V} (hw : w ∉ T) :
    IsTSep T (insert w S) ↔ IsTSep T S := by
  constructor <;> rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rw [Finset.mem_inter, Finset.mem_insert] at hx; rw [Finset.mem_sdiff, Finset.mem_insert] at hy
    refine ⟨⟨x, Finset.mem_inter.mpr ⟨hx.1.resolve_left (fun h => hw (h ▸ hx.2)), hx.2⟩⟩,
      ⟨y, Finset.mem_sdiff.mpr ⟨hy.1, fun h => hy.2 (Or.inr h)⟩⟩⟩
  · rw [Finset.mem_inter] at hx; rw [Finset.mem_sdiff] at hy
    refine ⟨⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩⟩,
      ⟨y, Finset.mem_sdiff.mpr ⟨hy.1, fun h => (Finset.mem_insert.mp h).elim (fun e => hw (e ▸ hy.1)) hy.2⟩⟩⟩

lemma isTSep_erase_nonterm {T S : Finset V} {w : V} (hw : w ∉ T) :
    IsTSep T (S.erase w) ↔ IsTSep T S := by
  by_cases hmem : w ∈ S
  · have h := isTSep_insert_nonterm (S := S.erase w) hw; rw [Finset.insert_erase hmem] at h; exact h.symm
  · rw [Finset.erase_eq_of_notMem hmem]

lemma isTSep_crossing {T X Y : Finset V} (hX : IsTSep T X) (hY : IsTSep T Y) :
    (IsTSep T (X ∩ Y) ∧ IsTSep T (X ∪ Y)) ∨ (IsTSep T (X \ Y) ∧ IsTSep T (Y \ X)) := by
  by_cases h1 : ((X ∩ Y) ∩ T).Nonempty
  · by_cases h4 : (T \ (X ∪ Y)).Nonempty
    · left
      refine ⟨⟨h1, let ⟨t, ht⟩ := hX.2; let ⟨ht1, ht2⟩ := Finset.mem_sdiff.mp ht
        ⟨t, Finset.mem_sdiff.mpr ⟨ht1, fun h => ht2 (Finset.mem_inter.mp h).1⟩⟩⟩,
        ⟨let ⟨t, ht⟩ := hX.1; let ⟨ht1, ht2⟩ := Finset.mem_inter.mp ht
          ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_union_left Y ht1, ht2⟩⟩, h4⟩⟩
    · right
      have hTsub : T ⊆ X ∪ Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h4)
      rcases hY.2 with ⟨t₂, ht₂⟩; rw [Finset.mem_sdiff] at ht₂
      have ht₂X : t₂ ∈ X := (Finset.mem_union.mp (hTsub ht₂.1)).resolve_right ht₂.2
      rcases hX.2 with ⟨t₃, ht₃⟩; rw [Finset.mem_sdiff] at ht₃
      have ht₃Y : t₃ ∈ Y := (Finset.mem_union.mp (hTsub ht₃.1)).resolve_left ht₃.2
      refine ⟨⟨⟨t₂, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht₂X, ht₂.2⟩, ht₂.1⟩⟩,
          ⟨t₃, Finset.mem_sdiff.mpr ⟨ht₃.1, fun h => ht₃.2 (Finset.mem_sdiff.mp h).1⟩⟩⟩,
        ⟨⟨t₃, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht₃Y, ht₃.2⟩, ht₃.1⟩⟩,
          ⟨t₂, Finset.mem_sdiff.mpr ⟨ht₂.1, fun h => ht₂.2 (Finset.mem_sdiff.mp h).1⟩⟩⟩⟩
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at h1
    rcases hX.1 with ⟨t₂, ht₂⟩; rw [Finset.mem_inter] at ht₂
    have ht₂nY : t₂ ∉ Y := fun hm => Finset.notMem_empty t₂ (h1 ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ht₂.1, hm⟩, ht₂.2⟩)
    rcases hY.1 with ⟨t₃, ht₃⟩; rw [Finset.mem_inter] at ht₃
    have ht₃nX : t₃ ∉ X := fun hm => Finset.notMem_empty t₃ (h1 ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hm, ht₃.1⟩, ht₃.2⟩)
    refine ⟨⟨⟨t₂, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht₂.1, ht₂nY⟩, ht₂.2⟩⟩,
        ⟨t₃, Finset.mem_sdiff.mpr ⟨ht₃.2, fun h => ht₃nX (Finset.mem_sdiff.mp h).1⟩⟩⟩,
      ⟨⟨t₃, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht₃.1, ht₃nX⟩, ht₃.2⟩⟩,
        ⟨t₂, Finset.mem_sdiff.mpr ⟨ht₂.2, fun h => ht₂nY (Finset.mem_sdiff.mp h).1⟩⟩⟩⟩

def IsTConn (M : MGraph V) (T : Finset V) (c : ℕ) : Prop := ∀ S : Finset V, IsTSep T S → c ≤ cut M S
def IsGlobalConn (M : MGraph V) (c : ℕ) : Prop := ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → c ≤ cut M S

lemma isGlobalConn_iff_isTConn_univ (M : MGraph V) (c : ℕ) : IsGlobalConn M c ↔ IsTConn M Finset.univ c :=
  ⟨fun h S hS => h S (let ⟨x, hx⟩ := hS.1; ⟨x, (Finset.mem_inter.mp hx).1⟩)
     (let ⟨y, hy⟩ := hS.2; ⟨y, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hy).2⟩),
   fun h S hS hSc => h S ⟨let ⟨x, hx⟩ := hS; ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_univ x⟩⟩,
     let ⟨y, hy⟩ := hSc; ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, Finset.mem_compl.mp hy⟩⟩⟩⟩

def HasSteinerPacking (M : MGraph V) (T : Finset V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V,
    (∀ i, ∀ x ∈ T, ∀ y ∈ T, (F i).Reachable x y) ∧
    (∀ e : Sym2 V, (Finset.univ.filter (fun i : Fin k => e ∈ (F i).edgeSet)).card ≤ M.wt e)

lemma hasSteinerPacking_zero (M : MGraph V) (T : Finset V) : HasSteinerPacking M T 0 :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ => by simp⟩

lemma hasSteinerPacking_mono {M₁ M₂ : MGraph V} {T : Finset V} {k : ℕ}
    (hle : ∀ e, M₁.wt e ≤ M₂.wt e) (h : HasSteinerPacking M₁ T k) : HasSteinerPacking M₂ T k :=
  let ⟨F, hr, hc⟩ := h; ⟨F, hr, fun e => (hc e).trans (hle e)⟩

def decEdge (M : MGraph V) (u v : V) : MGraph V where
  wt e := if e = s(u, v) then M.wt e - 1 else M.wt e
  loopless x := by by_cases h : s(x, x) = s(u, v) <;> [rw [if_pos h, M.loopless x]; rw [if_neg h, M.loopless x]]

lemma decEdge_le (M : MGraph V) (u v : V) : ∀ e, (decEdge M u v).wt e ≤ M.wt e := by
  intro e; dsimp [decEdge]; split_ifs <;> omega

lemma twiceEdges_decEdge (M : MGraph V) {u v : V} (hpos : 0 < M.wt s(u, v)) :
    twiceEdges (decEdge M u v) + 2 = twiceEdges M := by
  have huv : u ≠ v := ne_of_wt_pos hpos
  dsimp only [twiceEdges, decEdge]
  have hsum : ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
      ((if s(a, b) = s(u, v) then M.wt s(a, b) - 1 else M.wt s(a, b)) +
       (if s(a, b) = s(u, v) then 1 else 0)) =
      ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ, M.wt s(a, b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rw [h]; omega
    · omega
  simp_rw [Finset.sum_add_distrib] at hsum
  have hadd := sum_ite_sym2_eq u v huv
  omega

lemma cut_decEdge (M : MGraph V) {u v : V} (hpos : 0 < M.wt s(u, v)) (S : Finset V) :
    cut (decEdge M u v) S =
      if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then cut M S - 1 else cut M S := by
  have huv : u ≠ v := ne_of_wt_pos hpos
  simp only [cut_eq_sum_ite]
  have hdiff : ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
      ((if a ∈ S ∧ b ∉ S then (decEdge M u v).wt s(a, b) else 0) +
       (if (a ∈ S ∧ b ∉ S) ∧ s(a, b) = s(u, v) then 1 else 0)) =
      ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ, if a ∈ S ∧ b ∉ S then M.wt s(a, b) else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp [decEdge]
    by_cases h1 : a ∈ S ∧ b ∉ S
    · by_cases h2 : s(a, b) = s(u, v)
      · simp [h1, h2]; omega
      · simp [h1, h2]
    · simp [h1]
  simp_rw [Finset.sum_add_distrib] at hdiff
  rw [sum_ite_cut_sym2_eq S u v huv] at hdiff
  split_ifs at hdiff ⊢ <;> omega

/-- Splitting off two edges `(w, u)` and `(w, v)` at `w`. -/
def splitOff (M : MGraph V) (w u v : V) : MGraph V where
  wt e :=
    if u = v then
      if e = s(w, u) then M.wt e - 2 else M.wt e
    else
      if e = s(w, u) ∨ e = s(w, v) then M.wt e - 1
      else if e = s(u, v) then M.wt e + 1
      else M.wt e
  loopless x := by
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte]
      split_ifs <;> simp [M.loopless x]
    · simp only [huv, ↓reduceIte]
      split_ifs with h1 h2
      · simp [M.loopless x]
      · exfalso
        rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
      · exact M.loopless x

/-- Valid pair of edges incident to `w` for splitting off. -/
def ValidSplitPair (M : MGraph V) (w u v : V) : Prop :=
  u ≠ w ∧ v ≠ w ∧
  if u = v then 2 ≤ M.wt s(w, u) else 1 ≤ M.wt s(w, u) ∧ 1 ≤ M.wt s(w, v)

private lemma splitOff_sym2_ne {w u v : V} (huw : u ≠ w) (hvw : v ≠ w) (huv : u ≠ v) :
    s(w, u) ≠ s(w, v) ∧ s(w, u) ≠ s(u, v) ∧ s(w, v) ≠ s(u, v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact huv h2
    · exact hvw h1.symm
  · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huw h1.symm
    · exact hvw h1.symm
  · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huw h1.symm
    · exact hvw h1.symm

lemma twiceEdges_splitOff (M : MGraph V) {w u v : V} (hp : ValidSplitPair M w u v) :
    twiceEdges (splitOff M w u v) < twiceEdges M := by
  rcases hp with ⟨huw, hvw, hwt⟩
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte] at hwt
    have h1 : 0 < M.wt s(w, u) := by omega
    have h2 : 0 < (decEdge M w u).wt s(w, u) := by simp [decEdge]; omega
    have heq : splitOff M w u u = decEdge (decEdge M w u) w u := by
      cases M; simp only [splitOff, decEdge, ↓reduceIte, MGraph.mk.injEq]
      funext e; split_ifs <;> omega
    rw [heq]
    have ht1 := twiceEdges_decEdge (decEdge M w u) h2
    have ht2 := twiceEdges_decEdge M h1
    omega
  · simp only [huv, ↓reduceIte] at hwt
    rcases splitOff_sym2_ne huw hvw huv with ⟨hwu_ne_wv, hwu_ne_uv, hwv_ne_uv⟩
    have hsum : ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
        ((splitOff M w u v).wt s(a, b) +
          (if s(a, b) = s(w, u) then 1 else 0) +
          (if s(a, b) = s(w, v) then 1 else 0)) =
        ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
          (M.wt s(a, b) + (if s(a, b) = s(u, v) then 1 else 0)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp [splitOff]; simp only [huv, ↓reduceIte]
      by_cases h1 : s(a, b) = s(w, u)
      · rw [h1]; simp [hwu_ne_wv, hwu_ne_uv]; omega
      · by_cases h2 : s(a, b) = s(w, v)
        · rw [h2]; simp [hwu_ne_wv.symm, hwv_ne_uv]; omega
        · by_cases h3 : s(a, b) = s(u, v)
          · rw [h3]; simp [hwu_ne_uv.symm, hwv_ne_uv.symm]
          · simp [h1, h2, h3]
    simp_rw [Finset.sum_add_distrib] at hsum
    have c1 := sum_ite_sym2_eq w u huw.symm
    have c2 := sum_ite_sym2_eq w v hvw.symm
    have c3 := sum_ite_sym2_eq u v huv
    unfold twiceEdges; omega

/-- Exact cut formula for `splitOff M w u v` on any set `X ⊆ V` with `w ∉ X`. -/
lemma cut_splitOff (M : MGraph V) {w u v : V} (hp : ValidSplitPair M w u v)
    {X : Finset V} (hw : w ∉ X) :
    cut (splitOff M w u v) X = if u ∈ X ∧ v ∈ X then cut M X - 2 else cut M X := by
  rcases hp with ⟨huw, hvw, hwt⟩
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte] at hwt
    have heq : splitOff M w u u = decEdge (decEdge M w u) w u := by
      cases M; simp only [splitOff, decEdge, ↓reduceIte, MGraph.mk.injEq]
      funext e; split_ifs <;> omega
    rw [heq]
    have h1 : 0 < M.wt s(w, u) := by omega
    have h2 : 0 < (decEdge M w u).wt s(w, u) := by simp [decEdge]; omega
    rw [cut_decEdge (decEdge M w u) h2 X, cut_decEdge M h1 X]
    by_cases hu : u ∈ X
    · simp [hu, hw]; omega
    · simp [hu, hw]
  · simp only [huv, ↓reduceIte] at hwt
    rcases splitOff_sym2_ne huw hvw huv with ⟨hwu_ne_wv, hwu_ne_uv, hwv_ne_uv⟩
    simp only [cut_eq_sum_ite]
    have hsum : ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
        ((if a ∈ X ∧ b ∉ X then (splitOff M w u v).wt s(a, b) else 0) +
          (if (a ∈ X ∧ b ∉ X) ∧ s(a, b) = s(w, u) then 1 else 0) +
          (if (a ∈ X ∧ b ∉ X) ∧ s(a, b) = s(w, v) then 1 else 0)) =
        ∑ a ∈ Finset.univ, ∑ b ∈ Finset.univ,
          ((if a ∈ X ∧ b ∉ X then M.wt s(a, b) else 0) +
           (if (a ∈ X ∧ b ∉ X) ∧ s(a, b) = s(u, v) then 1 else 0)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp [splitOff]; simp only [huv, ↓reduceIte]
      by_cases hX : a ∈ X ∧ b ∉ X
      · simp only [hX, true_and]
        by_cases h1 : s(a, b) = s(w, u)
        · rw [h1]; simp [hwu_ne_wv, hwu_ne_uv]; omega
        · by_cases h2 : s(a, b) = s(w, v)
          · rw [h2]; simp [hwu_ne_wv.symm, hwv_ne_uv]; omega
          · by_cases h3 : s(a, b) = s(u, v)
            · rw [h3]; simp [hwu_ne_uv.symm, hwv_ne_uv.symm]
            · simp [h1, h2, h3]
      · simp [hX]
    simp_rw [Finset.sum_add_distrib] at hsum
    rw [sum_ite_cut_sym2_eq X w u huw.symm, sum_ite_cut_sym2_eq X w v hvw.symm,
      sum_ite_cut_sym2_eq X u v huv] at hsum
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv, hw] at hsum ⊢ <;> omega

/-- Lifting a `T`-connector packing across a splitting-off operation `(w, u), (w, v) → (u, v)`. -/
lemma hasSteinerPacking_of_splitOff {M : MGraph V} {T : Finset V} {k : ℕ}
    {w u v : V} (hp : ValidSplitPair M w u v)
    (hpack : HasSteinerPacking (splitOff M w u v) T k) :
    HasSteinerPacking M T k := by
  rcases hp with ⟨huw, hvw, hwt⟩
  by_cases huv : u = v
  · subst huv
    refine hasSteinerPacking_mono (fun e => ?_) hpack
    dsimp [splitOff]; simp only [↓reduceIte]; split_ifs <;> omega
  · simp only [huv, ↓reduceIte] at hwt
    rcases hpack with ⟨F, hreach, hcap⟩
    by_cases hover : (Finset.univ.filter (fun i : Fin k => s(u, v) ∈ (F i).edgeSet)).card ≤ M.wt s(u, v)
    · refine ⟨F, hreach, fun e => ?_⟩
      by_cases he : e = s(u, v)
      · rwa [he]
      · have hle : (splitOff M w u v).wt e ≤ M.wt e := by
          dsimp [splitOff]; simp only [huv, ↓reduceIte]
          split_ifs <;> omega
        exact (hcap e).trans hle
    · have hpos : 0 < (Finset.univ.filter (fun i : Fin k => s(u, v) ∈ (F i).edgeSet)).card := by omega
      rcases Finset.card_pos.mp hpos with ⟨i₀, hi₀⟩
      rw [Finset.mem_filter] at hi₀
      let F' : Fin k → SimpleGraph V := fun i =>
        if i = i₀ then
          ((F i₀).deleteEdges {s(u, v)}) ⊔ SimpleGraph.fromEdgeSet {s(w, u), s(w, v)}
        else F i
      rcases splitOff_sym2_ne huw hvw huv with ⟨_, hwu_ne_uv, hwv_ne_uv⟩
      refine ⟨F', ?_, ?_⟩
      · intro i x hx y hy
        by_cases hi : i = i₀
        · subst hi
          have hstep : ∀ {a b : V}, (F i).Adj a b → (F' i).Reachable a b := by
            intro a b hab
            by_cases he : s(a, b) = s(u, v)
            · have hwu_adj : (F' i).Adj w u := by
                simp only [F', ↓reduceIte, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
                right; exact ⟨Or.inl rfl, huw.symm⟩
              have hwv_adj : (F' i).Adj w v := by
                simp only [F', ↓reduceIte, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
                right; exact ⟨Or.inr rfl, hvw.symm⟩
              rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hwu_adj.symm.reachable.trans hwv_adj.reachable
              · exact hwv_adj.symm.reachable.trans hwu_adj.reachable
            · apply SimpleGraph.Adj.reachable
              simp only [F', ↓reduceIte, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj]
              left; exact ⟨hab, by simpa using he⟩
          have hwalk : ∀ {a b : V}, (F i).Walk a b → (F' i).Reachable a b := by
            intro a b p
            induction p with
            | nil => exact Reachable.refl _
            | cons hab _ ih => exact (hstep hab).trans ih
          rcases hreach i x hx y hy with ⟨p⟩
          exact hwalk p
        · simp only [F', hi, ↓reduceIte]
          exact hreach i x hx y hy
      · intro e
        by_cases he_uv : e = s(u, v)
        · subst he_uv
          have hcap_uv := hcap s(u, v)
          dsimp [splitOff] at hcap_uv
          simp only [huv, ↓reduceIte, hwu_ne_uv.symm, hwv_ne_uv.symm, or_self] at hcap_uv
          have hsub : Finset.univ.filter (fun i : Fin k => s(u, v) ∈ (F' i).edgeSet) ⊆
              (Finset.univ.filter (fun i : Fin k => s(u, v) ∈ (F i).edgeSet)).erase i₀ := by
            intro i hi
            rw [Finset.mem_filter] at hi
            rw [Finset.mem_erase, Finset.mem_filter]
            by_cases hii : i = i₀
            · subst hii
              exfalso
              have hmem := hi.2
              simp only [F', ↓reduceIte, SimpleGraph.edgeSet_sup, Set.mem_union,
                SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
                SimpleGraph.edgeSet_fromEdgeSet] at hmem
              rcases hmem with ⟨_, hne⟩ | ⟨hmem2, _⟩
              · simp at hne
              · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem2
                rcases hmem2 with h1 | h2
                · exact hwu_ne_uv h1.symm
                · exact hwv_ne_uv h2.symm
            · simp only [F', hii, ↓reduceIte] at hi
              exact ⟨hii, Finset.mem_univ i, hi.2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr hi₀)] at hcard
          omega
        · by_cases he_w : e = s(w, u) ∨ e = s(w, v)
          · have hcap_e := hcap e
            dsimp [splitOff] at hcap_e
            simp only [huv, ↓reduceIte, he_w] at hcap_e
            have hsub : Finset.univ.filter (fun i : Fin k => e ∈ (F' i).edgeSet) ⊆
                insert i₀ (Finset.univ.filter (fun i : Fin k => e ∈ (F i).edgeSet)) := by
              intro i hi
              rw [Finset.mem_filter] at hi
              by_cases hii : i = i₀
              · subst hii; exact Finset.mem_insert_self _ _
              · simp only [F', hii, ↓reduceIte] at hi
                exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2⟩)
            have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            rcases he_w with rfl | rfl <;> omega
          · have hcap_e := hcap e
            dsimp [splitOff] at hcap_e
            simp only [huv, ↓reduceIte, he_w, he_uv] at hcap_e
            have hsub : Finset.univ.filter (fun i : Fin k => e ∈ (F' i).edgeSet) ⊆
                Finset.univ.filter (fun i : Fin k => e ∈ (F i).edgeSet) := by
              intro i hi
              rw [Finset.mem_filter] at hi ⊢
              refine ⟨Finset.mem_univ i, ?_⟩
              by_cases hii : i = i₀
              · subst hii
                have hmem := hi.2
                simp only [F', ↓reduceIte, SimpleGraph.edgeSet_sup, Set.mem_union,
                  SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
                  SimpleGraph.edgeSet_fromEdgeSet] at hmem
                rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact h1
                · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
                  exact absurd h2 he_w
              · simpa [F', hii] using hi.2
            exact (Finset.card_le_card hsub).trans hcap_e

/-- Convert a simple graph `G` to a `{0, 1}`-valued multigraph. -/
def ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] : MGraph V where
  wt e := if e ∈ G.edgeSet then 1 else 0
  loopless v := by simp

lemma ofSimpleGraph_wt_mk (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (ofSimpleGraph G).wt s(u, v) = if G.Adj u v then 1 else 0 := by
  simp [ofSimpleGraph]

/-- Every walk from `x ∈ S` to `y ∉ S` uses an edge crossing `(S, Sᶜ)`. -/
lemma exists_crossing_edge_of_walk {G : SimpleGraph V} {S : Finset V}
    {x y : V} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a b : V, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧ s(a, b) ∈ p.edges := by
  induction p with
  | nil => exact absurd hx hy
  | @cons u w z huw q ih =>
    by_cases hw : w ∈ S
    · rcases ih hw hy with ⟨a, b, ha, hb, hab, hmem⟩
      exact ⟨a, b, ha, hb, hab, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨u, w, hx, hw, huw, List.mem_cons_self⟩

/-- `c` edge-disjoint paths between every pair of terminals imply `c`-`T`-edge-connectivity. -/
lemma isTConn_of_hasEdgeDisjointPaths {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (G : SimpleGraph V₀) [DecidableRel G.Adj]
    (T : Finset V₀) (c : ℕ)
    (hpaths : ∀ x ∈ T, ∀ y ∈ T, HasEdgeDisjointPaths G x y c) :
    IsTConn (ofSimpleGraph G) T c := by
  intro S hS
  rcases hS.1 with ⟨x, hx⟩
  rcases hS.2 with ⟨y, hy⟩
  rw [Finset.mem_inter] at hx
  rw [Finset.mem_sdiff] at hy
  rcases hpaths x hx.2 y hy.1 with ⟨P, _, hP_disj⟩
  have hcross : ∀ i : Fin c, ∃ p : V₀ × V₀, p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 ∧
      s(p.1, p.2) ∈ (P i).edges := fun i => by
    rcases exists_crossing_edge_of_walk (P i) hx.1 hy.2 with ⟨a, b, ha, hb, hab, hmem⟩
    exact ⟨(a, b), ha, hb, hab, hmem⟩
  let f : Fin c → V₀ × V₀ := fun i => Classical.choose (hcross i)
  have hf_spec : ∀ i : Fin c, (f i).1 ∈ S ∧ (f i).2 ∉ S ∧ G.Adj (f i).1 (f i).2 ∧
      s((f i).1, (f i).2) ∈ (P i).edges := fun i => Classical.choose_spec (hcross i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 := (hf_spec i).2.2.2
    have h2 := (hf_spec j).2.2.2
    rw [← hij] at h2
    exact hP_disj i j hne h1 h2
  have hcut_eq : cut (ofSimpleGraph G) S =
      ((S ×ˢ Sᶜ).filter (fun p : V₀ × V₀ => G.Adj p.1 p.2)).card := by
    unfold cut between
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ofSimpleGraph_wt_mk]
  rw [hcut_eq]
  have hsub : (Finset.univ : Finset (Fin c)).image f ⊆
      (S ×ˢ Sᶜ).filter (fun p : V₀ × V₀ => G.Adj p.1 p.2) := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨i, _, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    exact ⟨⟨(hf_spec i).1, (hf_spec i).2.1⟩, (hf_spec i).2.2.1⟩
  calc c = (Finset.univ : Finset (Fin c)).card := by simp
    _ = ((Finset.univ : Finset (Fin c)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ ((S ×ˢ Sᶜ).filter (fun p : V₀ × V₀ => G.Adj p.1 p.2)).card := Finset.card_le_card hsub

/-- Extract `k` pairwise edge-disjoint `G`-subgraph trees containing `T` from a `HasSteinerPacking`
of `ofSimpleGraph G`. -/
lemma exists_trees_of_hasSteinerPacking (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (hT : T.Nonempty) (k : ℕ)
    (hpack : HasSteinerPacking (ofSimpleGraph G) T k) :
    ∃ H : Fin k → G.Subgraph,
      (∀ i, (H i).coe.IsTree ∧ (T : Set V) ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet := by
  rcases hT with ⟨v₀, hv₀⟩
  rcases hpack with ⟨F, hreach, hcap⟩
  have hF_le : ∀ i, F i ≤ G := by
    intro i a b hab
    have hmem : s(a, b) ∈ (F i).edgeSet := hab
    have h1 : 1 ≤ (Finset.univ.filter (fun j : Fin k => s(a, b) ∈ (F j).edgeSet)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩⟩
    have h2 := h1.trans (hcap s(a, b))
    rw [ofSimpleGraph_wt_mk] at h2
    by_contra hna
    simp [hna] at h2
  have hF_disj : ∀ i j, i ≠ j → Disjoint (F i).edgeSet (F j).edgeSet := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    have hsub : ({i, j} : Finset (Fin k)) ⊆
        Finset.univ.filter (fun l : Fin k => e ∈ (F l).edgeSet) := by
      intro l hl
      rw [Finset.mem_insert, Finset.mem_singleton] at hl
      rw [Finset.mem_filter]
      rcases hl with rfl | rfl
      · exact ⟨Finset.mem_univ _, hei⟩
      · exact ⟨Finset.mem_univ _, hej⟩
    have h2 : 2 ≤ (Finset.univ.filter (fun l : Fin k => e ∈ (F l).edgeSet)).card := by
      calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hle := h2.trans (hcap e)
    dsimp [ofSimpleGraph] at hle
    split_ifs at hle <;> omega
  have hex_one : ∀ i : Fin k, ∃ Hi : G.Subgraph,
      Hi.coe.IsTree ∧ (T : Set V) ⊆ Hi.verts ∧ Hi.edgeSet ⊆ (F i).edgeSet := by
    intro i
    let C : Set V := {w : V | (F i).Reachable v₀ w}
    have hT_sub_C : (T : Set V) ⊆ C := fun u hu => hreach i v₀ hv₀ u hu
    have hconnC : ((F i).induce C).Connected := by
      have hv₀C : v₀ ∈ C := Reachable.refl v₀
      have : Nonempty ↥C := ⟨⟨v₀, hv₀C⟩⟩
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨v₀, hv₀C⟩, ?_⟩
      rintro ⟨w, ⟨p⟩⟩
      have hlift : ∀ (x y : V) (q : (F i).Walk x y) (hx : x ∈ C),
          ∃ hy : y ∈ C, ((F i).induce C).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y q
        induction q with
        | @nil a => intro ha; exact ⟨ha, Reachable.refl _⟩
        | @cons a b c hab _ ih =>
          intro ha
          have hb : b ∈ C := ha.trans hab.reachable
          rcases ih hb with ⟨hc, hrbc⟩
          exact ⟨hc, SimpleGraph.Adj.reachable (show ((F i).induce C).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) |>.trans hrbc⟩
      exact (hlift v₀ w p hv₀C).2
    rcases hconnC.exists_isTree_le with ⟨Tr, hTr_le, hTr_tree⟩
    let Hi : G.Subgraph :=
      { verts := C
        Adj := fun a b => ∃ (ha : a ∈ C) (hb : b ∈ C), Tr.Adj ⟨a, ha⟩ ⟨b, hb⟩
        adj_sub := by rintro _ _ ⟨ha, hb, hadj⟩; exact hF_le i (hTr_le hadj)
        edge_vert := by rintro _ _ ⟨ha, _, _⟩; exact ha
        symm := ⟨by rintro _ _ ⟨ha, hb, hadj⟩; exact ⟨hb, ha, hadj.symm⟩⟩ }
    have hcoe_eq : Hi.coe = Tr := by
      ext x y
      change (∃ (ha : x.1 ∈ C) (hb : y.1 ∈ C), Tr.Adj ⟨x.1, ha⟩ ⟨y.1, hb⟩) ↔ Tr.Adj x y
      exact ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨x.2, y.2, hadj⟩⟩
    refine ⟨Hi, ?_, hT_sub_C, ?_⟩
    · rw [hcoe_eq]; exact hTr_tree
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.Subgraph.mem_edgeSet] at he
        rcases he with ⟨ha, hb, hadj⟩
        exact hTr_le hadj
  let H : Fin k → G.Subgraph := fun i => Classical.choose (hex_one i)
  have hH_spec : ∀ i, (H i).coe.IsTree ∧ (T : Set V) ⊆ (H i).verts ∧ (H i).edgeSet ⊆ (F i).edgeSet :=
    fun i => Classical.choose_spec (hex_one i)
  refine ⟨H, fun i => ⟨(hH_spec i).1, (hH_spec i).2.1⟩, fun i j hij => ?_⟩
  exact Set.disjoint_of_subset (hH_spec i).2.2 (hH_spec j).2.2 (hF_disj i j hij)

end MGraphBasics

/-!
## Section 2: Nash-Williams and Tutte (1961) Spanning-Tree Packing Theorem
-/

section NashWilliamsTutte

variable {V : Type*} [Fintype V] [DecidableEq V]

private def addEdge (F : SimpleGraph V) (u v : V) : SimpleGraph V :=
  F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

private def delEdge (F : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  F.deleteEdges {e}

private lemma edgeSet_addEdge (F : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    (addEdge F u v).edgeSet = insert s(u, v) F.edgeSet := by
  ext e
  simp only [addEdge, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨rfl, _⟩)
    · exact Or.inr h
    · exact Or.inl rfl
  · rintro (rfl | h)
    · right; refine ⟨rfl, ?_⟩; simpa [Sym2.mk_isDiag_iff] using huv
    · exact Or.inl h

private lemma edgeSet_delEdge (F : SimpleGraph V) (e : Sym2 V) :
    (delEdge F e).edgeSet = F.edgeSet \ {e} := by
  simp [delEdge, SimpleGraph.edgeSet_deleteEdges]

private lemma card_edgeFinset_congr {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h; rfl

private lemma card_edgeFinset_addEdge (F : SimpleGraph V)
    {u v : V} (huv : u ≠ v) (hnot : s(u, v) ∉ F.edgeSet) :
    (addEdge F u v).edgeFinset.card = F.edgeFinset.card + 1 := by
  have heq : (addEdge F u v).edgeFinset = insert s(u, v) F.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, edgeSet_addEdge F huv, Set.mem_insert_iff]
  rw [heq, Finset.card_insert_of_notMem (by simpa using hnot)]

private lemma card_edgeFinset_delEdge (F : SimpleGraph V)
    {e : Sym2 V} (hmem : e ∈ F.edgeSet) :
    (delEdge F e).edgeFinset.card + 1 = F.edgeFinset.card := by
  have heq : (delEdge F e).edgeFinset = F.edgeFinset.erase e := by
    ext x
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, edgeSet_delEdge,
      Set.mem_sdiff, Set.mem_singleton_iff, and_comm]
  rw [heq, Finset.card_erase_add_one (by simpa using hmem)]

/-- If `F` is acyclic and `u, v` are in different components of `F`, then `addEdge F u v` is acyclic. -/
private lemma isAcyclic_addEdge {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {u v : V} (hnr : ¬ F.Reachable u v) : (addEdge F u v).IsAcyclic := by
  intro x c hc
  by_cases huse : s(u, v) ∈ c.edges
  · have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
    have hdecomp : ∀ {a b : V} (p : (addEdge F u v).Walk a b),
        p.edges.Nodup → s(u, v) ∈ p.edges →
        (F.Reachable a u ∧ F.Reachable v b) ∨ (F.Reachable a v ∧ F.Reachable u b) := by
      intro a b p
      induction p with
      | nil => intro _ h; simp at h
      | @cons a1 b1 b2 hab q ih =>
        intro hnd hmem
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
        have hlift : ∀ {r s : V} (w : (addEdge F u v).Walk r s),
            s(u, v) ∉ w.edges → F.Reachable r s := by
          intro r s w
          induction w with
          | nil => intro _; exact Reachable.refl _
          | @cons r1 r2 r3 hr12 w' ihw =>
            intro hnw
            simp only [Walk.edges_cons, List.mem_cons, not_or] at hnw
            have hFadj : F.Adj r1 r2 := by
              simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
                Set.mem_singleton_iff] at hr12
              rcases hr12 with h1 | ⟨h2, _⟩
              · exact h1
              · exact absurd h2.symm hnw.1
            exact hFadj.reachable.trans (ihw hnw.2)
        rcases hmem with heq | hq
        · have hrest : F.Reachable b1 b2 := hlift q (heq ▸ hnd.1)
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨Reachable.refl _, hrest⟩
          · right; exact ⟨Reachable.refl _, hrest⟩
        · have hFadj : F.Adj a1 b1 := by
            have hne : s(a1, b1) ≠ s(u, v) := fun he => hnd.1 (he ▸ hq)
            simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
              Set.mem_singleton_iff] at hab
            rcases hab with h1 | ⟨h2, _⟩
            · exact h1
            · exact absurd h2 hne
          rcases ih hnd.2 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨hFadj.reachable.trans h1, h2⟩
          · right; exact ⟨hFadj.reachable.trans h1, h2⟩
    rcases hdecomp c hnodup huse with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnr (h1.symm.trans h2.symm)
    · exact hnr (h2.trans h1)
  · have hlift_walk : ∀ {a b : V} (p : (addEdge F u v).Walk a b),
        s(u, v) ∉ p.edges → ∃ q : F.Walk a b, q.support = p.support ∧ q.edges = p.edges := by
      intro a b p
      induction p with
      | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
      | @cons a1 b1 b2 hab q ih =>
        intro hnot
        simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
        have hFadj : F.Adj a1 b1 := by
          simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
            Set.mem_singleton_iff] at hab
          rcases hab with h1 | ⟨h2, _⟩
          · exact h1
          · exact absurd h2.symm hnot.1
        rcases ih hnot.2 with ⟨q', hsup, hedg⟩
        exact ⟨Walk.cons hFadj q', by simp [hsup], by simp [hedg]⟩
    rcases hlift_walk c huse with ⟨c', hsup, hedg⟩
    have hc' : c'.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨by rw [hedg]; exact hc.isTrail.edges_nodup⟩, ?_, by rw [hsup]; exact hc.support_nodup⟩
      intro hnil
      have he : c.edges = [] := by rw [← hedg, hnil]; rfl
      exact hc.ne_nil (by cases c with | nil => rfl | cons _ _ => simp at he)
    exact hacyc c' hc'

private lemma edges_mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {u v : V} (w : G₁.Walk u v) :
    (w.mapLe hle).edges = w.edges := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Removing any edge `e` on a path `p : F.Walk u v` in an acyclic graph `F` disconnects `u` and `v`. -/
private lemma not_reachable_delEdge_of_mem_path {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {u v : V} {p : F.Walk u v} (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    ¬ (delEdge F e).Reachable u v := by
  rintro ⟨q⟩
  have hle : delEdge F e ≤ F := SimpleGraph.deleteEdges_le _
  let qF : F.Walk u v := q.mapLe hle
  have hqF_path : qF.toPath.1.edges ⊆ qF.edges := Walk.edges_toPath_subset_edges qF
  have hnot_qF : e ∉ qF.edges := by
    intro hmem
    rw [edges_mapLe hle q] at hmem
    have hq_sub : ∀ {a b : V} (w : (delEdge F e).Walk a b), e ∉ w.edges := by
      intro a b w
      induction w with
      | nil => simp
      | @cons a1 b1 b2 hab w' ih =>
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, ih⟩
        simp only [delEdge, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
        exact Ne.symm hab.2
    exact hq_sub q hmem
  have heq_path : (⟨p, hp⟩ : F.Path u v) = qF.toPath :=
    (hacyc.subsingleton_path u v).elim _ _
  have he_in_qF : e ∈ qF.toPath.1.edges := by rw [← heq_path]; exact he
  exact hnot_qF (hqF_path he_in_qF)

private lemma natCard_edgeSet_eq_card_edgeFinset {W : Type*} [Fintype W]
    (G : SimpleGraph W) : Nat.card ↥G.edgeSet = G.edgeFinset.card := by
  rw [Nat.card_eq_fintype_card]
  convert Fintype.card_ofFinset G.edgeFinset (fun e => SimpleGraph.mem_edgeFinset)

/-- Connected finite graph on nonempty `W` has at least `|W| - 1` edges. -/
private lemma card_edgeFinset_ge_of_connected {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) (hconn : G.Connected) :
    Fintype.card W - 1 ≤ G.edgeFinset.card := by
  rcases hconn.exists_isTree_le with ⟨Tr, hTr_le, hTr_tree⟩
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hTr_tree).2
  rw [natCard_edgeSet_eq_card_edgeFinset Tr, Nat.card_eq_fintype_card] at hcard
  have hsub : Tr.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTr_le he
  have hle := Finset.card_le_card hsub
  omega

/-- For an acyclic graph `F` on finite nonempty `V`, `|E(F)| + #components = |V|`. -/
private lemma card_edgeFinset_add_components_of_isAcyclic [Nonempty V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic) :
    F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card V := by
  have hcomp_card : ∀ c : F.ConnectedComponent,
      (c.toSimpleGraph).edgeFinset.card + 1 = Fintype.card ↥c := by
    intro c
    have htree := hacyc.isTree_connectedComponent c
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rw [natCard_edgeSet_eq_card_edgeFinset c.toSimpleGraph, Nat.card_eq_fintype_card] at h
    exact h
  have hsum_verts : ∑ c : F.ConnectedComponent, Fintype.card ↥c = Fintype.card V := by
    have heq : (∑ c : F.ConnectedComponent, (Finset.univ.filter (fun v : V => F.connectedComponentMk v = c)).card) =
        Fintype.card V := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ
        ext v; simp
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_filter] at hv1 hv2
        exact hne (hv1.2.symm.trans hv2.2)
    rw [← heq]
    refine Finset.sum_congr rfl fun c _ => ?_
    have heqv : ↥c ≃ ↥(Finset.univ.filter (fun v : V => F.connectedComponentMk v = c)) :=
      Equiv.subtypeEquivRight fun v => by simp; rfl
    rw [Fintype.card_congr heqv, Fintype.card_coe]
  have hsum_edges : ∑ c : F.ConnectedComponent, (c.toSimpleGraph).edgeFinset.card = F.edgeFinset.card := by
    have hdisj : ∀ c₁ c₂ : F.ConnectedComponent, c₁ ≠ c₂ →
        Disjoint ((c₁.toSimpleGraph).edgeFinset.image (Sym2.map Subtype.val))
                 ((c₂.toSimpleGraph).edgeFinset.image (Sym2.map Subtype.val)) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_image] at he1 he2
      rcases he1 with ⟨e1, _, rfl⟩
      rcases he2 with ⟨e2, _, h2⟩
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        induction e2 using Sym2.ind with
        | _ a2 b2 =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at h2
          rcases h2 with ⟨ha, _⟩ | ⟨ha, _⟩
          · have h1c : F.connectedComponentMk a1.1 = c₁ := a1.2
            have h2c : F.connectedComponentMk a2.1 = c₂ := a2.2
            exact hne ((ha ▸ h1c).symm.trans h2c)
          · have h1c : F.connectedComponentMk b1.1 = c₁ := b1.2
            have h2c : F.connectedComponentMk a2.1 = c₂ := a2.2
            exact hne ((ha ▸ h2c).symm.trans h1c).symm
    have hunion : Finset.univ.biUnion
        (fun c : F.ConnectedComponent => (c.toSimpleGraph).edgeFinset.image (Sym2.map Subtype.val)) =
        F.edgeFinset := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨c, e', he', hmap⟩
          induction e' using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
            change F.Adj x.1 y.1 at he'
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · intro hab
          let c := F.connectedComponentMk a
          have ha : a ∈ c := rfl
          have hb : b ∈ c := SimpleGraph.ConnectedComponent.eq.mpr hab.symm.reachable
          refine ⟨c, s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
    rw [← hunion, Finset.card_biUnion (fun c₁ _ c₂ _ hne => hdisj c₁ c₂ hne)]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset F.ConnectedComponent)) rfl
    (fun c _ => hcomp_card c)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hsum_edges, hsum_verts] at hsum
  exact hsum

private lemma card_edgeFinset_le_of_isAcyclic [Nonempty V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V - 1 := by
  have h := card_edgeFinset_add_components_of_isAcyclic F hacyc
  have hpos : 1 ≤ Fintype.card F.ConnectedComponent := by
    have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (Classical.arbitrary V)⟩
    exact Fintype.card_pos
  omega

private lemma connected_of_isAcyclic_card_eq [Nonempty V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic)
    (hcard : F.edgeFinset.card = Fintype.card V - 1) : F.Connected := by
  have h := card_edgeFinset_add_components_of_isAcyclic F hacyc
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos
  have hc1 : Fintype.card F.ConnectedComponent = 1 := by omega
  have hsub : Subsingleton F.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Classical.arbitrary V, fun v => ?_⟩
  exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)

/-- A `k`-packing of forests into multigraph `M`. -/
private structure ForestPacking (M : MGraph V) (k : ℕ) where
  F : Fin k → SimpleGraph V
  acyclic : ∀ i, (F i).IsAcyclic
  cap : ∀ e : Sym2 V, (Finset.univ.filter (fun i : Fin k => e ∈ (F i).edgeSet)).card ≤ M.wt e

private noncomputable def ForestPacking.totalEdges {M : MGraph V} {k : ℕ}
    (P : ForestPacking M k) : ℕ :=
  ∑ i : Fin k, (P.F i).edgeFinset.card

/-- Directed exchange arc `e₁ ⟶_i e₂` in the matroid-union auxiliary digraph. -/
private def ExchangeArc {M : MGraph V} {k : ℕ} (P : ForestPacking M k)
    (i : Fin k) (e₁ e₂ : Sym2 V) : Prop :=
  ¬ e₁.IsDiag ∧ e₁ ∉ (P.F i).edgeSet ∧ e₂ ∈ (P.F i).edgeSet ∧
  ∃ u v : V, e₁ = s(u, v) ∧ (P.F i).Reachable u v ∧ ¬ (delEdge (P.F i) e₂).Reachable u v

/-- Source edges: non-diagonal edges with at least one unused copy in `M`. -/
private def IsSrc {M : MGraph V} {k : ℕ} (P : ForestPacking M k) (e : Sym2 V) : Prop :=
  ¬ e.IsDiag ∧ (Finset.univ.filter (fun i : Fin k => e ∈ (P.F i).edgeSet)).card < M.wt e

/-- Target edges: edges whose endpoints lie in different components of some `F i`. -/
private def IsTgt {M : MGraph V} {k : ℕ} (P : ForestPacking M k) (e : Sym2 V) : Prop :=
  ∃ i : Fin k, ∃ u v : V, e = s(u, v) ∧ ¬ (P.F i).Reachable u v

/-- A length-`r` augmenting chain from `Src` to `Tgt` indexed by `Fin`. -/
private def IsAugChain {M : MGraph V} {k : ℕ} (P : ForestPacking M k)
    (r : ℕ) (es : Fin (r + 1) → Sym2 V) (is : Fin r → Fin k) : Prop :=
  IsSrc P (es 0) ∧
  IsTgt P (es ⟨r, Nat.lt_succ_self r⟩) ∧
  ∀ t : Fin r, ExchangeArc P (is t) (es ⟨t.1, by omega⟩) (es ⟨t.1 + 1, by omega⟩)

/-- Key lemma: if there exists an augmenting chain in `P`, then there exists a `ForestPacking`
with strictly larger `totalEdges`. -/
private lemma exists_augment_of_isAugChain [Nonempty V] {M : MGraph V} {k : ℕ}
    (P : ForestPacking M k) (hchain : ∃ r es is, IsAugChain P r es is) :
    ∃ P' : ForestPacking M k, P'.totalEdges = P.totalEdges + 1 := by
  obtain ⟨r, hr_spec, hr_min⟩ : ∃ r : ℕ, (∃ es is, IsAugChain P r es is) ∧
      ∀ n < r, ¬ ∃ es is, IsAugChain P n es is :=
    ⟨Nat.find hchain, Nat.find_spec hchain, fun n hn => Nat.find_min hchain hn⟩
  rcases hr_spec with ⟨es, is, hsrc0, htgt_r, harcs⟩
  -- 1. All vertices `es[0], ..., es[r]` are pairwise distinct.
  have hes_nodup : ∀ a b : Fin (r + 1), a.1 < b.1 → es a ≠ es b := by
    intro a b hab heq
    let r' := r - (b.1 - a.1)
    have hr'_lt : r' < r := by omega
    let es' : Fin (r' + 1) → Sym2 V := fun j =>
      if h : j.1 ≤ a.1 then es ⟨j.1, by omega⟩ else es ⟨j.1 + (b.1 - a.1), by omega⟩
    let is' : Fin r' → Fin k := fun j =>
      if h : j.1 < a.1 then is ⟨j.1, by omega⟩ else is ⟨j.1 + (b.1 - a.1), by omega⟩
    refine hr_min r' hr'_lt ⟨es', is', ?_, ?_, ?_⟩
    · have h0 : es' 0 = es 0 := by simp [es']
      rw [h0]; exact hsrc0
    · have hlast : es' ⟨r', Nat.lt_succ_self r'⟩ = es ⟨r, Nat.lt_succ_self r⟩ := by
        dsimp [es']
        split_ifs with h
        · have ha : r' = a.1 := by omega
          have hb : b.1 = r := by omega
          have heq1 : (⟨r', by omega⟩ : Fin (r + 1)) = a := Fin.ext ha
          have heq2 : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = b := Fin.ext hb.symm
          rw [heq1, heq2, heq]
        · congr 1; ext; dsimp; omega
      rw [hlast]; exact htgt_r
    · intro t
      by_cases hta : t.1 < a.1
      · have h1 : is' t = is ⟨t.1, by omega⟩ := by simp [is', hta]
        have h2 : es' ⟨t.1, by omega⟩ = es ⟨t.1, by omega⟩ := by simp [es', Nat.le_of_lt hta]
        have h3 : es' ⟨t.1 + 1, by omega⟩ = es ⟨t.1 + 1, by omega⟩ := by simp [es', Nat.succ_le_of_lt hta]
        rw [h1, h2, h3]; exact harcs ⟨t.1, by omega⟩
      · have h1 : is' t = is ⟨t.1 + (b.1 - a.1), by omega⟩ := by simp [is', hta]
        have h3 : es' ⟨t.1 + 1, by omega⟩ = es ⟨t.1 + (b.1 - a.1) + 1, by omega⟩ := by
          have hnot : ¬ t.1 + 1 ≤ a.1 := by omega
          simp only [es', hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        have h2 : es' ⟨t.1, by omega⟩ = es ⟨t.1 + (b.1 - a.1), by omega⟩ := by
          by_cases hteq : t.1 = a.1
          · have hle : t.1 ≤ a.1 := by omega
            simp only [es', hle, ↓reduceDIte]
            have ha1 : (⟨t.1, by omega⟩ : Fin (r + 1)) = a := Fin.ext hteq
            have hb1 : (⟨t.1 + (b.1 - a.1), by omega⟩ : Fin (r + 1)) = b := Fin.ext (by dsimp; omega)
            rw [ha1, hb1, heq]
          · have hnot : ¬ t.1 ≤ a.1 := by omega
            simp only [es', hnot, ↓reduceDIte]
        rw [h1, h2, h3]; exact harcs ⟨t.1 + (b.1 - a.1), by omega⟩
  -- 2. No forward chord: if `a + 1 < s`, then `¬ ExchangeArc P i (es a) (es s)`.
  have hno_chord : ∀ (a : Fin r) (s : Fin (r + 1)), a.1 + 1 < s.1 →
      ∀ i : Fin k, ¬ ExchangeArc P i (es ⟨a.1, by omega⟩) (es s) := by
    intro a s has i harc
    let r' := a.1 + 1 + (r - s.1)
    have hr'_lt : r' < r := by omega
    let es' : Fin (r' + 1) → Sym2 V := fun j =>
      if h : j.1 ≤ a.1 then es ⟨j.1, by omega⟩ else es ⟨s.1 + (j.1 - (a.1 + 1)), by omega⟩
    let is' : Fin r' → Fin k := fun j =>
      if h1 : j.1 < a.1 then is ⟨j.1, by omega⟩
      else if h2 : j.1 = a.1 then i
      else is ⟨s.1 + (j.1 - (a.1 + 1)), by omega⟩
    refine hr_min r' hr'_lt ⟨es', is', ?_, ?_, ?_⟩
    · have h0 : es' 0 = es 0 := by simp [es']
      rw [h0]; exact hsrc0
    · have hlast : es' ⟨r', Nat.lt_succ_self r'⟩ = es ⟨r, Nat.lt_succ_self r⟩ := by
        have hnot : ¬ r' ≤ a.1 := by omega
        simp only [es', hnot, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      rw [hlast]; exact htgt_r
    · intro t
      by_cases h1 : t.1 < a.1
      · have hi' : is' t = is ⟨t.1, by omega⟩ := by simp [is', h1]
        have he1 : es' ⟨t.1, by omega⟩ = es ⟨t.1, by omega⟩ := by simp [es', Nat.le_of_lt h1]
        have he2 : es' ⟨t.1 + 1, by omega⟩ = es ⟨t.1 + 1, by omega⟩ := by simp [es', Nat.succ_le_of_lt h1]
        rw [hi', he1, he2]; exact harcs ⟨t.1, by omega⟩
      · by_cases h2 : t.1 = a.1
        · have hi' : is' t = i := by simp [is', h2]
          have he1 : es' ⟨t.1, by omega⟩ = es ⟨a.1, by omega⟩ := by
            have hle : t.1 ≤ a.1 := by omega
            simp only [es', hle, ↓reduceDIte]; congr 1; ext; exact h2
          have he2 : es' ⟨t.1 + 1, by omega⟩ = es s := by
            have hnot : ¬ t.1 + 1 ≤ a.1 := by omega
            simp only [es', hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega
          rw [hi', he1, he2]; exact harc
        · have hi' : is' t = is ⟨s.1 + (t.1 - (a.1 + 1)), by omega⟩ := by simp [is', h1, h2]
          have he1 : es' ⟨t.1, by omega⟩ = es ⟨s.1 + (t.1 - (a.1 + 1)), by omega⟩ := by
            have hnot : ¬ t.1 ≤ a.1 := by omega
            simp only [es', hnot, ↓reduceDIte]
          have he2 : es' ⟨t.1 + 1, by omega⟩ = es ⟨s.1 + (t.1 - (a.1 + 1)) + 1, by omega⟩ := by
            have hnot : ¬ t.1 + 1 ≤ a.1 := by omega
            simp only [es', hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega
          rw [hi', he1, he2]; exact harcs ⟨s.1 + (t.1 - (a.1 + 1)), by omega⟩
  -- Reverse-order swap induction: start by adding `es[r]` to `i_tgt`, then swap `t = r-1, ..., 0`.
  rcases htgt_r with ⟨i_tgt, u_tgt, v_tgt, her_eq, hnr_tgt⟩
  have huv_tgt : u_tgt ≠ v_tgt := fun h => hnr_tgt (h ▸ Reachable.refl _)
  have her_not_mem : es ⟨r, Nat.lt_succ_self r⟩ ∉ (P.F i_tgt).edgeSet := by
    rw [her_eq]; intro h; exact hnr_tgt (SimpleGraph.Adj.reachable h)
  let remSet (m : ℕ) (i : Fin k) : Set (Sym2 V) :=
    {e | ∃ t : Fin r, r - m ≤ t.1 ∧ is t = i ∧ e = es ⟨t.1 + 1, by omega⟩}
  let addSet (m : ℕ) (i : Fin k) : Set (Sym2 V) :=
    {e | (∃ t : Fin r, r - m ≤ t.1 ∧ is t = i ∧ e = es ⟨t.1, by omega⟩) ∨
         (i = i_tgt ∧ e = es ⟨r, Nat.lt_succ_self r⟩)}
  have hstep_ind : ∀ m ≤ r, ∃ G : Fin k → SimpleGraph V,
      (∀ i, (G i).IsAcyclic) ∧
      (∑ i : Fin k, (G i).edgeFinset.card = P.totalEdges + 1) ∧
      (∀ i, (G i).edgeSet = ((P.F i).edgeSet \ remSet m i) ∪ addSet m i) := by
    intro m
    induction m with
    | zero =>
      intro _
      let G0 : Fin k → SimpleGraph V := fun i =>
        if i = i_tgt then addEdge (P.F i_tgt) u_tgt v_tgt else P.F i
      refine ⟨G0, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = i_tgt
        · subst hi; simp only [G0, ↓reduceIte]; exact isAcyclic_addEdge (P.acyclic i) hnr_tgt
        · simp only [G0, hi, ↓reduceIte]; exact P.acyclic i
      · unfold ForestPacking.totalEdges
        have hsum : ∀ i : Fin k, (G0 i).edgeFinset.card =
            (P.F i).edgeFinset.card + if i = i_tgt then 1 else 0 := by
          intro i
          by_cases hi : i = i_tgt
          · subst hi
            have hG0i : G0 i = addEdge (P.F i) u_tgt v_tgt := if_pos rfl
            rw [if_pos rfl]
            calc (G0 i).edgeFinset.card
                = (addEdge (P.F i) u_tgt v_tgt).edgeFinset.card := card_edgeFinset_congr hG0i
              _ = (P.F i).edgeFinset.card + 1 :=
                  card_edgeFinset_addEdge (P.F i) huv_tgt (her_eq ▸ her_not_mem)
          · have hG0i : G0 i = P.F i := if_neg hi
            rw [if_neg hi, add_zero]
            exact card_edgeFinset_congr hG0i
        calc ∑ i : Fin k, (G0 i).edgeFinset.card
            = ∑ i : Fin k, ((P.F i).edgeFinset.card + if i = i_tgt then 1 else 0) :=
              Finset.sum_congr rfl fun i _ => hsum i
          _ = (∑ i : Fin k, (P.F i).edgeFinset.card) + ∑ i : Fin k, (if i = i_tgt then 1 else 0) :=
              Finset.sum_add_distrib
          _ = (∑ i : Fin k, (P.F i).edgeFinset.card) + 1 := by simp
      · intro i
        ext e
        by_cases hi : i = i_tgt
        · subst hi
          simp only [G0, ↓reduceIte, edgeSet_addEdge (P.F i) huv_tgt, remSet, addSet,
            Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, her_eq]
          constructor
          · rintro (rfl | h)
            · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
            · left; refine ⟨h, ?_⟩; rintro ⟨t, hge, _, _⟩; omega
          · rintro (⟨h, _⟩ | (⟨t, hge, _, _⟩ | ⟨_, rfl⟩))
            · exact Or.inr h
            · omega
            · exact Or.inl rfl
        · simp only [G0, hi, ↓reduceIte, remSet, addSet, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
          constructor
          · intro h; left; refine ⟨h, ?_⟩; rintro ⟨t, hge, _, _⟩; omega
          · rintro (⟨h, _⟩ | (⟨t, hge, _, _⟩ | ⟨heq, _⟩))
            · exact h
            · omega
            · exact heq.elim
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨G, hG_acyc, hG_card, hG_edges⟩
      let t : Fin r := ⟨r - (m + 1), by omega⟩
      have ht_val : t.1 = r - (m + 1) := rfl
      let j := is t
      rcases harcs t with ⟨hdiag, he_not_mem, he'_mem, u, v, he_eq, hreach_uv, hdisc_uv⟩
      have huv : u ≠ v := by intro h; subst h; exact hdiag (by rw [he_eq]; simp)
      obtain ⟨w_uv⟩ := hreach_uv
      let p := w_uv.toPath
      have he'_on_p : es ⟨t.1 + 1, by omega⟩ ∈ p.1.edges := by
        by_contra hnot
        have hlift : ∀ {a b : V} (w : (P.F j).Walk a b),
            es ⟨t.1 + 1, by omega⟩ ∉ w.edges →
            (delEdge (P.F j) (es ⟨t.1 + 1, by omega⟩)).Reachable a b := by
          intro a b w
          induction w with
          | nil => intro _; exact Reachable.refl _
          | @cons a1 b1 b2 hab w' ihw =>
            intro hnw
            simp only [Walk.edges_cons, List.mem_cons, not_or] at hnw
            have hadj : (delEdge (P.F j) (es ⟨t.1 + 1, by omega⟩)).Adj a1 b1 := by
              simp only [delEdge, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨hab, Ne.symm hnw.1⟩
            exact hadj.reachable.trans (ihw hnw.2)
        exact hdisc_uv (hlift p.1 hnot)
      have hp_in_G : ∀ e'' ∈ p.1.edges, e'' ∈ (G j).edgeSet := by
        intro e'' he''
        have he''_F : e'' ∈ (P.F j).edgeSet := Walk.edges_subset_edgeSet p.1 he''
        rw [hG_edges j]
        left
        refine ⟨he''_F, ?_⟩
        rintro ⟨s, hs_ge, hs_j, rfl⟩
        have hts : t.1 + 1 < s.1 + 1 := by omega
        have hdisc_s : ¬ (delEdge (P.F j) (es ⟨s.1 + 1, by omega⟩)).Reachable u v :=
          not_reachable_delEdge_of_mem_path (P.acyclic j) p.2 he''
        exact hno_chord t ⟨s.1 + 1, by omega⟩ hts j
          ⟨hdiag, he_not_mem, he''_F, u, v, he_eq, ⟨w_uv⟩, hdisc_s⟩
      have hp_lift : ∀ {a b : V} (w : (P.F j).Walk a b),
          (∀ e'' ∈ w.edges, e'' ∈ (G j).edgeSet) →
          ∃ w' : (G j).Walk a b, w'.support = w.support ∧ w'.edges = w.edges := by
        intro a b w
        induction w with
        | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
        | @cons a1 b1 b2 hab w' ihw =>
          intro hall
          have h1 : (G j).Adj a1 b1 := hall s(a1, b1) (by simp)
          rcases ihw (fun e'' he'' => hall e'' (List.mem_cons_of_mem _ he'')) with ⟨w'', hsup, hedg⟩
          exact ⟨Walk.cons h1 w'', by simp [hsup], by simp [hedg]⟩
      rcases hp_lift p.1 hp_in_G with ⟨pG, hpG_sup, hpG_edg⟩
      have hpG_path : pG.IsPath := by rw [Walk.isPath_def, hpG_sup]; exact p.2.support_nodup
      have hdisc_G : ¬ (delEdge (G j) (es ⟨t.1 + 1, by omega⟩)).Reachable u v :=
        not_reachable_delEdge_of_mem_path (hG_acyc j) hpG_path (hpG_edg.symm ▸ he'_on_p)
      have he'_in_G : es ⟨t.1 + 1, by omega⟩ ∈ (G j).edgeSet := hp_in_G _ he'_on_p
      have he_not_in_G : es ⟨t.1, by omega⟩ ∉ (G j).edgeSet := by
        rw [hG_edges j]
        rintro (⟨hmem, _⟩ | (⟨s, hs_ge, _, heq⟩ | ⟨_, heq⟩))
        · exact he_not_mem hmem
        · exact hes_nodup ⟨t.1, by omega⟩ ⟨s.1, by omega⟩ (by dsimp; omega) heq
        · exact hes_nodup ⟨t.1, by omega⟩ ⟨r, Nat.lt_succ_self r⟩ (by dsimp; omega) heq
      let G' : Fin k → SimpleGraph V := fun i =>
        if i = j then addEdge (delEdge (G j) (es ⟨t.1 + 1, by omega⟩)) u v else G i
      refine ⟨G', ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = j
        · subst hi; simp only [G', ↓reduceIte]
          have hdel_acyc : (delEdge (G j) (es ⟨t.1 + 1, by omega⟩)).IsAcyclic :=
            (hG_acyc j).anti (SimpleGraph.deleteEdges_le _)
          exact isAcyclic_addEdge hdel_acyc hdisc_G
        · simp only [G', hi, ↓reduceIte]; exact hG_acyc i
      · have hcard_eq : ∀ i : Fin k, (G' i).edgeFinset.card = (G i).edgeFinset.card := by
          intro i
          by_cases hi : i = j
          · subst hi
            have hG'i : G' j = addEdge (delEdge (G j) (es ⟨t.1 + 1, by omega⟩)) u v := if_pos rfl
            have hnot_del : s(u, v) ∉ (delEdge (G j) (es ⟨t.1 + 1, by omega⟩)).edgeSet := by
              rw [edgeSet_delEdge, ← he_eq]; exact fun h => he_not_in_G h.1
            calc (G' j).edgeFinset.card
                = (addEdge (delEdge (G j) (es ⟨t.1 + 1, by omega⟩)) u v).edgeFinset.card :=
                  card_edgeFinset_congr hG'i
              _ = (delEdge (G j) (es ⟨t.1 + 1, by omega⟩)).edgeFinset.card + 1 :=
                  card_edgeFinset_addEdge _ huv hnot_del
              _ = (G j).edgeFinset.card := card_edgeFinset_delEdge (G j) he'_in_G
          · have hG'i : G' i = G i := if_neg hi
            exact card_edgeFinset_congr hG'i
        calc ∑ i : Fin k, (G' i).edgeFinset.card
            = ∑ i : Fin k, (G i).edgeFinset.card := Finset.sum_congr rfl fun i _ => hcard_eq i
          _ = P.totalEdges + 1 := hG_card
      · intro i
        by_cases hi : i = j
        · subst hi
          ext e
          simp only [G', ↓reduceIte, edgeSet_addEdge _ huv, edgeSet_delEdge, hG_edges j,
            Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
          rw [← he_eq]
          constructor
          · rintro (rfl | ⟨(⟨hF, hnr⟩ | hadd), hne⟩)
            · right; left; exact ⟨t, by omega, rfl, rfl⟩
            · left; refine ⟨hF, ?_⟩
              rintro ⟨s, hs_ge, hs_i, rfl⟩
              by_cases hst : s = t
              · subst hst; exact hne rfl
              · have hs_gt : r - m ≤ s.1 := by
                  have hne_val : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
                  omega
                exact hnr ⟨s, hs_gt, hs_i, rfl⟩
            · right
              rcases hadd with ⟨s, hs_ge, hs_i, rfl⟩ | ⟨h1, h2⟩
              · left; exact ⟨s, by omega, hs_i, rfl⟩
              · right; exact ⟨h1, h2⟩
          · rintro (⟨hF, hnr⟩ | (⟨s, hs_ge, hs_i, rfl⟩ | ⟨h1, h2⟩))
            · right
              refine ⟨Or.inl ⟨hF, ?_⟩, ?_⟩
              · rintro ⟨s, hs_ge, hs_i, rfl⟩; exact hnr ⟨s, by omega, hs_i, rfl⟩
              · intro heq; exact hnr ⟨t, by omega, rfl, heq⟩
            · by_cases hst : s = t
              · subst hst; exact Or.inl rfl
              · right
                have hs_gt : r - m ≤ s.1 := by
                  have hne_val : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
                  omega
                refine ⟨Or.inr (Or.inl ⟨s, hs_gt, hs_i, rfl⟩), ?_⟩
                intro heq
                by_cases hts1 : t.1 + 1 = s.1
                · have hidx_eq : (⟨t.1 + 1, by omega⟩ : Fin (r + 1)) = ⟨s.1, by omega⟩ := Fin.ext hts1
                  have harc_s := harcs s
                  rw [hs_i] at harc_s
                  exact harc_s.2.1 (hidx_eq ▸ he'_mem)
                · exact hes_nodup ⟨t.1 + 1, by omega⟩ ⟨s.1, by omega⟩ (by dsimp; omega) heq.symm
            · right
              refine ⟨Or.inr (Or.inr ⟨h1, h2⟩), ?_⟩
              intro heq
              have hmem_tgt : es ⟨r, Nat.lt_succ_self r⟩ ∈ (P.F i_tgt).edgeSet := by
                rw [← h1, ← h2, heq]; exact he'_mem
              exact her_not_mem hmem_tgt
        · simp only [G', hi, ↓reduceIte, hG_edges i]
          ext e
          simp only [remSet, addSet, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨hF, hnr⟩ | (⟨s, hs_ge, hs_i, rfl⟩ | ⟨h1, h2⟩))
            · left; refine ⟨hF, ?_⟩
              rintro ⟨s, hs_ge, hs_i, rfl⟩
              by_cases hst : s = t
              · subst hst; exact hi hs_i.symm
              · have hs_gt : r - m ≤ s.1 := by
                  have hne_val : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
                  omega
                exact hnr ⟨s, hs_gt, hs_i, rfl⟩
            · right; left; exact ⟨s, by omega, hs_i, rfl⟩
            · right; right; exact ⟨h1, h2⟩
          · rintro (⟨hF, hnr⟩ | (⟨s, hs_ge, hs_i, rfl⟩ | ⟨h1, h2⟩))
            · left; refine ⟨hF, ?_⟩
              rintro ⟨s, hs_ge, hs_i, rfl⟩; exact hnr ⟨s, by omega, hs_i, rfl⟩
            · right; left
              by_cases hst : s = t
              · subst hst; exact absurd hs_i.symm hi
              · have hs_gt : r - m ≤ s.1 := by
                  have hne_val : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
                  omega
                exact ⟨s, hs_gt, hs_i, rfl⟩
            · right; right; exact ⟨h1, h2⟩
  rcases hstep_ind r le_rfl with ⟨G, hG_acyc, hG_card, hG_edges⟩
  have hG_cap : ∀ e : Sym2 V,
      (Finset.univ.filter (fun i : Fin k => e ∈ (G i).edgeSet)).card ≤ M.wt e := by
    intro e
    by_cases hmem_es : ∃ idx : Fin (r + 1), e = es idx
    · rcases hmem_es with ⟨idx, rfl⟩
      by_cases h0 : idx.1 = 0
      · have hidx0 : idx = 0 := Fin.ext h0
        subst hidx0
        let i_add : Fin k := if hr0 : 0 < r then is ⟨0, hr0⟩ else i_tgt
        have hsub : Finset.univ.filter (fun i : Fin k => es 0 ∈ (G i).edgeSet) ⊆
            insert i_add (Finset.univ.filter (fun i : Fin k => es 0 ∈ (P.F i).edgeSet)) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have hmem := hi.2
          rw [hG_edges i] at hmem
          rcases hmem with ⟨hF, _⟩ | (⟨t, _, ht_i, heq⟩ | ⟨hi_eq, heq⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF⟩)
          · have ht0 : t.1 = 0 := by
              by_contra hne
              exact hes_nodup 0 ⟨t.1, by omega⟩ (by dsimp; omega) heq
            have hr0 : 0 < r := by omega
            have hteq : t = ⟨0, hr0⟩ := Fin.ext ht0
            have hi_eq : i = i_add := by simp [i_add, hr0, ← ht_i, hteq]
            exact hi_eq ▸ Finset.mem_insert_self _ _
          · have hr0 : r = 0 := by
              by_contra hne
              exact hes_nodup 0 ⟨r, Nat.lt_succ_self r⟩ (by dsimp; omega) heq
            have hadd_eq : i = i_add := by rw [hi_eq]; simp [i_add, hr0]
            exact hadd_eq ▸ Finset.mem_insert_self _ _
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hsrc := hsrc0.2
        omega
      · let i_rem : Fin k := is ⟨idx.1 - 1, by omega⟩
        let i_add : Fin k := if hlt : idx.1 < r then is ⟨idx.1, hlt⟩ else i_tgt
        have hrem_in_P : es idx ∈ (P.F i_rem).edgeSet := by
          have harc := harcs ⟨idx.1 - 1, by omega⟩
          have hidx_eq : (⟨idx.1 - 1 + 1, by omega⟩ : Fin (r + 1)) = idx := Fin.ext (by dsimp; omega)
          simpa [i_rem, hidx_eq] using harc.2.2.1
        have hrem_not_G : es idx ∉ (G i_rem).edgeSet := by
          rw [hG_edges i_rem]
          rintro (⟨_, hnr⟩ | (⟨t, _, ht_i, heq⟩ | ⟨hi_eq, heq⟩))
          · exact hnr ⟨⟨idx.1 - 1, by omega⟩, by dsimp; omega, rfl, by congr 1; ext; dsimp; omega⟩
          · have hteq : t.1 = idx.1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hes_nodup ⟨t.1, by omega⟩ idx hlt heq.symm
              · exact hes_nodup idx ⟨t.1, by omega⟩ hgt heq
            have harc := harcs t
            rw [ht_i] at harc
            have hidx_eq : (⟨t.1, by omega⟩ : Fin (r + 1)) = idx := Fin.ext hteq
            rw [hidx_eq] at harc
            exact harc.2.1 hrem_in_P
          · have hreq : idx.1 = r := by
              by_contra hne
              exact hes_nodup idx ⟨r, Nat.lt_succ_self r⟩ (by dsimp; omega) heq
            have hidx_r : idx = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hreq
            rw [hi_eq, hidx_r] at hrem_in_P
            exact her_not_mem hrem_in_P
        have hsub : Finset.univ.filter (fun i : Fin k => es idx ∈ (G i).edgeSet) ⊆
            insert i_add ((Finset.univ.filter (fun i : Fin k => es idx ∈ (P.F i).edgeSet)).erase i_rem) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have hne_rem : i ≠ i_rem := fun h => hrem_not_G (h ▸ hi.2)
          have hmem := hi.2
          rw [hG_edges i] at hmem
          rcases hmem with ⟨hF, _⟩ | (⟨t, _, ht_i, heq⟩ | ⟨hi_eq, heq⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_rem, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF⟩⟩)
          · have hteq : t.1 = idx.1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hes_nodup ⟨t.1, by omega⟩ idx hlt heq.symm
              · exact hes_nodup idx ⟨t.1, by omega⟩ hgt heq
            have hlt_r : idx.1 < r := by omega
            have htf : t = ⟨idx.1, hlt_r⟩ := Fin.ext hteq
            have hi_eq : i = i_add := by simp [i_add, hlt_r, ← ht_i, htf]
            exact hi_eq ▸ Finset.mem_insert_self _ _
          · have hreq : idx.1 = r := by
              by_contra hne
              exact hes_nodup idx ⟨r, Nat.lt_succ_self r⟩ (by dsimp; omega) heq
            have hnot_lt : ¬ idx.1 < r := by omega
            have hadd_eq : i = i_add := by rw [hi_eq]; simp [i_add, hnot_lt]
            exact hadd_eq ▸ Finset.mem_insert_self _ _
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i_rem, hrem_in_P⟩)] at hle
        have hpos : 1 ≤ (Finset.univ.filter (fun i : Fin k => es idx ∈ (P.F i).edgeSet)).card :=
          Finset.card_pos.mpr ⟨i_rem, Finset.mem_filter.mpr ⟨Finset.mem_univ i_rem, hrem_in_P⟩⟩
        have hcap := P.cap (es idx)
        omega
    · have hsub : Finset.univ.filter (fun i : Fin k => e ∈ (G i).edgeSet) ⊆
          Finset.univ.filter (fun i : Fin k => e ∈ (P.F i).edgeSet) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ i, ?_⟩
        have hmem := hi.2
        rw [hG_edges i] at hmem
        rcases hmem with ⟨hF, _⟩ | (⟨t, _, _, heq⟩ | ⟨_, heq⟩)
        · exact hF
        · exact absurd ⟨⟨t.1, by omega⟩, heq⟩ hmem_es
        · exact absurd ⟨⟨r, Nat.lt_succ_self r⟩, heq⟩ hmem_es
      exact (Finset.card_le_card hsub).trans (P.cap e)
  exact ⟨⟨G, hG_acyc, hG_cap⟩, hG_card⟩

/-- If no augmenting chain exists in a `2k`-edge-connected multigraph `M`, then `P` already has
`k * (|V| - 1)` edges (every forest is a spanning tree). -/
private lemma totalEdges_eq_of_no_augChain [Nonempty V] {M : MGraph V} {k : ℕ}
    (hconn : IsGlobalConn M (2 * k))
    (P : ForestPacking M k) (hno : ¬ ∃ r es is, IsAugChain P r es is) :
    P.totalEdges = k * (Fintype.card V - 1) := by
  have hle_max : P.totalEdges ≤ k * (Fintype.card V - 1) := by
    unfold ForestPacking.totalEdges
    calc ∑ i : Fin k, (P.F i).edgeFinset.card
        ≤ ∑ _i : Fin k, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun i _ => card_edgeFinset_le_of_isAcyclic (P.F i) (P.acyclic i)
      _ = k * (Fintype.card V - 1) := by simp
  by_contra hne
  have hlt : P.totalEdges < k * (Fintype.card V - 1) := by omega
  -- Define `Reach e`: reachable from `Src` via `ExchangeArc` chains.
  let Reach : Sym2 V → Prop := fun e =>
    ∃ (r : ℕ) (es : Fin (r + 1) → Sym2 V) (is : Fin r → Fin k),
      IsSrc P (es 0) ∧ es ⟨r, Nat.lt_succ_self r⟩ = e ∧
      ∀ t : Fin r, ExchangeArc P (is t) (es ⟨t.1, by omega⟩) (es ⟨t.1 + 1, by omega⟩)
  have hSrc_reach : ∀ e, IsSrc P e → Reach e := by
    intro e he
    exact ⟨0, fun _ => e, fun t => Fin.elim0 t, he, rfl, fun t => Fin.elim0 t⟩
  have hReach_closed : ∀ {e₁ e₂ i}, Reach e₁ → ExchangeArc P i e₁ e₂ → Reach e₂ := by
    intro e₁ e₂ i ⟨r, es, is, h0, hlast, harcs⟩ harc
    let es' : Fin (r + 1 + 1) → Sym2 V := fun j =>
      if h : j.1 ≤ r then es ⟨j.1, by omega⟩ else e₂
    let is' : Fin (r + 1) → Fin k := fun j =>
      if h : j.1 < r then is ⟨j.1, h⟩ else i
    refine ⟨r + 1, es', is', ?_, ?_, ?_⟩
    · have : es' 0 = es 0 := by simp [es']
      rw [this]; exact h0
    · simp [es']
    · intro t
      by_cases htr : t.1 < r
      · have h1 : is' t = is ⟨t.1, htr⟩ := by simp [is', htr]
        have h2 : es' ⟨t.1, by omega⟩ = es ⟨t.1, by omega⟩ := by simp [es', Nat.le_of_lt htr]
        have h3 : es' ⟨t.1 + 1, by omega⟩ = es ⟨t.1 + 1, by omega⟩ := by simp [es', Nat.succ_le_of_lt htr]
        rw [h1, h2, h3]; exact harcs ⟨t.1, htr⟩
      · have hteq : t.1 = r := by omega
        have h1 : is' t = i := by simp [is', htr]
        have h2 : es' ⟨t.1, by omega⟩ = e₁ := by
          have hle : t.1 ≤ r := by omega
          simp only [es', hle, ↓reduceDIte]
          have : (⟨t.1, by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hteq
          rw [this, hlast]
        have h3 : es' ⟨t.1 + 1, by omega⟩ = e₂ := by
          have hnot : ¬ t.1 + 1 ≤ r := by omega
          simp [es', hnot]
        rw [h1, h2, h3]; exact harc
  have hReach_not_tgt : ∀ e, Reach e → ¬ IsTgt P e := by
    intro e ⟨r, es, is, h0, hlast, harcs⟩ htgt
    exact hno ⟨r, es, is, h0, hlast.symm ▸ htgt, harcs⟩
  let GA : SimpleGraph V := SimpleGraph.fromEdgeSet {e | Reach e}
  have hGA_in_Fi : ∀ (i : Fin k) {u v : V}, GA.Adj u v → (P.F i ⊓ GA).Reachable u v := by
    intro i u v huv
    simp only [GA, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at huv
    rcases huv with ⟨hreach_e, hne⟩
    have hdiag : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hne
    have hFi_reach : (P.F i).Reachable u v := by
      by_contra hnr
      exact hReach_not_tgt s(u, v) hreach_e ⟨i, u, v, rfl, hnr⟩
    by_cases hmem : s(u, v) ∈ (P.F i).edgeSet
    · apply SimpleGraph.Adj.reachable
      exact ⟨hmem, by simp only [GA, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]; exact ⟨hreach_e, hne⟩⟩
    · rcases hFi_reach with ⟨w⟩
      let p := w.toPath
      have hp_in_GA : ∀ e' ∈ p.1.edges, Reach e' := by
        intro e' he'
        have he'_F : e' ∈ (P.F i).edgeSet := Walk.edges_subset_edgeSet p.1 he'
        have hdisc : ¬ (delEdge (P.F i) e').Reachable u v :=
          not_reachable_delEdge_of_mem_path (P.acyclic i) p.2 he'
        exact hReach_closed hreach_e ⟨hdiag, hmem, he'_F, u, v, rfl, ⟨w⟩, hdisc⟩
      have hlift : ∀ {a b : V} (q : (P.F i).Walk a b),
          (∀ e' ∈ q.edges, Reach e') → (P.F i ⊓ GA).Reachable a b := by
        intro a b q
        induction q with
        | nil => intro _; exact Reachable.refl _
        | @cons a1 b1 b2 hab q' ihq =>
          intro hall
          have h1 : (P.F i ⊓ GA).Adj a1 b1 :=
            ⟨hab, by simp only [GA, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
                     exact ⟨hall s(a1, b1) (by simp), (P.F i).ne_of_adj hab⟩⟩
          exact h1.reachable.trans (ihq fun e' he' => hall e' (List.mem_cons_of_mem _ he'))
      exact hlift p.1 hp_in_GA
  let compFinset (c : GA.ConnectedComponent) : Finset V :=
    Finset.univ.filter (fun v : V => GA.connectedComponentMk v = c)
  have hcomp_ne : ∀ c : GA.ConnectedComponent, (compFinset c).Nonempty := by
    intro c
    rcases c.nonempty_supp with ⟨v, hv⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hcomp_sum_card : ∑ c : GA.ConnectedComponent, (compFinset c).card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · convert Finset.card_univ
      ext v; simp [compFinset]
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  let isCross (e : Sym2 V) : Prop :=
    Sym2.lift ⟨fun u v => GA.connectedComponentMk u ≠ GA.connectedComponentMk v,
      fun _ _ => propext ne_comm⟩ e
  have hcross_mk : ∀ u v : V, isCross s(u, v) ↔ GA.connectedComponentMk u ≠ GA.connectedComponentMk v :=
    fun _ _ => Iff.rfl
  let r := Fintype.card GA.ConnectedComponent
  have hinternal_ge : ∀ i : Fin k,
      Fintype.card V - r ≤ ((P.F i).edgeFinset.filter (fun e => ¬ isCross e)).card := by
    intro i
    have hcomp_conn : ∀ c : GA.ConnectedComponent,
        ((P.F i).induce (compFinset c : Set V)).Connected := by
      intro c
      rcases hcomp_ne c with ⟨v₀, hv₀⟩
      have : Nonempty ↥(compFinset c : Set V) := ⟨⟨v₀, hv₀⟩⟩
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨v₀, hv₀⟩, ?_⟩
      rintro ⟨w, hw⟩
      have hga_reach : GA.Reachable v₀ w := by
        apply SimpleGraph.ConnectedComponent.exact
        exact (Finset.mem_filter.mp hv₀).2.trans (Finset.mem_filter.mp hw).2.symm
      rcases hga_reach with ⟨pga⟩
      have hwalk_lift : ∀ {a b : V} (q : GA.Walk a b) (ha : GA.connectedComponentMk a = c),
          ∃ hb : b ∈ compFinset c,
            ((P.F i).induce (compFinset c : Set V)).Reachable
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩ ⟨b, hb⟩ := by
        intro a b q
        induction q with
        | @nil x => intro hx; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, Reachable.refl _⟩
        | @cons x y z hxy q' ihq =>
          intro hx
          have hy : GA.connectedComponentMk y = c :=
            (SimpleGraph.ConnectedComponent.eq.mpr hxy.symm.reachable).trans hx
          rcases ihq hy with ⟨hz, hrz⟩
          have hstep_fg : (P.F i ⊓ GA).Reachable x y := hGA_in_Fi i hxy
          have hstep_ind : ∀ {a1 b1 : V} (w1 : (P.F i ⊓ GA).Walk a1 b1)
              (ha1 : GA.connectedComponentMk a1 = c),
              ∃ hb1 : b1 ∈ compFinset c,
                ((P.F i).induce (compFinset c : Set V)).Reachable
                  ⟨a1, Finset.mem_filter.mpr ⟨Finset.mem_univ a1, ha1⟩⟩ ⟨b1, hb1⟩ := by
            intro a1 b1 w1
            induction w1 with
            | @nil t => intro ht; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, Reachable.refl _⟩
            | @cons t1 t2 t3 ht12 w1' ih1 =>
              intro ht1
              have ht2 : GA.connectedComponentMk t2 = c :=
                (SimpleGraph.ConnectedComponent.eq.mpr ht12.2.symm.reachable).trans ht1
              rcases ih1 ht2 with ⟨ht3, hr3⟩
              have hadj : ((P.F i).induce (compFinset c : Set V)).Adj
                  ⟨t1, Finset.mem_filter.mpr ⟨Finset.mem_univ t1, ht1⟩⟩
                  ⟨t2, Finset.mem_filter.mpr ⟨Finset.mem_univ t2, ht2⟩⟩ := ht12.1
              exact ⟨ht3, hadj.reachable.trans hr3⟩
          rcases hstep_fg with ⟨w1⟩
          rcases hstep_ind w1 hx with ⟨_, hrxy⟩
          exact ⟨hz, hrxy.trans hrz⟩
      exact (hwalk_lift pga (Finset.mem_filter.mp hv₀).2).2
    let compEdges (c : GA.ConnectedComponent) : Finset (Sym2 V) :=
      ((P.F i).induce (compFinset c : Set V)).edgeFinset.image (Sym2.map Subtype.val)
    have hce_card : ∀ c, (compFinset c).card - 1 ≤ (compEdges c).card := by
      intro c
      have : Nonempty ↥(compFinset c : Set V) := by
        rcases hcomp_ne c with ⟨v, hv⟩; exact ⟨⟨v, hv⟩⟩
      have h1 := card_edgeFinset_ge_of_connected ((P.F i).induce (compFinset c : Set V)) (hcomp_conn c)
      have hcard_eq : Fintype.card ↥(compFinset c : Set V) = (compFinset c).card := by
        rw [← Fintype.card_coe (compFinset c)]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
      rw [hcard_eq] at h1
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      exact h1
    have hce_disj : ∀ c₁ c₂ : GA.ConnectedComponent, c₁ ≠ c₂ → Disjoint (compEdges c₁) (compEdges c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨e1, _, rfl⟩
      rcases h2 with ⟨e2, _, hmap⟩
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        induction e2 using Sym2.ind with
        | _ a2 b2 =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          have ha1 := (Finset.mem_filter.mp a1.2).2
          have hb1 := (Finset.mem_filter.mp b1.2).2
          have ha2 := (Finset.mem_filter.mp a2.2).2
          rcases hmap with ⟨h, _⟩ | ⟨h, _⟩
          · exact hne ((h ▸ ha1).symm.trans ha2)
          · exact hne ((h ▸ ha2).symm.trans hb1).symm
    have hce_sub : Finset.univ.biUnion compEdges ⊆
        (P.F i).edgeFinset.filter (fun e => ¬ isCross e) := by
      intro e he
      rw [Finset.mem_biUnion] at he
      rcases he with ⟨c, _, hce⟩
      rw [Finset.mem_image] at hce
      rcases hce with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he'
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨he', ?_⟩
        rw [Sym2.map_mk, hcross_mk, not_not]
        exact (Finset.mem_filter.mp a.2).2.trans (Finset.mem_filter.mp b.2).2.symm
    have hsum_le : ∑ c : GA.ConnectedComponent, ((compFinset c).card - 1) ≤
        ((P.F i).edgeFinset.filter (fun e => ¬ isCross e)).card := by
      calc ∑ c : GA.ConnectedComponent, ((compFinset c).card - 1)
          ≤ ∑ c : GA.ConnectedComponent, (compEdges c).card := Finset.sum_le_sum fun c _ => hce_card c
        _ = (Finset.univ.biUnion compEdges).card :=
          (Finset.card_biUnion (fun c₁ _ c₂ _ hne => hce_disj c₁ c₂ hne)).symm
        _ ≤ _ := Finset.card_le_card hce_sub
    have hsum_sub : ∑ c : GA.ConnectedComponent, ((compFinset c).card - 1) + r = Fintype.card V := by
      have h1 : ∀ c : GA.ConnectedComponent, ((compFinset c).card - 1) + 1 = (compFinset c).card := by
        intro c
        have := Finset.card_pos.mpr (hcomp_ne c)
        omega
      have h2 := Finset.sum_congr (s₁ := (Finset.univ : Finset GA.ConnectedComponent)) rfl (fun c _ => h1 c)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        hcomp_sum_card] at h2
      exact h2
    omega
  have hcross_eq_used : ∀ u v : V,
      GA.connectedComponentMk u ≠ GA.connectedComponentMk v →
      M.wt s(u, v) = (Finset.univ.filter (fun i : Fin k => s(u, v) ∈ (P.F i).edgeSet)).card := by
    intro u v hne
    have hle := P.cap s(u, v)
    by_contra hlt_wt
    have hlt_w : (Finset.univ.filter (fun i : Fin k => s(u, v) ∈ (P.F i).edgeSet)).card < M.wt s(u, v) := by omega
    have huv : u ≠ v := fun h => hne (by rw [h])
    have hsrc : IsSrc P s(u, v) := ⟨by simpa [Sym2.mk_isDiag_iff] using huv, hlt_w⟩
    have hga : GA.Adj u v := by
      simp only [GA, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨hSrc_reach s(u, v) hsrc, huv⟩
    exact hne (SimpleGraph.ConnectedComponent.eq.mpr hga.reachable)
  have hsum_cut_eq : ∑ c : GA.ConnectedComponent, cut M (compFinset c) =
      2 * ∑ i : Fin k, ((P.F i).edgeFinset.filter isCross).card := by
    have hlhs : ∑ c : GA.ConnectedComponent, cut M (compFinset c) =
        ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
          if GA.connectedComponentMk u ≠ GA.connectedComponentMk v then M.wt s(u, v) else 0 := by
      simp only [cut_eq_sum_ite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : ∀ c : GA.ConnectedComponent,
          (u ∈ compFinset c ∧ v ∉ compFinset c) ↔
          (c = GA.connectedComponentMk u ∧ GA.connectedComponentMk u ≠ GA.connectedComponentMk v) := by
        intro c
        simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl, h2⟩; exact ⟨rfl, fun h => h2 h.symm⟩
        · rintro ⟨rfl, h2⟩; exact ⟨rfl, fun h => h2 h.symm⟩
      simp_rw [h1]
      by_cases hne : GA.connectedComponentMk u ≠ GA.connectedComponentMk v <;> simp [hne]
    rw [hlhs]
    have hlhs3 : ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
          (if GA.connectedComponentMk u ≠ GA.connectedComponentMk v then M.wt s(u, v) else 0) =
        ∑ i : Fin k, ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
          if GA.connectedComponentMk u ≠ GA.connectedComponentMk v ∧ (P.F i).Adj u v then 1 else 0 := by
      have hstep : ∀ u v : V,
          (if GA.connectedComponentMk u ≠ GA.connectedComponentMk v then M.wt s(u, v) else 0) =
          ∑ i : Fin k, if GA.connectedComponentMk u ≠ GA.connectedComponentMk v ∧ (P.F i).Adj u v then 1 else 0 := by
        intro u v
        by_cases hne : GA.connectedComponentMk u ≠ GA.connectedComponentMk v
        · rw [if_pos hne, hcross_eq_used u v hne, Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hadj : (P.F i).Adj u v
          · have hm : s(u, v) ∈ (P.F i).edgeSet := hadj
            rw [if_pos hm, if_pos ⟨hne, hadj⟩]
          · have hm : s(u, v) ∉ (P.F i).edgeSet := hadj
            rw [if_neg hm, if_neg (fun h => hadj h.2)]
        · rw [if_neg hne]
          symm
          exact Finset.sum_eq_zero fun i _ => if_neg (fun h => hne h.1)
      simp_rw [hstep]
      calc ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, ∑ i : Fin k,
              (if GA.connectedComponentMk u ≠ GA.connectedComponentMk v ∧ (P.F i).Adj u v then 1 else 0)
          = ∑ u ∈ Finset.univ, ∑ i : Fin k, ∑ v ∈ Finset.univ,
              (if GA.connectedComponentMk u ≠ GA.connectedComponentMk v ∧ (P.F i).Adj u v then 1 else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ i : Fin k, ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
              (if GA.connectedComponentMk u ≠ GA.connectedComponentMk v ∧ (P.F i).Adj u v then 1 else 0) :=
            Finset.sum_comm
    rw [hlhs3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
        (if GA.connectedComponentMk u ≠ GA.connectedComponentMk v ∧ (P.F i).Adj u v then (1 : ℕ) else 0) =
        ∑ e ∈ (P.F i).edgeFinset.filter isCross, 2 := by
      have hfiber : ∀ u v : V,
          (if GA.connectedComponentMk u ≠ GA.connectedComponentMk v ∧ (P.F i).Adj u v then (1 : ℕ) else 0) =
          ∑ e ∈ (P.F i).edgeFinset.filter isCross, if s(u, v) = e then 1 else 0 := by
        intro u v
        by_cases h : GA.connectedComponentMk u ≠ GA.connectedComponentMk v ∧ (P.F i).Adj u v
        · rw [if_pos h]
          have hmem : s(u, v) ∈ (P.F i).edgeFinset.filter isCross := by
            rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            exact ⟨h.2, h.1⟩
          symm
          rw [Finset.sum_eq_single s(u, v)]
          · simp
          · intro e _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hmem hnot
        · rw [if_neg h]
          symm
          refine Finset.sum_eq_zero fun e he => ?_
          split_ifs with heq
          · exfalso
            rw [← heq, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
            exact h ⟨he.2, he.1⟩
          · rfl
      simp_rw [hfiber]
      calc ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, ∑ e ∈ (P.F i).edgeFinset.filter isCross,
              (if s(u, v) = e then (1 : ℕ) else 0)
          = ∑ u ∈ Finset.univ, ∑ e ∈ (P.F i).edgeFinset.filter isCross, ∑ v ∈ Finset.univ,
              (if s(u, v) = e then (1 : ℕ) else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ e ∈ (P.F i).edgeFinset.filter isCross, ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
              (if s(u, v) = e then (1 : ℕ) else 0) :=
            Finset.sum_comm
        _ = ∑ e ∈ (P.F i).edgeFinset.filter isCross, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            induction e using Sym2.ind with
            | _ x y =>
              rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
              exact sum_ite_sym2_eq x y ((P.F i).ne_of_adj he.1)
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcross_upper : ∑ i : Fin k, ((P.F i).edgeFinset.filter isCross).card +
      k * (Fintype.card V - r) ≤ P.totalEdges := by
    have h1 : ∀ i : Fin k,
        ((P.F i).edgeFinset.filter isCross).card + (Fintype.card V - r) ≤ (P.F i).edgeFinset.card := by
      intro i
      have hpart := Finset.card_filter_add_card_filter_not (s := (P.F i).edgeFinset) (p := isCross)
      have hint := hinternal_ge i
      omega
    calc ∑ i : Fin k, ((P.F i).edgeFinset.filter isCross).card + k * (Fintype.card V - r)
        = ∑ i : Fin k, (((P.F i).edgeFinset.filter isCross).card + (Fintype.card V - r)) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ i : Fin k, (P.F i).edgeFinset.card := Finset.sum_le_sum fun i _ => h1 i
      _ = P.totalEdges := rfl
  have hr_pos : 1 ≤ r := by
    have : Nonempty GA.ConnectedComponent := ⟨GA.connectedComponentMk (Classical.arbitrary V)⟩
    exact Fintype.card_pos
  have hr_le_V : r ≤ Fintype.card V := by
    have h1 : ∑ c : GA.ConnectedComponent, 1 ≤ ∑ c : GA.ConnectedComponent, (compFinset c).card :=
      Finset.sum_le_sum fun c _ => Finset.card_pos.mpr (hcomp_ne c)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcomp_sum_card] at h1
    exact h1
  by_cases hr1 : r = 1
  · rw [hr1] at hcross_upper
    omega
  · have hr2 : 2 ≤ r := by omega
    have hcut_ge : ∀ c : GA.ConnectedComponent, 2 * k ≤ cut M (compFinset c) := by
      intro c
      apply hconn (compFinset c) (hcomp_ne c)
      have hex : ∃ c' : GA.ConnectedComponent, c' ≠ c := by
        by_contra hall
        push Not at hall
        have hsub : Subsingleton GA.ConnectedComponent := ⟨fun a b => (hall a).trans (hall b).symm⟩
        have := Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      rcases hex with ⟨c', hc'⟩
      rcases hcomp_ne c' with ⟨w, hw⟩
      refine ⟨w, Finset.mem_compl.mpr ?_⟩
      intro hwc
      exact hc' ((Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hwc).2)
    have hsum_cut_ge : 2 * (k * r) ≤ ∑ c : GA.ConnectedComponent, cut M (compFinset c) := by
      calc 2 * (k * r) = ∑ _c : GA.ConnectedComponent, (2 * k) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
        _ ≤ ∑ c : GA.ConnectedComponent, cut M (compFinset c) := Finset.sum_le_sum fun c _ => hcut_ge c
    rw [hsum_cut_eq] at hsum_cut_ge
    have hkr_le : k * r ≤ ∑ i : Fin k, ((P.F i).edgeFinset.filter isCross).card := by omega
    have hsum_kr : k * r + k * (Fintype.card V - r) = k * Fintype.card V := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hr_le_V]
    have hmul_le : k * (Fintype.card V - 1) ≤ k * Fintype.card V :=
      Nat.mul_le_mul_left k (Nat.sub_le _ _)
    omega

/-- Nash-Williams and Tutte (1961) Spanning-Tree Packing Theorem:
Every `2k`-edge-connected finite multigraph on a nonempty vertex set admits `k` edge-disjoint
spanning trees (connectors). -/
theorem nash_williams_tutte [Nonempty V] (M : MGraph V) (k : ℕ)
    (hconn : IsGlobalConn M (2 * k)) :
    HasSteinerPacking M Finset.univ k := by
  have hex_full : ∀ (d : ℕ) (P : ForestPacking M k),
      k * (Fintype.card V - 1) - P.totalEdges ≤ d →
      ∃ P' : ForestPacking M k, P'.totalEdges = k * (Fintype.card V - 1) := by
    intro d
    induction d with
    | zero =>
      intro P hd
      have hle : P.totalEdges ≤ k * (Fintype.card V - 1) := by
        unfold ForestPacking.totalEdges
        calc ∑ i : Fin k, (P.F i).edgeFinset.card
            ≤ ∑ _i : Fin k, (Fintype.card V - 1) :=
              Finset.sum_le_sum fun i _ => card_edgeFinset_le_of_isAcyclic (P.F i) (P.acyclic i)
          _ = k * (Fintype.card V - 1) := by simp
      exact ⟨P, by omega⟩
    | succ d ih =>
      intro P hd
      by_cases haug : ∃ r es is, IsAugChain P r es is
      · rcases exists_augment_of_isAugChain P haug with ⟨P1, hP1⟩
        exact ih P1 (by omega)
      · exact ⟨P, totalEdges_eq_of_no_augChain hconn P haug⟩
  let P0 : ForestPacking M k :=
    { F := fun _ => ⊥
      acyclic := fun _ => by
        intro v c hc
        cases c with
        | nil => exact Walk.not_isCycle_nil hc
        | cons hadj _ => exact False.elim hadj
      cap := fun e => by simp }
  rcases hex_full (k * (Fintype.card V - 1)) P0 (Nat.sub_le _ _) with ⟨P, hP⟩
  refine ⟨P.F, ?_, P.cap⟩
  intro i x _ y _
  have hcard_i : (P.F i).edgeFinset.card = Fintype.card V - 1 := by
    by_contra hne
    have hlt_i : (P.F i).edgeFinset.card < Fintype.card V - 1 := by
      have := card_edgeFinset_le_of_isAcyclic (P.F i) (P.acyclic i)
      omega
    have hsum_lt : P.totalEdges < k * (Fintype.card V - 1) := by
      unfold ForestPacking.totalEdges
      calc ∑ j : Fin k, (P.F j).edgeFinset.card
          < ∑ _j : Fin k, (Fintype.card V - 1) :=
            Finset.sum_lt_sum (fun j _ => card_edgeFinset_le_of_isAcyclic (P.F j) (P.acyclic j))
              ⟨i, Finset.mem_univ i, hlt_i⟩
        _ = k * (Fintype.card V - 1) := by simp
    omega
  exact (connected_of_isAcyclic_card_eq (P.F i) (P.acyclic i) hcard_i) x y

end NashWilliamsTutte

/-!
## Section 3: Splitting-Off Theorem for Minimally `2k`-`T`-Edge-Connected Multigraphs
-/

section SplittingOff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M` is minimally `c`-`T`-edge-connected: it is `c`-`T`-edge-connected, and deleting any
positive-weight edge breaks `c`-`T`-edge-connectivity. -/
def IsMinTConn (M : MGraph V) (T : Finset V) (c : ℕ) : Prop :=
  IsTConn M T c ∧ ∀ u v : V, 0 < M.wt s(u, v) → ¬ IsTConn (decEdge M u v) T c

/-- In a minimally `c`-`T`-edge-connected multigraph, every edge `(w, u)` crosses some tight
`T`-separating set `S` with `u ∈ S` and `w ∉ S`. -/
lemma exists_tight_sep_of_minimal {M : MGraph V} {T : Finset V} {c : ℕ}
    (hmin : IsMinTConn M T c) {w u : V} (hpos : 0 < M.wt s(w, u)) :
    ∃ S : Finset V, w ∉ S ∧ u ∈ S ∧ IsTSep T S ∧ cut M S = c := by
  have hnot := hmin.2 w u hpos
  unfold IsTConn at hnot
  push Not at hnot
  rcases hnot with ⟨S, hS_sep, hS_lt⟩
  rw [cut_decEdge M hpos S] at hS_lt
  have hS_ge : c ≤ cut M S := hmin.1 S hS_sep
  split_ifs at hS_lt with hcross
  · have hcut_eq : cut M S = c := by omega
    rcases hcross with ⟨hw, hu⟩ | ⟨hu, hw⟩
    · refine ⟨Sᶜ, by simp [hw], by simp [hu], isTSep_compl hS_sep, ?_⟩
      rwa [cut_compl]
    · exact ⟨S, hw, hu, hS_sep, hcut_eq⟩
  · omega

/-- In a minimally `c`-`T`-edge-connected multigraph (`c ≥ 1`), no non-terminal has degree `1`. -/
lemma mdeg_ne_one_of_minimal {M : MGraph V} {T : Finset V} {c : ℕ}
    (hmin : IsMinTConn M T c) {w : V} (hwT : w ∉ T) : mdeg M w ≠ 1 := by
  intro hdeg1
  have hex : ∃ u : V, 0 < M.wt s(w, u) := by
    by_contra hall
    push Not at hall
    have h0 : mdeg M w = 0 := by
      unfold mdeg
      exact Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (hall u)
    omega
  rcases hex with ⟨u, hpos⟩
  rcases exists_tight_sep_of_minimal hmin hpos with ⟨S, hwS, huS, hS_sep, hS_cut⟩
  have hbet : 1 ≤ between M {w} S := by
    calc 1 ≤ M.wt s(w, u) := hpos
      _ ≤ between M {w} S := wt_le_between (Finset.mem_singleton_self w) huS
  have hins := cut_insert_eq M hwS
  have hins_sep : IsTSep T (insert w S) := (isTSep_insert_nonterm hwT).mpr hS_sep
  have hins_ge : c ≤ cut M (insert w S) := hmin.1 (insert w S) hins_sep
  omega

/-- A pair `(u, v)` at `w` is splittable (preserves `c`-`T`-edge-connectivity, `c ≥ 1`) iff no
dangerous `T`-separating set `X` with `w ∉ X` and `cut M X ≤ c + 1` contains both `u` and `v`. -/
lemma isTConn_splitOff_iff {M : MGraph V} {T : Finset V} {c : ℕ}
    (hc : 1 ≤ c) (hconn : IsTConn M T c) {w u v : V} (hp : ValidSplitPair M w u v) :
    IsTConn (splitOff M w u v) T c ↔
      ∀ X : Finset V, w ∉ X → IsTSep T X → u ∈ X → v ∈ X → c + 2 ≤ cut M X := by
  constructor
  · intro hsp X hwX hX huX hvX
    have h1 := hsp X hX
    rw [cut_splitOff M hp hwX, if_pos ⟨huX, hvX⟩] at h1
    have h2 := hconn X hX
    omega
  · intro hsafe S hS
    by_cases hwS : w ∈ S
    · rw [← cut_compl]
      have hSc_sep : IsTSep T Sᶜ := isTSep_compl hS
      have hwSc : w ∉ Sᶜ := by simp [hwS]
      rw [cut_splitOff M hp hwSc]
      split_ifs with huv
      · have h2 := hsafe Sᶜ hwSc hSc_sep huv.1 huv.2
        omega
      · exact hconn Sᶜ hSc_sep
    · rw [cut_splitOff M hp hwS]
      split_ifs with huv
      · have h2 := hsafe S hwS hS huv.1 huv.2
        omega
      · exact hconn S hS

lemma validSplitPair_of_mnbrs {M : MGraph V} {w u v : V}
    (hu : u ∈ mnbrs M w) (hv : v ∈ mnbrs M w) (huv : u ≠ v) : ValidSplitPair M w u v :=
  ⟨ne_of_mem_mnbrs hu, ne_of_mem_mnbrs hv,
    by rw [if_neg huv]; exact ⟨Nat.succ_le_of_lt (mem_mnbrs.mp hu), Nat.succ_le_of_lt (mem_mnbrs.mp hv)⟩⟩

/-- Splitting-Off Theorem for Minimally `2k`-`T`-Edge-Connected Multigraphs:
If `M` is minimally `(2*k)`-`T`-edge-connected (`k ≥ 1`) and `w ∉ T` satisfies `mdeg M w ≥ 2`
and `mdeg M w ≠ 3`, then there exists a valid pair `(u, v)` at `w` whose splitting-off preserves
`(2*k)`-`T`-edge-connectivity. -/
theorem exists_splittable_of_minimal {M : MGraph V} {T : Finset V} {k : ℕ}
    (hk : 1 ≤ k) (hmin : IsMinTConn M T (2 * k))
    {w : V} (hwT : w ∉ T) (hdeg2 : 2 ≤ mdeg M w) (hdeg3 : mdeg M w ≠ 3) :
    ∃ u v : V, ValidSplitPair M w u v ∧ IsTConn (splitOff M w u v) T (2 * k) := by
  by_contra hno
  push Not at hno
  let N := mnbrs M w
  -- Every valid pair `(u, v)` at `w` is blocked by some dangerous `T`-separating set `X ⊆ V \ {w}`.
  have hblock : ∀ u v : V, ValidSplitPair M w u v →
      ∃ X : Finset V, w ∉ X ∧ IsTSep T X ∧ cut M X ≤ 2 * k + 1 ∧ u ∈ X ∧ v ∈ X := by
    intro u v hp
    have hnot := hno u v hp
    rw [isTConn_splitOff_iff (by omega) hmin.1 hp] at hnot
    push Not at hnot
    rcases hnot with ⟨X, hwX, hX, huX, hvX, hlt⟩
    exact ⟨X, hwX, hX, by omega, huX, hvX⟩
  -- Fact 1: Every dangerous `T`-separating set `X` (`w ∉ X`, `cut M X ≤ 2k + 1`) satisfies
  -- `2 * between M {w} X ≤ mdeg M w + 1`, hence `N ⊄ X`.
  have hfact1 : ∀ X : Finset V, w ∉ X → IsTSep T X → cut M X ≤ 2 * k + 1 →
      2 * between M {w} X ≤ mdeg M w + 1 := by
    intro X hwX hX hcut
    have hins := cut_insert_eq M hwX
    have hge : 2 * k ≤ cut M (insert w X) := hmin.1 (insert w X) ((isTSep_insert_nonterm hwT).mpr hX)
    omega
  have hnot_sub_N : ∀ X : Finset V, w ∉ X → IsTSep T X → cut M X ≤ 2 * k + 1 → ¬ N ⊆ X := by
    intro X hwX hX hcut hsub
    have h1 := hfact1 X hwX hX hcut
    have h2 : mdeg M w ≤ between M {w} X := by
      rw [mdeg_eq_sum_mnbrs, between_singleton_left]
      exact Finset.sum_le_sum_of_subset hsub
    omega
  -- If `mdeg M w = 2`, no dangerous set can cover a valid pair at `w`, contradiction!
  have hdeg4 : 4 ≤ mdeg M w := by
    by_contra hlt4
    have hdeg_eq2 : mdeg M w = 2 := by omega
    -- Find a valid pair `(u, v)` at `w`: either some `u` has `wt ≥ 2`, or two distinct `u, v ∈ N`.
    have hpair : ∃ u v : V, ValidSplitPair M w u v := by
      by_cases h2 : ∃ u : V, 2 ≤ M.wt s(w, u)
      · rcases h2 with ⟨u, hu⟩
        have huw : u ≠ w := (ne_of_wt_pos (by omega : 0 < M.wt s(w, u))).symm
        exact ⟨u, u, huw, huw, by simp [hu]⟩
      · push Not at h2
        have hcard : 2 ≤ N.card := by
          have hsum : mdeg M w ≤ ∑ _u ∈ N, 1 := by
            rw [mdeg_eq_sum_mnbrs]
            exact Finset.sum_le_sum fun u _ => by have := h2 u; omega
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
          omega
        rcases Finset.one_lt_card.mp (by omega : 1 < N.card) with ⟨u, hu, v, hv, huv⟩
        exact ⟨u, v, validSplitPair_of_mnbrs hu hv huv⟩
    rcases hpair with ⟨u, v, hp⟩
    rcases hblock u v hp with ⟨X, hwX, hX, hcut, huX, hvX⟩
    have h1 := hfact1 X hwX hX hcut
    have hbet2 : 2 ≤ between M {w} X := by
      rcases hp with ⟨_, _, hwt⟩
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte] at hwt
        calc 2 ≤ M.wt s(w, u) := hwt
          _ ≤ between M {w} X := wt_le_between (Finset.mem_singleton_self w) huX
      · simp only [huv, ↓reduceIte] at hwt
        rw [between_singleton_left]
        have hsub : ({u, v} : Finset V) ⊆ X := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        calc 2 ≤ M.wt s(w, u) + M.wt s(w, v) := by omega
          _ = ∑ z ∈ ({u, v} : Finset V), M.wt s(w, z) := (Finset.sum_pair (f := fun z => M.wt s(w, z)) huv).symm
          _ ≤ ∑ z ∈ X, M.wt s(w, z) := Finset.sum_le_sum_of_subset hsub
    omega
  -- Super-Lemma (a): Tight `A` and dangerous `X` sharing a neighbor of `w` have `A ∪ X` dangerous.
  have hsuper_a : ∀ {A X : Finset V}, w ∉ A → IsTSep T A → cut M A = 2 * k →
      w ∉ X → IsTSep T X → cut M X ≤ 2 * k + 1 → (A ∩ X ∩ N).Nonempty →
      IsTSep T (A ∪ X) ∧ cut M (A ∪ X) ≤ cut M X := by
    intro A X hwA hA hA_cut hwX hX hX_cut ⟨z, hz⟩
    rw [Finset.mem_inter, Finset.mem_inter] at hz
    rcases isTSep_crossing hA hX with ⟨hinter, hunion⟩ | ⟨hdiff1, hdiff2⟩
    · have hsub := cut_submodular M A X
      have hge := hmin.1 (A ∩ X) hinter
      exact ⟨hunion, by omega⟩
    · exfalso
      have hcosub := cut_cosubmodular M A X
      have hge1 := hmin.1 (A \ X) hdiff1
      have hge2 := hmin.1 (X \ A) hdiff2
      have hbet : 1 ≤ between M (A ∩ X) (A ∪ X)ᶜ := by
        have hw_compl : w ∈ (A ∪ X)ᶜ := by simp [hwA, hwX]
        have hz_inter : z ∈ A ∩ X := Finset.mem_inter.mpr ⟨hz.1.1, hz.1.2⟩
        have hpos : 1 ≤ M.wt s(z, w) := by rw [Sym2.eq_swap]; exact mem_mnbrs.mp hz.2
        exact hpos.trans (wt_le_between hz_inter hw_compl)
      omega
  -- Super-Lemma (b): Tight `A` and dangerous `X` with `A ∩ T ⊆ X` have `A ∪ X` dangerous.
  have hsuper_b : ∀ {A X : Finset V}, w ∉ A → IsTSep T A → cut M A = 2 * k →
      w ∉ X → IsTSep T X → cut M X ≤ 2 * k + 1 → (A ∩ T ⊆ X) →
      IsTSep T (A ∪ X) ∧ cut M (A ∪ X) ≤ cut M X := by
    intro A X hwA hA hA_cut hwX hX hX_cut hsubT
    rcases isTSep_crossing hA hX with ⟨hinter, hunion⟩ | ⟨hdiff1, _⟩
    · have hsub := cut_submodular M A X
      have hge := hmin.1 (A ∩ X) hinter
      exact ⟨hunion, by omega⟩
    · exfalso
      rcases hdiff1.1 with ⟨t, ht⟩
      rw [Finset.mem_inter, Finset.mem_sdiff] at ht
      exact ht.1.2 (hsubT (Finset.mem_inter.mpr ⟨ht.1.1, ht.2⟩))
  -- Define tight sets meeting `N` and maximal tight sets `𝒜`.
  let IsTightN (A : Finset V) : Prop := w ∉ A ∧ IsTSep T A ∧ cut M A = 2 * k ∧ (A ∩ N).Nonempty
  let 𝒜 : Finset (Finset V) :=
    Finset.univ.filter (fun A => IsTightN A ∧ ∀ B : Finset V, IsTightN B → A ⊆ B → B = A)
  -- Every `u ∈ N` lies in some maximal tight set `A ∈ 𝒜`.
  have hex_A_of_N : ∀ u ∈ N, ∃ A ∈ 𝒜, u ∈ A := by
    intro u hu
    rcases exists_tight_sep_of_minimal hmin (mem_mnbrs.mp hu) with ⟨S0, hwS0, huS0, hS0_sep, hS0_cut⟩
    let cand : Finset (Finset V) := Finset.univ.filter (fun A => IsTightN A ∧ S0 ⊆ A)
    have hcand_ne : cand.Nonempty := ⟨S0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨hwS0, hS0_sep, hS0_cut, ⟨u, Finset.mem_inter.mpr ⟨huS0, hu⟩⟩⟩, Finset.Subset.rfl⟩⟩
    rcases Finset.exists_max_image cand Finset.card hcand_ne with ⟨A, hA_mem, hA_max⟩
    rw [Finset.mem_filter] at hA_mem
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_mem.2.1, ?_⟩, hA_mem.2.2 huS0⟩
    intro B hB hAB
    have hB_cand : B ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hA_mem.2.2.trans hAB⟩
    have hle := hA_max B hB_cand
    exact (Finset.eq_of_subset_of_card_le hAB hle).symm
  -- Distinct elements of `𝒜` have disjoint intersections with `N`.
  have h𝒜_disjN : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint (A ∩ N) (B ∩ N) := by
    intro A hA B hB hne
    rw [Finset.mem_filter] at hA hB
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rw [Finset.mem_inter] at hzA hzB
    have hAB := hsuper_a hA.2.1.1 hA.2.1.2.1 hA.2.1.2.2.1 hB.2.1.1 hB.2.1.2.1 (by omega)
      ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hzA.1, hzB.1⟩, hzA.2⟩⟩
    have hAB_cut : cut M (A ∪ B) = 2 * k := le_antisymm (by omega) (hmin.1 (A ∪ B) hAB.1)
    have hAB_tight : IsTightN (A ∪ B) :=
      ⟨by simp [hA.2.1.1, hB.2.1.1], hAB.1, hAB_cut,
        ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union_left B hzA.1, hzA.2⟩⟩⟩
    have h1 := hA.2.2 (A ∪ B) hAB_tight Finset.subset_union_left
    have h2 := hB.2.2 (A ∪ B) hAB_tight Finset.subset_union_right
    exact hne (h1.symm.trans h2)
  -- Define maximal dangerous sets `𝒟`.
  let IsDang (X : Finset V) : Prop := w ∉ X ∧ IsTSep T X ∧ cut M X ≤ 2 * k + 1
  let 𝒟 : Finset (Finset V) :=
    Finset.univ.filter (fun X => IsDang X ∧ ∀ Y : Finset V, IsDang Y → X ⊆ Y → Y = X)
  have hex_max_dang : ∀ {X0 : Finset V}, IsDang X0 → ∃ X ∈ 𝒟, X0 ⊆ X := by
    intro X0 hX0
    let cand : Finset (Finset V) := Finset.univ.filter (fun X => IsDang X ∧ X0 ⊆ X)
    have hcand_ne : cand.Nonempty := ⟨X0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX0, Finset.Subset.rfl⟩⟩
    rcases Finset.exists_max_image cand Finset.card hcand_ne with ⟨X, hX_mem, hX_max⟩
    rw [Finset.mem_filter] at hX_mem
    refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_mem.2.1, ?_⟩, hX_mem.2.2⟩
    intro Y hY hXY
    have hY_cand : Y ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY, hX_mem.2.2.trans hXY⟩
    exact (Finset.eq_of_subset_of_card_le hXY (hX_max Y hY_cand)).symm
  -- Absorption: for `A ∈ 𝒜` and `X ∈ 𝒟`, if `A ∩ X ∩ N` is nonempty, then `A ⊆ X`.
  have habsorb : ∀ A ∈ 𝒜, ∀ X ∈ 𝒟, (A ∩ X ∩ N).Nonempty → A ⊆ X := by
    intro A hA X hX hne
    rw [Finset.mem_filter] at hA hX
    have hAX := hsuper_a hA.2.1.1 hA.2.1.2.1 hA.2.1.2.2.1 hX.2.1.1 hX.2.1.2.1 hX.2.1.2.2 hne
    have hAX_dang : IsDang (A ∪ X) := ⟨by simp [hA.2.1.1, hX.2.1.1], hAX.1, hAX.2.trans hX.2.1.2.2⟩
    have heq := hX.2.2 (A ∪ X) hAX_dang Finset.subset_union_right
    rw [← heq]; exact Finset.subset_union_left
  -- For every `X ∈ 𝒟`, `¬ ∀ A ∈ 𝒜, A ⊆ X` (otherwise `N ⊆ X`, contradicting `hnot_sub_N`).
  have hnot_cover_all : ∀ X ∈ 𝒟, ¬ (∀ A ∈ 𝒜, A ⊆ X) := by
    intro X hX hall
    rw [Finset.mem_filter] at hX
    apply hnot_sub_N X hX.2.1.1 hX.2.1.2.1 hX.2.1.2.2
    intro u hu
    rcases hex_A_of_N u hu with ⟨A, hA, huA⟩
    exact hall A hA huA
  -- Every pair `A, B ∈ 𝒜` is contained in some `X ∈ 𝒟`.
  have hcover_pair : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∃ X ∈ 𝒟, A ⊆ X ∧ B ⊆ X := by
    intro A hA B hB
    by_cases hAB : A = B
    · subst hAB
      have hA_m := (Finset.mem_filter.mp hA).2.1
      rcases hex_max_dang ⟨hA_m.1, hA_m.2.1, by omega⟩ with ⟨X, hX, hAX⟩
      exact ⟨X, hX, hAX, hAX⟩
    · have hA_m := (Finset.mem_filter.mp hA).2.1
      have hB_m := (Finset.mem_filter.mp hB).2.1
      rcases hA_m.2.2.2 with ⟨u, hu⟩
      rcases hB_m.2.2.2 with ⟨v, hv⟩
      rw [Finset.mem_inter] at hu hv
      have huv : u ≠ v := by
        intro heq; subst heq
        exact Finset.disjoint_left.mp (h𝒜_disjN A hA B hB hAB)
          (Finset.mem_inter.mpr hu) (Finset.mem_inter.mpr hv)
      have hp : ValidSplitPair M w u v := validSplitPair_of_mnbrs hu.2 hv.2 huv
      rcases hblock u v hp with ⟨X0, hwX0, hX0_sep, hX0_cut, huX0, hvX0⟩
      rcases hex_max_dang ⟨hwX0, hX0_sep, hX0_cut⟩ with ⟨X, hX, hX0X⟩
      refine ⟨X, hX, ?_, ?_⟩
      · exact habsorb A hA X hX ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hu.1, hX0X huX0⟩, hu.2⟩⟩
      · exact habsorb B hB X hX ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hv.1, hX0X hvX0⟩, hv.2⟩⟩
  -- Pick a minimal subset `𝒮 ⊆ 𝒜` not covered by any single `X ∈ 𝒟`.
  let Uncov : Finset (Finset (Finset V)) :=
    𝒜.powerset.filter (fun 𝒮 => ∀ X ∈ 𝒟, ¬ (∀ A ∈ 𝒮, A ⊆ X))
  have hUncov_ne : Uncov.Nonempty := by
    refine ⟨𝒜, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hnot_cover_all⟩⟩
  rcases Finset.exists_min_image Uncov Finset.card hUncov_ne with ⟨𝒮, h𝒮_mem, h𝒮_min⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at h𝒮_mem
  have h𝒮_card : 3 ≤ 𝒮.card := by
    by_contra hlt3
    have hle2 : 𝒮.card ≤ 2 := by omega
    by_cases h0 : 𝒮.card = 0
    · rw [Finset.card_eq_zero] at h0; subst h0
      have hN_ne : N.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : mdeg M w = 0 := by
          rw [mdeg_eq_sum_mnbrs]
          change ∑ u ∈ N, M.wt s(w, u) = 0
          rw [hemp]; simp
        omega
      rcases hN_ne with ⟨u, hu⟩
      rcases hex_A_of_N u hu with ⟨A, hA, _⟩
      rcases hcover_pair A hA A hA with ⟨X, hX, _, _⟩
      exact h𝒮_mem.2 X hX (fun _ h => absurd h (Finset.notMem_empty _))
    · by_cases h1 : 𝒮.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨A, rfl⟩
        have hA : A ∈ 𝒜 := h𝒮_mem.1 (Finset.mem_singleton_self A)
        rcases hcover_pair A hA A hA with ⟨X, hX, hAX, _⟩
        exact h𝒮_mem.2 X hX (fun B hB => by rw [Finset.mem_singleton.mp hB]; exact hAX)
      · have h2 : 𝒮.card = 2 := by omega
        rcases Finset.card_eq_two.mp h2 with ⟨A, B, _, rfl⟩
        have hA : A ∈ 𝒜 := h𝒮_mem.1 (Finset.mem_insert_self A _)
        have hB : B ∈ 𝒜 := h𝒮_mem.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
        rcases hcover_pair A hA B hB with ⟨X, hX, hAX, hBX⟩
        exact h𝒮_mem.2 X hX (fun C hC => by
          simp at hC; rcases hC with rfl | rfl <;> assumption)
  -- Pick 3 distinct `A₁, A₂, A₃ ∈ 𝒮`.
  rcases Finset.card_pos.mp (by omega : 0 < 𝒮.card) with ⟨A₁, hA₁_𝒮⟩
  have hcard1 : 0 < (𝒮.erase A₁).card := by rw [Finset.card_erase_of_mem hA₁_𝒮]; omega
  rcases Finset.card_pos.mp hcard1 with ⟨A₂, hA₂_er⟩
  rw [Finset.mem_erase] at hA₂_er
  have hcard2 : 0 < ((𝒮.erase A₁).erase A₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr hA₂_er), Finset.card_erase_of_mem hA₁_𝒮]; omega
  rcases Finset.card_pos.mp hcard2 with ⟨A₃, hA₃_er⟩
  rw [Finset.mem_erase, Finset.mem_erase] at hA₃_er
  have hA₁ : A₁ ∈ 𝒜 := h𝒮_mem.1 hA₁_𝒮
  have hA₂ : A₂ ∈ 𝒜 := h𝒮_mem.1 hA₂_er.2
  have hA₃ : A₃ ∈ 𝒜 := h𝒮_mem.1 hA₃_er.2.2
  have h12 : A₁ ≠ A₂ := hA₂_er.1.symm
  have h13 : A₁ ≠ A₃ := hA₃_er.2.1.symm
  have h23 : A₂ ≠ A₃ := hA₃_er.1.symm
  -- By minimality of `𝒮`, each `𝒮.erase A_i` IS covered by some maximal dangerous set.
  have hex_cover_erase : ∀ A ∈ 𝒮, ∃ X ∈ 𝒟, (∀ B ∈ 𝒮.erase A, B ⊆ X) ∧ ¬ A ⊆ X := by
    intro A hA
    have hnot_uncov : 𝒮.erase A ∉ Uncov := by
      intro hmem
      have hle := h𝒮_min (𝒮.erase A) hmem
      rw [Finset.card_erase_of_mem hA] at hle
      omega
    rw [Finset.mem_filter, Finset.mem_powerset] at hnot_uncov
    have hsub : 𝒮.erase A ⊆ 𝒜 := (Finset.erase_subset A 𝒮).trans h𝒮_mem.1
    push Not at hnot_uncov
    rcases hnot_uncov hsub with ⟨X, hX, hcov⟩
    refine ⟨X, hX, hcov, fun hAX => h𝒮_mem.2 X hX fun B hB => ?_⟩
    by_cases hBA : B = A
    · exact hBA ▸ hAX
    · exact hcov B (Finset.mem_erase.mpr ⟨hBA, hB⟩)
  rcases hex_cover_erase A₃ hA₃_er.2.2 with ⟨X, hX, hX_cov, hA₃_nX⟩
  rcases hex_cover_erase A₂ hA₂_er.2 with ⟨Y, hY, hY_cov, hA₂_nY⟩
  rcases hex_cover_erase A₁ hA₁_𝒮 with ⟨Z, hZ, hZ_cov, hA₁_nZ⟩
  have hA₁X : A₁ ⊆ X := hX_cov A₁ (Finset.mem_erase.mpr ⟨h13, hA₁_𝒮⟩)
  have hA₂X : A₂ ⊆ X := hX_cov A₂ (Finset.mem_erase.mpr ⟨h23, hA₂_er.2⟩)
  have hA₁Y : A₁ ⊆ Y := hY_cov A₁ (Finset.mem_erase.mpr ⟨h12, hA₁_𝒮⟩)
  have hA₃Y : A₃ ⊆ Y := hY_cov A₃ (Finset.mem_erase.mpr ⟨h23.symm, hA₃_er.2.2⟩)
  have hA₂Z : A₂ ⊆ Z := hZ_cov A₂ (Finset.mem_erase.mpr ⟨h12.symm, hA₂_er.2⟩)
  have hA₃Z : A₃ ⊆ Z := hZ_cov A₃ (Finset.mem_erase.mpr ⟨h13.symm, hA₃_er.2.2⟩)
  have hX_m := (Finset.mem_filter.mp hX).2
  have hY_m := (Finset.mem_filter.mp hY).2
  have hZ_m := (Finset.mem_filter.mp hZ).2
  -- Show `(X ∩ Y) \ Z`, `(X ∩ Z) \ Y`, `(Y ∩ Z) \ X` are all `T`-separating!
  have hpair_sep : ∀ {A P Q R : Finset V},
      A ∈ 𝒜 → P ∈ 𝒟 → Q ∈ 𝒟 → R ∈ 𝒟 →
      A ⊆ P → A ⊆ Q → ¬ A ⊆ R → IsTSep T ((P ∩ Q) \ R) := by
    intro A P Q R hA hP hQ hR hAP hAQ hAnR
    have hA_m := (Finset.mem_filter.mp hA).2.1
    have hP_m := (Finset.mem_filter.mp hP).2
    have hR_m := (Finset.mem_filter.mp hR).2
    refine ⟨?_, ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsubT : A ∩ T ⊆ R := by
        intro t ht
        rw [Finset.mem_inter] at ht
        by_contra htR
        have hmem : t ∈ ((P ∩ Q) \ R) ∩ T :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hAP ht.1, hAQ ht.1⟩, htR⟩, ht.2⟩
        rw [hemp] at hmem; exact Finset.notMem_empty t hmem
      have hAR := hsuper_b hA_m.1 hA_m.2.1 hA_m.2.2.1 hR_m.1.1 hR_m.1.2.1 hR_m.1.2.2 hsubT
      have heq := hR_m.2 (A ∪ R) ⟨by simp [hA_m.1, hR_m.1.1], hAR.1, hAR.2.trans hR_m.1.2.2⟩ Finset.subset_union_right
      exact hAnR (heq ▸ Finset.subset_union_left)
    · rcases hP_m.1.2.1.2 with ⟨t, ht⟩
      rw [Finset.mem_sdiff] at ht
      exact ⟨t, Finset.mem_sdiff.mpr ⟨ht.1, fun h => ht.2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1⟩⟩
  have hP_sep : IsTSep T ((X ∩ Y) \ Z) := hpair_sep hA₁ hX hY hZ hA₁X hA₁Y hA₁_nZ
  have hQ_sep : IsTSep T ((X ∩ Z) \ Y) := hpair_sep hA₂ hX hZ hY hA₂X hA₂Z hA₂_nY
  have hR_sep : IsTSep T ((Y ∩ Z) \ X) := hpair_sep hA₃ hY hZ hX hA₃Y hA₃Z hA₃_nX
  -- Plug into the 3-set cut inequality: `cut M (X ∪ Y ∪ Z) ≤ 3`!
  let U := X ∪ Y ∪ Z
  have h3 := cut_three_sets_le M X Y Z
  have hP_ge : 2 * k ≤ cut M ((X ∩ Y) \ Z) := hmin.1 _ hP_sep
  have hQ_ge : 2 * k ≤ cut M ((X ∩ Z) \ Y) := hmin.1 _ hQ_sep
  have hR_ge : 2 * k ≤ cut M ((Y ∩ Z) \ X) := hmin.1 _ hR_sep
  have hU_le3 : cut M U ≤ 3 := by
    dsimp only [U]
    have := hX_m.1.2.2; have := hY_m.1.2.2; have := hZ_m.1.2.2
    omega
  -- `U` contains `A₁, A₂, A₃`, which have 3 pairwise disjoint nonempty intersections with `N`, so `3 ≤ between M {w} U`.
  have hwU : w ∉ U := by simp [U, hX_m.1.1, hY_m.1.1, hZ_m.1.1]
  have hbet_U_ge3 : 3 ≤ between M {w} U := by
    have hdisj12 := h𝒜_disjN A₁ hA₁ A₂ hA₂ h12
    have hdisj13 := h𝒜_disjN A₁ hA₁ A₃ hA₃ h13
    have hdisj23 := h𝒜_disjN A₂ hA₂ A₃ hA₃ h23
    have hsubU : (A₁ ∩ N) ∪ (A₂ ∩ N) ∪ (A₃ ∩ N) ⊆ U := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_inter] at hz
      rcases hz with (⟨h1, _⟩ | ⟨h2, _⟩) | ⟨h3, _⟩
      · exact Finset.mem_union_left Z (Finset.mem_union_left Y (hA₁X h1))
      · exact Finset.mem_union_left Z (Finset.mem_union_left Y (hA₂X h2))
      · exact Finset.mem_union_left Z (Finset.mem_union_right X (hA₃Y h3))
    have h1_ge : 1 ≤ between M {w} (A₁ ∩ N) := by
      rcases (Finset.mem_filter.mp hA₁).2.1.2.2.2 with ⟨z, hz⟩
      exact (mem_mnbrs.mp (Finset.mem_inter.mp hz).2).trans_le (wt_le_between (Finset.mem_singleton_self w) hz)
    have h2_ge : 1 ≤ between M {w} (A₂ ∩ N) := by
      rcases (Finset.mem_filter.mp hA₂).2.1.2.2.2 with ⟨z, hz⟩
      exact (mem_mnbrs.mp (Finset.mem_inter.mp hz).2).trans_le (wt_le_between (Finset.mem_singleton_self w) hz)
    have h3_ge : 1 ≤ between M {w} (A₃ ∩ N) := by
      rcases (Finset.mem_filter.mp hA₃).2.1.2.2.2 with ⟨z, hz⟩
      exact (mem_mnbrs.mp (Finset.mem_inter.mp hz).2).trans_le (wt_le_between (Finset.mem_singleton_self w) hz)
    have hdisj_12_3 : Disjoint ((A₁ ∩ N) ∪ (A₂ ∩ N)) (A₃ ∩ N) :=
      Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    calc 3 ≤ between M {w} (A₁ ∩ N) + between M {w} (A₂ ∩ N) + between M {w} (A₃ ∩ N) := by omega
      _ = between M {w} ((A₁ ∩ N) ∪ (A₂ ∩ N) ∪ (A₃ ∩ N)) := by
          rw [between_union_disjoint_right M {w} _ _ hdisj_12_3,
              between_union_disjoint_right M {w} _ _ hdisj12]
      _ ≤ between M {w} U := between_mono_right M {w} hsubU
  -- Let `D = Uᶜ.erase w`. Then `cut M U = between M {w} U + between M D U`, forcing `between M D U = 0` and `between M {w} U = 3`.
  let D : Finset V := Uᶜ.erase w
  have hwUc : w ∈ Uᶜ := Finset.mem_compl.mpr hwU
  have hUc_eq : Uᶜ = insert w D := (Finset.insert_erase hwUc).symm
  have hcut_U_split : cut M U = between M {w} U + between M D U := by
    unfold cut
    rw [between_comm M U Uᶜ, hUc_eq, ← Finset.singleton_union,
      between_union_disjoint_left M {w} D U (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase w Uᶜ))]
  have hbet_U_eq3 : between M {w} U = 3 := by omega
  have hDU_zero : between M D U = 0 := by omega
  -- `U` cannot be `T`-separating (since `X ⊂ U` and `X` is maximal dangerous, so `cut M U ≥ 2k + 2 ≥ 4 > 3`).
  have hT_sub_U : T ⊆ U := by
    by_contra hnsub
    have hU_sep : IsTSep T U := by
      refine ⟨?_, ?_⟩
      · rcases hX_m.1.2.1.1 with ⟨t, ht⟩
        rw [Finset.mem_inter] at ht
        exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_union_left Z (Finset.mem_union_left Y ht.1), ht.2⟩⟩
      · rw [Finset.not_subset] at hnsub
        rcases hnsub with ⟨t, htT, htU⟩
        exact ⟨t, Finset.mem_sdiff.mpr ⟨htT, htU⟩⟩
    have hU_ge : 2 * k + 2 ≤ cut M U := by
      by_contra hlt
      have hU_dang : IsDang U := ⟨hwU, hU_sep, by omega⟩
      have hXU : X ⊆ U := fun z hz => Finset.mem_union_left Z (Finset.mem_union_left Y hz)
      have heq := hX_m.2 U hU_dang hXU
      -- Contradicts `A₃ ⊆ Y ⊆ U` and `¬ A₃ ⊆ X`!
      apply hA₃_nX
      rw [← heq]
      exact hA₃Y.trans (fun z hz => Finset.mem_union_left Z (Finset.mem_union_right X hz))
    omega
  -- Since `mdeg M w ≥ 4` and `between M {w} U = 3`, there is an edge from `w` to some `d ∈ D`!
  have hmdeg_split : mdeg M w = between M {w} U + between M {w} D := by
    rw [← cut_singleton]
    have hcomp : ({w} : Finset V)ᶜ = U ∪ D := by
      ext x; simp [D]; by_cases hxw : x = w
      · subst hxw; simp [hwU]
      · simp [hxw, em]
    unfold cut
    rw [hcomp]
    have hdisj : Disjoint U D := by
      rw [Finset.disjoint_left]
      intro x hxU hxD
      rw [Finset.mem_erase, Finset.mem_compl] at hxD
      exact hxD.2 hxU
    exact between_union_disjoint_right M {w} U D hdisj
  have hbet_D_pos : 0 < between M {w} D := by omega
  have hex_d : ∃ d ∈ D, 0 < M.wt s(w, d) := by
    by_contra hall
    push Not at hall
    have h0 : between M {w} D = 0 := by
      rw [between_singleton_left]
      exact Finset.sum_eq_zero fun d hd => Nat.eq_zero_of_le_zero (hall d hd)
    omega
  rcases hex_d with ⟨d, hdD, hwd_pos⟩
  -- By minimality of `M`, `(w, d)` crosses a tight `T`-separating set `S` (`w ∉ S`, `d ∈ S`, `cut M S = 2k`).
  rcases exists_tight_sep_of_minimal hmin hwd_pos with ⟨S, hwS, hdS, hS_sep, hS_cut⟩
  -- Split `S` into `S ∩ U` and `S ∩ D`; since `D ∩ T = ∅`, `S ∩ U` is still `T`-separating!
  let SU := S ∩ U
  let SD := S ∩ D
  have hS_eq : S = SU ∪ SD := by
    ext x
    simp only [SU, SD, Finset.mem_union, Finset.mem_inter, D, Finset.mem_erase, Finset.mem_compl]
    constructor
    · intro hxS
      have hxw : x ≠ w := fun h => hwS (h ▸ hxS)
      by_cases hxU : x ∈ U
      · exact Or.inl ⟨hxS, hxU⟩
      · exact Or.inr ⟨hxS, hxw, hxU⟩
    · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
  have hdisj_SU_SD : Disjoint SU SD := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_inter] at h1 h2
    rw [Finset.mem_erase, Finset.mem_compl] at h2
    exact h2.2.2 h1.2
  have hbet_SUSD : between M SU SD = 0 := by
    have hle : between M SU SD ≤ between M U D :=
      (between_mono_left M Finset.inter_subset_right SD).trans
        (between_mono_right M U Finset.inter_subset_right)
    rw [between_comm M U D, hDU_zero] at hle
    omega
  have hcut_SD_pos : 1 ≤ cut M SD := by
    have hdSD : d ∈ SD := Finset.mem_inter.mpr ⟨hdS, hdD⟩
    have hwSD : w ∈ SDᶜ := by simp [SD, hwS]
    calc 1 ≤ M.wt s(d, w) := by rw [Sym2.eq_swap]; exact hwd_pos
      _ ≤ between M SD SDᶜ := wt_le_between hdSD hwSD
      _ = cut M SD := rfl
  have hSU_sep : IsTSep T SU := by
    refine ⟨?_, ?_⟩
    · rcases hS_sep.1 with ⟨t, ht⟩
      rw [Finset.mem_inter] at ht
      exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ht.1, hT_sub_U ht.2⟩, ht.2⟩⟩
    · rcases hS_sep.2 with ⟨t, ht⟩
      rw [Finset.mem_sdiff] at ht
      exact ⟨t, Finset.mem_sdiff.mpr ⟨ht.1, fun h => ht.2 (Finset.mem_inter.mp h).1⟩⟩
  have hSU_ge : 2 * k ≤ cut M SU := hmin.1 SU hSU_sep
  have hunion := cut_union_disjoint M hdisj_SU_SD
  rw [← hS_eq, hS_cut, hbet_SUSD] at hunion
  omega

end SplittingOff

/-!
## Section 4: Kriesell's Theorem for `|T| ∈ {3, 4}` (Deg-3 Structure & Peeling)
-/

section KriesellSmallT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Delete all edges incident to vertex `w`. -/
def delVertex (M : MGraph V) (w : V) : MGraph V where
  wt e := if w ∈ e then 0 else M.wt e
  loopless x := by split_ifs <;> simp [M.loopless x]

lemma delVertex_wt_of_not_mem (M : MGraph V) {w u v : V} (hu : u ≠ w) (hv : v ≠ w) :
    (delVertex M w).wt s(u, v) = M.wt s(u, v) := by
  dsimp [delVertex]
  rw [if_neg]
  simp [Sym2.mem_iff, hu.symm, hv.symm]

lemma delVertex_wt_left (M : MGraph V) (w u : V) : (delVertex M w).wt s(w, u) = 0 := by
  dsimp [delVertex]; rw [if_pos]; exact Sym2.mem_mk_left w u

lemma delVertex_wt_right (M : MGraph V) (w u : V) : (delVertex M w).wt s(u, w) = 0 := by
  dsimp [delVertex]; rw [if_pos]; exact Sym2.mem_mk_right u w

lemma cut_delVertex_of_notMem (M : MGraph V) {w : V} {X : Finset V} (hw : w ∉ X) :
    cut (delVertex M w) X + between M {w} X = cut M X := by
  simp only [cut_eq_sum_ite, between_singleton_left]
  have hsum : ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
      ((if u ∈ X ∧ v ∉ X then (delVertex M w).wt s(u, v) else 0) +
       (if u ∈ X ∧ v = w then M.wt s(u, v) else 0)) =
      ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, if u ∈ X ∧ v ∉ X then M.wt s(u, v) else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u ∈ X
    · have huw : u ≠ w := fun h => hw (h ▸ hu)
      by_cases hvw : v = w
      · subst hvw
        simp only [hu, hw, not_false_eq_true, and_self, ↓reduceIte, delVertex_wt_right, zero_add]
      · by_cases hv : v ∈ X
        · simp [hu, hv, hvw]
        · simp [hu, hv, hvw, delVertex_wt_of_not_mem M huw hvw]
    · simp [hu]
  simp_rw [Finset.sum_add_distrib] at hsum
  have hbet : ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (if u ∈ X ∧ v = w then M.wt s(u, v) else 0) =
      ∑ u ∈ X, M.wt s(w, u) := by
    calc ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (if u ∈ X ∧ v = w then M.wt s(u, v) else 0)
        = ∑ u ∈ Finset.univ, if u ∈ X then M.wt s(u, w) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ X <;> simp [hu]
      _ = ∑ u ∈ X, M.wt s(w, u) := by
          rw [← Finset.sum_filter]
          have hfx : Finset.univ.filter (fun u => u ∈ X) = X := by ext u; simp
          rw [hfx]
          exact Finset.sum_congr rfl fun u _ => M.wt_symm u w
  omega

lemma cut_delVertex_erase (M : MGraph V) (w : V) (S : Finset V) :
    cut (delVertex M w) (S.erase w) = cut (delVertex M w) S := by
  by_cases hw : w ∈ S
  · have h := cut_erase_eq (delVertex M w) hw
    have hdeg0 : mdeg (delVertex M w) w = 0 := by
      unfold mdeg; exact Finset.sum_eq_zero fun u _ => delVertex_wt_left M w u
    have hbet0 : between (delVertex M w) {w} (S.erase w) = 0 := by
      rw [between_singleton_left]; exact Finset.sum_eq_zero fun u _ => delVertex_wt_left M w u
    omega
  · rw [Finset.erase_eq_of_notMem hw]

/-- Key peeling lemma: deleting a non-terminal vertex `w ∉ T` of degree at most `3` drops
`T`-edge-connectivity by at most `1`! -/
lemma isTConn_delVertex_of_mdeg_le_three {M : MGraph V} {T : Finset V} {c : ℕ}
    (hconn : IsTConn M T c) {w : V} (hwT : w ∉ T) (hdeg : mdeg M w ≤ 3) :
    IsTConn (delVertex M w) T (c - 1) := by
  intro S hS
  rw [← cut_delVertex_erase M w S]
  let X := S.erase w
  have hwX : w ∉ X := Finset.notMem_erase w S
  have hX_sep : IsTSep T X := (isTSep_erase_nonterm hwT).mpr hS
  have hbet_sum : between M {w} X + between M {w} Xᶜ = mdeg M w := by
    rw [← between_union_disjoint_right M {w} X Xᶜ disjoint_compl_right, Finset.union_compl,
      mdeg_eq_between_singleton]
  have h1 := cut_delVertex_of_notMem M hwX
  have h2 : cut (delVertex M w) X + between M {w} Xᶜ = cut M (insert w X) := by
    have hins := cut_insert_eq M hwX
    omega
  by_cases hle1 : between M {w} X ≤ 1
  · have := hconn X hX_sep
    change c - 1 ≤ cut (delVertex M w) X
    omega
  · have hle2 : between M {w} Xᶜ ≤ 1 := by omega
    have := hconn (insert w X) ((isTSep_insert_nonterm hwT).mpr hX_sep)
    change c - 1 ≤ cut (delVertex M w) X
    omega

/-- Deleting a single edge drops `T`-edge-connectivity by at most `1`. -/
lemma isTConn_decEdge {M : MGraph V} {T : Finset V} {c : ℕ}
    (hconn : IsTConn M T c) {u v : V} (hpos : 0 < M.wt s(u, v)) :
    IsTConn (decEdge M u v) T (c - 1) := by
  intro S hS
  rw [cut_decEdge M hpos S]
  have := hconn S hS
  split_ifs <;> omega

/-- Adding one `T`-connector `G₁` on top of a `k`-packing of `M'` gives a `(k + 1)`-packing of `M`. -/
lemma hasSteinerPacking_succ_of_peel {M M' : MGraph V} {T : Finset V} {k : ℕ}
    (G₁ : SimpleGraph V)
    (hconn1 : ∀ x ∈ T, ∀ y ∈ T, G₁.Reachable x y)
    (hcap1 : ∀ e : Sym2 V, (e ∈ G₁.edgeSet → M'.wt e + 1 ≤ M.wt e) ∧ M'.wt e ≤ M.wt e)
    (hpack' : HasSteinerPacking M' T k) :
    HasSteinerPacking M T (k + 1) := by
  rcases hpack' with ⟨F', hreach', hcap'⟩
  let F : Fin (k + 1) → SimpleGraph V := Fin.cases G₁ F'
  refine ⟨F, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact hconn1
    · intro j; exact hreach' j
  · intro e
    have hsplit : (Finset.univ.filter (fun i : Fin (k + 1) => e ∈ (F i).edgeSet)).card =
        (if e ∈ G₁.edgeSet then 1 else 0) +
        (Finset.univ.filter (fun j : Fin k => e ∈ (F' j).edgeSet)).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rfl
    rw [hsplit]
    have h1 := hcap' e
    by_cases he : e ∈ G₁.edgeSet
    · rw [if_pos he]; have h2 := (hcap1 e).1 he; omega
    · rw [if_neg he]; have h2 := (hcap1 e).2; omega

private def liftGraphFromSubtype (T : Finset V) (G : SimpleGraph ↥T) : SimpleGraph V where
  Adj a b := ∃ (ha : a ∈ T) (hb : b ∈ T), G.Adj ⟨a, ha⟩ ⟨b, hb⟩
  symm := ⟨by rintro a b ⟨ha, hb, h⟩; exact ⟨hb, ha, h.symm⟩⟩
  loopless := ⟨by rintro a ⟨ha, _, h⟩; exact G.loopless.irrefl ⟨a, ha⟩ h⟩

/-- Restricting a multigraph with all active vertices in `T` to `↥T` and applying Nash-Williams/Tutte. -/
lemma hasSteinerPacking_of_all_active_in_T {M : MGraph V} {T : Finset V} {k : ℕ}
    (hT : T.Nonempty) (hconn : IsTConn M T (2 * k))
    (hinact : ∀ w : V, w ∉ T → mdeg M w = 0) :
    HasSteinerPacking M T k := by
  have : Nonempty ↥T := by rcases hT with ⟨v₀, hv₀⟩; exact ⟨⟨v₀, hv₀⟩⟩
  let MT : MGraph ↥T :=
    { wt := fun e => M.wt (Sym2.map Subtype.val e)
      loopless := fun v => by simp [M.loopless] }
  have hzero_out : ∀ {u v : V}, (u ∉ T ∨ v ∉ T) → M.wt s(u, v) = 0 := by
    intro u v hout
    rcases hout with hu | hv
    · have h0 := hinact u hu
      have hle : M.wt s(u, v) ≤ mdeg M u :=
        Finset.single_le_sum (f := fun z => M.wt s(u, z)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    · have h0 := hinact v hv
      have hle : M.wt s(v, u) ≤ mdeg M v :=
        Finset.single_le_sum (f := fun z => M.wt s(v, z)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      rw [Sym2.eq_swap]; omega
  have hMT_conn : IsGlobalConn MT (2 * k) := by
    intro S hS hSc
    let S' : Finset V := S.image Subtype.val
    have hS'_sep : IsTSep T S' := by
      refine ⟨?_, ?_⟩
      · rcases hS with ⟨x, hx⟩
        exact ⟨x.1, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, x.2⟩⟩
      · rcases hSc with ⟨y, hy⟩
        refine ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, ?_⟩⟩
        rw [Finset.mem_image]
        rintro ⟨z, hzS, hzy⟩
        exact (Finset.mem_compl.mp hy) (Subtype.ext hzy ▸ hzS)
    have hcut_eq : cut MT S = cut M S' := by
      unfold cut between
      have hinner : ∀ x : ↥T, ∑ y ∈ Sᶜ, MT.wt s(x, y) = ∑ v ∈ S'ᶜ, M.wt s(x.1, v) := by
        intro x
        have hsub : Sᶜ.image Subtype.val ⊆ S'ᶜ := by
          intro v hv
          rw [Finset.mem_image] at hv
          rcases hv with ⟨y, hy, rfl⟩
          rw [Finset.mem_compl, Finset.mem_image]
          rintro ⟨z, hz, hzy⟩
          exact (Finset.mem_compl.mp hy) (Subtype.ext hzy ▸ hz)
        calc ∑ y ∈ Sᶜ, MT.wt s(x, y)
            = ∑ v ∈ Sᶜ.image Subtype.val, M.wt s(x.1, v) := by
              rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
              rfl
          _ = ∑ v ∈ S'ᶜ, M.wt s(x.1, v) := by
              refine Finset.sum_subset hsub fun v hv hv_not => ?_
              apply hzero_out; right
              intro hvT
              apply hv_not
              rw [Finset.mem_image]
              refine ⟨⟨v, hvT⟩, Finset.mem_compl.mpr ?_, rfl⟩
              intro hmem
              exact (Finset.mem_compl.mp hv) (Finset.mem_image.mpr ⟨⟨v, hvT⟩, hmem, rfl⟩)
      calc ∑ x ∈ S, ∑ y ∈ Sᶜ, MT.wt s(x, y)
          = ∑ x ∈ S, ∑ v ∈ S'ᶜ, M.wt s(x.1, v) := Finset.sum_congr rfl fun x _ => hinner x
        _ = ∑ u ∈ S', ∑ v ∈ S'ᶜ, M.wt s(u, v) :=
            (Finset.sum_image (f := fun u => ∑ v ∈ S'ᶜ, M.wt s(u, v))
              (fun _ _ _ _ h => Subtype.ext h)).symm
    rw [hcut_eq]
    exact hconn S' hS'_sep
  rcases nash_williams_tutte MT k hMT_conn with ⟨FT, hFT_reach, hFT_cap⟩
  refine ⟨fun i => liftGraphFromSubtype T (FT i), ?_, ?_⟩
  · intro i x hx y hy
    rcases hFT_reach i ⟨x, hx⟩ (Finset.mem_univ _) ⟨y, hy⟩ (Finset.mem_univ _) with ⟨p⟩
    have hwalk : ∀ {a b : ↥T}, (FT i).Walk a b → (liftGraphFromSubtype T (FT i)).Reachable a.1 b.1 := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons a1 b1 b2 hab _ ih =>
        have hadj : (liftGraphFromSubtype T (FT i)).Adj a1.1 b1.1 := ⟨a1.2, b1.2, hab⟩
        exact hadj.reachable.trans ih
    exact hwalk p
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : a ∈ T ∧ b ∈ T
      · have hsub : Finset.univ.filter (fun i : Fin k => s(a, b) ∈ (liftGraphFromSubtype T (FT i)).edgeSet) ⊆
            Finset.univ.filter (fun i : Fin k => s(⟨a, hab.1⟩, ⟨b, hab.2⟩) ∈ (FT i).edgeSet) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          rcases hi.2 with ⟨_, _, hadj⟩
          exact ⟨Finset.mem_univ i, hadj⟩
        have hle := (Finset.card_le_card hsub).trans (hFT_cap s(⟨a, hab.1⟩, ⟨b, hab.2⟩))
        simpa [MT] using hle
      · refine le_trans ?_ (Nat.zero_le (M.wt s(a, b)))
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro i _ ⟨ha, hb, _⟩
        exact hab ⟨ha, hb⟩

/-- Lemma D1: An unsplittable degree-3 non-terminal vertex `w ∉ T` has 3 pairwise distinct
neighbors `u₁, u₂, u₃` (each with weight `1`) and 3 pairwise disjoint tight `T`-separating sets
`B₁, B₂, B₃ ⊆ V \ {w}` with `u_i ∈ B_i` and `cut M B_i = 2 * k`. -/
private lemma deg3_unsplittable_structure {M : MGraph V} {T : Finset V} {k : ℕ}
    (hk : 1 ≤ k) (hconn : IsTConn M T (2 * k))
    {w : V} (hwT : w ∉ T) (hdeg3 : mdeg M w = 3)
    (hunsp : ∀ u v : V, ValidSplitPair M w u v → ¬ IsTConn (splitOff M w u v) T (2 * k)) :
    ∃ u₁ u₂ u₃ : V, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      mnbrs M w = {u₁, u₂, u₃} ∧
      M.wt s(w, u₁) = 1 ∧ M.wt s(w, u₂) = 1 ∧ M.wt s(w, u₃) = 1 ∧
      ∃ B₁ B₂ B₃ : Finset V,
        w ∉ B₁ ∧ w ∉ B₂ ∧ w ∉ B₃ ∧
        Disjoint B₁ B₂ ∧ Disjoint B₁ B₃ ∧ Disjoint B₂ B₃ ∧
        IsTSep T B₁ ∧ IsTSep T B₂ ∧ IsTSep T B₃ ∧
        cut M B₁ = 2 * k ∧ cut M B₂ = 2 * k ∧ cut M B₃ = 2 * k ∧
        u₁ ∈ B₁ ∧ u₂ ∈ B₂ ∧ u₃ ∈ B₃ := by
  have hfact1 : ∀ X : Finset V, w ∉ X → IsTSep T X → cut M X ≤ 2 * k + 1 →
      between M {w} X ≤ 2 := by
    intro X hwX hX hcut
    have hins := cut_insert_eq M hwX
    have hge : 2 * k ≤ cut M (insert w X) := hconn (insert w X) ((isTSep_insert_nonterm hwT).mpr hX)
    omega
  have hblock : ∀ u v : V, ValidSplitPair M w u v →
      ∃ X : Finset V, w ∉ X ∧ IsTSep T X ∧ cut M X ≤ 2 * k + 1 ∧ u ∈ X ∧ v ∈ X := by
    intro u v hp
    have hnot := hunsp u v hp
    rw [isTConn_splitOff_iff (by omega) hconn hp] at hnot
    push Not at hnot
    rcases hnot with ⟨X, hwX, hX, huX, hvX, hlt⟩
    exact ⟨X, hwX, hX, by omega, huX, hvX⟩
  -- Every neighbor `u ∈ mnbrs M w` has `M.wt s(w, u) = 1`.
  have hwt1 : ∀ u ∈ mnbrs M w, M.wt s(w, u) = 1 := by
    intro u hu
    have hpos : 1 ≤ M.wt s(w, u) := mem_mnbrs.mp hu
    by_contra hne1
    have hge2 : 2 ≤ M.wt s(w, u) := by omega
    by_cases h3 : M.wt s(w, u) = 3
    · have hp : ValidSplitPair M w u u := ⟨ne_of_mem_mnbrs hu, ne_of_mem_mnbrs hu, by simp [hge2]⟩
      rcases hblock u u hp with ⟨X, hwX, hX, hcut, huX, _⟩
      have hbet := hfact1 X hwX hX hcut
      have hle : M.wt s(w, u) ≤ between M {w} X := wt_le_between (Finset.mem_singleton_self w) huX
      omega
    · have h2 : M.wt s(w, u) = 2 := by
        have hle : M.wt s(w, u) ≤ mdeg M w :=
          Finset.single_le_sum (f := fun z => M.wt s(w, z)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      have hex_v : ∃ v ∈ mnbrs M w, v ≠ u := by
        by_contra hall
        push Not at hall
        have hsub : mnbrs M w = {u} := by
          ext z; constructor
          · intro hz; exact Finset.mem_singleton.mpr (hall z hz)
          · intro hz; rw [Finset.mem_singleton.mp hz]; exact hu
        rw [mdeg_eq_sum_mnbrs, hsub, Finset.sum_singleton] at hdeg3
        omega
      rcases hex_v with ⟨v, hv, hvu⟩
      have hp : ValidSplitPair M w u v := validSplitPair_of_mnbrs hu hv hvu.symm
      rcases hblock u v hp with ⟨X, hwX, hX, hcut, huX, hvX⟩
      have hbet := hfact1 X hwX hX hcut
      have hsub : ({u, v} : Finset V) ⊆ X := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have h3le : 3 ≤ between M {w} X := by
        rw [between_singleton_left]
        calc 3 ≤ M.wt s(w, u) + M.wt s(w, v) := by have := mem_mnbrs.mp hv; omega
          _ = ∑ z ∈ ({u, v} : Finset V), M.wt s(w, z) := (Finset.sum_pair (f := fun z => M.wt s(w, z)) hvu.symm).symm
          _ ≤ ∑ z ∈ X, M.wt s(w, z) := Finset.sum_le_sum_of_subset hsub
      omega
  have hcard3 : (mnbrs M w).card = 3 := by
    have hsum : mdeg M w = ∑ _u ∈ mnbrs M w, 1 := by
      rw [mdeg_eq_sum_mnbrs]
      exact Finset.sum_congr rfl fun u hu => hwt1 u hu
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    omega
  rcases Finset.card_eq_three.mp hcard3 with ⟨u₁, u₂, u₃, h12, h13, h23, hnbrs_eq⟩
  have hu₁ : u₁ ∈ mnbrs M w := by rw [hnbrs_eq]; simp
  have hu₂ : u₂ ∈ mnbrs M w := by rw [hnbrs_eq]; simp
  have hu₃ : u₃ ∈ mnbrs M w := by rw [hnbrs_eq]; simp
  have hwt₁ : M.wt s(w, u₁) = 1 := hwt1 u₁ hu₁
  have hwt₂ : M.wt s(w, u₂) = 1 := hwt1 u₂ hu₂
  have hwt₃ : M.wt s(w, u₃) = 1 := hwt1 u₃ hu₃
  have hex_tight_solo : ∀ a b c : V, a ∈ mnbrs M w → b ∈ mnbrs M w → c ∈ mnbrs M w →
      a ≠ b → a ≠ c → b ≠ c →
      ∃ A : Finset V, w ∉ A ∧ IsTSep T A ∧ cut M A = 2 * k ∧ a ∈ A ∧ b ∉ A ∧ c ∉ A := by
    intro a b c ha hb hc hab hac hbc
    have hp : ValidSplitPair M w b c := validSplitPair_of_mnbrs hb hc hbc
    rcases hblock b c hp with ⟨X, hwX, hX, hcut, hbX, hcX⟩
    have hbet_ge2 : 2 ≤ between M {w} X := by
      rw [between_singleton_left]
      have hsub : ({b, c} : Finset V) ⊆ X := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      calc 2 ≤ M.wt s(w, b) + M.wt s(w, c) := by rw [hwt1 b hb, hwt1 c hc]
        _ = ∑ z ∈ ({b, c} : Finset V), M.wt s(w, z) := (Finset.sum_pair (f := fun z => M.wt s(w, z)) hbc).symm
        _ ≤ ∑ z ∈ X, M.wt s(w, z) := Finset.sum_le_sum_of_subset hsub
    have ha_nX : a ∉ X := by
      intro haX
      have hbet := hfact1 X hwX hX hcut
      have hsub : ({a, b, c} : Finset V) ⊆ X := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have h3le : 3 ≤ between M {w} X := by
        rw [between_singleton_left]
        calc 3 = M.wt s(w, a) + (M.wt s(w, b) + M.wt s(w, c)) := by rw [hwt1 a ha, hwt1 b hb, hwt1 c hc]
          _ = ∑ z ∈ ({a, b, c} : Finset V), M.wt s(w, z) := by
              rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
          _ ≤ ∑ z ∈ X, M.wt s(w, z) := Finset.sum_le_sum_of_subset hsub
      omega
    have hins := cut_insert_eq M hwX
    have hins_sep : IsTSep T (insert w X) := (isTSep_insert_nonterm hwT).mpr hX
    have hins_ge : 2 * k ≤ cut M (insert w X) := hconn _ hins_sep
    have hins_eq : cut M (insert w X) = 2 * k := by omega
    refine ⟨(insert w X)ᶜ, by simp, isTSep_compl hins_sep, by rw [cut_compl, hins_eq], ?_, ?_, ?_⟩
    · simp [ha_nX, ne_of_mem_mnbrs ha]
    · simp [hbX]
    · simp [hcX]
  rcases hex_tight_solo u₁ u₂ u₃ hu₁ hu₂ hu₃ h12 h13 h23 with ⟨A₁, hwA₁, hA₁_sep, hA₁_cut, h1A₁, h2A₁, h3A₁⟩
  rcases hex_tight_solo u₂ u₁ u₃ hu₂ hu₁ hu₃ h12.symm h23 h13 with ⟨A₂, hwA₂, hA₂_sep, hA₂_cut, h2A₂, h1A₂, h3A₂⟩
  rcases hex_tight_solo u₃ u₁ u₂ hu₃ hu₁ hu₂ h13.symm h23.symm h12 with ⟨A₃, hwA₃, hA₃_sep, hA₃_cut, h3A₃, h1A₃, h2A₃⟩
  have huncross : ∀ {A B : Finset V} {a b : V},
      a ∈ mnbrs M w → b ∈ mnbrs M w → a ≠ b →
      w ∉ A → w ∉ B → IsTSep T A → IsTSep T B → cut M A = 2 * k → cut M B = 2 * k →
      a ∈ A → b ∉ A → b ∈ B → a ∉ B →
      IsTSep T (A \ B) ∧ IsTSep T (B \ A) ∧ cut M (A \ B) = 2 * k ∧ cut M (B \ A) = 2 * k := by
    intro A B a b ha hb hab hwA hwB hA hB hAc hBc haA hbA hbB haB
    rcases isTSep_crossing hA hB with ⟨hinter, hunion⟩ | ⟨hd1, hd2⟩
    · exfalso
      have hsub := cut_submodular M A B
      have hge1 := hconn (A ∩ B) hinter
      have hge2 := hconn (A ∪ B) hunion
      have hu_cut : cut M (A ∪ B) = 2 * k := by omega
      have hbet2 : 2 ≤ between M {w} (A ∪ B) := by
        rw [between_singleton_left]
        have hsub2 : ({a, b} : Finset V) ⊆ A ∪ B := by
          intro z hz; simp at hz; rcases hz with rfl | rfl
          · exact Finset.mem_union_left B haA
          · exact Finset.mem_union_right A hbB
        calc 2 = M.wt s(w, a) + M.wt s(w, b) := by rw [hwt1 a ha, hwt1 b hb]
          _ = ∑ z ∈ ({a, b} : Finset V), M.wt s(w, z) := (Finset.sum_pair (f := fun z => M.wt s(w, z)) hab).symm
          _ ≤ ∑ z ∈ A ∪ B, M.wt s(w, z) := Finset.sum_le_sum_of_subset hsub2
      have hwAB : w ∉ A ∪ B := by simp [hwA, hwB]
      have hins := cut_insert_eq M hwAB
      have hins_ge := hconn (insert w (A ∪ B)) ((isTSep_insert_nonterm hwT).mpr hunion)
      omega
    · have hcosub := cut_cosubmodular M A B
      have hge1 := hconn (A \ B) hd1
      have hge2 := hconn (B \ A) hd2
      exact ⟨hd1, hd2, by omega, by omega⟩
  -- Uncross `(A₁, A₂)` -> `(A₁', A₂')`, then `(A₁', A₃)` -> `(B₁, A₃')`, then `(A₂', A₃')` -> `(B₂, B₃)`.
  rcases huncross hu₁ hu₂ h12 hwA₁ hwA₂ hA₁_sep hA₂_sep hA₁_cut hA₂_cut h1A₁ h2A₁ h2A₂ h1A₂ with
    ⟨hA₁'_sep, hA₂'_sep, hA₁'_cut, hA₂'_cut⟩
  let A₁' := A₁ \ A₂
  let A₂' := A₂ \ A₁
  rcases huncross hu₁ hu₃ h13 (by simp [hwA₁]) hwA₃ hA₁'_sep hA₃_sep hA₁'_cut hA₃_cut
    (Finset.mem_sdiff.mpr ⟨h1A₁, h1A₂⟩) (by simp [h3A₁]) h3A₃ (by simp [h1A₃]) with
    ⟨hB₁_sep, hA₃'_sep, hB₁_cut, hA₃'_cut⟩
  let B₁ := A₁' \ A₃
  let A₃' := A₃ \ A₁'
  rcases huncross hu₂ hu₃ h23 (by simp [hwA₂]) (by simp [hwA₃]) hA₂'_sep hA₃'_sep hA₂'_cut hA₃'_cut
    (Finset.mem_sdiff.mpr ⟨h2A₂, h2A₁⟩) (by simp [h3A₂]) (Finset.mem_sdiff.mpr ⟨h3A₃, by simp [h3A₁]⟩)
    (by simp [h2A₃]) with ⟨hB₂_sep, hB₃_sep, hB₂_cut, hB₃_cut⟩
  let B₂ := A₂' \ A₃'
  let B₃ := A₃' \ A₂'
  refine ⟨u₁, u₂, u₃, h12, h13, h23, hnbrs_eq, hwt₁, hwt₂, hwt₃, B₁, B₂, B₃,
    by simp [B₁, A₁', hwA₁], by simp [B₂, A₂', hwA₂], by simp [B₃, A₃', hwA₃],
    ?_, ?_, ?_, hB₁_sep, hB₂_sep, hB₃_sep, hB₁_cut, hB₂_cut, hB₃_cut,
    ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x h1 h2; simp [B₁, B₂, A₁', A₂'] at h1 h2; exact h1.1.2 h2.1.1
  · rw [Finset.disjoint_left]; intro x h1 h2; simp [B₁, B₃, A₁', A₃'] at h1 h2; exact h1.2 h2.1.1
  · rw [Finset.disjoint_left]; intro x h1 h2; simp [B₂, B₃] at h1 h2; exact h1.2 h2.1
  · simp [B₁, A₁', h1A₁, h1A₂, h1A₃]
  · simp [B₂, A₂', A₃', h2A₂, h2A₁, h2A₃]
  · simp [B₃, A₃', A₂', A₁', h3A₃, h3A₁, h3A₂]

/-- Lemma D2 (Two-neighbor inside lemma + singleton-terminal lemma):
If `B ⊆ V \ {w}` is tight (`cut M B = 2k`), `u ∈ B` with `M.wt s(w, u) ≥ 1`, `u ∉ T`, and
`u` is unsplittable of degree 3, then:
(a) both other neighbors `v₁, v₂` of `u` lie in `B.erase u` and `cut M (B.erase u) = 2k + 1`, and
(b) if `(B ∩ T).card = 1`, we get a contradiction (hence `u ∈ T`)! -/
private lemma deg3_neighbor_in_tight_set {M : MGraph V} {T : Finset V} {k : ℕ}
    (hk : 1 ≤ k) (hconn : IsTConn M T (2 * k))
    {w u : V} {B : Finset V} (hwB : w ∉ B) (huB : u ∈ B) (hpos : 0 < M.wt s(w, u))
    (hB_sep : IsTSep T B) (hB_cut : cut M B = 2 * k)
    (huT : u ∉ T) (hdeg_u : mdeg M u = 3)
    (hunsp_u : ∀ a b : V, ValidSplitPair M u a b → ¬ IsTConn (splitOff M u a b) T (2 * k)) :
    (∀ z ∈ mnbrs M u, z ≠ w → z ∈ B.erase u) ∧ (B ∩ T).card ≠ 1 := by
  have hB'_sep : IsTSep T (B.erase u) := (isTSep_erase_nonterm huT).mpr hB_sep
  have hB'_ge : 2 * k ≤ cut M (B.erase u) := hconn _ hB'_sep
  have herase := cut_erase_eq M huB
  have hw_not_B' : w ∉ B.erase u := fun h => hwB (Finset.mem_of_mem_erase h)
  have hbet_le2 : between M {u} (B.erase u) ≤ 2 := by
    have hsum : between M {u} (B.erase u) + M.wt s(u, w) ≤ mdeg M u := by
      rw [between_singleton_left, mdeg]
      have hsub : insert w (B.erase u) ⊆ Finset.univ := Finset.subset_univ _
      calc (∑ z ∈ B.erase u, M.wt s(u, z)) + M.wt s(u, w)
          = ∑ z ∈ insert w (B.erase u), M.wt s(u, z) := by
            rw [Finset.sum_insert hw_not_B', add_comm]
        _ ≤ ∑ z ∈ Finset.univ, M.wt s(u, z) := Finset.sum_le_sum_of_subset hsub
    have hwu : 1 ≤ M.wt s(u, w) := by rw [Sym2.eq_swap]; exact hpos
    omega
  have hbet_eq2 : between M {u} (B.erase u) = 2 := by omega
  have hB'_cut : cut M (B.erase u) = 2 * k + 1 := by omega
  rcases deg3_unsplittable_structure hk hconn huT hdeg_u hunsp_u with
    ⟨v₁, v₂, v₃, hv12, hv13, hv23, hnbrs_u, hwt1, hwt2, hwt3,
     C₁, C₂, C₃, huC₁, huC₂, huC₃, hC12, hC13, hC23,
     hC₁_sep, hC₂_sep, hC₃_sep, hC₁_cut, hC₂_cut, hC₃_cut, hv1C, hv2C, hv3C⟩
  have hmem_B' : ∀ z ∈ mnbrs M u, z ≠ w → z ∈ B.erase u := by
    intro z hz hzw
    by_contra hz_not
    have hsub : ({w, z} : Finset V) ⊆ (B.erase u)ᶜ := by
      intro x hx; simp at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_compl.mpr hw_not_B'
      · exact Finset.mem_compl.mpr hz_not
    have hcomp_ge : 2 ≤ between M {u} (B.erase u)ᶜ := by
      rw [between_singleton_left]
      calc 2 ≤ M.wt s(u, w) + M.wt s(u, z) := by
            have h1 : 1 ≤ M.wt s(u, w) := by rw [Sym2.eq_swap]; exact hpos
            have h2 : 1 ≤ M.wt s(u, z) := mem_mnbrs.mp hz
            omega
        _ = ∑ x ∈ ({w, z} : Finset V), M.wt s(u, x) := (Finset.sum_pair (f := fun x => M.wt s(u, x)) hzw.symm).symm
        _ ≤ ∑ x ∈ (B.erase u)ᶜ, M.wt s(u, x) := Finset.sum_le_sum_of_subset hsub
    have htot : between M {u} (B.erase u) + between M {u} (B.erase u)ᶜ = mdeg M u := by
      rw [← between_union_disjoint_right M {u} _ _ disjoint_compl_right, Finset.union_compl,
        mdeg_eq_between_singleton]
    omega
  refine ⟨hmem_B', ?_⟩
  intro hcard1
  -- Since `w ∈ mnbrs M u = {v₁, v₂, v₃}`, two of `C₁, C₂, C₃` correspond to neighbors `a, b ≠ w` in `B.erase u`.
  have hw_nbr : w ∈ mnbrs M u := by rw [mem_mnbrs, Sym2.eq_swap]; exact hpos
  rw [hnbrs_u] at hw_nbr
  -- Extract two disjoint tight sets `D₁, D₂` (not containing `u`) with neighbors `a ∈ D₁ ∩ B'`, `b ∈ D₂ ∩ B'`.
  have hex_two : ∃ (a b : V) (D₁ D₂ : Finset V),
      a ∈ B.erase u ∧ b ∈ B.erase u ∧ 0 < M.wt s(u, a) ∧ 0 < M.wt s(u, b) ∧
      u ∉ D₁ ∧ u ∉ D₂ ∧ Disjoint D₁ D₂ ∧ IsTSep T D₁ ∧ IsTSep T D₂ ∧
      cut M D₁ = 2 * k ∧ cut M D₂ = 2 * k ∧ a ∈ D₁ ∧ b ∈ D₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_nbr
    rcases hw_nbr with rfl | rfl | rfl
    · exact ⟨v₂, v₃, C₂, C₃,
        hmem_B' v₂ (by rw [hnbrs_u]; simp) hv12.symm, hmem_B' v₃ (by rw [hnbrs_u]; simp) hv13.symm,
        by omega, by omega, huC₂, huC₃, hC23, hC₂_sep, hC₃_sep, hC₂_cut, hC₃_cut, hv2C, hv3C⟩
    · exact ⟨v₁, v₃, C₁, C₃,
        hmem_B' v₁ (by rw [hnbrs_u]; simp) hv12, hmem_B' v₃ (by rw [hnbrs_u]; simp) hv23.symm,
        by omega, by omega, huC₁, huC₃, hC13, hC₁_sep, hC₃_sep, hC₁_cut, hC₃_cut, hv1C, hv3C⟩
    · exact ⟨v₁, v₂, C₁, C₂,
        hmem_B' v₁ (by rw [hnbrs_u]; simp) hv13, hmem_B' v₂ (by rw [hnbrs_u]; simp) hv23,
        by omega, by omega, huC₁, huC₂, hC12, hC₁_sep, hC₂_sep, hC₁_cut, hC₂_cut, hv1C, hv2C⟩
  rcases hex_two with ⟨a, b, D₁, D₂, haB', hbB', hwa, hwb, huD₁, huD₂, hD12, hD₁_sep, hD₂_sep, hD₁_cut, hD₂_cut, haD₁, hbD₂⟩
  -- Since `(B ∩ T).card = 1` and `D₁, D₂` are disjoint, one of `D₁, D₂` misses `B ∩ T`!
  rcases Finset.card_eq_one.mp hcard1 with ⟨t₀, ht₀_eq⟩
  have hex_miss : ∃ (x : V) (D : Finset V),
      x ∈ B.erase u ∧ 0 < M.wt s(u, x) ∧ u ∉ D ∧ IsTSep T D ∧ cut M D = 2 * k ∧
      x ∈ D ∧ t₀ ∉ D := by
    by_cases ht1 : t₀ ∈ D₁
    · have ht2 : t₀ ∉ D₂ := Finset.disjoint_left.mp hD12 ht1
      exact ⟨b, D₂, hbB', hwb, huD₂, hD₂_sep, hD₂_cut, hbD₂, ht2⟩
    · exact ⟨a, D₁, haB', hwa, huD₁, hD₁_sep, hD₁_cut, haD₁, ht1⟩
  rcases hex_miss with ⟨x, D, hxB', hux_pos, huD, hD_sep, hD_cut, hxD, ht₀D⟩
  -- Then `((B.erase u) ∩ D) ∩ T = ∅`, so `(B.erase u) \ D` and `D \ (B.erase u)` are both `T`-separating!
  have hnoT : ¬ (((B.erase u) ∩ D) ∩ T).Nonempty := by
    rintro ⟨t, ht⟩
    rw [Finset.mem_inter, Finset.mem_inter] at ht
    have htBT : t ∈ B ∩ T := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase ht.1.1, ht.2⟩
    rw [ht₀_eq, Finset.mem_singleton] at htBT
    exact ht₀D (htBT ▸ ht.1.2)
  rcases isTSep_crossing hB'_sep hD_sep with ⟨hinter, _⟩ | ⟨hd1, hd2⟩
  · exact hnoT hinter.1
  · have hcosub := cut_cosubmodular M (B.erase u) D
    have hge1 := hconn _ hd1
    have hge2 := hconn _ hd2
    have hbet : 1 ≤ between M (B.erase u ∩ D) (B.erase u ∪ D)ᶜ := by
      have hx_in : x ∈ B.erase u ∩ D := Finset.mem_inter.mpr ⟨hxB', hxD⟩
      have hu_out : u ∈ (B.erase u ∪ D)ᶜ := by simp [huD]
      have hpos_xu : 1 ≤ M.wt s(x, u) := by rw [Sym2.eq_swap]; exact hux_pos
      exact hpos_xu.trans (wt_le_between hx_in hu_out)
    omega

private lemma delVertex_delVertex_wt_left (M : MGraph V) (w₁ w₂ u : V) :
    (delVertex (delVertex M w₁) w₂).wt s(w₁, u) = 0 := by
  dsimp [delVertex]; split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (Sym2.mem_mk_left w₁ u) h2

private lemma mdeg_delVertex_le (M : MGraph V) (w v : V) : mdeg (delVertex M w) v ≤ mdeg M v := by
  unfold mdeg; refine Finset.sum_le_sum fun z _ => ?_; dsimp [delVertex]; split_ifs <;> omega

private lemma mem_T_of_deg3_tight_card1 {M : MGraph V} {T : Finset V} {k : ℕ}
    (hk : 1 ≤ k) (hconn : IsTConn M T (2 * k))
    (hdeg3_all : ∀ z : V, z ∉ T → 0 < mdeg M z → mdeg M z = 3)
    (hunsp_all : ∀ z : V, z ∉ T → ∀ a b : V, ValidSplitPair M z a b → ¬ IsTConn (splitOff M z a b) T (2 * k))
    {w u : V} {B : Finset V} (hwB : w ∉ B) (huB : u ∈ B) (hpos : 0 < M.wt s(w, u))
    (hBs : IsTSep T B) (hBc : cut M B = 2 * k) (hcard1 : (B ∩ T).card = 1) : u ∈ T := by
  by_contra huT
  have hu_pos : 0 < mdeg M u := by
    have hle : M.wt s(u, w) ≤ mdeg M u :=
      Finset.single_le_sum (f := fun z => M.wt s(u, z)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    rw [Sym2.eq_swap] at hle; omega
  exact (deg3_neighbor_in_tight_set hk hconn hwB huB hpos hBs hBc huT
    (hdeg3_all u huT hu_pos) (hunsp_all u huT)).2 hcard1

private lemma disjoint_three_inter_card_le {B₁ B₂ B₃ T : Finset V}
    (h12 : Disjoint B₁ B₂) (h13 : Disjoint B₁ B₃) (h23 : Disjoint B₂ B₃) :
    (B₁ ∩ T).card + (B₂ ∩ T).card + (B₃ ∩ T).card ≤ T.card := by
  have hd12 : Disjoint (B₁ ∩ T) (B₂ ∩ T) := h12.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd13 : Disjoint (B₁ ∩ T) (B₃ ∩ T) := h13.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd23 : Disjoint (B₂ ∩ T) (B₃ ∩ T) := h23.mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (B₁ ∩ T) ∪ (B₂ ∩ T) ∪ (B₃ ∩ T) ⊆ T :=
    Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) Finset.inter_subset_right
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
       Finset.card_union_of_disjoint hd12] at hle

/-- Kriesell's Theorem for `|T| ∈ {3, 4}`:
Every `2k`-`T`-edge-connected finite multigraph with `3 ≤ T.card ≤ 4` admits `k` edge-disjoint
`T`-connectors. -/
theorem kriesell_card_le_four (k : ℕ) :
    ∀ (M : MGraph V) (T : Finset V),
      3 ≤ T.card → T.card ≤ 4 → IsTConn M T (2 * k) → HasSteinerPacking M T k := by
  induction k with
  | zero =>
    intro M T _ _ _
    exact hasSteinerPacking_zero M T
  | succ k ihk =>
    -- Inner strong induction on `twiceEdges M`.
    have hinner : ∀ (m : ℕ) (M : MGraph V) (T : Finset V),
        twiceEdges M = m → 3 ≤ T.card → T.card ≤ 4 → IsTConn M T (2 * (k + 1)) →
        HasSteinerPacking M T (k + 1) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro M T hm hT3 hT4 hconn
        have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
        -- Step 1: If any edge can be deleted while preserving `2(k+1)`-`T`-connectivity, recurse!
        by_cases hdel : ∃ u v : V, 0 < M.wt s(u, v) ∧ IsTConn (decEdge M u v) T (2 * (k + 1))
        · rcases hdel with ⟨u, v, hpos, hconn'⟩
          have hlt : twiceEdges (decEdge M u v) < m := by
            have := twiceEdges_decEdge M hpos; omega
          exact hasSteinerPacking_mono (decEdge_le M u v)
            (ihm _ hlt (decEdge M u v) T rfl hT3 hT4 hconn')
        -- Otherwise `M` is minimally `2(k+1)`-`T`-edge-connected!
        have hmin : IsMinTConn M T (2 * (k + 1)) := by
          refine ⟨hconn, fun u v hpos hconn' => hdel ⟨u, v, hpos, hconn'⟩⟩
        -- Step 2: If ANY non-terminal `w ∉ T` has a splittable pair, split off and recurse!
        by_cases hsplit : ∃ w : V, w ∉ T ∧ ∃ u v : V,
            ValidSplitPair M w u v ∧ IsTConn (splitOff M w u v) T (2 * (k + 1))
        · rcases hsplit with ⟨w, _, u, v, hp, hconn'⟩
          have hlt : twiceEdges (splitOff M w u v) < m := by
            have := twiceEdges_splitOff M hp; omega
          exact hasSteinerPacking_of_splitOff hp
            (ihm _ hlt (splitOff M w u v) T rfl hT3 hT4 hconn')
        -- Otherwise EVERY active non-terminal `w ∉ T` has `mdeg M w = 3` and is unsplittable!
        have hunsp_all : ∀ w : V, w ∉ T → ∀ u v : V,
            ValidSplitPair M w u v → ¬ IsTConn (splitOff M w u v) T (2 * (k + 1)) :=
          fun w hw u v hp hc => hsplit ⟨w, hw, u, v, hp, hc⟩
        have hdeg3_all : ∀ w : V, w ∉ T → 0 < mdeg M w → mdeg M w = 3 := by
          intro w hwT hpos
          by_contra hne3
          have hne1 := mdeg_ne_one_of_minimal hmin hwT
          have hge2 : 2 ≤ mdeg M w := by omega
          rcases exists_splittable_of_minimal (by omega) hmin hwT hge2 hne3 with ⟨u, v, hp, hc⟩
          exact hunsp_all w hwT u v hp hc
        -- Step 3: If NO active non-terminal exists, all edges lie inside `T` -> apply Nash-Williams/Tutte!
        by_cases hact : ∃ w : V, w ∉ T ∧ 0 < mdeg M w
        · -- Step 4: Analyze active degree-3 unsplittable non-terminals!
          -- First handle `T.card = 3`!
          by_cases hT_eq3 : T.card = 3
          · rcases hact with ⟨w, hwT, hw_pos⟩
            have hw_deg3 : mdeg M w = 3 := hdeg3_all w hwT hw_pos
            rcases deg3_unsplittable_structure (by omega) hconn hwT hw_deg3 (hunsp_all w hwT) with
              ⟨u₁, u₂, u₃, h12, h13, h23, hnbrs_w, hwt1, hwt2, hwt3,
               B₁, B₂, B₃, hwB₁, hwB₂, hwB₃, hB12, hB13, hB23,
               hB₁_sep, hB₂_sep, hB₃_sep, hB₁_cut, hB₂_cut, hB₃_cut, hu1B, hu2B, hu3B⟩
            have hcards_sum : (B₁ ∩ T).card + (B₂ ∩ T).card + (B₃ ∩ T).card ≤ 3 :=
              hT_eq3 ▸ disjoint_three_inter_card_le hB12 hB13 hB23
            have hc1 : 1 ≤ (B₁ ∩ T).card := Finset.card_pos.mpr hB₁_sep.1
            have hc2 : 1 ≤ (B₂ ∩ T).card := Finset.card_pos.mpr hB₂_sep.1
            have hc3 : 1 ≤ (B₃ ∩ T).card := Finset.card_pos.mpr hB₃_sep.1
            have hu₁T : u₁ ∈ T := mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hwB₁ hu1B (by omega) hB₁_sep hB₁_cut (by omega)
            have hu₂T : u₂ ∈ T := mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hwB₂ hu2B (by omega) hB₂_sep hB₂_cut (by omega)
            have hu₃T : u₃ ∈ T := mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hwB₃ hu3B (by omega) hB₃_sep hB₃_cut (by omega)
            have hT_eq : T = {u₁, u₂, u₃} := by
              have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ T := by
                intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
              have hcard_u : ({u₁, u₂, u₃} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
              exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            let G₁ : SimpleGraph V := SimpleGraph.fromEdgeSet {s(w, u₁), s(w, u₂), s(w, u₃)}
            have hG₁_reach : ∀ x ∈ T, ∀ y ∈ T, G₁.Reachable x y := by
              have hadj_w : ∀ z ∈ T, G₁.Adj w z := by
                intro z hz
                rw [hT_eq] at hz
                simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
                have hzw : w ≠ z := fun h => hwT (h ▸ (hT_eq ▸ hz))
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact ⟨Or.inl rfl, hzw⟩
                · exact ⟨Or.inr (Or.inl rfl), hzw⟩
                · exact ⟨Or.inr (Or.inr rfl), hzw⟩
              intro x hx y hy
              exact (hadj_w x hx).symm.reachable.trans (hadj_w y hy).reachable
            have hM'_conn : IsTConn (delVertex M w) T (2 * k) := by
              have h1 := isTConn_delVertex_of_mdeg_le_three hconn hwT (by omega)
              intro S hS; have := h1 S hS; omega
            have hcap1 : ∀ e : Sym2 V,
                (e ∈ G₁.edgeSet → (delVertex M w).wt e + 1 ≤ M.wt e) ∧ (delVertex M w).wt e ≤ M.wt e := by
              intro e
              refine ⟨fun he => ?_, by dsimp [delVertex]; split_ifs <;> omega⟩
              simp only [G₁, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
                Set.mem_insert_iff, Set.mem_singleton_iff] at he
              rcases he.1 with rfl | rfl | rfl
              · rw [delVertex_wt_left]; omega
              · rw [delVertex_wt_left]; omega
              · rw [delVertex_wt_left]; omega
            exact hasSteinerPacking_succ_of_peel G₁ hG₁_reach hcap1
              (ihk (delVertex M w) T hT3 hT4 hM'_conn)
          · have hT_eq4 : T.card = 4 := by omega
            have htwo_in_T : ∀ w : V, w ∉ T → 0 < mdeg M w →
                ∃ u₁ u₂ u₃ : V, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
                  mnbrs M w = {u₁, u₂, u₃} ∧
                  M.wt s(w, u₁) = 1 ∧ M.wt s(w, u₂) = 1 ∧ M.wt s(w, u₃) = 1 ∧
                  u₁ ∈ T ∧ u₂ ∈ T ∧
                  (u₃ ∈ T ∨ (u₃ ∉ T ∧ 0 < mdeg M u₃ ∧
                    ∀ z ∈ mnbrs M u₃, z ≠ w → z ∈ T ∧ z ≠ u₁ ∧ z ≠ u₂)) := by
              intro w hwT hw_pos
              have hw_deg3 : mdeg M w = 3 := hdeg3_all w hwT hw_pos
              rcases deg3_unsplittable_structure (by omega) hconn hwT hw_deg3 (hunsp_all w hwT) with
                ⟨a₁, a₂, a₃, h12, h13, h23, hnbrs_w, hwt1, hwt2, hwt3,
                 B₁, B₂, B₃, hwB₁, hwB₂, hwB₃, hB12, hB13, hB23,
                 hB₁_sep, hB₂_sep, hB₃_sep, hB₁_cut, hB₂_cut, hB₃_cut, ha1B, ha2B, ha3B⟩
              have hcards_sum : (B₁ ∩ T).card + (B₂ ∩ T).card + (B₃ ∩ T).card ≤ 4 :=
                hT_eq4 ▸ disjoint_three_inter_card_le hB12 hB13 hB23
              have hc1 : 1 ≤ (B₁ ∩ T).card := Finset.card_pos.mpr hB₁_sep.1
              have hc2 : 1 ≤ (B₂ ∩ T).card := Finset.card_pos.mpr hB₂_sep.1
              have hc3 : 1 ≤ (B₃ ∩ T).card := Finset.card_pos.mpr hB₃_sep.1
              have hfinish : ∀ (x₁ x₂ x₃ : V) (D₁ D₂ D₃ : Finset V),
                  x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
                  mnbrs M w = {x₁, x₂, x₃} →
                  M.wt s(w, x₁) = 1 → M.wt s(w, x₂) = 1 → M.wt s(w, x₃) = 1 →
                  w ∉ D₁ → w ∉ D₂ → w ∉ D₃ →
                  Disjoint D₁ D₃ → Disjoint D₂ D₃ →
                  IsTSep T D₁ → IsTSep T D₂ → IsTSep T D₃ →
                  cut M D₁ = 2 * (k + 1) → cut M D₂ = 2 * (k + 1) → cut M D₃ = 2 * (k + 1) →
                  x₁ ∈ D₁ → x₂ ∈ D₂ → x₃ ∈ D₃ →
                  (D₁ ∩ T).card = 1 → (D₂ ∩ T).card = 1 →
                  ∃ u₁ u₂ u₃ : V, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
                    mnbrs M w = {u₁, u₂, u₃} ∧
                    M.wt s(w, u₁) = 1 ∧ M.wt s(w, u₂) = 1 ∧ M.wt s(w, u₃) = 1 ∧
                    u₁ ∈ T ∧ u₂ ∈ T ∧
                    (u₃ ∈ T ∨ (u₃ ∉ T ∧ 0 < mdeg M u₃ ∧
                      ∀ z ∈ mnbrs M u₃, z ≠ w → z ∈ T ∧ z ≠ u₁ ∧ z ≠ u₂)) := by
                intro x₁ x₂ x₃ D₁ D₂ D₃ hx12 hx13 hx23 hnw hw1 hw2 hw3 hwD1 hwD2 hwD3 hD13 hD23
                  hD1s hD2s hD3s hD1c hD2c hD3c hx1D hx2D hx3D hcD1 hcD2
                have hx₁T : x₁ ∈ T := mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hwD1 hx1D (by omega) hD1s hD1c hcD1
                have hx₂T : x₂ ∈ T := mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hwD2 hx2D (by omega) hD2s hD2c hcD2
                refine ⟨x₁, x₂, x₃, hx12, hx13, hx23, hnw, hw1, hw2, hw3, hx₁T, hx₂T, ?_⟩
                by_cases hx₃T : x₃ ∈ T
                · exact Or.inl hx₃T
                · right
                  have hx₃_pos : 0 < mdeg M x₃ := by
                    have hle : M.wt s(x₃, w) ≤ mdeg M x₃ :=
                      Finset.single_le_sum (f := fun z => M.wt s(x₃, z)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
                    rw [Sym2.eq_swap] at hle; omega
                  have hdeg_x₃ : mdeg M x₃ = 3 := hdeg3_all x₃ hx₃T hx₃_pos
                  have hinside := (deg3_neighbor_in_tight_set (by omega) hconn hwD3 hx3D (by omega) hD3s hD3c
                    hx₃T hdeg_x₃ (hunsp_all x₃ hx₃T)).1
                  rcases deg3_unsplittable_structure (by omega) hconn hx₃T hdeg_x₃ (hunsp_all x₃ hx₃T) with
                    ⟨y₁, y₂, y₃, hy12, hy13, hy23, hnbrs_x₃, hwy1, hwy2, hwy3,
                     E₁, E₂, E₃, hxE₁, hxE₂, hxE₃, hE12, hE13, hE23,
                     hE₁_sep, hE₂_sep, hE₃_sep, hE₁_cut, hE₂_cut, hE₃_cut, hy1E, hy2E, hy3E⟩
                  have hE_sum : (E₁ ∩ T).card + (E₂ ∩ T).card + (E₃ ∩ T).card ≤ 4 :=
                    hT_eq4 ▸ disjoint_three_inter_card_le hE12 hE13 hE23
                  have he1 : 1 ≤ (E₁ ∩ T).card := Finset.card_pos.mpr hE₁_sep.1
                  have he2 : 1 ≤ (E₂ ∩ T).card := Finset.card_pos.mpr hE₂_sep.1
                  have he3 : 1 ≤ (E₃ ∩ T).card := Finset.card_pos.mpr hE₃_sep.1
                  have hw_in_x₃ : w ∈ mnbrs M x₃ := by rw [mem_mnbrs, Sym2.eq_swap]; omega
                  rw [hnbrs_x₃] at hw_in_x₃
                  have hall_T : ∀ z ∈ mnbrs M x₃, z ≠ w → z ∈ T := by
                    intro z hz hzw
                    rw [hnbrs_x₃] at hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_x₃ hz
                    rcases hw_in_x₃ with rfl | rfl | rfl
                    · have hE1_ne1 : (E₁ ∩ T).card ≠ 1 := fun h => hwT (mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₁ hy1E (by omega) hE₁_sep hE₁_cut h)
                      rcases hz with rfl | rfl | rfl
                      · exact absurd rfl hzw
                      · exact mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₂ hy2E (by omega) hE₂_sep hE₂_cut (by omega)
                      · exact mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₃ hy3E (by omega) hE₃_sep hE₃_cut (by omega)
                    · have hE2_ne1 : (E₂ ∩ T).card ≠ 1 := fun h => hwT (mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₂ hy2E (by omega) hE₂_sep hE₂_cut h)
                      rcases hz with rfl | rfl | rfl
                      · exact mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₁ hy1E (by omega) hE₁_sep hE₁_cut (by omega)
                      · exact absurd rfl hzw
                      · exact mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₃ hy3E (by omega) hE₃_sep hE₃_cut (by omega)
                    · have hE3_ne1 : (E₃ ∩ T).card ≠ 1 := fun h => hwT (mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₃ hy3E (by omega) hE₃_sep hE₃_cut h)
                      rcases hz with rfl | rfl | rfl
                      · exact mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₁ hy1E (by omega) hE₁_sep hE₁_cut (by omega)
                      · exact mem_T_of_deg3_tight_card1 (by omega) hconn hdeg3_all hunsp_all hxE₂ hy2E (by omega) hE₂_sep hE₂_cut (by omega)
                      · exact absurd rfl hzw
                  refine ⟨hx₃T, hx₃_pos, fun z hz hzw => ?_⟩
                  have hzD3 : z ∈ D₃ := Finset.mem_of_mem_erase (hinside z hz hzw)
                  refine ⟨hall_T z hz hzw, ?_, ?_⟩
                  · intro heq; subst heq; exact Finset.disjoint_left.mp hD13 hx1D hzD3
                  · intro heq; subst heq; exact Finset.disjoint_left.mp hD23 hx2D hzD3
              by_cases h1 : (B₁ ∩ T).card = 1
              · by_cases h2 : (B₂ ∩ T).card = 1
                · exact hfinish a₁ a₂ a₃ B₁ B₂ B₃ h12 h13 h23 hnbrs_w hwt1 hwt2 hwt3
                    hwB₁ hwB₂ hwB₃ hB13 hB23 hB₁_sep hB₂_sep hB₃_sep hB₁_cut hB₂_cut hB₃_cut
                    ha1B ha2B ha3B h1 h2
                · have h3 : (B₃ ∩ T).card = 1 := by omega
                  have hnw : mnbrs M w = {a₁, a₃, a₂} := by rw [hnbrs_w]; ext x; simp; tauto
                  exact hfinish a₁ a₃ a₂ B₁ B₃ B₂ h13 h12 h23.symm hnw hwt1 hwt3 hwt2
                    hwB₁ hwB₃ hwB₂ hB12 hB23.symm hB₁_sep hB₃_sep hB₂_sep hB₁_cut hB₃_cut hB₂_cut
                    ha1B ha3B ha2B h1 h3
              · have h2 : (B₂ ∩ T).card = 1 := by omega
                have h3 : (B₃ ∩ T).card = 1 := by omega
                have hnw : mnbrs M w = {a₂, a₃, a₁} := by rw [hnbrs_w]; ext x; simp; tauto
                exact hfinish a₂ a₃ a₁ B₂ B₃ B₁ h23 h12.symm h13.symm hnw hwt2 hwt3 hwt1
                  hwB₂ hwB₃ hwB₁ hB12.symm hB13.symm hB₂_sep hB₃_sep hB₁_sep hB₂_cut hB₃_cut hB₁_cut
                  ha2B ha3B ha1B h2 h3
            -- Subcase 4a: Some active `w ∉ T` has a non-terminal neighbor `w' ∉ T`!
            by_cases h4a : ∃ w : V, w ∉ T ∧ 0 < mdeg M w ∧ ∃ w' ∈ mnbrs M w, w' ∉ T
            · rcases h4a with ⟨w, hwT, hw_pos, w', hw'_nbr, hw'T⟩
              rcases htwo_in_T w hwT hw_pos with
                ⟨t₁, t₂, u₃, ht12, ht13, ht23, hnbrs_w, hwt1, hwt2, hwt3, ht₁T, ht₂T, hcase3⟩
              have hu₃_eq : u₃ = w' := by
                rw [hnbrs_w] at hw'_nbr
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_nbr
                rcases hw'_nbr with rfl | rfl | rfl
                · exact absurd ht₁T hw'T
                · exact absurd ht₂T hw'T
                · rfl
              rw [hu₃_eq] at ht13 ht23 hnbrs_w hwt3 hcase3
              rcases hcase3 with hu3T | ⟨_, hw'_pos, hw'_other⟩
              · exact absurd hu3T hw'T
              have hw'_deg3 : mdeg M w' = 3 := hdeg3_all w' hw'T hw'_pos
              rcases deg3_unsplittable_structure (by omega) hconn hw'T hw'_deg3 (hunsp_all w' hw'T) with
                ⟨y₁, y₂, y₃, hy12, hy13, hy23, hnbrs_w', hwy1, hwy2, hwy3, _⟩
              have hw_in_w' : w ∈ mnbrs M w' := by rw [mem_mnbrs, Sym2.eq_swap]; omega
              have hex_t34 : ∃ t₃ t₄ : V, t₃ ≠ t₄ ∧ mnbrs M w' = {w, t₃, t₄} ∧
                  M.wt s(w', t₃) = 1 ∧ M.wt s(w', t₄) = 1 ∧
                  t₃ ∈ T ∧ t₄ ∈ T ∧ t₃ ≠ t₁ ∧ t₃ ≠ t₂ ∧ t₄ ≠ t₁ ∧ t₄ ≠ t₂ := by
                rw [hnbrs_w'] at hw_in_w'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_w'
                rcases hw_in_w' with rfl | rfl | rfl
                · have h2 := hw'_other y₂ (by rw [hnbrs_w']; simp) hy12.symm
                  have h3 := hw'_other y₃ (by rw [hnbrs_w']; simp) hy13.symm
                  exact ⟨y₂, y₃, hy23, hnbrs_w', hwy2, hwy3, h2.1, h3.1, h2.2.1, h2.2.2, h3.2.1, h3.2.2⟩
                · have h1 := hw'_other y₁ (by rw [hnbrs_w']; simp) hy12
                  have h3 := hw'_other y₃ (by rw [hnbrs_w']; simp) hy23.symm
                  exact ⟨y₁, y₃, hy13, by rw [hnbrs_w']; ext x; simp; tauto, hwy1, hwy3,
                    h1.1, h3.1, h1.2.1, h1.2.2, h3.2.1, h3.2.2⟩
                · have h1 := hw'_other y₁ (by rw [hnbrs_w']; simp) hy13
                  have h2 := hw'_other y₂ (by rw [hnbrs_w']; simp) hy23
                  exact ⟨y₁, y₂, hy12, by rw [hnbrs_w']; ext x; simp; tauto, hwy1, hwy2,
                    h1.1, h2.1, h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩
              rcases hex_t34 with ⟨t₃, t₄, ht34, hnw', hwt3', hwt4', ht₃T, ht₄T, h31, h32, h41, h42⟩
              have hT_eq : T = {t₁, t₂, t₃, t₄} := by
                have hsub : ({t₁, t₂, t₃, t₄} : Finset V) ⊆ T := by
                  intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
                have hcard4 : ({t₁, t₂, t₃, t₄} : Finset V).card = 4 := by
                  rw [Finset.card_insert_of_notMem (by simp [ht12, h31.symm, h41.symm]),
                      Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm]),
                      Finset.card_pair ht34]
                exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
              let G₁ : SimpleGraph V :=
                SimpleGraph.fromEdgeSet {s(w, t₁), s(w, t₂), s(w, w'), s(w', t₃), s(w', t₄)}
              have hww' : w ≠ w' := (ne_of_wt_pos (by omega : 0 < M.wt s(w, w')))
              have hG₁_reach : ∀ x ∈ T, ∀ y ∈ T, G₁.Reachable x y := by
                have hadj_ww' : G₁.Adj w w' := by
                  simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
                  exact ⟨Or.inr (Or.inr (Or.inl trivial)), hww'⟩
                have hreach_w : ∀ z ∈ T, G₁.Reachable w z := by
                  intro z hz
                  rw [hT_eq] at hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl | rfl
                  · exact SimpleGraph.Adj.reachable (by
                      simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
                      exact ⟨Or.inl trivial, fun h => hwT (h ▸ ht₁T)⟩)
                  · exact SimpleGraph.Adj.reachable (by
                      simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
                      exact ⟨Or.inr (Or.inl trivial), fun h => hwT (h ▸ ht₂T)⟩)
                  · exact hadj_ww'.reachable.trans (SimpleGraph.Adj.reachable (by
                      simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl trivial))), fun h => hw'T (h ▸ ht₃T)⟩))
                  · exact hadj_ww'.reachable.trans (SimpleGraph.Adj.reachable (by
                      simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr trivial))), fun h => hw'T (h ▸ ht₄T)⟩))
                intro x hx y hy
                exact (hreach_w x hx).symm.trans (hreach_w y hy)
              let M1 := delVertex M w
              let M2 := delVertex M1 w'
              have hM1_conn : IsTConn M1 T (2 * (k + 1) - 1) :=
                isTConn_delVertex_of_mdeg_le_three hconn hwT (by have := hdeg3_all w hwT hw_pos; omega)
              have hM2_conn : IsTConn M2 T (2 * k) := by
                have h2 := isTConn_delVertex_of_mdeg_le_three hM1_conn hw'T ((mdeg_delVertex_le M w w').trans (by omega))
                intro S hS; have := h2 S hS; change 2 * k ≤ cut (delVertex M1 w') S; omega
              have hcap1 : ∀ e : Sym2 V,
                  (e ∈ G₁.edgeSet → M2.wt e + 1 ≤ M.wt e) ∧ M2.wt e ≤ M.wt e := by
                intro e
                refine ⟨fun he => ?_, by dsimp [M2, M1, delVertex]; split_ifs <;> omega⟩
                simp only [G₁, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
                  Set.mem_insert_iff, Set.mem_singleton_iff] at he
                rcases he.1 with rfl | rfl | rfl | rfl | rfl
                · rw [delVertex_delVertex_wt_left]; omega
                · rw [delVertex_delVertex_wt_left]; omega
                · rw [delVertex_delVertex_wt_left]; omega
                · rw [delVertex_wt_left]; omega
                · rw [delVertex_wt_left]; omega
              exact hasSteinerPacking_succ_of_peel G₁ hG₁_reach hcap1
                (ihk M2 T hT3 hT4 hM2_conn)
            · push Not at h4a
              have hall_nbrs_T : ∀ w : V, w ∉ T → 0 < mdeg M w →
                  mnbrs M w ⊆ T ∧ (mnbrs M w).card = 3 ∧ ∀ u ∈ mnbrs M w, M.wt s(w, u) = 1 := by
                intro w hwT hw_pos
                rcases htwo_in_T w hwT hw_pos with
                  ⟨u₁, u₂, u₃, h12, h13, h23, hnw, hw1, hw2, hw3, _, _, _⟩
                refine ⟨fun u hu => h4a w hwT hw_pos u hu, ?_, ?_⟩
                · rw [hnw, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
                · intro u hu; rw [hnw] at hu; simp at hu
                  rcases hu with rfl | rfl | rfl <;> assumption
              by_cases hdiff_stars : ∃ w₁ w₂ : V, w₁ ∉ T ∧ 0 < mdeg M w₁ ∧ w₂ ∉ T ∧ 0 < mdeg M w₂ ∧
                  mnbrs M w₁ ≠ mnbrs M w₂
              · rcases hdiff_stars with ⟨w₁, w₂, hw₁T, hw₁_pos, hw₂T, hw₂_pos, hne_nbrs⟩
                rcases hall_nbrs_T w₁ hw₁T hw₁_pos with ⟨hsub1, hcard1, hwt1⟩
                rcases hall_nbrs_T w₂ hw₂T hw₂_pos with ⟨hsub2, hcard2, hwt2⟩
                have hunion_T : mnbrs M w₁ ∪ mnbrs M w₂ = T := by
                  have hsub : mnbrs M w₁ ∪ mnbrs M w₂ ⊆ T := Finset.union_subset hsub1 hsub2
                  have hgt : 3 < (mnbrs M w₁ ∪ mnbrs M w₂).card := by
                    by_contra hle
                    have heq1 : mnbrs M w₁ = mnbrs M w₁ ∪ mnbrs M w₂ :=
                      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
                    have heq2 : mnbrs M w₂ = mnbrs M w₁ ∪ mnbrs M w₂ :=
                      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
                    exact hne_nbrs (heq1.trans heq2.symm)
                  exact Finset.eq_of_subset_of_card_le hsub (by omega)
                have hinter_ne : (mnbrs M w₁ ∩ mnbrs M w₂).Nonempty := by
                  have h := Finset.card_union_add_card_inter (mnbrs M w₁) (mnbrs M w₂)
                  rw [hunion_T, hT_eq4, hcard1, hcard2] at h
                  exact Finset.card_pos.mp (by omega)
                rcases hinter_ne with ⟨t₀, ht₀⟩
                rw [Finset.mem_inter] at ht₀
                let G₁ : SimpleGraph V :=
                  SimpleGraph.fromEdgeSet
                    ({e | ∃ u ∈ mnbrs M w₁, e = s(w₁, u)} ∪ {e | ∃ u ∈ mnbrs M w₂, e = s(w₂, u)})
                have hadj1 : ∀ u ∈ mnbrs M w₁, G₁.Adj w₁ u := by
                  intro u hu
                  simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_ofPred_eq]
                  exact ⟨Or.inl ⟨u, hu, rfl⟩, (ne_of_mem_mnbrs hu).symm⟩
                have hadj2 : ∀ u ∈ mnbrs M w₂, G₁.Adj w₂ u := by
                  intro u hu
                  simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_ofPred_eq]
                  exact ⟨Or.inr ⟨u, hu, rfl⟩, (ne_of_mem_mnbrs hu).symm⟩
                have hG₁_reach : ∀ x ∈ T, ∀ y ∈ T, G₁.Reachable x y := by
                  have hto_t0 : ∀ z ∈ T, G₁.Reachable z t₀ := by
                    intro z hz
                    rw [← hunion_T, Finset.mem_union] at hz
                    rcases hz with hz1 | hz2
                    · exact (hadj1 z hz1).symm.reachable.trans (hadj1 t₀ ht₀.1).reachable
                    · exact (hadj2 z hz2).symm.reachable.trans (hadj2 t₀ ht₀.2).reachable
                  intro x hx y hy
                  exact (hto_t0 x hx).trans (hto_t0 y hy).symm
                let M1 := delVertex M w₁
                let M2 := delVertex M1 w₂
                have hM1_conn : IsTConn M1 T (2 * (k + 1) - 1) :=
                  isTConn_delVertex_of_mdeg_le_three hconn hw₁T (by have := hdeg3_all w₁ hw₁T hw₁_pos; omega)
                have hM2_conn : IsTConn M2 T (2 * k) := by
                  have h2 := isTConn_delVertex_of_mdeg_le_three hM1_conn hw₂T
                    ((mdeg_delVertex_le M w₁ w₂).trans (by have := hdeg3_all w₂ hw₂T hw₂_pos; omega))
                  intro S hS; have := h2 S hS; change 2 * k ≤ cut (delVertex M1 w₂) S; omega
                have hcap1 : ∀ e : Sym2 V,
                    (e ∈ G₁.edgeSet → M2.wt e + 1 ≤ M.wt e) ∧ M2.wt e ≤ M.wt e := by
                  intro e
                  refine ⟨fun he => ?_, by dsimp [M2, M1, delVertex]; split_ifs <;> omega⟩
                  simp only [G₁, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
                    Set.mem_union, Set.mem_ofPred_eq] at he
                  rcases he.1 with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
                  · rw [delVertex_delVertex_wt_left]; have := hwt1 u hu; omega
                  · rw [delVertex_wt_left]; have := hwt2 u hu; omega
                exact hasSteinerPacking_succ_of_peel G₁ hG₁_reach hcap1
                  (ihk M2 T hT3 hT4 hM2_conn)
              · push Not at hdiff_stars
                rcases hact with ⟨w₁, hw₁T, hw₁_pos⟩
                rcases hall_nbrs_T w₁ hw₁T hw₁_pos with ⟨hsub1, hcard1, hwt1⟩
                have hdiff_card : (T \ mnbrs M w₁).card = 1 := by
                  rw [Finset.card_sdiff_of_subset hsub1, hT_eq4, hcard1]
                rcases Finset.card_eq_one.mp hdiff_card with ⟨r, hr_eq⟩
                have hrT : r ∈ T := (Finset.mem_sdiff.mp (hr_eq ▸ Finset.mem_singleton_self r)).1
                have hr_not_nbr : r ∉ mnbrs M w₁ := (Finset.mem_sdiff.mp (hr_eq ▸ Finset.mem_singleton_self r)).2
                have hr_no_nonterm : ∀ w : V, w ∉ T → M.wt s(r, w) = 0 := by
                  intro w hwT
                  by_contra hnz
                  have hw_pos : 0 < mdeg M w := by
                    have hle : M.wt s(w, r) ≤ mdeg M w :=
                      Finset.single_le_sum (f := fun z => M.wt s(w, z)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                    rw [Sym2.eq_swap] at hle; omega
                  have heq_n := hdiff_stars w₁ w hw₁T hw₁_pos hwT hw_pos
                  have hr_in : r ∈ mnbrs M w := by rw [mem_mnbrs, Sym2.eq_swap]; omega
                  exact hr_not_nbr (heq_n ▸ hr_in)
                have hr_sep : IsTSep T {r} := by
                  refine ⟨⟨r, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self r, hrT⟩⟩, ?_⟩
                  rcases Finset.card_pos.mp (by omega : 0 < (mnbrs M w₁).card) with ⟨t, ht⟩
                  exact ⟨t, Finset.mem_sdiff.mpr ⟨hsub1 ht, fun h => hr_not_nbr (Finset.mem_singleton.mp h ▸ ht)⟩⟩
                have hr_deg : 2 * (k + 1) ≤ mdeg M r := by
                  rw [← cut_singleton]; exact hconn {r} hr_sep
                have hex_t : ∃ t ∈ mnbrs M w₁, 0 < M.wt s(r, t) := by
                  by_contra hall
                  push Not at hall
                  have h0 : mdeg M r = 0 := by
                    unfold mdeg
                    refine Finset.sum_eq_zero fun z _ => ?_
                    by_cases hzT : z ∈ T
                    · by_cases hzr : z = r
                      · subst hzr; exact M.loopless z
                      · have hz_in : z ∈ mnbrs M w₁ := by
                          by_contra hzn
                          have : z ∈ T \ mnbrs M w₁ := Finset.mem_sdiff.mpr ⟨hzT, hzn⟩
                          rw [hr_eq, Finset.mem_singleton] at this
                          exact hzr this
                        exact Nat.eq_zero_of_le_zero (hall z hz_in)
                    · exact hr_no_nonterm z hzT
                  omega
                rcases hex_t with ⟨t, ht_nbr, hrt_pos⟩
                have hrt_ne : r ≠ t := ne_of_wt_pos hrt_pos
                let G₁ : SimpleGraph V :=
                  SimpleGraph.fromEdgeSet ({e | ∃ u ∈ mnbrs M w₁, e = s(w₁, u)} ∪ {s(r, t)})
                have hadj1 : ∀ u ∈ mnbrs M w₁, G₁.Adj w₁ u := by
                  intro u hu
                  simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
                  exact ⟨Or.inl ⟨u, hu, rfl⟩, (ne_of_mem_mnbrs hu).symm⟩
                have hadj_rt : G₁.Adj r t := by
                  simp only [G₁, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
                  exact ⟨Or.inr trivial, hrt_ne⟩
                have hG₁_reach : ∀ x ∈ T, ∀ y ∈ T, G₁.Reachable x y := by
                  have hto_t : ∀ z ∈ T, G₁.Reachable z t := by
                    intro z hz
                    by_cases hzr : z = r
                    · subst hzr; exact hadj_rt.reachable
                    · have hz_in : z ∈ mnbrs M w₁ := by
                        by_contra hzn
                        have : z ∈ T \ mnbrs M w₁ := Finset.mem_sdiff.mpr ⟨hz, hzn⟩
                        rw [hr_eq, Finset.mem_singleton] at this
                        exact hzr this
                      exact (hadj1 z hz_in).symm.reachable.trans (hadj1 t ht_nbr).reachable
                  intro x hx y hy
                  exact (hto_t x hx).trans (hto_t y hy).symm
                let M1 := delVertex M w₁
                let M2 := decEdge M1 r t
                have hM1_conn : IsTConn M1 T (2 * (k + 1) - 1) :=
                  isTConn_delVertex_of_mdeg_le_three hconn hw₁T (by have := hdeg3_all w₁ hw₁T hw₁_pos; omega)
                have hrt_M1 : 0 < M1.wt s(r, t) := by
                  have hrw : r ≠ w₁ := fun h => hw₁T (h ▸ hrT)
                  have htw : t ≠ w₁ := ne_of_mem_mnbrs ht_nbr
                  rwa [delVertex_wt_of_not_mem M hrw htw]
                have hM2_conn : IsTConn M2 T (2 * k) := by
                  have h2 := isTConn_decEdge hM1_conn hrt_M1
                  intro S hS; have := h2 S hS; change 2 * k ≤ cut (decEdge M1 r t) S; omega
                have hcap1 : ∀ e : Sym2 V,
                    (e ∈ G₁.edgeSet → M2.wt e + 1 ≤ M.wt e) ∧ M2.wt e ≤ M.wt e := by
                  intro e
                  refine ⟨fun he => ?_, by dsimp [M2, M1, decEdge, delVertex]; split_ifs <;> omega⟩
                  simp only [G₁, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
                    Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at he
                  rcases he.1 with ⟨u, hu, rfl⟩ | rfl
                  · have h0 : M2.wt s(w₁, u) = 0 := by
                      dsimp [M2, M1, decEdge, delVertex]; split_ifs with h1 h2 h3
                      · omega
                      · exact absurd (Sym2.mem_mk_left w₁ u) h2
                      · rfl
                      · exact absurd (Sym2.mem_mk_left w₁ u) h3
                    have := hwt1 u hu; omega
                  · have hM2_eq : M2.wt s(r, t) = M.wt s(r, t) - 1 := by
                      have hrw : r ≠ w₁ := fun h => hw₁T (h ▸ hrT)
                      have htw : t ≠ w₁ := ne_of_mem_mnbrs ht_nbr
                      dsimp [M2, decEdge]; rw [if_pos rfl, delVertex_wt_of_not_mem M hrw htw]
                    omega
                exact hasSteinerPacking_succ_of_peel G₁ hG₁_reach hcap1
                  (ihk M2 T hT3 hT4 hM2_conn)
        · -- No active non-terminal exists!
          push Not at hact
          exact hasSteinerPacking_of_all_active_in_T hT_ne hconn
            (fun w hwT => Nat.eq_zero_of_le_zero (hact w hwT))
    intro M T hT3 hT4 hconn
    exact hinner (twiceEdges M) M T rfl hT3 hT4 hconn

end KriesellSmallT

end OMA.KriesellH1

/-!
## Section 5: Final Theorem `OMA.solution`
-/

theorem OMA.solution : OMA.R_opg_kriesells_conjecture_R2.H1 := by
  intro n k G₀ _ T₀ _ hT₀_ge3 _ _ _ hpaths hcase
  have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
  have hconn : OMA.KriesellH1.IsTConn (OMA.KriesellH1.ofSimpleGraph G₀) T₀ (2 * k) :=
    OMA.KriesellH1.isTConn_of_hasEdgeDisjointPaths G₀ T₀ (2 * k) hpaths
  have hpack : OMA.KriesellH1.HasSteinerPacking (OMA.KriesellH1.ofSimpleGraph G₀) T₀ k := by
    rcases hcase with hle4 | huniv
    · exact OMA.KriesellH1.kriesell_card_le_four k (OMA.KriesellH1.ofSimpleGraph G₀) T₀ hT₀_ge3 hle4 hconn
    · subst huniv
      have : Nonempty (Fin n) := by rcases hT₀_ne with ⟨x, _⟩; exact ⟨x⟩
      have hglob : OMA.KriesellH1.IsGlobalConn (OMA.KriesellH1.ofSimpleGraph G₀) (2 * k) :=
        (OMA.KriesellH1.isGlobalConn_iff_isTConn_univ _ _).mpr hconn
      exact OMA.KriesellH1.nash_williams_tutte (OMA.KriesellH1.ofSimpleGraph G₀) k hglob
  exact OMA.KriesellH1.exists_trees_of_hasSteinerPacking G₀ T₀ hT₀_ne k hpack

