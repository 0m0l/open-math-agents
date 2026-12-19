import OMAStatements.S_mo_263889

-- Problem: Are there infinite versions of sporadic groups?
-- Credit: @AgenticEdge-CA

open OMA.S_mo_263889 (aut IsDesign mathieu12)
open scoped Pointwise

namespace SmallWitt
open Set

abbrev X := Fin 12
abbrev I := Fin 5
abbrev J := Fin 132
abbrev Perm := Equiv.Perm X

def pt (i : I) : X := ⟨i.val, by omega⟩
def base : Set X := {0, 1, 2, 3, 4, 8}
def blocks : Set (Set X) := {s | ∃ g : ↥mathieu12, (g : Perm) '' base = s}

def a : Perm := Equiv.swap 0 3 * Equiv.swap 2 9 * Equiv.swap 4 10 * Equiv.swap 5 11
def b : Perm := (Equiv.swap 0 7 * Equiv.swap 7 8) * (Equiv.swap 1 2 * Equiv.swap 2 3) *
  (Equiv.swap 4 11 * Equiv.swap 11 10) * (Equiv.swap 5 9 * Equiv.swap 9 6)
def gen (d : Fin 2) : Perm := if d = 0 then a else b
def word : List (Fin 2) → Perm
  | [] => 1
  | d :: ds => gen d * word ds

-- The two generators, transversal words for the stabilizer chain, and
-- the action on the orbit of the base hexad, checked below in the kernel.
def letters : Array X := #[
   3, 1, 9, 0, 10, 11, 6, 7, 8, 2, 4, 5,
   7, 2, 3, 1, 11, 9, 5, 8, 0, 6, 4, 10]
def step (d : Fin 2) (x : X) : X := letters[12*d.val+x.val]?.getD 0
def run : List (Fin 2) → X → X
  | [], x => x
  | d :: ds, x => step d (run ds x)

def moves : Array (List (Fin 2)) := #[
   [],
   [1, 0],
   [1, 1, 0],
   [0],
   [0, 1, 0, 1, 1, 0, 1, 1, 0],
   [1, 1, 0, 1, 1, 0],
   [1, 0, 1, 1, 0],
   [1],
   [1, 1],
   [0, 1, 1, 0],
   [1, 0, 1, 1, 0, 1, 1, 0],
   [0, 1, 1, 0, 1, 1, 0],
   [],
   [],
   [0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1],
   [1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0],
   [1, 0, 1, 1, 0, 1, 1, 0, 1, 0],
   [1, 1, 0, 1],
   [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0],
   [1, 0, 1, 1],
   [0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
   [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0],
   [1, 1, 0, 1, 0, 1, 1, 0, 1, 0],
   [0, 1, 1, 0, 1, 0],
   [],
   [],
   [],
   [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1],
   [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0],
   [0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0],
   [0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1],
   [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0],
   [1, 0, 1, 0, 1, 1, 0, 1, 1],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0],
   [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
   [0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0],
   [],
   [],
   [],
   [],
   [1, 1, 0, 1, 1, 0, 1, 0, 1],
   [1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1],
   [1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
   [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1],
   [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
   [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1],
   [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
   [1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1],
   [],
   [],
   [],
   [],
   [],
   [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1],
   [0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0],
   [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1],
   [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1],
   [0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0],
   [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
   [1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]]
def route (i : I) (x : X) : List (Fin 2) := moves[12*i.val+x.val]?.getD []
def masks : Array ℕ := #[
   287, 1803, 2191, 215, 683, 1422, 1738, 2476, 966, 915, 374, 2977,
   365, 2501, 3906, 2605, 1985, 2889, 1000, 1449, 1141, 476, 497, 1251,
   867, 2457, 3672, 2744, 2347, 3528, 2266, 948, 2382, 741, 3459, 3186,
   3237, 1671, 1331, 3366, 3972, 1071, 2764, 442, 1429, 3636, 1944, 670,
   3354, 2709, 2866, 1565, 1369, 2587, 1386, 2823, 2387, 3095, 1708, 3653,
   2227, 3270, 567, 814, 1229, 1594, 3228, 858, 636, 1272, 3242, 754,
   1340, 3598, 591, 729, 2646, 1713, 1351, 2151, 2666, 3281, 1814, 2916,
   3857, 1118, 238, 2530, 1638, 3180, 3024, 189, 3504, 2141, 1641, 1619,
   2110, 2755, 1829, 2673, 1508, 3425, 3721, 2954, 2292, 3619, 2844, 3808,
   825, 2424, 1490, 423, 3880, 1748, 3147, 1904, 3341, 2357, 909, 123,
   1206, 3412, 1179, 459, 2726, 3730, 3129, 2454, 1868, 1954, 853, 2281]
def transitions : Array J := #[
   1, 0, 4, 6, 2, 9, 3, 11, 8, 5, 14, 7,
   17, 18, 10, 15, 21, 12, 13, 25, 26, 16, 29, 30,
   32, 19, 20, 36, 28, 22, 23, 40, 24, 42, 43, 35,
   27, 47, 48, 50, 31, 53, 33, 34, 46, 45, 44, 37,
   38, 58, 39, 51, 52, 41, 56, 63, 54, 65, 49, 68,
   70, 71, 73, 55, 75, 57, 77, 78, 59, 81, 60, 61,
   84, 62, 74, 64, 88, 66, 67, 80, 79, 69, 82, 83,
   72, 95, 97, 87, 76, 99, 100, 102, 92, 94, 93, 85,
   105, 86, 106, 89, 90, 109, 91, 111, 107, 96, 98, 104,
   116, 101, 110, 103, 117, 113, 119, 121, 108, 112, 118, 114,
   125, 115, 122, 123, 124, 120, 126, 129, 130, 127, 128, 131,
   2, 3, 5, 7, 8, 0, 10, 1, 12, 13, 15, 16,
   4, 19, 20, 6, 22, 23, 24, 9, 27, 28, 11, 31,
   33, 34, 35, 14, 37, 38, 39, 17, 41, 18, 44, 45,
   46, 21, 49, 51, 52, 47, 54, 55, 25, 26, 56, 32,
   57, 29, 59, 30, 60, 61, 62, 64, 36, 66, 67, 69,
   40, 72, 42, 74, 43, 76, 48, 79, 80, 50, 82, 83,
   53, 85, 86, 87, 89, 90, 91, 58, 88, 92, 93, 94,
   81, 96, 63, 98, 68, 65, 101, 103, 84, 70, 71, 104,
   73, 100, 75, 107, 108, 77, 110, 78, 112, 113, 114, 115,
   97, 105, 117, 118, 95, 109, 120, 99, 122, 102, 123, 124,
   106, 126, 127, 111, 128, 121, 125, 116, 119, 130, 131, 129]
def nextRow (d : Fin 2) (j : J) : J := transitions[132*d.val+j.val]?.getD 0
def bit (j : J) (x : X) : Bool := (masks[j.val]?.getD 0).testBit x.val
def row (j : J) : Set X := {x | bit j x = true}

-- Four fixed base points pair up the six exterior points.
def partners : Array X := #[
   0, 1, 2, 3, 4, 11, 10, 9, 8, 7, 6, 5,
   0, 1, 2, 3, 4, 7, 11, 5, 8, 10, 9, 6,
   0, 1, 2, 3, 4, 6, 5, 10, 8, 11, 7, 9,
   0, 1, 2, 3, 4, 9, 7, 6, 8, 5, 11, 10,
   0, 1, 2, 3, 4, 10, 9, 11, 8, 6, 5, 7]
def mate (i : I) (x : X) : X := partners[12*i.val+x.val]?.getD 0
def out (x : X) : Bool := decide (5 ≤ x ∧ x ≠ 8)
def walk (x : X) : X := mate 3 (mate 4 (mate 1 (mate 0 x)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L40-L41 (via LTS Wiki)
set_option maxHeartbeats 1000000 in
theorem step_eq : ∀ (d : Fin 2) (x : X), step d x = gen d x := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L51-L54 (via LTS Wiki)
theorem run_eq (ds : List (Fin 2)) (x : X) : run ds x = word ds x := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [run, step_eq, ih, word]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L56-L64 (via LTS Wiki)
theorem word_mem (ds : List (Fin 2)) : word ds ∈ mathieu12 := by
  induction ds with
  | nil => exact mathieu12.one_mem
  | cons d ds ih =>
    apply mathieu12.mul_mem _ ih
    change gen d ∈ Subgroup.closure ({a,b} : Set Perm)
    apply Subgroup.subset_closure
    unfold gen
    split <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L100-L104 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem routes : ∀ (i : I) (x : X), pt i ≤ x →
    run (route i x) (pt i) = x ∧
    ∀ j : I, j < i → run (route i x) (pt j) = pt j := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L149-L152 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem moves_rows : ∀ (d : Fin 2) (j : J) (x : X),
    bit (nextRow d j) (step d x) = bit j x := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L154-L157 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem first_row : ∀ j : J, (∀ i : I, bit j (pt i) = true) → j = 0 := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L170-L177 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pairs : ∀ (j : J) (i : I),
    (∀ k : I, k ≠ i → bit j (pt k) = true) →
    ∀ x : X, out x = true → bit j x = true →
      bit j (mate i x) = true ∧
      ∀ y : X, out y = true → bit j y = true → y ≠ x → y = mate i x := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L179-L180 (via LTS Wiki)
theorem mate_spec : ∀ (i : I) (x : X), out x = true →
    out (mate i x) = true ∧ mate i x ≠ x := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L184-L185 (via LTS Wiki)
theorem unique_fixed : ∀ x : X, out x = true → (walk x = x ↔ x = 5) := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L187-L188 (via LTS Wiki)
theorem mates_cover : ∀ x : X, out x = true → x = 5 ∨ ∃ i : I, mate i 5 = x := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L191-L217 (via LTS Wiki)
theorem align (v : I → X) (hv : Function.Injective v) :
    ∃ g : Perm, g ∈ mathieu12 ∧ ∀ i : I, g (pt i) = v i := by
  have aux (n : ℕ) (hn : n ≤ 5) :
      ∃ g : Perm, g ∈ mathieu12 ∧ ∀ i : I, i.val < n → g (pt i) = v i := by
    induction n with
    | zero => exact ⟨1, mathieu12.one_mem, fun i h => by omega⟩
    | succ n ih =>
      obtain ⟨g, hg, prev⟩ := ih (by omega)
      let i : I := ⟨n, hn⟩
      let x : X := g.symm (v i)
      have gx : g x = v i := g.apply_symm_apply _
      have hix : pt i ≤ x := by
        by_contra! h
        have hx : x.val < n := h
        let j : I := ⟨x.val, by omega⟩
        have hji : j = i := hv ((prev j hx).symm.trans gx)
        exact (ne_of_lt hx) (congrArg Fin.val hji)
      obtain ⟨hit, keep⟩ := routes i x hix
      refine ⟨g * word (route i x), mathieu12.mul_mem hg (word_mem _), ?_⟩
      intro j hj
      rw [Equiv.Perm.mul_apply, ← run_eq]
      by_cases hjn : j.val < n
      · rw [keep j hjn, prev j hjn]
      · have : j = i := Fin.ext (by change j.val = n; omega)
        rw [this, hit, gx]
  obtain ⟨g, hg, h⟩ := aux 5 le_rfl
  exact ⟨g, hg, fun i => h i i.isLt⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L219-L222 (via LTS Wiki)
theorem fixed_in_base (i : I) : pt i ∈ base := by
  simp only [base, mem_insert_iff, mem_singleton_iff]
  revert i
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L224-L228 (via LTS Wiki)
theorem base_row : row 0 = base := by
  ext x
  simp only [row, mem_ofPred_eq, base, mem_insert_iff, mem_singleton_iff]
  revert x
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L231-L238 (via LTS Wiki)
theorem auto_of_maps (C : Set (Set X)) (g : Perm)
    (h : ∀ s ∈ C, g '' s ∈ C) : g ∈ aut C := by
  change (fun s => g '' s) '' C = C
  have inj : Function.Injective (fun s => g '' s) := Set.image_injective.mpr g.injective
  apply Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _)
  · rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  · exact (inj.injOn.encard_image).ge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L240-L243 (via LTS Wiki)
theorem maps {C : Set (Set X)} {g : Perm} (hg : g ∈ aut C)
    {s : Set X} (hs : s ∈ C) : g '' s ∈ C := by
  change (fun s => g '' s) '' C = C at hg
  exact hg ▸ (show g '' s ∈ (fun t => g '' t) '' C from ⟨s, hs, rfl⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L245-L248 (via LTS Wiki)
theorem image_mul (g h : Perm) (s : Set X) :
    (g * h) '' s = g '' (h '' s) := by
  rw [Set.image_image]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L250-L254 (via LTS Wiki)
theorem acts : mathieu12 ≤ aut blocks := by
  intro g hg
  apply auto_of_maps
  rintro _ ⟨h, rfl⟩
  exact ⟨⟨g * (h : Perm), mathieu12.mul_mem hg h.property⟩, image_mul _ _ _⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L256-L257 (via LTS Wiki)
theorem base_block : base ∈ blocks :=
  ⟨1, Set.image_id _⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L259-L276 (via LTS Wiki)
theorem table_action : mathieu12 ≤ aut (Set.range row) := by
  have move (d : Fin 2) : gen d ∈ aut (Set.range row) := by
    apply auto_of_maps
    rintro _ ⟨j, rfl⟩
    refine ⟨nextRow d j, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := (gen d).surjective y
    rw [(gen d).injective.mem_set_image]
    change bit (nextRow d j) (gen d x) = true ↔ bit j x = true
    rw [← step_eq, moves_rows]
  change Subgroup.closure ({a,b} : Set Perm) ≤ _
  rw [Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | hg
  · exact move 0
  · rw [Set.mem_singleton_iff] at hg
    rw [hg]
    exact move 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L278-L280 (via LTS Wiki)
theorem in_table {s : Set X} (hs : s ∈ blocks) : ∃ j, row j = s := by
  obtain ⟨g, rfl⟩ := hs
  exact maps (table_action g.property) (show base ∈ Set.range row from ⟨0, base_row⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L282-L285 (via LTS Wiki)
theorem base_unique {s : Set X} (hs : s ∈ blocks)
    (h : ∀ i : I, pt i ∈ s) : s = base := by
  obtain ⟨j, rfl⟩ := in_table hs
  rw [first_row j h, base_row]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L286-L292 (via LTS Wiki)
theorem transport_unique {s : Set X} (hs : s ∈ blocks)
    {g : Perm} (hg : g ∈ mathieu12) (h : ∀ i : I, g (pt i) ∈ s) :
    s = g '' base := by
  have hpre : g.symm '' s ∈ blocks := maps (acts (mathieu12.inv_mem hg)) hs
  have heq := base_unique hpre (fun i => ⟨g (pt i), h i, g.symm_apply_apply _⟩)
  rw [← heq, Set.image_image]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L294-L308 (via LTS Wiki)
theorem completion (s : Set X) (hs : s.encard = 5) :
    ∃! b, b ∈ blocks ∧ s ⊆ b := by
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card I = Nat.card ↥s by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hs]
    simp [I])
  obtain ⟨g, hg, h⟩ := align (fun i => (e i : X)) (Subtype.val_injective.comp e.injective)
  refine ⟨g '' base, ⟨maps (acts hg) base_block, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨pt i, fixed_in_base i, (h i).trans (congrArg Subtype.val hi)⟩
  · rintro b ⟨hb, hsb⟩
    apply transport_unique hb hg
    intro i
    rw [h]
    exact hsb (e i).property

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L310-L311 (via LTS Wiki)
theorem pt_inj : Function.Injective pt :=
  fun _ _ h => Fin.ext (congrArg (fun x : X => x.val) h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L315-L333 (via LTS Wiki)
theorem reach {s : Set X} (hs : s ∈ blocks) {x : X} (hx : x ∈ s) :
    ∃ g : Perm, g ∈ mathieu12 ∧ g 0 = x ∧ g '' base = s := by
  obtain ⟨σ, rfl⟩ := hs
  obtain ⟨u, hu, rfl⟩ := hx
  let t := Equiv.swap (0 : X) u
  obtain ⟨g, hg, h⟩ := align (fun i => t (pt i)) (t.injective.comp pt_inj)
  have h0 : g 0 = u := (h 0).trans (Equiv.swap_apply_left _ _)
  have stab : base = g '' base := by
    apply transport_unique base_block hg
    intro i
    rw [h]
    simp only [t, Equiv.swap_apply_def]
    split_ifs
    · exact hu
    · exact fixed_in_base 0
    · exact fixed_in_base i
  refine ⟨(σ : Perm) * g, mathieu12.mul_mem σ.property hg, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h0]
  · rw [image_mul, ← stab]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L335-L348 (via LTS Wiki)
theorem design : IsDesign blocks := by
  refine ⟨?_, ?_, completion, ?_⟩
  · norm_num [X, ENat.card_eq_coe_fintype_card]
  · rintro _ ⟨σ, rfl⟩
    rw [(σ : Perm).injective.injOn.encard_image]
    have he : base = ↑({0, 1, 2, 3, 4, 8} : Finset X) := by simp [base]
    rw [he, Set.encard_coe_eq_coe_finsetCard]
    decide
  · intro b hb x hx c hc y hy
    obtain ⟨g, hg, gx, gb⟩ := reach hb hx
    obtain ⟨f, hf, fy, fc⟩ := reach hc hy
    refine ⟨f * g⁻¹, acts (mathieu12.mul_mem hf (mathieu12.inv_mem hg)), ?_, ?_⟩
    · rw [← gx, ← Equiv.Perm.mul_apply, mul_assoc, inv_mul_cancel, mul_one, fy]
    · rw [← gb, ← image_mul, mul_assoc, inv_mul_cancel, mul_one, fc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L349-L352 (via LTS Wiki)
theorem outside (x : X) : out x = true ↔ x ∉ base := by
  simp only [base, mem_insert_iff, mem_singleton_iff]
  revert x
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L354-L359 (via LTS Wiki)
theorem matching {s : Set X} (hs : s ∈ blocks) (i : I)
    (h : ∀ k : I, k ≠ i → pt k ∈ s) (x : X) (hx : out x = true) (hxs : x ∈ s) :
    mate i x ∈ s ∧
    ∀ y : X, out y = true → y ∈ s → y ≠ x → y = mate i x := by
  obtain ⟨j, rfl⟩ := in_table hs
  exact pairs j i h x hx hxs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L363-L410 (via LTS Wiki)
theorem rigid {g : Perm} (hg : g ∈ aut blocks)
    (fix : ∀ i : I, g (pt i) = pt i) : g = 1 := by
  have hb : g '' base = base := base_unique (maps hg base_block)
    (fun i => ⟨pt i, fixed_in_base i, fix i⟩)
  have hout (x : X) (hx : out x = true) : out (g x) = true := by
    apply (outside _).mpr
    rw [← hb, g.injective.mem_set_image]
    exact (outside x).mp hx
  have comm (i : I) (x : X) (hx : out x = true) :
      g (mate i x) = mate i (g x) := by
    let t := Equiv.swap (pt i) x
    obtain ⟨f, hf, h⟩ := align (fun k => t (pt k)) (t.injective.comp pt_inj)
    let s := f '' base
    have hs : s ∈ blocks := maps (acts hf) base_block
    have hxs : x ∈ s := ⟨pt i, fixed_in_base i, (h i).trans (Equiv.swap_apply_left _ _)⟩
    have h4 (k : I) (hk : k ≠ i) : pt k ∈ s := by
      have hkx : pt k ≠ x := fun he => (outside x).mp hx (he ▸ fixed_in_base k)
      exact ⟨pt k, fixed_in_base k, (h k).trans
        (Equiv.swap_apply_of_ne_of_ne (pt_inj.ne hk) hkx)⟩
    have hm := (matching hs i h4 x hx hxs).1
    have h4' (k : I) (hk : k ≠ i) : pt k ∈ g '' s := ⟨pt k, h4 k hk, fix k⟩
    exact (matching (maps hg hs) i h4' (g x) (hout x hx) ⟨x, hxs, rfl⟩).2
      _ (hout _ (mate_spec i x hx).1) ⟨_, hm, rfl⟩ (g.injective.ne (mate_spec i x hx).2)
  have h5 : g 5 = 5 := by
    apply (unique_fixed (g 5) (hout 5 (by decide))).mp
    unfold walk
    rw [← comm 0 5 (by decide), ← comm 1 _ (by decide), ← comm 4 _ (by decide),
        ← comm 3 _ (by decide)]
    exact congrArg g ((unique_fixed 5 (by decide)).mpr rfl)
  have allout (x : X) (hx : out x = true) : g x = x := by
    rcases mates_cover x hx with rfl | ⟨i, rfl⟩
    · exact h5
    · rw [comm i 5 (by decide), h5]
  have cases_base (x : X) (hx : x ∈ base) : x = 8 ∨ ∃ i : I, pt i = x := by
    simp only [base, mem_insert_iff, mem_singleton_iff] at hx
    revert x
    decide
  apply Equiv.ext
  intro x
  change g x = x
  by_cases hx : x ∈ base
  · rcases cases_base x hx with rfl | ⟨i, rfl⟩
    · have h8 : g 8 ∈ base := hb ▸ (show g 8 ∈ g '' base from ⟨8, hx, rfl⟩)
      rcases cases_base (g 8) h8 with e | ⟨i, hi⟩
      · exact e
      · exact hi.symm.trans (g.injective ((fix i).trans hi))
    · exact fix i
  · exact allout x ((outside x).mpr hx)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/proofs/mo-263889.R1.H3.lean#L412-L422 (via LTS Wiki)
theorem full : aut blocks = mathieu12 := by
  refine le_antisymm ?_ acts
  intro f hf
  obtain ⟨g, hg, h⟩ := align (fun i => f (pt i)) (f.injective.comp pt_inj)
  have hgf : g⁻¹ * f = 1 := by
    apply rigid ((aut blocks).mul_mem ((aut blocks).inv_mem (acts hg)) hf)
    intro i
    rw [Equiv.Perm.mul_apply, ← h]
    exact g.symm_apply_apply _
  rw [inv_mul_eq_one.mp hgf] at hg
  exact hg

end SmallWitt

namespace Build
open Set
variable {X I : Type}

structure Flip (X : Type) where
  D : Set X
  f : X → X

structure Frame (X I : Type) where
  S : Set X
  B : Set (Set X)
  L : I → Flip X

structure Valid (S : Set X) (B : Set (Set X)) (l : Flip X) : Prop where
  sub : l.D ⊆ S
  stay : ∀ ⦃x⦄, x ∈ l.D → l.f x ∈ l.D
  inv : ∀ ⦃x⦄, x ∈ l.D → l.f (l.f x) = x
  act : ∀ ⦃b⦄, b ∈ B → b ⊆ l.D → l.f '' b ∈ B
  closed : ∀ ⦃b⦄, b ∈ B → ∀ ⦃s : Set X⦄, s.encard = 5 → s ⊆ b → s ⊆ l.D → b ⊆ l.D

structure Good (M : Frame X I) : Prop where
  sub : ∀ ⦃b⦄, b ∈ M.B → b ⊆ M.S
  size : ∀ ⦃b⦄, b ∈ M.B → b.encard = 6
  uniq : ∀ ⦃b⦄, b ∈ M.B → ∀ ⦃c⦄, c ∈ M.B →
    ∀ ⦃s : Set X⦄, s.encard = 5 → s ⊆ b → s ⊆ c → b = c
  ok : ∀ i, Valid M.S M.B (M.L i)

structure Grows (M N : Frame X I) : Prop where
  pts : M.S ⊆ N.S
  blocks : M.B ⊆ N.B
  dom : ∀ i, (M.L i).D ⊆ (N.L i).D
  agree : ∀ i ⦃x⦄, x ∈ (M.L i).D → (N.L i).f x = (M.L i).f x

variable {M N O : Frame X I}

theorem Grows.trans (h : Grows M N) (k : Grows N O) : Grows M O :=
  ⟨h.pts.trans k.pts, h.blocks.trans k.blocks, fun i => (h.dom i).trans (k.dom i),
   fun i _ hx => (k.agree i (h.dom i hx)).trans (h.agree i hx)⟩

theorem Valid.inj {S : Set X} {B : Set (Set X)} {l : Flip X} (v : Valid S B l) :
    InjOn l.f l.D := by
  intro x hx y hy h
  exact (v.inv hx).symm.trans ((congrArg l.f h).trans (v.inv hy))

theorem twice {g : X → X} {s : Set X} (h : ∀ x ∈ s, g (g x) = x) :
    g '' (g '' s) = s := by
  rw [image_image]
  exact (image_congr h).trans (image_id _)

theorem fiveEq {s t : Set X} (hs : s.encard = 5) (ht : t.encard = 5) (h : s ⊆ t) : s = t :=
  (finite_of_encard_eq_coe (k := 5) hs).eq_of_subset_of_encard_le h (by rw [hs, ht])

def Gap (M : Frame X I) (s : Set X) : Prop :=
  s.encard = 5 ∧ s ⊆ M.S ∧ ∀ b ∈ M.B, ¬s ⊆ b

theorem gap_flip (h : Good M) {s : Set X} (hs : Gap M s) (i : I)
    (hd : s ⊆ (M.L i).D) : Gap M ((M.L i).f '' s) := by
  have v := h.ok i
  have hD : (M.L i).f '' s ⊆ (M.L i).D := by
    rintro _ ⟨x, hx, rfl⟩
    exact v.stay (hd hx)
  have hc := (v.inj.mono hd).encard_image.trans hs.1
  refine ⟨hc, hD.trans v.sub, ?_⟩
  intro b hb hsub
  apply hs.2.2 _ (v.act hb (v.closed hb hc hsub hD))
  exact fun x hx => ⟨_, hsub ⟨x, hx, rfl⟩, v.inv (hd hx)⟩

-- Complete each missing five-set with its own fresh point.
theorem fill (h : Good M) (p : Set X → X)
    (hp : ∀ s, Gap M s → p s ∉ M.S)
    (hi : ∀ s t, Gap M s → Gap M t → p s = p t → s = t) :
    ∃ N : Frame X I, Good N ∧ Grows M N ∧
      (∀ x ∈ N.S, x ∈ M.S ∨ ∃ s, Gap M s ∧ p s = x) ∧
      (∀ s : Set X, s.encard = 5 → s ⊆ M.S → ∃ b ∈ N.B, s ⊆ b) := by
  classical
  let F (s : Set X) := insert (p s) s
  let S : Set X := {x | x ∈ M.S ∨ ∃ s, Gap M s ∧ p s = x}
  let B : Set (Set X) := {b | b ∈ M.B ∨ ∃ s, Gap M s ∧ F s = b}
  have old : M.S ⊆ S := fun _ hx => Or.inl hx
  have oldB : M.B ⊆ B := fun _ hb => Or.inl hb
  have fresh {s : Set X} (hs : Gap M s) : F s ∈ B := Or.inr ⟨s, hs, rfl⟩
  have ext (i : I) : ∃ l : Flip X, Valid S B l ∧ (M.L i).D ⊆ l.D ∧
      ∀ x ∈ (M.L i).D, l.f x = (M.L i).f x := by
    let r := M.L i
    have v : Valid M.S M.B r := h.ok i
    let P (x : X) := ∃ s, Gap M s ∧ s ⊆ r.D ∧ p s = x
    let D : Set X := {x | x ∈ r.D ∨ P x}
    let f (x : X) := if hx : P x then p (r.f '' hx.choose) else r.f x
    have orig {x} (hx : x ∈ M.S) : f x = r.f x := by
      have hn : ¬P x := by
        rintro ⟨s, hs, _, rfl⟩
        exact hp s hs hx
      exact dif_neg hn
    have onTip {s} (hs : Gap M s) (hd : s ⊆ r.D) : f (p s) = p (r.f '' s) := by
      have hx : P (p s) := ⟨s, hs, hd, rfl⟩
      dsimp [f]
      rw [dif_pos hx, hi _ _ hx.choose_spec.1 hs hx.choose_spec.2.2]
    have back {x} (hx : x ∈ M.S) (hd : x ∈ D) : x ∈ r.D := by
      rcases hd with h1 | ⟨s, hs, _, rfl⟩
      · exact h1
      · exact (hp s hs hx).elim
    have prev {s} (hs : s ⊆ M.S) (hd : s ⊆ D) : s ⊆ r.D :=
      fun _ hx => back (hs hx) (hd hx)
    have maps {s} (hd : s ⊆ r.D) : r.f '' s ⊆ r.D := by
      rintro _ ⟨x, hx, rfl⟩
      exact v.stay (hd hx)
    refine ⟨⟨D, f⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ hx => Or.inl hx, fun _ hx => orig (v.sub hx)⟩
    · rintro x (hx | ⟨s, hs, _, rfl⟩)
      · exact old (v.sub hx)
      · exact Or.inr ⟨s, hs, rfl⟩
    · intro x hx
      change f x ∈ D
      rcases hx with hx | ⟨s, hs, hd, rfl⟩
      · rw [orig (v.sub hx)]
        exact Or.inl (v.stay hx)
      · rw [onTip hs hd]
        exact Or.inr ⟨_, gap_flip h hs i hd, maps hd, rfl⟩
    · intro x hx
      change f (f x) = x
      rcases hx with hx | ⟨s, hs, hd, rfl⟩
      · rw [orig (v.sub hx), orig (v.sub (v.stay hx)), v.inv hx]
      · have hg : Gap M (r.f '' s) := gap_flip h hs i hd
        rw [onTip hs hd, onTip hg (maps hd), twice (fun x hx => v.inv (hd hx))]
    · intro b hb hd
      change f '' b ∈ B
      rcases hb with hb | ⟨s, hs, rfl⟩
      · rw [show f '' b = r.f '' b from image_congr (fun _ hx => orig (h.sub hb hx))]
        exact oldB (v.act hb (prev (h.sub hb) hd))
      · have hD := prev hs.2.1 ((subset_insert _ _).trans hd)
        unfold F
        rw [image_insert_eq, onTip hs hD, show f '' s = r.f '' s from
          image_congr (fun _ hx => orig (hs.2.1 hx))]
        exact fresh (gap_flip h hs i hD)
    · intro b hb t ht htb htd
      rcases hb with hb | ⟨s, hs, rfl⟩
      · have hD := v.closed hb ht htb (prev (htb.trans (h.sub hb)) htd)
        exact fun x hx => Or.inl (hD hx)
      · have hD : s ⊆ r.D := by
          by_cases hm : p s ∈ t
          · rcases htd hm with hor | ⟨u, hu, hdu, he⟩
            · exact (hp s hs (v.sub hor)).elim
            · exact hi u s hu hs he ▸ hdu
          · have he := fiveEq ht hs.1 ((subset_insert_iff_of_notMem hm).mp htb)
            exact prev hs.2.1 (he ▸ htd)
        exact insert_subset_iff.mpr ⟨Or.inr ⟨s, hs, hD, rfl⟩, fun _ hx => Or.inl (hD hx)⟩
  choose L hv hdom hag using ext
  refine ⟨⟨S, B, L⟩, ⟨?_, ?_, ?_, hv⟩, ⟨old, oldB, hdom, fun i _ hx => hag i _ hx⟩,
    fun _ hx => hx, ?_⟩
  · rintro b (hb | ⟨s, hs, rfl⟩)
    · exact (h.sub hb).trans old
    · exact insert_subset_iff.mpr ⟨Or.inr ⟨s, hs, rfl⟩, hs.2.1.trans old⟩
  · rintro b (hb | ⟨s, hs, rfl⟩)
    · exact h.size hb
    · rw [show F s = insert (p s) s from rfl, encard_insert_of_notMem
        (fun hx => hp s hs (hs.2.1 hx)), hs.1]
      norm_num
  · have clash {t s b : Set X} (ht : t.encard = 5) (hs : Gap M s) (hb : b ∈ M.B)
        (h1 : t ⊆ F s) (h2 : t ⊆ b) : False := by
      have he := fiveEq ht hs.1 ((subset_insert_iff_of_notMem
        (fun hx => hp s hs (h.sub hb (h2 hx)))).mp h1)
      exact hs.2.2 b hb (he ▸ h2)
    intro b hb c hc t ht h1 h2
    rcases hb with hb | ⟨s, hs, rfl⟩ <;> rcases hc with hc | ⟨u, hu, rfl⟩
    · exact h.uniq hb hc ht h1 h2
    · exact (clash ht hu hb h2 h1).elim
    · exact (clash ht hs hc h1 h2).elim
    · apply congrArg F
      have sep {a b} (ha : Gap M a) (hb : Gap M b) (hh : t ⊆ F b)
          (hm : p a ∈ t) : a = b := by
        rcases hh hm with he | hin
        · exact hi a b ha hb he
        · exact (hp a ha (hb.2.1 hin)).elim
      by_cases hst : p s ∈ t
      · exact sep hs hu h2 hst
      by_cases hut : p u ∈ t
      · exact (sep hu hs h1 hut).symm
      exact (fiveEq ht hs.1 ((subset_insert_iff_of_notMem hst).mp h1)).symm.trans
        (fiveEq ht hu.1 ((subset_insert_iff_of_notMem hut).mp h2))
  · intro s hs hS
    by_cases hcov : ∃ b ∈ M.B, s ⊆ b
    · obtain ⟨b, hb, hsb⟩ := hcov
      exact ⟨b, oldB hb, hsb⟩
    · exact ⟨F s, fresh ⟨hs, hS, fun b hb hsb => hcov ⟨b, hb, hsb⟩⟩, subset_insert _ _⟩


-- Glue a separate copy to each closed domain. The two copies are
-- interchanged by an involution which extends the prescribed map.
theorem double [Nonempty X] (h : Good M) (p : I → X → X)
    (hp : ∀ i x, p i x ∉ M.S)
    (hi : ∀ i j x y, p i x = p j y → i = j ∧ x = y) :
    ∃ N : Frame X I, Good N ∧ Grows M N ∧ (∀ i, M.S ⊆ (N.L i).D) ∧
      ∀ x ∈ N.S, x ∈ M.S ∨ ∃ i y, p i y = x := by
  classical
  let g (i : I) (x : X) := if x ∈ (M.L i).D then (M.L i).f x else p i x
  have eq (i : I) {x} (hx : x ∈ (M.L i).D) : g i x = (M.L i).f x := if_pos hx
  have back (i : I) {x} (hx : g i x ∈ M.S) : x ∈ (M.L i).D := by
    by_contra hn
    exact hp i x (by simpa only [g, if_neg hn] using hx)
  have inside (i : I) {x} (hx : x ∈ (M.L i).D) : g i x ∈ (M.L i).D := by
    rw [eq i hx]
    exact (h.ok i).stay hx
  have gi (i : I) : Function.Injective (g i) := by
    intro x y e
    by_cases hx : x ∈ (M.L i).D
    · have hy := back i (x := y) (e ▸ (h.ok i).sub (inside i hx))
      rw [eq i hx, eq i hy] at e
      exact (h.ok i).inj hx hy e
    · have hy : y ∉ (M.L i).D := fun hy =>
        hx (back i (e.symm ▸ (h.ok i).sub (inside i hy)))
      simp only [g, if_neg hx, if_neg hy] at e
      exact (hi i i x y e).2
  let D (i : I) := M.S ∪ g i '' M.S
  let f (i : I) (x : X) := if x ∈ M.S then g i x else Function.invFun (g i) x
  have old (i : I) {x} (hx : x ∈ M.S) : f i x = g i x := if_pos hx
  have rev (i : I) {x} (hx : x ∈ M.S) : f i (g i x) = x := by
    by_cases he : g i x ∈ M.S
    · have hd := back i he
      rw [old i he, eq i (inside i hd), eq i hd, (h.ok i).inv hd]
    · exact (if_neg he).trans (Function.leftInverse_invFun (gi i) x)
  let S := {x | x ∈ M.S ∨ ∃ i y, p i y = x}
  let B : Set (Set X) := {b | b ∈ M.B ∨ ∃ i c, c ∈ M.B ∧ g i '' c = b}
  let L (i : I) : Flip X := ⟨D i, f i⟩
  have ds (i : I) : D i ⊆ S := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Or.inl hx
    by_cases hid : y ∈ (M.L i).D
    · exact Or.inl ((h.ok i).sub (inside i hid))
    · exact Or.inr ⟨i, y, (if_neg hid).symm⟩
  have glu {i j : I} (hne : i ≠ j) {x} (hx : g j x ∈ D i) :
      x ∈ (M.L j).D := by
    rcases hx with hx | ⟨y, hy, he⟩
    · exact back j hx
    by_cases hd : y ∈ (M.L i).D
    · exact back j (he ▸ (h.ok i).sub (inside i hd))
    by_contra hn
    simp only [g, if_neg hd, if_neg hn] at he
    exact hne (hi _ _ _ _ he).1
  have reduce (i : I) {b} (hb : b ∈ M.B) {t : Set X} (ht : t.encard = 5)
      (htb : t ⊆ g i '' b) (hm : ∀ x, g i x ∈ t → x ∈ (M.L i).D) :
      g i '' b ∈ M.B := by
    let a := g i ⁻¹' t
    have hab : a ⊆ b := fun x hx => (gi i).mem_set_image.mp (htb hx)
    have hc : a.encard = 5 := by
      have he : g i '' a = t := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          obtain ⟨y, _, rfl⟩ := htb hx
          exact ⟨y, hx, rfl⟩
      rw [← (gi i).encard_image a, he, ht]
    have hd := (h.ok i).closed hb hc hab (fun x hx => hm x hx)
    rw [show g i '' b = (M.L i).f '' b from image_congr (fun _ hx => eq i (hd hx))]
    exact (h.ok i).act hb hd
  have subcopy (i : I) {b} (hb : b ∈ M.B) : g i '' b ⊆ D i := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inr ⟨x, h.sub hb hx, rfl⟩
  have localize (i : I) {b} (hb : b ∈ B) {s : Set X} (hs : s.encard = 5)
      (hsb : s ⊆ b) (hd : s ⊆ D i) : b ∈ M.B ∨ ∃ c ∈ M.B, g i '' c = b := by
    rcases hb with hb | ⟨j, c, hc, rfl⟩
    · exact Or.inl hb
    by_cases he : i = j
    · subst j
      exact Or.inr ⟨c, hc, rfl⟩
    exact Or.inl (reduce j hc hs hsb (fun _ hx => glu he (hd hx)))
  have onold {b c} (hb : b ∈ M.B) (hc : c ∈ B) {s : Set X} (hs : s.encard = 5)
      (hsb : s ⊆ b) (hsc : s ⊆ c) : b = c := by
    apply h.uniq hb _ hs hsb hsc
    rcases hc with hc | ⟨i, a, ha, rfl⟩
    · exact hc
    exact reduce i ha hs hsc (fun _ hx => back i (h.sub hb (hsb hx)))
  have stable (i : I) {x} (hx : x ∈ D i) : f i x ∈ D i ∧ f i (f i x) = x := by
    rcases hx with hx | ⟨y, hy, rfl⟩
    · rw [old i hx, rev i hx]
      exact ⟨Or.inr ⟨x, hx, rfl⟩, rfl⟩
    · rw [rev i hy, old i hy]
      exact ⟨Or.inl hy, rfl⟩
  have closed (i : I) {b} (hb : b ∈ B) {s : Set X} (hs : s.encard = 5)
      (hsb : s ⊆ b) (hd : s ⊆ D i) : b ⊆ D i := by
    rcases localize i hb hs hsb hd with hb | ⟨c, hc, rfl⟩
    · exact fun _ hx => Or.inl (h.sub hb hx)
    exact subcopy i hc
  have size {b} (hb : b ∈ B) : b.encard = 6 := by
    rcases hb with hb | ⟨i, c, hc, rfl⟩
    · exact h.size hb
    exact ((gi i).encard_image _).trans (h.size hc)
  have action (i : I) {b} (hb : b ∈ B) (hd : b ⊆ D i) : f i '' b ∈ B := by
    obtain ⟨s, hs, hc⟩ := exists_subset_encard_eq (s := b) (k := 5)
      (by rw [size hb]; norm_num)
    rcases localize i hb hc hs (hs.trans hd) with hb | ⟨c, hc, rfl⟩
    · exact Or.inr ⟨i, b, hb, image_congr (fun _ hx => (old i (h.sub hb hx)).symm)⟩
    · rw [image_image, show (fun x => f i (g i x)) '' c = c from
        (image_congr (fun _ hx => rev i (h.sub hc hx))).trans (image_id c)]
      exact Or.inl hc
  refine ⟨⟨S, B, L⟩, ⟨?_, fun _ hb => size hb, ?_, ?_⟩,
    ⟨fun _ hx => Or.inl hx, fun _ hb => Or.inl hb, fun i _ hx => Or.inl ((h.ok i).sub hx),
     fun i _ hx => (old i ((h.ok i).sub hx)).trans (eq i hx)⟩,
    fun _ _ hx => Or.inl hx, fun _ hx => hx⟩
  · rintro b (hb | ⟨i, c, hc, rfl⟩)
    · exact fun _ hx => Or.inl (h.sub hb hx)
    exact (subcopy i hc).trans (ds i)
  · intro b hb c hc s hs hsb hsc
    rcases hb with hb | ⟨i, a, ha, rfl⟩
    · exact onold hb hc hs hsb hsc
    rcases localize i hc hs hsc (hsb.trans (subcopy i ha)) with hc | ⟨d, hd, rfl⟩
    · exact (onold hc (Or.inr ⟨i, a, ha, rfl⟩) hs hsc hsb).symm
    have sch : (f i '' s).encard = 5 := by
      have hinj : InjOn (f i) s := by
        intro x hx y hy he
        exact (stable i (subcopy i ha (hsb hx))).2.symm.trans
          ((congrArg (f i) he).trans (stable i (subcopy i ha (hsb hy))).2)
      exact hinj.encard_image.trans hs
    have pull {u} (hu : u ∈ M.B) (hu' : s ⊆ g i '' u) : f i '' s ⊆ u := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hu' hx
      rwa [rev i (h.sub hu hy)]
    rw [h.uniq ha hd sch (pull ha hsb) (pull hd hsc)]
  · intro i
    exact ⟨ds i, fun _ hx => (stable i hx).1, fun _ hx => (stable i hx).2,
      fun _ hb hd => action i hb hd, fun _ hb _ hs hsb hd => closed i hb hs hsb hd⟩


theorem enum {b : Set X} {k : ℕ} (hb : b.encard = k) :
    ∃ e : Fin k → X, Function.Injective e ∧ range e = b := by
  let : Finite b := (finite_of_encard_eq_coe hb).to_subtype
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin k) = Nat.card ↥b by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hb]
    simp)
  refine ⟨fun j => e j, Subtype.val_injective.comp e.injective, ?_⟩
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact (e j).property
  · intro hx
    obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
    exact ⟨j, congrArg Subtype.val hj⟩

def blank (X : Type) : Flip X := ⟨∅, id⟩

theorem hasPoint {s : Set X} (hs : s.encard = 5) : ∃ x, x ∈ s := by
  obtain ⟨e, _, rfl⟩ := enum (k := 5) hs
  exact ⟨_, 0, rfl⟩

theorem idle (S : Set X) (B : Set (Set X)) (_hb : ∀ b ∈ B, b.encard = 6) :
    Valid S B (blank X) := by
  refine ⟨empty_subset _, fun _ hx => hx, fun _ _ => rfl, ?_, ?_⟩
  · intro b h hd
    simpa [blank] using h
  · intro b h s hs _ hd
    obtain ⟨x, hx⟩ := hasPoint hs
    exact (hd hx : False).elim


abbrev Label (X : Type) := ℕ × (Fin 6 → X)

-- An isolated block can be interchanged with any existing block in any order.
theorem hub {M : Frame X (Label X)} (h : Good M) (n : ℕ)
    (he : ∀ i : Label X, n ≤ i.1 → (M.L i).D = ∅)
    (u : Fin 6 → X) (hu : Function.Injective u) (hf : ∀ j, u j ∉ M.S) :
    ∃ N : Frame X (Label X), Good N ∧ Grows M N ∧ N.S = M.S ∪ range u ∧
    ∀ e : Fin 6 → X, Function.Injective e → range e ∈ M.B →
      ∀ j, e j ∈ (N.L (n,e)).D ∧ (N.L (n,e)).f (e j) = u j := by
  classical
  let S := M.S ∪ range u
  let B := insert (range u) M.B
  have newB : range u ∈ B := mem_insert _ _
  have oldB : M.B ⊆ B := subset_insert _ _
  have apart {x} (hx : x ∈ range u) : x ∉ M.S := by
    obtain ⟨j, rfl⟩ := hx
    exact hf j
  have sep {s : Set X} (hs : s.encard = 5) (h1 : s ⊆ range u) (h2 : s ⊆ M.S) :
      False := by
    obtain ⟨x, hx⟩ := hasPoint hs
    exact apart (h1 hx) (h2 hx)
  have make (e : Fin 6 → X) (hi : Function.Injective e) (hb : range e ∈ M.B) :
      ∃ l : Flip X, Valid S B l ∧ ∀ j, e j ∈ l.D ∧ l.f (e j) = u j := by
    let f (x : X) := if x ∈ M.S then u (Function.invFun e x) else e (Function.invFun u x)
    have go (j) : f (e j) = u j := by
      have hj := h.sub hb (show e j ∈ range e from ⟨j, rfl⟩)
      simp only [f, if_pos hj, Function.leftInverse_invFun hi j]
    have ret (j) : f (u j) = e j := by
      simp only [f, if_neg (hf j), Function.leftInverse_invFun hu j]
    let D := range e ∪ range u
    have sub {s} (hs : s ⊆ M.S) (hd : s ⊆ D) : s ⊆ range e := by
      intro x hx
      exact (hd hx).resolve_right (fun ha => apart ha (hs hx))
    refine ⟨⟨D, f⟩, ⟨union_subset_union_left _ (h.sub hb), ?_, ?_, ?_, ?_⟩,
      fun j => ⟨Or.inl ⟨j, rfl⟩, go j⟩⟩
    · intro x hx
      change f x ∈ D
      rcases hx with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact Or.inr ⟨j, (go j).symm⟩
      · exact Or.inl ⟨j, (ret j).symm⟩
    · intro x hx
      change f (f x) = x
      rcases hx with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · rw [go, ret]
      · rw [ret, go]
    · intro b hbb hd
      change f '' b ∈ B
      rcases hbb with heq | hbb
      · change b = range u at heq
        rw [heq, ← range_comp', funext ret]
        exact oldB hb
      · have hsub := sub (h.sub hbb) hd
        have eqb := (finite_of_encard_eq_coe (k := 6) (h.size hbb)).eq_of_subset_of_encard_le
          hsub (by rw [h.size hb, h.size hbb])
        rw [eqb, ← range_comp', funext go]
        exact newB
    · intro b hbb s hs hsb hd
      rcases hbb with heq | hbb
      · change b = range u at heq
        exact heq.symm ▸ (show range u ⊆ D from fun _ hx => Or.inr hx)
      · have hsub := sub (hsb.trans (h.sub hbb)) hd
        rw [h.uniq hbb hb hs hsb hsub]
        exact fun _ hx => Or.inl hx
  have ext (i : Label X) : ∃ l : Flip X, Valid S B l ∧ (M.L i).D ⊆ l.D ∧
      (∀ x ∈ (M.L i).D, l.f x = (M.L i).f x) ∧
      (i.1 = n → Function.Injective i.2 → range i.2 ∈ M.B →
        ∀ j, i.2 j ∈ l.D ∧ l.f (i.2 j) = u j) := by
    by_cases ht : i.1 = n ∧ Function.Injective i.2 ∧ range i.2 ∈ M.B
    · obtain ⟨l, hv, H⟩ := make i.2 ht.2.1 ht.2.2
      have hem := he i ht.1.ge
      exact ⟨l, hv, by rw [hem]; exact empty_subset _, fun _ hx => by rw [hem] at hx; exact False.elim hx,
        fun _ _ _ => H⟩
    have v := h.ok i
    refine ⟨M.L i, ⟨fun _ hx => Or.inl (v.sub hx), v.stay, v.inv, ?_, ?_⟩,
      fun _ hx => hx, fun _ _ => rfl, fun h1 h2 h3 => (ht ⟨h1,h2,h3⟩).elim⟩
    · intro b hbb hd
      rcases hbb with heq | hbb
      · change b = range u at heq
        subst b
        exact (hf 0 (v.sub (hd ⟨0, rfl⟩))).elim
      exact oldB (v.act hbb hd)
    · intro b hbb s hs hsb hd
      rcases hbb with heq | hbb
      · change b = range u at heq
        exact (sep hs (heq ▸ hsb) (hd.trans v.sub)).elim
      exact v.closed hbb hs hsb hd
  choose L hv hd ha hw using ext
  refine ⟨⟨S, B, L⟩, ⟨?_, ?_, ?_, hv⟩, ⟨fun _ hx => Or.inl hx, oldB, hd,
    fun i _ hx => ha i _ hx⟩, rfl, fun e hi hb => hw (n,e) rfl hi hb⟩
  · intro b hb
    rcases hb with heq | hb
    · change b = range u at heq
      subst b
      exact fun _ hx => Or.inr hx
    exact fun _ hx => Or.inl (h.sub hb hx)
  · intro b hb
    rcases hb with heq | hb
    · change b = range u at heq
      rw [heq, ← image_univ, hu.encard_image]
      simp [ENat.card_eq_coe_fintype_card]
    exact h.size hb
  · intro b hb c hc s hs h1 h2
    change b = range u ∨ b ∈ M.B at hb
    change c = range u ∨ c ∈ M.B at hc
    rcases hb with rfl | hb <;> rcases hc with rfl | hc
    · rfl
    · exact (sep hs h1 (h2.trans (h.sub hc))).elim
    · exact (sep hs h2 (h1.trans (h.sub hb))).elim
    · exact h.uniq hb hc hs h1 h2


-- The first coordinate supplies successive fresh layers. The second is a
-- finite tree, large enough to name all the simultaneous copies and tips.
inductive Tree (A : Type) where
  | seed : A → Tree A
  | num : ℕ → Tree A
  | pair : Tree A → Tree A → Tree A
  | five : (Fin 5 → Tree A) → Tree A
  | six : (Fin 6 → Tree A) → Tree A

variable {A : Type}
abbrev Pt (A : Type) := ℕ × Tree A
def encode (x : Pt A) : Tree A := .pair (.num x.1) x.2

theorem encode_inj : Function.Injective (encode (A := A)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  simp [encode] at h
  exact Prod.ext h.1 h.2

def stage (A : Type) (n : ℕ) : Set (Pt A) := {x | x.1 ≤ 3*n}
def center (A : Type) (n : ℕ) (j : Fin 6) : Pt A := (3*n+1, .num j.val)
abbrev Board (A : Type) := Frame (Pt A) (Label (Pt A))

structure Ready (n : ℕ) (M : Board A) : Prop where
  good : Good M
  support : M.S = stage A n
  empty : ∀ i : Label (Pt A), n ≤ i.1 → (M.L i).D = ∅

structure Step (n : ℕ) (M N : Board A) : Prop extends Grows M N where
  total : ∀ i : Label (Pt A), i.1 ≤ n → M.S ⊆ (N.L i).D
  cover : ∀ s : Set (Pt A), s.encard = 5 → s ⊆ M.S → ∃ b ∈ N.B, s ⊆ b
  send : ∀ e : Fin 6 → Pt A, Function.Injective e → range e ∈ M.B →
    ∀ j, e j ∈ (N.L (n,e)).D ∧ (N.L (n,e)).f (e j) = center A n j

theorem advance {n} {M : Board A} (h : Ready n M) :
    ∃ N : Board A, Ready (n+1) N ∧ Step n M N := by
  classical
  let : Nonempty (Pt A) := ⟨(0, .num 0)⟩
  have ch : Function.Injective (center A n) := by
    intro i j he
    simp [center] at he
    exact Fin.ext he
  obtain ⟨H,hH,gH,sH,wH⟩ := hub h.good n h.empty (center A n) ch (by
    intro j
    rw [h.support]
    simp [stage,center])
  have ht {x} (hx : x ∈ H.S) : x.1 ≤ 3*n+1 := by
    rw [sH, h.support] at hx
    rcases hx with hx | ⟨j,rfl⟩
    · exact (show x.1 ≤ 3*n from hx).trans (by omega)
    exact le_rfl
  let p (i : Label (Pt A)) (x : Pt A) : Pt A :=
    (3*n+2, .pair (.num i.1) (.pair (.six (encode ∘ i.2)) (encode x)))
  have pi : ∀ i j x y, p i x = p j y → i = j ∧ x = y := by
    rintro ⟨k,e⟩ ⟨l,f⟩ x y he
    simp only [p, Prod.mk.injEq, Tree.pair.injEq, Tree.num.injEq, Tree.six.injEq,
      true_and] at he
    exact ⟨Prod.ext he.1 (funext fun z => encode_inj (congrFun he.2.1 z)), encode_inj he.2.2⟩
  obtain ⟨J,hJ,gJ,wJ,sJ⟩ := double hH p (by
    intro i x hx
    have : 3*n+2 ≤ 3*n+1 := ht hx
    omega) pi
  have jt {x} (hx : x ∈ J.S) : x.1 ≤ 3*n+2 := by
    rcases sJ x hx with hh | ⟨i,y,rfl⟩
    · exact (ht hh).trans (by omega)
    exact le_rfl
  have name (s : Set (Pt A)) : ∃ e : Fin 5 → Pt A, Gap J s → range e = s := by
    by_cases hs : Gap J s
    · obtain ⟨e, _, he⟩ := enum (k := 5) hs.1
      exact ⟨e, fun _ => he⟩
    exact ⟨fun _ => (0,.num 0), fun hg => (hs hg).elim⟩
  choose a ha using name
  let q (s : Set (Pt A)) : Pt A := (3*n+3, .five (encode ∘ a s))
  obtain ⟨K,hK,gK,sK,wK⟩ := fill hJ q (by
    intro s _ hx
    have : 3*n+3 ≤ 3*n+2 := jt hx
    omega) (by
      intro s t hs hu he
      simp only [q, Prod.mk.injEq, Tree.five.injEq, true_and] at he
      have heq : a s = a t := funext fun j => encode_inj (congrFun he j)
      exact (ha s hs).symm.trans ((congrArg range heq).trans (ha t hu)))
  have sub : K.S ⊆ stage A (n+1) := by
    intro x hx
    change x.1 ≤ 3*(n+1)
    rcases sK x hx with hj | ⟨s,_,rfl⟩
    · exact (jt hj).trans (by omega)
    change 3*n+3 ≤ 3*(n+1)
    omega
  let L (i : Label (Pt A)) := if i.1 ≤ n then K.L i else blank (Pt A)
  let N : Board A := ⟨stage A (n+1), K.B, L⟩
  have g := (gH.trans gJ).trans gK
  have lo (i : Label (Pt A)) (hi : i.1 ≤ n) : N.L i = K.L i := if_pos hi
  have hi (i : Label (Pt A)) (hi : n < i.1) : N.L i = blank (Pt A) :=
    if_neg (not_le.mpr hi)
  refine ⟨N, ⟨⟨fun _ hb => (hK.sub hb).trans sub, hK.size, hK.uniq, ?_⟩, rfl, ?_⟩,
    ⟨⟨g.pts.trans sub, g.blocks, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro i
    rcases le_or_gt i.1 n with h1 | h1
    · rw [lo i h1]
      have v := hK.ok i
      exact ⟨v.sub.trans sub, v.stay, v.inv, v.act, v.closed⟩
    · rw [hi i h1]
      exact idle _ _ (fun _ hb => hK.size hb)
  · intro i hin
    rw [hi i hin]
    rfl
  · intro i
    rcases le_or_gt i.1 n with h1 | h1
    · rw [lo i h1]
      exact g.dom i
    rw [h.empty i h1.le]
    exact empty_subset _
  · intro i x hx
    rcases le_or_gt i.1 n with h1 | h1
    · rw [lo i h1]
      exact g.agree i hx
    rw [h.empty i h1.le] at hx
    exact False.elim hx
  · intro i hin
    rw [lo i hin]
    exact (gH.pts.trans (wJ i)).trans (gK.dom i)
  · intro s hs hd
    exact wK s hs (hd.trans (gH.pts.trans gJ.pts))
  · intro e he hb j
    rw [lo (n,e) le_rfl]
    obtain ⟨hd,hw⟩ := wH e he hb j
    exact ⟨(gJ.trans gK).dom _ hd, ((gJ.trans gK).agree _ hd).trans hw⟩


theorem sequence (A : Type) :
    ∃ M : ℕ → Board A, (∀ n, Ready n (M n)) ∧ ∀ n, Step n (M n) (M (n+1)) := by
  let base : Board A := ⟨stage A 0, ∅, fun _ => blank (Pt A)⟩
  have start : Ready 0 base :=
    ⟨⟨fun _ hb => False.elim hb, fun _ hb => False.elim hb, fun _ hb => False.elim hb,
      fun _ => idle _ ∅ (fun _ hb => False.elim hb)⟩, rfl, fun _ _ => rfl⟩
  let State (n : ℕ) := {M : Board A // Ready n M}
  have push (n : ℕ) (m : State n) : ∃ l : State (n+1), Step n m.val l.val := by
    obtain ⟨N, hn, hs⟩ := advance m.property
    exact ⟨⟨N,hn⟩, hs⟩
  choose next hn using push
  let m : ∀ n, State n := Nat.rec (motive := State) ⟨base,start⟩ next
  exact ⟨fun n => (m n).1, fun n => (m n).2, fun n => hn n (m n)⟩

theorem pointed {b : Set X} (hb : b.encard = 6) {x : X} (hx : x ∈ b) :
    ∃ e : Fin 6 → X, Function.Injective e ∧ range e = b ∧ e 0 = x := by
  obtain ⟨f, hf, rfl⟩ := enum (k := 6) hb
  obtain ⟨j,rfl⟩ := hx
  let t := Equiv.swap (0 : Fin 6) j
  refine ⟨f ∘ t, hf.comp t.injective, ?_, by simp [t]⟩
  rw [range_comp, t.range_eq_univ, image_univ]

theorem realize (A : Type) : ∃ B : Set (Set (Pt A)), IsDesign B := by
  classical
  obtain ⟨M,r,k⟩ := sequence A
  let B : Set (Set (Pt A)) := {b | ∃ n, b ∈ (M n).B}
  have mono {n m : ℕ} (hn : n ≤ m) : Grows (M n) (M m) := by
    induction m, hn using Nat.le_induction with
    | base => exact ⟨fun _ hx => hx, fun _ hb => hb, fun _ _ hx => hx, fun _ _ _ => rfl⟩
    | succ m _ ih => exact ih.trans (k m).toGrows
  have both {b c} (hb : b ∈ B) (hc : c ∈ B) :
      ∃ n, b ∈ (M n).B ∧ c ∈ (M n).B := by
    obtain ⟨i,hi⟩ := hb
    obtain ⟨j,hj⟩ := hc
    exact ⟨max i j, (mono (le_max_left i j)).blocks hi, (mono (le_max_right i j)).blocks hj⟩
  have domain (i : Label (Pt A)) (x : Pt A) : ∃ n, x ∈ ((M n).L i).D := by
    refine ⟨x.1+i.1+1, (k _).total i (by omega) ?_⟩
    rw [(r _).support]
    change x.1 ≤ 3*(x.1+i.1)
    omega
  choose time htime using domain
  let F (i : Label (Pt A)) (x : Pt A) := ((M (time i x)).L i).f x
  have agree (i : Label (Pt A)) {x : Pt A} {n} (hx : x ∈ ((M n).L i).D) :
      F i x = ((M n).L i).f x := by
    rcases le_total (time i x) n with he|he
    · exact ((mono he).agree i (htime i x)).symm
    exact (mono he).agree i hx
  have inv (i : Label (Pt A)) (x : Pt A) : F i (F i x) = x := by
    have hn := htime i x
    have v := (r (time i x)).good.ok i
    exact (agree i (v.stay hn)).trans (v.inv hn)
  let perm (i : Label (Pt A)) : Equiv.Perm (Pt A) := ⟨F i,F i,inv i,inv i⟩
  have action (i : Label (Pt A)) (b) (hb : b ∈ B) : F i '' b ∈ B := by
    obtain ⟨n, hn⟩ := hb
    let m := n + i.1
    have hb' := (mono (show n ≤ m by dsimp [m]; omega)).blocks hn
    have hd := ((r m).good.sub hb').trans ((k m).total i (by dsimp [m]; omega))
    have hact := ((r (m+1)).good.ok i).act ((k m).blocks hb') hd
    refine ⟨m+1, ?_⟩
    rw [show F i '' b = ((M (m+1)).L i).f '' b from image_congr (fun _ hx => agree i (hd hx))]
    exact hact
  have belongs (i) : perm i ∈ aut B := by
    change (fun b => F i '' b) '' B = B
    ext b
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact action i c hc
    · intro hb
      exact ⟨_, action i b hb, twice (fun x _ => inv i x)⟩
  have move {b} {n} (hb : b ∈ (M n).B) {x} (hx : x ∈ b) :
      ∃ i, F i x = center A n 0 ∧ F i '' b = range (center A n) := by
    obtain ⟨e,he,rfl,rfl⟩ := pointed ((r n).good.size hb) hx
    have hw (j) : F (n,e) (e j) = center A n j := by
      obtain ⟨hd, hh⟩ := (k n).send e he hb j
      exact (agree (n,e) hd).trans hh
    exact ⟨(n,e), hw 0, (range_comp' _ _).symm.trans (congrArg range (funext hw))⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · have hi : (univ : Set (Pt A)).Infinite :=
      infinite_of_injective_forall_mem (f := fun n : ℕ => ((n, Tree.num 0) : Pt A))
        (fun _ _ he => congrArg Prod.fst he) (fun _ => mem_univ _)
    rw [encard_eq_top_iff.mpr hi]
    exact ENat.natCast_lt_top 6
  · rintro b ⟨n,hn⟩
    exact (r n).good.size hn
  · intro s hs
    obtain ⟨n, hn⟩ := ((finite_of_encard_eq_coe (k := 5) hs).image Prod.fst).bddAbove
    have hsub : s ⊆ (M n).S := by
      rw [(r n).support]
      intro x hx
      have hx' : x.1 ≤ n := hn ⟨x,hx,rfl⟩
      change x.1 ≤ 3*n
      omega
    obtain ⟨b,hb,hsb⟩ := (k n).cover s hs hsub
    have hbb : b ∈ B := ⟨_,hb⟩
    refine ⟨b, ⟨hbb,hsb⟩, ?_⟩
    rintro c ⟨hc, hsc⟩
    obtain ⟨m,hm,hm'⟩ := both hc hbb
    exact (r m).good.uniq hm hm' hs hsc hsb
  · intro b hb x hx c hc y hy
    obtain ⟨n,hb',hc'⟩ := both hb hc
    obtain ⟨i,hx',hi⟩ := move hb' hx
    obtain ⟨j,hy',hj⟩ := move hc' hy
    refine ⟨perm j * perm i, (aut B).mul_mem (belongs j) (belongs i), ?_, ?_⟩
    · change F j (F i x) = y
      rw [hx', ← hy', inv]
    · change (fun x => F j (F i x)) '' b = c
      rw [← image_image, hi, ← hj, twice (fun x _ => inv j x)]

theorem large (c : Cardinal.{0}) :
    ∃ (X : Type) (B : Set (Set X)), IsDesign B ∧ c < Cardinal.mk X := by
  let A := Set c.out
  obtain ⟨B,hB⟩ := realize A
  have hc : c < Cardinal.mk A := by
    dsimp [A]
    rw [Cardinal.mk_set, Cardinal.mk_out]
    exact Cardinal.cantor _
  have hi : Function.Injective (fun a : A => ((0, Tree.seed a) : Pt A)) := by
    intro x y he
    simpa using he
  exact ⟨Pt A,B,hB,hc.trans_le (Cardinal.mk_le_of_injective hi)⟩

end Build

namespace FiniteWitt
open Finset
variable {X : Type} [DecidableEq X]

-- Count incident pairs by erasing the distinguished point.
theorem edge_sum (U : Finset X) (k : ℕ) (P : Finset X → X → Prop) 
    : (∑ t ∈ U.powersetCard (k+1), Set.ncard {x | x ∈ t ∧ P (t.erase x) x}) = ∑ t ∈ U.powersetCard k, Set.ncard {x | x ∈ U \ t ∧ P t x} := by
  classical
  let A (t : Finset X) := t.filter (fun x => P (t.erase x) x)
  let B (s : Finset X) := (U \ s).filter (P s)
  have hA : ∀ t ∈ U.powersetCard (k+1), Set.ncard {x | x ∈ t ∧ P (t.erase x) x} = (A t).card := by
    intro t ht
    rw [show {x | x ∈ t ∧ P (t.erase x) x} = (A t : Set X) by ext; simp [A]]
    simp
  have hB : ∀ t ∈ U.powersetCard k, Set.ncard {x | x ∈ U \ t ∧ P t x} = (B t).card := by
    intro t ht
    rw [show {x | x ∈ U \ t ∧ P t x} = (B t : Set X) by ext; simp [B]]
    simp
  rw [sum_congr rfl hA, sum_congr rfl hB,
    ← card_sigma, ← card_sigma]
  apply card_bij (fun z _ => ⟨z.1.erase z.2, z.2⟩)
  · rintro ⟨t,x⟩ h
    obtain ⟨ht,hx⟩ := mem_sigma.mp h
    obtain ⟨ht1,ht2⟩ := mem_powersetCard.mp ht
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset x t).trans ht1,
      by rw [card_erase_of_mem hx, ht2, Nat.add_sub_cancel]⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht1 hx, notMem_erase _ _⟩,hp⟩⟩
  · rintro ⟨t,x⟩ ht ⟨s,y⟩ hs he
    have hx : x ∈ t := (mem_filter.mp (mem_sigma.mp ht).2).1
    have hy : y ∈ s := (mem_filter.mp (mem_sigma.mp hs).2).1
    have h1 : t.erase x = s.erase y := congrArg Sigma.fst he
    have h2 : x = y := congrArg (fun z : Σ _ : Finset X, X => z.2) he
    subst y
    rw [← insert_erase hx, h1, insert_erase hy]
  · rintro ⟨s,x⟩ hs
    obtain ⟨ht,hx⟩ := mem_sigma.mp hs
    obtain ⟨ht1,ht2⟩ := mem_powersetCard.mp ht
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    refine ⟨⟨insert x s,x⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hu ht1, by rw [card_insert_of_notMem hn, ht2]⟩,
      mem_filter.mpr ⟨mem_insert_self _ _, ?_⟩⟩, ?_⟩
    · simpa [erase_insert hn] using hp
    · simp [erase_insert hn]


theorem edges (U : Finset X) (k : ℕ) (P : Finset X → X → Prop) (a : ℕ)
    (ha : ∀ t ∈ U.powersetCard (k+1), Set.ncard {x | x ∈ t ∧ P (t.erase x) x} = a)
    : U.card.choose (k+1) * a = ∑ t ∈ U.powersetCard k, Set.ncard {x | x ∈ U \ t ∧ P t x} := by
  rw [← edge_sum U k P, sum_const_nat ha, card_powersetCard]

abbrev Symm (X : Type) := Equiv.Perm X
def Hom (G : Subgroup (Symm X)) (U : Finset X) (k : ℕ) :=
  ∀ s ∈ U.powersetCard k, ∀ t ∈ U.powersetCard k, ∃ g ∈ G, s.image g = t

variable {G : Subgroup (Symm X)} {U : Finset X} {k : ℕ}
def Mark (P : Finset X → X → Prop) (t : Finset X) :=
  {x | x ∈ t ∧ P (t.erase x) x}

theorem invariant (h : Hom G U (k+1)) (P : Finset X → X → Prop)
    (hp : ∀ g ∈ G, ∀ t x, P t x → P (t.image g) (g x)) :
    ∃ a, ∀ t ∈ U.powersetCard (k+1), (Mark P t).ncard = a := by
  classical
  by_cases hn : (U.powersetCard (k+1)).Nonempty
  · obtain ⟨s,hs⟩ := hn
    refine ⟨(Mark P s).ncard, ?_⟩
    intro t ht
    obtain ⟨g,hg,rfl⟩ := h s hs t ht
    have dir (f : Symm X) (hf : f ∈ G) (u : Finset X) : f '' Mark P u ⊆ Mark P (u.image f) := by
      rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨mem_image_of_mem f hx, by rw [← image_erase f.injective]; exact hp f hf _ _ hx'⟩
    have he : g '' Mark P s = Mark P (s.image g) := by
      refine Set.Subset.antisymm (dir g hg s) ?_
      intro y hy
      have hback := dir g.symm (G.inv_mem hg) (s.image g) ⟨y,hy,rfl⟩
      have he : (s.image g).image g.symm = s := by
        ext x
        simp
      rw [he] at hback
      exact ⟨_, hback, g.apply_symm_apply _⟩
    rw [← he, Set.ncard_image_of_injective _ g.injective]
  · exact ⟨0, fun t ht => (hn ⟨t,ht⟩).elim⟩

theorem down (h : Hom G U (k+1)) (m : ℕ) (hm : m ≤ U.card)
    (hdiv : ∀ a : ℕ, a ≤ k+1 → m-k ∣ m.choose (k+1) * a → a = 0 ∨ a = k+1) :
    Hom G U k := by
  classical
  let P (s t : Finset X) (_ : X) := ∃ g ∈ G, s.image g = t
  have pos (s) (hs : s ∈ U.powersetCard k) (hlt : k < U.card) :
      ∀ t ∈ U.powersetCard (k+1), ∀ x ∈ t, P s (t.erase x) x := by
    obtain ⟨a, ha⟩ := invariant h (P s) (by
      rintro g hg t x ⟨f,hf,rfl⟩
      exact ⟨g*f,G.mul_mem hg hf, by rw [image_image]; rfl⟩)
    obtain ⟨u,hu,hc⟩ := Finset.exists_subset_card_eq hm
    have hd : m-k ∣ m.choose (k+1) * a := by
      rw [← hc, edges u k (P s) a (fun t ht => ha t (mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp ht).1.trans hu, (mem_powersetCard.mp ht).2⟩))]
      apply Finset.dvd_sum
      intro t ht
      obtain ⟨ht1,ht2⟩ := mem_powersetCard.mp ht
      by_cases ht' : ∃ g ∈ G, s.image g = t
      · rw [show {x | x ∈ u \ t ∧ P s t x} = (↑(u \ t) : Set X) by ext; simp [P,ht'],
          Set.ncard_coe_finset, card_sdiff_of_subset ht1, ht2]
      · simp [P,ht']
    have extend (w : Finset X) (hw : w ∈ U.powersetCard k) : ∃ x, x ∈ U ∧ x ∉ w := by
      obtain ⟨hw1,hw2⟩ := mem_powersetCard.mp hw
      by_contra! hn
      have : U.card ≤ w.card := card_le_card (fun x hx => hn x hx)
      omega
    obtain ⟨z,hz,hn⟩ := extend s hs
    have hs' : insert z s ∈ U.powersetCard (k+1) := mem_powersetCard.mpr
      ⟨insert_subset hz (mem_powersetCard.mp hs).1, by rw [card_insert_of_notMem hn,
        (mem_powersetCard.mp hs).2]⟩
    have hz' : z ∈ Mark (P s) (insert z s) :=
      ⟨mem_insert_self _ _, by rw [erase_insert hn]; exact ⟨1,G.one_mem,by simp⟩⟩
    have sub (w : Finset X) : Mark (P s) w ⊆ (w : Set X) := fun _ hx => hx.1
    have hle := Set.ncard_le_ncard (sub (insert z s))
    rw [ha _ hs', Set.ncard_coe_finset, (mem_powersetCard.mp hs').2] at hle
    have hpos := Set.ncard_pos (s := Mark (P s) (insert z s))
      ((finite_toSet _).subset (sub _)) |>.mpr ⟨z,hz'⟩
    rw [ha _ hs'] at hpos
    have hac := (hdiv a hle hd).resolve_left (by omega)
    intro t ht x hx
    have he := Set.eq_of_subset_of_ncard_le (sub t)
      (by rw [ha _ ht, hac, Set.ncard_coe_finset,(mem_powersetCard.mp ht).2])
    exact (show x ∈ Mark (P s) t from he.symm ▸ (show x ∈ (t : Set X) from hx)).2
  intro s hs t ht
  by_cases he : k < U.card
  · obtain ⟨ht1,ht2⟩ := mem_powersetCard.mp ht
    have hn : ∃ x, x ∈ U ∧ x ∉ t := by
      by_contra! hf
      have : U.card ≤ t.card := card_le_card (fun x hx => hf x hx)
      omega
    obtain ⟨x,hx,hxt⟩ := hn
    have H := pos s hs he (insert x t) (mem_powersetCard.mpr
      ⟨insert_subset hx ht1,by rw [card_insert_of_notMem hxt,ht2]⟩) x (mem_insert_self _ _)
    rwa [erase_insert hxt] at H
  · have E (w) (hw : w ∈ U.powersetCard k) : w = U :=
      eq_of_subset_of_card_le (mem_powersetCard.mp hw).1 (by rw [(mem_powersetCard.mp hw).2]; omega)
    exact ⟨1,G.one_mem,by rw [E s hs,E t ht]; simp⟩


theorem descend5 (h : Hom G U 5) (h9 : 9 ≤ U.card) : Hom G U 4 :=
  down h 9 h9 (by norm_num [Nat.choose]; omega)

theorem descend4 (h : Hom G U 4) (h7 : 7 ≤ U.card) : Hom G U 3 :=
  down h 7 h7 (by norm_num [Nat.choose]; omega)

theorem descend3 (h : Hom G U 3) (h5 : 5 ≤ U.card) : Hom G U 2 :=
  down h 5 h5 (by norm_num [Nat.choose]; omega)

variable [Fintype X]

theorem four_flags (h : Hom G univ 4) (he : Even (Fintype.card X))
    (h7 : 7 ≤ Fintype.card X) {s : Finset X} (hs : s.card = 3) {x} (hx : x ∉ s)
    {t : Finset X} (ht : t.card = 3) {y} (hy : y ∉ t) :
    ∃ g ∈ G, s.image g = t ∧ g x = y := by
  classical
  let P (u : Finset X) (z : X) := ∃ g ∈ G, s.image g = u ∧ g x = z
  have act (g : Symm X) (hg : g ∈ G) (u z) (hz : P u z) : P (u.image g) (g z) := by
    obtain ⟨f,hf,rfl,rfl⟩ := hz
    exact ⟨g*f,G.mul_mem hg hf,by rw [image_image]; rfl,rfl⟩
  obtain ⟨a,ha⟩ := invariant (k := 3) h P act
  have h3 := descend4 h (by simpa using h7)
  let R (u : Finset X) := {z | z ∈ (univ : Finset X) \ u ∧ P u z}
  let b := (R s).ncard
  have move (u w : Finset X) (hu : u.card = 3) (hw : w.card = 3) :
      (R u).ncard ≤ (R w).ncard := by
    obtain ⟨g,hg,rfl⟩ := h3 u (mem_powersetCard_univ.mpr hu) w (mem_powersetCard_univ.mpr hw)
    rw [← Set.ncard_image_of_injective _ g.injective]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨z,⟨hz, hp⟩,rfl⟩
    exact ⟨mem_sdiff.mpr ⟨mem_univ _,fun hmem => (mem_sdiff.mp hz).2
      (by obtain ⟨v,hv,heq⟩ := mem_image.mp hmem; rwa [← g.injective heq])⟩,act g hg u z hp⟩
  have H := edges (univ : Finset X) 3 P a ha
  have hb (u : Finset X) (hu : u ∈ (univ : Finset X).powersetCard 3) :
      (R u).ncard = b :=
    le_antisymm (move _ _ (mem_powersetCard_univ.mp hu) hs)
      (move _ _ hs (mem_powersetCard_univ.mp hu))
  change _ = ∑ u ∈ (univ : Finset X).powersetCard 3, (R u).ncard at H
  rw [sum_const_nat hb,card_powersetCard,card_univ] at H
  have eq : (Fintype.card X - 3) * a = 4*b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show 3 ≤ Fintype.card X by omega))
    rw [← mul_assoc, ← Nat.choose_succ_right_eq, mul_right_comm, H]
    ring
  have mul4 : 4 ∣ a := by
    have odd : Odd (Fintype.card X - 3) := by
      obtain ⟨j,hj⟩ := he
      exact ⟨j-2, by omega⟩
    obtain ⟨u,hu⟩ := odd
    have h2 : 2 ∣ a := by
      rw [hu,add_mul,one_mul,mul_assoc] at eq
      omega
    obtain ⟨v,hv⟩ := h2
    rw [hu,hv] at eq
    have : 2 * (2*(u*v)+v) = 4*b := by rw [← eq]; ring
    omega
  have bound (u : Finset X) : Mark P u ⊆ (u : Set X) := fun _ hz => hz.1
  have full (u : Finset X) (hu : u.card = 3) (z : X) (hz : z ∉ u) :
      (Mark P (insert z u)).ncard = a :=
    ha _ (mem_powersetCard_univ.mpr (by rw [card_insert_of_notMem hz, hu]))
  have hpos : 0 < (Mark P (insert x s)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_insert_self _ _, by
      rw [erase_insert hx]; exact ⟨1,G.one_mem,by simp,rfl⟩⟩
  rw [full s hs x hx] at hpos
  have hall := Set.eq_of_subset_of_ncard_le (bound (insert y t))
    (by rw [Set.ncard_coe_finset,card_insert_of_notMem hy,ht,full t ht y hy]; omega)
  have hym : y ∈ Mark P (insert y t) := hall.symm ▸
    (show y ∈ (↑(insert y t) : Set X) from mem_insert_self _ _)
  have hp := hym.2
  rwa [erase_insert hy] at hp


theorem even_of_three (h : Hom G U 3) (h5 : 5 ≤ U.card)
    (pres : ∀ g ∈ G, ∀ x ∈ U, g x ∈ U) : 2 ∣ Nat.card G := by
  classical
  by_contra ho
  have h2 := descend3 h h5
  have h1 := down (k := 1) h2 3 (by omega) (by norm_num [Nat.choose]; omega)
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq (s := U) (n := 3) (by omega)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hc
  obtain ⟨d,hd,hd'⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b,c}) (t := U) (by omega)
  simp only [mem_insert,mem_singleton,not_or] at hd'
  simp only [insert_subset_iff,singleton_subset_iff] at hs
  obtain ⟨ha,hb,hc'⟩ := hs
  let R (x y : X) := ∃ g ∈ G, g a = x ∧ g b = y
  have act (g : Symm X) (hg : g ∈ G) {x y : X} (hr : R x y) : R (g x) (g y) := by
    obtain ⟨f,hf,rfl,rfl⟩ := hr
    exact ⟨g*f,G.mul_mem hg hf,rfl,rfl⟩
  have ne {x y} (hr : R x y) : x ≠ y := by
    obtain ⟨g,_,rfl,rfl⟩ := hr
    exact g.injective.ne ab
  have asym {x y} (hr : R x y) (hs : R y x) : False := by
    obtain ⟨g,hg,rfl,rfl⟩ := hr
    obtain ⟨f,hf,hfa,hfb⟩ := hs
    let p : G := ⟨g⁻¹*f,G.mul_mem (G.inv_mem hg) hf⟩
    have pa : (p.val : Symm X) a = b := by simp [p, hfa]
    have pb : (p.val : Symm X) b = a := by simp [p, hfb]
    have hpow (j : ℕ) : ((p^(2*j)).val : Symm X) a = a := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ,pow_add,pow_two,Subgroup.coe_mul,Subgroup.coe_mul,
          Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,pa,pb,ih]
    have hn : ¬ 2 ∣ orderOf p := fun hd => ho (hd.trans (orderOf_dvd_natCard p))
    have hh := hpow (orderOf p / 2)
    have heq : orderOf p = 1 + 2*(orderOf p / 2) := by omega
    have H := pow_orderOf_eq_one p
    rw [heq,pow_add,pow_one] at H
    have h' := congrArg (fun q : G => (q.val : Symm X) a) H
    change ((p.val * (p^(2*(orderOf p/2))).val) : Symm X) a = a at h'
    rw [Equiv.Perm.mul_apply,hh,pa] at h'
    exact ab h'.symm
  have pair {x y} (hx : x ∈ U) (hy : y ∈ U) (hn : x ≠ y) : R x y ∨ R y x := by
    have mem {v w} (hv : v ∈ U) (hw : w ∈ U) (hvw : v ≠ w) :
        ({v,w} : Finset X) ∈ U.powersetCard 2 := by
      exact mem_powersetCard.mpr ⟨insert_subset hv (singleton_subset_iff.mpr hw), by simp [hvw]⟩
    obtain ⟨f,hf,hf'⟩ := h2 _ (mem ha hb ab) _ (mem hx hy hn)
    rw [image_insert,image_singleton] at hf'
    have hpair : ({f a, f b} : Set X) = {x,y} := by
      simpa using congrArg (fun s : Finset X => (s : Set X)) hf'
    rcases Set.pair_eq_pair_iff.mp hpair with h | h
    · exact Or.inl ⟨f,hf,h⟩
    exact Or.inr ⟨f,hf,h⟩
  have rab : R a b := ⟨1,G.one_mem,rfl,rfl⟩
  obtain ⟨g,hg,he⟩ := h1 {a} (by simp [mem_powersetCard,ha]) {b} (by simp [mem_powersetCard,hb])
  have ga : g a = b := by simpa using he
  let V := U.filter (R a)
  have sub : V.image g ⊆ U.filter (R b) := by
    rintro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hr⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨pres g hg y hy,ga ▸ act g hg hr⟩
  have bv : b ∈ V := mem_filter.mpr ⟨hb,rab⟩
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (s := V.erase b) (t := V.image g) (by
    rw [card_erase_of_mem bv,card_image_of_injective _ g.injective]
    have := Finset.card_pos.mpr (show V.Nonempty from ⟨b,bv⟩)
    omega)
  obtain ⟨hz,rbz⟩ := mem_filter.mp (sub hz)
  have za : z ≠ a := by rintro rfl; exact asym rab rbz
  have rza := (pair hz ha za).resolve_right (fun h => hn
    (mem_erase.mpr ⟨(ne rbz).symm,mem_filter.mpr ⟨hz,h⟩⟩))
  have cycle {u v w} (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
      (uv : R u v) (uw : u ≠ w) (vw : v ≠ w) : R v w := by
    have mem {e f l} (h1 : e ∈ U) (h2 : f ∈ U) (h3 : l ∈ U)
        (ef : e ≠ f) (el : e ≠ l) (fl : f ≠ l) : ({e,f,l} : Finset X) ∈ U.powersetCard 3 :=
      mem_powersetCard.mpr ⟨insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3)),card_eq_three.mpr ⟨_,_,_,ef,el,fl,rfl⟩⟩
    obtain ⟨p,hp,heq⟩ := h _ (mem ha hb hz ab za.symm (ne rbz)) _ (mem hu hv hw (ne uv) uw vw)
    have out : ∃ q ∈ ({u,v,w} : Finset X), R v q := by
      rw [← heq]
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (show v ∈ ({a,b,z} : Finset X).image p by rw [heq]; simp)
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨_,mem_image_of_mem _ (by simp),act p hp rab⟩
      · exact ⟨_,mem_image_of_mem _ (by simp),act p hp rbz⟩
      · exact ⟨_,mem_image_of_mem _ (by simp),act p hp rza⟩
    obtain ⟨q,hq,hr⟩ := out
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact (asym uv hr).elim
    · exact (ne hr rfl).elim
    exact hr
  have rbc := cycle ha hb hc' rab ac bc
  have rbd := cycle ha hb hd rab (Ne.symm hd'.1) (Ne.symm hd'.2.1)
  exact asym rbd (cycle hc' hd hb (cycle hb hc' hd rbc (Ne.symm hd'.2.1) (Ne.symm hd'.2.2))
    bc.symm hd'.2.1)


def fixed (g : Symm X) : Finset X := univ.filter (fun x => g x = x)
theorem mem_fixed {g : Symm X} {x} : x ∈ fixed g ↔ g x = x := by simp [fixed]

theorem exists_involution (h : Hom G univ 4) (he : Even (Fintype.card X))
    (h7 : 7 ≤ Fintype.card X) (a : X) :
    ∃ g ∈ G, g ≠ 1 ∧ (∀ x, g (g x) = x) ∧ g a = a := by
  let H := G ⊓ MulAction.stabilizer (Symm X) a
  let U := (univ : Finset X).erase a
  have h3 : Hom H U 3 := by
    intro s hs t ht
    obtain ⟨ss,sc⟩ := mem_powersetCard.mp hs
    obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
    obtain ⟨g,hg,heq,fix⟩ := four_flags h he h7 sc (fun ha => notMem_erase _ _ (ss ha))
      tc (fun ha => notMem_erase _ _ (ts ha))
    exact ⟨g,⟨hg,fix⟩,heq⟩
  have even := even_of_three h3 (by
    rw [show U = univ.erase a from rfl,card_erase_of_mem (mem_univ _),card_univ]
    omega) (by
      intro g hg x hx
      have heq : g a = a := hg.2
      exact mem_erase.mpr ⟨fun eq => (mem_erase.mp hx).1 (g.injective (eq.trans heq.symm)),
        mem_univ _⟩)
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 even
  have hpow := pow_orderOf_eq_one g
  rw [hg,pow_two] at hpow
  refine ⟨g.val, g.property.1, ?_, fun x => congrArg (fun p : H => p.val x) hpow, g.property.2⟩
  intro h1
  have hg1 : g = 1 := Subtype.ext h1
  simp [hg1] at hg

variable {B : Set (Set X)}
def Block (B : Set (Set X)) (s : Finset X) := (s : Set X) ∈ B

theorem size (h : IsDesign B) {s} (hs : Block B s) : s.card = 6 := by
  have hc := h.2.1 _ hs
  rw [Set.encard_coe_eq_coe_finsetCard] at hc
  exact_mod_cast hc

theorem extend5 (h : IsDesign B) {s : Finset X} (hs : s.card = 5) :
    ∃! b, Block B b ∧ s ⊆ b := by
  classical
  obtain ⟨b,⟨hb,hsb⟩,hu⟩ := h.2.2.1 (s : Set X) (by rw [Set.encard_coe_eq_coe_finsetCard,hs]; rfl)
  let r := (Set.toFinite b).toFinset
  have hr : (r : Set X) = b := Set.Finite.coe_toFinset _
  refine ⟨r, ⟨show (r : Set X) ∈ B by rwa [hr], ?_⟩, ?_⟩
  · change (s : Set X) ⊆ (r : Set X)
    rwa [hr]
  · rintro c ⟨hc,hsc⟩
    exact coe_injective ((hu _ ⟨hc,hsc⟩).trans hr.symm)

theorem plus {s b : Finset X} (h : s ⊆ b) (he : b.card = s.card+1) :
    ∃ x, x ∉ s ∧ b = insert x s := by
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (show s.card < b.card by omega)
  exact ⟨x,hn,(eq_of_subset_of_card_le (insert_subset hx h)
    (by rw [he,card_insert_of_notMem hn])).symm⟩

theorem add5 (h : IsDesign B) {s : Finset X} (hs : s.card = 5) :
    ∃ x, x ∉ s ∧ Block B (insert x s) := by
  obtain ⟨b,⟨hb,hsub⟩,_⟩ := extend5 h hs
  obtain ⟨x,hn,rfl⟩ := plus hsub (by rw [size h hb,hs])
  exact ⟨x,hn,hb⟩

theorem unique5 (h : IsDesign B) {s : Finset X} (hs : s.card = 5) {b c}
    (hb : Block B b) (hc : Block B c) (hsb : s ⊆ b) (hsc : s ⊆ c) : b = c :=
  (extend5 h hs).unique ⟨hb,hsb⟩ ⟨hc,hsc⟩

theorem unique_add (h : IsDesign B) {s : Finset X} (hs : s.card = 5) {x y}
    (hb : Block B (insert x s)) (hc : Block B (insert y s)) : x = y := by
  have eq := unique5 h hs hb hc (subset_insert _ _) (subset_insert _ _)
  have hh := size h hb
  by_cases hx : x ∈ s
  · rw [insert_eq_of_mem hx,hs] at hh
    contradiction
  have hm : x ∈ insert y s := eq ▸ mem_insert_self _ _
  exact (mem_insert.mp hm).resolve_right hx

theorem image_block {b : Finset X} (hb : Block B b) {g : Symm X} (hg : g ∈ aut B) :
    Block B (b.image g) := by
  change (fun s => g '' s) '' B = B at hg
  unfold Block
  rw [coe_image]
  exact hg ▸ (show g '' (b : Set X) ∈ (fun s => g '' s) '' B from ⟨b,hb,rfl⟩)

theorem cover_fixed (h : IsDesign B) {s : Finset X} (hs : s.card = 5) {x}
    (hb : Block B (insert x s)) {g : Symm X} (hg : g ∈ aut B) (he : s.image g = s) :
    g x = x := by
  have hi := image_block hb hg
  rw [image_insert,he] at hi
  exact unique_add h hs hi hb

theorem five_hom (h : IsDesign B) : Hom (aut B) univ 5 := by
  intro s hs t ht
  obtain ⟨x,hx,hb⟩ := add5 h (mem_powersetCard_univ.mp hs)
  obtain ⟨y,hy,hc⟩ := add5 h (mem_powersetCard_univ.mp ht)
  obtain ⟨g,hg,hxy,he⟩ := h.2.2.2 _ hb x (mem_insert_self _ _) _ hc y (mem_insert_self _ _)
  have hh : (insert x s).image g = insert y t := coe_injective (by rw [coe_image,he])
  have he' := congrArg (fun z : Finset X => z.erase y) hh
  rw [erase_insert hy,← hxy,← image_erase g.injective,erase_insert hx] at he'
  exact ⟨g,hg,he'⟩


theorem even_free (f : X → X) (hf : ∀ x, f (f x) = x)
    (s : Finset X) (hs : ∀ x ∈ s, f x ∈ s) (hn : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x,hx⟩ := h
      have hy := hs x hx
      have hne := hn x hx
      let t := (s.erase x).erase (f x)
      have ht : t ⊂ s := ⟨(erase_subset _ _).trans (erase_subset _ _),
        fun h => notMem_erase _ _ ((erase_subset (f x) (s.erase x)) (h hx))⟩
      have he := ih t ht (by
        intro z hz
        simp only [t,mem_erase] at hz ⊢
        refine ⟨fun hh => hz.2.1 (by simpa only [hf] using congrArg f hh), ?_,hs z hz.2.2⟩
        exact fun hh => hz.1 ((hf _).symm.trans (congrArg f hh))) (fun z hz => hn z (ht.1 hz))
      have hw := card_erase_add_one (mem_erase.mpr ⟨hne,hy⟩ : f x ∈ s.erase x)
      have hw' := card_erase_add_one hx
      obtain ⟨j,hj⟩ := he
      unfold t at hj
      exact ⟨j+1,by omega⟩
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem fixed_even {g : Symm X} (hi : ∀ x, g (g x) = x) (he : Even (Fintype.card X)) :
    Even (fixed g).card := by
  have h := even_free g hi (univ \ fixed g) (by
    intro x hx
    simp only [mem_sdiff,mem_fixed,mem_univ,true_and] at hx ⊢
    exact fun he => hx (g.injective he)) (fun _ hx => fun h => (mem_sdiff.mp hx).2 (mem_fixed.mpr h))
  have eq := card_sdiff_add_card_eq_card (subset_univ (fixed g))
  rw [card_univ] at eq
  rw [Nat.even_iff] at h he ⊢
  omega


def Closed (B : Set (Set X)) (C : Finset X) :=
  ∀ s : Finset X, s.card = 5 → s ⊆ C → ∀ b, Block B b → s ⊆ b → b ⊆ C

theorem closed_block (h : IsDesign B) {b} (hb : Block B b) : Closed B b := by
  intro s hs hsb c hc hsc
  rw [unique5 h hs hc hb hsc hsb]

theorem imgfix (g : Symm X) {s : Finset X} (hs : s ⊆ fixed g) : s.image g = s := by
  have e : ∀ x ∈ s, g x = id x := fun _ hx => mem_fixed.mp (hs hx)
  exact (image_congr e).trans image_id

theorem closed_fixed (h : IsDesign B) {g : Symm X} (hg : g ∈ aut B) : Closed B (fixed g) := by
  intro s hs hsf b hb hsb
  obtain ⟨x,hx,rfl⟩ := plus hsb (by rw [size h hb,hs])
  exact insert_subset (mem_fixed.mpr (cover_fixed h hs hb hg (imgfix g hsf))) hsf

-- Five different four-subsets of a fixed five-set give five different mates.
theorem outside (h : IsDesign B) {C : Finset X} (cl : Closed B C) (h5 : 5 ≤ C.card)
    (hproper : C ≠ univ) : 6 ≤ (univ \ C).card := by
  classical
  obtain ⟨s,hsc,hs⟩ := Finset.exists_subset_card_eq h5
  have hex : ∃ x, x ∉ C := by
    by_contra! H
    exact hproper (eq_univ_of_forall H)
  obtain ⟨x,hx⟩ := hex
  let t (i : s) := insert x (s.erase i.val)
  have ht (i : s) : (t i).card = 5 := by
    have hxe : x ∉ s.erase i.val := fun hx' => hx (hsc (mem_erase.mp hx').2)
    rw [show t i = _ from rfl,card_insert_of_notMem hxe,card_erase_of_mem i.property,hs]
  choose f hn hb using fun i : s => add5 h (ht i)
  have sub (i : s) : f i ∈ (univ \ C).erase x := by
    have hne : f i ≠ x := fun he => hn i (he.symm ▸ mem_insert_self _ _)
    refine mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    intro hfi
    have hni : f i ∉ s.erase i.val := fun hm => hn i (mem_insert_of_mem hm)
    have card : (insert (f i) (s.erase i.val)).card = 5 := by
      rw [card_insert_of_notMem hni,card_erase_of_mem i.property,hs]
    exact hx (cl _ card (insert_subset hfi ((erase_subset _ _).trans hsc)) _ (hb i)
      (insert_subset (mem_insert_self _ _) ((subset_insert _ _).trans (subset_insert _ _)))
      (mem_insert_of_mem (mem_insert_self _ _)))
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have hh := hb j
    rw [← e] at hh
    let u := insert (f i) (insert x s)
    have hf : f i ∉ insert x s := by
      obtain ⟨hne,hm⟩ := mem_erase.mp (sub i)
      exact fun ht => (mem_insert.mp ht).elim hne (fun hs' => (mem_sdiff.mp hm).2 (hsc hs'))
    have hx' : x ∉ s := fun hz => hx (hsc hz)
    have hc : u.card = 7 := by
      rw [show u = insert (f i) (insert x s) from rfl,card_insert_of_notMem hf,
        card_insert_of_notMem hx',hs]
    have hu (l : s) : u.erase l.val = insert (f i) (t l) := by
      have hi : l.val ≠ f i := fun he => hf (he ▸ mem_insert_of_mem l.property)
      have hl : l.val ≠ x := fun he => hx' (he ▸ l.property)
      ext z
      simp only [u,t,mem_erase,mem_insert]
      grind
    have hiu : i.val ∈ u := mem_insert_of_mem (mem_insert_of_mem i.property)
    have hju : j.val ∈ u.erase i.val := mem_erase.mpr
      ⟨fun hji => ne (Subtype.ext hji.symm),mem_insert_of_mem (mem_insert_of_mem j.property)⟩
    have H := unique5 h (s := (u.erase i.val).erase j.val)
      (by rw [card_erase_of_mem hju,card_erase_of_mem hiu,hc])
      (show Block B (u.erase i.val) by rw [hu]; exact hb i)
      (show Block B (u.erase j.val) by rw [hu]; exact hh)
      (erase_subset _ _) (fun _ hz => mem_erase.mpr
        ⟨(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).2⟩)
    exact notMem_erase _ _ (H ▸ hju : j.val ∈ u.erase j.val)
  have card := card_le_card_of_injOn (s := (univ : Finset s)) f (fun i _ => sub i) inj.injOn
  rw [card_univ,Fintype.card_coe,hs,card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _,hx⟩)] at card
  omega

theorem lower (h : IsDesign B) : 12 ≤ Fintype.card X := by
  have hn := h.1
  rw [Set.encard_univ,ENat.card_eq_coe_fintype_card] at hn
  have h7 : 6 < Fintype.card X := by exact_mod_cast hn
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset X))
    (n := 5) (by rw [card_univ]; omega)
  obtain ⟨b,⟨hb,_⟩,_⟩ := extend5 h hs
  have hc := size h hb
  have ho := outside h (closed_block h hb) (by omega) (fun he => by rw [he,card_univ] at hc;omega)
  rw [card_sdiff_of_subset (subset_univ b),card_univ,hc] at ho
  omega


theorem separated (h : IsDesign B) {f g : Symm X} (hf : f ∈ aut B) (hg : g ∈ aut B)
    {s : Finset X} (hs : s.card = 4) (he : ∀ x ∉ s, f x = g x) : f = g := by
  have hl := lower h
  let w := g⁻¹ * f
  have sub : univ \ s ⊆ fixed w := by
    intro x hx
    rw [mem_fixed]
    exact (congrArg g.symm (he x (mem_sdiff.mp hx).2)).trans (g.symm_apply_apply x)
  have hle := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,hs] at hle
  have eq : fixed w = univ := by
    by_contra hn
    have hu := outside h (C := fixed w) (closed_fixed h ((aut B).mul_mem ((aut B).inv_mem hg) hf)) (by omega) hn
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at hu
    omega
  have hw : w = 1 := Equiv.ext fun x => mem_fixed.mp (show x ∈ fixed w by rw [eq]; simp)
  exact (inv_mul_eq_one.mp hw).symm

theorem paired (h : IsDesign B) {g : Symm X} (hg : g ∈ aut B) (hi : ∀ x, g (g x) = x)
    {s : Finset X} (hs : s.card = 4) (hp : s.image g = s) (hf : fixed g ⊆ s)
    {a} (ha : a ∈ fixed g) {x} (hx : x ∉ s) : Block B (insert (g x) (insert x s)) := by
  have hga := mem_fixed.mp ha
  have ha' := hf ha
  have hnx : g x ∉ s := by
    intro hm
    have hz := mem_image_of_mem g hm
    rw [hp,hi] at hz
    exact hx hz
  have hne : g x ≠ x := fun he => hx (hf (mem_fixed.mpr he))
  let t := insert (g x) (insert x (s.erase a))
  have hc : t.card = 5 := by
    have hnx' : g x ∉ insert x (s.erase a) := by simp [hne,hnx]
    have hx' : x ∉ s.erase a := by simp [hx]
    unfold t
    rw [card_insert_of_notMem hnx',card_insert_of_notMem hx',card_erase_of_mem ha',hs]
  have he : t.image g = t := by
    unfold t
    rw [image_insert,image_insert,hi,image_erase g.injective,hp,hga,insert_comm]
  obtain ⟨y,hy,hb⟩ := add5 h hc
  have hys := hf (mem_fixed.mpr (cover_fixed h hc hb hg he))
  have e : y = a := by
    by_contra hn
    exact hy (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hn,hys⟩)))
  subst y
  unfold t at hb
  rw [insert_comm a,insert_comm a,insert_erase ha'] at hb
  exact hb


theorem conj {g f : Symm X} (hi : ∀ x, g (g x) = x) :
    let w := f*g*f⁻¹
    (∀ x, w (w x) = x) ∧ fixed w = (fixed g).image f := by
  constructor
  · intro x
    simp [hi]
  · ext x
    simp only [mem_fixed,mem_image,Equiv.Perm.mul_apply]
    constructor
    · intro h
      exact ⟨f.symm x, f.injective (h.trans (f.apply_symm_apply x).symm), f.apply_symm_apply _⟩
    · rintro ⟨z,hz,rfl⟩
      simp [hz]

def Small (B : Set (Set X)) := ∀ g ∈ aut B, g ≠ 1 → (∀ x, g (g x) = x) → (fixed g).card ≤ 4

theorem align4 (h : IsDesign B) (he : Even (Fintype.card X))
    {s t : Finset X} (hs : s.card = 4) (ht : t.card = 4)
    {x y} (hx : x ∈ s) (hy : y ∈ t) : ∃ f ∈ aut B, s.image f = t ∧ f x = y := by
  have hl := lower h
  obtain ⟨g,hg,h1,h2⟩ := four_flags (descend5 (five_hom h) (by rw [card_univ]; omega))
    he (by omega) (s := s.erase x) (by rw [card_erase_of_mem hx,hs]) (notMem_erase _ _)
    (t := t.erase y) (by rw [card_erase_of_mem hy,ht]) (notMem_erase _ _)
  refine ⟨g,hg,?_,h2⟩
  rw [← insert_erase hx,image_insert,h1,h2,insert_erase hy]

theorem reflect (h : IsDesign B) (he : Even (Fintype.card X)) (sm : Small B)
    {s : Finset X} (hs : s.card = 4) :
    ∃ g ∈ aut B, (∀ x, g (g x) = x) ∧ fixed g = s := by
  have hl := lower h
  have hh := descend5 (five_hom h) (by rw [card_univ]; omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨g,hg,hn,hi,hga⟩ := exists_involution hh he (by omega) a
  have hfa : a ∈ fixed g := mem_fixed.mpr hga
  have bound := sm g hg hn hi
  have hp := Finset.card_pos.mpr (show (fixed g).Nonempty from ⟨a,hfa⟩)
  obtain ⟨m,hm⟩ := fixed_even hi he
  have hc : (fixed g).card = 4 := by
    by_contra hne
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card (s := fixed g) (t := univ)
      (by rw [card_univ]; omega)
    have hnx : g x ≠ x := fun e => hx (mem_fixed.mpr e)
    have hy : g x ∉ fixed g := fun e => hnx (g.injective (mem_fixed.mp e))
    let t := insert (g x) (insert x (fixed g))
    have ht : t.card = 4 := by
      unfold t
      rw [card_insert_of_notMem (by simp [hnx,hy]),card_insert_of_notMem hx]
      omega
    have hf : fixed g ⊆ t := (subset_insert _ _).trans (subset_insert _ _)
    have hgt : t.image g = t := by
      unfold t
      rw [image_insert,image_insert,imgfix g (fun _ hx => hx),hi,insert_comm]
    have hxt : x ∈ t := mem_insert_of_mem (mem_insert_self _ _)
    obtain ⟨f,hfg,hft,hfx⟩ := align4 h he ht ht (hf hfa) hxt
    let w := f*g*f⁻¹
    have hw : w ∈ aut B := (aut B).mul_mem ((aut B).mul_mem hfg hg) ((aut B).inv_mem hfg)
    obtain ⟨hw2,hfw⟩ := conj (f := f) hi
    have hxw : x ∈ fixed w := by rw [hfw,← hfx]; exact mem_image_of_mem _ hfa
    have hsub : fixed w ⊆ t := by
      rw [hfw]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact hft ▸ mem_image_of_mem f (hf hy)
    have hwt : t.image w = t := by
      have hfi : t.image f.symm = t := by
        conv => lhs; rw [← hft,image_image]
        simp
      change t.image (f ∘ (g ∘ f.symm)) = t
      rw [← image_image,← image_image,hfi,hgt,hft]
    have heq : w = g := by
      apply separated h hw hg ht
      intro z hz
      exact unique_add h (s := insert z t) (by rw [card_insert_of_notMem hz,ht])
        (paired h hw hw2 ht hwt hsub hxw hz) (paired h hg hi ht hgt hf hfa hz)
    exact hx (heq ▸ hxw)
  obtain ⟨f,hf,hfs,_⟩ := align4 h he hc hs hfa ha
  obtain ⟨hi',heq⟩ := conj (f := f) hi
  exact ⟨_,(aut B).mul_mem ((aut B).mul_mem hf hg) ((aut B).inv_mem hf),hi',heq.trans hfs⟩


-- The reflection at a four-set is forced on its complement.
structure Refl (B : Set (Set X)) (s : Finset X) (g : Symm X) : Prop where
  mem : g ∈ aut B
  inv : ∀ x, g (g x) = x
  fix : fixed g = s
  card : s.card = 4

variable {s t : Finset X} {f g : Symm X}

theorem Refl.eq (r : Refl B s f) {x} : f x = x ↔ x ∈ s := by rw [← mem_fixed,r.fix]
theorem Refl.flip (r : Refl B s f) (h : IsDesign B) {x} (hx : x ∉ s) :
    Block B (insert (f x) (insert x s)) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by rw [r.card];decide)
  exact paired h r.mem r.inv r.card (imgfix f r.fix.ge) r.fix.le (r.fix.ge ha) hx

theorem Refl.rigid (r : Refl B s f) (h : IsDesign B) (q : Refl B s g) : f = g := by
  ext x
  by_cases hx : x ∈ s
  · exact (r.eq.mpr hx).trans (q.eq.mpr hx).symm
  exact unique_add h (s := insert x s) (by rw [card_insert_of_notMem hx,r.card])
    (r.flip h hx) (q.flip h hx)

theorem Refl.comm (r : Refl B s f) (h : IsDesign B) (q : Refl B t g)
    (he : t.image f = t) (x : X) : f (g x) = g (f x) := by
  obtain ⟨hi,hf⟩ := conj (f := f) q.inv
  rw [q.fix,he] at hf
  have hw := q.rigid h (g := f*g*f⁻¹)
    ⟨(aut B).mul_mem ((aut B).mul_mem r.mem q.mem) ((aut B).inv_mem r.mem),hi,hf,q.card⟩
  have e := congrArg (fun z : Symm X => z (f x)) hw
  simpa using e.symm

theorem Refl.double (r : Refl B s f) (h : IsDesign B) (q : Refl B t g)
    (he : t.image f = t) (hne : s ≠ t) (sm : Small B) :
    (fixed (f*g)).card ≤ 4 := by
  apply sm _ ((aut B).mul_mem r.mem q.mem)
  · intro h1
    have fg : f = g := by
      ext x
      have hh := congrArg (fun z : Symm X => z (g x)) h1
      change f (g (g x)) = g x at hh
      rwa [q.inv] at hh
    exact hne (r.fix.symm.trans ((congrArg fixed fg).trans q.fix))
  intro x
  change f (g (f (g x))) = x
  rw [← r.comm h q he, r.inv, q.inv]

theorem reflExists (h : IsDesign B) (he : Even (Fintype.card X)) (sm : Small B)
    (hs : s.card = 4) : ∃ g, Refl B s g := by
  obtain ⟨g,hg,hi,hf⟩ := reflect h he sm hs
  exact ⟨g,hg,hi,hf,hs⟩

theorem Refl.mate (r : Refl B s f) (h : IsDesign B) {x y} (hx : x ∉ s)
    (hb : Block B (insert y (insert x s))) : f x = y :=
  unique_add h (s := insert x s) (by rw [card_insert_of_notMem hx,r.card]) (r.flip h hx) hb


-- For a fixed hexad, a second reflection colours the outside points
-- by the three possible partners of a. A colour occurs at most twice.
theorem twelve_small (h : IsDesign B) (he : Even (Fintype.card X)) (sm : Small B) :
    Fintype.card X = 12 := by
  classical
  have low := lower h
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset X)) (n := 4)
    (by rw [card_univ];omega)
  obtain ⟨f,r⟩ := reflExists h he sm hs
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (s := s) (t := univ)
    (by rw [card_univ];omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show s.card > 0 by omega)
  let v := f u
  have hv : v ∉ s := fun hh => hu (r.eq.mp (f.injective (r.eq.mpr hh)))
  have vu : v ≠ u := fun eq => hu (r.eq.mp eq)
  have fv : f v = u := r.inv u
  let C := insert v (insert u s)
  have hc : C.card = 6 := size h (r.flip h hu)
  let T (z w : X) : Finset X := {z,w,u,v}
  have tc {z w : X} (hne : z ≠ w) (zu : z ≠ u) (zv : z ≠ v) (wu : w ≠ u) (wv : w ≠ v) :
      (T z w).card = 4 := by
    simp [T,hne,zu,zv,wu,wv,Ne.symm vu]
  let S (b : X) := (univ \ C).filter fun x => Block B (insert (f x) (insert x (T b a)))
  have how (b) (hb : b ∈ s.erase a) : (S b).card ≤ 2 := by
    obtain ⟨ba,hbs⟩ := mem_erase.mp hb
    have bu : b ≠ u := by rintro rfl; contradiction
    have bv : b ≠ v := by rintro h1; exact hv (h1 ▸ hbs)
    have au : a ≠ u := by rintro rfl; contradiction
    have av : a ≠ v := by rintro h1; exact hv (h1 ▸ ha)
    obtain ⟨g,q⟩ := reflExists h he sm (tc ba bu bv au av)
    have eq : (T b a).image f = T b a := by
      simp only [T,image_insert,image_singleton,r.eq.mpr hbs,r.eq.mpr ha,fv]
      change ({b,a,v,u} : Finset X) = _
      ext z; simp only [mem_insert,mem_singleton]; tauto
    have ne : s ≠ T b a := fun e => hu (e.symm ▸ (show u ∈ T b a by simp [T]))
    have bound := r.double h q eq ne sm
    have sub : insert b (insert a (S b)) ⊆ fixed (f*g) := by
      refine insert_subset ?_ (insert_subset ?_ ?_)
      · rw [mem_fixed,Equiv.Perm.mul_apply,q.eq.mpr (by simp [T]),r.eq.mpr hbs]
      · rw [mem_fixed,Equiv.Perm.mul_apply,q.eq.mpr (by simp [T]),r.eq.mpr ha]
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      have hn := (mem_sdiff.mp h1).2
      have hxt : x ∉ T b a := by
        simp only [C,mem_insert] at hn
        simp only [T,mem_insert,mem_singleton]
        grind
      rw [mem_fixed,Equiv.Perm.mul_apply,q.mate h hxt h2,r.inv]
    have hn {z} (hz : z ∈ s) : z ∉ S b := fun he =>
      (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_insert_of_mem (mem_insert_of_mem hz))
    have card := (card_le_card sub).trans bound
    rw [card_insert_of_notMem (by simp [ba,hn hbs]),card_insert_of_notMem (hn ha)] at card
    omega
  have sub : univ \ C ⊆ (s.erase a).biUnion S := by
    intro x hx
    have hn := (mem_sdiff.mp hx).2
    simp only [C,mem_insert,not_or] at hn
    obtain ⟨xv,xu,xs⟩ := hn
    have xfx : f x ≠ x := fun e => xs (r.eq.mp e)
    have fxu : f x ≠ u := fun e => xv ((r.inv x).symm.trans (congrArg f e))
    have fxv : f x ≠ v := fun e => xu (f.injective e)
    obtain ⟨g,q⟩ := reflExists h he sm (tc xfx fxu fxv xu xv)
    have eq : (T (f x) x).image f = T (f x) x := by
      simp only [T,image_insert,image_singleton,r.inv,fv]
      change ({x,f x,v,u} : Finset X) = _
      ext z; simp only [mem_insert,mem_singleton]; tauto
    have hn' : a ∉ T (f x) x := by
      have hfxs : f x ∉ s := fun hfs => xfx (f.injective (r.eq.mpr hfs))
      simp only [T,mem_insert,mem_singleton]
      grind
    have hgs : g a ∈ s := r.eq.mp ((r.comm h q eq a).trans (congrArg g (r.eq.mpr ha)))
    refine mem_biUnion.mpr ⟨g a,mem_erase.mpr ⟨fun hga => hn' (q.eq.mp hga),hgs⟩,
      mem_filter.mpr ⟨hx,?_⟩⟩
    have H := q.flip h hn'
    rw [show insert (f x) (insert x (T (g a) a)) = insert (g a) (insert a (T (f x) x)) by
      ext z; simp only [T,mem_insert,mem_singleton]; tauto]
    exact H
  have bound := (card_le_card sub).trans (card_biUnion_le.trans
    (Finset.sum_le_sum how))
  rw [card_sdiff_of_subset (subset_univ _),card_univ,hc] at bound
  simp [card_erase_of_mem ha,hs] at bound
  omega


noncomputable def common (P : Subgroup (Symm X)) : Finset X := by
  classical
  exact univ.filter (fun x => ∀ g ∈ P, g x = x)

theorem mem_common {P : Subgroup (Symm X)} {x} :
    x ∈ common P ↔ ∀ g ∈ P, g x = x := by
  classical
  simp [common]

theorem common_closed (h : IsDesign B) {P : Subgroup (Symm X)} (hp : P ≤ aut B) :
    Closed B (common P) := by
  intro s hs hc b hb hsb x hx
  apply mem_common.mpr
  intro g hg
  exact mem_fixed.mp (closed_fixed h (hp hg) s hs
    (fun _ hy => mem_fixed.mpr (mem_common.mp (hc hy) g hg)) b hb hsb hx)

-- Descend to the first index-two step that adds a fixed point.
theorem orbit_pair {P : Subgroup (Symm X)} {n : ℕ} (hp : Nat.card P = 2^n)
    (hn : common P ≠ univ) :
    ∃ Q : Subgroup (Symm X), Q ≤ P ∧ common Q = common P ∧
      ∃ x y, x ∉ common Q ∧ y ∉ common Q ∧ x ≠ y ∧
        ∀ g ∈ Q, (g x = x ∧ g y = y) ∨ (g x = y ∧ g y = x) := by
  classical
  induction n generalizing P with
  | zero =>
    rw [pow_zero] at hp
    have := (Nat.card_eq_one_iff_unique.mp hp).1
    apply (hn _).elim
    apply Finset.eq_univ_of_forall
    intro x
    exact mem_common.mpr fun g hg => by
      have eg : g = 1 := congrArg Subtype.val (Subsingleton.elim (⟨g,hg⟩ : P) 1)
      rw [eg];rfl
  | succ n ih =>
    obtain ⟨R,hR⟩ := Sylow.exists_subgroup_card_pow_prime (G := P) 2 (n := n)
      (by rw [hp,pow_succ];exact dvd_mul_right _ _)
    have hi : R.index = 2 := by
      have eq := R.card_mul_index
      rw [hp,pow_succ,hR] at eq
      exact Nat.eq_of_mul_eq_mul_left (by positivity) eq
    let T := R.map P.subtype
    have sub : T ≤ P := by rintro _ ⟨a,_,rfl⟩; exact a.property
    have hT : Nat.card T = 2^n :=
      (Subgroup.card_map_of_injective P.subtype_injective).trans hR
    by_cases he : common T = common P
    · obtain ⟨Q,hle,heq,hw⟩ := ih hT (he ▸ hn)
      exact ⟨Q,hle.trans sub,heq.trans he,hw⟩
    have sub' : common P ⊆ common T :=
      fun _ hx => mem_common.mpr (fun g hg => mem_common.mp hx g (sub hg))
    have hex : ∃ x ∈ common T, x ∉ common P := by
      by_contra! hc
      exact he (Subset.antisymm (fun x hx => hc x hx) sub')
    obtain ⟨x,hx,hxp⟩ := hex
    have fix (a : P) (ha : a ∈ R) : a.val x = x :=
      mem_common.mp hx _ ⟨a,ha,rfl⟩
    obtain ⟨a,ha,ha'⟩ := (Subgroup.index_eq_two_iff_exists_notMem_and.mp hi)
    let y := a.val x
    have act (g : P) : (g.val x = x ∧ g.val y = y) ∨ (g.val x = y ∧ g.val y = x) := by
      by_cases hg : g ∈ R
      · left
        refine ⟨fix g hg,?_⟩
        have he : a⁻¹ * (g*a) ∈ R := (Subgroup.mul_mem_iff_of_index_two hi).mpr
          (by rw [Subgroup.inv_mem_iff,Subgroup.mul_mem_iff_of_index_two hi];simp [ha,hg])
        have eq := fix _ he
        change a.val.symm (g.val y) = x at eq
        exact a.val.symm.injective (eq.trans (a.val.symm_apply_apply x).symm)
      · right
        refine ⟨?_,fix (g*a) ((ha' g).resolve_right hg)⟩
        have he : a⁻¹*g ∈ R := (Subgroup.mul_mem_iff_of_index_two hi).mpr
          (by rw [Subgroup.inv_mem_iff];simp [ha,hg])
        exact a.val.symm.injective ((fix _ he).trans (a.val.symm_apply_apply x).symm)
    have ne : x ≠ y := by
      intro heq
      apply hxp
      refine mem_common.mpr fun g hg => ?_
      rcases act ⟨g,hg⟩ with hh|hh
      · exact hh.1
      exact hh.1.trans heq.symm
    have hy : y ∉ common P := fun h =>
      ne (a.val.injective (mem_common.mp h a a.property).symm)
    exact ⟨P,le_rfl,rfl,x,y,hxp,hy,ne,fun g hg => act ⟨g,hg⟩⟩

theorem fixed_obstruction (h : IsDesign B) {P : Subgroup (Symm X)}
    (hp : P ≤ aut B) (hp2 : IsPGroup 2 P) (hproper : common P ≠ univ)
    (hc : (common P).card = 6 ∨ (common P).card = 12) : False := by
  classical
  obtain ⟨n,hn⟩ := hp2.exists_card_eq
  obtain ⟨Q,hq,he,x,y,hx,hy,ne,act⟩ := orbit_pair hn hproper
  rw [← he] at hc
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (common Q).card by omega)
  let U := (common Q).erase a
  let W (t : Finset X) := insert x (insert y (insert a t))
  let D (s : Finset X) (z : X) := Block B (W (insert z s))
  have hU : U.card = 5 ∨ U.card = 11 := by
    unfold U
    rw [card_erase_of_mem ha]; omega
  have one (s : Finset X) (hs : s ∈ U.powersetCard 2) :
      Set.ncard {z | z ∈ U \ s ∧ D s z} = 1 := by
    obtain ⟨hsu,hsc⟩ := mem_powersetCard.mp hs
    have hns : a ∉ s := fun h => notMem_erase _ _ (hsu h)
    have sub : insert a s ⊆ common Q := insert_subset ha (hsu.trans (erase_subset _ _))
    have h1 : y ∉ insert a s := fun h => hy (sub h)
    have h2 : x ∉ insert y (insert a s) := fun h => hx (sub ((mem_insert.mp h).resolve_left ne))
    have size : (W s).card = 5 := by
      unfold W
      rw [card_insert_of_notMem h2,card_insert_of_notMem h1,card_insert_of_notMem hns,hsc]
    have dg (z) : D s z ↔ Block B (insert z (W s)) := by
      unfold D W
      rw [insert_comm z x,insert_comm z y,insert_comm z a]
    obtain ⟨z,hz,hb⟩ := add5 h size
    have hzQ : z ∈ common Q := by
      apply mem_common.mpr
      intro g hg
      apply cover_fixed h size hb (hp (hq hg))
      have hfix := imgfix g (s := insert a s)
        (fun _ hh => mem_fixed.mpr (mem_common.mp (sub hh) g hg))
      unfold W
      rw [image_insert,image_insert,hfix]
      rcases act g hg with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
      rw [insert_comm]
    simp only [W,mem_insert,not_or] at hz
    have heq : {w | w ∈ U \ s ∧ D s w} = ({z} : Set X) := by
      ext w
      constructor
      · intro hw
        exact unique_add h size ((dg w).mp hw.2) hb
      · rintro (rfl : w = z)
        exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz.2.2.1,hzQ⟩,hz.2.2.2⟩,(dg _).mpr hb⟩
    rw [heq];simp
  have hd : 3 ∣ U.card.choose 2 := by
    have eq := edge_sum U 2 D
    rw [sum_const_nat one,card_powersetCard,mul_one] at eq
    rw [← eq]
    apply Finset.dvd_sum
    intro t ht
    have h3 := (mem_powersetCard.mp ht).2
    by_cases ht' : Block B (W t)
    · have heq : {z | z ∈ t ∧ D (t.erase z) z} = (t : Set X) := by
        ext z
        exact ⟨fun h => h.1,fun hz => ⟨hz,by unfold D; rwa [insert_erase hz]⟩⟩
      rw [heq,Set.ncard_coe_finset,h3]
    · have heq : {z | z ∈ t ∧ D (t.erase z) z} = (∅ : Set X) := by
        ext z
        exact ⟨fun hz => (ht' (by have hh := hz.2;unfold D at hh;rwa [insert_erase hz.1] at hh)).elim,
          fun hz => False.elim hz⟩
      simp [heq]
  rcases hU with hU|hU <;> rw [hU] at hd <;> norm_num [Nat.choose] at hd


def admissible (B : Set (Set X)) (P : Subgroup (Symm X)) :=
  P ≤ aut B ∧ IsPGroup 2 P ∧ 5 ≤ (common P).card

theorem rigid_hom (h : IsDesign B) {P : Subgroup (Symm X)} (hp : admissible B P)
    (hm : ∀ Q, admissible B Q → (common P).card ≤ (common Q).card)
    {s t : Finset X} (hs : s.card = 5) (ht : t.card = 5)
    (hsf : s ⊆ common P) (htf : t ⊆ common P) :
    ∃ g ∈ aut B, s.image g = t ∧ (common P).image g = common P := by
  classical
  obtain ⟨f,hf,hst⟩ := five_hom h s (mem_powersetCard_univ.mpr hs)
    t (mem_powersetCard_univ.mpr ht)
  let H := aut B ⊓ fixingSubgroup (Symm X) (↑t : Set X)
  have ph : P ≤ H := fun g hg => ⟨hp.1 hg,(mem_fixingSubgroup_iff _).mpr
    (fun z hz => mem_common.mp (htf hz) g hg)⟩
  let R := P.map (MulAut.conj f).toMonoidHom
  have rh : R ≤ H := by
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨(aut B).mul_mem ((aut B).mul_mem hf (hp.1 hg)) ((aut B).inv_mem hf),
      (mem_fixingSubgroup_iff _).mpr ?_⟩
    intro z hz
    change z ∈ t at hz
    rw [← hst] at hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    change f (g (f.symm (f y))) = f y
    rw [f.symm_apply_apply,mem_common.mp (hsf hy) g hg]
  have pr : IsPGroup 2 R := hp.2.1.map _
  obtain ⟨T,hT⟩ := (hp.2.1.comap_subtype (K := H)).exists_le_sylow
  obtain ⟨V,hV⟩ := (pr.comap_subtype (K := H)).exists_le_sylow
  obtain ⟨z,hz⟩ := MulAction.exists_smul_eq H V T
  let Q := (T : Subgroup H).map H.subtype
  have qsub : Q ≤ H := by rintro _ ⟨a,_,rfl⟩;exact a.property
  have qfix : t ⊆ common Q := by
    intro x hx
    exact mem_common.mpr (fun g hg => (mem_fixingSubgroup_iff _).mp (qsub hg).2 x hx)
  have qadm : admissible B Q :=
    ⟨qsub.trans inf_le_left, T.isPGroup'.map _,ht ▸ card_le_card qfix⟩
  have cle : common Q ⊆ common P := by
    intro x hx
    exact mem_common.mpr (fun g hg => mem_common.mp hx g
      ⟨⟨g,ph hg⟩,hT (show (⟨g,ph hg⟩ : H) ∈ P.comap H.subtype from hg),rfl⟩)
  have heq := eq_of_subset_of_card_le cle (hm Q qadm)
  let w : Symm X := z.val * f
  have wt : s.image w = t := by
    change s.image (z.val ∘ f) = t
    rw [← image_image,hst]
    have hz' : (t : Set X).EqOn z.val id := fun x hx =>
      (mem_fixingSubgroup_iff _).mp z.property.2 x hx
    exact (image_congr hz').trans image_id
  refine ⟨w,(aut B).mul_mem z.property.1 hf,wt,?_⟩
  have sub : common P ⊆ (common P).image w := by
    intro x hx
    have hxq : x ∈ common Q := heq.symm ▸ hx
    refine mem_image.mpr ⟨w.symm x,mem_common.mpr ?_,w.apply_symm_apply x⟩
    intro g hg
    let j := f*g*f⁻¹
    have hj : j ∈ R := ⟨g,hg,rfl⟩
    let d : H := ⟨j,rh hj⟩
    have hd : d ∈ (V : Subgroup H) := hV (show d ∈ R.comap H.subtype from hj)
    have hd' : z*d*z⁻¹ ∈ (T : Subgroup H) := by
      rw [← hz]
      exact ⟨d,hd,rfl⟩
    have hw : w*g*w⁻¹ ∈ Q := by
      refine ⟨_,hd',?_⟩
      change z.val * (f*g*f⁻¹) * z.val⁻¹ = (z.val*f)*g*(z.val*f)⁻¹
      simp [mul_assoc]
    have hh := mem_common.mp hxq _ hw
    exact w.injective (hh.trans (w.apply_symm_apply x).symm)
  exact (eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ w.injective])).symm


theorem from_five {D : Set (Set X)} (hsize : 6 < Fintype.card X)
    (hs : ∀ b, Block D b → b.card = 6)
    (hc : ∀ s : Finset X, s.card = 5 → ∃! b, Block D b ∧ s ⊆ b)
    (ht : Hom (aut D) univ 5) : IsDesign D := by
  classical
  have back (b : Set X) : ((Set.toFinite b).toFinset : Set X) = b := Set.Finite.coe_toFinset _
  refine ⟨?_,?_,?_,?_⟩
  · rw [Set.encard_univ,ENat.card_eq_coe_fintype_card];exact_mod_cast hsize
  · intro b hb
    have h := hs (Set.toFinite b).toFinset (by unfold Block; rwa [back])
    rw [(Set.toFinite b).encard_eq_coe_toFinset_card,h];rfl
  · intro s he
    let t := (Set.toFinite s).toFinset
    rw [(Set.toFinite s).encard_eq_coe_toFinset_card] at he
    obtain ⟨b,⟨hb,hsub⟩,hu⟩ := hc t (by unfold t;exact_mod_cast he)
    have hsub' : (t : Set X) ⊆ (b : Set X) := hsub
    rw [show (t : Set X) = s from back s] at hsub'
    refine ⟨b,⟨hb,hsub'⟩,?_⟩
    rintro c ⟨hcb,hsc⟩
    have hcc := hu (Set.toFinite c).toFinset ⟨by unfold Block; rwa [back],by
      change (t : Set X) ⊆ ((Set.toFinite c).toFinset : Set X)
      rwa [back c,show (t : Set X) = s from back s]⟩
    exact (back c).symm.trans (congrArg (fun u : Finset X => (u : Set X)) hcc)
  · intro b hb x hx c hcc y hy
    let a := (Set.toFinite b).toFinset
    let d := (Set.toFinite c).toFinset
    have ha : Block D a := by unfold Block a; rwa [back]
    have hd : Block D d := by unfold Block d; rwa [back]
    have hxa : x ∈ a := by simpa [a] using hx
    have hyd : y ∈ d := by simpa [d] using hy
    have he : (a.erase x).card = 5 := by rw [card_erase_of_mem hxa,hs a ha]
    have he' : (d.erase y).card = 5 := by rw [card_erase_of_mem hyd,hs d hd]
    obtain ⟨g,hg,heq⟩ := ht _ (mem_powersetCard_univ.mpr he) _ (mem_powersetCard_univ.mpr he')
    have h1 := image_block ha hg
    have eq := (hc _ he').unique (y₁ := a.image g) (y₂ := d) ⟨h1,by
      rw [← heq];intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ (mem_erase.mp hw).2⟩ ⟨hd,erase_subset _ _⟩
    have mem : g x ∈ d := eq ▸ mem_image_of_mem _ hxa
    refine ⟨g,hg,?_,?_⟩
    · by_contra hne
      have hw : g x ∈ d.erase y := mem_erase.mpr ⟨hne,mem⟩
      rw [← heq] at hw
      obtain ⟨w,hw,hew⟩ := mem_image.mp hw
      exact (mem_erase.mp hw).1 (g.injective hew)
    · have hec := congrArg (fun w : Finset X => (w : Set X)) eq
      simpa [a,d] using hec

theorem restrict_common (h : IsDesign B) {P : Subgroup (Symm X)}
    (hp : admissible B P)
    (hm : ∀ Q, admissible B Q → (common P).card ≤ (common Q).card)
    (h6 : 6 < (common P).card) :
    ∃ D : Set (Set ↥(common P)), IsDesign D := by
  classical
  let C := common P
  let v : C → X := Subtype.val
  have vi : Function.Injective v := Subtype.val_injective
  let D : Set (Set ↥C) := {s | v '' s ∈ B}
  have iffB (s : Finset C) : Block D s ↔ Block B (s.image v) := by
    unfold Block
    rw [coe_image];rfl
  have sub (s : Finset C) : s.image v ⊆ C := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact w.property
  have mono {s t : Finset C} : s.image v ⊆ t.image v ↔ s ⊆ t := by
    constructor
    · intro hh z hz
      obtain ⟨w,hw,e⟩ := mem_image.mp (hh (mem_image_of_mem v hz))
      rwa [← vi e]
    · intro hh z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ (hh hw)
  refine ⟨D, from_five (by rw [Fintype.card_coe]; exact h6) ?_ ?_ ?_⟩
  · intro b hb
    simpa only [card_image_of_injective _ vi] using size h ((iffB b).mp hb)
  · intro s hs
    have hc : (s.image v).card = 5 := by rw [card_image_of_injective _ vi,hs]
    obtain ⟨b, ⟨hb,hsub⟩, hu⟩ := extend5 h hc
    have hbc := common_closed h hp.1 _ hc (sub s) b hb hsub
    let d : Finset C := univ.filter fun z => v z ∈ b
    have he : d.image v = b := by
      ext x
      constructor
      · intro hx
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hw).2
      · intro hx
        exact mem_image.mpr ⟨⟨x,hbc hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    refine ⟨d, ⟨(iffB _).mpr (he.symm ▸ hb),mono.mp (by rwa [he])⟩,?_⟩
    rintro u ⟨hub,hsu⟩
    have eq := (hu _ ⟨(iffB _).mp hub,mono.mpr hsu⟩).trans he.symm
    exact Subset.antisymm (mono.mp eq.subset) (mono.mp eq.symm.subset)
  · intro s hs t ht
    obtain ⟨g,hg,hst,hgC⟩ := rigid_hom h hp hm
      (by rw [card_image_of_injective _ vi,mem_powersetCard_univ.mp hs])
      (by rw [card_image_of_injective _ vi,mem_powersetCard_univ.mp ht]) (sub s) (sub t)
    have hmem (z : X) : g z ∈ C ↔ z ∈ C := by
      constructor
      · intro hz
        obtain ⟨w,hw,heq⟩ := mem_image.mp (show g z ∈ C.image g from hgC.symm ▸ hz)
        exact g.injective heq ▸ hw
      · intro hz
        have eq : C.image g = C := hgC
        exact eq ▸ mem_image_of_mem g hz
    let p : Equiv.Perm C := g.subtypePerm hmem
    have act (b : Set C) (hb : b ∈ D) : p '' b ∈ D := by
      change (fun s => g '' s) '' B = B at hg
      change v '' (p '' b) ∈ B
      have eq : v '' (p '' b) = g '' (v '' b) := by rw [Set.image_image,Set.image_image];rfl
      rw [eq]
      exact hg ▸ (show g '' (v '' b) ∈ (fun s => g '' s) '' B from ⟨v '' b,hb,rfl⟩)
    refine ⟨p, ?_, ?_⟩
    · change (fun b => p '' b) '' D = D
      apply Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _)
      · rintro _ ⟨b,hb,rfl⟩
        exact act b hb
      exact ((Set.image_injective.mpr p.injective).injOn.encard_image).ge
    · have eq : (s.image p).image v = t.image v := by
        rw [image_image]
        rw [image_image] at hst
        exact hst
      exact Subset.antisymm (mono.mp eq.subset) (mono.mp eq.symm.subset)


theorem no_large (par : ∀ (Y : Type) [Fintype Y] (D : Set (Set Y)), IsDesign D →
    Even (Fintype.card Y)) (h : IsDesign B) : Small B := by
  classical
  suffices H : ∀ n : ℕ, ∀ (Y : Type) [DecidableEq Y] [Fintype Y] (D : Set (Set Y)),
      Fintype.card Y = n → IsDesign D → Small D from H _ X B rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ _ D hY hd g hg hn hi
    by_contra! hfix
    let R := Subgroup.zpowers g
    have he : common R = fixed g := by
      ext x
      rw [mem_common,mem_fixed]
      exact ⟨fun H => H g (Subgroup.mem_zpowers g),fun H f hf =>
        (show f ∈ MulAction.stabilizer (Symm Y) x from
          (Subgroup.zpowers_le.mpr (show g ∈ MulAction.stabilizer (Symm Y) x from H)) hf)⟩
    have had : admissible D R := by
      refine ⟨Subgroup.zpowers_le.mpr hg, IsPGroup.iff_card.mpr ⟨1,?_⟩, by rw [he];omega⟩
      unfold R
      rw [Nat.card_zpowers,pow_one]
      exact orderOf_eq_prime (by rw [pow_two]; exact Equiv.ext hi) hn
    let L := (univ : Finset (Subgroup (Symm Y))).filter (admissible D)
    obtain ⟨P,hp,hm⟩ := Finset.exists_min_image L (fun T => (common T).card)
      ⟨R,mem_filter.mpr ⟨mem_univ _,had⟩⟩
    have adm := (mem_filter.mp hp).2
    have minimal (Q) (hq : admissible D Q) : (common P).card ≤ (common Q).card :=
      hm Q (mem_filter.mpr ⟨mem_univ _,hq⟩)
    have less : (common P).card < Fintype.card Y := by
      apply lt_of_le_of_lt (minimal R had)
      rw [he,← card_univ]
      apply Finset.card_lt_card
      refine ⟨subset_univ _,fun hsub => hn (Equiv.ext (fun x => ?_))⟩
      exact mem_fixed.mp (hsub (mem_univ x))
    have proper : common P ≠ univ := fun eq => by rw [eq,card_univ] at less;omega
    apply fixed_obstruction hd adm.1 adm.2.1 proper
    obtain ⟨s,hs,hs5⟩ := Finset.exists_subset_card_eq adm.2.2
    obtain ⟨b,⟨hb,hb'⟩,_⟩ := extend5 hd hs5
    have le := card_le_card (common_closed hd adm.1 s hs5 hs b hb hb')
    rw [size hd hb] at le
    rcases le.eq_or_lt with h6|h6
    · exact Or.inl h6.symm
    right
    obtain ⟨E,hE⟩ := restrict_common hd adm minimal h6
    have sm := ih _ (less.trans_eq hY) ↥(common P) E (Fintype.card_coe _) hE
    exact (Fintype.card_coe _).symm.trans (twelve_small hE (par _ E hE) sm)

end FiniteWitt

namespace Hexads

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/reductions/mo-263889.R1.lean#L19-L24 (via LTS Wiki)
def H1 : Prop :=
  ∀ (X : Type) (B : Set (Set X)), Finite X →
    6 < (Set.univ : Set X).encard →
    (∀ b ∈ B, b.encard = 6) →
    (∀ s : Set X, s.encard = 5 → ∃! b, b ∈ B ∧ s ⊆ b) →
    Even (Nat.card X)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/reductions/mo-263889.R1.lean#L34-L38 (via LTS Wiki)
def H3 : Prop :=
  let hexad : Set (Fin 12) := {0, 1, 2, 3, 4, 8}
  let B : Set (Set (Fin 12)) := {b | ∃ σ : ↥mathieu12,
    (σ : Equiv.Perm (Fin 12)) '' hexad = b}
  IsDesign B ∧ aut B = mathieu12

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/reductions/mo-263889.R1.lean#L45-L92 (via LTS Wiki)
theorem parity_obstruction : H1 := by
  classical
  intro X B hfin hsize hblocks huniq
  let : Finite X := hfin
  obtain ⟨q, _, hq⟩ := Set.exists_subset_encard_eq
    (s := (Set.univ : Set X)) (k := 4) (le_trans (by norm_num) hsize.le)
  have hqN : q.ncard = 4 := by
    simpa [Set.ncard_def] using congrArg ENat.toNat hq
  let T : Set (Set X) := {b | b ∈ B ∧ q ⊆ b}
  let r : T → Set X := fun b => b.val \ q
  have hins {x : X} (hx : x ∉ q) : (insert x q).encard = 5 := by
    rw [Set.encard_insert_of_notMem hx, hq]
    norm_num
  have hcover : (⋃ b : T, r b) = (Set.univ : Set X) \ q := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      exact ⟨Set.mem_univ _, hb.2⟩
    · intro hx
      obtain ⟨b, hb, _⟩ := huniq (insert x q) (hins hx.2)
      let t : T := ⟨b, hb.1, (Set.subset_insert x q).trans hb.2⟩
      exact Set.mem_iUnion.mpr ⟨t, hb.2 (Set.mem_insert x q), hx.2⟩
  have hdisj : Pairwise (fun b c : T => Disjoint (r b) (r c)) := by
    intro b c hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨d, _, hd⟩ := huniq (insert x q) (hins hx.2)
    have hb : b.val = d := hd b.val ⟨b.property.1,
      Set.insert_subset_iff.mpr ⟨hx.1, b.property.2⟩⟩
    have hc : c.val = d := hd c.val ⟨c.property.1,
      Set.insert_subset_iff.mpr ⟨hy.1, c.property.2⟩⟩
    exact hne (Subtype.ext (hb.trans hc.symm))
  have hpairs (b : T) : (r b).ncard = 2 := by
    have hb : b.val.ncard = 6 := by
      simpa [Set.ncard_def] using congrArg ENat.toNat (hblocks b.val b.property.1)
    have h := Set.ncard_sdiff_add_ncard_of_subset b.property.2 (Set.toFinite b.val)
    change (r b).ncard + q.ncard = b.val.ncard at h
    omega
  let := Fintype.ofFinite T
  have hrest : ((Set.univ : Set X) \ q).ncard = Fintype.card T * 2 := by
    rw [← hcover, Set.ncard_iUnion_of_finite (fun b => Set.toFinite (r b)) hdisj,
      finsum_eq_sum_of_fintype]
    simp [hpairs]
  have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ q)
    (Set.toFinite (Set.univ : Set X))
  rw [Set.ncard_univ, hrest, hqN] at h
  exact ⟨Fintype.card T + 2, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/reductions/mo-263889.R1.lean#L94-L107 (via LTS Wiki)
theorem evaluation_surjective {X : Type} {B : Set (Set X)}
    (hB : IsDesign B) (x : X) :
    Function.Surjective (fun σ : ↥(aut B) => (σ : Equiv.Perm X) x) := by
  have hpoint (y : X) : ∃ b ∈ B, y ∈ b := by
    obtain ⟨s, hys, _, hs⟩ := Set.exists_superset_subset_encard_eq
      (s := ({y} : Set X)) (t := Set.univ) (k := 5) (Set.subset_univ _)
      (by simp) (le_trans (by norm_num) hB.1.le)
    obtain ⟨b, hb, _⟩ := hB.2.2.1 s hs
    exact ⟨b, hb.1, hb.2 (hys (Set.mem_singleton y))⟩
  intro y
  obtain ⟨b, hb, hx⟩ := hpoint x
  obtain ⟨c, hc, hy⟩ := hpoint y
  obtain ⟨σ, hσ, hxy, _⟩ := hB.2.2.2 b hb x hx c hc y hy
  exact ⟨⟨σ, hσ⟩, hxy⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/reductions/mo-263889.R1.lean#L109-L118 (via LTS Wiki)
theorem points_nonempty {X : Type} {B : Set (Set X)} (hB : IsDesign B) :
    Nonempty X := by
  by_contra h
  let : IsEmpty X := not_nonempty_iff.mp h
  have he : (Set.univ : Set X) = ∅ := by
    ext x
    exact isEmptyElim x
  have hs := hB.1
  rw [he, Set.encard_empty] at hs
  exact (not_lt_of_ge (zero_le : (0 : ℕ∞) ≤ 6)) hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/reductions/mo-263889.R1.lean#L120-L123 (via LTS Wiki)
theorem point_card_le {X : Type} {B : Set (Set X)} (hB : IsDesign B) :
    Cardinal.mk X ≤ Cardinal.mk ↥(aut B) := by
  obtain ⟨x⟩ := points_nonempty hB
  exact Cardinal.mk_le_of_surjective (evaluation_surjective hB x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/reductions/mo-263889.R1.lean#L125-L155 (via LTS Wiki)
theorem relabel_aut {X Y : Type} {B : Set (Set X)} {C : Set (Set Y)}
    (e : X ≃ Y) (he : (fun b : Set X => e '' b) '' B = C) :
    Nonempty (↥(aut B) ≃* ↥(aut C)) := by
  let f : Set X → Set Y := fun b => e '' b
  have hf : Function.Injective f := Set.image_injective.mpr e.injective
  have he' : f '' B = C := he
  have hstab (σ : Equiv.Perm X) : σ ∈ aut B ↔ e.permCongrHom σ ∈ aut C := by
    have hcomm : (fun b : Set X => (e.permCongrHom σ) '' f b) =
        (fun b : Set X => f (σ '' b)) := by
      funext b
      change (e.permCongrHom σ) '' (e '' b) = e '' (σ '' b)
      rw [Set.image_image, Set.image_image]
      congr 1
      funext x
      simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
    have himage : (fun b : Set Y => (e.permCongrHom σ) '' b) '' (f '' B) =
        f '' ((fun b : Set X => σ '' b) '' B) := by
      rw [Set.image_image, Set.image_image, hcomm]
    change ((fun b : Set X => σ '' b) '' B = B) ↔
      ((fun b : Set Y => (e.permCongrHom σ) '' b) '' C = C)
    rw [← he', himage]
    exact ⟨congrArg (Set.image f), fun h => (Set.image_injective.mpr hf) h⟩
  have hm : (aut B).map (e.permCongrHom : Equiv.Perm X →* Equiv.Perm Y) = aut C := by
    ext τ
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (hstab σ).mp hσ
    · intro hτ
      obtain ⟨σ, rfl⟩ := e.permCongrHom.surjective τ
      exact ⟨σ, (hstab σ).mpr hτ, rfl⟩
  exact ⟨(e.permCongrHom.subgroupMap (aut B)).trans (MulEquiv.subgroupCongr hm)⟩

theorem no_large_fixed {X : Type} [DecidableEq X] [Fintype X]
    {B : Set (Set X)} (h : IsDesign B) : FiniteWitt.Small B := by
  apply FiniteWitt.no_large _ h
  intro Y _ D hD
  rw [← Nat.card_eq_fintype_card]
  exact parity_obstruction Y D inferInstance hD.1 hD.2.1 hD.2.2.1

-- Fix five points and distinguish one point outside their block.
-- Every four of the five determine a perfect matching of the six
-- outside points. Their partners of the distinguished point label the
-- remaining five. The following tables classify these matchings.
namespace Label
open Finset FiniteWitt
abbrev M := Fin 12
abbrev I := Fin 5
abbrev J := Fin 132
variable {X : Type} [DecidableEq X] [Fintype X] {B : Set (Set X)}
def patData : Array (I) := #[
  0,3,4,1,2,2,1,0,4,3,3,4,
  2,0,1,4,2,1,3,0,1,0,3,2,
  4]
def pat (i j : I) : I := patData[5*i.val+j.val]?.getD 0
def reordData : Array (I) := #[
  0,1,3,2,4,0,1,4,2,3,0,1,
  2,3,4,0,1,4,3,2,0,1,2,4,
  3,0,1,3,4,2]
def reord (l : Fin 6) (i : I) : I := reordData[5*l.val+i.val]?.getD 0
def optsData : Array (I) := #[
  0,2,1,4,3,0,3,4,1,2,0,4,
  3,2,1,2,1,0,4,3,3,1,4,0,
  2,4,1,3,2,0,1,0,2,4,3,3,
  4,2,0,1,4,3,2,1,0,1,0,4,
  3,2,2,4,0,3,1,4,2,1,3,0,
  1,0,3,2,4,2,3,0,1,4,3,2,
  1,0,4]
def opts (i : I) (d : Fin 3) (j : I) : I := optsData[15*i.val+5*d.val+j.val]?.getD 0

def GoodRow (i : I) (f : I → I) := ∀ j, (f j = j ↔ j = i) ∧ f (f j) = j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem rowCheck : ∀ (i a b c d e : I),
    let f : I → I := ![a,b,c,d,e]
    (∀ j, (f j = j ↔ j = i) ∧ f (f j) = j) →
    ∃ k : Fin 3, ∀ j, f j = opts i k j := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem normCheck : ∀ (a b c d e : Fin 3),
    let ds : I → Fin 3 := ![a,b,c,d,e]
    let r := fun i => opts i (ds i)
    (∀ i j k : I, r i j = r k j → i = k) →
    ∃ l : Fin 6, ∀ i j : I, r (reord l i) (reord l j) = reord l (pat i j) := by
  decide +kernel

theorem reorder_onto : ∀ l : Fin 6, ∀ i : I, ∃ j : I, reord l j = i := by
  decide +kernel

theorem vector_eq {Y : Type} (f : I → Y) :
    (![f 0,f 1,f 2,f 3,f 4] : I → Y) = f := by
  funext i
  fin_cases i <;> rfl

theorem normalize (r : I → I → I) (hr : ∀ i, GoodRow i (r i))
    (hi : ∀ i j k, r i j = r k j → i = k) :
    ∃ π : I → I, Function.Surjective π ∧ ∀ i j, r (π i) (π j) = π (pat i j) := by
  have hrow (i : I) : ∃ k : Fin 3, ∀ j, r i j = opts i k j := by
    have hh := rowCheck i (r i 0) (r i 1) (r i 2) (r i 3) (r i 4)
    rw [vector_eq (r i)] at hh
    exact hh (hr i)
  choose ds hd using hrow
  have hh := normCheck (ds 0) (ds 1) (ds 2) (ds 3) (ds 4)
  rw [vector_eq ds] at hh
  simp only [← hd] at hh
  obtain ⟨l,hl⟩ := hh hi
  exact ⟨reord l, reorder_onto l, hl⟩

def anchor (a : I → X) := univ.image a
def core (a : I → X) (i : I) := (anchor a).erase (a i)

theorem anchor_mem (a : I → X) (i : I) : a i ∈ anchor a :=
  mem_image_of_mem a (mem_univ i)

theorem acard {a : I → X} (ha : Function.Injective a) : (anchor a).card = 5 := by
  rw [anchor,card_image_of_injective _ ha,card_univ,Fintype.card_fin]

theorem ccard {a : I → X} (ha : Function.Injective a) (i : I) : (core a i).card = 4 := by
  rw [core,card_erase_of_mem (anchor_mem a i),acard ha]

theorem core_sub (a : I → X) (i : I) : core a i ⊆ anchor a := erase_subset _ _

theorem make_pairs (h : IsDesign B) (a : I → X) (ha : Function.Injective a) (p : X)
    (hb : Block B (insert p (anchor a))) :
    ∃ m : I → X → X, ∀ i x, x ∉ insert p (anchor a) →
      m i x ∉ insert p (anchor a) ∧ m i x ≠ x ∧
      Block B (insert (m i x) (insert x (core a i))) ∧ m i (m i x) = x ∧
      ∀ j, m i x = m j x → i = j := by
  let C := insert p (anchor a)
  have sub (i : I) : core a i ⊆ C := (core_sub a i).trans (subset_insert _ _)
  have c5 (i : I) (x : X) (hx : x ∉ C) : (insert x (core a i)).card = 5 := by
    rw [card_insert_of_notMem (fun hx' => hx (sub i hx')),ccard ha]
  have get (i : I) (x : X) : ∃ y : X, x ∉ C →
      y ∉ C ∧ y ≠ x ∧ Block B (insert y (insert x (core a i))) := by
    by_cases hx : x ∈ C
    · exact ⟨x,fun hn => (hn hx).elim⟩
    obtain ⟨y,hy,hyb⟩ := add5 h (c5 i x hx)
    refine ⟨y, fun _ => ⟨?_,fun he => hy (mem_insert.mpr (.inl he)),hyb⟩⟩
    intro hyC
    have hy' : y ∉ core a i := fun hy' => hy (mem_insert_of_mem hy')
    have h5 : (insert y (core a i)).card = 5 := by rw [card_insert_of_notMem hy',ccard ha]
    have he := unique5 h h5 hyb hb
      (insert_subset (mem_insert_self _ _) ((subset_insert x _).trans (subset_insert _ _)))
      (insert_subset hyC (sub i))
    apply hx
    change x ∈ insert p (anchor a)
    rw [← he]
    exact mem_insert_of_mem (mem_insert_self _ _)
  choose m hm using get
  refine ⟨m, ?_⟩
  intro i x hx
  obtain ⟨hy,hyx,hyb⟩ := hm i x hx
  refine ⟨hy,hyx,hyb,?_,?_⟩
  · apply unique_add h (c5 i _ hy) (hm i _ hy).2.2
    rw [insert_comm]
    exact hyb
  · intro j he
    by_contra hij
    have hjb := (hm j x hx).2.2
    rw [← he] at hjb
    let t := (core a i).erase (a j)
    have hji : a j ∈ core a i := mem_erase.mpr ⟨fun he => hij (ha he.symm),anchor_mem a j⟩
    have hti : t ⊆ core a i := erase_subset _ _
    have htj : t ⊆ core a j := by
      intro z hz
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1,core_sub a i (hti hz)⟩
    have htc : t ⊆ C := hti.trans (sub i)
    have h5 : (insert (m i x) (insert x t)).card = 5 := by
      have hy' : m i x ∉ insert x t := fun hz =>
        (mem_insert.mp hz).elim hyx (fun hz => hy (htc hz))
      rw [card_insert_of_notMem hy',card_insert_of_notMem (fun hz => hx (htc hz)),
        show t.card = 3 by rw [show t = (core a i).erase (a j) from rfl,card_erase_of_mem hji,ccard ha]]
    have ss (k : I) (ht : t ⊆ core a k) : insert (m i x) (insert x t) ⊆
        insert (m i x) (insert x (core a k)) :=
      insert_subset (mem_insert_self _ _) ((insert_subset (mem_insert_self _ _)
        (ht.trans (subset_insert _ _))).trans (subset_insert _ _))
    have eq := unique5 h h5 hyb hjb (ss _ hti) (ss _ htj)
    have hmem : a j ∈ insert (m i x) (insert x (core a j)) := by
      rw [← eq]
      exact mem_insert_of_mem (mem_insert_of_mem hji)
    have hjC : a j ∈ C := sub i hji
    rcases mem_insert.mp hmem with hx' | hx'
    · exact hy (hx' ▸ hjC)
    rcases mem_insert.mp hx' with hh | hh
    · exact hx (hh ▸ hjC)
    exact notMem_erase _ _ hh


theorem pairing_data (h : IsDesign B) (hn : Fintype.card X = 12)
    (a : I → X) (ha : Function.Injective a) (p : X)
    (hb : Block B (insert p (anchor a))) :
    ∃ (x : X) (q : I → X) (r : I → I → I),
      (∀ y : X, y ∈ insert p (anchor a) ∨ y = x ∨ ∃ i, q i = y) ∧
      (∀ i, Block B (insert (q i) (insert x (core a i)))) ∧
      (∀ i j, i ≠ j → Block B (insert (q (r i j)) (insert (q j) (core a i)))) ∧
      (∀ i, GoodRow i (r i)) ∧ (∀ i j k, r i j = r k j → i = k) := by
  let C := insert p (anchor a)
  have hc : C.card = 6 := size h hb
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show C.card < (univ : Finset X).card by rw [hc,card_univ,hn];decide)
  obtain ⟨m,hm⟩ := make_pairs h a ha p hb
  let q (i : I) := m i x
  have hq (i : I) : q i ∉ C := (hm i x hx).1
  have hqx (i : I) : q i ≠ x := (hm i x hx).2.1
  have hqi : Function.Injective q := fun i j he => (hm i x hx).2.2.2.2 j he
  have hsub : insert x (anchor q) ⊆ univ \ C := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hy with rfl | hh
    · exact hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact hq i
  have hnx : x ∉ anchor q := by
    intro he
    obtain ⟨i,_,eq⟩ := mem_image.mp he
    exact hqx i eq
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_insert_of_notMem hnx,acard hqi,card_sdiff_of_subset (subset_univ _),
      card_univ,hn,hc])
  have cov (y : X) (hy : y ∉ C) : y = x ∨ ∃ i, q i = y := by
    have hm' : y ∈ univ \ C := mem_sdiff.mpr ⟨mem_univ _,hy⟩
    rw [← heq,mem_insert] at hm'
    exact hm'.imp_right fun hmem => by
      obtain ⟨i,_,e⟩ := mem_image.mp hmem
      exact ⟨i,e⟩
  have get (i j : I) : ∃ k, (i = j → k = j) ∧
      (i ≠ j → q k = m i (q j)) := by
    by_cases hij : i = j
    · exact ⟨j,fun _ => rfl,fun hn => (hn hij).elim⟩
    rcases cov (m i (q j)) (hm i _ (hq j)).1 with he | ⟨k,hk⟩
    · have hi := (hm i _ (hq j)).2.2.2.1
      rw [he] at hi
      exact (hij (hqi hi)).elim
    exact ⟨k, fun h => (hij h).elim,fun _ => hk⟩
  choose r hr using get
  have fix (i j : I) : r i j = j ↔ j = i := by
    constructor
    · intro he
      by_contra hn
      have eq := (hr i j).2 (Ne.symm hn)
      rw [he] at eq
      exact (hm i _ (hq j)).2.1 eq.symm
    · intro e
      exact (hr i j).1 e.symm
  have inv (i j : I) : r i (r i j) = j := by
    by_cases hij : i = j
    · subst j
      rw [(hr i i).1 rfl,(hr i i).1 rfl]
    have hij' : i ≠ r i j := by
      intro he
      have he' := (hr i j).2 hij
      rw [← he] at he'
      have hi := (hm i _ (hq j)).2.2.2.1
      rw [← he'] at hi
      exact hqx j (hi.symm.trans (hm i _ hx).2.2.2.1)
    apply hqi
    rw [(hr i _).2 hij',(hr i j).2 hij,(hm i _ (hq j)).2.2.2.1]
  refine ⟨x,q,r, fun y => or_iff_not_imp_left.mpr (cov y),
    fun i => (hm i _ hx).2.2.1, ?_,fun i j => ⟨fix i j,inv i j⟩,?_⟩
  · intro i j hij
    rw [(hr i j).2 hij]
    exact (hm i _ (hq j)).2.2.1
  · intro i j k he
    by_cases hij : i = j
    · exact hij.trans ((fix k j).mp (he.symm.trans ((hr i j).1 hij)))
    by_cases hkj : k = j
    · exact (hij ((fix i j).mp (he.trans ((hr k j).1 hkj))).symm).elim
    apply (hm i _ (hq j)).2.2.2.2 k
    rw [← (hr i j).2 hij,← (hr k j).2 hkj,he]


-- In the indicated ordering, the first sixteen blocks are precisely
-- those prescribed by the matchings and the original block. Each later
-- block has a five-point subset cut i for which all six wrong completions
-- are excluded by earlier blocks. The table old gives the witnesses.
def cellData : Array (Finset M) := #[
  {0,1,2,3,4,8},{0,1,2,3,7,11},{0,1,2,4,6,7},{0,1,2,3,5,10},{1,2,3,4,7,9},
  {0,2,3,4,9,10},{0,1,3,4,9,11},{0,1,2,4,10,11},{0,1,2,4,5,9},{0,1,2,3,6,9},
  {1,2,3,4,6,10},{0,2,3,4,5,7},{0,2,3,4,6,11},{1,2,3,4,5,11},{0,1,3,4,5,6},
  {0,1,3,4,7,10},{0,1,3,8,9,10},{0,1,3,5,7,9},{1,2,3,7,8,10},{0,1,4,7,8,9},
  {1,2,4,5,6,8},{0,2,3,5,6,8},{0,2,3,5,9,11},{0,2,4,5,6,10},{2,3,4,6,7,8},
  {0,3,4,7,8,11},{0,1,3,5,8,11},{1,3,4,6,7,11},{1,2,3,6,8,11},{0,2,5,6,7,9},
  {0,1,2,7,9,10},{0,1,4,5,8,10},{1,3,4,5,7,8},{0,2,4,7,8,10},{3,4,7,8,9,10},
  {1,3,4,8,10,11},{0,2,4,7,9,11},{1,4,5,8,9,11},{0,3,4,6,8,10},{1,3,5,6,8,10},
  {0,1,2,8,9,11},{0,1,4,6,8,11},{0,2,6,9,10,11},{0,1,4,5,7,11},{1,2,3,5,8,9},
  {0,2,3,6,7,10},{1,3,4,5,9,10},{2,3,4,7,10,11},{1,3,4,6,8,9},{2,3,4,5,6,9},
  {3,4,5,6,7,10},{1,3,5,7,10,11},{1,4,5,6,7,9},{2,3,4,5,8,10},{1,2,3,9,10,11},
  {0,3,4,6,7,9},{1,2,4,6,9,11},{0,4,5,7,9,10},{0,1,2,6,8,10},{0,1,2,5,6,11},
  {1,3,5,6,9,11},{0,4,6,7,10,11},{1,2,4,8,9,10},{2,5,6,8,9,11},{0,4,8,9,10,11},
  {1,2,3,5,6,7},{1,5,6,7,8,11},{1,2,5,6,9,10},{2,3,5,6,10,11},{4,6,7,8,9,11},
  {4,5,7,8,10,11},{0,3,5,6,9,10},{0,1,4,6,9,10},{0,1,6,7,9,11},{0,2,5,8,9,10},
  {0,4,5,6,9,11},{2,5,6,7,8,10},{0,5,6,8,10,11},{0,3,7,9,10,11},{1,3,7,8,9,11},
  {2,4,5,6,7,11},{0,1,5,9,10,11},{2,3,4,8,9,11},{5,6,7,9,10,11},{0,3,4,5,8,9},
  {3,4,5,6,8,11},{1,4,6,7,8,10},{0,1,2,5,7,8},{3,5,8,9,10,11},{2,4,6,7,9,10},
  {0,1,3,6,10,11},{4,5,6,8,9,10},{0,2,3,8,10,11},{0,2,4,5,8,11},{0,2,3,7,8,9},
  {1,2,4,5,7,10},{2,4,6,8,10,11},{0,1,3,6,7,8},{1,2,5,7,9,11},{1,4,7,9,10,11},
  {0,3,4,5,10,11},{1,2,4,7,8,11},{2,3,6,8,9,10},{1,5,7,8,9,10},{0,2,4,6,8,9},
  {0,3,5,6,7,11},{1,3,6,7,9,10},{2,3,5,7,8,11},{1,2,6,7,8,9},{0,5,7,8,9,11},
  {0,2,6,7,8,11},{1,6,8,9,10,11},{0,6,7,8,9,10},{0,3,6,8,9,11},{3,5,6,7,8,9},
  {0,3,5,7,8,10},{0,4,5,6,7,8},{0,1,5,6,7,10},{0,1,5,6,8,9},{3,4,6,9,10,11},
  {3,4,5,7,9,11},{3,6,7,8,10,11},{2,4,5,7,8,9},{0,1,7,8,10,11},{1,4,5,6,10,11},
  {0,2,5,7,10,11},{1,2,5,8,10,11},{2,7,8,9,10,11},{2,3,6,7,9,11},{2,4,5,9,10,11},
  {2,3,5,7,9,10},{1,2,6,7,10,11}]
def cell (i : J) : Finset M := cellData[i.val]?.getD ∅
def cutData : Array (Finset M) := #[
  {0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},
  {0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},
  {0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},{0,1,2,3,4},
  {0,1,2,3,4},{0,1,3,9,10},{0,1,3,7,9},{1,2,3,7,10},{0,1,4,7,9},
  {1,2,4,5,6},{0,2,3,5,6},{0,2,3,5,11},{0,2,4,5,6},{2,3,4,6,7},
  {0,3,4,7,11},{0,1,3,5,11},{1,3,4,7,11},{1,2,3,6,11},{0,2,5,6,9},
  {0,1,2,9,10},{0,1,4,5,10},{1,3,4,7,8},{0,2,4,8,10},{3,4,7,8,10},
  {1,3,8,10,11},{0,2,4,7,11},{1,4,5,8,11},{0,3,4,8,10},{1,3,6,8,10},
  {0,1,2,9,11},{1,4,6,8,11},{0,2,9,10,11},{0,1,4,7,11},{1,3,5,8,9},
  {0,2,6,7,10},{1,3,4,9,10},{2,3,4,10,11},{1,3,4,8,9},{2,3,4,6,9},
  {3,4,6,7,10},{1,3,5,10,11},{1,4,5,7,9},{3,4,5,8,10},{1,2,3,10,11},
  {3,4,6,7,9},{1,2,4,9,11},{0,4,7,9,10},{0,2,6,8,10},{0,2,5,6,11},
  {1,3,6,9,11},{0,4,7,10,11},{1,4,8,9,10},{2,5,6,9,11},{0,4,9,10,11},
  {1,3,5,6,7},{1,5,6,8,11},{2,5,6,9,10},{2,3,6,10,11},{4,7,8,9,11},
  {4,7,8,10,11},{3,5,6,9,10},{1,4,6,9,10},{0,6,7,9,11},{0,5,8,9,10},
  {0,5,6,9,11},{2,5,7,8,10},{5,6,8,10,11},{0,7,9,10,11},{1,3,8,9,11},
  {4,5,6,7,11},{1,5,9,10,11},{3,4,8,9,11},{6,7,9,10,11},{3,4,5,8,9},
  {4,5,6,8,11},{4,6,7,8,10},{1,2,5,7,8},{5,8,9,10,11},{4,6,7,9,10},
  {1,3,6,10,11},{5,6,8,9,10},{2,3,8,10,11},{2,4,5,8,11},{2,3,7,8,9},
  {2,4,5,7,10},{4,6,8,10,11},{1,3,6,7,8},{2,5,7,9,11},{4,7,9,10,11},
  {3,4,5,10,11},{2,4,7,8,11},{3,6,8,9,10},{5,7,8,9,10},{2,4,6,8,9},
  {3,5,6,7,11},{3,6,7,9,10},{3,5,7,8,11},{2,6,7,8,9},{5,7,8,9,11},
  {2,6,7,8,11},{6,8,9,10,11},{6,7,8,9,10},{3,6,8,9,11},{5,6,7,8,9},
  {3,5,7,8,10},{4,5,6,7,8},{1,5,6,7,10},{1,5,6,8,9},{4,6,9,10,11},
  {4,5,7,9,11},{6,7,8,10,11},{4,5,7,8,9},{1,7,8,10,11},{4,5,6,10,11},
  {2,5,7,10,11},{2,5,8,10,11},{7,8,9,10,11},{3,6,7,9,11},{4,5,9,10,11},
  {3,5,7,9,10},{2,6,7,10,11}]
def cut (i : J) : Finset M := cutData[i.val]?.getD ∅
def oldData : Array (J) := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,3,0,5,3,9,15,0,0,0,6,0,0,1,0,4,0,9,0,16,0,15,1,
  1,0,0,0,4,3,10,0,0,4,0,1,0,0,2,4,0,8,2,0,0,0,15,6,
  2,0,0,10,0,0,0,2,0,8,10,13,0,3,0,0,11,0,0,11,0,9,3,12,
  0,1,0,0,11,0,12,1,21,0,3,0,0,2,0,11,0,0,0,2,20,8,0,12,
  2,2,0,0,0,11,0,0,0,4,10,12,0,1,1,0,0,11,12,0,0,6,15,0,
  0,0,1,0,6,0,14,1,0,6,3,0,1,0,1,0,0,13,0,0,25,4,15,0,
  1,0,0,0,10,13,0,1,0,9,10,0,0,8,0,9,8,0,0,0,21,0,23,22,
  0,0,0,3,5,3,9,0,16,0,0,7,0,0,3,3,0,0,14,15,0,8,0,7,
  0,0,0,0,0,0,24,0,0,4,15,25,0,0,0,0,0,23,23,0,0,5,0,7,
  15,15,18,0,0,32,24,0,0,0,0,25,16,0,18,0,0,26,28,18,0,16,0,0,
  0,1,0,1,0,11,2,0,25,0,7,0,26,0,13,13,0,0,20,32,0,0,31,0,
  0,0,0,0,0,31,0,15,0,5,0,25,16,0,10,0,10,0,0,18,0,16,0,28,
  0,0,0,1,6,8,9,1,0,0,7,0,0,0,20,27,0,20,0,27,0,37,35,0,
  0,7,0,5,5,22,0,30,40,0,0,0,0,0,1,1,0,0,2,0,19,6,7,0,
  16,0,0,0,32,0,39,17,0,0,16,26,0,2,0,0,2,23,0,0,33,29,0,42,
  5,0,4,0,0,0,10,4,16,0,0,6,5,7,0,0,0,13,10,0,35,5,0,0,
  0,0,0,0,0,32,0,4,0,0,16,6,5,4,0,0,0,0,0,4,24,0,5,12,
  15,10,10,0,0,0,0,0,24,34,0,27,3,0,3,0,13,0,39,0,26,46,0,0,
  8,0,4,4,0,0,0,0,19,0,46,37,31,31,0,0,0,0,38,32,0,34,0,35,
  1,0,0,0,7,3,10,1,18,0,0,0,0,4,4,0,0,49,0,0,24,0,34,27,
  6,0,0,4,0,8,0,4,37,0,7,0,0,15,5,5,0,0,55,0,19,0,0,36,
  0,0,0,21,23,21,0,33,0,42,0,42,0,0,0,12,12,0,0,29,21,22,23,0,
  6,0,9,0,6,0,0,27,28,0,54,0,0,7,7,15,0,43,0,0,25,36,0,0,
  16,0,0,16,0,31,48,19,0,0,0,35,22,56,0,22,49,0,0,29,0,0,42,0,
  0,6,5,5,0,57,42,36,0,0,0,0,14,0,0,0,14,0,0,0,32,17,39,27,
  26,0,20,26,20,0,0,0,0,37,39,0,23,0,0,49,23,0,0,29,63,0,0,42,
  12,10,0,0,10,0,0,45,28,42,0,0,19,19,36,25,0,37,0,0,0,0,34,0,
  25,35,33,25,0,0,61,0,0,34,0,0,0,39,49,0,46,0,0,50,39,0,0,60,
  0,0,10,10,0,46,0,52,48,0,0,56,0,0,29,55,36,29,0,0,69,0,42,0,
  0,16,0,16,31,0,71,57,0,0,0,64,0,59,22,22,0,0,0,29,63,0,42,0,
  33,18,0,18,33,0,0,0,0,74,0,70,0,39,63,39,70,0,0,66,0,63,0,0,
  0,30,30,0,36,57,42,0,64,0,0,0,6,0,28,0,6,26,28,0,0,0,16,0,
  43,27,0,27,0,0,0,0,66,52,50,0,0,0,54,46,37,0,60,51,37,0,0,0,
  6,6,0,0,0,37,48,25,0,0,34,0,42,73,42,78,61,0,0,0,69,0,0,0,
  0,32,44,0,0,0,48,32,0,0,34,37,41,20,20,0,0,0,0,66,0,37,70,0,
  33,0,24,24,0,50,0,0,0,34,0,61,0,0,0,18,20,0,20,0,0,44,18,66,
  64,37,63,0,37,0,63,70,0,0,0,0,55,52,0,34,0,50,0,0,34,0,0,61,
  0,0,10,0,10,39,0,27,28,54,0,0,71,39,63,39,0,0,0,76,0,0,0,63,
  0,18,0,0,35,53,28,18,0,54,0,0,0,13,0,13,0,0,20,70,0,37,53,0,
  0,4,0,0,4,44,24,0,0,0,18,79,11,0,0,11,0,0,23,0,33,57,0,47,
  38,35,0,35,0,70,0,61,0,64,0,0,0,0,18,0,24,32,0,0,0,48,18,27,
  22,0,0,22,36,0,29,0,63,0,83,0,36,0,36,34,0,57,61,0,34,0,0,0,
  0,13,13,0,0,0,50,47,35,46,0,0,25,0,0,24,0,70,24,0,0,36,33,0,
  16,16,0,0,34,39,0,34,0,0,0,88,57,0,74,34,34,0,76,0,0,0,0,70,
  0,20,0,24,0,20,0,24,0,0,62,56,0,27,65,0,27,0,0,0,66,60,50,0,
  45,0,45,0,34,50,0,0,34,0,0,78,25,26,0,0,25,0,66,0,0,79,51,0,
  29,0,0,24,24,29,0,0,0,0,76,63,0,37,63,79,37,0,63,0,0,0,70,0,
  0,28,0,24,24,63,0,0,0,63,76,0,42,0,42,88,64,63,0,69,0,0,0,0,
  0,86,76,34,34,76,0,0,0,0,0,69,0,28,28,0,48,60,0,69,0,0,88,0,
  29,52,29,0,52,0,0,0,0,0,76,63,0,18,18,0,32,0,39,0,0,34,0,51,
  0,20,20,24,0,0,0,0,0,52,50,66,0,0,65,39,50,0,0,0,39,52,0,51,
  0,0,20,39,20,0,0,52,0,0,39,37,42,56,42,0,0,75,0,61,64,0,0,0,
  36,37,36,0,0,0,52,0,37,0,57,0,61,66,76,0,61,66,0,0,0,69,0,0,
  19,19,0,32,0,0,52,0,0,0,34,37,0,0,18,18,35,51,66,0,0,79,0,0,
  23,0,23,50,0,0,0,50,70,75,0,0,0,51,0,47,47,0,68,0,70,83,0,0,
  74,0,0,53,53,0,63,70,0,63,0,0,64,79,0,34,34,70,69,0,0,0,0,0,
  55,27,0,0,27,60,0,0,69,0,78,0,57,37,0,46,0,0,75,57,37,0,0,0,
  17,17,0,0,34,0,50,0,34,0,0,51,42,0,0,45,47,68,0,0,76,42,0,0]
def old (i : J) (x : M) : J := oldData[12*i.val+x.val]?.getD 0
def revIdxData : Array (J) := #[
  0,16,1,2,17,18,106,107,108,19,20,109,
  21,110,111,22,112,113,114,115,23,24,116,117,
  118,25,119,120,26,121,27,122,28,29,123,124,
  125,30,31,126,127,3,128,32,33,129,34,4,
  35,36,37,5,38,6,39,40,41,7,130,42,
  43,131,8,44,45,46,47,48,49,50,51,52,
  53,54,9,55,56,57,58,59,60,61,62,63,
  64,10,65,66,67,68,69,11,70,12,71,72,
  13,73,74,75,76,77,78,79,80,81,82,83,
  84,85,86,87,88,89,90,91,92,93,94,14,
  95,96,15,97,98,99,100,101,102,103,104,105]
def revIdx (i : J) : J := revIdxData[i.val]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem matchesRow : ∀ j : J, ∀ x : M, x ∈ cell (revIdx j) ↔ SmallWitt.bit j x = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem steps : ∀ i : J, 16 ≤ i.val →
    (cut i).card = 5 ∧ cut i ⊆ cell i ∧ (cell i).card = 6 ∧
    ∀ x : M, x ∉ cell i → (old i x).val < i.val ∧
      ((insert x (cut i)) ∩ cell (old i x)).card = 5 := by
  decide +kernel


-- A proposed sixth point outside the indicated block would give two
-- blocks meeting in exactly five points.
theorem propagate (cell cut : J → Finset M) (old : J → M → J)
    (steps : ∀ i : J, 16 ≤ i.val →
      (cut i).card = 5 ∧ cut i ⊆ cell i ∧ (cell i).card = 6 ∧
      ∀ x : M, x ∉ cell i → (old i x).val < i.val ∧
        ((insert x (cut i)) ∩ cell (old i x)).card = 5)
    (h : IsDesign B) (e : M ≃ X)
    (h0 : ∀ i : J, i.val < 16 → Block B ((cell i).image e)) :
    ∀ i : J, Block B ((cell i).image e) := by
  have im (s : Finset M) : (s.image e).card = s.card := card_image_of_injective _ e.injective
  have inj {s t : Finset M} (he : s.image e = t.image e) : s = t := by
    apply coe_injective
    apply Set.image_injective.mpr e.injective
    rw [← coe_image,← coe_image,he]
  suffices ∀ n : ℕ, ∀ i : J, i.val = n → Block B ((cell i).image e) from
    fun i => this i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    by_cases hil : i.val < 16
    · exact h0 i hil
    obtain ⟨hc,hs,h6,ho⟩ := steps i (by omega)
    obtain ⟨x,hx,hb⟩ := add5 h (s := (cut i).image e) (by rw [im,hc])
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← image_insert] at hb
    have hsize : (insert y (cut i)).card = 6 := by rw [← im, size h hb]
    by_cases hy : y ∈ cell i
    · have eq := eq_of_subset_of_card_le (insert_subset hy hs) (by rw [h6,hsize])
      rwa [eq] at hb
    obtain ⟨hlt,hc5⟩ := ho y hy
    have hprev := ih _ (show (old i y).val < n by omega) (old i y) rfl
    let s := insert y (cut i) ∩ cell (old i y)
    have hsc : (s.image e).card = 5 := (im _).trans hc5
    have eq := inj (unique5 h hsc hb hprev
      (image_mono e (show s ⊆ insert y (cut i) from fun _ hm => (mem_inter.mp hm).1))
      (image_mono e (show s ⊆ cell (old i y) from fun _ hm => (mem_inter.mp hm).2)))
    rw [← eq, inter_self, hsize] at hc5
    contradiction

theorem covers (h : IsDesign B) (e : M ≃ X)
    (h0 : ∀ i : J, i.val < 16 → Block B ((cell i).image e)) :
    ∀ b ∈ SmallWitt.blocks, e '' b ∈ B := by
  intro b hb
  obtain ⟨j,rfl⟩ := SmallWitt.in_table hb
  have hj : SmallWitt.row j = (cell (revIdx j) : Set M) := by
    ext x
    exact (matchesRow j x).symm
  rw [hj, ← coe_image]
  exact propagate cell cut old steps h e h0 _

theorem isomorphism (h : IsDesign B) (e : M ≃ X)
    (h0 : ∀ b ∈ SmallWitt.blocks, e '' b ∈ B) :
    (fun b : Set X => e.symm '' b) '' B = SmallWitt.blocks := by
  have inv (b : Set M) : e.symm '' (e '' b) = b := by ext; simp
  have inv' (b : Set X) : e '' (e.symm '' b) = b := by ext; simp
  apply Set.Subset.antisymm
  · rintro _ ⟨b,hb,rfl⟩
    have hc : (e.symm '' b).encard = 6 := e.symm.injective.injOn.encard_image.trans (h.2.1 _ hb)
    obtain ⟨s,hs,hs5⟩ := Set.exists_subset_encard_eq (s := e.symm '' b) (k := 5)
      (by rw [hc]; norm_num)
    obtain ⟨c,⟨hc',hsc⟩,_⟩ := SmallWitt.design.2.2.1 s hs5
    have hsub : e '' s ⊆ b := by
      have he := Set.image_mono (f := ⇑e) hs
      rwa [inv'] at he
    have eq : b = e '' c := (h.2.2.1 (e '' s)
      (e.injective.injOn.encard_image.trans hs5)).unique ⟨hb,hsub⟩ ⟨h0 _ hc',Set.image_mono hsc⟩
    change e.symm '' b ∈ SmallWitt.blocks
    rw [eq,inv]
    exact hc'
  · intro b hb
    exact ⟨e '' b,h0 _ hb, inv b⟩


def pt (i : I) : M := ⟨i.val, by omega⟩
theorem pt_inj : Function.Injective pt := by
  have hj : ∀ i j : I, pt i = pt j → i = j := by decide +kernel
  exact fun i j => hj i j

def partner : I → M := ![11,7,6,9,10]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem seed_check : ∀ i : J, i.val < 16 →
    cell i = insert 8 (anchor pt) ∨
    (∃ k : I, cell i = insert (partner k) (insert 5 (core pt k))) ∨
    (∃ k j : I, k ≠ j ∧ cell i = insert (partner (pat k j)) (insert (partner j) (core pt k))) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem labeling (h : IsDesign B) (hn : Fintype.card X = 12) :
    ∃ e : M ≃ X, ∀ i : J, i.val < 16 → Block B ((cell i).image e) := by
  let v : X ≃ M := Fintype.equivFinOfCardEq hn
  let a : I → X := fun i => v.symm (pt i)
  have ha : Function.Injective a := v.symm.injective.comp pt_inj
  obtain ⟨p,hp,hb⟩ := add5 h (acard ha)
  obtain ⟨x,q,r,cov,hx,hq,hr,hi⟩ := pairing_data h hn a ha p hb
  obtain ⟨π,hπ,hpat⟩ := normalize r hr hi
  have hinj : Function.Injective π := ((Fintype.bijective_iff_surjective_and_card π).2
    ⟨hπ,rfl⟩).1
  let f : M → X := ![a (π 0),a (π 1),a (π 2),a (π 3),a (π 4),
    x,q (π 2),q (π 1),p,q (π 3),q (π 4),q (π 0)]
  have hf (i : I) : f (pt i) = a (π i) := by fin_cases i <;> rfl
  have hg (i : I) : f (partner i) = q (π i) := by fin_cases i <;> rfl
  have sur : Function.Surjective f := by
    intro y
    rcases cov y with hy | he | ⟨i,rfl⟩
    · rcases mem_insert.mp hy with rfl | hy'
      · exact ⟨8,rfl⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy'
      obtain ⟨j,rfl⟩ := hπ i
      exact ⟨pt j,hf j⟩
    · exact ⟨5,he.symm⟩
    · obtain ⟨j,rfl⟩ := hπ i
      exact ⟨partner j,hg j⟩
  have bij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2
    ⟨sur,by rw [hn,Fintype.card_fin]⟩
  let e : M ≃ X := Equiv.ofBijective f bij
  have ept (i : I) : e (pt i) = a (π i) := hf i
  have epa (i : I) : e (partner i) = q (π i) := hg i
  have eA : (anchor pt).image e = anchor a := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      rw [ept]
      exact anchor_mem _ _
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      obtain ⟨j,rfl⟩ := hπ i
      exact mem_image.mpr ⟨pt j,anchor_mem _ _,ept j⟩
  have eC (i : I) : (core pt i).image e = core a (π i) := by
    rw [core,image_erase e.injective,eA,ept]
    rfl
  refine ⟨e,?_⟩
  intro i hi'
  rcases seed_check i hi' with h0 | ⟨k,h1⟩ | ⟨k,j,hkj,h2⟩
  · rw [h0,image_insert,eA,show e 8 = p from rfl]
    exact hb
  · rw [h1,image_insert,image_insert,eC,epa,show e 5 = x from rfl]
    exact hx _
  · rw [h2,image_insert,image_insert,eC,epa,epa,← hpat]
    exact hq _ _ (fun he => hkj (hinj he))

end Label


theorem twelve_iso {X : Type} [DecidableEq X] [Fintype X]
    {B : Set (Set X)} (h : IsDesign B) (hn : Fintype.card X = 12) :
    ∃ e : X ≃ Fin 12, (fun b : Set X => e '' b) '' B = SmallWitt.blocks := by
  obtain ⟨e,he⟩ := Label.labeling h hn
  exact ⟨e.symm,Label.isomorphism h e (Label.covers h e he)⟩

theorem unique_finite {X : Type} (B : Set (Set X)) [Finite X]
    (hB : IsDesign B) (he : Even (Nat.card X)) :
    ∃ e : X ≃ Fin 12, (fun b : Set X => e '' b) '' B = SmallWitt.blocks := by
  classical
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at he
  exact twelve_iso hB (FiniteWitt.twelve_small hB he (no_large_fixed hB))

end Hexads

open Hexads

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06537fe7f765fbcb41d3d5cb7c632e0e80a3d6f1/reductions/mo-263889.R1.lean#L157-L198 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_263889.main := by
  classical
  have hw : ↥(aut SmallWitt.blocks) ≃* ↥mathieu12 := MulEquiv.subgroupCongr SmallWitt.full
  refine ⟨⟨SmallWitt.blocks, SmallWitt.design, ⟨hw⟩⟩, ?_, ?_⟩
  · intro X B hB hfinite
    let : Finite ↥(aut B) := hfinite
    obtain ⟨x⟩ := points_nonempty hB
    let : Finite X := Finite.of_surjective _ (evaluation_surjective hB x)
    obtain ⟨e, he⟩ := unique_finite B hB
      (parity_obstruction X B inferInstance hB.1 hB.2.1 hB.2.2.1)
    obtain ⟨g⟩ := relabel_aut e he
    exact ⟨g.trans hw⟩
  · let D := Σ X : Type, Set (Set X)
    have hD (c : Cardinal.{0}) : ∃ d : D, IsDesign d.2 ∧ c < Cardinal.mk d.1 := by
      obtain ⟨X, B, hB, hX⟩ := Build.large c
      exact ⟨⟨X, B⟩, hB, hX⟩
    choose pick hdesign hbound using hD
    let seq : ℕ → D := Nat.rec (pick (Cardinal.mk ℕ))
      (fun _ d => pick (Cardinal.mk ↥(aut d.2)))
    let c : ℕ → Cardinal.{0} := fun i => Cardinal.mk ↥(aut (seq i).2)
    have hsucc (i : ℕ) : c i < c (i + 1) :=
      (hbound (c i)).trans_le (point_card_le (hdesign (c i)))
    have hmono : StrictMono c := strictMono_nat_of_lt_succ hsucc
    have hzero : Cardinal.aleph0 ≤ c 0 :=
      (Cardinal.aleph0_le_mk ℕ).trans ((hbound (Cardinal.mk ℕ)).le.trans
        (point_card_le (hdesign (Cardinal.mk ℕ))))
    have hseq (i : ℕ) : IsDesign (seq i).2 := by
      cases i with
      | zero => exact hdesign _
      | succ i => exact hdesign _
    refine ⟨fun i => (seq i).1, fun i => (seq i).2, ?_, ?_⟩
    · intro i
      exact ⟨hseq i, Cardinal.aleph0_le_mk_iff.mp
        (hzero.trans (hmono.monotone (Nat.zero_le i)))⟩
    · intro i j hij h
      obtain ⟨g⟩ := h
      exact hij (hmono.injective (Cardinal.mk_congr g.toEquiv))
