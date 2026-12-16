import OMAStatements.S_opg_linear_size_circuits_for_stable_0_1_2_sorting
import Mathlib

/-!
Reduction opg-linear-size-circuits-for-stable-0-1-2-sorting.R2: split the
two output bit streams of `f` into a counting part and a compaction part.

In the two-bit encoding (`0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`), the output `enc (f x)`
interleaves two bit strings of length `n`:
* the "is 2" stream of `f x`, which is the thermometer code
  `0^(#non-2) 1^(#2)` of the number of 2s in `x`; it does not depend on the
  order of the input at all;
* the "is 1" stream of `f x`, which is the 1-bit payload compaction of `x`:
  the "is 1" bits of the non-2 symbols in their original order, followed by
  zeros (a 2 carries payload bit 0).

H1 asks for linear-size circuits for the thermometer code of the count.
This is a classical fact: a carry-save adder tree adds `n` bits into a
binary counter with `O(n)` gates, and the `n` threshold bits
`[count ≥ n - i]` are decoded from a `⌈log₂ (n+1)⌉`-bit number with `O(n)`
further gates (the unary decoder recursion `D(b) = D(b-1) + O(2^b)`).
H2 asks for linear-size circuits for 1-bit payload compaction (stable
partition of a one-bit key with a one-bit payload). This is the open core:
the known compaction and short-key sorting networks have size
`ω(n)` in the circuit model.

`main` proves that H1 and H2 give the full statement. The proof builds a
parallel composition of two straight-line circuits on the same input: the
gates of the second circuit are relocated past the gates of the first,
undefined wires keep reading `false`, and the two output lists are
interleaved. No well-formedness assumption on the circuits is needed.
-/

namespace OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R2

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting

/-- Linear-size circuits for the thermometer code of the number of 2s: the
"is 2" output stream of `f`. Provable by a carry-save adder tree followed by a
unary decoder. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, ∃ C : Circuit, C.gates.length ≤ c * n + c ∧
    ∀ x : List (Fin 3), x.length = n →
      C.eval (enc x) =
        List.replicate (x.countP (fun a => decide (a ≠ 2))) false ++
          List.replicate (x.countP (fun a => decide (a = 2))) true

/-- Linear-size circuits for 1-bit payload compaction: the "is 1" bits of the
non-2 symbols in their original order, padded with zeros. This is the open
core of the problem. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, ∃ C : Circuit, C.gates.length ≤ c * n + c ∧
    ∀ x : List (Fin 3), x.length = n →
      C.eval (enc x) =
        (x.filter (fun a => decide (a ≠ 2))).map (fun a => decide (a = 1)) ++
          List.replicate (x.countP (fun a => decide (a = 2))) false

lemma f_eq (x : List (Fin 3)) :
    f x = x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2)) := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 2
    · subst a
      simp [f, ih, List.filter_eq, List.append_assoc]
      rw [← List.replicate_succ']
      rfl
    · simp [f, h, ih]

lemma foldl_step_len (G : List (Op × ℕ × ℕ)) :
    ∀ L : List Bool, ∃ V : List Bool, G.foldl step L = L ++ V ∧ V.length = G.length := by
  induction G with
  | nil => intro L; exact ⟨[], by simp, rfl⟩
  | cons g G ih =>
    intro L
    obtain ⟨v, hv⟩ : ∃ v : Bool, step L g = L ++ [v] := ⟨_, rfl⟩
    obtain ⟨V, hV, hl⟩ := ih (step L g)
    refine ⟨v :: V, ?_, ?_⟩
    · rw [List.foldl_cons, hV, hv]
      simp
    · simp [hl]

lemma getD_shift (I V W : List Bool) (i : ℕ) :
    (I ++ V ++ W).getD (if i < I.length then i else i + V.length) false =
      (I ++ W).getD i false := by
  split_ifs with h
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.getElem?_append_left h, List.getElem?_append_left h]
  · have h' : I.length ≤ i := Nat.le_of_not_lt h
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right h']
    congr 2
    simp
    omega

lemma step_shift (I V W : List Bool) (g : Op × ℕ × ℕ) :
    step (I ++ V ++ W) (g.1, (if g.2.1 < I.length then g.2.1 else g.2.1 + V.length),
        (if g.2.2 < I.length then g.2.2 else g.2.2 + V.length)) =
      I ++ V ++ (W ++ [(step (I ++ W) g).getD (I.length + W.length) false]) ∧
    step (I ++ W) g = I ++ (W ++ [(step (I ++ W) g).getD (I.length + W.length) false]) := by
  constructor
  · simp only [step, getD_shift]
    simp
  · simp only [step]
    simp

lemma foldl_shift (I V : List Bool) (G : List (Op × ℕ × ℕ)) :
    ∀ W W' : List Bool, G.foldl step (I ++ W) = I ++ W' →
      (G.map (fun g : Op × ℕ × ℕ =>
          (g.1, (if g.2.1 < I.length then g.2.1 else g.2.1 + V.length),
            (if g.2.2 < I.length then g.2.2 else g.2.2 + V.length)))).foldl step
          (I ++ V ++ W) = I ++ V ++ W' := by
  induction G with
  | nil =>
    intro W W' h
    simp only [List.map_nil, List.foldl_nil] at h ⊢
    rw [List.append_cancel_left h]
  | cons g G ih =>
    intro W W' h
    obtain ⟨e1, e2⟩ := step_shift I V W g
    simp only [List.map_cons, List.foldl_cons] at h ⊢
    rw [e1]
    rw [e2] at h
    exact ih _ _ h

lemma map_zip_flatMap (l1 l2 : List ℕ) (g : ℕ → Bool) :
    ((l1.zip l2).flatMap (fun p : ℕ × ℕ => [p.1, p.2])).map g =
      ((l1.map g).zip (l2.map g)).flatMap (fun p : Bool × Bool => [p.1, p.2]) := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a l1 ih =>
    cases l2 with
    | nil => simp
    | cons b l2 => simp [ih]

lemma eval_pair (C1 C2 : Circuit) (m : ℕ) :
    ∃ C : Circuit, C.gates.length = C1.gates.length + C2.gates.length ∧
      ∀ I : List Bool, I.length = m →
        C.eval I = ((C1.eval I).zip (C2.eval I)).flatMap (fun p : Bool × Bool => [p.1, p.2]) := by
  let s1 : ℕ → ℕ := fun k =>
    if k < m + C1.gates.length then k else k + C2.gates.length
  let s2 : ℕ → ℕ := fun i => if i < m then i else i + C1.gates.length
  refine ⟨⟨C1.gates ++ C2.gates.map (fun g => (g.1, s2 g.2.1, s2 g.2.2)),
    ((C1.outs.map s1).zip (C2.outs.map s2)).flatMap (fun p : ℕ × ℕ => [p.1, p.2])⟩,
    by simp, ?_⟩
  intro I hI
  obtain ⟨V1, hV1, hl1⟩ := foldl_step_len C1.gates I
  obtain ⟨W, hW, hlW⟩ := foldl_step_len C2.gates I
  have hsh := foldl_shift I V1 C2.gates [] W (by simpa using hW)
  simp only [List.append_nil] at hsh
  have hvals : (C1.gates ++ C2.gates.map (fun g => (g.1, s2 g.2.1, s2 g.2.2))).foldl step I =
      I ++ V1 ++ W := by
    rw [List.foldl_append, hV1]
    have hs2 : s2 = fun i => if i < I.length then i else i + V1.length := by
      funext i; simp [s2, hI, hl1]
    rw [hs2]
    exact hsh
  simp only [Circuit.eval]
  rw [hvals, map_zip_flatMap, hV1, hW, List.map_map, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro k _
    have := getD_shift (I ++ V1) W [] k
    simp only [List.append_nil, List.length_append, hI, hl1, hlW] at this
    simpa [s1, hI, hl1, hlW] using this
  · apply List.map_congr_left
    intro k _
    have := getD_shift I V1 W k
    simpa [s2, hI, hl1] using this

lemma enc_split (y : List (Fin 3)) :
    enc y = ((y.map (fun a => decide (a = 2))).zip (y.map (fun a => decide (a = 1)))).flatMap
      (fun p : Bool × Bool => [p.1, p.2]) := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    simp only [enc, List.flatMap_cons, List.map_cons, List.zip_cons_cons] at ih ⊢
    rw [ih]
    rfl

lemma enc_length (y : List (Fin 3)) : (enc y).length = 2 * y.length := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    simp only [enc, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]
    simp [encSym]
    ring

lemma map_const (l : List (Fin 3)) (g : Fin 3 → Bool) (b : Bool) (h : ∀ a ∈ l, g a = b) :
    l.map g = List.replicate l.length b :=
  List.map_eq_replicate_iff.2 h

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting.main := by
  rintro ⟨c1, h1⟩ ⟨c2, h2⟩
  refine ⟨c1 + c2, fun n => ?_⟩
  obtain ⟨C1, hs1, e1⟩ := h1 n
  obtain ⟨C2, hs2, e2⟩ := h2 n
  obtain ⟨C, hs, he⟩ := eval_pair C1 C2 (2 * n)
  refine ⟨C, ?_, fun x hx => ?_⟩
  · rw [hs, add_mul]
    linarith
  · have hlen : (enc x).length = 2 * n := by rw [enc_length, hx]
    rw [he _ hlen, e1 x hx, e2 x hx, enc_split (f x), f_eq x]
    have hA : (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2))).map
        (fun a => decide (a = 2)) =
        List.replicate (x.countP (fun a => decide (a ≠ 2))) false ++
          List.replicate (x.countP (fun a => decide (a = 2))) true := by
      rw [List.map_append, List.countP_eq_length_filter, List.countP_eq_length_filter]
      congr 1
      · apply map_const
        intro a ha
        simp only [List.mem_filter, decide_eq_true_eq] at ha
        simp [ha.2]
      · apply map_const
        intro a ha
        simp only [List.mem_filter, decide_eq_true_eq] at ha
        simp [ha.2]
    have hB : (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2))).map
        (fun a => decide (a = 1)) =
        (x.filter (fun a => decide (a ≠ 2))).map (fun a => decide (a = 1)) ++
          List.replicate (x.countP (fun a => decide (a = 2))) false := by
      rw [List.map_append, List.countP_eq_length_filter]
      congr 1
      apply map_const
      intro a ha
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      simp [ha.2]
    rw [hA, hB]

end OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R2
