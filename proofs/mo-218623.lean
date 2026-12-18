import OMAStatements.S_mo_218623
import Mathlib
open OMA.S_mo_218623 in
theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  have G : ∀ (xs : List ℕ) (φ : ℕ → ℚ), (lcmTable xs).sum (fun d c => (c:ℚ) * φ d) =
      (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * φ (ys.foldr Nat.lcm 1)).sum := by
    intro xs
    induction xs with
    | nil => intro φ; simp [lcmTable]
    | cons a xs ih =>
      intro φ
      have e : lcmTable (a :: xs) = lcmTable xs - (lcmTable xs).mapDomain (Nat.lcm a) := rfl
      have aux : ∀ l : List (List ℕ),
          ((l.map (List.cons a)).map fun ys => (-1 : ℚ) ^ ys.length * φ (ys.foldr Nat.lcm 1)).sum =
          -(l.map fun ys => (-1 : ℚ) ^ ys.length * φ (Nat.lcm a (ys.foldr Nat.lcm 1))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons y l ihl =>
          simp only [List.map_cons, List.sum_cons, ihl, List.length_cons, List.foldr_cons, pow_succ]
          ring
      rw [e, Finsupp.sum_sub_index (by intro d c1 c2; push_cast; ring),
        Finsupp.sum_mapDomain_index (by intro d; simp) (by intro d c1 c2; push_cast; ring),
        ih, ih (fun d => φ (Nat.lcm a d)), List.sublists'_cons, List.map_append, List.sum_append, aux]
      ring
  intro xs
  unfold density
  have e1 : (lcmTable xs).sum (fun d c => (c:ℚ) / d) =
      (lcmTable xs).sum (fun d c => (c:ℚ) * (fun d : ℕ => 1 / (d:ℚ)) d) :=
    Finsupp.sum_congr (fun d _ => by ring)
  rw [e1, G xs (fun d : ℕ => 1 / (d:ℚ))]
  congr 2
  apply List.map_congr_left
  intro ys _
  ring
