import OMAStatements.S_mo_218623
import Mathlib
namespace Work
open OMA.S_mo_218623
lemma negsum {α : Type*} (l : List α) (f : α → ℚ) :
    -(l.map f).sum = (l.map (fun x => -(f x))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simpa only [List.map_cons, List.sum_cons, neg_add] using congrArg (fun z => -f x + z) ih

lemma weighted (xs : List ℕ) (g : ℕ → ℚ) :
    (lcmTable xs).sum (fun d c => (c : ℚ) * g d) =
    (xs.sublists'.map fun ys => (-1 : ℚ)^ys.length * g (ys.foldr Nat.lcm 1)).sum := by
  induction xs generalizing g with
  | nil => simp [lcmTable]
  | cons a xs ih =>
    change (lcmTable xs - (lcmTable xs).mapDomain (Nat.lcm a)).sum _ = _
    rw [Finsupp.sum_sub_index] <;> try (intros; simp [sub_mul])
    rw [Finsupp.sum_mapDomain_index] <;> try (intros; simp [add_mul])
    rw [ih, ih]
    simp only [List.sublists'_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.length_cons, List.foldr_cons, pow_succ]
    simp [mul_neg, sub_eq_add_neg]
    exact negsum _ _
end Work
theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro xs
  simpa [OMA.S_mo_218623.density, div_eq_mul_inv] using
    congrArg (fun x : ℚ => 1 - x) (Work.weighted xs (fun d => (d : ℚ)⁻¹))
