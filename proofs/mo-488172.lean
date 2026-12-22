import OMAStatements.S_mo_488172
import Mathlib
open OMA.S_mo_488172 CelticTransfer CelticSquare CelticColors Polynomial
open scoped Classical

private lemma pc {α : Type} (l : List α) (f : α → ℕ) (g : ℕ) : ((l.map (fun x => (X : ℕ[X])^(f x))).sum).coeff g = (l.filter (fun x => f x = g)).length := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : f a = g <;> simp [ih, h, Ne.symm, coeff_X_pow, Nat.add_comm, eq_comm]

private lemma psum {α : Type} [DecidableEq α] (b : Finset α) (γ : α → α) (ts : List (List α)) (w : α → α) : transfer b γ ts w = ((configurations ts).map (fun ps => (X : ℕ[X])^(score b γ w ps))).sum := by
  induction ts generalizing w with
  | nil => simp [transfer, configurations, score]
  | cons t ts ih =>
    simp only [transfer, configurations, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, score, pow_add, ih, List.sum_map_mul_left]

private lemma plen {α : Type} [DecidableEq α] (k : ℕ) (l : List α) (hk : l.length < k) : (pairingsAux k l).length = matchingCount l.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        simp only [pairingsAux, List.length_flatMap, List.length_map, List.length_cons, matchingCount]
        generalize hx : b :: ys = zs
        have hh : ∀ x ∈ zs, (pairingsAux k (zs.erase x)).length = matchingCount ys.length := by
          intro x h
          have he := List.length_erase_of_mem h
          have hl : zs.length = ys.length+1 := by simp [← hx]
          rw [ih, he, hl] <;> simp_all <;> omega
        rw [List.map_congr_left hh]
        rw [List.map_const', List.sum_replicate]; simp [← hx]

private noncomputable def extEqu {B C Q : Type} (f : B → C) (c : B → Q) (h : agrees f c) : Extension f c ≃ ({x : C // x ∉ Set.range f} → Q) where
  toFun u x := u.val x.val
  invFun u := ⟨fun x => if hx : x ∈ Set.range f then c hx.choose else u ⟨x,hx⟩, by
    intro b; dsimp only; rw [dif_pos (Set.mem_range_self (f := f) b)]; exact h _ _ (Set.mem_range_self (f := f) b).choose_spec⟩
  left_inv u := by
    apply Subtype.ext; funext x; dsimp only; split_ifs with hx
    · rw [← u.property hx.choose, hx.choose_spec]
    · rfl
  right_inv u := by funext x; simp [x.property]

private noncomputable def colorEqu {V E B Q : Type} {P : V → Type} (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) : (Σ χ : FixedColor bd c, (v : V) → LocalMatch edge χ.val v) ≃ (Σ s : Routing P, Extension (component edge s ∘ bd) c) where
  toFun z := by
    let s : Routing P := fun v => (z.2 v).val
    refine ⟨s, Quotient.lift z.1.val ?_, z.1.property⟩
    intro a b hab
    induction hab with
    | rel a b h => obtain ⟨v,i,rfl,rfl⟩ := h; exact (z.2 v).property i
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  invFun z := ⟨⟨z.2.val ∘ component edge z.1,z.2.property⟩,fun v => ⟨z.1 v,fun i => congrArg z.2.val (Quotient.sound (Relation.EqvGen.rel _ _ ⟨v,i,rfl,rfl⟩))⟩⟩
  left_inv z := rfl
  right_inv z := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq; apply Subtype.ext; funext x; induction x using Quotient.inductionOn; rfl

private lemma clen {α : Type} [DecidableEq α] (ts : List (List α)) : (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [configurations, List.length_flatMap, pairings, plen, ih, List.map_const']

private lemma colors {V E B Q : Type} {P : V → Type} [Fintype V] [∀ v, Fintype (P v)] [Fintype E] [Fintype Q] (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) : (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) = ∑ s : Routing P, if agrees (component edge s ∘ bd) c then (Nat.card Q)^closedCount edge bd s else 0 := by
  classical
  have hc := Nat.card_congr (colorEqu edge bd c)
  simp only [Nat.card_sigma, Nat.card_pi] at hc
  rw [hc]; apply Finset.sum_congr rfl; intro s _
  split_ifs with h
  · rw [Nat.card_congr (extEqu _ _ h), Nat.card_fun]; rfl
  · haveI : IsEmpty (Extension (component edge s ∘ bd) c) := ⟨fun u => h (fun i j hij => (u.property i).symm.trans ((congrArg u.val hij).trans (u.property j)))⟩
    exact Nat.card_of_isEmpty

private lemma squareLength (n : ℕ) : (configurations (tiles n)).length = 3^(n*n) := by
  rw [clen]; simp [tiles, List.map_flatten, List.prod_flatten, List.map_ofFn, tile, matchingCount, pow_mul, Function.comp_def, List.prod_ofFn] <;> norm_num [matchingCount, pow_mul]

theorem OMA.solution : type_of% @OMA.S_mo_488172.main := by
  refine ⟨?_, ?_, ?_, @colors⟩
  · intro n g; rw [distribution, psum, pc, squareLength]; norm_cast
  · intro n; rw [distribution, psum, ← squareLength]; generalize configurations (tiles n) = l; induction l with | nil => simp | cons a l ih => simp [ih, Nat.add_comm]
  · intro α _ b γ w ts g; rw [psum, pc]; exact ⟨rfl, clen ts⟩
