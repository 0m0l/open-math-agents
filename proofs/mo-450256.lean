import OMAStatements.S_mo_450256
import Mathlib

/-!
Coordinate `v` carries the Cuntz relations of arity `n = arity v` through the partial injections
`x ↦ n x + i` of `ℕ`: `C v i` sends a state `s` to `s` with `s v` replaced by `n · s v + i`, and
`D v i` is its inverse. The ranges of `x ↦ n x + i` (`i < n`) partition `ℕ`, which gives the first
three identities; relations at different coordinates commute.
-/

open OMA.S_mo_450256

private def Cr {m : ℕ} (arity : Fin m → ℕ) (v : Fin m) (i : ℕ) : SetRel (State m) (State m) :=
  {p | p.2 v = arity v * p.1 v + i ∧ ∀ u, u ≠ v → p.2 u = p.1 u}

private def Dr {m : ℕ} (arity : Fin m → ℕ) (v : Fin m) (i : ℕ) : SetRel (State m) (State m) :=
  {p | p.1 v = arity v * p.2 v + i ∧ ∀ u, u ≠ v → p.2 u = p.1 u}

private lemma state_eq {m : ℕ} (v : Fin m) (a c : State m) (hv : a v = c v)
    (hu : ∀ u, u ≠ v → c u = a u) : a = c := by
  funext u; by_cases h : u = v
  · subst h; exact hv
  · exact (hu u h).symm

theorem OMA.solution : type_of% @OMA.S_mo_450256.main := by
  intro m arity hpos
  refine ⟨fun v i => Cr arity v i, fun v i => Dr arity v i, ?_, ?_, ?_, ?_⟩
  · intro v i j hij
    ext ⟨a, c⟩
    simp only [SetRel.mem_comp, Cr, Dr, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨b, ⟨h1, -⟩, ⟨h2, -⟩⟩
    apply hij
    apply Fin.ext
    have e1 : (arity v * a v + i) % arity v = i := by
      rw [Nat.mul_add_mod_self_left]; exact Nat.mod_eq_of_lt i.isLt
    have e2 : (arity v * c v + j) % arity v = j := by
      rw [Nat.mul_add_mod_self_left]; exact Nat.mod_eq_of_lt j.isLt
    rw [← e1, ← e2, ← h1, h2]
  · intro v i
    ext ⟨a, c⟩
    simp only [SetRel.mem_comp, Cr, Dr, Set.mem_ofPred_eq, SetRel.mem_id]
    constructor
    · rintro ⟨b, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
      apply state_eq v
      · have : arity v * a v = arity v * c v := by omega
        exact Nat.eq_of_mul_eq_mul_left (hpos v) this
      · intro u hu; rw [h2' u hu, h1' u hu]
    · rintro rfl
      refine ⟨Function.update a v (arity v * a v + i), ⟨by simp, fun u hu => by simp [hu]⟩,
        ⟨by simp, fun u hu => by simp [hu]⟩⟩
  · intro v
    ext ⟨a, c⟩
    simp only [Set.mem_iUnion, SetRel.mem_comp, Cr, Dr, Set.mem_ofPred_eq, SetRel.mem_id]
    constructor
    · rintro ⟨i, b, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
      apply state_eq v
      · omega
      · intro u hu; rw [h2' u hu, h1' u hu]
    · rintro rfl
      refine ⟨⟨a v % arity v, Nat.mod_lt _ (hpos v)⟩, Function.update a v (a v / arity v),
        ⟨by simp [Nat.div_add_mod], fun u hu => by simp [hu]⟩,
        ⟨by simp [Nat.div_add_mod], fun u hu => by simp [hu]⟩⟩
  · intro v w hvw i j
    ext ⟨a, c⟩
    simp only [SetRel.mem_comp, Cr, Dr, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
      refine ⟨Function.update a w (c w), ⟨?_, fun u hu => ?_⟩, ⟨?_, fun u hu => ?_⟩⟩
      · simp only [Function.update_self]; rw [← h1' w (Ne.symm hvw), h2]
      · simp [hu]
      · rw [Function.update_of_ne hvw, h2' v hvw, h1]
      · by_cases huw : u = w
        · subst huw; simp
        · rw [Function.update_of_ne huw, h2' u huw, h1' u hu]
    · rintro ⟨b, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
      refine ⟨Function.update a v (c v), ⟨?_, fun u hu => ?_⟩, ⟨?_, fun u hu => ?_⟩⟩
      · simp only [Function.update_self]; rw [h2, h1' v hvw]
      · simp [hu]
      · rw [Function.update_of_ne (Ne.symm hvw), h1, h2' w (Ne.symm hvw)]
      · by_cases huv : u = v
        · subst huv; simp
        · rw [Function.update_of_ne huv, h2' u huv, h1' u hu]
