import OMAStatements.S_mo_86617

open OMA.S_mo_86617
open scoped BigOperators

namespace Mo86617

variable {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]

def atom (a : Option A) (q : ℚ) (x : A) : ℚ :=
  if some x = a then q else 0

def fuse (G : FinGroupoid O A) (a b : Option A) : Option A :=
  a.bind fun x => b.bind (G.comp x)

theorem expand (f : A → ℚ) : (∑ a, atom (some a) (f a)) = f := by
  funext x
  simp [Finset.sum_apply, atom]

theorem guard_sum {I : Type} [Fintype I] (p : Prop) [Decidable p] (f : I → ℚ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases h : p <;> simp [h]

theorem conv_sum_left {I : Type} [Fintype I] (G : FinGroupoid O A)
    (f : I → A → ℚ) (g : A → ℚ) :
    conv G (∑ i, f i) g = ∑ i, conv G (f i) g := by
  funext z
  simp only [conv, Finset.sum_apply, Finset.sum_mul, guard_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset I))]

theorem conv_sum_right {I : Type} [Fintype I] (G : FinGroupoid O A)
    (f : A → ℚ) (g : I → A → ℚ) :
    conv G f (∑ i, g i) = ∑ i, conv G f (g i) := by
  funext z
  simp only [conv, Finset.sum_apply, Finset.mul_sum, guard_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset I))]

theorem conv_sums {I J : Type} [Fintype I] [Fintype J] (G : FinGroupoid O A)
    (f : I → A → ℚ) (g : J → A → ℚ) :
    conv G (∑ i, f i) (∑ j, g j) = ∑ i, ∑ j, conv G (f i) (g j) := by
  rw [conv_sum_left]
  simp only [conv_sum_right]

theorem conv_atoms (G : FinGroupoid O A) (a b : Option A) (r s : ℚ) :
    conv G (atom a r) (atom b s) = atom (fuse G a b) (r * s) := by
  funext z
  cases a with
  | none => simp [conv, atom, fuse]
  | some a =>
    cases b with
    | none => simp [conv, atom, fuse]
    | some b =>
      unfold conv
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [atom, fuse, eq_comm]
        · intro y _ hy
          simp [atom, hy]
        · simp
      · intro x _ hx
        simp [atom, hx]
      · simp

theorem assoc_atoms (G : FinGroupoid O A) (a b c : A) (r s t : ℚ) :
    conv G (conv G (atom (some a) r) (atom (some b) s)) (atom (some c) t) =
      conv G (atom (some a) r) (conv G (atom (some b) s) (atom (some c) t)) := by
  simp only [conv_atoms, fuse, Option.bind_some, G.comp_assoc, mul_assoc]

theorem unit_expand (G : FinGroupoid O A) :
    (∑ o, atom (some (G.idArr o)) 1) = convOne G := by
  funext z
  simp only [Finset.sum_apply, atom, Option.some.injEq, convOne]
  split
  · rename_i h
    obtain ⟨o, ho⟩ := h
    subst z
    rw [Finset.sum_eq_single o]
    · simp
    · intro p _ hp
      have hn : G.idArr o ≠ G.idArr p := by
        intro he
        apply hp
        simpa only [G.src_id] using (congrArg G.src he).symm
      simp [hn]
    · simp
  · rename_i h
    exact Finset.sum_eq_zero fun o _ => if_neg (fun ho => h ⟨o, ho.symm⟩)

theorem left_atom (G : FinGroupoid O A) (o : O) (a : A) (q : ℚ) (z : A) :
    conv G (atom (some (G.idArr o)) 1) (atom (some a) q) z =
      if o = G.src a then atom (some a) q z else 0 := by
  rw [conv_atoms]
  simp only [fuse, Option.bind_some, one_mul]
  split
  · rename_i h
    subst o
    rw [G.comp_id_left]
  · rename_i h
    cases e : G.comp (G.idArr o) a with
    | none => simp [atom]
    | some b =>
      have hc : (G.comp (G.idArr o) a).isSome := by simp [e]
      exact (h (by simpa only [G.tgt_id] using (G.comp_isSome_iff _ _).mp hc)).elim

theorem right_atom (G : FinGroupoid O A) (o : O) (a : A) (q : ℚ) (z : A) :
    conv G (atom (some a) q) (atom (some (G.idArr o)) 1) z =
      if G.tgt a = o then atom (some a) q z else 0 := by
  rw [conv_atoms]
  simp only [fuse, Option.bind_some, mul_one]
  split
  · rename_i h
    subst o
    rw [G.comp_id_right]
  · rename_i h
    cases e : G.comp a (G.idArr o) with
    | none => simp [atom]
    | some b =>
      have hc : (G.comp a (G.idArr o)).isSome := by simp [e]
      exact (h (by simpa only [G.src_id] using (G.comp_isSome_iff _ _).mp hc)).elim

end Mo86617

open Mo86617

theorem OMA.solution : type_of% @OMA.S_mo_86617.main := by
  refine ⟨?_, ?_⟩
  · intro O A _ _ _ _ G f g h
    refine ⟨?_, ?_, ?_⟩
    · rw [← expand f, ← expand g, ← expand h]
      simp only [conv_sums, conv_sum_left, conv_sum_right]
      funext z
      simp only [Finset.sum_apply]
      simp only [assoc_atoms]
    · rw [← unit_expand G, ← expand f, conv_sums, Finset.sum_comm]
      funext z
      simp only [Finset.sum_apply, left_atom, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [← unit_expand G, ← expand f, conv_sums]
      funext z
      simp only [Finset.sum_apply, right_atom, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · intro H V A _ _ _ _ _ _ D f g h k
    rw [← expand f, ← expand g, ← expand h, ← expand k]
    simp only [conv_sums, conv_sum_left, conv_sum_right]
    funext z
    simp only [Finset.sum_apply]
    congr 1
    funext a
    rw [Finset.sum_comm]
    simp only [conv_atoms, fuse, Option.bind_some, D.interchange, mul_mul_mul_comm]
