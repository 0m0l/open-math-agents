import OMAStatements.S_wp_unknotting_problem

/-!
# Closed braid colorings by finite permutations

A positive crossing sends (a,b) to (aba⁻¹,a). A coloring closes if the
resulting tuple is fixed by the word. We use sequences to avoid transports
at stabilization. Only entries 0 through n are tested for constancy.

We prove invariance under all five generating moves, including both signs
of stabilization. We also prove that the left regular representation
transports any finite witness to a permutation witness. The open inputs
are detection by finite quotients and a polynomial test of the resulting
universal permutation identities.
-/

namespace OMA.R_wp_unknotting_problem_R1

open OMA.S_wp_unknotting_problem

/-- A nontrivial closure has a nonconstant finite group coloring. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : Word n), ¬ Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩ →
    ∃ (G : Type) (_ : Finite G) (g : Group G),
      letI := g
      let T := fun (i : ℕ) (s : Bool) (x : ℕ → G) (k : ℕ) =>
        if k = i then (if s then x i * x (i+1) * (x i)⁻¹ else x (i+1))
        else if k = i+1 then (if s then x i else (x (i+1))⁻¹ * x i * x (i+1))
        else x k
      ∃ x : ℕ → G, w.foldl (fun y c => T c.1.val c.2 y) x = x ∧
        ∃ i ≤ n, x i ≠ x 0

/-- Decide whether every fixed permutation tuple is diagonal, uniformly
over all permutation degrees. No bound on the degree is presumed. -/
def H2 : Prop :=
  ∃ (s l q C d : ℕ) (machine : Program s l q), 0 < C ∧
    ∀ (n : ℕ) (w : Word n), ∃ (t : ℕ) (answer : Bool),
      t ≤ C * ((encode w).length + 1) ^ d ∧
      let result := run machine (encode w) t
      result.l = none ∧ result.stk 0 = [answer] ∧
        (answer = true ↔ ∀ m : ℕ,
          let T := fun (i : ℕ) (b : Bool) (x : ℕ → Equiv.Perm (Fin m)) (k : ℕ) =>
            if k = i then (if b then x i * x (i+1) * (x i)⁻¹ else x (i+1))
            else if k = i+1 then (if b then x i else (x (i+1))⁻¹ * x i * x (i+1))
            else x k
          ∀ x, w.foldl (fun y c => T c.1.val c.2 y) x = x → ∀ i ≤ n, x i = x 0)

section Crossings

variable {G : Type} [Group G] (T : ℕ → Bool → (ℕ → G) → ℕ → G)
  (ht : ∀ i s x k, T i s x k =
    if k = i then (if s then x i * x (i+1) * (x i)⁻¹ else x (i+1))
    else if k = i+1 then (if s then x i else (x (i+1))⁻¹ * x i * x (i+1))
    else x k)

include ht

lemma undo (i : ℕ) (s : Bool) (x : ℕ → G) : T i (!s) (T i s x) = x := by
  funext k
  by_cases h : k = i
  · subst k
    cases s <;> simp [ht, mul_assoc]
  by_cases h' : k = i+1
  · subst k
    cases s <;> simp [ht, mul_assoc]
  simp [ht, h, h']

lemma disjoint_swap (i j : ℕ) (s t : Bool) (x : ℕ → G)
    (h : i + 1 < j ∨ j + 1 < i) :
    T j t (T i s x) = T i s (T j t x) := by
  have a : ∀ k, k = i ∨ k = i + 1 → T j t x k = x k := by
    intro k hk
    rw [ht, if_neg (by omega), if_neg (by omega)]
  have b : ∀ k, k = j ∨ k = j + 1 → T i s x k = x k := by
    intro k hk
    rw [ht, if_neg (by omega), if_neg (by omega)]
  funext k
  rw [ht, ht i s (T j t x), a i (.inl rfl), a _ (.inr rfl),
    b j (.inl rfl), b _ (.inr rfl)]
  rw [ht, ht]
  split_ifs <;> first | rfl | omega

lemma braid_swap (i : ℕ) (x : ℕ → G) :
    T i true (T (i+1) true (T i true x)) =
      T (i+1) true (T i true (T (i+1) true x)) := by
  have d : i ≠ i+1+1 := by omega
  funext k
  by_cases h : k = i
  · subst k
    simp [ht, mul_assoc, d, Ne.symm d]
  by_cases h' : k = i+1
  · subst k
    simp [ht, mul_assoc, d, Ne.symm d]
  by_cases h'' : k = i+2
  · subst k
    simp [ht, d]
  simp [ht, h, h', h'']

lemma constant_step {n : ℕ} (i : Fin n) (s : Bool) (x : ℕ → G) (a : G)
    (h : ∀ j ≤ n, x j = a) : ∀ j ≤ n, T i.val s x j = a := by
  intro j hj
  rw [ht, h _ i.isLt.le, h _ i.isLt, h _ hj]
  simp

lemma untouched {n : ℕ} (w : Word n) (x : ℕ → G) {k : ℕ} (hk : n < k) :
    w.foldl (fun y c => T c.1.val c.2 y) x k = x k := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [List.foldl_cons, ih, ht, if_neg (by omega), if_neg (by omega)]

lemma extend_tuple {n : ℕ} (w : Word n) (x : ℕ → G) (a : G) :
    w.foldl (fun y c => T c.1.val c.2 y) (Function.update x (n+1) a) =
      Function.update (w.foldl (fun y c => T c.1.val c.2 y) x) (n+1) a := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    have step : T c.1.val c.2 (Function.update x (n+1) a) =
        Function.update (T c.1.val c.2 x) (n+1) a := by
      funext k
      by_cases h : k = n+1
      · subst k
        rw [ht, if_neg (by omega), if_neg (by omega)]
        simp
      rw [Function.update_of_ne h, ht, ht, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne h]
    rw [List.foldl_cons, List.foldl_cons, step, ih]

lemma last_crossing (n : ℕ) (s : Bool) (x y : ℕ → G) (h : y (n+1) = x (n+1)) :
    T n s y = x ↔ y = x ∧ x (n+1) = x n := by
  constructor
  · intro he
    have a := congrFun he n
    have b := congrFun he (n+1)
    have eq : y n = x n ∧ x (n+1) = x n := by
      cases s <;> simp [ht, h] at a b
      · rw [a] at b
        exact ⟨(mul_left_cancel (a := (x n)⁻¹) (by simpa using b)), a⟩
      · rw [b] at a
        simp at a
        exact ⟨b.trans a, a⟩
    refine ⟨?_, eq.2⟩
    funext k
    by_cases hk : k = n
    · exact hk.symm ▸ eq.1
    by_cases hk' : k = n+1
    · exact hk'.symm ▸ h
    simpa [ht, hk, hk'] using congrFun he k
  · rintro ⟨rfl, e⟩
    funext k
    rw [ht]
    split_ifs <;> simp_all

/-- The diagonal fixed-point property descends to the equivalence classes. -/
lemma invariant (P : Braid → Prop)
    (hp : ∀ (n : ℕ) (w : Word n), P ⟨n, w⟩ ↔
      ∀ x, w.foldl (fun y c => T c.1.val c.2 y) x = x → ∀ i ≤ n, x i = x 0)
    {u v : Braid} (h : Relation.EqvGen MarkovMove u v) : P u ↔ P v := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj
  | rel _ _ h =>
    cases h with
    | cancel n p q i s =>
      simp only [hp, List.foldl_append, List.foldl_cons, List.foldl_nil, undo T ht]
    | commute n p q i j s t far =>
      simp only [hp, List.foldl_append, List.foldl_cons, List.foldl_nil,
        disjoint_swap T ht i.val j.val s t _ far]
    | braidRelation n p q i j adj =>
      simp only [hp, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← adj, braid_swap T ht]
    | rotate n w c =>
      simp only [hp, List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · intro h x hx i hi
        let y := w.foldl (fun z a => T a.1.val a.2 z) x
        have hy : T c.1.val c.2 y = x := hx
        have hc := h y (by rw [hy])
        have he := constant_step T ht c.1 c.2 y (y 0) hc
        rw [hy] at he
        exact (he i hi).trans (he 0 (Nat.zero_le n)).symm
      · intro h x hx i hi
        have hc := h (T c.1.val c.2 x) (by rw [hx])
        have he := constant_step T ht c.1 (!c.2) _ _ hc
        rw [undo T ht] at he
        exact (he i hi).trans (he 0 (Nat.zero_le n)).symm
    | stabilize n w s =>
      rw [hp, hp]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map, Fin.val_castSucc, Fin.val_last]
      constructor
      · intro h x hx i hi
        obtain ⟨hw, e⟩ := (last_crossing T ht n s x _
          (untouched T ht w x (Nat.lt_succ_self n))).mp hx
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact e.trans (h x hw n le_rfl)
        · exact h x hw i (Nat.le_of_lt_succ hlt)
      · intro h x hx i hi
        let y := Function.update x (n+1) (x n)
        have hy : w.foldl (fun z c => T c.1.val c.2 z) y = y := by
          unfold y
          rw [extend_tuple T ht, hx]
        have he : y (n+1) = y n := by simp [y]
        have hc := h y ((last_crossing T ht n s y _
          (untouched T ht w y (Nat.lt_succ_self n))).mpr ⟨hy, he⟩) i (by omega)
        simpa [y, Function.update_of_ne (show i ≠ n+1 by omega)] using hc

end Crossings

/-- Transport colors along an arbitrary homomorphism, one letter at a time. -/
lemma transport_colors {G K : Type} [Group G] [Group K] (f : G →* K)
    {n : ℕ} (w : Word n) (x : ℕ → G) :
    let T := fun {A : Type} [Group A] (i : ℕ) (s : Bool) (z : ℕ → A) (k : ℕ) =>
      if k = i then (if s then z i * z (i+1) * (z i)⁻¹ else z (i+1))
      else if k = i+1 then (if s then z i else (z (i+1))⁻¹ * z i * z (i+1))
      else z k
    w.foldl (fun y c => T c.1.val c.2 y) (f ∘ x) =
      f ∘ w.foldl (fun y c => T c.1.val c.2 y) x := by
  intro T
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    have step : T c.1.val c.2 (f ∘ x) = f ∘ T c.1.val c.2 x := by
      funext k
      simp only [T, Function.comp_apply]
      split_ifs <;> simp
    rw [List.foldl_cons, List.foldl_cons, step, ih]

theorem main : H1 → H2 → type_of% @OMA.S_wp_unknotting_problem.main := by
  rintro detect ⟨s, l, q, C, d, machine, hC, decideColors⟩
  refine ⟨s, l, q, C, d, machine, hC, ?_⟩
  intro n w
  obtain ⟨t, a, bound, halted, output, spec⟩ := decideColors n w
  refine ⟨t, a, bound, halted, output, spec.trans ?_⟩
  constructor
  · intro ok
    by_contra h
    obtain ⟨G, fin, g, x, hx, i, hi, ne⟩ := detect n w h
    let := Fintype.ofFinite G
    let e := Equiv.permCongrHom (Fintype.equivFin G)
    let f := e.toMonoidHom.comp (MulAction.toPermHom G G)
    have inj : Function.Injective f := e.injective.comp
      (MulAction.toPerm_injective (α := G) (β := G))
    apply ne
    apply inj
    apply ok (Fintype.card G) (f ∘ x) _ i hi
    exact (transport_colors f w x).trans (congrArg (fun y => f ∘ y) hx)
  · intro h m
    let T := fun (i : ℕ) (b : Bool) (x : ℕ → Equiv.Perm (Fin m)) (k : ℕ) =>
      if k = i then (if b then x i * x (i+1) * (x i)⁻¹ else x (i+1))
      else if k = i+1 then (if b then x i else (x (i+1))⁻¹ * x i * x (i+1))
      else x k
    let P : Braid → Prop := fun u =>
      ∀ x, u.2.foldl (fun y c => T c.1.val c.2 y) x = x → ∀ i ≤ u.1, x i = x 0
    apply (invariant T (by intros; rfl) P (by intros; rfl) h).mpr
    intro x _ i hi
    rw [Nat.eq_zero_of_le_zero hi]

end OMA.R_wp_unknotting_problem_R1
