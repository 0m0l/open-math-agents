import OMAStatements.S_mo_257906

open OMA.S_mo_257906

theorem OMA.solution : type_of% @OMA.S_mo_257906.main := by
  intro L N b r trunc
  have recover (t) (ht : IntegralData N b r t) (l : L) (i : ℕ) :
      jump b r l i = (t l i : ℤ) := by
    induction i with
    | zero => rw [jump, (ht.2 l).1]; rfl
    | succ i ih =>
      rw [jump, ih, (ht.2 l).2.2 i]
      omega
  constructor
  · constructor
    · rintro ⟨t, ht, _⟩
      refine ⟨ht.1.subset ?_, fun l => ⟨?_, ?_⟩⟩
      · rintro l ⟨i, h⟩
        by_cases e : t l i = 0
        · exact ⟨i+1, fun hz => h (by simp only [(ht.2 l).2.2 i, e, hz, Nat.add_zero])⟩
        · exact ⟨i, e⟩
      · rw [recover t ht, (ht.2 l).2.1]; rfl
      · intro i
        rw [recover t ht]
        omega
    · rintro ⟨fin, cond⟩
      let t := fun l i => (jump b r l i).toNat
      have val (l i) : (t l i : ℤ) = jump b r l i := Int.toNat_of_nonneg ((cond l).2 i)
      refine ⟨t, ⟨fin.subset ?_, ?_⟩, ?_⟩
      · rintro l ⟨i, hi⟩
        by_contra no
        have same (j) : b l j = r j :=
          Classical.byContradiction fun h => no ⟨j, h⟩
        have eq (j) : jump b r l j = 0 := by
          induction j with
          | zero => rfl
          | succ j ih => rw [jump, same, ih]; omega
        exact hi (by simp [t, eq])
      · intro l
        refine ⟨rfl, by simp [t, (cond l).1], ?_⟩
        intro i
        have eq := val l (i+1)
        rw [jump, ← val l i] at eq
        omega
      · intro u hu
        funext l i
        have e := (recover u hu l i).symm.trans (val l i).symm
        omega
  · constructor
    · intro t ht l i hi
      have e := (ht.2 l).2.2 i
      rw [trunc l i hi] at e
      omega
    intro t ht hr hb
    have sym (l i) (h : i ≤ N+1) : t l i = t l (N+1-i) := by
      induction i with
      | zero => rw [Nat.sub_zero, (ht.2 l).1, (ht.2 l).2.1]
      | succ i ih =>
        have e := (ht.2 l).2.2 i
        rw [hr i (by omega), hb l i (by omega), (ht.2 l).2.2 (N-i),
          ih (by omega), show N+1-i = N-i+1 by omega] at e
        rw [show N+1-(i+1) = N-i by omega]
        omega
    refine ⟨sym, ?_⟩
    intro l m h
    have e := sym l m (by omega)
    rw [show N+1-m = m+1 by omega] at e
    rw [(ht.2 l).2.2 m, ← e]
    omega
