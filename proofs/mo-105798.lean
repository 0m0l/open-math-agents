import OMAStatements.S_mo_105798

open OMA.S_mo_105798

private theorem test {n : ℕ} (P : PairData n) (q : ℕ) :
    Subsingleton (P.R q) ↔ Function.Injective (P.r q) ∧
      (∀ t, t+1 = q → Function.Surjective (P.r t)) := by
  letI := P.xg
  letI := P.yg
  letI := P.rg
  constructor
  · intro h
    constructor
    · intro x y e
      obtain ⟨z,hz⟩ := (P.exX q (x-y)).mp (by rw [map_sub,e,sub_self])
      rw [h.elim z 0, map_zero] at hz
      exact sub_eq_zero.mp hz.symm
    · rintro t rfl y
      exact (P.exY t y).mp (h.elim _ _)
  · rintro ⟨hi,hs⟩
    have zero : ∀ z : P.R q, z = 0 := by
      intro z
      have e : P.i q z = 0 := hi (by rw [map_zero]; exact (P.exX q _).mpr ⟨z,rfl⟩)
      cases q with
      | zero => exact P.start (by rw [e,map_zero])
      | succ t =>
        obtain ⟨y,hy⟩ := (P.exR t z).mp e
        exact hy.symm.trans ((P.exY t y).mpr (hs t rfl y))
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_105798.main := by
  intro n k hk hn P b
  have duality (q j : ℕ) (e : q+j = n) :
      Subsingleton (P.H j) ↔ Subsingleton (P.R q) := by
    rw [show j = n-q by omega]
    let f := P.dual q (by omega)
    exact ⟨fun h => ⟨fun x y => f.injective (h.elim _ _)⟩,
      fun h => ⟨fun x y => f.symm.injective (h.elim _ _)⟩⟩
  constructor
  · constructor
    · intro h
      have a (q : ℕ) (hq : q ≤ b) := (test P q).mp
        ((duality q (n-q) (by omega)).mp (h _ (by omega) (by omega)))
      exact ⟨fun q hq => ⟨(a q (by omega)).1,(a (q+1) (by omega)).2 q rfl⟩,
        (a b le_rfl).1⟩
    · rintro ⟨h,hb⟩ j hj hjn
      apply (duality (n-j) j (by omega)).mpr
      apply (test P _).mpr
      constructor
      · by_cases e : n-j = b
        · rw [e]; exact hb
        · exact (h _ (by omega)).1
      · intro t ht
        exact (h t (by omega)).2
  · rw [duality (b+1) (2*k-2) (by omega),test]
    exact ⟨fun h => ⟨h.2 b rfl,h.1⟩,fun h => ⟨h.2,fun t e => by
      rw [Nat.succ.inj e]; exact h.1⟩⟩
