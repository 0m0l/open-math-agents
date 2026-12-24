import OMAStatements.S_mo_395180

-- Problem: p-adically completed Hodge-completed de Rham algebra
-- Upstream: statements/mo-395180.lean (declaration OMA.S_mo_395180.main)
-- Credit: @TeranUpchurch

open OMA.S_mo_395180

theorem OMA.solution : type_of% @OMA.S_mo_395180.main := by
  intro A _ p F hF
  let e1 : PadicOfHodge A p F hF ≃+* DoubleLim A p F hF :=
    { toFun := fun y =>
        ⟨fun i n => (y.1 n).1 i,
          ⟨fun i₁ i₂ hi n => (y.1 n).2 i₁ i₂ hi,
           fun i n₁ n₂ hn => y.2 n₁ n₂ hn i⟩⟩
      invFun := fun z =>
        ⟨fun n => ⟨fun i => z.1 i n, fun i₁ i₂ hi => z.2.1 i₁ i₂ hi n⟩,
          fun n₁ n₂ hn i => z.2.2 i n₁ n₂ hn⟩
      left_inv := fun y => by ext n i; rfl
      right_inv := fun z => by ext i n; rfl
      map_mul' := fun x y => by ext i n; rfl
      map_add' := fun x y => by ext i n; rfl }
  let e2 : HodgeOfPadic A p F hF ≃+* DoubleLim A p F hF :=
    { toFun := fun y =>
        ⟨fun i n => (y.1 i).1 n,
          ⟨fun i₁ i₂ hi n => y.2 i₁ i₂ hi n,
           fun i n₁ n₂ hn => (y.1 i).2 n₁ n₂ hn⟩⟩
      invFun := fun z =>
        ⟨fun i => ⟨fun n => z.1 i n, fun n₁ n₂ hn => z.2.2 i n₁ n₂ hn⟩,
          fun i₁ i₂ hi n => z.2.1 i₁ i₂ hi n⟩
      left_inv := fun y => by ext i n; rfl
      right_inv := fun z => by ext i n; rfl
      map_mul' := fun x y => by ext i n; rfl
      map_add' := fun x y => by ext i n; rfl }
  exact ⟨⟨e1.trans e2.symm⟩, ⟨e1⟩, ⟨e2⟩⟩
