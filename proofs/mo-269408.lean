import OMAStatements.S_mo_269408

open OMA.S_mo_269408 OMA.S_mo_269408.PG

theorem le_iff' (x y : PG) :
    le x y ↔ (∀ i, ¬ le y (x.mL i)) ∧ (∀ j, ¬ le (y.mR j) x) := by
  unfold le
  rw [Sym2.GameAdd.recursion_eq]

theorem le_mk (xl xr yl yr : Type) (xL : xl → PG) (xR : xr → PG) (yL : yl → PG) (yR : yr → PG) :
    le (mk xl xr xL xR) (mk yl yr yL yR) ↔
      (∀ i, ¬ le (mk yl yr yL yR) (xL i)) ∧ (∀ j, ¬ le (yR j) (mk xl xr xL xR)) :=
  le_iff' _ _

theorem add_mk (xl xr yl yr : Type) (xL : xl → PG) (xR : xr → PG) (yL : yl → PG) (yR : yr → PG) :
    add (mk xl xr xL xR) (mk yl yr yL yR) =
      mk (xl ⊕ yl) (xr ⊕ yr)
        (Sum.elim (fun i => add (xL i) (mk yl yr yL yR)) (fun j => add (mk xl xr xL xR) (yL j)))
        (Sum.elim (fun i => add (xR i) (mk yl yr yL yR)) (fun j => add (mk xl xr xL xR) (yR j))) := rfl

theorem neg_mk (α β : Type) (L : α → PG) (R : β → PG) :
    neg (mk α β L R) = mk β α (fun j => neg (R j)) (fun i => neg (L i)) := rfl


theorem t1 : ¬ le PG.G PG.zero := by
  simp [PG.G, PG.A, PG.B, PG.four_star, PG.nat, PG.star, PG.zero, le_mk, add_mk, neg_mk]

theorem t2 : ¬ le PG.zero PG.G := by
  simp [PG.G, PG.A, PG.B, PG.four_star, PG.nat, PG.star, PG.zero, le_mk, add_mk, neg_mk]

theorem t3 : ¬ le PG.G PG.star := by
  simp [PG.G, PG.A, PG.B, PG.four_star, PG.nat, PG.star, PG.zero, le_mk, add_mk, neg_mk]

theorem t4 : ¬ le PG.star PG.G := by
  simp [PG.G, PG.A, PG.B, PG.four_star, PG.nat, PG.star, PG.zero, le_mk, add_mk, neg_mk]

theorem t5 : le PG.G (add PG.up PG.up) := by
  simp [PG.G, PG.A, PG.B, PG.four_star, PG.up, PG.nat, PG.star, PG.zero, le_mk, add_mk, neg_mk]

theorem t6 : ¬ le (add PG.up PG.up) PG.G := by
  simp [PG.G, PG.A, PG.B, PG.four_star, PG.up, PG.nat, PG.star, PG.zero, le_mk, add_mk, neg_mk]

set_option maxHeartbeats 8000000 in
theorem t7a : le PG.G PG.C := by
  simp [PG.G, PG.A, PG.B, PG.C, PG.four_star, PG.eight_star, PG.nat, PG.star, PG.zero, le_mk, add_mk, neg_mk]

set_option maxHeartbeats 8000000 in
theorem t7b : le PG.C PG.G := by
  simp [PG.G, PG.A, PG.B, PG.C, PG.four_star, PG.eight_star, PG.nat, PG.star, PG.zero, le_mk, add_mk, neg_mk]

theorem OMA.solution : type_of% @OMA.S_mo_269408.main :=
  ⟨⟨t7a, t7b⟩, t1, t2, t3, t4, t5, t6⟩
