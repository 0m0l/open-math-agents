import OMAStatements.S_mo_508665
open OMA.S_mo_508665
-- Additive maps on a finite group are bijective iff their kernel is trivial; kernels checked by decide +kernel.
-- Counterexample A = B = !![0, 1; 1, e]: bijective, but its square is not.
theorem D (x y z : K) : m x (y + z) = m x y + m x z := by ext <;> simp [m, f, t] <;> ring
theorem I {α} [AddCommGroup α] [Finite α] {g : α → α} (h : ∀ x y, g (x + y) = g x + g y) :
    g.Bijective ↔ ∀ x, g x = 0 → x = 0 :=
  Finite.injective_iff_bijective.symm.trans (injective_iff_map_eq_zero (AddMonoidHom.mk' g h))
theorem J (M) (v w : Fin 2 → K) : act m M (v + w) = act m M v + act m M w := by
  ext1; simp [act, D, Finset.sum_add_distrib]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_508665.main :=
  have h : (act m !![0, 1; 1, e]).Bijective := (I (J _)).2 (by decide +kernel)
  ⟨⟨by decide, by decide +kernel, by decide +kernel, D, fun x hx => (I (D x)).2 (by revert x; decide +kernel)⟩,
    _, _, h, h, mt (I (J _)).1 (by decide +kernel)⟩
