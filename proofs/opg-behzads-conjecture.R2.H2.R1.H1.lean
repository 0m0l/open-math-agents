import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1

-- Credit: @Oceanswave
/-!
# Total colouring for graphs with `|V| ≤ Δ + 1`

Proves `opg-behzads-conjecture.R2.H2.R1.H1`: choosing the odd modulus
`m ∈ {Δ + 1, Δ + 2}` and an injection `idx : V → Fin m`, coloring each vertex `v` by
`2 * idx v mod m` and each edge `{u, v}` by `(idx u + idx v) mod m` yields a valid total
coloring in `Δ + 2` colors.
-/

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H2_R1.H1 := by
  intro V _ G _ hΔ hV
  let m : ℕ := if (G.maxDegree + 1) % 2 = 1 then G.maxDegree + 1 else G.maxDegree + 2
  have ⟨z9, z8, z4, z10⟩ :
      m % 2 = 1 ∧ m ≤ G.maxDegree + 2 ∧ 0 < m ∧ Fintype.card V ≤ m := by
    dsimp only [m]
    split_ifs <;> omega
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let z0 : V → ℕ := fun v ↦ (e v : ℕ)
  have z3 (v : V) : z0 v < m := lt_of_lt_of_le (e v).isLt z10
  have z6 : Function.Injective z0 := fun u v h ↦ e.injective (Fin.ext h)
  have z7 {u v : V} (h : Nat.ModEq m (z0 u) (z0 v)) : u=v :=
    z6 (h.eq_of_lt_of_lt (z3 _) (z3 _))
  let cv : V → Fin (G.maxDegree + 2) :=
    fun v ↦ ⟨(2 * z0 v) % m, lt_of_lt_of_le (Nat.mod_lt _ z4) z8⟩
  let f : { g : V → V → Fin (G.maxDegree + 2) // ∀ a b, g a b = g b a } :=
    ⟨fun u v ↦ ⟨(z0 u + z0 v) % m, lt_of_lt_of_le (Nat.mod_lt _ z4) z8⟩,
      fun u v ↦ Fin.ext (congrArg (· % m) (Nat.add_comm (z0 u) (z0 v)))⟩
  let ce : G.edgeSet → Fin (G.maxDegree + 2) := fun edge ↦ Sym2.lift f edge.1
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v z5 z2
    have z1 : (2 * z0 u) % m = (2 * z0 v) % m := congrArg Fin.val z2
    exact z5.ne (z7 (Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr z9)) z1))
  · rintro ⟨e₁, z11⟩ ⟨e₂, z15⟩ z12 ⟨v, z13, z14⟩ z2
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp z13
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp z14
    have z1 : (z0 v + z0 u) % m = (z0 v + z0 w) % m := by
      simpa only [ce, f, Sym2.lift_mk] using congrArg Fin.val z2
    have z16 : u=w := z7 (Nat.ModEq.add_left_cancel' (z0 v) z1)
    subst w
    exact z12 rfl
  · rintro ⟨e₁, z11⟩ v hv z2
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have z5 : G.Adj v u := G.mem_edgeSet.mp z11
    have z1 : (z0 v + z0 u) % m = (2 * z0 v) % m := by
      simpa only [ce, cv, f, Sym2.lift_mk] using congrArg Fin.val z2
    rw [two_mul] at z1
    exact z5.ne (z7 (Nat.ModEq.add_left_cancel' (z0 v) z1)).symm
