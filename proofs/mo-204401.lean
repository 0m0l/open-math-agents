import OMAStatements.S_mo_204401

open OMA.S_mo_204401
open Matrix

private abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)
private def D : M := !![2, 0; 0, 1]
private def U : M := !![2, 1; 0, 1]
private def B : M := !![0, 0; 1, 0]
private def T : Subalgebra (ZMod 3) M :=
  Matrix.blockTriangularSubalgebra (ZMod 3) (ZMod 3) (id : Fin 2 → Fin 2)

private theorem dT : D ∈ T := by
  change Matrix.BlockTriangular D (id : Fin 2 → Fin 2)
  intro i j h
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem uT : U ∈ T := by
  change Matrix.BlockTriangular U (id : Fin 2 → Fin 2)
  intro i j h
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private def dd : Tˣ :=
  ⟨⟨D, dT⟩, ⟨D, dT⟩, Subtype.ext (by change D * D = 1; decide),
    Subtype.ext (by change D * D = 1; decide)⟩

private def uu : Tˣ :=
  ⟨⟨U, uT⟩, ⟨U, uT⟩, Subtype.ext (by change U * U = 1; decide),
    Subtype.ext (by change U * U = 1; decide)⟩

private def f : Tˣ →* GL (Fin 2) (ZMod 3) := Units.map T.val.toMonoidHom
private def G : Subgroup (GL (Fin 2) (ZMod 3)) := f.range
private def S : Set M := (fun g : GL (Fin 2) (ZMod 3) => (g : M)) '' (G : Set _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem commB : ∀ X : M, D * X = X * D → U * X = X * U → X * B = B * X := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204401.main) := by
  intro h
  have he : Algebra.adjoin (ZMod 3) S =
      Subalgebra.centralizer (ZMod 3) (Subalgebra.centralizer (ZMod 3) S : Set M) :=
    h (ZMod 3) 2 G
  have hST : S ⊆ T := by
    rintro _ ⟨g, hg, rfl⟩
    change g ∈ f.range at hg
    rcases hg with ⟨v, rfl⟩
    exact v.val.property
  have hD : D ∈ S := ⟨f dd, ⟨dd, rfl⟩, rfl⟩
  have hU : U ∈ S := ⟨f uu, ⟨uu, rfl⟩, rfl⟩
  have hB : B ∈ Subalgebra.centralizer (ZMod 3)
      (Subalgebra.centralizer (ZMod 3) S : Set M) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro X hX
    have hx := (Subalgebra.mem_centralizer_iff (ZMod 3)).mp hX
    exact commB X (hx D hD) (hx U hU)
  have hBT : B ∈ T := Algebra.adjoin_le hST (he ▸ hB)
  change Matrix.BlockTriangular B (id : Fin 2 → Fin 2) at hBT
  have hb := hBT (i := 1) (j := 0) (by decide)
  exact (by decide : ¬ B 1 0 = 0) hb
