import OMAStatements.S_arxiv_2012_03279

namespace OMA.P_arxiv_2012_03279

open OMA.S_arxiv_2012_03279

private abbrev V := Fin 5 → ℤ

/-- The simple reflection at vertex `i` replaces coordinate `i` by its negative
plus the sum of the neighboring coordinates. -/
private def reflect (i : Fin 5) (v : V) : V :=
  Function.update v i (![v 1, v 0 + v 2 + v 3, v 1 + v 3, v 1 + v 2 + v 4, v 3] i - v i)

private lemma reflect_involutive (i : Fin 5) : Function.Involutive (reflect i) := by
  intro v
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [reflect, Function.update, Fin.ext_iff]

private def reflection (i : Fin 5) : Equiv.Perm V :=
  (reflect_involutive i).toPerm (reflect i)

private lemma reflection_apply (i : Fin 5) (v : V) : reflection i v = reflect i v := rfl

private lemma reflection_sq (i : Fin 5) : reflection i ^ 2 = 1 := by
  apply Equiv.ext
  intro v
  simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, reflection_apply] using
    reflect_involutive i v

private def reflectionAction : CoverPresentation →* Equiv.Perm V :=
  PresentedGroup.toGroup (f := reflection) (by
    intro r hr
    rcases hr with (⟨i, rfl⟩ | ⟨⟨i, j⟩, hp, rfl⟩) | ⟨⟨i, j⟩, hp, rfl⟩
    · simpa only [map_pow, FreeGroup.lift_apply_of] using reflection_sq i
    · simp only [Finset.mem_coe, edges, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hp
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      rcases hp with h | h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := h <;>
        apply Equiv.ext <;> intro v <;> funext k <;> fin_cases k <;>
        simp [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, reflection_apply,
          reflect, Function.update, Fin.ext_iff] <;> ring
    · simp only [Finset.mem_coe, nonedges, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hp
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      rcases hp with h | h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := h <;>
        apply Equiv.ext <;> intro v <;> funext k <;> fin_cases k <;>
        simp [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, reflection_apply,
          reflect, Function.update, Fin.ext_iff])

private abbrev generator (i : Fin 5) : CoverPresentation := PresentedGroup.of i

private lemma monodromy_generator (i : Fin 5) : monodromy (generator i) = transposition i :=
  PresentedGroup.toGroup.of _

private lemma reflectionAction_generator (i : Fin 5) :
    reflectionAction (generator i) = reflection i :=
  PresentedGroup.toGroup.of _

/-- In the monodromy action, `s 1` and `s 2 * s 3 * s 2` are disjoint transpositions. -/
private def forkWord {G : Type*} [Monoid G] (s : Fin 5 → G) : G :=
  (s 1 * s 2 * s 3 * s 2) ^ 2

private lemma kernel_noncommutative : ∃ a b : monodromy.ker, a * b ≠ b * a := by
  let x := forkWord generator
  let y := generator 0 * x * (generator 0)⁻¹
  have hx : monodromy x = 1 := by
    simp only [x, forkWord, map_pow, map_mul, monodromy_generator]
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  have hy : monodromy y = 1 := by simp [y, hx]
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
  intro heq
  -- The two products have different first coordinates on the first basis vector.
  have h := congrArg (fun z : monodromy.ker => reflectionAction z.1 ![1, 0, 0, 0, 0] 0) heq
  simp only [Subgroup.coe_mul, x, y, forkWord, map_mul, map_pow, map_inv,
    reflectionAction_generator] at h
  change (-3 : ℤ) = 21 at h
  norm_num at h

end OMA.P_arxiv_2012_03279

open OMA.P_arxiv_2012_03279 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_03279.main) := by
  rintro ⟨_, ⟨e⟩⟩
  obtain ⟨a, b, hab⟩ := kernel_noncommutative
  apply hab
  apply e.injective
  rw [map_mul, map_mul, mul_comm (e a) (e b)]
