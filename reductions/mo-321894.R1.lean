import OMAStatements.S_mo_321894

namespace OMA.R_mo_321894_R1

open OMA.S_mo_321894 (BInf braidRels σ sh shiftedConj Term LDEq eval IsFreeQuot)
open scoped Function

-- Credit: @bigdegenenergy.
/-- The involutory collapse has a fixed certificate at the identity: the two
terms differ in the free LD algebra but agree when the first generator square dies. -/
def H1 : Prop :=
  let v := Term.var
  let w := Term.op v v
  let s := Term.op (Term.op v w) w
  let t := Term.op (Term.op w v) w
  ¬ LDEq s t ∧
    ∀ N : Subgroup BInf, N.Normal → (∀ x ∈ N, sh x ∈ N) →
      σ 0 ^ 2 ∈ N → (eval 1 s)⁻¹ * eval 1 t ∈ N

/-- Search for a single nonidentity braid in the square closure `P`. In the
normal closure `K` of its shifts, the finite certificate must survive, and any
non-LD collision in a fiber of the involutory quotient must force the first
square to die. Pairs in different fibers need not be tested since `K ≤ P`. -/
def H2 : Prop :=
  let v := Term.var
  let w := Term.op v v
  let s := Term.op (Term.op v w) w
  let t := Term.op (Term.op w v) w
  let P := Subgroup.normalClosure (Set.range fun i : ℕ => σ i ^ 2)
  ∃ g : BInf, g ≠ 1 ∧ g ∈ P ∧
    let K := Subgroup.normalClosure (Set.range fun n : ℕ => ((sh : BInf → BInf)^[n]) g)
    (eval 1 s)⁻¹ * eval 1 t ∉ K ∧
      ∀ (x : BInf) (a b : Term), ¬ LDEq a b →
        (eval x a)⁻¹ * eval x b ∈ P → (eval x a)⁻¹ * eval x b ∈ K → σ 0 ^ 2 ∈ K

theorem shift_generator (i : ℕ) : sh (σ i) = σ (i + 1) := by
  unfold sh σ
  exact PresentedGroup.toGroup.of _

private theorem braid_zero : σ 0 * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 := by
  apply eq_of_mul_inv_eq_one
  have h : FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ ∈ braidRels :=
    Or.inl ⟨0, rfl⟩
  simpa only [σ, PresentedGroup.of, map_mul, map_inv] using PresentedGroup.one_of_mem h

private theorem ld_sound {α : Type} (m : α → α → α) (x : α)
    (hm : ∀ a b c, m a (m b c) = m (m a b) (m a c)) {s t : Term}
    (h : LDEq s t) : Term.rec (motive := fun _ => α) x (fun _ _ u v => m u v) s =
      Term.rec (motive := fun _ => α) x (fun _ _ u v => m u v) t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr _ _ ih₁ ih₂ => exact congrArg₂ m ih₁ ih₂
  | ld _ _ _ => exact hm _ _ _

/-- The special case is unconditional; no separation hypothesis is used. -/
theorem involutory_obstruction : H1 := by
  change ¬ LDEq _ _ ∧ _
  refine ⟨?_, ?_⟩
  · -- The Laver table on four elements, numbered zero through three.
    let m : Fin 4 → Fin 4 → Fin 4 :=
      ![![1, 3, 1, 3], ![2, 3, 2, 3], ![3, 3, 3, 3], ![0, 1, 2, 3]]
    have hm : ∀ a b c, m a (m b c) = m (m a b) (m a c) := by decide
    intro h
    have he := ld_sound m 0 hm h
    change (1 : Fin 4) = 3 at he
    exact (by decide : (1 : Fin 4) ≠ 3) he
  · intro N hN hshift ha
    letI : N.Normal := hN
    let q : BInf →* BInf ⧸ N := QuotientGroup.mk' N
    let a := q (σ 0)
    let b := q (σ 1)
    let c := q (σ 2)
    let v := Term.var
    let w := Term.op v v
    let s := Term.op (Term.op v w) w
    let t := Term.op (Term.op w v) w
    have hb : σ 1 ^ 2 ∈ N := by
      simpa only [map_pow, shift_generator] using hshift _ ha
    have hc : σ 2 ^ 2 ∈ N := by
      simpa only [map_pow, shift_generator] using hshift _ hb
    have hsquare (i : ℕ) (hi : σ i ^ 2 ∈ N) : q (σ i) * q (σ i) = 1 := by
      rw [← map_mul, ← pow_two]
      exact (QuotientGroup.eq_one_iff _).2 hi
    have haa : a * a = 1 := hsquare 0 ha
    have hbb : b * b = 1 := hsquare 1 hb
    have hcc : c * c = 1 := hsquare 2 hc
    have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
    have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
    have hbaba : b * a * b = a * b * a := by
      simpa only [a, b, map_mul] using (congrArg q braid_zero).symm
    have hs : q (eval 1 s) = a * c := calc
      q (eval 1 s) = b * a * b * a * (c * b)⁻¹ := by
        simp only [s, w, v, eval, shiftedConj, map_one, inv_one, one_mul,
          mul_one, map_mul, map_inv, shift_generator, a, b, c]
      _ = a * (b * ((a * a) * (b * c))) := by
        rw [mul_inv_rev, hbi, hci, hbaba]
        simp only [mul_assoc]
      _ = a * c := by rw [haa, one_mul, ← mul_assoc b b c, hbb, one_mul]
    have ht : q (eval 1 t) = a * c := calc
      q (eval 1 t) = a * a * b⁻¹ * b * a * (b * b * c⁻¹)⁻¹ := by
        simp only [t, w, v, eval, shiftedConj, map_one, inv_one, one_mul,
          mul_one, map_mul, map_inv, shift_generator, a, b, c]
      _ = a * c := by rw [haa, hbb, one_mul, inv_mul_cancel, one_mul, one_mul, inv_inv]
    apply (QuotientGroup.eq_one_iff _).1
    change q ((eval 1 s)⁻¹ * eval 1 t) = 1
    rw [map_mul, map_inv, hs, ht, inv_mul_cancel]

private theorem closure_shift {S : Set BInf} (hS : ∀ z ∈ S, sh z ∈ S) :
    ∀ z ∈ Subgroup.normalClosure S, sh z ∈ Subgroup.normalClosure S := by
  let P := Subgroup.normalClosure S
  letI : (P.comap sh).Normal := Subgroup.Normal.comap (H := P) inferInstance sh
  have hle : P ≤ P.comap sh := Subgroup.normalClosure_le_normal (by
    intro z hz
    exact Subgroup.subset_normalClosure (hS z hz))
  exact fun z hz => hle hz

/- Every nontrivial normal subgroup of the classical braid group has a nonidentity
pure element: the permutation of a nonidentity braid has finite order, and
braid groups are torsion-free, so a suitable positive power is nonidentity and
pure. The pure braid subgroup is the normal closure of the generator squares.
Thus the search in H2 does not discard any possible positive solution: take
such an element of a hypothetical witness and use the closure of its shifts,
which is contained in the witness. The proof below needs neither of these
classical facts, only the explicit square-closure test in H2. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_321894.main := by
  intro h₁ h₂
  obtain ⟨g, hg, hgP, hcert, htest⟩ := h₂
  let P := Subgroup.normalClosure (Set.range fun i : ℕ => σ i ^ 2)
  let K := Subgroup.normalClosure (Set.range fun n : ℕ => ((sh : BInf → BInf)^[n]) g)
  have hPshift : ∀ z ∈ P, sh z ∈ P := by
    apply closure_shift
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, by rw [map_pow, shift_generator]⟩
  have hKshift : ∀ z ∈ K, sh z ∈ K := by
    apply closure_shift
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' (sh : BInf → BInf) n g⟩
  have hKP : K ≤ P := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact hgP
    | succ n ih =>
      change ((sh : BInf → BInf)^[n + 1]) g ∈ P
      rw [Function.iterate_succ_apply']
      exact hPshift _ ih
  have hgne : K ≠ ⊥ := by
    intro he
    apply hg
    apply Subgroup.mem_bot.mp
    rw [← he]
    exact Subgroup.subset_normalClosure ⟨0, rfl⟩
  have hnormal : K.Normal := inferInstance
  have hsurvives : σ 0 ^ 2 ∉ K := fun ha => hcert (h₁.2 K hnormal hKshift ha)
  refine ⟨K, hnormal, hgne, hKshift, ?_⟩
  intro x a b hab
  by_contra hbad
  exact hsurvives (htest x a b hbad (hKP hab) hab)

end OMA.R_mo_321894_R1
