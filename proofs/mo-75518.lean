import OMAStatements.S_mo_75518

open OMA.S_mo_75518

open LinearMap

private theorem twistedTrace {K G V : Type} [Field K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (nz : (Fintype.card G : K) ≠ 0) (r : G →* Module.End K V)
    (T : Module.End K V) (ht : ∀ x ∈ fixed r, T x ∈ fixed r) :
    trace K _ (T.restrict ht) =
      (Fintype.card G : K)⁻¹ * ∑ g : G, trace K V (T * r g) := by
  let A : Module.End K V := (Fintype.card G : K)⁻¹ • ∑ g, r g
  have inv (x : V) : A x ∈ fixed r := by
    intro g
    have eq : r g * A = A := by
      unfold A
      rw [mul_smul_comm,Finset.mul_sum]
      simp_rw [← map_mul]
      rw [show (∑ h : G, r (g * h)) = ∑ h, r h from
        Equiv.sum_comp (Equiv.mulLeft g) r]
    exact DFunLike.congr_fun eq x
  have onFixed (x : V) (hx : x ∈ fixed r) : A x = x := by
    change ∀ g, r g x = x at hx
    simp [A,LinearMap.sum_apply,hx,← Nat.cast_smul_eq_nsmul K,smul_smul,nz]
  let p := A.codRestrict (fixed r) inv
  let j := T.comp (fixed r).subtype
  have e : T.restrict ht = p.comp j := by
    ext x
    exact (onFixed (T x.val) (ht _ x.property)).symm
  rw [e,trace_comp_comm']
  change trace K V (T * A) = _
  unfold A
  rw [mul_smul_comm,Finset.mul_sum,map_smul,map_sum,smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_75518.main := by
  intro K G E O _ _ _ _ _ _ _ _ _ nz r s T U ht hu
  rw [twistedTrace nz r T ht,twistedTrace nz s U hu,Finset.sum_sub_distrib,mul_sub]
