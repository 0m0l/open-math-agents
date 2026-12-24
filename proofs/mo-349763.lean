import OMAStatements.S_mo_349763
import Mathlib

-- Problem: mo-349763
-- Upstream: https://mathoverflow.net/questions/349763
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_349763.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ M r f hf NZ E P N
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨i, hi⟩
      exact ⟨⟨i.castAdd r, by simpa [P] using hi⟩, ⟨i.castAdd r, by simpa [N] using hi⟩⟩
    · rintro x y ⟨u, hu⟩
      have e : x = fun i => (u : K) * y i := funext hu
      refine ⟨⟨u, ?_⟩, ⟨u, ?_⟩⟩
      · intro i
        cases i using Fin.addCases <;> simp [P, e, hf]
      · intro i
        cases i using Fin.addCases <;> simp [N, hu]
    · rintro x y ⟨u, hu⟩
      exact ⟨u, fun i => by simpa [P] using hu (i.castAdd r)⟩
    · rintro x y ⟨u, hu⟩
      exact ⟨u, fun i => by simpa [N] using hu (i.castAdd r)⟩
    · intro x y
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨⟨u, fun i => by simpa [P, N] using hu (i.castAdd r)⟩,
          fun j => by simpa [P, N] using hu (Fin.natAdd (M+1) j)⟩
      · rintro ⟨⟨u, hu⟩, hz⟩
        refine ⟨u, fun i => ?_⟩
        cases i using Fin.addCases <;> simp [P, N, hu, hz]
  · intro R _ J r f h F
    have gen (x : R) : x ∈ J ↔ ∃ c : Fin r → R, ∑ j, c j * f j = x := by
      rw [h]
      apply exists_congr
      intro c
      have e := List.sum_toFinset (fun j => c j * f j) (List.nodup_finRange r)
      rw [List.toFinset_finRange, List.sum_eq_foldl, List.foldl_map] at e
      rw [e]
    refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
    · let A := Subring.closure
        (Set.range (fun a : R => (a, a)) ∪ Set.range (fun j : Fin r => (f j, (0 : R))))
      have diag (a : R) : (a,a) ∈ A := Subring.subset_closure (Or.inl ⟨a,rfl⟩)
      rintro ⟨a,b⟩ hab
      change Ideal.Quotient.mk J a = Ideal.Quotient.mk J b at hab
      obtain ⟨c,hc⟩ := (gen _).mp (Ideal.Quotient.eq.mp hab)
      have hs : (∑ j, (c j * f j, (0 : R))) ∈ A := by
        apply A.sum_mem
        intro j _
        have hj : (f j, (0 : R)) ∈ A := Subring.subset_closure (Or.inr ⟨j,rfl⟩)
        simpa using A.mul_mem (diag (c j)) hj
      have he : (∑ j, (c j * f j, (0 : R))) + (b,b) = (a,b) := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum, hc]
      exact he ▸ A.add_mem hs (diag b)
    · apply Subring.closure_le.mpr
      rintro _ (⟨a,rfl⟩ | ⟨j,rfl⟩)
      · rfl
      · change Ideal.Quotient.mk J (f j) = Ideal.Quotient.mk J 0
        rw [Ideal.Quotient.eq, sub_zero, gen]
        exact ⟨fun i => if i = j then 1 else 0, by simp [ite_mul]⟩
    · intro T _ α β he
      refine ⟨(α.prod β).codRestrict F (fun t => DFunLike.congr_fun he t),
        fun _ => ⟨rfl,rfl⟩, ?_⟩
      intro γ hγ
      apply RingHom.ext
      intro t
      exact Subtype.ext (Prod.ext (hγ t).1 (hγ t).2)
    · intro S _ I φ hφ
      refine ⟨fun p => ⟨(φ p.val.1, φ p.val.2), ?_⟩, fun _ => rfl⟩
      apply Ideal.Quotient.eq.mpr
      exact (map_sub φ _ _).symm ▸ hφ _ (Ideal.Quotient.eq.mp p.property)
  · intro D _ deg x y d e hd he hx hy
    constructor
    · simp [map_nsmul, hx, hy, mul_comm]
    constructor
    · rintro ⟨a,b,ha,_,hab⟩
      have eq : a * d = b * e := by
        have h := congrArg deg hab
        simp only [map_nsmul, hx, hy, nsmul_eq_mul, Int.ofNat_eq_natCast] at h
        exact_mod_cast h
      refine ⟨a, ha, ?_⟩
      rw [smul_sub, sub_eq_zero, smul_comm a e, hab, smul_smul, smul_smul, eq, mul_comm e b]
    · rintro ⟨m,hm,h⟩
      rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at h
      exact ⟨m*e,m*d,Nat.mul_pos hm he,Nat.mul_pos hm hd,h⟩
