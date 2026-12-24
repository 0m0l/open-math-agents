import OMAStatements.S_mo_471764

namespace OMA.S_mo_471764

variable {R : Type*} [Ring R]

private theorem right_mul_mem {I : RightIdeal R} {x : R} (hx : x ∈ I) (r : R) :
    x * r ∈ I :=
  I.smul_mem (MulOpposite.op r) hx

private theorem largest {P : ℕ → Prop} {N : ℕ} (hex : ∃ n, P n)
    (hbound : ∀ n, P n → n ≤ N) : ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := hex
  exact ⟨Nat.findGreatest P N, Nat.findGreatest_spec (hbound n hn) hn,
    fun k hk => Nat.le_findGreatest (hbound k hk) hk⟩

private def UniformIdeal (U : RightIdeal R) : Prop :=
  ∀ ⦃L M : RightIdeal R⦄, L ≤ U → M ≤ U → L ≠ ⊥ → M ≠ ⊥ → ¬Disjoint L M

private theorem exists_uniform (hfin : FiniteRightUniformDimension R)
    {K : RightIdeal R} (hK : K ≠ ⊥) :
    ∃ U : RightIdeal R, U ≤ K ∧ U ≠ ⊥ ∧ UniformIdeal U := by
  classical
  obtain ⟨N, hN⟩ := hfin
  let P (n : ℕ) := ∃ s : Finset (RightIdeal R), s.card = n ∧ s.SupIndep id ∧
    (∀ J ∈ s, J ≠ ⊥) ∧ s.sup id ≤ K
  have hP1 : P 1 := by
    exact ⟨{K}, by simp, Finset.supIndep_singleton K id, by simpa using hK, by simp⟩
  obtain ⟨m, ⟨s, hsCard, hs, hsNonzero, hsBelow⟩, hmax⟩ :=
    largest (P := P) ⟨1, hP1⟩ (N := N) (by
      rintro n ⟨s, rfl, hIndep, hNonzero, _⟩
      exact hN s hIndep hNonzero)
  have hsPos : 0 < s.card := hsCard.symm ▸ hmax 1 hP1
  obtain ⟨U, hU⟩ := Finset.card_pos.mp hsPos
  refine ⟨U, (Finset.le_sup (f := id) hU).trans hsBelow, hsNonzero U hU, ?_⟩
  intro L M hLU hMU hL hM hLM
  have hne : L ≠ M := by
    rintro rfl
    exact hL (disjoint_self.mp hLM)
  let T := s.erase U
  let pair : Finset (RightIdeal R) := {L, M}
  have hTSub : T ⊆ s := Finset.erase_subset _ _
  have hUT : Disjoint U (T.sup id) := (Finset.supIndep_iff_disjoint_erase.mp hs) U hU
  have hpSup : pair.sup id = L ⊔ M := by simp [pair, Finset.sup_insert]
  have hpBelow : pair.sup id ≤ U := hpSup.symm ▸ sup_le hLU hMU
  have hpT : Disjoint (pair.sup id) (T.sup id) := hUT.mono_left hpBelow
  have hp : pair.SupIndep id := (Finset.supIndep_pair hne).mpr hLM
  have hpNonzero : ∀ J ∈ pair, J ≠ ⊥ := by
    intro J hJ
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl <;> assumption
  have hsets : Disjoint pair T := Finset.disjoint_left.mpr (by
    intro J hJ hJT
    exact hpNonzero J hJ (disjoint_self.mp (hpT.mono (Finset.le_sup (f := id) hJ)
      (Finset.le_sup (f := id) hJT))))
  have hpCard : pair.card = 2 := by simp [pair, hne]
  have hnewCard : (pair ∪ T).card = m + 1 := by
    rw [Finset.card_union_of_disjoint hsets, hpCard]
    have hTCard : T.card = s.card - 1 := Finset.card_erase_of_mem hU
    omega
  have hnew : P (m + 1) := by
    refine ⟨pair ∪ T, hnewCard, hp.union (hs.subset hTSub) hpT, ?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_union.mp hJ with hj | hj
      · exact hpNonzero J hj
      · exact hsNonzero J (hTSub hj)
    · rw [Finset.sup_union]
      exact sup_le (hpBelow.trans ((Finset.le_sup (f := id) hU).trans hsBelow))
        ((Finset.sup_mono hTSub).trans hsBelow)
  exact Nat.not_succ_le_self m (hmax _ hnew)

private theorem exists_square_ne_zero
    (hsemi : ∀ y : R, (∀ r : R, y * r * y = 0) → y = 0)
    {U : RightIdeal R} (hU : U ≠ ⊥) : ∃ z ∈ U, z * z ≠ 0 := by
  by_contra! hsquare
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff U).mp hU
  apply hx0 (hsemi x ?_)
  intro r
  have hxr := right_mul_mem hx r
  have h := hsquare (x + x * r) (U.add_mem hx hxr)
  simpa only [add_mul, mul_add, ← mul_assoc x x r, hsquare x hx,
    hsquare (x * r) hxr, zero_mul, add_zero, zero_add] using h

private theorem uniform_kernel_trivial (hns : RightNonsingular R)
    {U : RightIdeal R} (hU : UniformIdeal U) {z : R} (hz : z ∈ U) (hzz : z * z ≠ 0) :
    U ⊓ rightAnnihilator z = ⊥ := by
  let K := U ⊓ rightAnnihilator z
  change K = ⊥
  by_contra hK
  apply hzz (hns (z * z) ?_)
  let f : R →ₗ[Rᵐᵒᵖ] R :=
    { toFun := fun x => z * x
      map_add' := mul_add z
      map_smul' := fun c x => (mul_assoc z x c.unop).symm }
  intro J hJ
  by_cases hmap : J.map f = ⊥
  · have hle : J ≤ rightAnnihilator (z * z) ⊓ J := by
      intro x hx
      have hfx : f x ∈ J.map f := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hmap, Submodule.mem_bot] at hfx
      refine ⟨?_, hx⟩
      change (z * z) * x = 0
      rw [mul_assoc]
      change z * f x = 0
      rw [hfx, mul_zero]
    intro hinf
    exact hJ (le_antisymm (hinf ▸ hle) bot_le)
  · have hmapBelow : J.map f ≤ U := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hv
      exact right_mul_mem hz x
    have hmeet : K ⊓ J.map f ≠ ⊥ := fun heq =>
      hU inf_le_left hmapBelow hK hmap (disjoint_iff.mpr heq)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hmeet
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv.2
    refine (Submodule.ne_bot_iff _).mpr ⟨x, ⟨?_, hx⟩, ?_⟩
    · exact (mul_assoc z z x).trans hv.1.2
    · intro hzero
      exact hv0 (by simp [hzero])

end OMA.S_mo_471764

open OMA.S_mo_471764

theorem OMA.solution : type_of% @OMA.S_mo_471764.main := by
  classical
  intro R _ hsemi hns hfin I _
  obtain ⟨N, hN⟩ := hfin
  let P (n : ℕ) := ∃ s : Finset (RightIdeal R), s.card = n ∧ s.SupIndep id ∧
    (∀ J ∈ s, J ≠ ⊥) ∧ s.sup id ≤ I ∧
    ∃ y ∈ s.sup id, (∀ x ∈ s.sup id, y * x = 0 → x = 0)
  have hP0 : P 0 := by
    refine ⟨∅, by simp, Finset.supIndep_empty id, by simp, by simp, 0, by simp, ?_⟩
    simp
  obtain ⟨m, ⟨s, hsCard, hs, hsNonzero, hsBelow, y, hy, hyKer⟩, hmax⟩ :=
    largest (P := P) ⟨0, hP0⟩ (N := N) (by
      rintro n ⟨s, rfl, hIndep, hNonzero, _⟩
      exact hN s hIndep hNonzero)
  let K := I ⊓ rightAnnihilator y
  by_cases hK : K = ⊥
  · exact ⟨y, hsBelow hy, hK⟩
  obtain ⟨U, hUK, hU, hUniform⟩ := exists_uniform ⟨N, hN⟩ hK
  obtain ⟨z, hz, hzz⟩ := exists_square_ne_zero hsemi hU
  have hzKer := uniform_kernel_trivial hns hUniform hz hzz
  have hdis : Disjoint U (s.sup id) := Submodule.disjoint_def.mpr (by
    intro x hxU hxS
    exact hyKer x hxS (hUK hxU).2)
  have hfresh : U ∉ s := fun h =>
    hU (disjoint_self.mp (hdis.mono_right (Finset.le_sup (f := id) h)))
  have hnew : P (m + 1) := by
    refine ⟨insert U s, by rw [Finset.card_insert_of_notMem hfresh, hsCard],
      hs.insert hdis, ?_, ?_, y + z, ?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ
      · exact hU
      · exact hsNonzero J hJ
    · rw [Finset.sup_insert]
      exact sup_le (hUK.trans inf_le_left) hsBelow
    · rw [Finset.sup_insert]
      exact Submodule.mem_sup.mpr ⟨z, hz, y, hy, add_comm z y⟩
    · rw [Finset.sup_insert, sup_comm]
      intro x hx hx0
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      have hyw : y * w = 0 := (hUK hw).2
      rw [add_mul, mul_add y, hyw, add_zero] at hx0
      have hyvU : y * v ∈ U := by
        rw [eq_neg_of_add_eq_zero_left hx0]
        exact U.neg_mem (right_mul_mem hz (v + w))
      have hyv : y * v = 0 :=
        Submodule.disjoint_def.mp hdis _ hyvU (right_mul_mem hy v)
      have hv0 := hyKer v hv hyv
      subst v
      simp only [mul_zero, zero_add] at hx0 ⊢
      have hwm : w ∈ U ⊓ rightAnnihilator z := ⟨hw, hx0⟩
      exact (Submodule.eq_bot_iff _).mp hzKer w hwm
  exact (Nat.not_succ_le_self m (hmax _ hnew)).elim
