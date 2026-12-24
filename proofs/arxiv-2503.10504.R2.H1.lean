import OMAReductions.R_arxiv_2503_10504_R2

-- Agent: codex
-- Model: gpt-6.2-astra

open Finset

private theorem binaryLocal (I E : Type) [Fintype I] (k : ℕ) (hk : Even k)
    (s : E → I → ZMod 2) (W : Submodule (ZMod 2) (I → ZMod 2))
    (size : Nat.card W < 2 ^ k) (inW : ∀ e, s e ∈ W)
    (localTest : ∀ T : Finset I, T.card < k → ∃ e, ∀ i ∈ T, s e i = 1) :
    ∃ e, ∀ i, s e i = 1 := by
  classical
  by_contra noGlobal
  let Bad := fun T : Finset I => ¬ ∃ e, ∀ i ∈ T, s e i = 1
  have badUniv : Bad univ := by
    intro h
    obtain ⟨e, he⟩ := h
    exact noGlobal ⟨e, fun i => he i (mem_univ _)⟩
  have ex : ∃ n : ℕ, ∃ T : Finset I, T.card = n ∧ Bad T :=
    ⟨univ.card, univ, rfl, badUniv⟩
  obtain ⟨T, hT, bad⟩ := Nat.find_spec ex
  have kle : k ≤ T.card := by
    by_contra! h
    exact bad (localTest T h)
  have witness (i : T) : ∃ e, ∀ j ∈ T.erase i.val, s e j = 1 := by
    by_contra h
    have le := Nat.find_min' ex (show ∃ U : Finset I, U.card = (T.erase i.val).card ∧ Bad U from
      ⟨T.erase i.val, rfl, h⟩)
    rw [card_erase_of_mem i.property] at le
    have pos := card_pos.mpr (show T.Nonempty from ⟨i.val, i.property⟩)
    omega
  choose e he using witness
  have diag (i : T) : s (e i) i.val = 0 := by
    have ne : s (e i) i.val ≠ 1 := by
      intro eq
      apply bad
      refine ⟨e i, fun j hj => ?_⟩
      by_cases same : j = i.val
      · simpa [same] using eq
      · exact he i j (mem_erase.mpr ⟨same, hj⟩)
    exact (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ ne
  have off (i j : T) (ne : j ≠ i) : s (e i) j.val = 1 :=
    he i j.val (mem_erase.mpr ⟨fun h => ne (Subtype.ext h), j.property⟩)
  obtain ⟨U, hUT, hUk⟩ := exists_subset_card_eq kle
  let d : U → T := fun i => ⟨i.val, hUT i.property⟩
  let v : U → W := fun i => ⟨s (e (d i)), inW _⟩
  have vc (i j : U) : ((v i : W) : I → ZMod 2) j.val = if i = j then 0 else 1 := by
    by_cases h : i = j
    · subst j
      simpa [v, d] using diag (d i)
    · rw [if_neg h]
      exact off (d i) (d j) (fun eq => h (Subtype.ext (congrArg Subtype.val eq).symm))
  let L : (U → ZMod 2) →ₗ[ZMod 2] W :=
    ∑ i : U, (LinearMap.proj i : (U → ZMod 2) →ₗ[ZMod 2] ZMod 2).smulRight (v i)
  have ev (a : U → ZMod 2) (j : U) :
      ((L a : W) : I → ZMod 2) j.val = (∑ i, a i) - a j := by
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [vc]
    have term (i : U) : a i * (if i = j then 0 else 1) = a i - (if i = j then a i else 0) := by
      split_ifs <;> simp_all
    simp_rw [term, Finset.sum_sub_distrib]
    simp
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr (by
    intro a ha
    have all (j : U) : a j = ∑ i, a i := by
      have hz : (∑ i, a i) - a j = 0 := by rw [← ev, ha]; rfl
      exact (sub_eq_zero.mp hz).symm
    have cardU : Fintype.card U = k := by simpa using hUk
    have kzero : (k : ZMod 2) = 0 := by
      obtain ⟨r, hr⟩ := hk
      rw [hr, Nat.cast_add]
      exact (by decide : ∀ z : ZMod 2, z + z = 0) _
    have zero : (∑ i, a i) = 0 := by
      have eq : (∑ i, a i) = (Fintype.card U : ZMod 2) * (∑ i, a i) := by
        calc
          _ = ∑ _i : U, (∑ i, a i) := Finset.sum_congr rfl (fun i _ => all i)
          _ = _ := by simp [nsmul_eq_mul]
      simpa [cardU, kzero] using eq
    funext j
    simpa using (all j).trans zero)
  have card : Nat.card (U → ZMod 2) = 2 ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    congr 1
    simpa using hUk
  have le := Nat.card_le_card_of_injective L inj
  rw [card] at le
  exact (not_le_of_gt size) le

theorem OMA.solution : OMA.R_arxiv_2503_10504_R2.H1 := by
  exact binaryLocal
