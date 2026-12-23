import OMAStatements.S_mo_509648

open OMA.S_mo_509648 Subgroup
open scoped commutatorElement

namespace OMA.P_mo_509648

lemma focal_eq {G : Type*} [Group G] (H : Subgroup G)
    (hm : ∀ g ∉ H, H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥) :
    H.focalSubgroup = ⁅H,H⁆ := by
  apply le_antisymm _ H.commutator_le_focalSubgroup
  rw [focalSubgroup_def, closure_le]
  rintro _ ⟨hc, x, hx, g, rfl⟩
  by_cases hg : g ∈ H
  · exact commutator_mem_commutator hx hg
  · have hy : g * x⁻¹ * g⁻¹ ∈ H := by
      have hh := H.mul_mem (H.inv_mem hx) hc
      simpa [commutatorElement_def, mul_assoc] using hh
    have hz : g * x⁻¹ * g⁻¹ ∈ H ⊓ H.map (MulAut.conj g).toMonoidHom :=
      ⟨hy, ⟨x⁻¹, H.inv_mem hx, rfl⟩⟩
    rw [hm g hg, mem_bot] at hz
    have h1 : x⁻¹ = 1 := (MulAut.conj g).injective (by simpa [MulAut.conj_apply] using hz)
    have h2 : x = 1 := inv_eq_one.mp h1
    simp [h2]

lemma inherited {G : Type*} [Group G] (H K : Subgroup G)
    (hm : ∀ g ∉ H, H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥) :
    ∀ g ∉ H.subgroupOf K,
      H.subgroupOf K ⊓ (H.subgroupOf K).map (MulAut.conj g).toMonoidHom = ⊥ := by
  intro g hg
  apply le_antisymm _ bot_le
  rintro x ⟨hx, y, hy, hxy⟩
  have hz : (x : G) ∈ H ⊓ H.map (MulAut.conj (g : G)).toMonoidHom :=
    ⟨hx, ⟨y, hy, congrArg Subtype.val hxy⟩⟩
  rw [hm g hg, mem_bot] at hz
  exact mem_bot.mpr (Subtype.ext hz)

lemma mem_of_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (hi : ∃ j, H.index = p ^ j)
    {m : ℕ} (hm : ¬ p ∣ m) {x : G} (hx : x ^ m = 1) : x ∈ H := by
  obtain ⟨j,hj⟩ := hi
  have hp : IsPGroup p (G ⧸ H) := IsPGroup.of_card (H.index_eq_card.symm.trans hj)
  apply (QuotientGroup.eq_one_iff x).mp
  apply (hp.powEquiv' hm).injective
  change (x : G ⧸ H) ^ m = (1 : G ⧸ H) ^ m
  rw [← QuotientGroup.mk_pow, hx]
  simp

universe u

lemma aux {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
    ∀ P : Sylow p G,
      (∀ g ∉ (P : Subgroup G), (P : Subgroup G) ⊓
        (P : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊥) →
      ∃ N : Subgroup G, N.Normal ∧ ¬ p ∣ Nat.card N ∧ ∃ i, N.index = p ^ i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn P hm
    let H : Subgroup G := P
    by_cases hb : H = ⊥
    · refine ⟨⊤, inferInstance, ?_, 0, by simp⟩
      have hp := P.not_dvd_index
      change ¬ p ∣ H.index at hp
      rwa [hb, index_bot, ← card_top] at hp
    let K := H.transferFocal.ker
    have hk : ∃ j, K.index = p ^ j := by
      obtain ⟨j,hj⟩ := (P.2.to_quotient H.focalSubgroupOf).exists_card_eq
      exact ⟨j, K.index_eq_card.trans
        ((Nat.card_congr (Subgroup.transferFocal.quotientKerMulEquivQuotientFocalSubroupOf P).toEquiv).trans hj)⟩
    have hc : K ⊓ H = ⁅H,H⁆ :=
      (Subgroup.ker_transferFocal_inf_eq_focalSubgroup P).trans (focal_eq H hm)
    have hproper : K ≠ ⊤ := by
      intro he
      haveI : Nontrivial H := by
        by_contra h
        haveI : Subsingleton H := not_nontrivial_iff_subsingleton.mp h
        exact hb (H.card_le_one_iff_eq_bot.mp (by simp [Nat.card_unique]))
      letI : Group.IsNilpotent H := P.2.isNilpotent
      have hh := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := H)
      have : ⁅H,H⁆ = H := by simpa [he] using hc.symm
      have hmap : (_root_.commutator H).map H.subtype =
          (⊤ : Subgroup H).map H.subtype := by
        calc
          _ = ⁅H,H⁆ := H.map_subtype_commutator
          _ = H := this
          _ = H.subtype.range := H.range_subtype.symm
          _ = _ := H.subtype.range_eq_map
      exact hh.ne (Subgroup.map_subtype_inj.mp hmap)
    have hlt : Nat.card K < n := by
      have hidx : 1 < K.index := K.one_lt_index_of_ne_top hproper
      have hpos : 0 < Nat.card K := Nat.card_pos
      have he := K.card_mul_index
      rw [hn] at he
      nlinarith
    have hdiv : H.relIndex K ∣ H.index := by
      obtain ⟨d,hd⟩ := K.relIndex_dvd_index_of_normal H
      have he : H.relIndex K * K.index = K.relIndex H * H.index := by
        rw [← inf_relIndex_right H K, ← inf_relIndex_left H K,
          relIndex_mul_index inf_le_right, relIndex_mul_index inf_le_left]
      have hpos : 0 < K.relIndex H := Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := K.subgroupOf H))
      refine ⟨d, Nat.mul_left_cancel hpos ?_⟩
      rw [hd] at he
      nlinarith
    let Q : Sylow p K := (P.2.comap_of_injective K.subtype K.subtype_injective).toSylow
      (fun h => P.not_dvd_index (h.trans hdiv))
    obtain ⟨L, hLn, hLp, i, hi⟩ := ih (Nat.card K) hlt K rfl Q (inherited H K hm)
    letI : L.Normal := hLn
    let N := L.map K.subtype
    have hNcard : Nat.card N = Nat.card L := card_map_of_injective K.subtype_injective
    refine ⟨N, ?_, hNcard ▸ hLp, ?_⟩
    · constructor
      rintro x ⟨y, hy, rfl⟩ g
      have hpow : ((y : G) ^ Nat.card L) = 1 :=
        congrArg (fun z : L => ((z : K) : G)) (pow_card_eq_one' (x := (⟨y,hy⟩ : L)))
      have hz : (g * (y : G) * g⁻¹) ^ Nat.card L = 1 := by
        change (MulAut.conj g (y : G)) ^ Nat.card L = 1
        rw [← map_pow, hpow, map_one]
      have hzk := mem_of_pow K hk hLp hz
      let z : K := ⟨_,hzk⟩
      have hzl : z ∈ L := mem_of_pow L ⟨i,hi⟩ hLp (Subtype.ext hz)
      exact ⟨z,hzl,rfl⟩
    · obtain ⟨j,hj⟩ := hk
      exact ⟨i+j, by rw [show N.index = L.index * K.index from index_map_subtype L, hi, hj, pow_add]⟩

end OMA.P_mo_509648

theorem OMA.solution : type_of% @OMA.S_mo_509648.main := by
  intro p hp G _ _ P hm
  obtain ⟨N,hN,hNp,i,hi⟩ := OMA.P_mo_509648.aux (Nat.card G) G rfl P hm
  obtain ⟨j,hj⟩ := P.2.exists_card_eq
  have hpc : (Nat.card P).Coprime (Nat.card N) := by
    rw [hj]
    exact (hp.out.coprime_pow_of_not_dvd hNp).symm
  have hd1 : N.index ∣ Nat.card P := by
    rw [hi]
    exact P.pow_dvd_card_of_pow_dvd_card (hi ▸ N.index_dvd_card)
  have hd2 : Nat.card P ∣ N.index :=
    hpc.dvd_of_dvd_mul_left (N.card_mul_index ▸ P.1.card_subgroup_dvd_card)
  have he : N.index = Nat.card P := Nat.dvd_antisymm hd1 hd2
  exact ⟨N,hN,isComplement'_of_coprime (by rw [← he, N.card_mul_index]) hpc.symm,hNp⟩
