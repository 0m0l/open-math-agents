import OMAReductions.R_mo_242299_R2_H1_R1
import Mathlib

/-
Intervals in finite p-groups versus subgroups of an elementary abelian group.

For every finite p-group `G` and every subgroup `H` of index `p ^ k` there is an injective,
index-preserving map from the interval `[H, G]` into the additive subgroups of an elementary
abelian group `V` of order `p ^ k` (`V` is built as an iterated product with `ZMod p`).
Hence the interval has at most as many elements as `Multiplicative V` has subgroups.
The hypotheses on normality, minimal transitivity and repeated indices are not needed.

Induction on `k`. For the step choose a normal subgroup `M` of index `p` containing `H`.
A subgroup `K` in the interval with `K ≤ M` goes to `f K × 0`, where `f` is the map for `[H, M]`.
A subgroup `K` not below `M` is determined by `K ⊓ M` and by the coset of `K ⊓ M` in `M` that
contains `t⁻¹ * x` for the elements `x` of `K` in the coset `t * M` (`t` a fixed element outside
`M`); it goes to the subgroup of all `(w, s)` with `w - s • v` in `f (K ⊓ M)`, where the class of
`v` encodes that coset. These subgroups have index `[V : f (K ⊓ M)] = [M : K ⊓ M] = [G : K]`.
-/

namespace OMA242299

section Prod

variable {p : ℕ} {V : Type} [AddCommGroup V]

lemma prod_bot_inj {U U' : AddSubgroup V}
    (h : U.prod (⊥ : AddSubgroup (ZMod p)) = U'.prod ⊥) : U = U' := by
  ext w
  have := SetLike.ext_iff.mp h (w, 0)
  simpa [AddSubgroup.mem_prod] using this

lemma index_prod_bot (U : AddSubgroup V) :
    (U.prod (⊥ : AddSubgroup (ZMod p))).index = U.index * p := by
  rw [AddSubgroup.index_prod, AddSubgroup.index_bot, Nat.card_zmod]

end Prod

section Eside

variable {p : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- The surjective homomorphism sending `(w, s)` to `w - s • v`. -/
def shear (v : V) : V × ZMod p →+ V :=
  AddMonoidHom.fst V (ZMod p) -
    (LinearMap.toSpanSingleton (ZMod p) V v).toAddMonoidHom.comp (AddMonoidHom.snd V (ZMod p))

lemma shear_apply (v : V) (x : V × ZMod p) : shear v x = x.1 - x.2 • v := rfl

lemma shear_surjective (v : V) : Function.Surjective (shear (p := p) v) := fun w =>
  ⟨(w, 0), by simp [shear_apply]⟩

/-- The subgroup of all `(w, s)` with `w - s • v ∈ U`. -/
def Psi (U : AddSubgroup V) (v : V) : AddSubgroup (V × ZMod p) := U.comap (shear v)

lemma mem_Psi {U : AddSubgroup V} {v : V} {x : V × ZMod p} :
    x ∈ Psi U v ↔ x.1 - x.2 • v ∈ U := Iff.rfl

lemma index_Psi (U : AddSubgroup V) (v : V) : (Psi (p := p) U v).index = U.index :=
  AddSubgroup.index_comap_of_surjective U (shear_surjective v)

lemma Psi_inj {U U' : AddSubgroup V} {v v' : V} (h : Psi (p := p) U v = Psi U' v') :
    U = U' ∧ v - v' ∈ U' := by
  constructor
  · ext w
    have := SetLike.ext_iff.mp h (w, 0)
    simpa [mem_Psi] using this
  · have : ((v, 1) : V × ZMod p) ∈ Psi U v := by simp [mem_Psi]
    rw [h] at this
    simpa [mem_Psi] using this

lemma prod_ne_Psi [Fact p.Prime] (U U' : AddSubgroup V) (v : V) :
    U.prod (⊥ : AddSubgroup (ZMod p)) ≠ Psi U' v := by
  intro h
  have : ((v, 1) : V × ZMod p) ∈ Psi U' v := by simp [mem_Psi]
  rw [← h, AddSubgroup.mem_prod] at this
  exact one_ne_zero (AddSubgroup.mem_bot.mp this.2)

end Eside

section Gside

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

lemma exists_zpow_inv_mul_mem (M : Subgroup G) [M.Normal] (hM : M.index = p) {x : G}
    (hx : x ∉ M) (y : G) : ∃ i : ℤ, (x ^ i)⁻¹ * y ∈ M := by
  have hx1 : (x : G ⧸ M) ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff x).mp h)
  have hy : (y : G ⧸ M) ∈ Subgroup.zpowers (x : G ⧸ M) := mem_zpowers_of_prime_card hM hx1
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hy
  refine ⟨i, ?_⟩
  rw [← QuotientGroup.eq, QuotientGroup.mk_zpow]
  exact hi

lemma le_of_common (M : Subgroup G) [M.Normal] (hM : M.index = p) {K₁ K₂ : Subgroup G} {x : G}
    (hx1 : x ∈ K₁) (hx2 : x ∈ K₂) (hxM : x ∉ M) (h : ∀ y ∈ K₁, y ∈ M → y ∈ K₂) : K₁ ≤ K₂ := by
  intro y hy
  obtain ⟨i, hi⟩ := exists_zpow_inv_mul_mem M hM hxM y
  have h1 : (x ^ i)⁻¹ * y ∈ K₂ := h _ (K₁.mul_mem (K₁.inv_mem (K₁.zpow_mem hx1 i)) hy) hi
  have h2 : y = x ^ i * ((x ^ i)⁻¹ * y) := by group
  rw [h2]
  exact K₂.mul_mem (K₂.zpow_mem hx2 i) h1

lemma relIndex_eq_index_of_not_le (M : Subgroup G) [M.Normal] (hM : M.index = p)
    (K : Subgroup G) (hK : ¬ K ≤ M) : K.relIndex M = K.index := by
  have hp : p.Prime := Fact.out
  have h1 : M.relIndex K = p := by
    have hd : M.relIndex K ∣ p := hM ▸ Subgroup.relIndex_dvd_index_of_normal M K
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · exact absurd (Subgroup.relIndex_eq_one.mp h) hK
    · exact h
  have h2 : (K ⊓ M).relIndex K * K.index = (K ⊓ M).index :=
    Subgroup.relIndex_mul_index inf_le_left
  have h3 : (K ⊓ M).relIndex M * M.index = (K ⊓ M).index :=
    Subgroup.relIndex_mul_index inf_le_right
  rw [Subgroup.inf_relIndex_left, h1] at h2
  rw [Subgroup.inf_relIndex_right, hM] at h3
  have h4 : p * K.index = p * K.relIndex M := by rw [h2, ← h3, mul_comm]
  exact (Nat.eq_of_mul_eq_mul_left hp.pos h4).symm

lemma exists_transfer {M : Type} [Group M] [Finite M] {V : Type} [AddCommGroup V] [Finite V]
    (K : Subgroup M) (U : AddSubgroup V) (h : U.index = K.index) :
    ∃ e : M → V, ∀ m₁ m₂ : M, e m₁ - e m₂ ∈ U → m₁⁻¹ * m₂ ∈ K := by
  obtain ⟨ι⟩ : Nonempty (M ⧸ K ≃ V ⧸ U) := Finite.card_eq.mp h.symm
  refine ⟨fun m => (ι (m : M ⧸ K)).out, fun m₁ m₂ hm => ?_⟩
  have h1 : (((ι (m₁ : M ⧸ K)).out : V) : V ⧸ U) = (((ι (m₂ : M ⧸ K)).out : V) : V ⧸ U) := by
    rw [QuotientAddGroup.eq]
    have := U.neg_mem hm
    rwa [neg_sub, sub_eq_neg_add] at this
  rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at h1
  exact QuotientGroup.eq.mp (ι.injective h1)

lemma exists_normal_index_prime [Finite G] (hG : IsPGroup p G) (H : Subgroup G) {k : ℕ}
    (hH : H.index = p ^ (k + 1)) : ∃ M : Subgroup G, M.Normal ∧ M.index = p ∧ H ≤ M := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, hN⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
  have h1 : p ^ a * p ^ (k + 1) = p ^ N := by
    rw [← ha, ← hH, ← hN]
    exact H.card_mul_index
  have h2 : a + (k + 1) = N := Nat.pow_right_injective hp.two_le (by
    show p ^ (a + (k + 1)) = p ^ N
    rw [pow_add]
    exact h1)
  obtain ⟨M, hMc, hHM⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := N - 1)
    (by rw [hN]; exact pow_dvd_pow p (Nat.sub_le N 1)) H ha (by omega)
  have hMi : M.index = p := by
    have h3 := M.card_mul_index
    rw [hMc, hN] at h3
    have h4 : p ^ (N - 1) * p = p ^ N := by
      rw [← pow_succ]
      congr 1
      omega
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (h3.trans h4.symm)
  refine ⟨M, Subgroup.normal_of_index_eq_minFac_card ?_, hMi, hHM⟩
  rw [hMi, hN, Nat.Prime.pow_minFac hp (by omega)]

lemma step {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Finite G]
    (M : Subgroup G) [M.Normal] (hM : M.index = p) (H : Subgroup G)
    (f : {K : Subgroup M // H.subgroupOf M ≤ K} → AddSubgroup V) (hf : Function.Injective f)
    (hfi : ∀ K, (f K).index = K.val.index) :
    ∃ F : {K : Subgroup G // H ≤ K} → AddSubgroup (V × ZMod p),
      Function.Injective F ∧ ∀ K, (F K).index = K.val.index := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨t, ht⟩ : ∃ t : G, t ∉ M := by
    by_contra hcon
    have h0 : M = ⊤ :=
      (Subgroup.eq_top_iff' M).mpr fun x => by_contra fun hx => hcon ⟨x, hx⟩
    rw [h0, Subgroup.index_top] at hM
    exact hp.one_lt.ne hM
  choose e he using fun K' : {K : Subgroup M // H.subgroupOf M ≤ K} =>
    exists_transfer K'.val (f K') (hfi K')
  have hc : ∀ K : Subgroup G, ¬ K ≤ M → ∃ m : M, t * (m : G) ∈ K := by
    intro K hK
    obtain ⟨x, hxK, hxM⟩ := SetLike.not_le_iff_exists.mp hK
    obtain ⟨i, hi⟩ := exists_zpow_inv_mul_mem M hM hxM t
    refine ⟨⟨t⁻¹ * x ^ i, ?_⟩, ?_⟩
    · have := M.inv_mem hi
      rwa [mul_inv_rev, inv_inv] at this
    · simpa using K.zpow_mem hxK i
  choose c hc' using hc
  let sub : {K : Subgroup G // H ≤ K} → {K : Subgroup M // H.subgroupOf M ≤ K} :=
    fun K => ⟨K.val.subgroupOf M, Subgroup.subgroupOf_mono M K.property⟩
  refine ⟨fun K => if h : K.val ≤ M then (f (sub K)).prod ⊥
    else Psi (f (sub K)) (e (sub K) (c K.val h)), ?_, ?_⟩
  · intro K₁ K₂ hK
    by_cases h1 : K₁.val ≤ M <;> by_cases h2 : K₂.val ≤ M
    · simp only [dif_pos h1, dif_pos h2] at hK
      have h3 : K₁.val.subgroupOf M = K₂.val.subgroupOf M :=
        congrArg Subtype.val (hf (prod_bot_inj hK))
      rw [Subgroup.subgroupOf_inj, inf_eq_left.mpr h1, inf_eq_left.mpr h2] at h3
      exact Subtype.ext h3
    · simp only [dif_pos h1, dif_neg h2] at hK
      exact absurd hK (prod_ne_Psi _ _ _)
    · simp only [dif_neg h1, dif_pos h2] at hK
      exact absurd hK.symm (prod_ne_Psi _ _ _)
    · simp only [dif_neg h1, dif_neg h2] at hK
      obtain ⟨hU, hv⟩ := Psi_inj hK
      have hs : sub K₁ = sub K₂ := hf hU
      rw [hs] at hv
      have hm : ((c K₁.val h1 : G))⁻¹ * (c K₂.val h2 : G) ∈ K₂.val := he (sub K₂) _ _ hv
      have hinf : K₁.val ⊓ M = K₂.val ⊓ M :=
        Subgroup.subgroupOf_inj.mp (congrArg Subtype.val hs)
      have hx1 : t * (c K₁.val h1 : G) ∈ K₁.val := hc' K₁.val h1
      have hx2 : t * (c K₁.val h1 : G) ∈ K₂.val := by
        have h6 := K₂.val.mul_mem (hc' K₂.val h2) (K₂.val.inv_mem hm)
        simpa [mul_assoc] using h6
      have hxM : t * (c K₁.val h1 : G) ∉ M := fun h =>
        ht (by simpa using M.mul_mem h (M.inv_mem (c K₁.val h1).2))
      apply Subtype.ext
      apply le_antisymm
      · refine le_of_common M hM hx1 hx2 hxM (fun y hy hyM => ?_)
        have h7 : y ∈ K₁.val ⊓ M := ⟨hy, hyM⟩
        rw [hinf] at h7
        exact h7.1
      · refine le_of_common M hM hx2 hx1 hxM (fun y hy hyM => ?_)
        have h7 : y ∈ K₂.val ⊓ M := ⟨hy, hyM⟩
        rw [← hinf] at h7
        exact h7.1
  · intro K
    by_cases h : K.val ≤ M
    · simp only [dif_pos h]
      rw [index_prod_bot, hfi, ← hM]
      exact Subgroup.relIndex_mul_index h
    · simp only [dif_neg h]
      rw [index_Psi, hfi]
      exact relIndex_eq_index_of_not_le M hM K.val h

theorem key (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V), Nat.card V = p ^ k ∧
      ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), IsPGroup p G → H.index = p ^ k →
        ∃ f : {K : Subgroup G // H ≤ K} → AddSubgroup V,
          Function.Injective f ∧ ∀ K, (f K).index = K.val.index := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, by simp, ?_⟩
    intro G _ _ H _ hH
    have hH' : H = ⊤ := Subgroup.index_eq_one.mp (by simpa using hH)
    have htop : ∀ K : {K : Subgroup G // H ≤ K}, K.val = ⊤ := fun K =>
      top_unique (hH' ▸ K.property)
    refine ⟨fun _ => ⊤, fun K₁ K₂ _ => Subtype.ext ((htop K₁).trans (htop K₂).symm), fun K => ?_⟩
    rw [htop K, Subgroup.index_top, AddSubgroup.index_top]
  | succ k ih =>
    obtain ⟨V, _, _, hV, ih⟩ := ih
    have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ hp.ne_zero)
    refine ⟨V × ZMod p, inferInstance, inferInstance, ?_, ?_⟩
    · rw [Nat.card_prod, hV, Nat.card_zmod, pow_succ]
    intro G _ _ H hG hH
    obtain ⟨M, hMn, hMi, hHM⟩ := exists_normal_index_prime hG H hH
    have := hMn
    have hH' : (H.subgroupOf M).index = p ^ k := by
      have h1 : H.relIndex M * M.index = H.index := Subgroup.relIndex_mul_index hHM
      rw [hMi, hH, pow_succ] at h1
      exact Nat.eq_of_mul_eq_mul_right hp.pos h1
    obtain ⟨f, hf, hfi⟩ := ih M (H.subgroupOf M) (hG.to_subgroup M) hH'
    exact step M hMi H f hf hfi

end Gside

end OMA242299

theorem OMA.solution : OMA.R_mo_242299_R2_H1_R1.H1 := by
  intro p hp G _ _ H hG _ _ _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hG.index H
  obtain ⟨V, _, _, hV, hall⟩ := OMA242299.key p k
  obtain ⟨f, hf, _⟩ := hall G H hG hk
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; exact pow_ne_zero _ hp.ne_zero)
  refine ⟨Multiplicative V, inferInstance, ?_, ?_⟩
  · rw [hk, ← hV]
    exact Nat.card_congr Multiplicative.toAdd
  · calc Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (AddSubgroup V) :=
        Nat.card_le_card_of_injective f hf
      _ = Nat.card (Subgroup (Multiplicative V)) := Nat.card_congr AddSubgroup.toSubgroup.toEquiv
