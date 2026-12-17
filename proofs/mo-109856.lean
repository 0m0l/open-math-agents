import OMAStatements.S_mo_109856

namespace OMA.S_mo_109856

open Equiv Equiv.Perm

/-- The power that gives the involution in the nontrivial cyclic subgroups at issue. -/
private def involutionPower {G : Type} [Group G] [DecidableEq G] (g : G) : G :=
  if g ^ 2 = 1 then g else if g ^ 4 = 1 then g ^ 2 else g ^ 4

private lemma involutionPower_map {G K : Type} [Group G] [Group K]
    [DecidableEq G] [DecidableEq K] (f : G →* K) (hf : Function.Injective f) (g : G) :
    f (involutionPower g) = involutionPower (f g) := by
  have h (k : ℕ) : f g ^ k = 1 ↔ g ^ k = 1 := by
    rw [← map_pow, ← f.map_one, hf.eq_iff]
  by_cases h2 : g ^ 2 = 1 <;> by_cases h4 : g ^ 4 = 1 <;>
    simp [involutionPower, h, h2, h4]

private lemma involutionPower_is_power {G : Type} [Group G] [DecidableEq G] (g : G) :
    ∃ k : ℕ, g ^ k = involutionPower g := by
  unfold involutionPower
  split_ifs
  · exact ⟨1, pow_one g⟩
  · exact ⟨2, rfl⟩
  · exact ⟨4, rfl⟩

private lemma disjoint_iff {G K : Type} [Group G] [Group K] [DecidableEq G] [DecidableEq K]
    (t : G) (ht : t ≠ 1) (hp : ∀ g : G, g ≠ 1 → involutionPower g = t)
    (f g : G →* K) (hf : Function.Injective f) (hg : Function.Injective g) :
    f.range ⊓ g.range = ⊥ ↔ f t ≠ g t := by
  constructor
  · intro h he
    have hmem : f t ∈ f.range ⊓ g.range := ⟨⟨t, rfl⟩, ⟨t, he.symm⟩⟩
    rw [h, Subgroup.mem_bot] at hmem
    exact ht (hf (hmem.trans f.map_one.symm))
  · intro h
    apply bot_unique
    intro p hp'
    change p = 1
    by_contra hn
    rcases hp' with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha' : a ≠ 1 := fun he => hn (ha.symm.trans (he ▸ f.map_one))
    have hb' : b ≠ 1 := fun he => hn (hb.symm.trans (he ▸ g.map_one))
    apply h
    calc
      f t = involutionPower p := by rw [← hp a ha', involutionPower_map f hf, ha]
      _ = g t := by rw [← hp b hb', involutionPower_map g hg, hb]

private def regular (B H : Type) [Group H] : H →* Perm (B × H) where
  toFun h := Equiv.prodCongr (Equiv.refl B) (Equiv.mulLeft h)
  map_one' := by ext x <;> simp
  map_mul' a b := by ext x <;> simp [Equiv.Perm.mul_apply, mul_assoc]

private lemma regular_injective {B H : Type} [Group H] (b : B) :
    Function.Injective (regular B H) := by
  intro g h he
  have hh := congrArg (fun f : Perm (B × H) => (f (b, 1)).2) he
  change g * 1 = h * 1 at hh
  simpa only [mul_one] using hh

private lemma involutions_conjugate {α : Type} [Fintype α] [DecidableEq α]
    {σ τ : Perm α} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (he : σ.support = τ.support) :
    IsConj σ τ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hσ' := cycleType_of_pow_prime_eq_one hσ
  have hτ' := cycleType_of_pow_prime_eq_one hτ
  have hs : σ.cycleType.card * 2 = σ.support.card := by
    calc
      _ = (Multiset.replicate σ.cycleType.card 2).sum := by simp [Multiset.sum_replicate]
      _ = σ.cycleType.sum := congrArg Multiset.sum hσ'.symm
      _ = _ := σ.sum_cycleType
  have ht : τ.cycleType.card * 2 = τ.support.card := by
    calc
      _ = (Multiset.replicate τ.cycleType.card 2).sum := by simp [Multiset.sum_replicate]
      _ = τ.cycleType.sum := congrArg Multiset.sum hτ'.symm
      _ = _ := τ.sum_cycleType
  have hc : σ.cycleType.card = τ.cycleType.card := by rw [he] at hs; omega
  exact isConj_iff_cycleType_eq.mpr
    (hσ'.trans ((congrArg (fun k => Multiset.replicate k 2) hc).trans hτ'.symm))

private lemma transfer_embedding {G H α : Type} [Group G] [Group H] [DecidableEq G]
    [Fintype G] [Fintype H] [Fintype α] [DecidableEq α]
    (hcard : Fintype.card G = Fintype.card H) (t : G) (s : H)
    (ht : t ≠ 1) (hs : s ≠ 1) (htwo : t ^ 2 = 1) (hstwo : s ^ 2 = 1)
    (hcentral : ∀ a : G, a * t = t * a)
    (hp : ∀ a : G, a ≠ 1 → involutionPower a = t)
    (f : G →* Perm α) (hf : Function.Injective f) :
    ∃ j : H →* Perm α, Function.Injective j ∧ j s = f t := by
  classical
  letI : MulAction G α := MulAction.compHom α f
  let U : SubMulAction G α :=
    { carrier := {x | f t x ≠ x}
      smul_mem' := by
        intro a x hx h
        apply hx
        apply (f a).injective
        change f a (f t x) = f a x
        rw [← Equiv.Perm.mul_apply, ← f.map_mul, hcentral, f.map_mul, Equiv.Perm.mul_apply]
        exact h }
  have hfree (u : U) : MulAction.stabilizer G u = ⊥ := by
    apply bot_unique
    intro a ha
    change a = 1
    by_contra hne
    have ha' : a • u = u := MulAction.mem_stabilizer_iff.mp ha
    have hfix : f a u.val = u.val := congrArg Subtype.val ha'
    obtain ⟨k, hk⟩ := involutionPower_is_power a
    rw [hp a hne] at hk
    have he := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix k
    rw [← f.map_pow, hk] at he
    exact u.property he
  let O := MulAction.orbitRel.Quotient G U
  let e : O × H ≃ U :=
    (Equiv.prodCongr (Equiv.refl O) (Fintype.equivOfCardEq hcard.symm)).trans
      (MulAction.selfEquivOrbitsQuotientProd hfree).symm
  have hmove : ∃ x : α, f t x ≠ x := by
    by_contra! h
    exact ht (hf (show f t = f 1 from Equiv.ext (by simpa only [f.map_one, Equiv.Perm.one_apply] using h)))
  obtain ⟨x₀, hx₀⟩ := hmove
  let o₀ : O := Quotient.mk'' (⟨x₀, hx₀⟩ : U)
  let r : H →* Perm U := e.permCongrHom.toMonoidHom.comp (regular O H)
  let j₀ : H →* Perm α := (Equiv.Perm.ofSubtype (p := fun x : α => f t x ≠ x)).comp r
  have hj₀ : Function.Injective j₀ :=
    Equiv.Perm.ofSubtype_injective.comp (e.permCongrHom.injective.comp (regular_injective o₀))
  have hnfixed (u : U) : r s u ≠ u := by
    intro he
    change e (regular O H s (e.symm u)) = u at he
    have hh := congrArg Prod.snd (e.injective (he.trans (e.apply_symm_apply u).symm))
    change s * (e.symm u).2 = (e.symm u).2 at hh
    exact hs (mul_right_cancel (hh.trans (one_mul _).symm))
  have hsupport : (j₀ s).support = (f t).support := by
    ext x
    rw [Equiv.Perm.mem_support, Equiv.Perm.mem_support]
    by_cases hx : f t x ≠ x
    · have ha : j₀ s x = ((r s) (⟨x, hx⟩ : U)).val :=
        Equiv.Perm.ofSubtype_apply_of_mem (p := fun x : α => f t x ≠ x) (r s) hx
      exact iff_of_true (fun h => hnfixed ⟨x, hx⟩ (Subtype.ext (ha.symm.trans h))) hx
    · have ha : j₀ s x = x :=
        Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun x : α => f t x ≠ x) (r s) hx
      exact iff_of_false (fun h => h ha) hx
  have hjtwo : (j₀ s) ^ 2 = 1 := by rw [← j₀.map_pow, hstwo, j₀.map_one]
  have hftwo : (f t) ^ 2 = 1 := by rw [← f.map_pow, htwo, f.map_one]
  obtain ⟨c, hc⟩ := isConj_iff.mp (involutions_conjugate hjtwo hftwo hsupport)
  exact ⟨(MulAut.conj c).toMonoidHom.comp j₀, (MulAut.conj c).injective.comp hj₀, hc⟩

private lemma transfer_packing {G H : Type} [Group G] [Group H] [DecidableEq G] [DecidableEq H]
    [Fintype G] [Fintype H]
    (hcard : Fintype.card G = Fintype.card H) (t : G) (s : H)
    (ht : t ≠ 1) (hs : s ≠ 1) (htwo : t ^ 2 = 1) (hstwo : s ^ 2 = 1)
    (hcentral : ∀ a : G, a * t = t * a)
    (hp : ∀ a : G, a ≠ 1 → involutionPower a = t)
    (hq : ∀ a : H, a ≠ 1 → involutionPower a = s)
    {n m : ℕ} (h : HasPacking G n m) : HasPacking H n m := by
  classical
  obtain ⟨f, hf, _, hdisj⟩ := h
  have he i := transfer_embedding hcard t s ht hs htwo hstwo hcentral hp (f i) (hf i)
  choose j hj hjs using he
  have hd : Pairwise (fun i j' => (j i).range ⊓ (j j').range = ⊥) := by
    intro i j' hij
    apply (disjoint_iff s hs hq _ _ (hj i) (hj j')).2
    rw [hjs, hjs]
    exact (disjoint_iff t ht hp _ _ (hf i) (hf j')).1 (hdisj hij)
  refine ⟨j, hj, ?_, hd⟩
  intro i j' heq
  by_contra hne
  have he' : (j i).range ⊓ (j j').range = ⊥ := hd hne
  change (j i).range = (j j').range at heq
  rw [heq, inf_idem] at he'
  have hm : j j' s ∈ (j j').range := ⟨s, rfl⟩
  rw [he', Subgroup.mem_bot] at hm
  exact hs ((hj j') (hm.trans (j j').map_one.symm))

private abbrev CyclicEight := Multiplicative (ZMod 8)
private abbrev QuaternionEight := QuaternionGroup 2

private def cyclicInvolution : CyclicEight := Multiplicative.ofAdd 4
private def quaternionInvolution : QuaternionEight := QuaternionGroup.a 2

private lemma cyclic_properties :
    cyclicInvolution ≠ 1 ∧ cyclicInvolution ^ 2 = 1 ∧
      (∀ a : CyclicEight, a * cyclicInvolution = cyclicInvolution * a) ∧
      (∀ a : CyclicEight, a ≠ 1 → involutionPower a = cyclicInvolution) := by decide

private lemma quaternion_properties :
    quaternionInvolution ≠ 1 ∧ quaternionInvolution ^ 2 = 1 ∧
      (∀ a : QuaternionEight, a * quaternionInvolution = quaternionInvolution * a) ∧
      (∀ a : QuaternionEight, a ≠ 1 → involutionPower a = quaternionInvolution) := by decide

private lemma not_isomorphic : ¬ Nonempty (CyclicEight ≃* QuaternionEight) := by
  rintro ⟨e⟩
  let a : QuaternionEight := QuaternionGroup.a 1
  let b : QuaternionEight := QuaternionGroup.xa 0
  have h : a * b = b * a := e.symm.injective (by rw [e.symm.map_mul, e.symm.map_mul, mul_comm])
  exact (show a * b ≠ b * a by decide) h

end OMA.S_mo_109856

open OMA.S_mo_109856

theorem OMA.solution : type_of% @OMA.S_mo_109856.main := by
  refine ⟨not_isomorphic, ?_⟩
  intro n m
  obtain ⟨hc, hc₂, hcCentral, hcPower⟩ := cyclic_properties
  obtain ⟨hq, hq₂, hqCentral, hqPower⟩ := quaternion_properties
  have hcard : Fintype.card CyclicEight = Fintype.card QuaternionEight := by
    rw [Fintype.card_multiplicative, ZMod.card, QuaternionGroup.card]
  exact ⟨transfer_packing hcard cyclicInvolution quaternionInvolution hc hq hc₂ hq₂
      hcCentral hcPower hqPower,
    transfer_packing hcard.symm quaternionInvolution cyclicInvolution hq hc hq₂ hc₂
      hqCentral hqPower hcPower⟩
