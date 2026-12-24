import OMAStatements.S_mo_319134
import Mathlib

namespace OMA_H_S
open scoped Topology

theorem key {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {M : Type*} [AddCommGroup M] [DistribMulAction G M]
    (P : Subgroup G → Prop) (Ptop : P ⊤) (Pinf : ∀ a b, P a → P b → P (a ⊓ b))
    (n : ℕ) (f : (Fin (n + 2) → G) → M)
    (eq : ∀ g h, f (fun i => g * h i) = g • f h)
    (lc : ∀ h : Fin (n + 2) → G, ∃ N : Subgroup G, P N ∧ N.Normal ∧ IsOpen (N : Set G) ∧ ∀ u : Fin (n + 2) → G, (∀ i, u i ∈ N) → f (fun i => h i * u i) = f h)
    (coc : ∀ h : Fin (n + 3) → G, ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • f (i.removeNth h) = 0) :
    ∃ N : Subgroup G, P N ∧ N.Normal ∧ IsOpen (N : Set G) ∧ ∃ b : (Fin (n + 1) → G) → M, 0 < Nat.card (G ⧸ N) ∧
      (∀ g h, b (fun i => g * h i) = g • b h) ∧
      (∀ h : Fin (n + 1) → G, ∀ u : Fin (n + 1) → G, (∀ i, u i ∈ N) → b (fun i => h i * u i) = b h) ∧
      (∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = Nat.card (G ⧸ N) • f h) := by
  classical
  choose N hP hN hO hc using lc
  let U : (Fin (n + 2) → G) → Set (Fin (n + 2) → G) := fun h => {x | ∀ i, (h i)⁻¹ * x i ∈ N h}
  have Uo : ∀ h, IsOpen (U h) := fun h => by
    have : U h = ⋂ i, (fun x : Fin (n+2) → G => (h i)⁻¹ * x i) ⁻¹' (N h : Set G) := by
      ext x; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i => (hO h).preimage (continuous_const.mul (continuous_apply i))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U Uo (fun x _ => Set.mem_iUnion.mpr ⟨x, fun i => by simp⟩)
  have big : ∀ s : Finset (Fin (n + 2) → G), ∃ W : Subgroup G, P W ∧ W.Normal ∧ IsOpen (W : Set G) ∧ ∀ h ∈ s, W ≤ N h := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨⊤, Ptop, inferInstance, by simp, by simp⟩
    | insert a s _ ih =>
      obtain ⟨W, w1, w2, w3, w4⟩ := ih
      have := hN a
      refine ⟨N a ⊓ W, Pinf _ _ (hP a) w1, inferInstance, ?_, ?_⟩
      · rw [Subgroup.coe_inf]; exact (hO a).inter w3
      · intro h hh
        rcases Finset.mem_insert.mp hh with rfl | hh
        · exact inf_le_left
        · exact inf_le_right.trans (w4 h hh)
  obtain ⟨W, w1, w2, w3, w4⟩ := big t
  have inv : ∀ h u : Fin (n + 2) → G, (∀ i, u i ∈ W) → f (fun i => h i * u i) = f h := by
    intro h u hu
    have := ht (Set.mem_univ h)
    simp only [Set.mem_iUnion] at this
    obtain ⟨a, ha, hx⟩ := this
    have e1 := hc a (fun i => (a i)⁻¹ * h i) hx
    have e2 := hc a (fun i => (a i)⁻¹ * h i * u i) (fun i => mul_mem (hx i) (w4 a ha (hu i)))
    simp only [mul_assoc, mul_inv_cancel_left] at e1 e2
    rw [e1, e2]
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen W w3
  have : Fintype (G ⧸ W) := Fintype.ofFinite _
  let b : (Fin (n + 1) → G) → M := fun h => ∑ q : G ⧸ W, f (Fin.cons q.out h)
  have rep : ∀ (x y : G) (h : Fin (n+1) → G), (QuotientGroup.mk x : G ⧸ W) = QuotientGroup.mk y → f (Fin.cons x h) = f (Fin.cons y h) := by
    intro x y h e
    rw [QuotientGroup.eq] at e
    have := inv (Fin.cons x h) (Fin.cons (x⁻¹ * y) (fun _ => 1)) (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using e
      · simp)
    rw [← this]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  refine ⟨W, w1, w2, w3, b, Nat.card_pos, ?_, ?_, ?_⟩
  · intro g h
    simp only [b]
    rw [Finset.smul_sum]
    symm
    refine Fintype.sum_equiv (MulAction.toPerm (QuotientGroup.mk g : G ⧸ W)) _ _ (fun q => ?_)
    rw [← eq]
    have e : (fun i => g * (Fin.cons q.out h : Fin (n+2) → G) i) = Fin.cons (g * q.out) (fun i => g * h i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [e]
    apply rep
    rw [QuotientGroup.out_eq', MulAction.toPerm_apply, smul_eq_mul, QuotientGroup.mk_mul, QuotientGroup.out_eq']
  · intro h u hu
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have := inv (Fin.cons q.out h) (Fin.cons 1 u) (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hu j)
    rw [← this]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  · intro h
    have step : ∀ x : G, f h = ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • f (Fin.cons x (j.removeNth h)) := by
      intro x
      have := coc (Fin.cons x h)
      rw [Fin.sum_univ_succ] at this
      have e0 : (0 : Fin (n+3)).removeNth (Fin.cons x h : Fin (n+3) → G) = h := by
        funext i; simp [Fin.removeNth]
      have es : ∀ j : Fin (n+2), (j.succ).removeNth (Fin.cons x h : Fin (n+3) → G) = Fin.cons x (j.removeNth h) := by
        intro j
        funext i
        refine Fin.cases ?_ (fun l => ?_) i
        · simp [Fin.removeNth]
        · simp [Fin.removeNth, Fin.succ_succAbove_succ]
      simp only [e0, es, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at this
      exact add_neg_eq_zero.mp this
    simp only [b, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun (q : G ⧸ W) _ => (step q.out).symm), Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_319134.main := by
  intro G _ _ _ _ _ M _ _ isCocycle isCochain
  have gen : ∀ (n : ℕ) (f : (Fin (n + 2) → G) → M), isCocycle (n + 1) f → ∃ (k : ℕ) (b : (Fin (n + 1) → G) → M), 0 < k ∧ isCochain n b ∧ ∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = k • f h := by
    intro n f hf
    obtain ⟨N, -, hN, hO, b, hk, b1, b2, b3⟩ := OMA_H_S.key (fun _ => True) trivial (fun _ _ _ _ => trivial) n f hf.1
      (fun h => by
        obtain ⟨N, a, b, c⟩ := hf.2.1 h
        exact ⟨N, trivial, a, b, c⟩) hf.2.2
    exact ⟨_, b, hk, ⟨b1, fun h => ⟨N, hN, hO, b2 h⟩⟩, b3⟩
  refine ⟨gen, ?_, ?_⟩
  · intro div n f hf
    obtain ⟨k, b, hk, hb, e⟩ := gen n f hf
    choose d hd hu using fun m => div k hk m
    let D : M →+ M := AddMonoidHom.mk' d (fun x y => (hu (x+y) (d x + d y) (by simp only [smul_add, hd])).symm)
    have Dg : ∀ (g : G) (m : M), D (g • m) = g • D m := fun g m =>
      (hu (g • m) (g • d m) (by simp only [← smul_comm g k, hd])).symm
    refine ⟨fun h => D (b h), ⟨fun g h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · show D (b _) = g • D (b h)
      rw [hb.1, Dg]
    · obtain ⟨N, a, c, r⟩ := hb.2 h
      exact ⟨N, a, c, fun u hu => congrArg D (r u hu)⟩
    · simp only [← map_zsmul, ← map_sum]
      rw [e]
      exact (hu (k • f h) (f h) rfl).symm
  · intro K _ n f eq lc coc
    letI : DistribMulAction (SeparableClosure K ≃ₐ[K] SeparableClosure K) (Additive (SeparableClosure K)ˣ) :=
      { smul := fun g m => Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (Additive.toMul m))
        one_smul := fun _ => by apply Additive.toMul.injective; ext; rfl
        mul_smul := fun _ _ _ => by apply Additive.toMul.injective; ext; rfl
        smul_zero := fun g => by
          apply Additive.toMul.injective
          exact map_one (Units.map g.toRingEquiv.toRingHom.toMonoidHom)
        smul_add := fun g x y => by
          apply Additive.toMul.injective
          exact map_mul (Units.map g.toRingEquiv.toRingHom.toMonoidHom) x.toMul y.toMul }
    obtain ⟨N, ⟨L, hL⟩, hN, hO, b, hk, b1, b2, b3⟩ := OMA_H_S.key (G := SeparableClosure K ≃ₐ[K] SeparableClosure K)
      (M := Additive (SeparableClosure K)ˣ)
      (fun N => ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K), L.fixingSubgroup ≤ N)
      ⟨⊥, le_top⟩
      (fun a b ⟨L1, h1⟩ ⟨L2, h2⟩ => ⟨L1 ⊔ L2, le_inf
        (le_trans (IntermediateField.fixingSubgroup_le (show L1.toIntermediateField ≤ (L1 ⊔ L2).toIntermediateField from (le_sup_left : L1 ≤ L1 ⊔ L2))) h1)
        (le_trans (IntermediateField.fixingSubgroup_le (show L2.toIntermediateField ≤ (L1 ⊔ L2).toIntermediateField from (le_sup_right : L2 ≤ L1 ⊔ L2))) h2)⟩)
      n f eq
      (fun h => by
        obtain ⟨L, hL⟩ := lc h
        exact ⟨L.fixingSubgroup, ⟨L, le_rfl⟩, inferInstance, IntermediateField.fixingSubgroup_isOpen L.toIntermediateField, hL⟩)
      coc
    refine ⟨_, b, hk, b1, fun h => ⟨L, fun u hu => b2 h u (fun i => hL (hu i))⟩, b3, fun _ => ?_⟩
    have : Subsingleton (SeparableClosure K ≃ₐ[K] SeparableClosure K) := ⟨fun x y => by
      ext z
      obtain ⟨w, rfl⟩ := IsSepClosed.algebraMap_surjective K (SeparableClosure K) z
      simp⟩
    have : Subsingleton ((SeparableClosure K ≃ₐ[K] SeparableClosure K) ⧸ N) := Quotient.instSubsingletonQuotient _
    exact Nat.card_of_subsingleton (1 : (SeparableClosure K ≃ₐ[K] SeparableClosure K) ⧸ N)
