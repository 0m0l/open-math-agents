import OMAStatements.S_mo_508996

-- Credit: @Mythmaker28

/-! An integer-weight certificate for a positive answer to MO-508996.
H1 asks only for subgroup incidence data and intersections with three
involution classes. H2 is the exact subgroup-counting identity for all finite
groups, including ordered triples with repeated classes. -/
namespace OMA.R_mo_508996_R1
open scoped BigOperators Classical
open OMA.S_mo_508996

private theorem isolateTop {G : Type} [Group G] [Fintype (Subgroup G)]
    (w c : Subgroup G → ℤ)
    (hw : ∀ K : Subgroup G, (∑ H : Subgroup G, if K ≤ H then w H else 0) =
       if K = ⊤ then 1 else 0) :
    (∑ H : Subgroup G, w H * ∑ K : Subgroup G, if K ≤ H then c K else 0) = c ⊤ := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ K : Subgroup G, (∑ H : Subgroup G, if K ≤ H then w H else 0) * c K := by
      apply Finset.sum_congr rfl
      intro K _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro H _
      by_cases h : K ≤ H <;> simp [h]
    _ = _ := by simp_rw [hw]; simp

private theorem orbitRigid {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hna : ∃ a b : G, a*b ≠ b*a) (s : Fin 3 → G) (hs : Generates s)
    (he : Nat.card {v : Fin 3 → G // Generates v ∧ ∀ i, IsConj (s i) (v i)} = Nat.card G) :
    IsRigid s := by
  classical
  have hc : Function.Injective (MulAut.conj : G →* MulAut G) := by
    apply MulAut.conj.ker_eq_bot_iff.mp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MulAut.conj : G →* MulAut G).ker inferInstance with h | h
    · exact h
    · obtain ⟨a,b,hab⟩ := hna
      have ha : a ∈ MulAut.conj.ker := h ▸ Subgroup.mem_top a
      have ht : (MulAut.conj a) b = b := DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) b
      change a*b*a⁻¹=b at ht
      exact (hab (mul_inv_eq_iff_eq_mul.mp ht)).elim
  let P := {v : Fin 3 → G // Generates v ∧ ∀ i, IsConj (s i) (v i)}
  let f (g : G) : P := by
    refine ⟨(MulAut.conj g) ∘ s, ?_, fun i => isConj_iff.mpr ⟨g,rfl⟩⟩
    change Subgroup.closure (Set.range ((MulAut.conj g).toMonoidHom ∘ s)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, hs,
        Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective]
  have hf : Function.Injective f := by
    intro a b hab
    apply hc
    have eqhom : (MulAut.conj a).toMonoidHom = (MulAut.conj b).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hs
      rintro _ ⟨i,rfl⟩
      exact congrFun (congrArg Subtype.val hab) i
    ext v
    exact DFunLike.congr_fun eqhom v
  let : Fintype P := Fintype.ofFinite _
  have hcard : Fintype.card P = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using (show Nat.card P = Nat.card G from he)
  have honto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard.symm⟩).2
  intro v hv hvclass
  obtain ⟨g, hg⟩ := honto ⟨v, hv, hvclass⟩
  exact ⟨g, fun i => (congrFun (congrArg Subtype.val hg) i).symm⟩

/-- The dual incidence equations define the top-subgroup Möbius weights.
The last equality is a finite arithmetic test involving only class intersections. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Fintype (Subgroup G)),
    IsSimpleGroup G ∧ (∃ a b : G, a*b ≠ b*a) ∧
    ∃ (t : Fin 3 → G) (w : Subgroup G → ℤ), (∀ i, orderOf (t i) = 2) ∧
      (∀ K : Subgroup G, (∑ H : Subgroup G, if K ≤ H then w H else 0) =
        if K = ⊤ then 1 else 0) ∧
      (∑ H : Subgroup G, w H * ∏ i : Fin 3,
        (Nat.card {x : G // IsConj (t i) x ∧ x ∈ H} : ℤ)) = Nat.card G

/-- Count triples lying in a subgroup by their exact generated subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Fintype (Subgroup G)]
    (C : Fin 3 → Set G) (H : Subgroup G),
    (∏ i : Fin 3, (Nat.card {x : G // x ∈ C i ∧ x ∈ H} : ℤ)) =
    ∑ K : Subgroup G, if K ≤ H then
      (Nat.card {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K} : ℤ)
      else 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_508996.main := by
  classical
  rintro ⟨G, gr, fg, fs, sim, hna, t, w, ht, hw, hnum⟩ count
  let C (i : Fin 3) := {x : G | IsConj (t i) x}
  let E (K : Subgroup G) := {v : Fin 3 → G // (∀ i, v i ∈ C i) ∧ Subgroup.closure (Set.range v) = K}
  have hn : (Nat.card (E ⊤) : ℤ) = Nat.card G := by
    convert hnum using 1
    symm
    calc
      _ = ∑ H : Subgroup G, w H * ∑ K : Subgroup G,
            if K ≤ H then (Nat.card (E K) : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro H _
        rw [← count G C H]
        rfl
      _ = _ := isolateTop w (fun K => (Nat.card (E K) : ℤ)) hw
  have he : Nat.card (E ⊤) = Nat.card G := by exact_mod_cast hn
  have hpos : 0 < Nat.card (E ⊤) := he ▸ Nat.card_pos
  obtain ⟨⟨s, hsc, hsg⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  refine ⟨G,gr,inferInstance,sim,hna,s,fun i => ?_, hsg, ?_⟩
  · obtain ⟨g,hg⟩ := hsc i
    exact (SemiconjBy.orderOf_eq (g : G) hg).symm.trans (ht i)
  · apply orbitRigid hna s hsg
    let equiv : {v : Fin 3 → G // Generates v ∧ ∀ i, IsConj (s i) (v i)} ≃ E ⊤ :=
      Equiv.subtypeEquivRight fun v => by
        constructor
        · rintro ⟨hg,hc⟩
          exact ⟨fun i => (hsc i).trans (hc i),hg⟩
        · rintro ⟨hc,hg⟩
          exact ⟨hg, fun i => (hsc i).symm.trans (hc i)⟩
    exact (Nat.card_congr equiv).trans he

end OMA.R_mo_508996_R1
