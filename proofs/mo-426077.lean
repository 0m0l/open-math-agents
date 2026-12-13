import OMAStatements.S_mo_426077

namespace Mo426077Disproof

open OMA.S_mo_426077

section Katetov

private def SameComp (h : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ a b : ℕ, h^[a] x = h^[b] y

private lemma sameComp_refl (h : ℕ → ℕ) (x : ℕ) : SameComp h x x :=
  ⟨0, 0, rfl⟩

private lemma sameComp_symm {h : ℕ → ℕ} {x y : ℕ} (hxy : SameComp h x y) :
    SameComp h y x :=
  let ⟨a, b, hab⟩ := hxy
  ⟨b, a, hab.symm⟩

private lemma sameComp_trans {h : ℕ → ℕ} {x y z : ℕ}
    (hxy : SameComp h x y) (hyz : SameComp h y z) : SameComp h x z := by
  rcases hxy with ⟨a, b, hab⟩
  rcases hyz with ⟨c, d, hcd⟩
  refine ⟨c + a, b + d, ?_⟩
  rw [Function.iterate_add_apply, hab, ← Function.iterate_add_apply, Nat.add_comm c b,
    Function.iterate_add_apply, hcd, ← Function.iterate_add_apply]

private lemma sameComp_step (h : ℕ → ℕ) (x : ℕ) : SameComp h x (h x) :=
  ⟨1, 0, rfl⟩

private def HasPer (h : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ y, SameComp h x y ∧ ∃ k > 0, h^[k] y = y

private lemma hasPer_iff_of_sameComp {h : ℕ → ℕ} {x y : ℕ} (hxy : SameComp h x y) :
    HasPer h x ↔ HasPer h y :=
  ⟨fun ⟨z, hxz, hk⟩ => ⟨z, sameComp_trans (sameComp_symm hxy) hxz, hk⟩,
   fun ⟨z, hyz, hk⟩ => ⟨z, sameComp_trans hxy hyz, hk⟩⟩

private lemma iterate_mul_eq_self {h : ℕ → ℕ} {r k : ℕ} (hk : h^[k] r = r) :
    ∀ m : ℕ, h^[m * k] r = r
  | 0 => by simp
  | m + 1 => by
    rw [Nat.add_mul, one_mul, Function.iterate_add_apply, hk, iterate_mul_eq_self hk m]

private lemma exists_reach_periodic {h : ℕ → ℕ} {x r : ℕ}
    (hxr : SameComp h x r) (hper : ∃ k > 0, h^[k] r = r) :
    ∃ d : ℕ, h^[d] x = r := by
  rcases hxr with ⟨a, b, hab⟩
  rcases hper with ⟨k, hkpos, hkr⟩
  have hle : b ≤ b * k := Nat.le_mul_of_pos_right b hkpos
  refine ⟨(b * k - b) + a, ?_⟩
  rw [Function.iterate_add_apply, hab, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hle, iterate_mul_eq_self hkr b]

private lemma exists_three_coloring (h : ℕ → ℕ) :
    ∃ c : ℕ → Fin 3, ∀ x, h x ≠ x → c (h x) ≠ c x := by
  classical
  let base : ℕ → ℕ := fun x =>
    if hp : HasPer h x then Nat.find hp
    else Nat.find (show ∃ y, SameComp h x y from ⟨x, sameComp_refl h x⟩)
  have hbase_eq : ∀ {x y}, SameComp h x y → base x = base y := by
    intro x y hxy
    dsimp [base]
    by_cases h1 : HasPer h x
    · have h2 : HasPer h y := (hasPer_iff_of_sameComp hxy).mp h1
      rw [dif_pos h1, dif_pos h2]
      congr 1; funext z
      exact propext ⟨fun ⟨hxz, hk⟩ => ⟨sameComp_trans (sameComp_symm hxy) hxz, hk⟩,
        fun ⟨hyz, hk⟩ => ⟨sameComp_trans hxy hyz, hk⟩⟩
    · have h2 : ¬ HasPer h y := fun hy => h1 ((hasPer_iff_of_sameComp hxy).mpr hy)
      rw [dif_neg h1, dif_neg h2]
      congr 1; funext z
      exact propext ⟨sameComp_trans (sameComp_symm hxy), sameComp_trans hxy⟩
  let c : ℕ → Fin 3 := fun x =>
    if hp : HasPer h x then
      if x = base x then 2
      else
        have hspec := Nat.find_spec hp
        have hreach : ∃ d, h^[d] x = base x := by
          have hb : base x = Nat.find hp := dif_pos hp
          rw [hb]
          exact exists_reach_periodic hspec.1 hspec.2
        if Nat.find hreach % 2 = 0 then 0 else 1
    else
      have hspec : SameComp h x (base x) := by
        have hb : base x = Nat.find (show ∃ y, SameComp h x y from ⟨x, sameComp_refl h x⟩) :=
          dif_neg hp
        rw [hb]
        exact Nat.find_spec (show ∃ y, SameComp h x y from ⟨x, sameComp_refl h x⟩)
      let a := Classical.choose hspec
      let b := Classical.choose (Classical.choose_spec hspec)
      if ((a : ℤ) - (b : ℤ)) % 2 = 0 then 0 else 1
  refine ⟨c, fun x hne => ?_⟩
  have hstep : SameComp h x (h x) := sameComp_step h x
  have hbe : base (h x) = base x := hbase_eq (sameComp_symm hstep)
  have hpe : HasPer h (h x) ↔ HasPer h x := hasPer_iff_of_sameComp (sameComp_symm hstep)
  by_cases hp : HasPer h x
  · have hp' : HasPer h (h x) := hpe.mpr hp
    by_cases hxr : x = base x
    · have hhxr : h x ≠ base (h x) := by rw [hbe, ← hxr]; exact hne
      dsimp [c]
      rw [dif_pos hp, dif_pos hp', if_pos hxr, if_neg hhxr]
      split_ifs <;> decide
    · by_cases hhxr : h x = base (h x)
      · dsimp [c]
        rw [dif_pos hp, dif_pos hp', if_neg hxr, if_pos hhxr]
        split_ifs <;> decide
      · dsimp [c]
        rw [dif_pos hp, dif_pos hp', if_neg hxr, if_neg hhxr]
        set hreach1 : ∃ d, h^[d] x = base x := by
          have hb : base x = Nat.find hp := dif_pos hp
          rw [hb]; exact exists_reach_periodic (Nat.find_spec hp).1 (Nat.find_spec hp).2
        set hreach2 : ∃ d, h^[d] (h x) = base (h x) := by
          have hb : base (h x) = Nat.find hp' := dif_pos hp'
          rw [hb]; exact exists_reach_periodic (Nat.find_spec hp').1 (Nat.find_spec hp').2
        set d1 := Nat.find hreach1
        set d2 := Nat.find hreach2
        have hd1 : h^[d1] x = base x := Nat.find_spec hreach1
        have hd2 : h^[d2] (h x) = base (h x) := Nat.find_spec hreach2
        have hd1_pos : 0 < d1 := by
          rcases Nat.eq_zero_or_pos d1 with h0 | hpos
          · rw [h0] at hd1; exact (hxr hd1).elim
          · exact hpos
        have hle1 : d2 ≤ d1 - 1 := by
          apply Nat.find_min' hreach2
          rw [hbe, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hd1_pos, hd1]
        have hle2 : d1 ≤ d2 + 1 := by
          apply Nat.find_min' hreach1
          rw [Function.iterate_succ_apply, hd2, hbe]
        have hd_eq : d1 = d2 + 1 := by omega
        rw [hd_eq]
        by_cases hm : d2 % 2 = 0
        · have hm' : (d2 + 1) % 2 ≠ 0 := by omega
          rw [if_pos hm, if_neg hm']; decide
        · have hm' : (d2 + 1) % 2 = 0 := by omega
          rw [if_neg hm, if_pos hm']; decide
  · have hp' : ¬ HasPer h (h x) := fun h' => hp (hpe.mp h')
    dsimp [c]
    rw [dif_neg hp, dif_neg hp']
    set hspec1 : SameComp h x (base x) := by
      have hb : base x = Nat.find (show ∃ y, SameComp h x y from ⟨x, sameComp_refl h x⟩) :=
        dif_neg hp
      rw [hb]; exact Nat.find_spec (show ∃ y, SameComp h x y from ⟨x, sameComp_refl h x⟩)
    set hspec2 : SameComp h (h x) (base (h x)) := by
      have hb : base (h x) = Nat.find (show ∃ y, SameComp h (h x) y from ⟨h x, sameComp_refl h (h x)⟩) :=
        dif_neg hp'
      rw [hb]; exact Nat.find_spec (show ∃ y, SameComp h (h x) y from ⟨h x, sameComp_refl h (h x)⟩)
    set a1 := Classical.choose hspec1
    set b1 := Classical.choose (Classical.choose_spec hspec1)
    have eq1 : h^[a1] x = h^[b1] (base x) := Classical.choose_spec (Classical.choose_spec hspec1)
    set a2 := Classical.choose hspec2
    set b2 := Classical.choose (Classical.choose_spec hspec2)
    have eq2 : h^[a2 + 1] x = h^[b2] (base x) := by
      rw [Function.iterate_succ_apply, ← hbe]
      exact Classical.choose_spec (Classical.choose_spec hspec2)
    have hinj : ∀ p q : ℕ, h^[p] (base x) = h^[q] (base x) → p = q := by
      intro p q hpq
      by_contra hne_pq
      rcases lt_or_gt_of_ne hne_pq with hlt | hgt
      · apply hp
        refine ⟨h^[p] (base x), sameComp_trans hspec1 ⟨p, 0, rfl⟩, q - p, Nat.sub_pos_of_lt hlt, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hpq.symm]
      · apply hp
        refine ⟨h^[q] (base x), sameComp_trans hspec1 ⟨q, 0, rfl⟩, p - q, Nat.sub_pos_of_lt hgt, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hpq]
    have hdiff : (a1 : ℤ) - (b1 : ℤ) = (a2 : ℤ) + 1 - (b2 : ℤ) := by
      rcases le_total a1 (a2 + 1) with hle | hle
      · have h1 : h^[b2] (base x) = h^[a2 + 1 - a1 + b1] (base x) := by
          calc h^[b2] (base x)
              = h^[a2 + 1] x := eq2.symm
            _ = h^[(a2 + 1 - a1) + a1] x := by rw [Nat.sub_add_cancel hle]
            _ = h^[a2 + 1 - a1] (h^[a1] x) := Function.iterate_add_apply _ _ _ _
            _ = h^[a2 + 1 - a1] (h^[b1] (base x)) := by rw [eq1]
            _ = h^[a2 + 1 - a1 + b1] (base x) := (Function.iterate_add_apply _ _ _ _).symm
        have hb := hinj _ _ h1
        omega
      · have h1 : h^[b1] (base x) = h^[a1 - (a2 + 1) + b2] (base x) := by
          calc h^[b1] (base x)
              = h^[a1] x := eq1.symm
            _ = h^[(a1 - (a2 + 1)) + (a2 + 1)] x := by rw [Nat.sub_add_cancel hle]
            _ = h^[a1 - (a2 + 1)] (h^[a2 + 1] x) := Function.iterate_add_apply _ _ _ _
            _ = h^[a1 - (a2 + 1)] (h^[b2] (base x)) := by rw [eq2]
            _ = h^[a1 - (a2 + 1) + b2] (base x) := (Function.iterate_add_apply _ _ _ _).symm
        have hb := hinj _ _ h1
        omega
    by_cases hm : ((a2 : ℤ) - (b2 : ℤ)) % 2 = 0
    · have hm' : ((a1 : ℤ) - (b1 : ℤ)) % 2 ≠ 0 := by omega
      rw [if_pos hm, if_neg hm']; decide
    · have hm' : ((a1 : ℤ) - (b1 : ℤ)) % 2 = 0 := by omega
      rw [if_neg hm, if_pos hm']; decide

private lemma katetov_fixed_ae (ω : Ultrafilter ℕ) (h : ℕ → ℕ)
    (hmap : ∀ A : Set ℕ, h ⁻¹' A ∈ ω ↔ A ∈ ω) :
    {n : ℕ | h n = n} ∈ ω := by
  by_contra hnot
  have hne_mem : {n : ℕ | h n ≠ n} ∈ ω := by
    have := ω.mem_or_compl_mem {n : ℕ | h n = n}
    exact this.resolve_left hnot
  rcases exists_three_coloring h with ⟨c, hc⟩
  let A : Fin 3 → Set ℕ := fun i => {n : ℕ | h n ≠ n ∧ c n = i}
  have hunion : {n : ℕ | h n ≠ n} ⊆ A 0 ∪ (A 1 ∪ A 2) := by
    intro n hn
    match hcn : c n with
    | ⟨0, _⟩ => exact Or.inl ⟨hn, hcn⟩
    | ⟨1, _⟩ => exact Or.inr (Or.inl ⟨hn, hcn⟩)
    | ⟨2, _⟩ => exact Or.inr (Or.inr ⟨hn, hcn⟩)
  have hmem_u : A 0 ∪ (A 1 ∪ A 2) ∈ ω := Filter.mem_of_superset hne_mem hunion
  have hex : ∃ i : Fin 3, A i ∈ ω := by
    rcases (Ultrafilter.union_mem_iff.mp hmem_u) with h0 | h12
    · exact ⟨0, h0⟩
    · rcases (Ultrafilter.union_mem_iff.mp h12) with h1 | h2
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  rcases hex with ⟨i, hi⟩
  have hpre : h ⁻¹' A i ∈ ω := (hmap (A i)).mpr hi
  have hinter : A i ∩ h ⁻¹' A i ∈ ω := Filter.inter_mem hi hpre
  rcases Filter.nonempty_of_mem hinter with ⟨n, ⟨hn_ne, hcn⟩, ⟨_, hchn⟩⟩
  exact hc n hn_ne (hchn.trans hcn.symm)

end Katetov

section FiniteEDist

universe u

private def mkU {X : Type u} [EDist X] (ω : Ultrafilter ℕ) (x : ℕ → X) : Ultrapower ω X :=
  Quot.mk _ x

private lemma mkU_out {X : Type u} [EDist X] (ω : Ultrafilter ℕ) (a : Ultrapower ω X) :
    mkU ω a.out = a :=
  Quot.out_eq a

private lemma ultrafilter_mem_biUnion_finset {α : Type*} (ω : Ultrafilter ℕ)
    (S : Finset α) (P : α → Set ℕ) (h : (⋃ a ∈ S, P a) ∈ ω) :
    ∃ a ∈ S, P a ∈ ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at h
    exact (Filter.empty_notMem _ h).elim
  | @insert a S ha ih =>
    have h' : P a ∪ (⋃ b ∈ S, P b) ∈ ω := by
      refine Filter.mem_of_superset h ?_
      intro n hn
      simp only [Set.mem_iUnion, Finset.mem_insert] at hn
      rcases hn with ⟨b, rfl | hb, hnb⟩
      · exact Or.inl hnb
      · exact Or.inr (Set.mem_biUnion hb hnb)
    rcases Ultrafilter.union_mem_iff.mp h' with hpa | hS
    · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
    · rcases ih hS with ⟨b, hb, hpb⟩
      exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

private lemma sequenceEDist_eq_of_mem {X : Type u} [EDist X] (ω : Ultrafilter ℕ)
    (x y : ℕ → X) (r : ENNReal) (h : {n | edist (x n) (y n) = r} ∈ ω) :
    sequenceEDist ω x y = r := by
  have ht : Filter.Tendsto (fun n => edist (x n) (y n)) (ω : Filter ℕ) (nhds r) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with n hn
    exact hn.symm
  exact ht.limUnder_eq

private lemma sequenceEDist_eq_iff_of_finite {X : Type u} [EDist X] (ω : Ultrafilter ℕ)
    (S : Finset ENNReal) (hS : ∀ a b : X, edist a b ∈ S)
    (x y : ℕ → X) (r : ENNReal) :
    sequenceEDist ω x y = r ↔ {n | edist (x n) (y n) = r} ∈ ω := by
  constructor
  · intro hseq
    have huniv : (⋃ s ∈ S, {n : ℕ | edist (x n) (y n) = s}) ∈ ω := by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro n _
      exact Set.mem_biUnion (hS (x n) (y n)) rfl
    rcases ultrafilter_mem_biUnion_finset ω S _ huniv with ⟨s, _, hs⟩
    have hseq' : sequenceEDist ω x y = s := sequenceEDist_eq_of_mem ω x y s hs
    rw [← hseq, hseq']
    exact hs
  · exact sequenceEDist_eq_of_mem ω x y r

private lemma ultrapower_edist_mem_finset {X : Type u} [EDist X] (ω : Ultrafilter ℕ)
    (S : Finset ENNReal) (hS : ∀ a b : X, edist a b ∈ S)
    (a b : Ultrapower ω X) : edist a b ∈ S := by
  have huniv : (⋃ s ∈ S, {n : ℕ | edist (a.out n) (b.out n) = s}) ∈ ω := by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro n _
    exact Set.mem_biUnion (hS (a.out n) (b.out n)) rfl
  rcases ultrafilter_mem_biUnion_finset ω S _ huniv with ⟨s, hsS, hs⟩
  have heq : edist a b = s := sequenceEDist_eq_of_mem ω a.out b.out s hs
  rw [heq]
  exact hsS

private lemma mkU_eq_iff_of_finite {X : Type u} [EDist X] (ω : Ultrafilter ℕ)
    (S : Finset ENNReal) (hS : ∀ a b : X, edist a b ∈ S)
    (hsep : ∀ a b : X, edist a b = 0 ↔ a = b)
    (x y : ℕ → X) :
    mkU ω x = mkU ω y ↔ {n | x n = y n} ∈ ω := by
  let R : (ℕ → X) → (ℕ → X) → Prop := fun u v => sequenceEDist ω u v = 0
  have hR_iff : ∀ u v, R u v ↔ {n | u n = v n} ∈ ω := by
    intro u v
    rw [show R u v ↔ sequenceEDist ω u v = 0 from Iff.rfl,
      sequenceEDist_eq_iff_of_finite ω S hS u v 0]
    simp only [hsep]
  have heqv : Equivalence R := by
    refine ⟨?_, ?_, ?_⟩
    · intro u; rw [hR_iff]; filter_upwards with _; rfl
    · intro u v huv; rw [hR_iff] at huv ⊢
      filter_upwards [huv] with n hn; exact hn.symm
    · intro u v w huv hvw; rw [hR_iff] at huv hvw ⊢
      filter_upwards [huv, hvw] with n h1 h2; exact h1.trans h2
  constructor
  · intro hq
    have hgen : Relation.EqvGen R x y := Quot.eq.mp hq
    rw [heqv.eqvGen_iff] at hgen
    exact (hR_iff x y).mp hgen
  · intro hmem
    exact Quot.sound ((hR_iff x y).mpr hmem)

private lemma ultrapower_edist_mkU {X : Type u} [EDist X] (ω : Ultrafilter ℕ)
    (S : Finset ENNReal) (hS : ∀ a b : X, edist a b ∈ S)
    (hsep : ∀ a b : X, edist a b = 0 ↔ a = b)
    (x y : ℕ → X) :
    edist (mkU ω x) (mkU ω y) = sequenceEDist ω x y := by
  have hx : {n | (mkU ω x).out n = x n} ∈ ω :=
    (mkU_eq_iff_of_finite ω S hS hsep _ _).mp (mkU_out ω _)
  have hy : {n | (mkU ω y).out n = y n} ∈ ω :=
    (mkU_eq_iff_of_finite ω S hS hsep _ _).mp (mkU_out ω _)
  set r := edist (mkU ω x) (mkU ω y)
  have hr : {n | edist ((mkU ω x).out n) ((mkU ω y).out n) = r} ∈ ω :=
    (sequenceEDist_eq_iff_of_finite ω S hS _ _ r).mp rfl
  symm
  refine sequenceEDist_eq_of_mem ω x y r ?_
  filter_upwards [hx, hy, hr] with n hxn hyn hrn
  rw [← hxn, ← hyn]
  exact hrn

private lemma ultrapower_edist_eq_zero_iff {X : Type u} [EDist X] (ω : Ultrafilter ℕ)
    (S : Finset ENNReal) (hS : ∀ a b : X, edist a b ∈ S)
    (hsep : ∀ a b : X, edist a b = 0 ↔ a = b)
    (a b : Ultrapower ω X) : edist a b = 0 ↔ a = b := by
  constructor
  · intro h0
    have hmem : {n | a.out n = b.out n} ∈ ω := by
      have := (sequenceEDist_eq_iff_of_finite ω S hS a.out b.out 0).mp h0
      simpa only [hsep] using this
    rw [← mkU_out ω a, ← mkU_out ω b]
    exact (mkU_eq_iff_of_finite ω S hS hsep _ _).mpr hmem
  · rintro rfl
    refine sequenceEDist_eq_of_mem ω a.out a.out 0 ?_
    filter_upwards with n
    exact (hsep _ _).mpr rfl

end FiniteEDist

section CounterexampleSpace

open scoped Classical

universe u

private lemma mk_nat_arrow (T : Type u) :
    Cardinal.mk (ℕ → T) = (Cardinal.mk T) ^ Cardinal.aleph0 := by
  have e : (ℕ → T) ≃ (ULift.{u} ℕ → T) :=
    Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl T)
  simp [Cardinal.mk_congr e]

private noncomputable def idx (A : Set ℕ) : Ordinal.{u} :=
  Ordinal.lift.{u} (Ordinal.typein (WellOrderingRel : Set ℕ → Set ℕ → Prop) A)

private lemma idx_injective : Function.Injective (idx.{u}) := by
  intro A B h
  unfold idx at h
  have h' : Ordinal.typein (WellOrderingRel : Set ℕ → Set ℕ → Prop) A =
      Ordinal.typein (WellOrderingRel : Set ℕ → Set ℕ → Prop) B :=
    Ordinal.lift_inj.mp h
  exact Ordinal.typein_injective (WellOrderingRel : Set ℕ → Set ℕ → Prop) h'

private noncomputable def κ (A : Set ℕ) : Cardinal.{u} :=
  Cardinal.beth (2 * idx.{u} A + 2)

private abbrev Leaf (A : Set ℕ) : Type u := (κ.{u} A).out

private lemma mk_leaf (A : Set ℕ) : Cardinal.mk (Leaf.{u} A) = κ.{u} A :=
  Cardinal.mk_out _

private lemma beth_succ_pow_aleph0 (o : Ordinal.{u}) :
    (Cardinal.beth (o + 1)) ^ Cardinal.aleph0 = Cardinal.beth (o + 1) := by
  rw [← Order.succ_eq_add_one, Cardinal.beth_succ, ← Cardinal.power_mul]
  congr 1
  exact Cardinal.mul_eq_left (Cardinal.aleph0_le_beth o) (Cardinal.aleph0_le_beth o)
    Cardinal.aleph0_ne_zero

private lemma κ_pow_aleph0 (A : Set ℕ) :
    (κ.{u} A) ^ Cardinal.aleph0 = κ.{u} A := by
  unfold κ
  have h : (2 * idx.{u} A + 2 : Ordinal.{u}) = (2 * idx.{u} A + 1) + 1 := by
    rw [add_assoc, one_add_one_eq_two]
  rw [h]
  exact beth_succ_pow_aleph0 _

private lemma beth_pow_aleph0_le_succ (o : Ordinal.{u}) :
    (Cardinal.beth o) ^ Cardinal.aleph0 ≤ Cardinal.beth (o + 1) := by
  calc (Cardinal.beth o) ^ Cardinal.aleph0
      ≤ (2 ^ Cardinal.beth o) ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_right (Cardinal.cantor (Cardinal.beth o)).le
    _ = 2 ^ (Cardinal.beth o * Cardinal.aleph0) := (Cardinal.power_mul).symm
    _ = 2 ^ Cardinal.beth o := by
        rw [Cardinal.mul_eq_left (Cardinal.aleph0_le_beth o) (Cardinal.aleph0_le_beth o)
          Cardinal.aleph0_ne_zero]
    _ = Cardinal.beth (o + 1) := by
        rw [← Order.succ_eq_add_one, Cardinal.beth_succ]

private lemma leaf_nonempty (A : Set ℕ) : Nonempty (Leaf.{u} A) := by
  rw [← Cardinal.mk_ne_zero_iff, mk_leaf]
  exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos (Cardinal.aleph0_le_beth _))

private inductive M : Type u
  | nat (n : ℕ)
  | set (A : Set ℕ)
  | leaf (A : Set ℕ) (x : Leaf.{u} A)

private noncomputable def distM : M.{u} → M.{u} → ℝ
  | M.nat n, M.nat m => if n = m then 0 else 5
  | M.set A, M.set B => if A = B then 0 else 6
  | M.leaf A x, M.leaf B y => if A = B ∧ HEq x y then 0 else 7
  | M.nat n, M.set A => if n ∈ A then 8 else 10
  | M.set A, M.nat n => if n ∈ A then 8 else 10
  | M.set A, M.leaf B _ => if A = B then 9 else 10
  | M.leaf B _, M.set A => if A = B then 9 else 10
  | M.nat _, M.leaf _ _ => 10
  | M.leaf _ _, M.nat _ => 10

private lemma distM_self (x : M.{u}) : distM x x = 0 := by
  cases x <;> simp [distM]

private lemma distM_comm (x y : M.{u}) : distM x y = distM y x := by
  cases x <;> cases y <;> simp [distM, eq_comm]
  case leaf.leaf A x B y =>
    by_cases h : A = B ∧ HEq x y
    · rcases h with ⟨rfl, hxy⟩
      simp [eq_of_heq hxy]
    · simp only [if_neg h]
      rw [if_neg]
      rintro ⟨rfl, hyx⟩
      exact h ⟨rfl, hyx.symm⟩

private lemma distM_ge_five_of_ne {x y : M.{u}} (h : x ≠ y) : 5 ≤ distM x y := by
  cases x <;> cases y <;> simp only [distM]
  all_goals try split_ifs
  all_goals try norm_num
  · exact (h (by congr)).elim
  · exact (h (by congr)).elim
  · rename_i h'
    rcases h' with ⟨rfl, hxy⟩
    exact (h (by rw [eq_of_heq hxy])).elim

private lemma distM_le_ten (x y : M.{u}) : distM x y ≤ 10 := by
  cases x <;> cases y <;> simp only [distM] <;> (try split_ifs) <;> norm_num

private noncomputable instance : MetricSpace M.{u} where
  dist := distM
  dist_self := distM_self
  dist_comm := distM_comm
  dist_triangle x y z := by
    by_cases hxz : x = z
    · rw [hxz, distM_self]
      have h1 : 0 ≤ distM z y := by
        by_cases h : z = y
        · rw [h, distM_self]
        · linarith [distM_ge_five_of_ne h]
      have h2 : 0 ≤ distM y z := by rw [distM_comm]; exact h1
      linarith
    · by_cases hxy : x = y
      · rw [hxy, distM_self, zero_add]
      · by_cases hyz : y = z
        · rw [hyz, distM_self, add_zero]
        · linarith [distM_le_ten x z, distM_ge_five_of_ne hxy, distM_ge_five_of_ne hyz]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    linarith [distM_ge_five_of_ne hne]

private noncomputable def Svals : Finset ENNReal := {0, 5, 6, 7, 8, 9, 10}

private lemma edistM_mem (x y : M.{u}) : edist x y ∈ Svals := by
  rw [edist_dist]
  cases x <;> cases y <;> simp only [dist, distM, Svals, Finset.mem_insert, Finset.mem_singleton]
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · norm_num
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · norm_num
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

private lemma edistM_eq_zero_iff (x y : M.{u}) : edist x y = 0 ↔ x = y :=
  edist_eq_zero

private lemma edist_nat_nat (n m : ℕ) :
    edist (M.nat n : M.{u}) (M.nat m) = if n = m then 0 else 5 := by
  rw [edist_dist]; simp only [dist, distM]; split_ifs <;> norm_num

private lemma edist_set_set (A B : Set ℕ) :
    edist (M.set A : M.{u}) (M.set B) = if A = B then 0 else 6 := by
  rw [edist_dist]; simp only [dist, distM]; split_ifs <;> norm_num

private lemma edist_nat_set (n : ℕ) (A : Set ℕ) :
    edist (M.nat n : M.{u}) (M.set A) = if n ∈ A then 8 else 10 := by
  rw [edist_dist]; simp only [dist, distM]; split_ifs <;> norm_num

private lemma edist_set_leaf (A B : Set ℕ) (x : Leaf.{u} B) :
    edist (M.set A : M.{u}) (M.leaf B x) = if A = B then 9 else 10 := by
  rw [edist_dist]; simp only [dist, distM]; split_ifs <;> norm_num

private lemma edist_eq_five_iff (x y : M.{u}) :
    edist x y = 5 ↔ ∃ n m : ℕ, x = M.nat n ∧ y = M.nat m ∧ n ≠ m := by
  rw [edist_dist]
  cases x <;> cases y <;> simp only [dist, distM]
  all_goals try split_ifs
  all_goals simp
  all_goals assumption

private lemma edist_eq_six_iff (x y : M.{u}) :
    edist x y = 6 ↔ ∃ A B : Set ℕ, x = M.set A ∧ y = M.set B ∧ A ≠ B := by
  rw [edist_dist]
  cases x <;> cases y <;> simp only [dist, distM]
  all_goals try split_ifs
  all_goals simp
  all_goals assumption

private lemma edist_set_eq_nine_iff (A : Set ℕ) (y : M.{u}) :
    edist (M.set A : M.{u}) y = 9 ↔ ∃ x : Leaf.{u} A, y = M.leaf A x := by
  rw [edist_dist]
  cases y <;> simp only [dist, distM]
  case leaf B x =>
    split_ifs with h
    · subst h
      exact ⟨fun _ => ⟨x, rfl⟩, fun _ => by norm_num⟩
    · constructor
      · intro he; norm_num at he
      · rintro ⟨_, he⟩; cases he; exact (h rfl).elim
  all_goals
    split_ifs <;> simp

private noncomputable def Deg {X : Type u} [EDist X] (s : X) : Cardinal.{u} :=
  Cardinal.mk {l : X // edist s l = 9}

private lemma deg_eq_of_isometry {X Y : Type u} [EDist X] [EDist Y]
    {f : X → Y} (hf : Function.Bijective f)
    (hiso : ∀ x y, edist (f x) (f y) = edist x y) (s : X) :
    Deg (f s) = Deg s := by
  unfold Deg
  let e := Equiv.ofBijective f hf
  refine Cardinal.mk_congr ?_
  refine
    { toFun := fun l => ⟨e.symm l.1, ?_⟩
      invFun := fun l => ⟨f l.1, ?_⟩
      left_inv := fun l => Subtype.ext (e.apply_symm_apply l.1)
      right_inv := fun l => Subtype.ext (e.symm_apply_apply l.1) }
  · have h1 := hiso s (e.symm l.1)
    have h2 : f (e.symm l.1) = l.1 := e.apply_symm_apply l.1
    rw [h2, l.2] at h1
    exact h1.symm
  · rw [hiso, l.2]

private noncomputable def cSet (ω : Ultrafilter ℕ) (A : Set ℕ) : Ultrapower ω M.{u} :=
  mkU ω (fun _ => M.set A)

private noncomputable def ccSet (ω : Ultrafilter ℕ) (A : Set ℕ) :
    Ultrapower ω (Ultrapower ω M.{u}) :=
  mkU ω (fun _ => cSet ω A)

private lemma deg_cSet (ω : Ultrafilter ℕ) (A : Set ℕ) :
    Deg (cSet.{u} ω A) = κ.{u} A := by
  classical
  have hne : Nonempty (Leaf.{u} A) := leaf_nonempty A
  apply le_antisymm
  · let φ : {l : Ultrapower ω M.{u} // edist (cSet ω A) l = 9} → (ℕ → Leaf.{u} A) :=
      fun l n =>
        if h : ∃ x : Leaf.{u} A, l.1.out n = M.leaf A x then Classical.choose h
        else Classical.arbitrary (Leaf.{u} A)
    have hφ_inj : Function.Injective φ := by
      intro l1 l2 heq
      apply Subtype.ext
      have hmem1 : {n | edist (M.set A : M.{u}) (l1.1.out n) = 9} ∈ ω := by
        have h1 : edist (mkU ω (fun _ => M.set A)) (mkU ω l1.1.out) = 9 := by
          rw [mkU_out]; exact l1.2
        rw [ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff] at h1
        exact (sequenceEDist_eq_iff_of_finite ω Svals edistM_mem _ _ 9).mp h1
      have hmem2 : {n | edist (M.set A : M.{u}) (l2.1.out n) = 9} ∈ ω := by
        have h2 : edist (mkU ω (fun _ => M.set A)) (mkU ω l2.1.out) = 9 := by
          rw [mkU_out]; exact l2.2
        rw [ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff] at h2
        exact (sequenceEDist_eq_iff_of_finite ω Svals edistM_mem _ _ 9).mp h2
      rw [← mkU_out ω l1.1, ← mkU_out ω l2.1]
      rw [mkU_eq_iff_of_finite ω Svals edistM_mem edistM_eq_zero_iff]
      filter_upwards [hmem1, hmem2] with n hn1 hn2
      have hex1 : ∃ x : Leaf.{u} A, l1.1.out n = M.leaf A x := (edist_set_eq_nine_iff A _).mp hn1
      have hex2 : ∃ x : Leaf.{u} A, l2.1.out n = M.leaf A x := (edist_set_eq_nine_iff A _).mp hn2
      have hfn : φ l1 n = φ l2 n := congrFun heq n
      dsimp [φ] at hfn
      rw [dif_pos hex1, dif_pos hex2] at hfn
      rw [Classical.choose_spec hex1, Classical.choose_spec hex2, hfn]
    calc Deg (cSet.{u} ω A)
        ≤ Cardinal.mk (ℕ → Leaf.{u} A) := Cardinal.mk_le_of_injective hφ_inj
      _ = (Cardinal.mk (Leaf.{u} A)) ^ Cardinal.aleph0 := mk_nat_arrow _
      _ = (κ.{u} A) ^ Cardinal.aleph0 := by rw [mk_leaf]
      _ = κ.{u} A := κ_pow_aleph0 A
  · let ψ : Leaf.{u} A → {l : Ultrapower ω M.{u} // edist (cSet ω A) l = 9} :=
      fun x => ⟨mkU ω (fun _ => M.leaf A x), by
        rw [cSet, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff]
        refine sequenceEDist_eq_of_mem ω _ _ 9 ?_
        filter_upwards with n
        rw [edist_set_leaf, if_pos rfl]⟩
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      have hq : mkU ω (fun _ => M.leaf A x) = mkU ω (fun _ => M.leaf A y) :=
        congrArg Subtype.val hxy
      have hmem := (mkU_eq_iff_of_finite ω Svals edistM_mem edistM_eq_zero_iff _ _).mp hq
      rcases Filter.nonempty_of_mem hmem with ⟨_, hn⟩
      cases hn
      rfl
    rw [← mk_leaf A]
    exact Cardinal.mk_le_of_injective hψ_inj

private lemma deg_ccSet (ω : Ultrafilter ℕ) (A : Set ℕ) :
    Deg (ccSet.{u} ω A) = κ.{u} A := by
  classical
  have hS1 : ∀ a b : Ultrapower ω M.{u}, edist a b ∈ Svals :=
    ultrapower_edist_mem_finset ω Svals edistM_mem
  have hsep1 : ∀ a b : Ultrapower ω M.{u}, edist a b = 0 ↔ a = b :=
    ultrapower_edist_eq_zero_iff ω Svals edistM_mem edistM_eq_zero_iff
  have hne : Nonempty {l' : Ultrapower ω M.{u} // edist (cSet ω A) l' = 9} := by
    rw [← Cardinal.mk_ne_zero_iff]
    change Deg (cSet.{u} ω A) ≠ 0
    rw [deg_cSet]
    exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos (Cardinal.aleph0_le_beth _))
  apply le_antisymm
  · let φ : {l : Ultrapower ω (Ultrapower ω M.{u}) // edist (ccSet ω A) l = 9} →
        (ℕ → {l' : Ultrapower ω M.{u} // edist (cSet ω A) l' = 9}) :=
      fun l n =>
        if h : edist (cSet ω A) (l.1.out n) = 9 then ⟨l.1.out n, h⟩
        else Classical.arbitrary _
    have hφ_inj : Function.Injective φ := by
      intro l1 l2 heq
      apply Subtype.ext
      have hmem1 : {n | edist (cSet ω A) (l1.1.out n) = 9} ∈ ω := by
        have h1 : edist (mkU ω (fun _ => cSet ω A)) (mkU ω l1.1.out) = 9 := by
          rw [mkU_out]; exact l1.2
        rw [ultrapower_edist_mkU ω Svals hS1 hsep1] at h1
        exact (sequenceEDist_eq_iff_of_finite ω Svals hS1 _ _ 9).mp h1
      have hmem2 : {n | edist (cSet ω A) (l2.1.out n) = 9} ∈ ω := by
        have h2 : edist (mkU ω (fun _ => cSet ω A)) (mkU ω l2.1.out) = 9 := by
          rw [mkU_out]; exact l2.2
        rw [ultrapower_edist_mkU ω Svals hS1 hsep1] at h2
        exact (sequenceEDist_eq_iff_of_finite ω Svals hS1 _ _ 9).mp h2
      rw [← mkU_out ω l1.1, ← mkU_out ω l2.1]
      rw [mkU_eq_iff_of_finite ω Svals hS1 hsep1]
      filter_upwards [hmem1, hmem2] with n hn1 hn2
      have hfn := congrArg Subtype.val (congrFun heq n)
      dsimp [φ] at hfn
      rw [dif_pos hn1, dif_pos hn2] at hfn
      exact hfn
    calc Deg (ccSet.{u} ω A)
        ≤ Cardinal.mk (ℕ → {l' : Ultrapower ω M.{u} // edist (cSet ω A) l' = 9}) :=
          Cardinal.mk_le_of_injective hφ_inj
      _ = (Deg (cSet.{u} ω A)) ^ Cardinal.aleph0 := mk_nat_arrow _
      _ = (κ.{u} A) ^ Cardinal.aleph0 := by rw [deg_cSet]
      _ = κ.{u} A := κ_pow_aleph0 A
  · let ψ : {l' : Ultrapower ω M.{u} // edist (cSet ω A) l' = 9} →
        {l : Ultrapower ω (Ultrapower ω M.{u}) // edist (ccSet ω A) l = 9} :=
      fun l' => ⟨mkU ω (fun _ => l'.1), by
        rw [ccSet, ultrapower_edist_mkU ω Svals hS1 hsep1]
        refine sequenceEDist_eq_of_mem ω _ _ 9 ?_
        filter_upwards with _
        exact l'.2⟩
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      have hq : mkU ω (fun _ => x.1) = mkU ω (fun _ => y.1) := congrArg Subtype.val hxy
      have hmem := (mkU_eq_iff_of_finite ω Svals hS1 hsep1 _ _).mp hq
      rcases Filter.nonempty_of_mem hmem with ⟨_, hn⟩
      exact Subtype.ext hn
    rw [← deg_cSet ω A]
    exact Cardinal.mk_le_of_injective hψ_inj

private lemma eq_cSet_of_deg_eq (ω : Ultrafilter ℕ) (s : Ultrapower ω M.{u})
    (hs : ∃ q : Ultrapower ω M.{u}, edist s q = 6)
    (A : Set ℕ) (hDeg : Deg s = κ.{u} A) :
    s = cSet.{u} ω A := by
  classical
  rcases hs with ⟨q, hsq⟩
  have hmem6 : {n | edist (s.out n) (q.out n) = 6} ∈ ω :=
    (sequenceEDist_eq_iff_of_finite ω Svals edistM_mem s.out q.out 6).mp hsq
  let B : ℕ → Set ℕ := fun n =>
    if h : ∃ B : Set ℕ, s.out n = M.set B then Classical.choose h else ∅
  have hsB : {n | s.out n = M.set (B n)} ∈ ω := by
    filter_upwards [hmem6] with n hn
    rcases (edist_eq_six_iff _ _).mp hn with ⟨B0, _, hB0, _, _⟩
    have hex : ∃ B : Set ℕ, s.out n = M.set B := ⟨B0, hB0⟩
    dsimp [B]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let Seq : Set ℕ := {n | idx.{u} (B n) = idx.{u} A}
  let Slt : Set ℕ := {n | idx.{u} (B n) < idx.{u} A}
  let Sgt : Set ℕ := {n | idx.{u} A < idx.{u} (B n)}
  have htri : Seq ∪ (Slt ∪ Sgt) ∈ ω := by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro n _
    rcases lt_trichotomy (idx.{u} (B n)) (idx.{u} A) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl heq
    · exact Or.inr (Or.inr hgt)
  rcases Ultrafilter.union_mem_iff.mp htri with heq | hne
  · rw [← mkU_out ω s, cSet]
    rw [mkU_eq_iff_of_finite ω Svals edistM_mem edistM_eq_zero_iff]
    filter_upwards [hsB, heq] with n h1 h2
    rw [h1, idx_injective h2]
  · rcases Ultrafilter.union_mem_iff.mp hne with hlt | hgt
    · exfalso
      let T : Type u := (Cardinal.beth (2 * idx.{u} A)).out
      have hTne : Nonempty T := by
        rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
        exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos (Cardinal.aleph0_le_beth _))
      have hinj_n : ∀ n ∈ Slt, ∃ ι : Leaf.{u} (B n) → T, Function.Injective ι := by
        intro n hn
        have hcard : κ.{u} (B n) ≤ Cardinal.beth (2 * idx.{u} A) := by
          unfold κ
          apply Cardinal.beth_strictMono.monotone
          have hle1 : idx.{u} (B n) + 1 ≤ idx.{u} A := by
            rw [← Order.succ_eq_add_one]
            exact Order.succ_le_of_lt hn
          calc (2 : Ordinal.{u}) * idx.{u} (B n) + 2
              = 2 * (idx.{u} (B n) + 1) := by rw [mul_add, mul_one]
            _ ≤ 2 * idx.{u} A := by gcongr
        obtain ⟨e⟩ := Cardinal.out_embedding.mp hcard
        exact ⟨e, e.injective⟩
      let φ : {l : Ultrapower ω M.{u} // edist s l = 9} → (ℕ → T) :=
        fun l n =>
          if h1 : n ∈ Slt then
            if h2 : ∃ x : Leaf.{u} (B n), l.1.out n = M.leaf (B n) x then
              (Classical.choose (hinj_n n h1)) (Classical.choose h2)
            else Classical.arbitrary T
          else Classical.arbitrary T
      have hφ_inj : Function.Injective φ := by
        intro l1 l2 h12
        apply Subtype.ext
        have hm1 : {n | edist (s.out n) (l1.1.out n) = 9} ∈ ω :=
          (sequenceEDist_eq_iff_of_finite ω Svals edistM_mem s.out l1.1.out 9).mp l1.2
        have hm2 : {n | edist (s.out n) (l2.1.out n) = 9} ∈ ω :=
          (sequenceEDist_eq_iff_of_finite ω Svals edistM_mem s.out l2.1.out 9).mp l2.2
        rw [← mkU_out ω l1.1, ← mkU_out ω l2.1]
        rw [mkU_eq_iff_of_finite ω Svals edistM_mem edistM_eq_zero_iff]
        filter_upwards [hsB, hlt, hm1, hm2] with n hnB hnlt hmn1 hmn2
        rw [hnB] at hmn1 hmn2
        have hex1 := (edist_set_eq_nine_iff (B n) _).mp hmn1
        have hex2 := (edist_set_eq_nine_iff (B n) _).mp hmn2
        have hfn := congrFun h12 n
        dsimp [φ] at hfn
        rw [dif_pos hnlt, dif_pos hnlt, dif_pos hex1, dif_pos hex2] at hfn
        have hxeq := (Classical.choose_spec (hinj_n n hnlt)) hfn
        rw [Classical.choose_spec hex1, Classical.choose_spec hex2, hxeq]
      have hle : Deg s ≤ Cardinal.beth (2 * idx.{u} A + 1) := by
        calc Deg s
            ≤ Cardinal.mk (ℕ → T) := Cardinal.mk_le_of_injective hφ_inj
          _ = (Cardinal.mk T) ^ Cardinal.aleph0 := mk_nat_arrow T
          _ = (Cardinal.beth (2 * idx.{u} A)) ^ Cardinal.aleph0 := by rw [Cardinal.mk_out]
          _ ≤ Cardinal.beth (2 * idx.{u} A + 1) := beth_pow_aleph0_le_succ _
      have hlt_card : Cardinal.beth (2 * idx.{u} A + 1) < κ.{u} A := by
        unfold κ
        apply Cardinal.beth_strictMono
        have : (2 * idx.{u} A + 2 : Ordinal.{u}) = (2 * idx.{u} A + 1) + 1 := by
          rw [add_assoc, one_add_one_eq_two]
        rw [this]
        exact Order.lt_succ _
      rw [hDeg] at hle
      exact not_lt_of_ge hle hlt_card
    · exfalso
      let T : Type u := (Cardinal.beth (2 * idx.{u} A + 3)).out
      have hinj_n : ∀ n ∈ Sgt, ∃ ι : T → Leaf.{u} (B n), Function.Injective ι := by
        intro n hn
        have hcard : Cardinal.beth (2 * idx.{u} A + 3) ≤ κ.{u} (B n) := by
          unfold κ
          apply Cardinal.beth_strictMono.monotone
          have hle1 : idx.{u} A + 1 ≤ idx.{u} (B n) := by
            rw [← Order.succ_eq_add_one]
            exact Order.succ_le_of_lt hn
          have h34 : (3 : Ordinal.{u}) ≤ 4 := by norm_num
          have h22 : (2 : Ordinal.{u}) + 2 = 4 := by norm_num
          calc (2 : Ordinal.{u}) * idx.{u} A + 3
              ≤ 2 * idx.{u} A + 4 := by gcongr
            _ = 2 * (idx.{u} A + 1) + 2 := by rw [mul_add, mul_one, add_assoc, h22]
            _ ≤ 2 * idx.{u} (B n) + 2 := by gcongr
        obtain ⟨e⟩ := Cardinal.out_embedding.mp hcard
        exact ⟨e, e.injective⟩
      let ψ : T → {l : Ultrapower ω M.{u} // edist s l = 9} :=
        fun t => ⟨mkU ω (fun n => if h : n ∈ Sgt then M.leaf (B n) (Classical.choose (hinj_n n h) t)
            else M.nat 0), by
          rw [← mkU_out ω s, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff]
          refine sequenceEDist_eq_of_mem ω _ _ 9 ?_
          filter_upwards [hsB, hgt] with n hnB hngt
          rw [hnB, dif_pos hngt, edist_set_leaf, if_pos rfl]⟩
      have hψ_inj : Function.Injective ψ := by
        intro t1 t2 ht
        have hq := congrArg Subtype.val ht
        have hmem := (mkU_eq_iff_of_finite ω Svals edistM_mem edistM_eq_zero_iff _ _).mp hq
        have hinter : Sgt ∩ {n | (if h : n ∈ Sgt then M.leaf (B n) (Classical.choose (hinj_n n h) t1)
            else M.nat 0) = (if h : n ∈ Sgt then M.leaf (B n) (Classical.choose (hinj_n n h) t2)
            else M.nat 0)} ∈ ω := Filter.inter_mem hgt hmem
        rcases Filter.nonempty_of_mem hinter with ⟨n, hngt, hneq⟩
        change (if h : n ∈ Sgt then M.leaf (B n) (Classical.choose (hinj_n n h) t1) else M.nat 0) =
          (if h : n ∈ Sgt then M.leaf (B n) (Classical.choose (hinj_n n h) t2) else M.nat 0) at hneq
        rw [dif_pos hngt, dif_pos hngt] at hneq
        injection hneq with _ hheq
        exact (Classical.choose_spec (hinj_n n hngt)) hheq
      have hge : Cardinal.beth (2 * idx.{u} A + 3) ≤ Deg s := by
        rw [← Cardinal.mk_out (Cardinal.beth (2 * idx.{u} A + 3))]
        exact Cardinal.mk_le_of_injective hψ_inj
      have hlt_card : κ.{u} A < Cardinal.beth (2 * idx.{u} A + 3) := by
        unfold κ
        apply Cardinal.beth_strictMono
        have h21 : (2 : Ordinal.{u}) + 1 = 3 := by norm_num
        have : (2 * idx.{u} A + 3 : Ordinal.{u}) = (2 * idx.{u} A + 2) + 1 := by
          rw [add_assoc, h21]
        rw [this]
        exact Order.lt_succ _
      rw [hDeg] at hge
      exact not_lt_of_ge hge hlt_card

private lemma extract_nat_seq (ω : Ultrafilter ℕ) (x : Ultrapower ω M.{u})
    (hx : ∃ q : Ultrapower ω M.{u}, edist x q = 5) :
    ∃ p : ℕ → ℕ, x = mkU ω (fun n => M.nat (p n)) := by
  classical
  rcases hx with ⟨q, hxq⟩
  have hmem : {n | edist (x.out n) (q.out n) = 5} ∈ ω :=
    (sequenceEDist_eq_iff_of_finite ω Svals edistM_mem x.out q.out 5).mp hxq
  let p : ℕ → ℕ := fun n =>
    if h : ∃ k : ℕ, x.out n = M.nat k then Classical.choose h else 0
  refine ⟨p, ?_⟩
  rw [← mkU_out ω x]
  rw [mkU_eq_iff_of_finite ω Svals edistM_mem edistM_eq_zero_iff]
  filter_upwards [hmem] with n hn
  rcases (edist_eq_five_iff _ _).mp hn with ⟨k, _, hk, _, _⟩
  have hex : ∃ k : ℕ, x.out n = M.nat k := ⟨k, hk⟩
  dsimp [p]
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem disproof_aux :
    ¬ (∃ ω : Ultrafilter ℕ, ((ω : Filter ℕ) ≤ Filter.cofinite) ∧
      (∀ (M : Type u) [MetricSpace M],
        ∃ f : Ultrapower ω (Ultrapower ω M) → Ultrapower ω M,
          Function.Bijective f ∧ (∀ x y, edist (f x) (f y) = edist x y))) := by
  rintro ⟨ω, hcof, hall⟩
  rcases hall M.{u} with ⟨f, hbij, hiso⟩
  have hS1 : ∀ a b : Ultrapower ω M.{u}, edist a b ∈ Svals :=
    ultrapower_edist_mem_finset ω Svals edistM_mem
  have hsep1 : ∀ a b : Ultrapower ω M.{u}, edist a b = 0 ↔ a = b :=
    ultrapower_edist_eq_zero_iff ω Svals edistM_mem edistM_eq_zero_iff
  have hf_ccSet : ∀ A : Set ℕ, f (ccSet.{u} ω A) = cSet.{u} ω A := by
    intro A
    have h6 : edist (ccSet.{u} ω A) (ccSet.{u} ω Aᶜ) = 6 := by
      rw [ccSet, ccSet, ultrapower_edist_mkU ω Svals hS1 hsep1]
      refine sequenceEDist_eq_of_mem ω _ _ 6 ?_
      filter_upwards with _
      rw [cSet, cSet, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff]
      refine sequenceEDist_eq_of_mem ω _ _ 6 ?_
      filter_upwards with _
      rw [edist_set_set, if_neg]
      intro heq
      have h0 : ((0 : ℕ) ∈ A) = ((0 : ℕ) ∈ Aᶜ) := congrArg (fun S : Set ℕ => (0 : ℕ) ∈ S) heq
      by_cases h : (0 : ℕ) ∈ A <;> simp_all
    have hf6 : ∃ q, edist (f (ccSet.{u} ω A)) q = 6 := ⟨f (ccSet.{u} ω Aᶜ), by rw [hiso, h6]⟩
    have hDeg : Deg (f (ccSet.{u} ω A)) = κ.{u} A := by
      rw [deg_eq_of_isometry hbij hiso, deg_ccSet]
    exact eq_cSet_of_deg_eq ω (f (ccSet.{u} ω A)) hf6 A hDeg
  let u : Ultrapower ω (Ultrapower ω M.{u}) :=
    mkU ω (fun i => mkU ω (fun _ => M.nat i))
  let v : Ultrapower ω (Ultrapower ω M.{u}) :=
    mkU ω (fun _ => mkU ω (fun j => M.nat j))
  have huv5 : edist u v = 5 := by
    rw [ultrapower_edist_mkU ω Svals hS1 hsep1]
    refine sequenceEDist_eq_of_mem ω _ _ 5 ?_
    filter_upwards with i
    rw [ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff]
    refine sequenceEDist_eq_of_mem ω _ _ 5 ?_
    have hne : ({i}ᶜ : Set ℕ) ∈ ω := hcof (by simp [Filter.mem_cofinite])
    filter_upwards [hne] with j hj
    rw [edist_nat_nat, if_neg (fun h => hj h.symm)]
  have hfu5 : ∃ q, edist (f u) q = 5 := ⟨f v, by rw [hiso, huv5]⟩
  have hfv5 : ∃ q, edist (f v) q = 5 := by
    refine ⟨f u, ?_⟩
    rw [hiso]
    rw [ultrapower_edist_mkU ω Svals hS1 hsep1]
    refine sequenceEDist_eq_of_mem ω _ _ 5 ?_
    filter_upwards with i
    rw [ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff]
    refine sequenceEDist_eq_of_mem ω _ _ 5 ?_
    have hne : ({i}ᶜ : Set ℕ) ∈ ω := hcof (by simp [Filter.mem_cofinite])
    filter_upwards [hne] with j hj
    rw [edist_nat_nat, if_neg (Set.mem_compl_singleton_iff.mp hj)]
  rcases extract_nat_seq ω (f u) hfu5 with ⟨p, hpu⟩
  rcases extract_nat_seq ω (f v) hfv5 with ⟨q, hqv⟩
  have hp_map : ∀ A : Set ℕ, p ⁻¹' A ∈ ω ↔ A ∈ ω := by
    intro A
    have h1 : edist u (ccSet.{u} ω A) = 8 ↔ A ∈ ω := by
      rw [ccSet, ultrapower_edist_mkU ω Svals hS1 hsep1,
        sequenceEDist_eq_iff_of_finite ω Svals hS1 _ _ 8]
      have hinner : ∀ i : ℕ, edist (mkU ω (fun _ => M.nat i)) (cSet.{u} ω A) =
          if i ∈ A then 8 else 10 := by
        intro i
        rw [cSet, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff]
        refine sequenceEDist_eq_of_mem ω _ _ _ ?_
        filter_upwards with _
        exact edist_nat_set i A
      have hset : {i : ℕ | edist (mkU ω (fun _ => M.nat i)) (cSet.{u} ω A) = 8} = A := by
        ext i
        change edist (mkU ω (fun _ => M.nat i)) (cSet.{u} ω A) = 8 ↔ i ∈ A
        rw [hinner i]
        split_ifs with hi
        · exact ⟨fun _ => hi, fun _ => rfl⟩
        · exact ⟨fun h => by norm_num at h, fun h => (hi h).elim⟩
      rw [hset]
    have h2 : edist (f u) (cSet.{u} ω A) = 8 ↔ p ⁻¹' A ∈ ω := by
      rw [hpu, cSet, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff,
        sequenceEDist_eq_iff_of_finite ω Svals edistM_mem _ _ 8]
      have hset : {n : ℕ | edist (M.nat (p n) : M.{u}) (M.set A) = 8} = p ⁻¹' A := by
        ext n
        change edist (M.nat (p n) : M.{u}) (M.set A) = 8 ↔ p n ∈ A
        rw [edist_nat_set]
        split_ifs with hn
        · exact ⟨fun _ => hn, fun _ => rfl⟩
        · exact ⟨fun h => by norm_num at h, fun h => (hn h).elim⟩
      rw [hset]
    rw [← h2, ← hf_ccSet A, hiso, h1]
  have hq_map : ∀ A : Set ℕ, q ⁻¹' A ∈ ω ↔ A ∈ ω := by
    intro A
    have h1 : edist v (ccSet.{u} ω A) = 8 ↔ A ∈ ω := by
      rw [ccSet, ultrapower_edist_mkU ω Svals hS1 hsep1,
        sequenceEDist_eq_iff_of_finite ω Svals hS1 _ _ 8]
      by_cases hA : A ∈ ω
      · have hinner : edist (mkU ω (fun j => M.nat j)) (cSet.{u} ω A) = 8 := by
          rw [cSet, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff]
          refine sequenceEDist_eq_of_mem ω _ _ 8 ?_
          filter_upwards [hA] with j hj
          rw [edist_nat_set, if_pos hj]
        simp [hinner, hA]
        exact Filter.univ_mem
      · have hAc : Aᶜ ∈ ω := (ω.mem_or_compl_mem A).resolve_left hA
        have hinner : edist (mkU ω (fun j => M.nat j)) (cSet.{u} ω A) = 10 := by
          rw [cSet, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff]
          refine sequenceEDist_eq_of_mem ω _ _ 10 ?_
          filter_upwards [hAc] with j hj
          rw [edist_nat_set, if_neg hj]
        simp [hinner, hA]
    have h2 : edist (f v) (cSet.{u} ω A) = 8 ↔ q ⁻¹' A ∈ ω := by
      rw [hqv, cSet, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff,
        sequenceEDist_eq_iff_of_finite ω Svals edistM_mem _ _ 8]
      have hset : {n : ℕ | edist (M.nat (q n) : M.{u}) (M.set A) = 8} = q ⁻¹' A := by
        ext n
        change edist (M.nat (q n) : M.{u}) (M.set A) = 8 ↔ q n ∈ A
        rw [edist_nat_set]
        split_ifs with hn
        · exact ⟨fun _ => hn, fun _ => rfl⟩
        · exact ⟨fun h => by norm_num at h, fun h => (hn h).elim⟩
      rw [hset]
    rw [← h2, ← hf_ccSet A, hiso, h1]
  have hp_fix : {n : ℕ | p n = n} ∈ ω := katetov_fixed_ae ω p hp_map
  have hq_fix : {n : ℕ | q n = n} ∈ ω := katetov_fixed_ae ω q hq_map
  have hpq_ne : {n : ℕ | p n ≠ q n} ∈ ω := by
    have h5 : edist (f u) (f v) = 5 := by rw [hiso, huv5]
    rw [hpu, hqv, ultrapower_edist_mkU ω Svals edistM_mem edistM_eq_zero_iff,
      sequenceEDist_eq_iff_of_finite ω Svals edistM_mem _ _ 5] at h5
    filter_upwards [h5] with n hn
    rw [edist_nat_nat] at hn
    split_ifs at hn with h
    · norm_num at hn
    · exact h
  have hempty : (∅ : Set ℕ) ∈ ω := by
    filter_upwards [hp_fix, hq_fix, hpq_ne] with n h1 h2 h3
    exact (h3 (h1.trans h2.symm)).elim
  exact Filter.empty_notMem _ hempty

end CounterexampleSpace

end Mo426077Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426077.main) :=
  Mo426077Disproof.disproof_aux
