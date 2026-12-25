import OMAStatements.S_mo_347671
import Mathlib

open OMA.S_mo_347671

private lemma zdeg_toCycle {X : Type} (D : EffCycle X) : zdeg (toCycle D) = (edeg D : ℤ) := by
  change (D.mapRange (fun n : ℕ => (n : ℤ)) rfl).sum (fun _ n => n) = ↑(D.sum fun _ n => n)
  rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  change D.sum (fun _ n => (n : ℤ)) = ↑(D.sum fun _ n => n)
  rw [Finsupp.sum, Finsupp.sum, Nat.cast_sum]

private lemma pos_neg_decomp {X : Type} (z : ZeroCycle X) :
    z = toCycle (OMA.S_mo_347671.posPart z) - toCycle (OMA.S_mo_347671.negPart z) := by
  ext x
  change z x = ((z x).toNat : ℤ) - ((-z x).toNat : ℤ)
  omega

private lemma edeg_pos_neg_eq_iff {X : Type} (z : ZeroCycle X) :
    zdeg z = 0 ↔ edeg (OMA.S_mo_347671.posPart z) = edeg (OMA.S_mo_347671.negPart z) := by
  have hz : z = toCycle (OMA.S_mo_347671.posPart z) - toCycle (OMA.S_mo_347671.negPart z) := pos_neg_decomp z
  nth_rw 1 [hz]
  rw [map_sub, zdeg_toCycle, zdeg_toCycle]
  omega

private lemma mumfordStep_of_mem {X : Type} (F : Set (ZeroCycle X)) (A1 A2 : ZeroCycle X)
    (hz : A1 - A2 ∈ F) : mumfordStep F A1 A2 := by
  let z := A1 - A2
  let B' : EffCycle X := (toCycle (OMA.S_mo_347671.posPart z) - A1).mapRange (fun n : ℤ => n.toNat) rfl
  let E : EffCycle X := (A1 - toCycle (OMA.S_mo_347671.posPart z)).mapRange (fun n : ℤ => n.toNat) rfl
  refine ⟨B', OMA.S_mo_347671.posPart z + E, OMA.S_mo_347671.negPart z + E, ?_, ?_, ⟨z, hz, E, rfl, rfl⟩⟩
  · ext x
    change A1 x + (((z x).toNat : ℤ) - A1 x).toNat = ((z x).toNat : ℤ) + (A1 x - ((z x).toNat : ℤ)).toNat
    omega
  · ext x
    have hdiff : A1 x - A2 x = z x := rfl
    change A2 x + (((z x).toNat : ℤ) - A1 x).toNat = ((-z x).toNat : ℤ) + (A1 x - ((z x).toNat : ℤ)).toNat
    omega

theorem OMA.solution : type_of% @OMA.S_mo_347671.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X s
    classical
    let toF : (Fin s → X) → SymDeg X s := fun u =>
      ⟨∑ i : Fin s, Finsupp.single (u i) 1, by
        rw [map_sum]; simp [edeg]⟩
    have hwd : ∀ u v : Fin s → X, (permSetoid X s).r u v → toF u = toF v := by
      rintro u v ⟨σ, hσ⟩
      apply Subtype.ext
      change ∑ i : Fin s, Finsupp.single (u i) 1 = ∑ i : Fin s, Finsupp.single (v i) 1
      calc ∑ i : Fin s, Finsupp.single (u i) 1
          = ∑ i : Fin s, Finsupp.single (u (σ i)) 1 := (Equiv.sum_comp σ fun i => Finsupp.single (u i) 1).symm
        _ = ∑ i : Fin s, Finsupp.single (v i) 1 := Finset.sum_congr rfl fun i _ => by rw [hσ i]
    let f : Quotient (permSetoid X s) → SymDeg X s := Quotient.lift toF hwd
    have hbij : Function.Bijective f := by
      constructor
      · intro a b hab
        obtain ⟨u, rfl⟩ := Quotient.exists_rep a
        obtain ⟨v, rfl⟩ := Quotient.exists_rep b
        apply Quotient.sound
        have hsum : ∑ i : Fin s, Finsupp.single (u i) 1 = ∑ i : Fin s, Finsupp.single (v i) 1 :=
          congrArg Subtype.val hab
        -- Show every fiber u⁻¹(x) and v⁻¹(x) has equal cardinality!
        have hcard : ∀ x : X,
            (Finset.univ.filter fun i : Fin s => u i = x).card =
              (Finset.univ.filter fun i : Fin s => v i = x).card := by
          intro x
          have hx := congrFun (congrArg DFunLike.coe hsum) x
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole] at hx
          exact_mod_cast hx
        have heq_fib : ∀ x : X,
            Nonempty ({i : Fin s // v i = x} ≃ {i : Fin s // u i = x}) := fun x =>
          ⟨Fintype.equivOfCardEq (by
            simp only [Fintype.card_subtype]
            exact (hcard x).symm)⟩
        let e : Fin s ≃ Fin s :=
          (Equiv.sigmaFiberEquiv v).symm.trans
            ((Equiv.sigmaCongrRight fun x => (heq_fib x).some).trans
              (Equiv.sigmaFiberEquiv u))
        refine ⟨e, fun i => ?_⟩
        exact ((heq_fib (v i)).some ⟨i, rfl⟩).2
      · rintro ⟨D, hD⟩
        have hms_card : D.toMultiset.card = s := by
          rw [Finsupp.card_toMultiset]
          exact hD
        obtain ⟨l, hl⟩ := Quotient.exists_rep D.toMultiset
        have hl_len : l.length = s := by
          have : (Multiset.ofList l).card = s := by
            rw [show Multiset.ofList l = D.toMultiset from hl]
            exact hms_card
          simpa using this
        let u : Fin s → X := fun i => l.get (i.cast hl_len.symm)
        refine ⟨Quotient.mk _ u, Subtype.ext ?_⟩
        ext x
        have hcnt : (∑ i : Fin s, Finsupp.single (u i) 1) x = Multiset.count x D.toMultiset := by
          rw [← hl]
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
          change (Finset.univ.filter fun i : Fin s => l.get (i.cast hl_len.symm) = x).card =
            Multiset.count x (Multiset.ofList l)
          rw [Multiset.coe_count, List.count_eq_length_filter]
          have hof : List.ofFn u = l := by
            apply List.ext_get (by simp [hl_len])
            intro i h1 h2
            simp [u]
          rw [show (l.filter fun x_1 => x_1 == x).length = ((List.ofFn u).filter fun x_1 => x_1 == x).length by rw [hof]]
          simp only [List.ofFn_eq_map, List.filter_map, List.length_map]
          change (Finset.univ.filter fun i : Fin s => u i = x).card =
            ((List.finRange s).filter fun i => (fun a => a == x) (u i)).length
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange s).filter _)]
          congr 1; ext i; simp
        change (∑ i : Fin s, Finsupp.single (u i) 1) x = D x
        rw [hcnt, Finsupp.count_toMultiset]
    exact ⟨Equiv.ofBijective f hbij⟩
  · intro X G _ _ D g hinv
    let e : X ≃ X := MulAction.toPerm g
    ext y
    change (D.mapDomain e) y = D y
    rw [show y = e (e.symm y) from (e.apply_symm_apply y).symm,
      Finsupp.mapDomain_apply e.injective]
    exact (hinv (e.symm y)).symm
  · intro X z
    refine ⟨pos_neg_decomp z, ?_, edeg_pos_neg_eq_iff z, ?_⟩
    · intro x
      change min ((z x).toNat) ((-z x).toNat) = 0
      omega
    · intro D1 D2 hD hmin
      constructor <;> ext x
      · have hx := congrFun (congrArg DFunLike.coe hD) x
        have hm := hmin x
        change z x = (D1 x : ℤ) - (D2 x : ℤ) at hx
        change D1 x = (z x).toNat
        omega
      · have hx := congrFun (congrArg DFunLike.coe hD) x
        have hm := hmin x
        change z x = (D1 x : ℤ) - (D2 x : ℤ) at hx
        change D2 x = (-z x).toNat
        omega
  · intro X F A1 A2
    constructor
    · intro h
      induction h with
      | rel x y hxy =>
        obtain ⟨B, D1, D2, h1, h2, z, hz, E, rfl, rfl⟩ := hxy
        have hsub : x - y = z := by
          have : (x + toCycle B) - (y + toCycle B) = toCycle (OMA.S_mo_347671.posPart z + E) - toCycle (OMA.S_mo_347671.negPart z + E) := by
            rw [h1, h2]
          simp only [map_add, add_sub_add_right_eq_sub] at this
          rw [this, ← pos_neg_decomp z]
        change x - y ∈ AddSubgroup.closure F
        rw [hsub]
        exact AddSubgroup.subset_closure hz
      | refl x =>
        change x - x ∈ AddSubgroup.closure F
        rw [sub_self]; exact zero_mem _
      | symm x y _ ih =>
        change y - x ∈ AddSubgroup.closure F
        rw [show y - x = -(x - y) by abel]
        exact neg_mem ih
      | trans x y z _ _ ih1 ih2 =>
        change x - z ∈ AddSubgroup.closure F
        rw [show x - z = (x - y) + (y - z) by abel]
        exact add_mem ih1 ih2
    · intro hf
      change A1 - A2 ∈ AddSubgroup.closure F at hf
      have hgen : ∀ d ∈ AddSubgroup.closure F, ∀ A : ZeroCycle X,
          Relation.EqvGen (mumfordStep F) (A + d) A := by
        intro d hd
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hd
        · intro z hz A
          exact Relation.EqvGen.rel _ _ (mumfordStep_of_mem F (A + z) A (by simpa using hz))
        · intro A; simpa using Relation.EqvGen.refl A
        · intro x y _ _ ihx ihy A
          rw [show A + (x + y) = (A + y) + x by abel]
          exact Relation.EqvGen.trans _ _ _ (ihx (A + y)) (ihy A)
        · intro x _ ihx A
          have := ihx (A + (-x))
          rw [show A + -x + x = A by abel] at this
          exact Relation.EqvGen.symm _ _ this
      have := hgen (A1 - A2) hf A2
      rwa [show A2 + (A1 - A2) = A1 by abel] at this
  · intro X F1 F2 A1 A2
    have hcl : AddSubgroup.closure (F1 ∪ F2) = AddSubgroup.closure F1 ⊔ AddSubgroup.closure F2 :=
      AddSubgroup.closure_union F1 F2
    rw [← hcl]
    constructor
    · intro h
      induction h with
      | rel x y hxy =>
        obtain ⟨B, D1, D2, h1, h2, z, hz, E, rfl, rfl⟩ := hxy
        have hsub : x - y = z := by
          have : (x + toCycle B) - (y + toCycle B) = toCycle (OMA.S_mo_347671.posPart z + E) - toCycle (OMA.S_mo_347671.negPart z + E) := by
            rw [h1, h2]
          simp only [map_add, add_sub_add_right_eq_sub] at this
          rw [this, ← pos_neg_decomp z]
        rw [hsub]; exact AddSubgroup.subset_closure hz
      | refl x => rw [sub_self]; exact zero_mem _
      | symm x y _ ih => rw [show y - x = -(x - y) by abel]; exact neg_mem ih
      | trans x y z _ _ ih1 ih2 => rw [show x - z = (x - y) + (y - z) by abel]; exact add_mem ih1 ih2
    · intro hf
      have hgen : ∀ d ∈ AddSubgroup.closure (F1 ∪ F2), ∀ A : ZeroCycle X,
          Relation.EqvGen (mumfordStep (F1 ∪ F2)) (A + d) A := by
        intro d hd
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hd
        · intro z hz A
          exact Relation.EqvGen.rel _ _ (mumfordStep_of_mem (F1 ∪ F2) (A + z) A (by simpa using hz))
        · intro A; simpa using Relation.EqvGen.refl A
        · intro x y _ _ ihx ihy A
          rw [show A + (x + y) = (A + y) + x by abel]
          exact Relation.EqvGen.trans _ _ _ (ihx (A + y)) (ihy A)
        · intro x _ ihx A
          have := ihx (A + (-x))
          rw [show A + -x + x = A by abel] at this
          exact Relation.EqvGen.symm _ _ this
      have := hgen (A1 - A2) hf A2
      rwa [show A2 + (A1 - A2) = A1 by abel] at this
  · intro G _ htf p q h2
    exact sub_eq_zero.mp (htf (p - q) h2)
  · intro X _ p q hpq
    refine ⟨?_, ?_, ?_⟩
    · rw [map_sub]; simp [zdeg]
    · rintro ⟨_, _, _, _, _, z, hz, _, _, _⟩
      exact hz
    · rintro ⟨f, h1, h2⟩
      exact hpq (h1.symm.trans h2)
