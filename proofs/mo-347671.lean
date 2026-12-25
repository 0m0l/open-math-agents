import OMAStatements.S_mo_347671

open OMA.S_mo_347671

private theorem decomp {X : Type} (z : ZeroCycle X) :
    z = toCycle (OMA.S_mo_347671.posPart z) - toCycle (OMA.S_mo_347671.negPart z) := by
  ext x
  change z x = (↑(z x).toNat : ℤ) - ↑(-z x).toNat
  omega

private theorem deg_cast {X : Type} (d : EffCycle X) :
    zdeg (toCycle d) = (edeg d : ℤ) := by
  classical
  change (d.mapRange (fun n : ℕ => (n : ℤ)) rfl).sum (fun _ n => n) =
    Int.ofNat (d.sum (fun _ n => n))
  rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  simp [Finsupp.sum, Nat.cast_sum]

private theorem orbit (X : Type) (s : ℕ) :
    Nonempty (Quotient (permSetoid X s) ≃ SymDeg X s) := by
  classical
  let f (u : Fin s → X) : Sym X s := Sym.ofVector (List.Vector.ofFn u)
  have respects (u v : Fin s → X) (h : (permSetoid X s).r u v) : f u = f v := by
    obtain ⟨σ, hσ⟩ := h
    have hv : u ∘ σ = v := funext hσ
    apply Sym.sound
    change (List.Vector.ofFn u).toList.Perm (List.Vector.ofFn v).toList
    rw [List.Vector.toList_ofFn, List.Vector.toList_ofFn, ← hv]
    exact (σ.ofFn_comp_perm u).symm
  let q : Quotient (permSetoid X s) → Sym X s := Quotient.lift f respects
  refine ⟨(Equiv.ofBijective q ⟨?_, ?_⟩).trans (Sym.equivNatSum X s)⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro u v h
    apply Quotient.sound
    change f u = f v at h
    have hm := congrArg Subtype.val h
    change ((List.Vector.ofFn u).toList : Multiset X) =
      ((List.Vector.ofFn v).toList : Multiset X) at hm
    have hp : (List.Vector.ofFn u).toList.Perm (List.Vector.ofFn v).toList :=
      Quotient.exact hm
    have count (w : Fin s → X) (x : X) : Fintype.card {i // w i = x} =
        (List.Vector.ofFn w).toList.count x := by
      rw [Fintype.card_subtype]
      simpa only [List.Vector.get_ofFn] using
        Fin.card_filter_univ_eq_vector_get_eq_count x (List.Vector.ofFn w)
    let e (x : X) : {i // v i = x} ≃ {i // u i = x} :=
      Fintype.equivOfCardEq (by rw [count, count, hp.count_eq x])
    exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  · intro d
    obtain ⟨l, hl⟩ := Quotient.exists_rep d.val
    have hc := congrArg Multiset.card hl
    change Multiset.card (l : Multiset X) = Multiset.card d.val at hc
    have hlen : l.length = s := (Multiset.coe_card l).symm.trans (hc.trans d.property)
    let v : List.Vector X s := ⟨l, hlen⟩
    refine ⟨Quotient.mk _ v.get, Subtype.ext ?_⟩
    change ((List.Vector.ofFn v.get).toList : Multiset X) = d.val
    rw [List.Vector.ofFn_get]
    exact hl

private theorem step_origin {X : Type} {F : Set (ZeroCycle X)}
    {z : ZeroCycle X} (hz : z ∈ F) (b : ZeroCycle X) :
    mumfordStep F (z + b) b := by
  refine ⟨OMA.S_mo_347671.negPart b + OMA.S_mo_347671.negPart z, OMA.S_mo_347671.posPart z + OMA.S_mo_347671.posPart b,
    OMA.S_mo_347671.negPart z + OMA.S_mo_347671.posPart b, ?_, ?_, z, hz, OMA.S_mo_347671.posPart b, rfl, rfl⟩
  · rw [map_add, map_add]
    nth_rw 1 [decomp z]
    nth_rw 1 [decomp b]
    abel
  · rw [map_add, map_add]
    nth_rw 1 [decomp b]
    abel

private theorem rel {X : Type} (F : Set (ZeroCycle X)) (a b : ZeroCycle X) :
    Relation.EqvGen (mumfordStep F) a b ↔ fultonRel F a b := by
  constructor
  · intro h
    change a - b ∈ AddSubgroup.closure F
    induction h with
    | rel x y h =>
      obtain ⟨c, d, e, hd, he, z, hz, k, rfl, rfl⟩ := h
      have eq : x - y = z := by
        rw [map_add] at hd he
        calc
          x - y = (x + toCycle c) - (y + toCycle c) := by abel
          _ = toCycle (OMA.S_mo_347671.posPart z) - toCycle (OMA.S_mo_347671.negPart z) := by
            rw [hd, he]
            abel
          _ = z := (decomp z).symm
      rw [eq]
      exact AddSubgroup.subset_closure hz
    | refl x => simp
    | symm x y _ ih =>
      rw [← neg_sub]
      exact (AddSubgroup.closure F).neg_mem ih
    | trans x y z _ _ hxy hyz =>
      rw [← sub_add_sub_cancel x y z]
      exact (AddSubgroup.closure F).add_mem hxy hyz
  · intro h
    let S : AddSubgroup (ZeroCycle X) :=
      { carrier := {d | ∀ c, Relation.EqvGen (mumfordStep F) (d + c) c}
        zero_mem' := by
          intro c
          simpa using (Relation.EqvGen.refl (r := mumfordStep F) c)
        add_mem' := by
          intro x y hx hy c
          simpa only [add_assoc] using
            (Relation.EqvGen.trans _ _ _ (hx (y + c)) (hy c))
        neg_mem' := by
          intro x hx c
          have hr := hx (-x + c)
          rw [← add_assoc, add_neg_cancel, zero_add] at hr
          exact Relation.EqvGen.symm _ _ hr }
    have hs : AddSubgroup.closure F ≤ S := by
      rw [AddSubgroup.closure_le]
      exact fun z hz c => Relation.EqvGen.rel _ _ (step_origin hz c)
    have hh : ∀ c, Relation.EqvGen (mumfordStep F) (a - b + c) c := hs h
    simpa using hh b

theorem OMA.solution : type_of% @OMA.S_mo_347671.main := by
  refine ⟨orbit, ?_, ?_, fun _ => rel, ?_, ?_, ?_⟩
  · intro X G _ _ D g h
    ext x
    have hf : Function.Injective (fun x : X => g • x) :=
      (MulAction.toPerm g).injective
    have hx : g • (g⁻¹ • x) = x := smul_inv_smul g x
    calc
      D.mapDomain (fun y => g • y) x =
          D.mapDomain (fun y => g • y) (g • (g⁻¹ • x)) := congrArg _ hx.symm
      _ = D (g⁻¹ • x) := Finsupp.mapDomain_apply hf D _
      _ = D x := (h _).symm.trans (congrArg D hx)
  · intro X z
    refine ⟨decomp z, ?_, ?_, ?_⟩
    · intro x
      change min (z x).toNat (-z x).toNat = 0
      omega
    · have hz := congrArg zdeg (decomp z)
      rw [map_sub, deg_cast, deg_cast] at hz
      omega
    · intro d e h dis
      constructor <;> ext x
      all_goals
        have hx := DFunLike.congr_fun h x
        change z x = (↑(d x) : ℤ) - ↑(e x) at hx
        have hd := dis x
      · change d x = (z x).toNat
        omega
      · change e x = (-z x).toNat
        omega
  · intro X F1 F2 a b
    rw [rel, fultonRel, AddSubgroup.closure_union]
  · intro G _ h p q hp
    exact sub_eq_zero.mp (h _ hp)
  · intro X _ p q h
    refine ⟨?_, ?_, ?_⟩
    · rw [map_sub]
      simp [zdeg, Finsupp.sum_single_index]
    · rintro ⟨_, _, _, _, _, z, hz, _⟩
      exact hz
    · rintro ⟨f, hp, hq⟩
      exact h (hp.symm.trans hq)
