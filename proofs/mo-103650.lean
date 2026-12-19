import OMAStatements.S_mo_103650

open OMA.S_mo_103650

namespace OMA.P_mo_103650

lemma split_card {A : Type} [Finite A] (p q : A → Prop) :
    Nat.card {x // p x} = Nat.card {x // p x ∧ q x} + Nat.card {x // p x ∧ ¬ q x} := by
  classical
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q),
      ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun x => ¬ q x)),
      ← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl fun x : {x // p x} => q x.val)).symm

lemma card_iff {A : Type} (p q : A → Prop) (h : ∀ x, p x ↔ q x) :
    Nat.card {x // p x} = Nat.card {x // q x} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

noncomputable def repr {V : Type} {u v : V} (h : u ≠ v) (x : V) : {w : V // w ≠ v} := by
  classical
  exact if hx : x = v then ⟨u, h⟩ else ⟨x, hx⟩

lemma repr_val {V : Type} {u v : V} (h : u ≠ v) (x : V) :
    x = (repr h x).val ∨ (x = v ∧ (repr h x).val = u) := by
  classical
  by_cases hx : x = v <;> simp [repr, hx]

lemma repr_sub {V : Type} {u v : V} (h : u ≠ v) (x : {w : V // w ≠ v}) :
    repr h x.val = x := by
  classical
  simp [repr, x.property]

lemma contraction {V : Type} (G : SimpleGraph V) (u v : V) (h : u ≠ v) (m : ℕ) :
    bchi (contract G u v) m =
      Nat.card {c : V → Option (Fin m) // IsValid (G.deleteEdges {s(u,v)}) m c ∧ c u = c v} := by
  classical
  let r := repr h
  have ru : r u = ⟨u,h⟩ := repr_sub h ⟨u,h⟩
  have rv : r v = ⟨u,h⟩ := by simp [r, repr]
  have lift_valid (c : {w : V // w ≠ v} → Option (Fin m))
      (hc : IsValid (contract G u v) m c) :
      IsValid (G.deleteEdges {s(u,v)}) m (c ∘ r) := by
    intro x y hxy he
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
    have hx := repr_val h x
    have hy := repr_val h y
    have hr : r x ≠ r y := by
      intro hh
      have hv := congrArg Subtype.val hh
      change (repr h x).val = (repr h y).val at hv
      obtain hx | ⟨hx, hx'⟩ := hx <;> obtain hy | ⟨hy, hy'⟩ := hy
      · exact hxy.1.ne (hx.trans (hv.trans hy.symm))
      · exact hxy.2 (Sym2.eq_iff.mpr (Or.inl ⟨by rw [hx,hv,hy'],hy⟩))
      · exact hxy.2 (Sym2.eq_iff.mpr (Or.inr ⟨hx,by rw [hy,← hv,hx']⟩))
      · exact hxy.1.ne (hx.trans hy.symm)
    exact hc _ _ ⟨hr,x,y,hxy.1,hx,hy⟩ he
  have restrict_valid (c : V → Option (Fin m))
      (hc : IsValid (G.deleteEdges {s(u,v)}) m c) (he : c u = c v) :
      IsValid (contract G u v) m (fun x => c x.val) := by
    intro a b hab hc'
    obtain ⟨hne,x,y,hxy,hx,hy⟩ := hab
    have hx' : c x = c a.val := by
      rcases hx with hx | ⟨hx,ha⟩ <;> simp_all
    have hy' : c y = c b.val := by
      rcases hy with hy | ⟨hy,hb⟩ <;> simp_all
    have rx : r x = a := by
      rcases hx with hx | ⟨hx,ha⟩
      · rw [hx]; exact repr_sub h a
      · rw [hx,rv]; exact Subtype.ext ha.symm
    have ry : r y = b := by
      rcases hy with hy | ⟨hy,hb⟩
      · rw [hy]; exact repr_sub h b
      · rw [hy,rv]; exact Subtype.ext hb.symm
    have hd : (G.deleteEdges {s(u,v)}).Adj x y := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hxy, ?_⟩
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        exact hne (by rw [← rx,← ry,ru,rv])
    exact hx'.symm.trans (hc x y hd (hx'.trans (hc'.trans hy'.symm)))
  unfold bchi
  apply Nat.card_congr
  refine ⟨fun c => ⟨c.val ∘ r,lift_valid c.val c.property,by simp [Function.comp_def,ru,rv]⟩,
    fun c => ⟨fun x => c.val x.val,restrict_valid c.val c.property.1 c.property.2⟩, ?_, ?_⟩
  · intro c
    apply Subtype.ext
    funext x
    change c.val (repr h x.val) = c.val x
    rw [repr_sub h x]
  · intro c
    apply Subtype.ext
    funext x
    change c.val (r x).val = c.val x
    rcases repr_val h x with hx | ⟨hx,hy⟩
    · rw [← hx]
    · rw [hy,hx]; exact c.property.2

lemma extraction {V : Type} (G : SimpleGraph V) (u v : V) (m : ℕ) :
    bchi (G.induce {w | w ≠ u ∧ w ≠ v}) m =
      Nat.card {c : V → Option (Fin m) // IsValid G m c ∧ c u = none ∧ c v = none} := by
  classical
  let S := {w : V | w ≠ u ∧ w ≠ v}
  let lift (c : S → Option (Fin m)) (x : V) := if hx : x ∈ S then c ⟨x,hx⟩ else none
  have valid (c : S → Option (Fin m)) (hc : IsValid (G.induce S) m c) :
      IsValid G m (lift c) := by
    intro x y hxy he
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simp only [lift, dif_pos hx, dif_pos hy] at he ⊢
        exact hc ⟨x,hx⟩ ⟨y,hy⟩ hxy he
      · simpa [lift, hy] using he
    · simp [lift,hx]
  unfold bchi
  apply Nat.card_congr
  refine ⟨fun c => ⟨lift c.val, valid c.val c.property, by simp [lift,S],by simp [lift,S]⟩,
    fun c => ⟨fun x => c.val x.val,fun x y hxy he => c.property.1 x.val y.val hxy he⟩,?_,?_⟩
  · intro c
    apply Subtype.ext
    funext x
    simp [lift,x.property]
  · intro c
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · simp [lift,hx]
    · have hx' : x = u ∨ x = v := by
        by_contra hh
        exact hx (by simp [S, not_or.mp hh])
      rcases hx' with rfl | rfl
      · simp [lift,S,c.property.2.1]
      · simp [lift,S,c.property.2.2]

lemma recurrence (V : Type) [Finite V] (G : SimpleGraph V) (u v : V)
    (h : G.Adj u v) (m : ℕ) :
    bchi G m + bchi (contract G u v) m =
      bchi (G.deleteEdges {s(u,v)}) m + bchi (G.induce {w | w ≠ u ∧ w ≠ v}) m := by
  classical
  let D := IsValid (G.deleteEdges {s(u,v)}) m
  let P := IsValid G m
  let E := fun c : V → Option (Fin m) => c u = c v
  have hp (c) : P c ↔ D c ∧ (E c → c u = none) := by
    constructor
    · intro hc
      exact ⟨fun x y hxy => hc x y (SimpleGraph.deleteEdges_adj.mp hxy).1, hc u v h⟩
    · rintro ⟨hc,he⟩ x y hxy hcol
      by_cases hh : s(x,y) = s(u,v)
      · rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact he hcol
        · exact hcol.trans (he hcol.symm)
      · exact hc x y (SimpleGraph.deleteEdges_adj.mpr ⟨hxy,by simpa using hh⟩) hcol
  have ha := split_card D P
  have hb := split_card (fun c => D c ∧ E c) P
  have h1 : Nat.card {c // D c ∧ P c} = Nat.card {c // P c} :=
    card_iff _ _ (fun c => ⟨And.right,fun hc => ⟨((hp c).mp hc).1,hc⟩⟩)
  have h2 : Nat.card {c // (D c ∧ E c) ∧ ¬ P c} = Nat.card {c // D c ∧ ¬ P c} :=
    card_iff _ _ (by intro c; rw [hp c]; tauto)
  have h3 : Nat.card {c // (D c ∧ E c) ∧ P c} =
      Nat.card {c // P c ∧ c u = none ∧ c v = none} :=
    card_iff _ _ (by
      intro c
      constructor
      · rintro ⟨⟨hd,he⟩,hc⟩
        have hn := ((hp c).mp hc).2 he
        exact ⟨hc,hn,he.symm.trans hn⟩
      · rintro ⟨hc,hu,hv⟩
        exact ⟨⟨((hp c).mp hc).1,hu.trans hv.symm⟩,hc⟩)
  rw [h1] at ha
  rw [h2,h3] at hb
  rw [contraction G u v h.ne,extraction]
  change Nat.card {c // P c} + Nat.card {c // D c ∧ E c} =
    Nat.card {c // D c} + Nat.card {c // P c ∧ c u = none ∧ c v = none}
  omega

lemma poly (V : Type) [Finite V] (G : SimpleGraph V) :
    ∃ p : Polynomial ℤ, ∀ m : ℕ, (bchi G m : ℤ) = p.eval ((m : ℤ) + 1) := by
  classical
  have H (n : ℕ) : ∀ (W : Type) [Finite W], Nat.card W = n →
      ∀ F : SimpleGraph W, ∃ p : Polynomial ℤ,
        ∀ m : ℕ, (bchi F m : ℤ) = p.eval ((m : ℤ) + 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W fw hn F
      letI := Fintype.ofFinite W
      have K (k : ℕ) : ∀ J : SimpleGraph W, Nat.card J.edgeSet = k →
          ∃ p : Polynomial ℤ, ∀ m : ℕ, (bchi J m : ℤ) = p.eval ((m : ℤ) + 1) := by
        induction k using Nat.strong_induction_on with
        | h k ik =>
          intro J hk
          by_cases HJ : ∃ u v, J.Adj u v
          · obtain ⟨u,v,hadj⟩ := HJ
            let D := J.deleteEdges {s(u,v)}
            have hd : Nat.card D.edgeSet < k := by
              rw [← hk]
              apply Set.Finite.card_lt_card (Set.toFinite _)
              rw [SimpleGraph.edgeSet_deleteEdges]
              apply Set.ssubset_iff_subset_ne.mpr
              refine ⟨Set.sdiff_subset, ?_⟩
              intro hEq
              have hm : s(u,v) ∈ J.edgeSet := hadj
              rw [← hEq] at hm
              exact hm.2 (Set.mem_singleton _)
            obtain ⟨pd,hpd⟩ := ik _ hd D rfl
            have hc : Nat.card {w : W // w ≠ v} < n := by
              rw [← hn]
              simpa only [Nat.card_eq_fintype_card] using
                (Fintype.card_subtype_lt (p := fun w : W => w ≠ v) (x := v) (by simp))
            have he : Nat.card {w : W // w ≠ u ∧ w ≠ v} < n := by
              rw [← hn]
              simpa only [Nat.card_eq_fintype_card] using
                (Fintype.card_subtype_lt (p := fun w : W => w ≠ u ∧ w ≠ v) (x := v) (by simp))
            obtain ⟨pc,hpc⟩ := ih _ hc _ rfl (contract J u v)
            obtain ⟨pe,hpe⟩ := ih _ he _ rfl (J.induce {w | w ≠ u ∧ w ≠ v})
            refine ⟨pd + pe - pc, fun m => ?_⟩
            have hr := recurrence W J u v hadj m
            have hri : (bchi J m : ℤ) + bchi (contract J u v) m =
                bchi D m + bchi (J.induce {w | w ≠ u ∧ w ≠ v}) m := by exact_mod_cast hr
            simp only [Polynomial.eval_sub, Polynomial.eval_add, ← hpd, ← hpc, ← hpe]
            omega
          · refine ⟨Polynomial.X ^ n, fun m => ?_⟩
            have hb : bchi J m = (m+1)^n := by
              unfold bchi
              have hh (c : W → Option (Fin m)) : IsValid J m c :=
                fun x y hxy _ => (HJ ⟨x,y,hxy⟩).elim
              have hop : Nat.card (Option (Fin m)) = m+1 := by simp [Nat.card_eq_fintype_card]
              rw [Nat.card_congr (Equiv.subtypeUnivEquiv hh), Nat.card_fun, hop, hn]
            rw [hb]
            simp
      exact K _ F rfl
  exact H _ V rfl G

end OMA.P_mo_103650

theorem OMA.solution : type_of% @OMA.S_mo_103650.main := by
  exact ⟨OMA.P_mo_103650.recurrence, OMA.P_mo_103650.poly⟩
