import OMAStatements.S_oeis_a385156

namespace OMA.X_oeis_a385156

open OMA.S_oeis_a385156
open scoped Classical

variable {n : ℕ}

/-- The bit assignment of a graph. -/
noncomputable def val (G : SimpleGraph (V n)) : Key n → Bool
  | .inl (u, v) => decide (G.Adj u v)
  | .inr b => b

/-- An obstruction is present in a graph. -/
def Holds (G : SimpleGraph (V n)) (b : Events n) : Prop :=
  ∀ i j, event b i j → val G i = val G j

/-- A permutation is an automorphism of a graph. -/
def Fix (p : Equiv.Perm (V n)) (G : SimpleGraph (V n)) : Prop :=
  ∀ u v, G.Adj u v ↔ G.Adj (p u) (p v)

lemma side_adj (G : SimpleGraph (V n)) (b : Bool) (u v : V n) :
    (Side G b).Adj u v ↔ u ≠ v ∧ decide (G.Adj u v) = b := by
  cases b
  · simp [Side, SimpleGraph.compl_adj]
  · simp only [Side, if_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨G.ne_of_adj h, h⟩, fun h => h.2⟩

lemma holds_module (G : SimpleGraph (V n)) (s : Modules n) :
    Holds G (.inl s) ↔ Module G s.val := by
  constructor
  · intro h w hw u hu v hv
    have := h (edge w u) (edge w v) ⟨w, hw, u, hu, v, hv, rfl, rfl⟩
    simpa [val] using this
  · rintro h i j ⟨w, hw, u, hu, v, hv, rfl, rfl⟩
    simpa [val] using h w hw u hu v hv

lemma holds_split (G : SimpleGraph (V n)) (s : Finset (V n)) :
    Holds G (.inr (.inl s)) ↔
      (G.IsClique (s : Set (V n)) ∧ G.IsIndepSet ((s : Set (V n))ᶜ)) := by
  constructor
  · intro h
    constructor
    · intro u hu v hv huv
      have := h (edge u v) (pin true) ⟨u, v, huv, rfl, Or.inl ⟨hu, hv, rfl⟩⟩
      simpa [val] using this
    · intro u hu v hv huv
      have := h (edge u v) (pin false) ⟨u, v, huv, rfl, Or.inr ⟨hu, hv, rfl⟩⟩
      simpa [val] using this
  · rintro ⟨h1, h2⟩ i j ⟨u, v, huv, rfl, h | h⟩
    · obtain ⟨hu, hv, rfl⟩ := h
      simpa [val] using h1 hu hv huv
    · obtain ⟨hu, hv, rfl⟩ := h
      have := h2 (show u ∈ ((s : Set (V n))ᶜ) from hu) (show v ∈ ((s : Set (V n))ᶜ) from hv) huv
      simpa [val] using this

lemma holds_nbr (G : SimpleGraph (V n)) (p : NamedNeighbor n) (b : Bool) :
    Holds G (.inr (.inr (.inl (p, b)))) ↔
      ((Side G b).Adj p.val.1 p.val.2 ∧ ∀ w, (Side G b).Adj p.val.1 w → w = p.val.2) := by
  constructor
  · intro h
    have key : ∀ w : V n, w ≠ p.val.1 →
        decide (G.Adj p.val.1 w) = (if w = p.val.2 then b else !b) := by
      intro w hw
      exact h (edge p.val.1 w) (pin (if w = p.val.2 then b else !b)) ⟨w, hw, rfl, rfl⟩
    constructor
    · rw [side_adj]
      refine ⟨p.2, ?_⟩
      have := key p.val.2 (Ne.symm p.2)
      simpa using this
    · intro w hw
      rw [side_adj] at hw
      by_contra hne
      have := key w (Ne.symm hw.1)
      rw [if_neg hne, hw.2] at this
      cases b <;> simp at this
  · rintro ⟨h1, h2⟩ i j ⟨w, hw, rfl, rfl⟩
    show decide (G.Adj p.val.1 w) = (if w = p.val.2 then b else !b)
    by_cases hwp : w = p.val.2
    · rw [if_pos hwp, hwp]
      exact ((side_adj G b _ _).1 h1).2
    · rw [if_neg hwp]
      have h3 : ¬ (Side G b).Adj p.val.1 w := fun h => hwp (h2 w h)
      rw [side_adj] at h3
      have h4 : decide (G.Adj p.val.1 w) ≠ b := fun h => h3 ⟨Ne.symm hw, h⟩
      revert h4
      cases b <;> cases decide (G.Adj p.val.1 w) <;> simp

lemma holds_path (G : SimpleGraph (V n)) (e : Fin 5 ↪ V n) (b : Bool) :
    Holds G (.inr (.inr (.inr (e, b)))) ↔
      ∀ u v : Fin 5, (Side G b).Adj (e u) (e v) ↔ (SimpleGraph.pathGraph 5).Adj u v := by
  constructor
  · intro h u v
    by_cases huv : u = v
    · subst huv
      simp
    · have := h (edge (e u) (e v))
        (pin (if (SimpleGraph.pathGraph 5).Adj u v then b else !b)) ⟨u, v, huv, rfl, rfl⟩
      have this2 : decide (G.Adj (e u) (e v)) =
          (if (SimpleGraph.pathGraph 5).Adj u v then b else !b) := this
      rw [side_adj]
      constructor
      · rintro ⟨-, h2⟩
        by_contra hp
        rw [if_neg hp, h2] at this2
        cases b <;> simp at this2
      · intro hp
        rw [if_pos hp] at this2
        exact ⟨fun h => huv (e.injective h), this2⟩
  · rintro h i j ⟨u, v, huv, rfl, rfl⟩
    show decide (G.Adj (e u) (e v)) = (if (SimpleGraph.pathGraph 5).Adj u v then b else !b)
    have h1 := h u v
    rw [side_adj] at h1
    by_cases hp : (SimpleGraph.pathGraph 5).Adj u v
    · rw [if_pos hp]
      exact (h1.2 hp).2
    · rw [if_neg hp]
      have h4 : decide (G.Adj (e u) (e v)) ≠ b :=
        fun h5 => hp (h1.1 ⟨fun h6 => huv (e.injective h6), h5⟩)
      revert h4
      cases b <;> cases decide (G.Adj (e u) (e v)) <;> simp

lemma good_iff (G : SimpleGraph (V n)) : Good G ↔ ∀ b : Events n, ¬ Holds G b := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ b
    rcases b with s | s | ⟨p, b⟩ | ⟨e, b⟩
    · rw [holds_module]
      exact h1 s.val s.2.1 s.2.2
    · rw [holds_split]
      exact fun h => h2 ⟨s, h⟩
    · rw [holds_nbr]
      rintro ⟨ha, hb⟩
      exact h3 b p.val.1 ⟨p.val.2, ha, hb⟩
    · rw [holds_path]
      intro h
      exact h4 b ⟨⟨e, fun {u v} => h u v⟩⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs1 hs2 hm
      exact h (.inl ⟨s, hs1, hs2⟩) ((holds_module G ⟨s, hs1, hs2⟩).2 hm)
    · rintro ⟨s, hs⟩
      exact h (.inr (.inl s)) ((holds_split G s).2 hs)
    · rintro b v ⟨w, ha, hb⟩
      have hne : v ≠ w := ((side_adj G b v w).1 ha).1
      exact h (.inr (.inr (.inl (⟨(v, w), hne⟩, b))))
        ((holds_nbr G ⟨(v, w), hne⟩ b).2 ⟨ha, hb⟩)
    · rintro b ⟨f⟩
      exact h (.inr (.inr (.inr (f.toEmbedding, b))))
        ((holds_path G f.toEmbedding b).2 (fun u v => f.map_rel_iff))

lemma val_equations (p : Equiv.Perm (V n)) (s : Finset (Events n)) (G : SimpleGraph (V n))
    (hF : Fix p G) (hH : ∀ b ∈ s, Holds G b) :
    ∀ i j, Relation.EqvGen (equations p s) i j → val G i = val G j := by
  intro i j h
  induction h with
  | rel i j h =>
    rcases h with (⟨u, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩) | ⟨u, v, rfl, rfl⟩ | ⟨b, hb, h⟩
    · simp [val]
    · simp [val, G.adj_comm u v]
    · simpa [val] using hF u v
    · exact hH b hb _ _ h
  | refl i => rfl
  | symm i j _ ih => exact ih.symm
  | trans i j k _ _ ih1 ih2 => exact ih1.trans ih2

lemma card_bits {C : Type} [Finite C] (c0 c1 : C) :
    Nat.card {f : C → Bool // f c0 = false ∧ f c1 = true} =
      if c0 = c1 then 0 else 2 ^ Nat.card {c : C // c ≠ c0 ∧ c ≠ c1} := by
  split_ifs with h
  · subst h
    have : IsEmpty {f : C → Bool // f c0 = false ∧ f c0 = true} :=
      ⟨fun f => by have := f.2.1.symm.trans f.2.2; simp at this⟩
    simp
  · have e : {f : C → Bool // f c0 = false ∧ f c1 = true} ≃ ({c : C // c ≠ c0 ∧ c ≠ c1} → Bool) :=
      { toFun := fun f c => f.1 c.1
        invFun := fun g => ⟨fun c => if hc : c ≠ c0 ∧ c ≠ c1 then g ⟨c, hc⟩ else decide (c = c1),
          by simp [h], by simp⟩
        left_inv := by
          rintro ⟨f, hf0, hf1⟩
          apply Subtype.ext
          funext c
          by_cases hc : c ≠ c0 ∧ c ≠ c1
          · simp [hc]
          · simp only [dif_neg hc]
            by_cases hc0 : c = c0
            · subst hc0
              simp [h, hf0]
            · have hc1 : c = c1 := by
                by_contra hc1
                exact hc ⟨hc0, hc1⟩
              subst hc1
              simp [hf1]
        right_inv := by
          intro g
          funext c
          simp [c.2] }
    rw [Nat.card_congr e, Nat.card_fun]
    simp

lemma fitting_eq (p : Equiv.Perm (V n)) (s : Finset (Events n)) :
    fittingCount p s =
      Nat.card {G : SimpleGraph (V n) // Fix p G ∧ ∀ b ∈ s, Holds G b} := by
  have e : {G : SimpleGraph (V n) // Fix p G ∧ ∀ b ∈ s, Holds G b} ≃
      {f : Components p s → Bool //
        f (Quotient.mk _ (pin false : Key n)) = false ∧
        f (Quotient.mk _ (pin true : Key n)) = true} :=
    { toFun := fun G => ⟨Quotient.lift (val G.1)
          (fun i j h => val_equations p s G.1 G.2.1 G.2.2 i j h), rfl, rfl⟩
      invFun := fun f =>
        have hv : ∀ i j : Key n, equations p s i j →
            f.1 (Quotient.mk _ i) = f.1 (Quotient.mk _ j) := fun i j h =>
          congrArg f.1 (Quotient.sound (Relation.EqvGen.rel _ _ h))
        have hG : ∀ (G : SimpleGraph (V n)), (∀ u v, G.Adj u v ↔
            f.1 (Quotient.mk _ (edge u v : Key n)) = true) →
            ∀ i : Key n, val G i = f.1 (Quotient.mk _ i) := by
          intro G hGa i
          rcases i with ⟨u, v⟩ | b
          · show decide (G.Adj u v) = _
            rw [Bool.decide_congr (hGa u v)]
            simp
          · cases b
            · exact f.2.1.symm
            · exact f.2.2.symm
        ⟨{ Adj := fun u v => f.1 (Quotient.mk _ (edge u v : Key n)) = true
           symm := ⟨fun u v h => by
             rw [← hv (edge u v) (edge v u) (Or.inl (Or.inr ⟨u, v, rfl, rfl⟩))]
             exact h⟩
           loopless := ⟨fun u h => by
             rw [hv (edge u u) (pin false) (Or.inl (Or.inl ⟨u, rfl, rfl⟩)), f.2.1] at h
             exact Bool.false_ne_true h⟩ },
         fun u v => by
           show f.1 _ = true ↔ f.1 _ = true
           rw [hv (edge u v) (edge (p u) (p v)) (Or.inr (Or.inl ⟨u, v, rfl, rfl⟩))],
         fun b hb i j hij => by
           rw [hG _ (fun u v => Iff.rfl) i, hG _ (fun u v => Iff.rfl) j]
           exact hv i j (Or.inr (Or.inr ⟨b, hb, hij⟩))⟩
      left_inv := by
        rintro ⟨G, hG1, hG2⟩
        apply Subtype.ext
        ext u v
        show decide (G.Adj u v) = true ↔ G.Adj u v
        simp
      right_inv := by
        rintro ⟨f, hf0, hf1⟩
        apply Subtype.ext
        funext c
        induction c using Quotient.inductionOn with
        | h i =>
          show val _ i = f (Quotient.mk _ i)
          rcases i with ⟨u, v⟩ | b
          · simp [val]
          · cases b
            · exact hf0.symm
            · exact hf1.symm }
  rw [Nat.card_congr e, card_bits]
  unfold fittingCount freeComponents
  split_ifs <;> rfl

lemma incl_excl {α ι : Type} [Fintype α] [Fintype ι] (P : α → Prop) (H : α → ι → Prop) :
    ∑ s ∈ (Finset.univ : Finset ι).powerset,
      (-1 : ℤ) ^ s.card * ((Nat.card {a : α // P a ∧ ∀ b ∈ s, H a b} : ℕ) : ℤ) =
    ((Nat.card {a : α // P a ∧ ∀ b : ι, ¬ H a b} : ℕ) : ℤ) := by
  have h1 : ∀ Q : α → Prop, ((Nat.card {a : α // Q a} : ℕ) : ℤ) =
      ∑ a : α, if Q a then (1 : ℤ) else 0 := by
    intro Q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hP : P a
  · have h3 : (Finset.univ : Finset ι).powerset.filter
        (fun s => s ∈ (Finset.univ.filter (H a)).powerset) =
        (Finset.univ.filter (H a)).powerset := by
      ext s
      simp
    trans ∑ s ∈ (Finset.univ.filter (H a)).powerset, (-1 : ℤ) ^ s.card
    · rw [← h3, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have : (P a ∧ ∀ b ∈ s, H a b) ↔ s ∈ (Finset.univ.filter (H a)).powerset := by
        simp [hP, Finset.subset_iff]
      simp only [this]
      split_ifs <;> simp
    · rw [Finset.sum_powerset_neg_one_pow_card]
      simp [hP, Finset.filter_eq_empty_iff]
  · simp [hP]

lemma side_iso {G H : SimpleGraph (V n)} (f : G ≃g H) (b : Bool) (u v : V n) :
    (Side H b).Adj (f u) (f v) ↔ (Side G b).Adj u v := by
  rw [side_adj, side_adj, f.injective.ne_iff]
  have : decide (H.Adj (f u) (f v)) = decide (G.Adj u v) := by
    rw [Bool.decide_congr f.map_adj_iff]
  rw [this]

lemma good_iso {G H : SimpleGraph (V n)} (f : G ≃g H) (hG : Good G) : Good H := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs1 hs2 hm
    refine h1 (s.map f.symm.toEquiv.toEmbedding) (by simpa using hs1) (by simpa using hs2) ?_
    intro w hw u hu v hv
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hw hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have hw' : f w ∉ s := fun h => hw ⟨f w, h, f.symm_apply_apply w⟩
    have := hm (f w) hw' u' hu' v' hv'
    rw [← f.map_adj_iff, ← f.map_adj_iff (v := w)]
    simpa using this
  · rintro ⟨s, hc, hi⟩
    refine h2 ⟨s.map f.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      have hne : u' ≠ v' := fun h => huv (by rw [h])
      have := hc hu' hv' hne
      rw [← f.map_adj_iff]
      simpa using this
    · intro u hu v hv huv
      have hu' : f u ∈ ((s : Set (V n))ᶜ) := fun h => hu (by
        simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
        exact ⟨f u, h, f.symm_apply_apply u⟩)
      have hv' : f v ∈ ((s : Set (V n))ᶜ) := fun h => hv (by
        simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
        exact ⟨f v, h, f.symm_apply_apply v⟩)
      have this : ¬ H.Adj (f u) (f v) := hi hu' hv' (f.injective.ne huv)
      rwa [f.map_adj_iff] at this
  · rintro b v ⟨w, ha, hb⟩
    refine h3 b (f.symm v) ⟨f.symm w, ?_, ?_⟩
    · show (Side G b).Adj (f.symm v) (f.symm w)
      rw [← side_iso f]
      simpa using ha
    · intro y hy
      have hy' : (Side G b).Adj (f.symm v) y := hy
      rw [← side_iso f] at hy'
      have := hb (f y) (by simpa using hy')
      rw [← this]
      simp
  · rintro b ⟨e⟩
    refine h4 b ⟨⟨e.toEmbedding.trans f.symm.toEquiv.toEmbedding, ?_⟩⟩
    intro u v
    have := side_iso f b (f.symm (e u)) (f.symm (e v))
    rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at this
    show (Side G b).Adj (f.symm (e u)) (f.symm (e v)) ↔ _
    rw [← this]
    exact e.map_rel_iff

/-- The relabelled graph. -/
def relabel (p : Equiv.Perm (V n)) (G : SimpleGraph (V n)) : SimpleGraph (V n) :=
  G.comap p.symm

lemma relabel_adj (p : Equiv.Perm (V n)) (G : SimpleGraph (V n)) (u v : V n) :
    (relabel p G).Adj u v ↔ G.Adj (p.symm u) (p.symm v) := Iff.rfl

/-- Relabelling is an isomorphism. -/
def relabelIso (p : Equiv.Perm (V n)) (G : SimpleGraph (V n)) : G ≃g relabel p G :=
  ⟨p, by intro u v; simp [relabel_adj]⟩

instance actionInst : MulAction (Equiv.Perm (V n)) (Admissible n) where
  smul p G := ⟨relabel p G.val, good_iso (relabelIso p G.val) G.2⟩
  one_smul G := by
    apply Subtype.ext
    ext u v
    exact Iff.rfl
  mul_smul p q G := by
    apply Subtype.ext
    ext u v
    exact Iff.rfl

lemma smul_val (p : Equiv.Perm (V n)) (G : Admissible n) : (p • G).val = relabel p G.val := rfl

lemma orbit_eq : isoSetoid n = MulAction.orbitRel (Equiv.Perm (V n)) (Admissible n) := by
  ext G H
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEquiv.symm, ?_⟩
    apply Subtype.ext
    ext u v
    show H.val.Adj (f u) (f v) ↔ G.val.Adj u v
    exact f.map_adj_iff
  · rintro ⟨p, hp⟩
    have hp' : relabel p H.val = G.val := congrArg Subtype.val hp
    exact ⟨(hp' ▸ relabelIso p H.val).symm⟩

lemma fixed_iff (p : Equiv.Perm (V n)) (G : Admissible n) : p • G = G ↔ Fix p G.val := by
  constructor
  · intro h u v
    have h' : relabel p G.val = G.val := congrArg Subtype.val h
    have := relabel_adj p G.val (p u) (p v)
    rw [h'] at this
    simpa using this.symm
  · intro h
    apply Subtype.ext
    ext u v
    show G.val.Adj (p.symm u) (p.symm v) ↔ G.val.Adj u v
    rw [h (p.symm u) (p.symm v)]
    simp

lemma burnside (n : ℕ) :
    ∑ p : Equiv.Perm (V n),
      Nat.card {G : SimpleGraph (V n) // Fix p G ∧ ∀ b : Events n, ¬ Holds G b} =
    n.factorial * a n := by
  have h1 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (V n)) (Admissible n)
  have h2 : Fintype.card (Equiv.Perm (V n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have h3 : a n = Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (V n)) (Admissible n)) := by
    unfold a
    rw [orbit_eq, Nat.card_eq_fintype_card]
  rw [h2, ← h3] at h1
  rw [Nat.mul_comm, ← h1]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun G => ⟨⟨G.1, (good_iff G.1).2 G.2.2⟩,
        (fixed_iff p ⟨G.1, (good_iff G.1).2 G.2.2⟩).2 G.2.1⟩
      invFun := fun G => ⟨G.1.1, (fixed_iff p G.1).1 G.2, (good_iff G.1.1).1 G.1.2⟩
      left_inv := fun G => rfl
      right_inv := fun G => rfl }

end OMA.X_oeis_a385156

theorem OMA.solution : type_of% @OMA.S_oeis_a385156.main := by
  intro n
  rw [← OMA.X_oeis_a385156.burnside n]
  unfold OMA.S_oeis_a385156.formula
  push_cast
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← OMA.X_oeis_a385156.incl_excl]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [OMA.X_oeis_a385156.fitting_eq]
