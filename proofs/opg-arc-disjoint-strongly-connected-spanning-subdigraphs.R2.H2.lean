import OMAReductions.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R2
import Mathlib

namespace OMA.H2Proof

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs (IsStrong)

private def outCut {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) : Finset (V × V) :=
  (S ×ˢ Sᶜ).filter fun e => D e.1 e.2

private def inCut {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (S : Finset V) : Finset (V × V) :=
  (Sᶜ ×ˢ S).filter fun e => D e.1 e.2

private def Tight {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (k : ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ ((outCut D S).card = k ∨ (inCut D S).card = k)

private lemma mem_outCut {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] {S : Finset V} {e : V × V} :
    e ∈ outCut D S ↔ e.1 ∈ S ∧ e.2 ∉ S ∧ D e.1 e.2 := by
  simp [outCut, and_assoc]

private lemma mem_inCut {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] {S : Finset V} {e : V × V} :
    e ∈ inCut D S ↔ e.1 ∉ S ∧ e.2 ∈ S ∧ D e.1 e.2 := by
  simp [inCut, and_assoc]

private lemma inCut_compl {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (S : Finset V) :
    inCut D Sᶜ = outCut D S := by
  simp [inCut, outCut]

private lemma card_outCut_swap {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] [DecidableRel (fun a b => D b a)] (S : Finset V) :
    (outCut (fun a b => D b a) S).card = (inCut D S).card := by
  refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
  · intro e he
    rw [mem_outCut] at he
    rw [mem_inCut]
    exact ⟨he.2.1, he.1, he.2.2⟩
  · intro e1 _ e2 _ h
    exact Prod.swap_injective h
  · intro e he
    rw [mem_inCut] at he
    refine ⟨e.swap, ?_, Prod.swap_swap e⟩
    rw [mem_outCut]
    exact ⟨he.2.1, he.1, he.2.2⟩

private lemma card_inCut_swap {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] [DecidableRel (fun a b => D b a)] (S : Finset V) :
    (inCut (fun a b => D b a) S).card = (outCut D S).card := by
  rw [← card_outCut_swap (fun a b => D b a) S]

private lemma reflTransGen_swap {V : Type*} {R : V → V → Prop} {x y : V}
    (h : Relation.ReflTransGen R y x) :
    Relation.ReflTransGen (fun a b => R b a) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep ih

private lemma isStrong_swap_iff {V : Type*} (R : V → V → Prop) :
    IsStrong (fun a b => R b a) ↔ IsStrong R := by
  constructor
  · intro h x y
    exact reflTransGen_swap (h y x)
  · intro h x y
    exact reflTransGen_swap (h y x)

private lemma card_outCut_ge {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] {k : ℕ}
    (hstrong : ∀ F : Finset (V × V), F.card < k → IsStrong fun a b => D a b ∧ (a, b) ∉ F)
    {S : Finset V} (hne : S.Nonempty) (hcne : Sᶜ.Nonempty) :
    k ≤ (outCut D S).card := by
  by_contra hlt
  push Not at hlt
  have hst := hstrong (outCut D S) hlt
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw⟩ := hcne
  have hpath := hst u w
  have hstay : ∀ {z}, Relation.ReflTransGen (fun a b => D a b ∧ (a, b) ∉ outCut D S) u z →
      z ∈ S := by
    intro z hz
    induction hz with
    | refl => exact hu
    | tail _ hab ih =>
      by_contra hnot
      exact hab.2 (mem_outCut.mpr ⟨ih, hnot, hab.1⟩)
  exact (Finset.mem_compl.mp hw) (hstay hpath)

private lemma exists_tight_outCut_of_arc {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {k : ℕ}
    (hstrong : ∀ F : Finset (V × V), F.card < k → IsStrong fun a b => D a b ∧ (a, b) ∉ F)
    (hmin : ∀ x y, D x y → ∃ F : Finset (V × V), F.card < k ∧
      ¬ IsStrong fun a b => (D a b ∧ (a, b) ≠ (x, y)) ∧ (a, b) ∉ F)
    {x y : V} (hxy : D x y) :
    ∃ X : Finset V, x ∈ X ∧ y ∉ X ∧ (outCut D X).card = k := by
  classical
  obtain ⟨F, hFk, hns⟩ := hmin x y hxy
  let D' : V → V → Prop := fun a b => (D a b ∧ (a, b) ≠ (x, y)) ∧ (a, b) ∉ F
  have hnotall : ∃ u w : V, ¬ Relation.ReflTransGen D' u w := by
    by_contra hcon
    push Not at hcon
    exact hns hcon
  obtain ⟨u, w, huw⟩ := hnotall
  let X : Finset V := Finset.univ.filter fun z => Relation.ReflTransGen D' u z
  have huX : u ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hwX : w ∉ X := by
    simp [X, huw]
  have hsub : outCut D X ⊆ insert (x, y) F := by
    intro e he
    rw [mem_outCut] at he
    rw [Finset.mem_insert]
    by_contra hnot
    push Not at hnot
    have ha : Relation.ReflTransGen D' u e.1 := (Finset.mem_filter.mp he.1).2
    have hstep : D' e.1 e.2 := ⟨⟨he.2.2, hnot.1⟩, hnot.2⟩
    have hb : e.2 ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail ha hstep⟩
    exact he.2.1 hb
  have hge : k ≤ (outCut D X).card :=
    card_outCut_ge hstrong ⟨u, huX⟩ ⟨w, Finset.mem_compl.mpr hwX⟩
  have hle : (outCut D X).card ≤ (insert (x, y) F).card := Finset.card_le_card hsub
  have hins : (insert (x, y) F).card ≤ F.card + 1 := Finset.card_insert_le _ _
  have hcard : (outCut D X).card = k := by omega
  have hmem : (x, y) ∈ outCut D X := by
    by_contra hnot
    have hsubF : outCut D X ⊆ F := by
      intro e he
      rcases Finset.mem_insert.mp (hsub he) with rfl | hF
      · exact absurd he hnot
      · exact hF
    have hleF : (outCut D X).card ≤ F.card := Finset.card_le_card hsubF
    omega
  rw [mem_outCut] at hmem
  exact ⟨X, hmem.1, hmem.2.1, hcard⟩

private lemma card_outCut_submod {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (A X : Finset V) :
    (outCut D (A ∩ X)).card + (outCut D (A ∪ X)).card ≤
      (outCut D A).card + (outCut D X).card := by
  rw [← Finset.card_union_add_card_inter (outCut D (A ∩ X)) (outCut D (A ∪ X)),
    ← Finset.card_union_add_card_inter (outCut D A) (outCut D X)]
  have h1 : outCut D (A ∩ X) ∪ outCut D (A ∪ X) ⊆ outCut D A ∪ outCut D X := by
    intro e he
    simp only [Finset.mem_union, mem_outCut, Finset.mem_inter] at he ⊢
    rcases he with ⟨⟨haA, haX⟩, hb, hD⟩ | ⟨ha, hb, hD⟩
    · by_cases hbA : e.2 ∈ A
      · right
        exact ⟨haX, fun hbX => hb ⟨hbA, hbX⟩, hD⟩
      · left
        exact ⟨haA, hbA, hD⟩
    · push Not at hb
      rcases ha with haA | haX
      · left
        exact ⟨haA, hb.1, hD⟩
      · right
        exact ⟨haX, hb.2, hD⟩
  have h2 : outCut D (A ∩ X) ∩ outCut D (A ∪ X) ⊆ outCut D A ∩ outCut D X := by
    intro e he
    simp only [Finset.mem_inter, mem_outCut, Finset.mem_union] at he ⊢
    rcases he with ⟨⟨⟨haA, haX⟩, _, hD⟩, ⟨_, hb, _⟩⟩
    push Not at hb
    exact ⟨⟨haA, hb.1, hD⟩, ⟨haX, hb.2, hD⟩⟩
  exact Nat.add_le_add (Finset.card_le_card h1) (Finset.card_le_card h2)

private lemma card_eq_one_of_min_tight_outCut {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {k : ℕ} (hk : 0 < k)
    (hstrong : ∀ F : Finset (V × V), F.card < k → IsStrong fun a b => D a b ∧ (a, b) ∉ F)
    (hmin : ∀ x y, D x y → ∃ F : Finset (V × V), F.card < k ∧
      ¬ IsStrong fun a b => (D a b ∧ (a, b) ≠ (x, y)) ∧ (a, b) ∉ F)
    {A : Finset V} (hAne : A.Nonempty) (hAout : (outCut D A).card = k)
    (hAmin : ∀ S : Finset V, Tight D k S → A.card ≤ S.card) :
    A.card = 1 := by
  by_contra hne1
  have hgt1 : 1 < A.card := by
    have hpos : 0 < A.card := Finset.card_pos.mpr hAne
    omega
  have harc : ∃ x ∈ A, ∃ y ∈ A, D x y := by
    by_contra hno
    push Not at hno
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have hsubu : outCut D {u} ⊆ outCut D A := by
      intro e he
      rw [mem_outCut] at he ⊢
      have he1 : e.1 = u := Finset.mem_singleton.mp he.1
      refine ⟨he1 ▸ hu, ?_, he.2.2⟩
      intro hbA
      exact hno u hu e.2 hbA (he1 ▸ he.2.2)
    have hsubv : outCut D {v} ⊆ outCut D A := by
      intro e he
      rw [mem_outCut] at he ⊢
      have he1 : e.1 = v := Finset.mem_singleton.mp he.1
      refine ⟨he1 ▸ hv, ?_, he.2.2⟩
      intro hbA
      exact hno v hv e.2 hbA (he1 ▸ he.2.2)
    have hdisj : Disjoint (outCut D {u}) (outCut D {v}) := by
      rw [Finset.disjoint_left]
      intro e heu hev
      rw [mem_outCut] at heu hev
      have h1 : e.1 = u := Finset.mem_singleton.mp heu.1
      have h2 : e.1 = v := Finset.mem_singleton.mp hev.1
      exact huv (h1.symm.trans h2)
    have hku : k ≤ (outCut D {u}).card :=
      card_outCut_ge hstrong ⟨u, Finset.mem_singleton_self u⟩
        ⟨v, Finset.mem_compl.mpr (by simpa using huv.symm)⟩
    have hkv : k ≤ (outCut D {v}).card :=
      card_outCut_ge hstrong ⟨v, Finset.mem_singleton_self v⟩
        ⟨u, Finset.mem_compl.mpr (by simpa using huv)⟩
    have hsum : (outCut D {u}).card + (outCut D {v}).card ≤ (outCut D A).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsubu hsubv)
    omega
  obtain ⟨x, hxA, y, hyA, hxy⟩ := harc
  obtain ⟨X, hxX, hyX, hXcard⟩ := exists_tight_outCut_of_arc hstrong hmin hxy
  by_cases hU : (A ∪ X)ᶜ.Nonempty
  · have hUne : (A ∪ X).Nonempty := ⟨x, Finset.mem_union_left _ hxA⟩
    have hIne : (A ∩ X).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxA, hxX⟩⟩
    have hIcne : (A ∩ X)ᶜ.Nonempty :=
      ⟨y, Finset.mem_compl.mpr (fun hy => hyX (Finset.mem_inter.mp hy).2)⟩
    have hUge : k ≤ (outCut D (A ∪ X)).card := card_outCut_ge hstrong hUne hU
    have hIge : k ≤ (outCut D (A ∩ X)).card := card_outCut_ge hstrong hIne hIcne
    have hsub := card_outCut_submod D A X
    have hIeq : (outCut D (A ∩ X)).card = k := by omega
    have hItight : Tight D k (A ∩ X) := ⟨hIne, hIcne, Or.inl hIeq⟩
    have hAle : A.card ≤ (A ∩ X).card := hAmin (A ∩ X) hItight
    have hIlt : (A ∩ X).card < A.card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset Finset.inter_subset_left]
      exact ⟨y, hyA, fun hy => hyX (Finset.mem_inter.mp hy).2⟩
    omega
  · have hXcsub : Xᶜ ⊆ A := by
      intro z hz
      by_contra hzA
      apply hU
      refine ⟨z, Finset.mem_compl.mpr ?_⟩
      simp [hzA, Finset.mem_compl.mp hz]
    have hXclt : Xᶜ.card < A.card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset hXcsub]
      exact ⟨x, hxA, fun hx => Finset.mem_compl.mp hx hxX⟩
    have hXcineq : (inCut D Xᶜ).card = k := by
      rw [inCut_compl, hXcard]
    have hXctight : Tight D k Xᶜ :=
      ⟨⟨y, Finset.mem_compl.mpr hyX⟩, ⟨x, by simpa using hxX⟩, Or.inr hXcineq⟩
    have hAle : A.card ≤ Xᶜ.card := hAmin Xᶜ hXctight
    omega

private lemma card_outCut_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hloop : ∀ v, ¬ D v v) (v : V) :
    (outCut D {v}).card = {w | D v w}.ncard := by
  have h1 : (outCut D {v}).card = (Finset.univ.filter fun w => D v w).card := by
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro e he
      rw [mem_outCut] at he
      have he1 : e.1 = v := Finset.mem_singleton.mp he.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1 ▸ he.2.2⟩
    · intro e1 he1 e2 he2 h
      rw [mem_outCut] at he1 he2
      have h1' : e1.1 = v := Finset.mem_singleton.mp he1.1
      have h2' : e2.1 = v := Finset.mem_singleton.mp he2.1
      exact Prod.ext (h1'.trans h2'.symm) h
    · intro w hw
      have hvw : D v w := (Finset.mem_filter.mp hw).2
      refine ⟨(v, w), ?_, rfl⟩
      rw [mem_outCut]
      refine ⟨Finset.mem_singleton_self v, ?_, hvw⟩
      intro hwv
      exact hloop v (Finset.mem_singleton.mp hwv ▸ hvw)
  rw [h1, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

private lemma card_inCut_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hloop : ∀ v, ¬ D v v) (v : V) :
    (inCut D {v}).card = {w | D w v}.ncard := by
  let _ : DecidableRel (fun a b => D b a) := fun a b => inferInstanceAs (Decidable (D b a))
  rw [← card_outCut_swap D {v}]
  exact card_outCut_singleton (D := fun a b => D b a) hloop v

end OMA.H2Proof

theorem OMA.solution : OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R2.H2 := by
  intro k hk V _ _ D hV hloop hstrong hmin
  classical
  let _ : DecidableRel D := Classical.decRel D
  let _ : DecidableRel (fun a b => D b a) := fun a b => inferInstanceAs (Decidable (D b a))
  obtain ⟨u, w, huw⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have houtpos : 0 < (OMA.H2Proof.outCut D {u}).card := by
    have hge := OMA.H2Proof.card_outCut_ge hstrong ⟨u, Finset.mem_singleton_self u⟩
      ⟨w, Finset.mem_compl.mpr (by simpa using huw.symm)⟩
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp houtpos
  have hDe : D e.1 e.2 := (OMA.H2Proof.mem_outCut.mp he).2.2
  obtain ⟨X0, hx0, hy0, hX0card⟩ := OMA.H2Proof.exists_tight_outCut_of_arc hstrong hmin hDe
  have hX0tight : OMA.H2Proof.Tight D k X0 :=
    ⟨⟨e.1, hx0⟩, ⟨e.2, Finset.mem_compl.mpr hy0⟩, Or.inl hX0card⟩
  let tights : Finset (Finset V) := Finset.univ.filter fun S => OMA.H2Proof.Tight D k S
  have htne : tights.Nonempty := ⟨X0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX0tight⟩⟩
  obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image tights Finset.card htne
  have hAtight : OMA.H2Proof.Tight D k A := (Finset.mem_filter.mp hAmem).2
  have hAmin' : ∀ S : Finset V, OMA.H2Proof.Tight D k S → A.card ≤ S.card :=
    fun S hS => hAmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
  have hAcard : A.card = 1 := by
    rcases hAtight.2.2 with hAout | hAin
    · exact OMA.H2Proof.card_eq_one_of_min_tight_outCut hk hstrong hmin hAtight.1 hAout hAmin'
    · have hstrongT : ∀ F : Finset (V × V), F.card < k →
          OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs.IsStrong
            fun a b => D b a ∧ (a, b) ∉ F := by
        intro F hFk
        let F' : Finset (V × V) := F.image Prod.swap
        have hF'k : F'.card < k := lt_of_le_of_lt Finset.card_image_le hFk
        have hst := hstrong F' hF'k
        rw [← OMA.H2Proof.isStrong_swap_iff] at hst
        have heq : (fun a b => D b a ∧ (b, a) ∉ F') = (fun a b => D b a ∧ (a, b) ∉ F) := by
          funext a b
          apply propext
          simp only [F', Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
          constructor
          · rintro ⟨hD, hnot⟩
            refine ⟨hD, fun hab => hnot ⟨a, b, hab, rfl, rfl⟩⟩
          · rintro ⟨hD, hnot⟩
            refine ⟨hD, ?_⟩
            rintro ⟨c, d, hcd, rfl, rfl⟩
            exact hnot hcd
        rwa [heq] at hst
      have hminT : ∀ x y, D y x → ∃ F : Finset (V × V), F.card < k ∧
          ¬ OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs.IsStrong
            fun a b => (D b a ∧ (a, b) ≠ (x, y)) ∧ (a, b) ∉ F := by
        intro x y hyx
        obtain ⟨F, hFk, hns⟩ := hmin y x hyx
        let F' : Finset (V × V) := F.image Prod.swap
        refine ⟨F', lt_of_le_of_lt Finset.card_image_le hFk, ?_⟩
        intro hst
        rw [OMA.H2Proof.isStrong_swap_iff] at hst
        apply hns
        have heq : (fun a b => (D a b ∧ (b, a) ≠ (x, y)) ∧ (b, a) ∉ F') =
            (fun a b => (D a b ∧ (a, b) ≠ (y, x)) ∧ (a, b) ∉ F) := by
          funext a b
          apply propext
          simp only [F', Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, ne_eq]
          constructor
          · rintro ⟨⟨hD, hne⟩, hnot⟩
            refine ⟨⟨hD, fun h => hne ⟨h.2, h.1⟩⟩, fun hab => hnot ⟨a, b, hab, rfl, rfl⟩⟩
          · rintro ⟨⟨hD, hne⟩, hnot⟩
            refine ⟨⟨hD, fun h => hne ⟨h.2, h.1⟩⟩, ?_⟩
            rintro ⟨c, d, hcd, rfl, rfl⟩
            exact hnot hcd
        rwa [heq] at hst
      have hAoutT : (OMA.H2Proof.outCut (fun a b => D b a) A).card = k := by
        rw [OMA.H2Proof.card_outCut_swap, hAin]
      have hAminT : ∀ S : Finset V, OMA.H2Proof.Tight (fun a b => D b a) k S → A.card ≤ S.card := by
        intro S hS
        apply hAmin' S
        refine ⟨hS.1, hS.2.1, ?_⟩
        have hS' := hS.2.2
        rw [OMA.H2Proof.card_outCut_swap D, OMA.H2Proof.card_inCut_swap D] at hS'
        exact hS'.symm
      exact OMA.H2Proof.card_eq_one_of_min_tight_outCut hk hstrongT hminT hAtight.1 hAoutT hAminT
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hAcard
  refine ⟨v, ?_⟩
  rcases hAtight.2.2 with hAout | hAin
  · left
    rw [← OMA.H2Proof.card_outCut_singleton hloop v, hAout]
  · right
    rw [← OMA.H2Proof.card_inCut_singleton hloop v, hAin]
