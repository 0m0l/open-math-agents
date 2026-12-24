import FormalConjectures.ErdosProblems.«1098»
import Mathlib.GroupTheory.CosetCover

section
open Subgroup
open scoped Pointwise Classical

private abbrev C {G : Type*} [Group G] (x : G) := centralizer ({x} : Set G)

private def fC (G : Type*) [Group G] : Subgroup G where
  carrier := {x | (C x).FiniteIndex}
  one_mem' := by
    have : C (1 : G) = ⊤ := by ext z; simp [C, mem_centralizer_singleton_iff]
    show (C (1 : G)).FiniteIndex; rw [this]; infer_instance
  mul_mem' := fun {x y} hx hy => by
    haveI : (C x).FiniteIndex := hx; haveI : (C y).FiniteIndex := hy
    exact finiteIndex_of_le (H := C x ⊓ C y) fun z hz => mem_centralizer_singleton_iff.2 (Commute.mul_right (mem_centralizer_singleton_iff.1 hz.1) (mem_centralizer_singleton_iff.1 hz.2)).eq
  inv_mem' := fun {x} hx => by
    have : C x⁻¹ = C x := by ext z; simp only [C, mem_centralizer_singleton_iff]; exact ⟨fun h => (Commute.inv_right_iff.1 h).eq, fun h => (Commute.inv_right_iff.2 h).eq⟩
    show (C x⁻¹).FiniteIndex; rwa [this]

private lemma fCI {G : Type*} [Group G] (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) : (fC G).FiniteIndex := by
  let F := fC G
  obtain ⟨s, hs⟩ := zorn_subset {s : Set G | s ⊆ (F : Set G)ᶜ ∧ (Erdos1098.nonCommutingGraph G).IsClique s} fun c hc hch =>
    ⟨⋃₀ c, ⟨fun _ ⟨_, ht, hx⟩ => (hc ht).1 hx, fun _ ⟨u, hu, hx⟩ _ ⟨v, hv, hy⟩ hne =>
      (hch.total hu hv).elim (fun huv => (hc hv).2 (huv hx) hy hne) fun hvu => (hc hu).2 hx (hvu hy) hne⟩, fun _ => Set.subset_sUnion_of_mem⟩
  have hcov (x : G) : x ∈ F ∨ ∃ y ∈ s, x ∈ C y := by
    by_contra! hn
    have hcl : (Erdos1098.nonCommutingGraph G).IsClique (insert x s) := hs.1.2.insert fun y hy _ =>
      (Erdos1098.nonCommutingGraph_adj x y).2 fun heq => hn.2 y hy (mem_centralizer_singleton_iff.2 heq)
    exact hn.2 x (hs.2 ⟨Set.insert_subset_iff.2 ⟨hn.1, hs.1.1⟩, hcl⟩ (Set.subset_insert x s) (Set.mem_insert x s)) (mem_centralizer_singleton_iff.2 rfl)
  let H : Option G → Subgroup G := Option.elim' F C; let I := insert none ((h s hs.1.2).toFinset.image some)
  have hc : (⋃ i ∈ I, (1 : G) • (H i : Set G)) = Set.univ := Set.eq_univ_of_forall fun x =>
    (hcov x).elim (fun hx => Set.mem_iUnion₂.2 ⟨none, by simp [I], by simpa [H] using hx⟩) fun ⟨y, hy, hxy⟩ => Set.mem_iUnion₂.2 ⟨some y, by simp [I, hy], by simpa [H] using hxy⟩
  obtain ⟨i, hi, hfi⟩ := exists_finiteIndex_of_leftCoset_cover hc
  cases i with | none => exact hfi | some y => exact (hs.1.1 (by simpa [I] using hi) hfi).elim

private structure St (G : Type*) [Group G] where
  D : Subgroup G
  p : G
  seen : Set G
  fi : D.FiniteIndex
  leF : D ≤ fC G
  cp : ∀ d ∈ D, Commute d p
  cs : ∀ d ∈ D, ∀ z ∈ seen, Commute d z
  sep : ∀ z ∈ seen, ¬ Commute z p

private lemma ext_ {G : Type*} [Group G] (hnc : ∀ D : Subgroup G, D.FiniteIndex → D ≤ fC G → ∃ x ∈ D, ∃ y ∈ D, ¬ Commute x y) (S : St G) :
    ∃ (z : G) (T : St G), T.seen = insert z S.seen ∧ ∀ w ∈ S.seen, ¬ Commute w z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc S.D S.fi S.leF
  have hcan (a b c : G) (ha : Commute a c) (h : Commute a (b * c)) : Commute a b := by simpa [mul_assoc] using h.mul_right ha.inv_right
  letI := S.fi; letI : (C x).FiniteIndex := S.leF hx; letI : (C y).FiniteIndex := S.leF hy
  refine ⟨S.p * y, ⟨S.D ⊓ C x ⊓ C y, S.p * x, insert (S.p * y) S.seen, inferInstance, inf_le_left.trans (inf_le_left.trans S.leF),
    fun d hd => (S.cp d hd.1.1).mul_right (mem_centralizer_singleton_iff.1 hd.1.2), ?_, ?_⟩, rfl, fun w hw hc => S.sep w hw (hcan w S.p y (S.cs y hy w hw).symm hc)⟩
  · rintro d hd w (rfl | hw)
    · exact (S.cp d hd.1.1).mul_right (mem_centralizer_singleton_iff.1 hd.2)
    · exact S.cs d hd.1.1 w hw
  · rintro w (rfl | hw) hc
    · have hzx : Commute (S.p * y) x := by simpa [mul_assoc] using ((Commute.refl S.p).mul_left (S.cp y hy)).inv_right.mul_right hc
      exact hxy (by simpa [mul_assoc] using (S.cp x hx).inv_right.mul_right hzx.symm)
    · exact S.sep w hw (hcan w S.p x (S.cs x hx w hw).symm hc)

private lemma eaI {G : Type*} [Group G] [(fC G).FiniteIndex] (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ D : Subgroup G, D.FiniteIndex ∧ ∀ a b : D, Commute (a : G) (b : G) := by
  by_contra! hn
  have hnc : ∀ D : Subgroup G, D.FiniteIndex → D ≤ fC G → ∃ x ∈ D, ∃ y ∈ D, ¬ Commute x y := fun D hD _ => let ⟨a, b, hab⟩ := hn D hD; ⟨a, a.2, b, b.2, hab⟩
  let st : ℕ → St G := Nat.rec ⟨fC G, 1, ∅, inferInstance, le_rfl, fun d _ => Commute.one_right d, by simp, by simp⟩ fun _ S => (ext_ hnc S).choose_spec.choose
  let z n := (ext_ hnc (st n)).choose
  have hs n : (st (n + 1)).seen = insert (z n) (st n).seen ∧ ∀ w ∈ (st n).seen, ¬ Commute w (z n) := (ext_ hnc (st n)).choose_spec.choose_spec
  have hmono : Monotone fun n => (st n).seen := monotone_nat_of_le_succ fun n => (hs n).1.symm ▸ Set.subset_insert _ _
  have hlt {i j} (hij : i < j) : ¬ Commute (z i) (z j) := (hs j).2 _ (hmono hij (by change z i ∈ (st (i + 1)).seen; rw [(hs i).1]; exact Set.mem_insert _ _))
  have hinj : Function.Injective z := fun i j heq => by_contra fun hne => (lt_or_gt_of_ne hne).elim (fun h => hlt h (heq ▸ Commute.refl _)) fun h => hlt h (heq ▸ Commute.refl _)
  refine (Set.infinite_range_of_injective hinj) (h _ ?_)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact (lt_or_gt_of_ne fun heq => hne (congrArg z heq)).elim hlt fun hji hc => hlt hji hc.symm

private lemma cIA {G : Type*} [Group G] (D : Subgroup G) [D.FiniteIndex] (hD : ∀ a b : D, Commute (a : G) (b : G))
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) (g : G) : (C g).FiniteIndex := by
  let K := (C g).subgroupOf D; by_contra hn
  have hnot : ¬ K.FiniteIndex := fun hK => hn <|
    haveI : (K.map D.subtype).FiniteIndex := ⟨by rw [index_map_subtype]; exact mul_ne_zero hK.index_ne_zero ‹D.FiniteIndex›.index_ne_zero⟩
    finiteIndex_of_le (H := K.map D.subtype) fun _ ⟨_, hx, hx'⟩ => hx' ▸ hx
  haveI : Infinite (D ⧸ K) := not_finite_iff_infinite.1 fun _ => hnot K.finiteIndex_of_finite_quotient
  let f (q : D ⧸ K) := g * (q.out : G)
  have hsep (i j : D ⧸ K) (hc : Commute (f i) (f j)) : i = j := by
    let a := i.out; let b := j.out
    have hab : (a : G) * g * b = b * g * a := mul_left_cancel (a := g) (by simpa [f, a, b, mul_assoc] using hc.eq)
    have hcomm : g * ((a : G)⁻¹ * b) = (a : G)⁻¹ * b * g := calc
      g * ((a : G)⁻¹ * b) = g * (b * (a : G)⁻¹) := congrArg (g * ·) (hD a b).symm.inv_right.eq.symm
      _ = (a : G)⁻¹ * (a * g * b) * (a : G)⁻¹ := by group
      _ = (a : G)⁻¹ * (b * g * a) * (a : G)⁻¹ := congrArg (fun w : G => (a : G)⁻¹ * w * (a : G)⁻¹) hab
      _ = (a : G)⁻¹ * b * g := by group
    simpa [a, b] using (QuotientGroup.eq.2 (mem_centralizer_singleton_iff.2 hcomm.symm) : QuotientGroup.mk (s := K) a = QuotientGroup.mk (s := K) b)
  exact (Set.infinite_range_of_injective (f := f) fun i j hij => hsep i j (by rw [hij])) (h _ fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ hne hc => hne (hi ▸ hj ▸ congrArg f (hsep i j (hi ▸ hj ▸ hc))))

theorem OMA.solution : type_of% @Erdos1098.erdos_1098.variants.center_finiteIndex := fun G _ =>
  ⟨fun h => by
    letI := fCI h; obtain ⟨D, hDfi, hD⟩ := eaI h; letI := hDfi
    obtain ⟨t, _, ht⟩ := exists_leftTransversal_of_FiniteIndex (D := D) (H := ⊤) le_top
    letI : (⨅ i ∈ t, C (i : G)).FiniteIndex := finiteIndex_iInf' _ fun i _ => cIA D hD h i
    refine finiteIndex_of_le (H := D ⊓ ⨅ i ∈ t, C (i : G)) fun x hx => mem_center_iff.2 fun g => ?_
    obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.1 (show g ∈ ⋃ i ∈ t, (i : G) • (D : Set G) from ht.symm ▸ mem_top g)
    obtain ⟨d, hd, rfl⟩ := Set.mem_smul_set.1 hgi
    exact (Commute.mul_right (mem_centralizer_singleton_iff.1 ((mem_iInf.1 ((mem_iInf.1 hx.2) i)) hi)) (hD ⟨x, hx.1⟩ ⟨d, hd⟩)).eq.symm,
  fun h s hs => by
    haveI := h
    refine Set.Finite.of_finite_image (f := QuotientGroup.mk (s := center G)) (Set.toFinite _) fun x hx y hy hxy => by_contra fun hne => ?_
    exact (Erdos1098.nonCommutingGraph_adj x y).1 (hs hx hy hne) (by simpa using ((Commute.refl x).mul_right (mem_center_iff.1 (QuotientGroup.eq.1 hxy) x)).eq)⟩

end
