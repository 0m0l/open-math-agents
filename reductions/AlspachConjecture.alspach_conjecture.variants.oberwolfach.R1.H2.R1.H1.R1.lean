import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1_H2_R1
import Mathlib

/-!
For `n = 3^k`, the all-triangle factor of `K_n` is resolved by the parallel
classes of lines in the affine space `(ℤ/3ℤ)^k`. Choose one representative of
each pair of nonzero opposite vectors. The factor for `d` joins each `x` to
`x + d` and `x - d`. It is a disjoint union of triangles, and an edge belongs
to the unique factor determined by its difference up to sign. A two-regular
graph whose every component is a triangle is determined by its order.

This is the classical affine construction of resolvable Steiner triple systems.
For the design interpretation of this special case of the Oberwolfach problem,
see Glock, Joos, Kim, Kühn, and Osthus, *Resolution of the Oberwolfach problem*,
JEMS 23 (2021), https://doi.org/10.4171/JEMS/1060.
-/

open SimpleGraph AlspachConjecture

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1_H2_R1_H1_R1

private def CliqueParts {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → x = z ∨ G.Adj x z

section Cliques

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def closedNbd (v : V) : Finset V := insert v (G.neighborFinset v)

private def parts : Finset (Finset V) := Finset.univ.image (closedNbd G)

private def partOf (v : V) : ↥(parts G) :=
  ⟨closedNbd G v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩

private theorem mem_closedNbd (v x : V) : x ∈ closedNbd G v ↔ x = v ∨ G.Adj v x := by
  rw [closedNbd, Finset.mem_insert, G.mem_neighborFinset]

private theorem same_part (hCl : CliqueParts G) {v w : V} :
    partOf G v = partOf G w ↔ v = w ∨ G.Adj v w := by
  constructor
  · intro h
    have hv : w ∈ closedNbd G w := (mem_closedNbd G w w).mpr (Or.inl rfl)
    have he : closedNbd G v = closedNbd G w := congrArg Subtype.val h
    exact ((mem_closedNbd G v w).mp (he.symm ▸ hv)).imp Eq.symm id
  · rintro (rfl | hvw)
    · rfl
    apply Subtype.ext
    change closedNbd G v = closedNbd G w
    apply Finset.ext
    intro x
    rw [mem_closedNbd, mem_closedNbd]
    constructor
    · rintro (rfl | hvx)
      · exact Or.inr hvw.symm
      · exact (hCl w v x hvw.symm hvx).imp Eq.symm id
    · rintro (rfl | hwx)
      · exact Or.inr hvw
      · exact (hCl v w x hvw hwx).imp Eq.symm id

private theorem index_adj (hCl : CliqueParts G) (v w : V) :
    G.Adj v w ↔ partOf G v = partOf G w ∧ v ≠ w := by
  constructor
  · exact fun h => ⟨(same_part G hCl).mpr (Or.inr h), h.ne⟩
  · rintro ⟨h, hn⟩
    exact ((same_part G hCl).mp h).resolve_left hn

private theorem fiber_card (hCl : CliqueParts G) (hDegree : ∀ v, G.degree v = 2)
    (B : ↥(parts G)) : Fintype.card {v : V // partOf G v = B} = 3 := by
  obtain ⟨v, _, hB⟩ := Finset.mem_image.mp B.property
  have hpart : partOf G v = B := Subtype.ext hB
  let e : {w : V // partOf G w = B} ≃ ↥B.val :=
    Equiv.subtypeEquivRight (fun w => by
      rw [← hpart, same_part G hCl]
      change (w = v ∨ G.Adj w v) ↔ w ∈ closedNbd G v
      rw [mem_closedNbd]
      exact or_congr Iff.rfl (G.adj_comm w v))
  rw [Fintype.card_congr e, Fintype.card_coe, ← hB, closedNbd,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree, hDegree v]

private noncomputable def coordinates (hCl : CliqueParts G) (hDegree : ∀ v, G.degree v = 2) :
    V ≃ ↥(parts G) × Fin 3 :=
  (Equiv.sigmaFiberEquiv (partOf G)).symm.trans
    ((Equiv.sigmaCongrRight (fun B => Fintype.equivOfCardEq (by
      rw [fiber_card G hCl hDegree B, Fintype.card_fin]))).trans (Equiv.sigmaEquivProd _ _))

private theorem coordinates_fst (hCl : CliqueParts G) (hDegree : ∀ v, G.degree v = 2) (v : V) :
    (coordinates G hCl hDegree v).1 = partOf G v := rfl

private theorem clique_iso {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hG : CliqueParts G) (hH : CliqueParts H)
    (hGD : ∀ v, G.degree v = 2) (hHD : ∀ w, H.degree w = 2)
    (hcard : Fintype.card V = Fintype.card W) : Nonempty (G ≃g H) := by
  let a := coordinates G hG hGD
  let b := coordinates H hH hHD
  have ha := Fintype.card_congr a
  have hb := Fintype.card_congr b
  simp only [Fintype.card_prod, Fintype.card_fin] at ha hb
  let c : ↥(parts G) ≃ ↥(parts H) := Fintype.equivOfCardEq (by omega)
  let e := (a.trans (Equiv.prodCongr c (Equiv.refl (Fin 3)))).trans b.symm
  have he (v : V) : partOf H (e v) = c (partOf G v) := by
    rw [← coordinates_fst H hH hHD, ← coordinates_fst G hG hGD]
    change (b (b.symm (c (a v).1, (a v).2))).1 = c (a v).1
    rw [b.apply_symm_apply]
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro v w
  change H.Adj (e v) (e w) ↔ G.Adj v w
  rw [index_adj H hH, index_adj G hG, he, he]
  exact and_congr (c.injective.eq_iff) (not_congr e.injective.eq_iff)

end Cliques

private abbrev Affine (k : ℕ) := Fin k → ZMod 3

private theorem affine_card (k : ℕ) : Fintype.card (Affine k) = 3 ^ k := by
  change Fintype.card (Fin k → ZMod 3) = 3 ^ k
  rw [Fintype.card_pi_const, ZMod.card]

private theorem neg_ne_self {k : ℕ} {d : Affine k} (hd : d ≠ 0) : -d ≠ d := by
  intro h
  apply hd
  funext i
  have h3 : ∀ x : ZMod 3, -x = x → x = 0 := by decide
  exact h3 (d i) (congrFun h i)

private def directionGraph {k : ℕ} (d : Affine k) (hd : d ≠ 0) : SimpleGraph (Affine k) where
  Adj x y := y = x + d ∨ y = x - d
  symm := ⟨by
    intro x y h
    rcases h with rfl | rfl
    · exact Or.inr (by abel)
    · exact Or.inl (by abel)⟩
  loopless := ⟨by
    intro x h
    apply hd
    rcases h with h | h
    · calc d = (x + d) - x := by abel
           _ = 0 := by rw [← h, sub_self]
    · calc d = x - (x - d) := by abel
           _ = 0 := by rw [← h, sub_self]⟩

private theorem direction_cliques {k : ℕ} (d : Affine k) (hd : d ≠ 0) :
    CliqueParts (directionGraph d hd) := by
  have hDouble : d + d = -d := by
    funext i
    exact (show ∀ x : ZMod 3, x + x = -x from by decide) (d i)
  have hDoubleNeg : -d + -d = d := by
    funext i
    exact (show ∀ x : ZMod 3, -x + -x = x from by decide) (d i)
  intro x y z hxy hyz
  change y = x + d ∨ y = x - d at hxy
  change z = y + d ∨ z = y - d at hyz
  rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
  · exact Or.inr (Or.inr (by rw [add_assoc, hDouble, sub_eq_add_neg]))
  · exact Or.inl (by abel)
  · exact Or.inl (by abel)
  · exact Or.inr (Or.inl (by simp only [sub_eq_add_neg, add_assoc, hDoubleNeg]))

private theorem direction_degree {k : ℕ} (d : Affine k) (hd : d ≠ 0)
    [DecidableRel (directionGraph d hd).Adj] (x : Affine k) : (directionGraph d hd).degree x = 2 := by
  have hne : x + d ≠ x - d := by
    intro h
    apply neg_ne_self hd
    exact add_left_cancel (show x + -d = x + d by simpa only [sub_eq_add_neg] using h.symm)
  have hN : (directionGraph d hd).neighborFinset x = {x + d, x - d} := by
    ext y
    rw [(directionGraph d hd).mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] <;> rfl
  rw [← (directionGraph d hd).card_neighborFinset_eq_degree, hN, Finset.card_pair hne]

private theorem direction_diff {k : ℕ} (d : Affine k) (hd : d ≠ 0) (x y : Affine k) :
    (directionGraph d hd).Adj x y ↔ d = y - x ∨ d = -(y - x) := by
  change (y = x + d ∨ y = x - d) ↔ _
  constructor <;> rintro (h | h)
  · exact Or.inl (by rw [h] <;> abel)
  · exact Or.inr (by rw [h] <;> abel)
  · exact Or.inl (by rw [h] <;> abel)
  · exact Or.inr (by rw [h] <;> abel)

private noncomputable def representatives {k n : ℕ} (e : Affine k ≃ Fin n) : Finset (Affine k) :=
  Finset.univ.filter (fun d => e d < e (-d))

private theorem rep_mem {k n : ℕ} {e : Affine k ≃ Fin n} {d : Affine k} :
    d ∈ representatives e ↔ e d < e (-d) := by simp [representatives]

private theorem rep_nonzero {k n : ℕ} {e : Affine k ≃ Fin n} {d : Affine k}
    (hd : d ∈ representatives e) : d ≠ 0 := by
  rintro rfl
  have h := rep_mem.mp hd
  simpa using h

private theorem neg_not_rep {k n : ℕ} {e : Affine k ≃ Fin n} {d : Affine k}
    (hd : d ∈ representatives e) : -d ∉ representatives e := by
  intro hn
  have h₁ := rep_mem.mp hd
  have h₂ := rep_mem.mp hn
  rw [neg_neg] at h₂
  exact (not_lt_of_ge h₁.le) h₂

private theorem rep_exists {k n : ℕ} (e : Affine k ≃ Fin n) {d : Affine k} (hd : d ≠ 0) :
    d ∈ representatives e ∨ -d ∈ representatives e := by
  have hne : e d ≠ e (-d) := fun h => neg_ne_self hd (e.injective h).symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (rep_mem.mpr h)
  · exact Or.inr (rep_mem.mpr (by simpa only [neg_neg] using h))

private theorem reps_card {k n : ℕ} (e : Affine k ≃ Fin n) :
    (representatives e).card = (n - 1) / 2 := by
  classical
  let R := representatives e
  have hDis : Disjoint R (R.image (fun d => -d)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hI
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hI
    exact neg_not_rep hw hd
  have hUnion : R ∪ R.image (fun d => -d) = Finset.univ.erase 0 := by
    ext d
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨w, hw, rfl⟩)
      · exact rep_nonzero h
      · simpa using rep_nonzero hw
    · intro hd
      rcases rep_exists e hd with h | h
      · exact Or.inl h
      · exact Or.inr ⟨-d, h, neg_neg d⟩
  have hCard := congrArg Finset.card hUnion
  have hNeg : Function.Injective (fun d : Affine k => -d) := fun _ _ h => neg_injective h
  rw [Finset.card_union_of_disjoint hDis, Finset.card_image_of_injective _ hNeg,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_congr e,
    Fintype.card_fin] at hCard
  change R.card = (n - 1) / 2
  omega

private theorem unique_rep {k n : ℕ} (e : Affine k ≃ Fin n) {d : Affine k} (hd : d ≠ 0) :
    ∃! c : ↥(representatives e), c.val = d ∨ c.val = -d := by
  rcases rep_exists e hd with h | h
  · refine ⟨⟨d, h⟩, Or.inl rfl, ?_⟩
    rintro ⟨c, hc⟩ (he | he)
    · exact Subtype.ext he
    · exact (neg_not_rep h (he ▸ hc)).elim
  · refine ⟨⟨-d, h⟩, Or.inr rfl, ?_⟩
    rintro ⟨c, hc⟩ (he | he)
    · exact (neg_not_rep (he ▸ hc) h).elim
    · exact Subtype.ext he

private theorem affine_decomposition {n k : ℕ} (hn : n = 3 ^ k)
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (hCl : CliqueParts F)
    (hdeg : ∀ v, F.degree v = 2) :
    ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
      (∀ i, Nonempty (D i ≃g F)) ∧ ∀ x y, (completeGraph (Fin n)).Adj x y ↔ ∃! i, (D i).Adj x y := by
  classical
  let e : Affine k ≃ Fin n := Fintype.equivOfCardEq (by rw [affine_card, Fintype.card_fin, hn])
  let q : Fin ((n - 1) / 2) ≃ ↥(representatives e) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, reps_card])
  let B (i : Fin ((n - 1) / 2)) := directionGraph (q i).val (rep_nonzero (q i).property)
  let D (i : Fin ((n - 1) / 2)) := (B i).comap e.symm
  refine ⟨D, ?_, ?_⟩
  · intro i
    let eD : D i ≃g B i := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
    have hcard : Fintype.card (Affine k) = Fintype.card (Fin n) := Fintype.card_congr e
    have hBd (x : Affine k) : (B i).degree x = 2 := direction_degree _ _ x
    obtain ⟨eF⟩ := clique_iso (B i) F (direction_cliques _ _) hCl hBd hdeg hcard
    exact ⟨eD.trans eF⟩
  · intro x y
    constructor
    · intro hxy
      have hne : x ≠ y := hxy
      have hd : e.symm y - e.symm x ≠ 0 := by
        intro hz
        exact hne (e.symm.injective (sub_eq_zero.mp hz).symm)
      obtain ⟨c, hc, huniq⟩ := unique_rep e hd
      refine ⟨q.symm c, ?_, ?_⟩
      · change (B (q.symm c)).Adj (e.symm x) (e.symm y)
        simp only [B, direction_diff, q.apply_symm_apply]
        exact hc
      · intro j hj
        apply q.injective
        rw [q.apply_symm_apply]
        apply huniq
        exact (direction_diff (q j).val (rep_nonzero (q j).property) (e.symm x) (e.symm y)).mp hj
    · rintro ⟨i, hi, _⟩ rfl
      exact (D i).irrefl hi

/-- The triangle-containing branch at orders that are not powers of three. -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 7 ≤ n → (¬ ∃ k : ℕ, n = 3 ^ k) →
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (∀ v, F.degree v = 2) →
    IsEmpty (F ≃g oberwolfachException9) → IsEmpty (F ≃g oberwolfachException11) →
    IsEmpty (F ≃g cycleGraph n) →
    (∃ a b c : Fin n, F.Adj a b ∧ F.Adj b c ∧ F.Adj c a) →
    ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
      (∀ i, Nonempty (D i ≃g F)) ∧ ∀ x y, (completeGraph (Fin n)).Adj x y ↔ ∃! i, (D i).Adj x y

/-- At orders that are powers of three, the branch with a triangle and a longer component. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 7 ≤ n → (∃ k : ℕ, n = 3 ^ k) →
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (∀ v, F.degree v = 2) →
    IsEmpty (F ≃g oberwolfachException9) → IsEmpty (F ≃g oberwolfachException11) →
    IsEmpty (F ≃g cycleGraph n) →
    (∃ a b c : Fin n, F.Adj a b ∧ F.Adj b c ∧ F.Adj c a) →
    (∃ a b c : Fin n, F.Adj a b ∧ F.Adj b c ∧ a ≠ c ∧ ¬ F.Adj a c) →
    ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
      (∀ i, Nonempty (D i ≃g F)) ∧ ∀ x y, (completeGraph (Fin n)).Adj x y ↔ ∃! i, (D i).Adj x y

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1_H2_R1.H1 := by
  intro h1 h2 n hn h7 F _ hdeg h9 h11 hc ht
  by_cases hp : ∃ k : ℕ, n = 3 ^ k
  · by_cases hCl : CliqueParts F
    · obtain ⟨k, hk⟩ := hp
      exact affine_decomposition hk F hCl hdeg
    · unfold CliqueParts at hCl
      push Not at hCl
      exact h2 n hn h7 hp F hdeg h9 h11 hc ht hCl
  · exact h1 n hn h7 hp F hdeg h9 h11 hc ht

end OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1_H2_R1_H1_R1
