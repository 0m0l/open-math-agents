import OMAStatements.S_arxiv_1808_00455

/-!
# Vertex-k-maximal hypergraphs, an unconditional range and a smaller finite test

Tian, Lai and Meng, Conjecture 2, arXiv:1808.00455, §4.
For r ≥ 3 and k < 3r, and for graphs with k ≤ 4, we prove the bound
for every n > 2k. The proof only needs the connectivity exclusion.

Write C(t) = choose(t,r) and F(V) = C(t) - M(V) for |V| = k+t, where
M counts missing r-sets. For t < 3r twice F is at most the number of edges
in each t-set. At t = k this pays for the overlap of two children.

For the remaining parameters put D = r F + (k-t) choose(k-1,r-1).
This is r times the excess in edges. We show (2^r-1) F ≤ C(t) and use
convexity to bound D by J = floor(r C(k)/(2^r-1)) at a split with
both side sizes ≤ k. At larger splits positive D drops by at least one
from the larger child to the parent under the rooted tests below.
Only 0 < D ≤ J and k < t ≤ 2k · 2^(J-D) require tests.

The rooted criterion and descent build on @Deldor14's R1 (PR 272901)
and the separator estimates by @brennanmceachran on the LeftToSolve desk.
-/

open Finset OMA.S_arxiv_1808_00455

namespace OMA.R_arxiv_1808_00455_R3

/-- Rooted graph test. The scaled excess d is twice the excess in edges.
No test at t = k, or for t above the indicated bound, is needed. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    let J := 2 * k.choose 2 / 3
    ∀ n : ℕ, ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 2) → ¬ KbarGt E k →
    ∀ t : ℕ, k < t → ∀ V : Finset (Fin n), V.card = k + t →
      let d := (2 : ℤ) * ((t.choose 2 : ℤ) - (V.powersetCard 2 \ E).card) +
        ((k : ℤ) - t) * ((k - 1 : ℕ).choose 1 : ℤ)
      0 < d → d ≤ (J : ℤ) → t ≤ 2 * k * 2 ^ (J - d.toNat) →
        ∀ T ⊆ V, T.card = k → d < (2 : ℤ) * (T.powersetCard 2 ∩ E).card

/-- Rooted test for the remaining uniformities. For each k,r only the
induced family on V matters, so the range of tests is finite up to relabeling. -/
def H2 : Prop :=
  ∀ k r : ℕ, 3 ≤ r → 3 * r ≤ k →
    let J := r * k.choose r / (2 ^ r - 1)
    ∀ n : ℕ, ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) → ¬ KbarGt E k →
    ∀ t : ℕ, k < t → ∀ V : Finset (Fin n), V.card = k + t →
      let d := (r : ℤ) * ((t.choose r : ℤ) - (V.powersetCard r \ E).card) +
        ((k : ℤ) - t) * ((k - 1 : ℕ).choose (r - 1) : ℤ)
      0 < d → d ≤ (J : ℤ) → t ≤ 2 * k * 2 ^ (J - d.toNat) →
        ∀ T ⊆ V, T.card = k → d < (r : ℤ) * (T.powersetCard r ∩ E).card

variable {n k r t : ℕ} {E : Finset (Finset (Fin n))}

/-- Retain two separated vertices when padding a small cut to size k. -/
lemma split {V : Finset (Fin n)} (h : ¬ KbarGt E k) (hv : k + 2 ≤ V.card) :
    ∃ S A B : Finset (Fin n), V = S ∪ (A ∪ B) ∧ Disjoint S (A ∪ B) ∧ Disjoint A B ∧
      S.card = k ∧ 0 < A.card ∧ A.card ≤ B.card ∧
      ∀ e ∈ E, e ⊆ A ∪ B → e ⊆ A ∨ e ⊆ B := by
  classical
  let U := E.filter fun e => e ⊆ V
  have hcut : ∃ R ⊆ V, R.card ≤ k ∧ ¬ Conn (V \ R) (U.filter (fun e => e ⊆ V \ R)) := by
    by_contra! hc
    apply h
    refine ⟨V, U, filter_subset _ _, fun _ he => (mem_filter.mp he).2, ?_, fun _ => hv⟩
    rintro R ⟨hs, hn⟩
    by_contra! he
    exact hn (hc R hs (by omega))
  obtain ⟨R, hR, hRk, hnot⟩ := hcut
  let P := fun u v => ∃ e ∈ U.filter (fun e => e ⊆ V \ R), u ∈ e ∧ v ∈ e
  change ¬ ∀ u ∈ V \ R, ∀ v ∈ V \ R, Relation.ReflTransGen P u v at hnot
  push Not at hnot
  obtain ⟨x, hx, y, hy, hxy⟩ := hnot
  have hr : R ⊆ V \ {x,y} := by
    intro v hh
    refine mem_sdiff.mpr ⟨hR hh, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact (mem_sdiff.mp hx).2 hh
    · exact (mem_sdiff.mp hy).2 hh
  have hc : k ≤ (V \ {x,y}).card := by
    have h1 := card_sdiff_add_card_inter V ({x,y} : Finset (Fin n))
    have h2 := (card_le_card (inter_subset_right (s₁ := V) (s₂ := {x,y}))).trans card_le_two
    omega
  obtain ⟨S, hrs, hsv, hs⟩ := exists_subsuperset_card_eq hr hRk hc
  have hSV : S ⊆ V := hsv.trans sdiff_subset
  let T := V \ S
  have hxT : x ∈ T := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun ht =>
    (mem_sdiff.mp (hsv ht)).2 (by simp)⟩
  have hyT : y ∈ T := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun ht =>
    (mem_sdiff.mp (hsv ht)).2 (by simp)⟩
  let A := T.filter (Relation.ReflTransGen P x)
  let B := T \ A
  have hAT : A ⊆ T := filter_subset _ _
  have hT : A ∪ B = T := union_sdiff_of_subset hAT
  have ha : 0 < A.card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hxT, .refl⟩⟩
  have hb : 0 < B.card := card_pos.mpr ⟨y, mem_sdiff.mpr
    ⟨hyT, fun hy' => hxy (mem_filter.mp hy').2⟩⟩
  have hsep : ∀ e ∈ E, e ⊆ T → e ⊆ A ∨ e ⊆ B := by
    intro e he ht
    by_cases hh : ∃ v ∈ e, v ∈ A
    · obtain ⟨v, hve, hva⟩ := hh
      have hs' : e ⊆ V \ R := ht.trans (sdiff_subset_sdiff (Subset.refl V) hrs)
      have heU : e ∈ U := mem_filter.mpr ⟨he, hs'.trans sdiff_subset⟩
      left
      intro w hw
      exact mem_filter.mpr ⟨ht hw, (mem_filter.mp hva).2.tail
        ⟨e, mem_filter.mpr ⟨heU, hs'⟩, hve, hw⟩⟩
    · exact Or.inr fun w hw => mem_sdiff.mpr ⟨ht hw, fun hwa => hh ⟨w, hw, hwa⟩⟩
  have hv' : V = S ∪ T := (union_sdiff_of_subset hSV).symm
  have hd : Disjoint S T := disjoint_sdiff
  rcases le_total A.card B.card with hle | hle
  · refine ⟨S, A, B, ?_, ?_, disjoint_sdiff, hs, ha, hle, ?_⟩ <;> rw [hT] <;> assumption
  · refine ⟨S, B, A, ?_, ?_, disjoint_sdiff.symm, hs, hb, hle, ?_⟩
    · rwa [union_comm B A, hT]
    · rwa [union_comm B A, hT]
    · rw [union_comm B A, hT]
      exact fun e he ht => (hsep e he ht).symm

variable {m p : Finset (Fin n) → ℤ}
variable {S A B V X Y T : Finset (Fin n)}

lemma size_id (E : Finset (Finset (Fin n))) (r : ℕ) (U : Finset (Fin n)) :
    (((U.powersetCard r \ E).card : ℤ) + (U.powersetCard r ∩ E).card) =
      (U.card.choose r : ℤ) := by
  exact_mod_cast (card_sdiff_add_card_inter (U.powersetCard r) E).trans (card_powersetCard r U)

lemma present_sum (hr : 0 < r)
    (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ))
    (hd : Disjoint A B) (hs : ∀ e ∈ E, e ⊆ A ∪ B → e ⊆ A ∨ e ⊆ B) :
    p (A ∪ B) = p A + p B := by
  have hu : (A ∪ B).powersetCard r ∩ E = (A.powersetCard r ∩ E) ∪ (B.powersetCard r ∩ E) := by
    ext e
    simp only [mem_inter, mem_union, mem_powersetCard]
    exact ⟨fun h => (hs e h.2 h.1.1).imp (fun ha => ⟨⟨ha, h.1.2⟩, h.2⟩)
        (fun hb => ⟨⟨hb, h.1.2⟩, h.2⟩),
      fun h => h.elim (fun he => ⟨⟨he.1.1.trans subset_union_left, he.1.2⟩, he.2⟩)
        (fun he => ⟨⟨he.1.1.trans subset_union_right, he.1.2⟩, he.2⟩)⟩
  have hdis : Disjoint (A.powersetCard r ∩ E) (B.powersetCard r ∩ E) := by
    refine disjoint_left.mpr fun e ha hb => ?_
    obtain ⟨hea, hc⟩ := mem_powersetCard.mp (mem_inter.mp ha).1
    obtain ⟨x, hx⟩ := card_pos.mp (hc.symm ▸ hr : 0 < e.card)
    exact disjoint_left.mp hd (hea hx) ((mem_powersetCard.mp (mem_inter.mp hb).1).1 hx)
  rw [hp, hp, hp, hu, card_union_of_disjoint hdis, Nat.cast_add]

/-- Count missing sets on two or three overlapping regions, subtracting shared
missing sets. The empty triple intersection is not needed for the inequality. -/
lemma missing_two (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hx : X ⊆ V) (hy : Y ⊆ V) :
    m X + m Y ≤ m V + m (X ∩ Y) := by
  let M := fun U : Finset (Fin n) => U.powersetCard r \ E
  have hsub : M X ∪ M Y ⊆ M V :=
    union_subset (sdiff_subset_sdiff (powersetCard_mono hx) (Subset.refl E))
      (sdiff_subset_sdiff (powersetCard_mono hy) (Subset.refl E))
  have hi : M X ∩ M Y ⊆ M (X ∩ Y) := by
    intro e he
    obtain ⟨he₁, he₂⟩ := mem_inter.mp he
    obtain ⟨hee, hnot⟩ := mem_sdiff.mp he₁
    obtain ⟨heX, her⟩ := mem_powersetCard.mp hee
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨subset_inter heX (mem_powersetCard.mp (mem_sdiff.mp he₂).1).1, her⟩, hnot⟩
  have h := (card_union_add_card_inter (M X) (M Y)).symm.trans_le
    (Nat.add_le_add (card_le_card hsub) (card_le_card hi))
  rw [hm, hm, hm, hm]
  exact_mod_cast h

lemma missing_three (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hx : X ⊆ V) (hy : Y ⊆ V) (ht : T ⊆ V) :
    m X + m Y + m T ≤ m V + m (X ∩ Y) + m (X ∩ T) + m (Y ∩ T) := by
  let M := fun U : Finset (Fin n) => U.powersetCard r \ E
  have hm' (U : Finset (Fin n)) : m U = ((M U).card : ℤ) := hm U
  have hmono (U : Finset (Fin n)) (hu : U ⊆ V) : M U ⊆ M V :=
    sdiff_subset_sdiff (powersetCard_mono hu) (Subset.refl E)
  have hi (U W : Finset (Fin n)) : M U ∩ M W ⊆ M (U ∩ W) := by
    intro e he
    obtain ⟨he₁, he₂⟩ := mem_inter.mp he
    obtain ⟨hee, hnot⟩ := mem_sdiff.mp he₁
    obtain ⟨heX, her⟩ := mem_powersetCard.mp hee
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨subset_inter heX (mem_powersetCard.mp (mem_sdiff.mp he₂).1).1, her⟩, hnot⟩
  have hs := card_le_card (union_subset (union_subset (hmono X hx) (hmono Y hy)) (hmono T ht))
  have h1 := card_union_add_card_inter (M X) (M Y)
  have h2 := card_union_add_card_inter (M X ∪ M Y) (M T)
  have h3 := card_le_card (hi X Y)
  have h4 : ((M X ∪ M Y) ∩ M T).card ≤ (M (X ∩ T)).card + (M (Y ∩ T)).card := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_le_card (hi X T)) (card_le_card (hi Y T)))
  simp only [hm']
  omega

lemma split_arith (hr : 0 < r) (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ))
    (hv : V = S ∪ (A ∪ B)) (hS : Disjoint S (A ∪ B)) (hD : Disjoint A B)
    (hs : ∀ e ∈ E, e ⊆ A ∪ B → e ⊆ A ∨ e ⊆ B) :
    let f := ((A ∪ B).card.choose r : ℤ) - m V
    let fa := (A.card.choose r : ℤ) - m (S ∪ A)
    let fb := (B.card.choose r : ℤ) - m (S ∪ B)
    f ≤ fa + p B ∧ f ≤ fb + p A ∧ f + p S ≤ fa + fb + (S.card.choose r : ℤ) := by
  have he (U : Finset (Fin n)) : (U.card.choose r : ℤ) = m U + p U := by
    rw [hm, hp, size_id]
  have hx : S ∪ A ⊆ V := by rw [hv]; exact union_subset_union (Subset.refl S) subset_union_left
  have hy : S ∪ B ⊆ V := by rw [hv]; exact union_subset_union (Subset.refl S) subset_union_right
  have ht : A ∪ B ⊆ V := by rw [hv]; exact subset_union_right
  have hxy : (S ∪ A) ∩ (S ∪ B) = S := by
    ext v
    simp only [mem_inter, mem_union]
    have h : v ∈ A → v ∉ B := fun h => disjoint_left.mp hD h
    tauto
  have hxt : (S ∪ A) ∩ (A ∪ B) = A := by
    ext v
    have h : v ∈ S → v ∉ A ∪ B := fun h => disjoint_left.mp hS h
    simp only [mem_inter, mem_union] at h ⊢
    tauto
  have hyt : (S ∪ B) ∩ (A ∪ B) = B := by
    ext v
    have h : v ∈ S → v ∉ A ∪ B := fun h => disjoint_left.mp hS h
    simp only [mem_inter, mem_union] at h ⊢
    tauto
  have h1 := missing_two hm hx ht
  have h2 := missing_two hm hy ht
  have h3 := missing_three hm hx hy ht
  rw [hxt] at h1
  rw [hyt] at h2
  rw [hxy, hxt, hyt] at h3
  dsimp only
  rw [he, he, he, he, present_sum hr hp hD hs]
  omega

/-- If a proposed root misses a vertex of the two sides then all r-sets
through that vertex and one vertex on the other side are missing off the root. -/
lemma missed_pair (hr : 2 ≤ r) (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (ht : A ∪ B ⊆ V) (ha : 0 < A.card) (hb : 0 < B.card)
    (hd : Disjoint A B) (hs : ∀ e ∈ E, e ⊆ A ∪ B → e ⊆ A ∨ e ⊆ B)
    (hw : T ⊆ V) (hn : ¬ A ∪ B ⊆ T) :
    (((A ∪ B).card - 2).choose (r - 2) : ℤ) ≤ m V - m T := by
  obtain ⟨x,hx⟩ := card_pos.mp ha
  obtain ⟨y,hy⟩ := card_pos.mp hb
  obtain ⟨u, hu, v, hv, hnot⟩ : ∃ u ∈ A, ∃ v ∈ B, u ∉ T ∨ v ∉ T := by
    obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
    rcases mem_union.mp hz with hz | hz
    · exact ⟨z,hz,y,hy,.inl hz'⟩
    · exact ⟨x,hx,z,hz,.inr hz'⟩
  let D : Finset (Fin n) := {u,v}
  have hD : D.card = 2 := card_pair (disjoint_iff_ne.mp hd u hu v hv)
  have hDT : D ⊆ A ∪ B := by
    intro z hz
    simp only [D, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_union_left _ hu
    · exact mem_union_right _ hv
  let C := (A ∪ B) \ D
  let M := V.powersetCard r \ E
  let L := T.powersetCard r \ E
  have hL : L ⊆ M := sdiff_subset_sdiff (powersetCard_mono hw) (Subset.refl E)
  have hc : C.card = (A ∪ B).card - 2 := (card_sdiff_of_subset hDT).trans (by rw [hD])
  have ht' : (C.powersetCard (r - 2)).card ≤ (M \ L).card := by
    refine card_le_card_of_injOn (fun e => D ∪ e) ?_ ?_
    · intro e he
      obtain ⟨heC, hec⟩ := mem_powersetCard.mp he
      have hde : Disjoint D e := disjoint_sdiff.mono_right heC
      have heT : D ∪ e ⊆ A ∪ B := union_subset hDT (heC.trans sdiff_subset)
      have hem : D ∪ e ∈ V.powersetCard r := mem_powersetCard.mpr
        ⟨heT.trans ht, by rw [card_union_of_disjoint hde, hD, hec]; omega⟩
      have hdu : u ∈ D ∪ e := by simp [D]
      have hdv : v ∈ D ∪ e := by simp [D]
      have hne : D ∪ e ∉ E := by
        intro h
        rcases hs _ h heT with h | h
        · exact disjoint_left.mp hd (h hdv) hv
        · exact disjoint_left.mp hd hu (h hdu)
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hem,hne⟩, fun h => ?_⟩
      have hh := (mem_powersetCard.mp (mem_sdiff.mp h).1).1
      exact hnot.elim (fun h => h (hh hdu)) (fun h => h (hh hdv))
    · intro e he f hf hef
      have hsub (q : Finset (Fin n)) (hq : q ∈ C.powersetCard (r - 2)) :
          (D ∪ q) \ D = q := by
        have hqd : Disjoint D q := disjoint_sdiff.mono_right (mem_powersetCard.mp hq).1
        ext z
        have h : z ∈ D → z ∉ q := fun h => disjoint_left.mp hqd h
        simp only [mem_sdiff, mem_union]
        tauto
      exact (hsub e he).symm.trans ((congrArg (fun w => w \ D) hef).trans (hsub f hf))
  rw [card_powersetCard, hc] at ht'
  have hcard := card_sdiff_add_card_eq_card hL
  change (((A ∪ B).card - 2).choose (r - 2) : ℤ) ≤ m V - m T
  rw [hm, hm]
  change (((A ∪ B).card - 2).choose (r - 2) : ℤ) ≤ (M.card : ℤ) - L.card
  omega

lemma middle_pairs (hr : 2 ≤ r) (ht : t < 3 * r) :
    (t / 2).choose r ≤ (t - 2).choose (r - 2) := by
  by_cases h : t < 2 * r
  · rw [Nat.choose_eq_zero_of_lt (by omega : t / 2 < r)]
    exact Nat.zero_le _
  have hi : t / 2 ≤ 2 * r - 2 := by omega
  calc
    _ ≤ (2 * r - 2).choose r := Nat.choose_le_choose _ hi
    _ = (2 * r - 2).choose (r - 2) := by
      rw [← Nat.choose_symm (by omega : r ≤ 2 * r - 2), show 2 * r - 2 - r = r - 2 by omega]
    _ ≤ _ := Nat.choose_le_choose _ (by omega)

lemma present_le (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ))
    (U : Finset (Fin n)) : p U ≤ (U.card.choose r : ℤ) := by
  rw [hp]
  exact_mod_cast (card_le_card inter_subset_left).trans_eq (card_powersetCard r U)

lemma small_order (hr : 2 ≤ r) (h : ¬ KbarGt E k)
    (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ)) :
    ∀ t : ℕ, t < 3 * r → ∀ V : Finset (Fin n), V.card = k + t →
      ((t.choose r : ℤ) - m V ≤ ((t / 2).choose r : ℤ)) ∧
        ∀ T ⊆ V, T.card = t → 2 * ((t.choose r : ℤ) - m V) ≤ p T := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht V hV
    by_cases hsmall : t < 2
    · rw [Nat.choose_eq_zero_of_lt (by omega : t < r), hm]
      exact ⟨by omega, fun T _ _ => by rw [hp]; omega⟩
    obtain ⟨S,A,B,hv,hs,hd,hk,ha,hab,hsep⟩ := split (V := V) h (by omega)
    have ht' : (A ∪ B).card = t := by
      rw [hv, card_union_of_disjoint hs, hk] at hV
      omega
    have habt := (card_union_of_disjoint hd).symm.trans ht'
    have hxa : (S ∪ A).card = k + A.card := by
      rw [card_union_of_disjoint (hs.mono_right subset_union_left), hk]
    have hyb : (S ∪ B).card = k + B.card := by
      rw [card_union_of_disjoint (hs.mono_right subset_union_right), hk]
    obtain ⟨hfa,_⟩ := ih A.card (by omega) (by omega) _ hxa
    obtain ⟨hfb,hb'⟩ := ih B.card (by omega) (by omega) _ hyb
    have hsplit := split_arith (by omega : 0 < r) hm hp hv hs hd hsep
    dsimp only at hsplit
    rw [ht'] at hsplit
    obtain ⟨hf₁,hf₂,_⟩ := hsplit
    have hpa : p A ≤ ((t / 2).choose r : ℤ) :=
      (present_le hp A).trans (by exact_mod_cast Nat.choose_le_choose r (by omega : A.card ≤ t / 2))
    rw [Nat.choose_eq_zero_of_lt (by omega : A.card / 2 < r)] at hfa
    have hnormal : (t.choose r : ℤ) - m V ≤ ((t / 2).choose r : ℤ) ∧
        2 * ((t.choose r : ℤ) - m V) ≤ p (A ∪ B) := by
      rw [present_sum (by omega : 0 < r) hp hd hsep]
      by_cases hbs : B.card < 2 * r
      · rw [Nat.choose_eq_zero_of_lt (by omega : B.card / 2 < r)] at hfb
        omega
      · have hzero := present_le hp A
        rw [Nat.choose_eq_zero_of_lt (by omega : A.card < r)] at hzero
        have := hb' B subset_union_right rfl
        have hmono := Nat.choose_le_choose r (by omega : B.card / 2 ≤ t / 2)
        omega
    refine ⟨hnormal.1, ?_⟩
    intro T hTV hT
    by_cases hh : A ∪ B ⊆ T
    · rw [← eq_of_subset_of_card_le hh (by omega)]
      exact hnormal.2
    have htV : A ∪ B ⊆ V := by rw [hv]; exact subset_union_right
    have hmiss := missed_pair hr hm htV ha (ha.trans_le hab) hd hsep hTV hh
    rw [ht'] at hmiss
    have hcount : m T + p T = (t.choose r : ℤ) := by rw [hm, hp, size_id, hT]
    have := middle_pairs hr ht
    omega

/-- Record the cut identities used in both inductions. -/
lemma cut_bounds (hr : 2 ≤ r) (h : ¬ KbarGt E k)
    (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ))
    (hV : V.card = k + t) (ht : 2 ≤ t) :
    ∃ S A B : Finset (Fin n), S.card = k ∧ 0 < A.card ∧ A.card ≤ B.card ∧
      A.card + B.card = t ∧ (S ∪ A).card = k + A.card ∧ (S ∪ B).card = k + B.card ∧
      (t.choose r : ℤ) - m V ≤ (B.card.choose r : ℤ) - m (S ∪ B) + A.card.choose r ∧
      (t.choose r : ℤ) - m V + p S ≤ (A.card.choose r : ℤ) - m (S ∪ A) +
        ((B.card.choose r : ℤ) - m (S ∪ B)) + k.choose r := by
  obtain ⟨S,A,B,hv,hs,hd,hk,ha,hab,hsep⟩ := split (V := V) h (by omega)
  have ht' : (A ∪ B).card = t := by
    rw [hv, card_union_of_disjoint hs, hk] at hV
    omega
  have habt := (card_union_of_disjoint hd).symm.trans ht'
  have hxa : (S ∪ A).card = k + A.card := by
    rw [card_union_of_disjoint (hs.mono_right subset_union_left), hk]
  have hyb : (S ∪ B).card = k + B.card := by
    rw [card_union_of_disjoint (hs.mono_right subset_union_right), hk]
  have hb := split_arith (by omega : 0 < r) hm hp hv hs hd hsep
  dsimp only at hb
  rw [ht', hk] at hb
  exact ⟨S,A,B,hk,ha,hab,habt,hxa,hyb,hb.2.1.trans (add_le_add_right (present_le hp A) _),hb.2.2⟩

/- The loss from a side of order a < k pays for the additive errors below. -/

lemma marked_choose (k r : ℕ) (hk : 0 < k) (hr : 0 < r) :
    k.choose r * r = k * (k - 1).choose (r - 1) := by
  cases k with
  | zero => omega
  | succ k =>
    cases r with
    | zero => omega
    | succ r => exact (Nat.add_one_mul_choose_eq k r).symm

lemma choose_times (a r : ℕ) (hr : 0 < r) :
    a.choose r * r = (a - (r - 1)) * a.choose (r - 1) := by
  cases r with
  | zero => omega
  | succ r => simpa only [Nat.succ_sub_one, mul_comm] using Nat.choose_succ_right_eq a r

lemma side_loss {a : ℕ} (hr : 2 ≤ r) (ha : a < k) :
    k * a.choose r ≤ (a - (r - 1)) * k.choose r := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
  rw [mul_assoc, mul_assoc, choose_times _ _ (by omega), marked_choose k r (by omega) (by omega),
    mul_left_comm k]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))

lemma side_gap {a : ℕ} (hr : 2 ≤ r) (ha : 0 < a) (hak : a < k) :
    k * a.choose r + k.choose r ≤ a * k.choose r := by
  have hh := Nat.mul_le_mul_right (k.choose r) (by omega : a - (r - 1) + 1 ≤ a)
  rw [add_mul, one_mul] at hh
  exact (Nat.add_le_add (side_loss hr hak) (le_refl _)).trans hh

lemma spare_one {a : ℕ} (hr : 3 ≤ r) (hk : k + 1 = 3 * r)
    (ha : r ≤ a) (ha' : a ≤ 2 * r) :
    k * (a.choose r + 1) ≤ (a - (r - 1)) * k.choose r := by
  have he : (k - 1).choose (r - 1) = (k - 2).choose (r - 2) + (k - 2).choose (r - 1) := by
    simpa only [show k - 2 + 1 = k - 1 by omega, show r - 1 - 1 = r - 2 by omega]
      using Nat.choose_succ_left (k - 2) (r - 1) (by omega)
  have ht : r ≤ (k - 2).choose (r - 2) := by
    have h : (r - 1).choose (r - 2) = r - 1 := by
      simpa only [show r - 2 + 1 = r - 1 by omega] using Nat.choose_succ_self_right (r - 2)
    have g := Nat.choose_succ_left (r - 1) (r - 2) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r), h] at g
    have hp := Nat.choose_pos (by omega : r - 2 - 1 ≤ r - 1)
    exact (show r ≤ r.choose (r - 2) by omega).trans (Nat.choose_le_choose _ (by omega))
  have hl : a.choose (r - 1) + r ≤ (k - 1).choose (r - 1) := by
    have := Nat.choose_le_choose (r - 1) (by omega : a ≤ k - 2)
    omega
  have hi := Nat.mul_le_mul_left (a - (r - 1)) hl
  rw [mul_add] at hi
  have hy : r ≤ (a - (r - 1)) * r := Nat.le_mul_of_pos_left r (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
  rw [mul_assoc, mul_assoc, add_mul, one_mul, choose_times _ _ (by omega),
    marked_choose k r (by omega) (by omega), mul_left_comm _ k]
  exact Nat.mul_le_mul_left _ (by omega)

lemma choose_double (a r : ℕ) : 2 ^ r * a.choose r ≤ (2 * a).choose r := by
  have hd : 2 ^ r * a.descFactorial r ≤ (2 * a).descFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      calc
        _ = (2 * (a - r)) * (2 ^ r * a.descFactorial r) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) ih
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm] at hd
  exact Nat.le_of_mul_le_mul_left hd (Nat.factorial_pos _)

lemma power_big (hr : 3 ≤ r) : 3 * r ≤ 2 ^ r + 1 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

lemma half_bound (hr : 3 ≤ r) (hk : k < 3 * r) {a : ℕ} (ha : 2 * a ≤ k) :
    k * a.choose r ≤ k.choose r := by
  have := power_big hr
  exact (Nat.mul_le_mul_right _ (by omega : k ≤ 2 ^ r)).trans
    ((choose_double a r).trans (Nat.choose_le_choose _ ha))
/-- Convexity on an integer interval. -/
lemma between {l a b c d x y : ℕ} (hr : 2 ≤ r) (hla : l ≤ a) (hab : a ≤ b)
    (h1 : c * l.choose r + x ≤ l * d + y) (h2 : c * b.choose r + x ≤ b * d + y) :
    c * a.choose r + x ≤ a * d + y := by
  induction a, hla using Nat.le_induction with
  | base => exact h1
  | succ a _ ih =>
    have hprev := ih (by omega)
    by_cases h : c * a.choose (r - 1) ≤ d
    · rw [Nat.choose_succ_left _ _ (by omega), mul_add, Nat.succ_mul]
      omega
    by_contra! bad
    have fail : ∀ u, a + 1 ≤ u → u * d + y < c * u.choose r + x := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact bad
      | succ u _ ih =>
        have := Nat.mul_le_mul_left c (Nat.choose_le_choose (r - 1) (by omega : a ≤ u))
        rw [Nat.choose_succ_left u r (by omega), mul_add, Nat.succ_mul]
        omega
    exact (fail b hab).not_ge h2

/-- The first point strictly above k/2 on the binomial curve. -/
lemma choose_midpoint (hr : 3 ≤ r) (hk : k < 3 * r) (hk' : 2 ≤ k) :
    let l := k / 2 + 1
    k * l.choose r + k * k.choose r ≤ 2 * l * k.choose r := by
  let l := k / 2 + 1
  have hl : 0 < l := by omega
  have hr' : 0 < r := by omega
  have h0 := power_big hr
  have hpow : 3 * r ≤ 2 ^ (r - 1) * 2 + 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact h0
  have aux : ∀ c : ℕ, l * (l - 1).choose (r - 1) ≤ c * (k - 1).choose (r - 1) →
      k * l.choose r ≤ c * k.choose r := by
    intro c h
    apply Nat.le_of_mul_le_mul_right _ hr'
    rw [mul_assoc, mul_assoc, marked_choose _ _ hl hr', marked_choose _ _ (by omega) hr',
      mul_left_comm c k]
    exact Nat.mul_le_mul_left _ h
  have hm := choose_double (l - 1) (r - 1)
  by_cases hh : 2 * l = k + 1
  · have h : l ≤ 2 ^ (r - 1) := by omega
    have he : 2 * (l - 1) = k - 1 := by omega
    rw [he] at hm
    have hb := aux 1 ((Nat.mul_le_mul_right _ h).trans (by simpa using hm))
    change k * l.choose r + _ ≤ 2 * l * _
    rw [hh, add_mul]
    omega
  have hh' : 2 * l = k + 2 := by omega
  by_cases hkr : k = 8 ∧ r = 3
  · obtain ⟨rfl,rfl⟩ := hkr
    decide
  have h : l ≤ 2 ^ (r - 1) := by
    by_cases he : r = 3
    · subst r
      norm_num
      omega
    have ht' : ∀ z : ℕ, 4 ≤ z → 3 * z + 2 ≤ 2 ^ z := by
      intro z hz
      induction z, hz using Nat.le_induction with
      | base => decide
      | succ z _ ih => rw [pow_succ]; omega
    have ht := ht' r (by omega)
    have q : 2 ^ r = 2 ^ (r - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  by_cases hrk : l < r
  · change k * l.choose r + _ ≤ 2 * l * _
    rw [Nat.choose_eq_zero_of_lt hrk, hh', add_mul]
    omega
  have he : 2 * (l - 1) = k := by omega
  rw [he] at hm
  have hd : k.choose (r - 1) ≤ 2 * (k - 1).choose (r - 1) := by
    have g := Nat.choose_mul_succ_eq (k - 1) (r - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at g
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
    rw [mul_assoc, g, mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hb := aux 2 ((Nat.mul_le_mul_right _ h).trans (hm.trans hd))
  change k * l.choose r + _ ≤ 2 * l * _
  rw [hh', add_mul]
  omega

/-- A binomial row has nondecreasing forward differences. The line bound
at the midpoint and the equality at k therefore control every intervening a. -/
lemma choose_line (hr : 3 ≤ r) (hk : k < 3 * r) (hk' : 2 ≤ k) {a : ℕ}
    (hlo : k / 2 + 1 ≤ a) (hhi : a ≤ k) :
    k * a.choose r + k * k.choose r ≤ 2 * a * k.choose r := by
  have hmid := choose_midpoint hr hk hk'
  dsimp only at hmid
  have hb := between (c := k) (d := 2 * k.choose r) (x := k * k.choose r) (y := 0)
    (by omega : 2 ≤ r) hlo hhi (by nlinarith only [hmid]) (by nlinarith only)
  nlinarith only [hb]

lemma little_pair (hr : 3 ≤ r) (hk : k < 3 * r) (hk' : 2 ≤ k)
    {a b : ℕ} (hab : a ≤ b) (hb : b < k) (ht : k < a + b) :
    k * (a.choose r + (b / 2).choose r) + k * k.choose r ≤ (a + b) * k.choose r := by
  have hm := half_bound hr hk (by omega : 2 * (b / 2) ≤ k)
  have hh := Nat.mul_le_mul_right (k.choose r) (show k + 1 ≤ a + b from ht)
  rw [add_mul, one_mul] at hh
  by_cases ha : a < r
  · rw [Nat.choose_eq_zero_of_lt ha, zero_add]
    omega
  by_cases hy : b < 2 * r
  · rw [Nat.choose_eq_zero_of_lt (by omega : b / 2 < r), add_zero]
    by_cases hl : 2 * a ≤ k
    · exact (Nat.add_le_add (half_bound hr hk hl) (le_refl _)).trans (by omega)
    · exact (choose_line hr hk hk' (by omega) (by omega)).trans
        (Nat.mul_le_mul_right _ (by omega))
  by_cases hx : k + 1 = 3 * r ∧ b = 2 * r
  · have hd := spare_one hr hx.1 (by omega : r ≤ a) (by omega)
    rw [show b / 2 = r by omega, Nat.choose_self]
    exact (Nat.add_le_add hd (le_refl _)).trans (by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega))
  rw [mul_add]
  have hd := side_loss (by omega : 2 ≤ r) (by omega : a < k)
  exact (Nat.add_le_add (Nat.add_le_add hd hm) (le_refl _)).trans (by
    have hu := Nat.mul_le_mul_right (k.choose r) (by omega : a - (r - 1) + 1 + k ≤ a + b)
    rw [add_mul, add_mul, one_mul] at hu
    exact hu)

/-- The two binomial estimates also hold for graphs with k ≤ 4. -/
lemma numerical (hr : 2 ≤ r) (hk : k < 3 * r) (hk' : 2 ≤ k)
    (hcase : 3 ≤ r ∨ k ≤ 4) :
    k * (k / 2).choose r ≤ k.choose r ∧
    ∀ a b : ℕ, a ≤ b → b < k → k < a + b →
      k * (a.choose r + (b / 2).choose r) + k * k.choose r ≤ (a + b) * k.choose r := by
  by_cases h : 3 ≤ r
  · exact ⟨half_bound h hk (by omega), fun _ _ => little_pair h hk hk'⟩
  have he : r = 2 := by omega
  subst r
  have : k ≤ 4 := by omega
  constructor
  · interval_cases k <;> decide
  intro a b hab hb ht
  interval_cases k <;> interval_cases b <;> interval_cases a <;> first | omega | decide

/-- For t > k the slope is C(k,r)/k. At t = k a child can be above this
line, but by the small-order lemma it uses at most half the common edges. -/
lemma large_order (hr : 2 ≤ r) (hk : k < 3 * r) (hk' : 2 ≤ k)
    (hcase : 3 ≤ r ∨ k ≤ 4) (h : ¬ KbarGt E k)
    (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ)) :
    ∀ t : ℕ, k < t → ∀ V : Finset (Fin n), V.card = k + t →
      (k : ℤ) * ((t.choose r : ℤ) - m V) + (k : ℤ) * (k.choose r : ℤ) ≤
        (t : ℤ) * (k.choose r : ℤ) := by
  obtain ⟨hhalf,hpair⟩ := numerical hr hk hk' hcase
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht V hV
    obtain ⟨S,A,B,hks,ha,hab,habt,hxa,hyb,hf₂,hf⟩ := cut_bounds hr h hm hp hV (by omega)
    have hn := Int.natCast_nonneg k
    rw [← habt, Nat.cast_add, add_mul]
    by_cases ha' : A.card < k
    · have hmul := mul_le_mul_of_nonneg_left hf₂ hn
      rcases lt_trichotomy B.card k with hb | hb | hb
      · have hsm := (small_order hr h hm hp B.card (by omega) _ hyb).1
        have hbnd := mul_le_mul_of_nonneg_left hsm hn
        have hi : (k : ℤ) * ((A.card.choose r : ℤ) + ((B.card / 2).choose r : ℤ)) +
            (k : ℤ) * (k.choose r : ℤ) ≤ ((A.card : ℤ) + B.card) * (k.choose r : ℤ) := by
          exact_mod_cast hpair _ _ hab hb (by omega)
        rw [habt]
        linarith only [hmul, hbnd, hi]
      · have hsm := (small_order hr h hm hp B.card (by omega) _ hyb).1
        have hbnd := mul_le_mul_of_nonneg_left hsm hn
        have hi : (k : ℤ) * ((B.card / 2).choose r : ℤ) ≤ (k.choose r : ℤ) := by
          rw [hb]
          exact_mod_cast hhalf
        have hg : (k : ℤ) * (A.card.choose r : ℤ) + (k.choose r : ℤ) ≤
            (A.card : ℤ) * (k.choose r : ℤ) := by exact_mod_cast side_gap hr ha ha'
        rw [habt]
        have hbe : (B.card : ℤ) * (k.choose r : ℤ) = (k : ℤ) * (k.choose r : ℤ) := by rw [hb]
        linarith only [hmul, hbnd, hi, hg, hbe]
      · have hbnd := ih B.card (by omega) hb _ hyb
        have hg : (k : ℤ) * (A.card.choose r : ℤ) + (k.choose r : ℤ) ≤
            (A.card : ℤ) * (k.choose r : ℤ) := by exact_mod_cast side_gap hr ha ha'
        rw [habt]
        linarith only [hmul, hbnd, hg, Int.natCast_nonneg (k.choose r)]
    have aux : ∀ u : ℕ, u < t → k ≤ u → ∀ W : Finset (Fin n), S ⊆ W → W.card = k + u →
        2 * (k : ℤ) * ((u.choose r : ℤ) - m W) + 2 * (k : ℤ) * (k.choose r : ℤ) ≤
          2 * (u : ℤ) * (k.choose r : ℤ) + (k : ℤ) * p S := by
      intro u hut hku W hsw hw
      rcases hku.eq_or_lt with he | hu
      · subst u
        have hb := (small_order hr h hm hp k hk _ hw).2 S hsw hks
        linarith only [mul_le_mul_of_nonneg_left hb hn]
      · have hh := ih u hut hu W hw
        have hps : 0 ≤ p S := by rw [hp]; omega
        linarith only [hh, mul_nonneg hn hps]
    have hx := aux A.card (by omega) (by omega) _ subset_union_left hxa
    have hy := aux B.card (by omega) (by omega) _ subset_union_left hyb
    rw [habt]
    linarith only [hx, hy, mul_le_mul_of_nonneg_left hf hn]

lemma to_real (hk' : 2 ≤ k) (hn : k ≤ n) (hu : ∀ e ∈ E, e.card = r)
    (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hi : (k : ℤ) * (((n - k).choose r : ℤ) - m univ) + (k : ℤ) * (k.choose r : ℤ) ≤
      ((n - k : ℕ) : ℤ) * (k.choose r : ℤ)) :
    (E.card : ℝ) ≤ (n.choose r : ℝ) - ((n - k).choose r : ℝ) +
      ((n : ℝ) / (k : ℝ) - 2) * (k.choose r : ℝ) := by
  let V : Finset (Fin n) := univ
  have hv : V.card = n := by simp [V]
  have he : E ⊆ V.powersetCard r :=
    fun e he => mem_powersetCard.mpr ⟨subset_univ _, hu e he⟩
  have hs : m V + (E.card : ℤ) = (n.choose r : ℤ) := by
    have heq := size_id E r V
    have hint : V.powersetCard r ∩ E = E :=
      Subset.antisymm inter_subset_right (subset_inter he (Subset.refl E))
    rw [hint, hv] at heq
    rw [hm]
    exact heq
  change (k : ℤ) * (((n - k).choose r : ℤ) - m V) + _ ≤ _ at hi
  rw [show m V = (n.choose r : ℤ) - E.card by omega] at hi
  have hi' : (k : ℝ) * ((↑((n - k).choose r) : ℝ) - ((n.choose r : ℝ) - E.card)) +
      (k : ℝ) * (k.choose r : ℝ) ≤ ((n - k : ℕ) : ℝ) * (k.choose r : ℝ) := by
    exact_mod_cast hi
  rw [Nat.cast_sub hn] at hi'
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  field_simp
  linarith only [hi']

/-- Unconditional part of the conjecture. No edge-maximality is needed. -/
theorem range_bound (hk' : 2 ≤ k) (hr : 2 ≤ r) (hk : k < 3 * r)
    (hcase : 3 ≤ r ∨ k ≤ 4) (hn : 2 * k < n)
    (hu : ∀ e ∈ E, e.card = r) (h : ¬ KbarGt E k) :
    (E.card : ℝ) ≤ (n.choose r : ℝ) - ((n - k).choose r : ℝ) +
      ((n : ℝ) / (k : ℝ) - 2) * (k.choose r : ℝ) := by
  let m := fun U : Finset (Fin n) => ((U.powersetCard r \ E).card : ℤ)
  let p := fun U : Finset (Fin n) => ((U.powersetCard r ∩ E).card : ℤ)
  apply to_real (m := m) hk' (by omega) hu (fun _ => rfl)
  exact large_order (m := m) (p := p) hr hk hk' hcase h
    (fun _ => rfl) (fun _ => rfl) (n - k) (by omega) univ (by simp; omega)

/-- Outside the special range we use the geometric denominator 2^r - 1.
Deleting the smaller side leaves at least its charge on the binomial curve. -/
lemma choose_imbalance (hr : 2 ≤ r) {a b : ℕ} (hab : a ≤ b) :
    (2 ^ r - 1) * a.choose r + b.choose r ≤ (a + b).choose r := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ 2 ^ r from Nat.succ_le_of_lt (by positivity)), ← two_mul]
    exact choose_double _ _
  | succ b _ ih =>
    rw [Nat.choose_succ_left b r (by omega), ← Nat.add_assoc a b 1,
      Nat.choose_succ_left (a + b) r (by omega), add_left_comm]
    exact Nat.add_le_add (Nat.choose_le_choose _ (by omega)) ih

lemma geometric (hr : 2 ≤ r) (h : ¬ KbarGt E k)
    (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ)) :
    ∀ t : ℕ, ∀ V : Finset (Fin n), V.card = k + t →
      ((2 ^ r - 1 : ℕ) : ℤ) * ((t.choose r : ℤ) - m V) ≤ (t.choose r : ℤ) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro V hV
    have hc := Int.natCast_nonneg (2 ^ r - 1)
    by_cases ht : t < 2
    · rw [Nat.choose_eq_zero_of_lt (by omega : t < r), hm]
      exact mul_nonpos_of_nonneg_of_nonpos hc (by omega) |>.trans (by simp)
    obtain ⟨S,A,B,_,ha,hab,habt,_,hyb,hf,_⟩ := cut_bounds hr h hm hp hV (by omega)
    have hi := ih B.card (by omega) _ hyb
    have hmul := mul_le_mul_of_nonneg_left hf hc
    have g : ((2 ^ r - 1 : ℕ) : ℤ) * (A.card.choose r : ℤ) + (B.card.choose r : ℤ) ≤
        (t.choose r : ℤ) := by
      rw [← habt]
      exact_mod_cast choose_imbalance hr hab
    linarith only [g, hi, hmul]

lemma geometric_diagonal (hr : 2 ≤ r) (hk : 2 ≤ k)
    {q b : ℕ} (hq : q + 1 = 2 ^ r) (hlo : k ≤ 2 * b) (hhi : b ≤ k) :
    (q + 1) * k * b.choose r + q * k * k.choose r ≤ b * (2 * q * k.choose r) + k * k.choose r := by
  let l := k / 2
  have h1 : 2 * l ≤ k := by omega
  refine between (l := k - l) hr (by omega) hhi ?_ (by nlinarith only)
  have hdouble := choose_double l r
  rw [← hq] at hdouble
  rcases h1.eq_or_lt with h | h
  · rw [h] at hdouble
    rw [show k - l = l by omega]
    have he := congrArg (fun x => q * x * k.choose r) h
    nlinarith only [he, Nat.mul_le_mul_left k hdouble]
  have he : 2 * l + 1 = k := by omega
  have hpr : q + 1 = 2 ^ (r - 1) * 2 := by
    rw [hq, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ r by omega)]
  have hz : r ≤ q := by
    have : r < 2 ^ r := Nat.lt_two_pow_self
    omega
  have hx := choose_double l (r - 1)
  have hy : (q + 1) * (l + 1).choose r ≤ k.choose r + (2 * l).choose (r - 1) := by
    rw [← he, Nat.choose_succ_left l r (by omega), Nat.choose_succ_left (2 * l) r (by omega)]
    rw [hpr] at hdouble ⊢
    nlinarith only [hx, hdouble]
  have hw : k * (2 * l).choose (r - 1) ≤ q * k.choose r := by
    rw [show 2 * l = k - 1 by omega, ← marked_choose k r (by omega) (by omega), mul_comm]
    exact Nat.mul_le_mul_right _ hz
  rw [show k - l = l + 1 by omega]
  have hh := congrArg (fun x => q * x * k.choose r) he
  nlinarith only [hh, hw, Nat.mul_le_mul_left k hy]

/-- Two short children. On the boundary a + b = k use the geometric
estimate. On a = b use the diagonal estimate and interpolate in a. -/
lemma geometric_pair (hr : 2 ≤ r) (hk : 2 ≤ k)
    {q a b : ℕ} (hq : q + 1 = 2 ^ r) (hab : a ≤ b) (hb : b ≤ k) (ht : k ≤ a + b) :
    (q * k) * a.choose r + (k * b.choose r + q * k * k.choose r) ≤
      a * (q * k.choose r) + (b * (q * k.choose r) + k * k.choose r) := by
  refine between (l := k - b) hr (by omega) hab ?_ ?_
  · have hi := choose_imbalance hr (by omega : k - b ≤ b)
    rw [Nat.sub_add_cancel hb, ← hq, Nat.add_sub_cancel] at hi
    have he := congrArg (fun x => x * (q * k.choose r)) (Nat.sub_add_cancel hb)
    nlinarith only [he, Nat.mul_le_mul_left k hi]
  · nlinarith only [geometric_diagonal hr hk hq (by omega : k ≤ 2 * b) hb]

/-- At order 2k, equality with a positive root count would yield a complete
(k+r)-set by adjoining a surviving edge to the k vertices off the root. -/
lemma strict_at_k (hr : 2 ≤ r) (h : ¬ KbarGt E k)
    (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ))
    (hV : V.card = k + k) (hT : T ⊆ V) (ht : T.card = k)
    (hpos : 0 < (k.choose r : ℤ) - m V) :
    (k.choose r : ℤ) - m V < p T := by
  have hcount : m T + p T = (k.choose r : ℤ) := by rw [hm, hp, size_id, ht]
  have hsub : T.powersetCard r \ E ⊆ V.powersetCard r \ E :=
    sdiff_subset_sdiff (powersetCard_mono hT) (Subset.refl E)
  by_contra! hbad
  have heq : T.powersetCard r \ E = V.powersetCard r \ E :=
    eq_of_subset_of_card_le hsub (by simp only [hm] at hcount hpos hbad; omega)
  have he : 0 < (T.powersetCard r ∩ E).card := by
    have hmono := card_le_card hsub
    simp only [hm,hp] at *
    omega
  obtain ⟨e,he⟩ := card_pos.mp he
  obtain ⟨her, heE⟩ := mem_inter.mp he
  obtain ⟨heT,hec⟩ := mem_powersetCard.mp her
  let W := V \ T ∪ e
  have hw : W.card = k + r := by
    have hd : Disjoint (V \ T) e := disjoint_sdiff.symm.mono_right heT
    unfold W
    rw [card_union_of_disjoint hd, card_sdiff_of_subset hT, ht, hV, hec]
    omega
  have hwV : W ⊆ V := union_subset sdiff_subset (heT.trans hT)
  have hn : W.powersetCard r \ E = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hfr,hn⟩ := mem_sdiff.mp hf
    obtain ⟨hfw,hfc⟩ := mem_powersetCard.mp hfr
    have hfv := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hfw.trans hwV,hfc⟩,hn⟩
    rw [← heq] at hfv
    have hft := (mem_powersetCard.mp (mem_sdiff.mp hfv).1).1
    have hfe : f ⊆ e := by
      intro x hx
      exact (mem_union.mp (hfw hx)).resolve_left (fun hh => (mem_sdiff.mp hh).2 (hft hx))
    exact hn ((eq_of_subset_of_card_le hfe (by omega)).symm ▸ heE)
  have hh := (small_order hr h hm hp r (by omega) W hw).1
  rw [hm, hn, card_empty, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : r / 2 < r)] at hh
  omega

/- Scale the excess by r. Its integral slope is L = choose(k-1,r-1).
The geometric bound on each child gives a uniform budget J for the
number of times a positive excess can drop by an integer. -/

lemma base_budget (hr : 2 ≤ r) (hk : 2 ≤ k) {L q J a b : ℕ}
    (hq : q + 1 = 2 ^ r) (hqp : 0 < q) (hL : k * L = r * k.choose r)
    (hJ : J = (r * k.choose r) / q)
    (hab : a ≤ b) (hb : b ≤ k) (ht : k ≤ a + b)
    {f g d : ℤ} (hf : f ≤ g + a.choose r) (hg : (q : ℤ) * g ≤ b.choose r)
    (hd : d = (r : ℤ) * f + ((k : ℤ) - (a + b : ℕ)) * (L : ℤ)) :
    d ≤ (J : ℤ) := by
  have hp : ((q : ℤ) * k) * (a.choose r : ℤ) +
      ((k : ℤ) * (b.choose r : ℤ) + (q : ℤ) * k * (k.choose r : ℤ)) ≤
      (a : ℤ) * (q * (k.choose r : ℤ)) + ((b : ℤ) * (q * (k.choose r : ℤ)) +
        (k : ℤ) * (k.choose r : ℤ)) := by
    exact_mod_cast geometric_pair hr hk hq hab hb ht
  have hl : (k : ℤ) * L = (r : ℤ) * (k.choose r : ℤ) := by exact_mod_cast hL
  have hx : (q : ℤ) * d ≤ (r : ℤ) * (k.choose r : ℤ) := by
    apply le_of_mul_le_mul_left _ (by omega : (0 : ℤ) < k)
    rw [hd, Nat.cast_add]
    have eq := congrArg (fun z : ℤ => (q : ℤ) * ((k : ℤ) - (a + b : ℤ)) * z) hl
    linarith only [eq, mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg r),
      mul_le_mul_of_nonneg_left hf (show (0 : ℤ) ≤ (r : ℤ) * k * q by positivity),
      mul_le_mul_of_nonneg_left hg (show (0 : ℤ) ≤ (r : ℤ) * k by positivity)]
  by_cases hd0 : 0 ≤ d
  · have hw : q * d.toNat ≤ r * k.choose r := by
      have e := Int.toNat_of_nonneg hd0
      rw [← e] at hx
      exact_mod_cast hx
    have hw' := (Nat.le_div_iff_mul_le hqp).mpr ((Nat.mul_comm _ _).trans_le hw)
    omega
  omega

lemma small_drop (hr : 2 ≤ r) (hrk : r ≤ k) {L a : ℕ}
    (hL : k * L = r * k.choose r) (ha : 0 < a) (hak : a < k) :
    (r : ℤ) * (a.choose r : ℤ) < (a : ℤ) * L := by
  have hc := Nat.choose_pos hrk
  have hi := Nat.mul_lt_mul_of_pos_left
    ((Nat.lt_add_of_pos_right hc).trans_le (side_gap hr ha hak)) (by omega : 0 < r)
  have h' : r * a.choose r < a * L := by
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [mul_left_comm k a, hL]
    nlinarith only [hi]
  exact_mod_cast h'

/-- A positive node with a long side has a strictly more expensive child
at least half its size. Record the number of such descents and apply the
rooted test only to orders and excesses still compatible with the budget. -/
lemma descent (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : r ≤ k) (h : ¬ KbarGt E k)
    {L q J : ℕ} (hq : q + 1 = 2 ^ r) (hqp : 0 < q) (hL : k * L = r * k.choose r)
    (hJ : J = (r * k.choose r) / q)
    {d : Finset (Fin n) → ℤ}
    (hm : ∀ U, m U = ((U.powersetCard r \ E).card : ℤ))
    (hp : ∀ U, p U = ((U.powersetCard r ∩ E).card : ℤ))
    (hd : ∀ U : Finset (Fin n), ∀ u : ℕ, U.card = k + u →
      d U = (r : ℤ) * ((u.choose r : ℤ) - m U) + ((k : ℤ) - u) * L)
    (test : ∀ t : ℕ, k < t → ∀ V : Finset (Fin n), V.card = k + t →
      0 < d V → d V ≤ (J : ℤ) → t ≤ 2 * k * 2 ^ (J - (d V).toNat) →
        ∀ T ⊆ V, T.card = k → d V < (r : ℤ) * p T) :
    ∀ t : ℕ, k ≤ t → ∀ V : Finset (Fin n), V.card = k + t → 0 < d V →
      (∃ j : ℕ, t ≤ 2 * k * 2 ^ j ∧ (j : ℤ) + d V ≤ (J : ℤ)) ∧
      ∀ T ⊆ V, T.card = k → d V < (r : ℤ) * p T := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht V hV hpos
    have hr0 : (0 : ℤ) < r := by omega
    obtain ⟨S,A,B,hks,ha,hab,habt,hxa,hyb,hf',hf⟩ := cut_bounds hr h hm hp hV (by omega)
    have hvd := hd V t hV
    have hx := hd _ _ hxa
    have hy := hd _ _ hyb
    have habZ : (A.card : ℤ) + B.card = t := by exact_mod_cast habt
    have hold : ∃ j : ℕ, t ≤ 2 * k * 2 ^ j ∧ (j : ℤ) + d V ≤ (J : ℤ) := by
      by_cases hb : B.card ≤ k
      · have hg := geometric hr h hm hp B.card _ hyb
        rw [show 2 ^ r - 1 = q by omega] at hg
        refine ⟨0, by simp; omega, ?_⟩
        rw [Nat.cast_zero, zero_add]
        exact base_budget hr hk hq hqp hL hJ hab hb (by omega) hf' hg (by rw [habt]; exact hvd)
      have hi := ih B.card (by omega) (by omega) _ hyb
      have hlt : d V < d (S ∪ B) := by
        by_cases hak : A.card < k
        · have hgap := small_drop hr hrk hL ha hak
          linarith only [hgap, hvd, hy, mul_le_mul_of_nonneg_left hf' hr0.le,
            congrArg (fun z : ℤ => z * L) habZ]
        have hjoin : d V + (r : ℤ) * p S ≤ d (S ∪ A) + d (S ∪ B) := by
          have hl : (k : ℤ) * L = (r : ℤ) * (k.choose r : ℤ) := by exact_mod_cast hL
          linarith only [hl, hvd, hx, hy, mul_le_mul_of_nonneg_left hf hr0.le,
            congrArg (fun z : ℤ => z * L) habZ]
        have hy' : d (S ∪ B) ≤ (r : ℤ) * p S := by
          by_cases hyy : 0 < d (S ∪ B)
          · exact ((hi hyy).2 S subset_union_left hks).le
          have hsp : 0 ≤ p S := by rw [hp]; omega
          exact (le_of_not_gt hyy).trans (mul_nonneg hr0.le hsp)
        have hi' := ih A.card (by omega) (by omega) _ hxa (by omega)
        have := hi'.2 S subset_union_left hks
        omega
      obtain ⟨j,hj,hjd⟩ := (hi (by omega)).1
      refine ⟨j + 1, ?_, by omega⟩
      rw [pow_succ, ← mul_assoc]
      omega
    refine ⟨hold, ?_⟩
    rcases ht.eq_or_lt with he | hgt
    · rw [← he] at hvd hV
      intro T hT ht
      rw [sub_self, zero_mul, add_zero] at hvd
      have hpos' : 0 < (k.choose r : ℤ) - m V := pos_of_mul_pos_right (hvd ▸ hpos) hr0.le
      rw [hvd]
      exact mul_lt_mul_of_pos_left (strict_at_k hr h hm hp hV hT ht hpos') hr0
    obtain ⟨j,hj,hjd⟩ := hold
    apply test t hgt V hV hpos (by omega)
    exact hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1808_00455.main := by
  intro graphs hyper k r hk hr
  by_cases range : k < 3 * r ∧ (3 ≤ r ∨ k ≤ 4)
  · exact ⟨2 * k + 1, fun _ hn _ hu h => range_bound hk hr range.1 range.2 hn hu h.1⟩
  have hrk : r ≤ k := by omega
  let L := (k - 1).choose (r - 1)
  let q := 2 ^ r - 1
  let J := r * k.choose r / q
  have hpow : 2 ≤ 2 ^ r := (show 2 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hr)
  have hq : q + 1 = 2 ^ r := by unfold q; omega
  have hqp : 0 < q := by omega
  have hL : k * L = r * k.choose r := by
    unfold L
    rw [← marked_choose k r (by omega) (by omega), mul_comm]
  refine ⟨k + 2 * k * 2 ^ J + 1, ?_⟩
  intro n hn E hu hmax
  have h := hmax.1
  let m := fun U : Finset (Fin n) => ((U.powersetCard r \ E).card : ℤ)
  let p := fun U : Finset (Fin n) => ((U.powersetCard r ∩ E).card : ℤ)
  let d := fun U : Finset (Fin n) =>
    (r : ℤ) * (((U.card - k).choose r : ℤ) - m U) + ((k : ℤ) - (U.card - k : ℕ)) * L
  have hd : ∀ U : Finset (Fin n), ∀ u : ℕ, U.card = k + u →
      d U = (r : ℤ) * ((u.choose r : ℤ) - m U) + ((k : ℤ) - u) * L := by
    intro U u hU
    unfold d
    rw [hU, Nat.add_sub_cancel_left]
  have test : ∀ t : ℕ, k < t → ∀ V : Finset (Fin n), V.card = k + t →
      0 < d V → d V ≤ (J : ℤ) → t ≤ 2 * k * 2 ^ (J - (d V).toNat) →
        ∀ T ⊆ V, T.card = k → d V < (r : ℤ) * p T := by
    intro t ht V hV
    rw [hd V t hV]
    by_cases he : r = 2
    · subst r
      exact graphs k (by omega) n E hu h t ht V hV
    exact hyper k r (by omega) (by omega) n E hu h t ht V hV
  have hb := descent (m := m) (p := p) (J := J) hr hk hrk h hq hqp hL rfl
    (fun _ => rfl) (fun _ => rfl) hd test
  let V : Finset (Fin n) := univ
  have hv : V.card = n := by simp [V]
  have hlow := Nat.le_mul_of_pos_right (2 * k) (by positivity : 0 < 2 ^ J)
  have hV : V.card = k + (n - k) := by omega
  have hz : d V ≤ 0 := by
    by_contra! hpos
    obtain ⟨j,hj,hjd⟩ := (hb (n - k) (by omega) V hV hpos).1
    have := hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (show j ≤ J by omega)))
    omega
  rw [hd V _ hV] at hz
  have hi : (k : ℤ) * (((n - k).choose r : ℤ) - m V) + (k : ℤ) * (k.choose r : ℤ) ≤
      ((n - k : ℕ) : ℤ) * (k.choose r : ℤ) := by
    have hl : (k : ℤ) * L = (r : ℤ) * (k.choose r : ℤ) := by exact_mod_cast hL
    apply le_of_mul_le_mul_left _ (by omega : (0 : ℤ) < r)
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hz,
      congrArg (fun z : ℤ => ((k : ℤ) - (n - k : ℕ)) * z) hl]
  exact to_real hk (by omega) hu (m := m) (fun _ => rfl) hi

end OMA.R_arxiv_1808_00455_R3
