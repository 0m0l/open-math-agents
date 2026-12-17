import OMAReductions.R_Erdos89_erdos_89_R3_H2_R1

/-!
# Two pinned distances and edge-disjoint four-cycles

Take diameter endpoints as anchors and retain the larger closed half
of the configuration. A point is encoded by an edge between two copies
of the squared-distance set. Its longitudinal and transverse coordinates
are recovered at scale twice the diameter. In particular no multiplicity
is lost on the anchor line.

Peel complete two-by-two rectangles from this bipartite graph until
the remaining edges contain no four-cycle. Keep the larger of the two
edge sets. The two outstanding bounds only concern tables of scalar
labels with explicit pairwise compatibility tests. In the second bound
the edges must partition into rectangles, with no restriction on sharing
row or column labels between rectangles.
-/

namespace OMA.R_Erdos89_erdos_89_R3_H2_R1_H2_R2

open scoped EuclideanGeometry Classical
open Finset

private abbrev Edge := ℝ × ℝ

private noncomputable def along (s : ℝ) (e : Edge) := s + e.1 - e.2
private noncomputable def height (s : ℝ) (e : Edge) := Real.sqrt (4 * s * e.1 - along s e ^ 2)

private def Compatible (D : Finset ℝ) (s : ℝ) (E : Finset Edge) : Prop :=
  0 < s ∧ s ∈ D ∧ (∀ t ∈ D, 0 ≤ t ∧ t ≤ s) ∧
  (∀ e ∈ E, e.1 ∈ D ∧ e.2 ∈ D ∧ along s e ^ 2 ≤ 4 * s * e.1) ∧
  ∀ e ∈ E, ∀ f ∈ E, ∃ t ∈ D,
    (along s e - along s f) ^ 2 + (height s e - height s f) ^ 2 = 4 * s * t

private def Rectangle (R : Finset Edge) : Prop :=
  ∃ a b c d : ℝ, a ≠ b ∧ c ≠ d ∧ R = {(a,c), (a,d), (b,c), (b,d)}

private def Packed (E : Finset Edge) : Prop :=
  ∃ W : Finset (Finset Edge), (∀ R ∈ W, Rectangle R) ∧
    (W : Set (Finset Edge)).PairwiseDisjoint id ∧ E = W.biUnion id

private lemma packed_add {R T : Finset Edge} (hr : Rectangle R)
    (hd : Disjoint R T) (hp : Packed T) : Packed (R ∪ T) := by
  obtain ⟨W,hw,hpair,rfl⟩ := hp
  have hdis (S) (hs : S ∈ W) : Disjoint R S :=
    hd.mono_right (fun x hx => mem_biUnion.mpr ⟨S,hs,hx⟩)
  refine ⟨insert R W, ?_, ?_, by simp⟩
  · intro S hs
    rcases mem_insert.mp hs with rfl | h
    · exact hr
    · exact hw S h
  · intro S hs U hu hne
    rcases mem_insert.mp hs with rfl | hsW <;> rcases mem_insert.mp hu with rfl | huW
    · exact (hne rfl).elim
    · exact hdis U huW
    · exact (hdis S hsW).symm
    · exact hpair hsW huW hne

private lemma peel (E : Finset Edge) :
    ∃ A ⊆ E, ∃ B ⊆ E, E.card ≤ A.card + B.card ∧
      (∀ R ⊆ A, ¬ Rectangle R) ∧ Packed B := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : ∀ R ⊆ E, ¬ Rectangle R
    · exact ⟨E, Subset.rfl, ∅, empty_subset _, by simp, h, ⟨∅, by simp⟩⟩
    push Not at h
    obtain ⟨R, hR, hr⟩ := h
    have hne : R.Nonempty := by
      obtain ⟨a,b,c,d,_,_,rfl⟩ := hr
      exact ⟨(a,c), by simp⟩
    have hlt : E \ R ⊂ E := by
      refine ⟨sdiff_subset, ?_⟩
      obtain ⟨p, hp⟩ := hne
      exact fun hs => (mem_sdiff.mp (hs (hR hp))).2 hp
    obtain ⟨A, ha, B, hb, hc, hf, hp⟩ := ih _ hlt
    have hd : Disjoint R B :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hb hy)).2 hx
    refine ⟨A, ha.trans sdiff_subset, R ∪ B, union_subset hR (hb.trans sdiff_subset),
      ?_, hf, packed_add hr hd hp⟩
    rw [card_union_of_disjoint hd]
    rw [card_sdiff_of_subset hR] at hc
    omega

private lemma extract (E : Finset Edge) :
    ∃ T ⊆ E, E.card ≤ 2 * T.card ∧ ((∀ R ⊆ T, ¬ Rectangle R) ∨ Packed T) := by
  obtain ⟨A, ha, B, hb, hc, hf, hp⟩ := peel E
  rcases le_total A.card B.card with h | h
  · exact ⟨B, hb, by omega, Or.inr hp⟩
  · exact ⟨A, ha, by omega, Or.inl hf⟩

private noncomputable def code (a b p : ℝ²) : Edge := (dist a p ^ 2, dist b p ^ 2)

private noncomputable def cross (a b p : ℝ²) : ℝ :=
  2 * ((b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0))

private lemma sq (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private lemma proj (a b p : ℝ²) :
    along (dist a b ^ 2) (code a b p) =
      2 * ((b 0 - a 0) * (p 0 - a 0) + (b 1 - a 1) * (p 1 - a 1)) := by
  simp only [along, code, sq]
  ring

private lemma transverse (a b p : ℝ²) :
    4 * dist a b ^ 2 * (code a b p).1 - along (dist a b ^ 2) (code a b p) ^ 2 =
      cross a b p ^ 2 := by
  rw [proj]
  simp only [code, sq, cross]
  ring

private lemma separation (a b p q : ℝ²)
    (h : (0 ≤ cross a b p ∧ 0 ≤ cross a b q) ∨
      (cross a b p ≤ 0 ∧ cross a b q ≤ 0)) :
    let s := dist a b ^ 2
    (along s (code a b p) - along s (code a b q)) ^ 2 +
      (height s (code a b p) - height s (code a b q)) ^ 2 = 4 * s * dist p q ^ 2 := by
  dsimp only [height]
  rw [transverse, transverse, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have he : (|cross a b p| - |cross a b q|) ^ 2 = (cross a b p - cross a b q) ^ 2 := by
    rcases h with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonneg h.2]
    · rw [abs_of_nonpos h.1, abs_of_nonpos h.2]
      ring
  rw [he, proj, proj, sq a b, sq p q]
  unfold cross
  ring

private lemma half (P : Finset ℝ²) (a b : ℝ²) :
    ∃ Q ⊆ P, P.card ≤ 2 * Q.card ∧ ∀ p ∈ Q, ∀ q ∈ Q,
      (0 ≤ cross a b p ∧ 0 ≤ cross a b q) ∨ (cross a b p ≤ 0 ∧ cross a b q ≤ 0) := by
  let f := fun p => 0 ≤ cross a b p
  have hc := card_filter_add_card_filter_not (s := P) f
  by_cases h : P.card ≤ 2 * (P.filter f).card
  · exact ⟨_, filter_subset f P, h, fun _ hp _ hq =>
      Or.inl ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩⟩
  · refine ⟨_, filter_subset (fun p => ¬ f p) P, by omega, fun _ hp _ hq => ?_⟩
    exact Or.inr ⟨le_of_not_ge (mem_filter.mp hp).2, le_of_not_ge (mem_filter.mp hq).2⟩

private lemma encode (P : Finset ℝ²) (hP : 1 < P.card) :
    ∃ (D : Finset ℝ) (s : ℝ) (T : Finset Edge),
      D.card ≤ 2 * distinctDistances P ∧ Compatible D s T ∧
      P.card ≤ 4 * T.card ∧ T.card ≤ P.card ∧
      ((∀ R ⊆ T, ¬ Rectangle R) ∨ Packed T) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hP
  have hd : P.offDiag.Nonempty := ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,hxy⟩⟩
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := exists_max_image P.offDiag (fun z => dist z.1 z.2 ^ 2) hd
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
  let s := dist a b ^ 2
  have hs : 0 < s := pow_pos (dist_pos.mpr hne) _
  let D := insert (0 : ℝ) ((distanceSet P).image (fun t => t ^ 2))
  have memD (p : ℝ²) (hp : p ∈ P) (q : ℝ²) (hq : q ∈ P) : dist p q ^ 2 ∈ D := by
    by_cases he : p = q
    · simp [D, he]
    exact mem_insert_of_mem (mem_image_of_mem _ (show dist p q ∈ distanceSet P from
      mem_image.mpr ⟨(p,q), mem_offDiag.mpr ⟨hp,hq,he⟩, rfl⟩))
  have hsize : D.card ≤ 2 * distinctDistances P := by
    have hp : 0 < (distanceSet P).card := card_pos.mpr (hd.image _)
    unfold distinctDistances
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans (by omega))
  obtain ⟨Q, hQ, hc, hside⟩ := half P a b
  have hinj : Set.InjOn (code a b) (Q : Set ℝ²) := by
    intro p hp q hq he
    have eq := separation a b p q (hside p hp q hq)
    dsimp only at eq
    rw [he, sub_self, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at eq
    have hz := (mul_eq_zero.mp eq.symm).resolve_left (mul_pos (by norm_num) hs).ne'
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hcard := card_image_iff.mpr hinj
  obtain ⟨T, hT, ht, hcase⟩ := extract (Q.image (code a b))
  have hle := card_le_card hT
  have hqp := card_le_card hQ
  refine ⟨D,s,T,hsize,?_,by omega,by omega,hcase⟩
  refine ⟨hs, memD _ ha _ hb, ?_, ?_, ?_⟩
  · intro t ht'
    rcases mem_insert.mp ht' with rfl | ht'
    · exact ⟨le_rfl, hs.le⟩
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    exact ⟨sq_nonneg _, hmax z hz⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hT he)
    exact ⟨memD a ha p (hQ hp), memD b hb p (hQ hp),
      sub_nonneg.mp ((transverse a b p).symm ▸ sq_nonneg (cross a b p) :
        0 ≤ 4 * dist a b ^ 2 * (code a b p).1 - along (dist a b ^ 2) (code a b p) ^ 2)⟩
  · intro e he f hf
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hT he)
    obtain ⟨q, hq, rfl⟩ := mem_image.mp (hT hf)
    exact ⟨_, memD p (hQ hp) q (hQ hq), separation a b p q (hside p hp q hq)⟩

/-- Bound for a bipartite graph with no four-cycle. -/
def H1 : Prop :=
  let X (s : ℝ) (e : ℝ × ℝ) := s + e.1 - e.2
  let Y (s : ℝ) (e : ℝ × ℝ) := Real.sqrt (4 * s * e.1 - X s e ^ 2)
  let rect (R : Finset (ℝ × ℝ)) := ∃ a b c d : ℝ, a ≠ b ∧ c ≠ d ∧ R = {(a,c),(a,d),(b,c),(b,d)}
  ∃ C k₀ : ℕ, ∀ k ≥ k₀, ∀ (D : Finset ℝ) (s : ℝ) (E : Finset (ℝ × ℝ)),
    (0 < s ∧ s ∈ D ∧ (∀ t ∈ D, 0 ≤ t ∧ t ≤ s) ∧
      (∀ e ∈ E, e.1 ∈ D ∧ e.2 ∈ D ∧ X s e ^ 2 ≤ 4 * s * e.1) ∧
      ∀ e ∈ E, ∀ f ∈ E, ∃ t ∈ D,
        (X s e - X s f) ^ 2 + (Y s e - Y s f) ^ 2 = 4 * s * t) →
    2 ^ k ≤ 4 * E.card → E.card ≤ 2 ^ k →
    (∀ R ⊆ E, ¬ rect R) → E.card ^ 2 ≤ C ^ 2 * D.card ^ 2 * k

/-- Bound for a graph decomposed into edge-disjoint four-cycles. -/
def H2 : Prop :=
  let X (s : ℝ) (e : ℝ × ℝ) := s + e.1 - e.2
  let Y (s : ℝ) (e : ℝ × ℝ) := Real.sqrt (4 * s * e.1 - X s e ^ 2)
  let rect (R : Finset (ℝ × ℝ)) := ∃ a b c d : ℝ, a ≠ b ∧ c ≠ d ∧ R = {(a,c),(a,d),(b,c),(b,d)}
  ∃ C k₀ : ℕ, ∀ k ≥ k₀, ∀ (D : Finset ℝ) (s : ℝ) (E : Finset (ℝ × ℝ)),
    (0 < s ∧ s ∈ D ∧ (∀ t ∈ D, 0 ≤ t ∧ t ≤ s) ∧
      (∀ e ∈ E, e.1 ∈ D ∧ e.2 ∈ D ∧ X s e ^ 2 ≤ 4 * s * e.1) ∧
      ∀ e ∈ E, ∀ f ∈ E, ∃ t ∈ D,
        (X s e - X s f) ^ 2 + (Y s e - Y s f) ^ 2 = 4 * s * t) →
    2 ^ k ≤ 4 * E.card → E.card ≤ 2 ^ k →
    (∃ W : Finset (Finset (ℝ × ℝ)), (∀ R ∈ W, rect R) ∧
      (W : Set (Finset (ℝ × ℝ))).PairwiseDisjoint id ∧ E = W.biUnion id) →
    E.card ^ 2 ≤ C ^ 2 * D.card ^ 2 * k

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R1.H2 := by
  rintro ⟨C, k₁, h₁⟩ ⟨B, k₂, h₂⟩
  refine ⟨8 * (C + B), max 1 (max k₁ k₂), fun k hk => ?_⟩
  obtain ⟨P₀, h₀⟩ := Infinite.exists_subset_card_eq ℝ² (2 ^ k)
  have hne : {r : ℕ | ∃ P : Finset ℝ², P.card = 2 ^ k ∧ distinctDistances P = r}.Nonempty :=
    ⟨_, P₀, h₀, rfl⟩
  obtain ⟨P, hp, he⟩ := Nat.sInf_mem hne
  change distinctDistances P = minimalDistinctDistances ℝ² (2 ^ k) at he
  have hlarge : 1 < P.card := by
    rw [hp]
    exact one_lt_pow₀ (by decide) (by omega)
  obtain ⟨D,s,T,hD,ht,hl,hu,hcase⟩ := encode P hlarge
  rw [hp] at hl hu
  have hbound : T.card ^ 2 ≤ (C+B) ^ 2 * D.card ^ 2 * k := by
    rcases hcase with h | h
    · exact (h₁ k (by omega) D s T ht hl hu h).trans (by gcongr; omega)
    · exact (h₂ k (by omega) D s T ht hl hu h).trans (by gcongr; omega)
  rw [← he]
  calc
    (2 ^ k) ^ 2 ≤ (4 * T.card) ^ 2 := by gcongr
    _ = 16 * T.card ^ 2 := by ring
    _ ≤ 16 * ((C+B) ^ 2 * D.card ^ 2 * k) := by gcongr
    _ ≤ 16 * ((C+B) ^ 2 * (2 * distinctDistances P) ^ 2 * k) := by gcongr
    _ = (8 * (C+B)) ^ 2 * distinctDistances P ^ 2 * k := by ring

end OMA.R_Erdos89_erdos_89_R3_H2_R1_H2_R2
