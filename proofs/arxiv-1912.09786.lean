import OMAStatements.S_arxiv_1912_09786
import Mathlib

open OMA.S_arxiv_1912_09786

namespace OMA1912Proof

open scoped Classical

private lemma ord_spec {G : Type*} [CommRing G] (F : ZFiltration G) {x : G} (hx : x ≠ 0) :
    x ∈ F.V (ord F x) ∧ x ∉ F.V (ord F x + 1) := by
  unfold ord
  rw [dif_pos hx]
  exact (F.exists_ord x hx).choose_spec

private lemma ord_eq_of_mem_not_mem {G : Type*} [CommRing G] (F : ZFiltration G) {x : G}
    {d : ℤ} (h1 : x ∈ F.V d) (h2 : x ∉ F.V (d + 1)) : ord F x = d := by
  have hx : x ≠ 0 := fun h => h2 (h ▸ (F.V (d + 1)).zero_mem)
  have ⟨ho1, ho2⟩ := ord_spec F hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ho2 (F.antitone (by omega) h1)
  · exact h2 (F.antitone (by omega) ho1)

private lemma ord_le_of_mem {G : Type*} [CommRing G] (F : ZFiltration G) {x : G} {d : ℤ}
    (hx : x ≠ 0) (hm : x ∈ F.V d) : d ≤ ord F x := by
  by_contra hlt
  push Not at hlt
  exact (ord_spec F hx).2 (F.antitone (by omega) hm)

private lemma mem_of_le_ord {G : Type*} [CommRing G] (F : ZFiltration G) {x : G} {d : ℤ}
    (hx : x ≠ 0) (hle : d ≤ ord F x) : x ∈ F.V d :=
  F.antitone hle (ord_spec F hx).1

private lemma of_mk_cast_aux {G : Type*} [CommRing G] (F : ZFiltration G) {a b : ℤ}
    (hab : a = b) (x : F.V a) (y : F.V b) (hxy : x.1 = y.1) :
    DirectSum.of (GrPiece F) a (QuotientAddGroup.mk x : GrPiece F a) =
      DirectSum.of (GrPiece F) b (QuotientAddGroup.mk y : GrPiece F b) := by
  subst hab
  rw [Subtype.ext hxy]

private lemma sigma_eq_of {G : Type*} [CommRing G] (F : ZFiltration G) {x : G} (hx : x ≠ 0) :
    sigma F x = DirectSum.of (GrPiece F) (ord F x)
      (QuotientAddGroup.mk ⟨x, (ord_spec F hx).1⟩) := by
  unfold sigma
  rw [dif_pos hx]
  have hord : (F.exists_ord x hx).choose = ord F x := by unfold ord; rw [dif_pos hx]
  exact of_mk_cast_aux F hord _ _ rfl

private lemma sigma_zero {G : Type*} [CommRing G] (F : ZFiltration G) :
    sigma F (0 : G) = 0 := by
  unfold sigma
  rw [dif_neg (not_not.mpr rfl)]

private lemma sigma_ne_zero {G : Type*} [CommRing G] (F : ZFiltration G) {x : G} (hx : x ≠ 0) :
    sigma F x ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : GrRing F => z (ord F x)) h
  rw [sigma_eq_of F hx, DirectSum.of_eq_same, DirectSum.zero_apply,
    QuotientAddGroup.eq_zero_iff] at h1
  exact (ord_spec F hx).2 h1

private lemma of_mk_zero {G : Type*} [CommRing G] (F : ZFiltration G) {d : ℤ}
    {x : G} (hx : x ∈ F.V d) (hx1 : x ∈ F.V (d + 1)) :
    DirectSum.of (GrPiece F) d (QuotientAddGroup.mk ⟨x, hx⟩ : GrPiece F d) = 0 := by
  have : (QuotientAddGroup.mk ⟨x, hx⟩ : GrPiece F d) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact hx1
  rw [this, map_zero]

private lemma mk_sum_sub {G : Type*} [CommRing G] (F : ZFiltration G) {m : ℤ} {ι : Type*}
    (s : Finset ι) (g : ι → F.V m) (hval : G) (hv : hval ∈ F.V m)
    (heq : hval = ∑ i ∈ s, (g i).1) :
    (QuotientAddGroup.mk ⟨hval, hv⟩ : GrPiece F m) = ∑ i ∈ s, QuotientAddGroup.mk (g i) := by
  have hcoe : ∀ t : Finset ι, (∑ i ∈ t, g i).1 = ∑ i ∈ t, (g i).1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).1 + ·) ih
  have hsub : (⟨hval, hv⟩ : F.V m) = ∑ i ∈ s, g i := Subtype.ext (heq.trans (hcoe s).symm)
  rw [hsub]
  exact map_sum (QuotientAddGroup.mk' ((F.V (m + 1)).addSubgroupOf (F.V m))) g s

private lemma of_mk_cast {G : Type*} [CommRing G] (F : ZFiltration G) {a b : ℤ}
    (hab : a = b) (x : F.V a) (y : F.V b) (hxy : x.1 = y.1) :
    DirectSum.of (GrPiece F) a (QuotientAddGroup.mk x : GrPiece F a) =
      DirectSum.of (GrPiece F) b (QuotientAddGroup.mk y : GrPiece F b) := by
  subst hab
  rw [Subtype.ext hxy]

private lemma of_cast {G : Type*} [CommRing G] (F : ZFiltration G) {a b : ℤ}
    (hab : a = b) (x : GrPiece F a) (y : GrPiece F b) (h : ∀ hx : F.V a, ∀ hy : F.V b,
      QuotientAddGroup.mk hx = x → QuotientAddGroup.mk hy = y → hx.1 = hy.1) :
    DirectSum.of (GrPiece F) a x = DirectSum.of (GrPiece F) b y := by
  subst hab
  rcases QuotientAddGroup.mk_surjective x with ⟨hx, rfl⟩
  rcases QuotientAddGroup.mk_surjective y with ⟨hy, rfl⟩
  rw [Subtype.ext (h hx hy rfl rfl)]

private lemma of_mk_mul {G : Type*} [CommRing G] (F : ZFiltration G) {a b : ℤ}
    (x : F.V a) (y : F.V b) :
    DirectSum.of (GrPiece F) a (QuotientAddGroup.mk x : GrPiece F a) *
      DirectSum.of (GrPiece F) b (QuotientAddGroup.mk y : GrPiece F b) =
    DirectSum.of (GrPiece F) (a + b)
      (QuotientAddGroup.mk ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩ : GrPiece F (a + b)) := by
  rw [DirectSum.of_mul_of]
  rfl

private lemma of_mk_add {G : Type*} [CommRing G] (F : ZFiltration G) {d : ℤ}
    (x y : F.V d) :
    DirectSum.of (GrPiece F) d (QuotientAddGroup.mk x : GrPiece F d) +
      DirectSum.of (GrPiece F) d (QuotientAddGroup.mk y : GrPiece F d) =
    DirectSum.of (GrPiece F) d (QuotientAddGroup.mk ⟨x.1 + y.1, (F.V d).add_mem x.2 y.2⟩) := by
  rw [← map_add, ← QuotientAddGroup.mk_add]
  rfl

private lemma of_mk_neg {G : Type*} [CommRing G] (F : ZFiltration G) {d : ℤ}
    (x : F.V d) :
    -DirectSum.of (GrPiece F) d (QuotientAddGroup.mk x : GrPiece F d) =
    DirectSum.of (GrPiece F) d (QuotientAddGroup.mk ⟨-x.1, (F.V d).neg_mem x.2⟩) := by
  rw [← map_neg, ← QuotientAddGroup.mk_neg]
  rfl

private lemma of_mk_sub {G : Type*} [CommRing G] (F : ZFiltration G) {d : ℤ}
    (x y : F.V d) :
    DirectSum.of (GrPiece F) d (QuotientAddGroup.mk x : GrPiece F d) -
      DirectSum.of (GrPiece F) d (QuotientAddGroup.mk y : GrPiece F d) =
    DirectSum.of (GrPiece F) d (QuotientAddGroup.mk ⟨x.1 - y.1, (F.V d).sub_mem x.2 y.2⟩) := by
  rw [sub_eq_add_neg, of_mk_neg, of_mk_add]
  exact of_mk_cast F rfl _ _ (sub_eq_add_neg x.1 y.1).symm

/-- Projection onto the `m`-th graded component as an element of `GrRing F`. -/
private def proj {G : Type*} [CommRing G] (F : ZFiltration G) (m : ℤ) (c : GrRing F) :
    GrRing F :=
  DirectSum.of (GrPiece F) m (c m)

private lemma proj_zero {G : Type*} [CommRing G] (F : ZFiltration G) (m : ℤ) :
    proj F m 0 = 0 := by
  simp [proj]

private lemma proj_add {G : Type*} [CommRing G] (F : ZFiltration G) (m : ℤ) (a b : GrRing F) :
    proj F m (a + b) = proj F m a + proj F m b := by
  simp [proj, map_add]

private lemma proj_sum {G : Type*} [CommRing G] (F : ZFiltration G) (m : ℤ) {ι : Type*}
    (s : Finset ι) (g : ι → GrRing F) :
    proj F m (∑ i ∈ s, g i) = ∑ i ∈ s, proj F m (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [proj_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, proj_add, ih, Finset.sum_insert hi]

private lemma proj_of_same {G : Type*} [CommRing G] (F : ZFiltration G) (m : ℤ) (y : GrPiece F m) :
    proj F m (DirectSum.of (GrPiece F) m y) = DirectSum.of (GrPiece F) m y := by
  simp [proj, DirectSum.of_eq_same]

private lemma proj_mul_hom {G : Type*} [CommRing G] (F : ZFiltration G) (c : GrRing F)
    {e : ℤ} (r : GrPiece F e) (m : ℤ) :
    proj F m (c * DirectSum.of (GrPiece F) e r) =
      proj F (m - e) c * DirectSum.of (GrPiece F) e r := by
  induction c using DirectSum.induction_on with
  | zero => simp [proj_zero]
  | of k y =>
    simp only [proj]
    rw [DirectSum.of_mul_of]
    by_cases hk : k = m - e
    · have hleft : ∀ {a b : ℤ} (hab : a = b) (z : GrPiece F a),
          DirectSum.of (GrPiece F) b ((DirectSum.of (GrPiece F) a z) b) =
            DirectSum.of (GrPiece F) a z := by
        intro a b hab z; subst hab; rw [DirectSum.of_eq_same]
      have hright : ∀ {a b : ℤ} (hab : a = b) (z : GrPiece F a),
          DirectSum.of (GrPiece F) b ((DirectSum.of (GrPiece F) a z) b) *
            DirectSum.of (GrPiece F) e r =
          DirectSum.of (GrPiece F) (a + e) (GradedMonoid.GMul.mul z r) := by
        intro a b hab z; subst hab; rw [DirectSum.of_eq_same, DirectSum.of_mul_of]
      rw [hleft (by omega : k + e = m) _, hright hk y]
    · have hk' : k + e ≠ m := by omega
      rw [DirectSum.of_eq_of_ne (β := GrPiece F) (k + e) m _ (Ne.symm hk'),
        DirectSum.of_eq_of_ne (β := GrPiece F) k (m - e) _ (Ne.symm hk),
        map_zero, map_zero, zero_mul]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [add_mul, proj_add, ih₁, ih₂, proj_add, add_mul]

/-- Extract a homogeneous representation of any `a` in `Ideal.ofList rs` (as a `Fin`-sum). -/
private lemma hom_mem_ideal_fin {G : Type*} [CommRing G] (F : ZFiltration G)
    (k : ℕ) (r : Fin k → GrRing F) (dr : Fin k → ℤ)
    (hr : ∀ i, ∃ y : GrPiece F (dr i), r i = DirectSum.of (GrPiece F) (dr i) y)
    {a : GrRing F} {m : ℤ} (ha : proj F m a = a)
    (hmem : a ∈ Ideal.ofList (List.ofFn r)) :
    ∃ c : Fin k → GrRing F,
      (∀ i, ∃ y : GrPiece F (m - dr i), c i = DirectSum.of (GrPiece F) (m - dr i) y) ∧
      a = ∑ i : Fin k, c i * r i := by
  have hraw : ∀ (s : List (GrRing F)) {u : GrRing F}, u ∈ Ideal.ofList s →
      ∃ q : Fin s.length → GrRing F, u = ∑ i : Fin s.length, q i * s[i] := by
    intro s
    induction s with
    | nil =>
      intro u hu
      simp only [Ideal.ofList_nil, Ideal.mem_bot] at hu
      exact ⟨fun i => Fin.elim0 i, by simp [hu]⟩
    | cons x xs ih =>
      intro u hu
      rw [Ideal.ofList_cons, Submodule.mem_sup] at hu
      rcases hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [Ideal.mem_span_singleton'] at hu1
      rcases hu1 with ⟨c1, rfl⟩
      rcases ih hu2 with ⟨q, hq⟩
      refine ⟨fun i : Fin (x :: xs).length => Fin.cases c1 q (i.cast rfl), ?_⟩
      change c1 * x + u2 = ∑ i : Fin (xs.length + 1), Fin.cases c1 q i * (x :: xs)[i.1]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      exact congrArg (c1 * x + ·) hq
  rcases hraw (List.ofFn r) hmem with ⟨q, hq⟩
  have hlen : (List.ofFn r).length = k := List.length_ofFn
  let c : Fin k → GrRing F := fun i => proj F (m - dr i) (q (Fin.cast hlen.symm i))
  refine ⟨c, fun i => ⟨_, rfl⟩, ?_⟩
  calc a = proj F m a := ha.symm
    _ = proj F m (∑ i : Fin (List.ofFn r).length, q i * (List.ofFn r)[i]) := by rw [hq]
    _ = ∑ i : Fin (List.ofFn r).length, proj F m (q i * (List.ofFn r)[i]) := proj_sum F m _ _
    _ = ∑ i : Fin k, proj F m (q (Fin.cast hlen.symm i) * r i) := by
      refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
      change proj F m (q i * (List.ofFn r)[i.1]) = proj F m (q (Fin.cast hlen.symm (Fin.cast hlen i)) * r (Fin.cast hlen i))
      rw [List.getElem_ofFn]; rfl
    _ = ∑ i : Fin k, c i * r i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hr i with ⟨y, hy⟩
      rw [hy, proj_mul_hom]

private lemma ofList_ofFn_take {α : Type*} (k : ℕ) (r : Fin (k + 1) → α) :
    (List.ofFn r).take k = List.ofFn (fun i : Fin k => r i.castSucc) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]; rfl

/-- Graded Koszul syzygy lemma (induction on `k`). -/
private lemma graded_koszul_syzygy {G : Type*} [CommRing G] (F : ZFiltration G) :
    ∀ (k : ℕ) (r : Fin k → GrRing F) (dr : Fin k → ℤ),
      (∀ i, ∃ y : GrPiece F (dr i), r i = DirectSum.of (GrPiece F) (dr i) y) →
      RingTheory.Sequence.IsWeaklyRegular (GrRing F) (List.ofFn r) →
      ∀ (d : ℤ) (a : Fin k → GrRing F),
        (∀ i, ∃ y : GrPiece F (d - dr i), a i = DirectSum.of (GrPiece F) (d - dr i) y) →
        (∑ i : Fin k, a i * r i = 0) →
        ∃ H : Fin k → Fin k → GrRing F,
          (∀ i j, j ≤ i → H i j = 0) ∧
          (∀ i j, ∃ y : GrPiece F (d - dr j - dr i),
            H i j = DirectSum.of (GrPiece F) (d - dr j - dr i) y) ∧
          (∀ i, a i = ∑ j : Fin k, (if j < i then H j i * r j else if i < j then -(H i j * r j) else 0)) := by
  intro k
  induction k with
  | zero =>
    intro r dr _ _ d a _ _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro r dr hr hreg d a ha hsum
    have hreg_init : RingTheory.Sequence.IsWeaklyRegular (GrRing F)
        (List.ofFn (fun i : Fin k => r i.castSucc)) := by
      rw [RingTheory.Sequence.isWeaklyRegular_iff]
      intro i hi
      have hlen1 : i < (List.ofFn r).length := by simp at hi ⊢; omega
      have hsmul := hreg.regular_mod_prev i hlen1
      have htake : (List.ofFn (fun j : Fin k => r j.castSucc)).take i = (List.ofFn r).take i := by
        apply List.ext_getElem
        · simp at hi ⊢; omega
        · intro j h1 h2
          rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
          rfl
      have hget : (List.ofFn (fun j : Fin k => r j.castSucc))[i]'hi = (List.ofFn r)[i]'hlen1 := by
        rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
      rw [htake, hget]
      exact hsmul
    have hlast_reg := hreg.regular_mod_prev k (by simp)
    rw [ofList_ofFn_take] at hlast_reg
    have hlast_get : (List.ofFn r)[k]'(by simp) = r (Fin.last k) := by
      rw [List.getElem_ofFn]; rfl
    rw [hlast_get] at hlast_reg
    let I : Submodule (GrRing F) (GrRing F) :=
      Ideal.ofList (List.ofFn (fun i : Fin k => r i.castSucc)) • ⊤
    have hmul_mem : r (Fin.last k) * a (Fin.last k) ∈ I := by
      rw [Fin.sum_univ_castSucc] at hsum
      have heq : r (Fin.last k) * a (Fin.last k) = -(∑ i : Fin k, a i.castSucc * r i.castSucc) := by
        rw [mul_comm (r (Fin.last k)) (a (Fin.last k))]
        exact eq_neg_of_add_eq_zero_right hsum
      rw [heq]
      refine I.neg_mem (I.sum_mem fun i _ => ?_)
      have hri : r i.castSucc ∈ Ideal.ofList (List.ofFn (fun j : Fin k => r j.castSucc)) :=
        Ideal.subset_span (by simp)
      change a i.castSucc * r i.castSucc ∈
        Ideal.ofList (List.ofFn (fun j : Fin k => r j.castSucc)) • (⊤ : Submodule (GrRing F) (GrRing F))
      rw [smul_eq_mul, Ideal.mul_top]
      exact Ideal.mul_mem_left _ _ hri
    have ha_last_mem : a (Fin.last k) ∈ Ideal.ofList (List.ofFn (fun i : Fin k => r i.castSucc)) := by
      have hq : r (Fin.last k) • (Submodule.Quotient.mk (a (Fin.last k)) : GrRing F ⧸ I) =
          r (Fin.last k) • 0 := by
        rw [smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
        exact hmul_mem
      have hz := hlast_reg hq
      rw [Submodule.Quotient.mk_eq_zero] at hz
      change a (Fin.last k) ∈
        Ideal.ofList (List.ofFn (fun i : Fin k => r i.castSucc)) • (⊤ : Submodule (GrRing F) (GrRing F)) at hz
      rw [smul_eq_mul, Ideal.mul_top] at hz
      exact hz
    have ha_last_proj : proj F (d - dr (Fin.last k)) (a (Fin.last k)) = a (Fin.last k) := by
      rcases ha (Fin.last k) with ⟨y, hy⟩
      rw [hy, proj_of_same]
    rcases hom_mem_ideal_fin F k (fun i => r i.castSucc) (fun i => dr i.castSucc)
      (fun i => hr i.castSucc) ha_last_proj ha_last_mem with ⟨c, hc, hca⟩
    let a' : Fin k → GrRing F := fun i => a i.castSucc + c i * r (Fin.last k)
    have ha'_hom : ∀ i : Fin k, ∃ y : GrPiece F (d - dr i.castSucc),
        a' i = DirectSum.of (GrPiece F) (d - dr i.castSucc) y := by
      intro i
      rcases ha i.castSucc with ⟨ya, hya⟩
      rcases hc i with ⟨yc, hyc⟩
      rcases hr (Fin.last k) with ⟨yr, hyr⟩
      have hof_cast : ∀ {p q : ℤ} (hpq : p = q) (z : GrPiece F p),
          ∃ z' : GrPiece F q, DirectSum.of (GrPiece F) p z = DirectSum.of (GrPiece F) q z' := by
        intro p q hpq z; subst hpq; exact ⟨z, rfl⟩
      rcases hof_cast (by omega : (d - dr (Fin.last k) - dr i.castSucc) + dr (Fin.last k) =
        d - dr i.castSucc) (GradedMonoid.GMul.mul yc yr) with ⟨yp, hyp⟩
      refine ⟨ya + yp, ?_⟩
      change a i.castSucc + c i * r (Fin.last k) = _
      rw [hya, hyc, hyr, DirectSum.of_mul_of, hyp, map_add]
    have ha'_sum : ∑ i : Fin k, a' i * r i.castSucc = 0 := by
      have h1 : ∑ i : Fin k, a' i * r i.castSucc =
          (∑ i : Fin k, a i.castSucc * r i.castSucc) +
          (∑ i : Fin k, c i * r i.castSucc) * r (Fin.last k) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (a i.castSucc + c i * r (Fin.last k)) * r i.castSucc = _
        ring
      rw [h1, ← hca, ← Fin.sum_univ_castSucc (f := fun i => a i * r i)]
      exact hsum
    rcases ih (fun i => r i.castSucc) (fun i => dr i.castSucc) (fun i => hr i.castSucc)
      hreg_init d a' ha'_hom ha'_sum with ⟨H0, hH0_zero, hH0_hom, hH0_eq⟩
    let H : Fin (k + 1) → Fin (k + 1) → GrRing F := fun i j =>
      Fin.lastCases 0 (fun i0 => Fin.lastCases (c i0) (fun j0 => H0 i0 j0) j) i
    refine ⟨H, ?_, ?_, ?_⟩
    · intro i j hji
      cases i using Fin.lastCases with
      | last => simp [H]
      | cast i0 =>
        cases j using Fin.lastCases with
        | last =>
          exfalso
          exact not_lt_of_ge hji (Fin.castSucc_lt_last i0)
        | cast j0 =>
          simp only [H, Fin.lastCases_castSucc]
          exact hH0_zero i0 j0 (by simpa using hji)
    · intro i j
      cases i using Fin.lastCases with
      | last =>
        exact ⟨0, by simp [H]⟩
      | cast i0 =>
        cases j using Fin.lastCases with
        | last =>
          simpa [H] using hc i0
        | cast j0 =>
          simpa [H] using hH0_hom i0 j0
    · intro i
      cases i using Fin.lastCases with
      | last =>
        rw [hca, Fin.sum_univ_castSucc]
        simp only [lt_irrefl, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : j.castSucc < Fin.last k := Fin.castSucc_lt_last j
        simp [H, hlt]
      | cast i0 =>
        rw [Fin.sum_univ_castSucc]
        have hlt : i0.castSucc < Fin.last k := Fin.castSucc_lt_last i0
        have hnlt : ¬ Fin.last k < i0.castSucc := not_lt_of_gt hlt
        simp only [H, Fin.lastCases_castSucc, Fin.lastCases_last, hnlt, hlt, ↓reduceIte]
        have heq0 := hH0_eq i0
        change a i0.castSucc + c i0 * r (Fin.last k) = _ at heq0
        have hsum_eq : ∑ j : Fin k, (if j.castSucc < i0.castSucc then H0 j i0 * r j.castSucc
            else if i0.castSucc < j.castSucc then -(H0 i0 j * r j.castSucc) else 0) =
            ∑ j : Fin k, (if j < i0 then H0 j i0 * r j.castSucc
            else if i0 < j then -(H0 i0 j * r j.castSucc) else 0) := by
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [hsum_eq, ← heq0]
        ring


/-- Given a representation `f = ∑ g i * fs[i]` with `f ≠ 0`, `o(g) = min_{g i ≠ 0 ∧ fs[i] ≠ 0}
(ord (g i) + ord (fs[i])) ≤ ord f`, and choosing a representation maximizing `o(g)` yields
`g i * fs[i] ∈ F.V (ord f)` for all `i`! -/
private lemma part1_standard_rep {G : Type*} [CommRing G] (F : ZFiltration G) (fs : List G)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (GrRing F) (fs.map (sigma F)))
    {f : G} (hf_mem : f ∈ Ideal.ofList fs) :
    ∃ gs : List G,
      gs.length = fs.length ∧
      f = (List.zipWith (· * ·) gs fs).sum ∧
      (f = 0 → ∀ i : Fin gs.length, gs[i] = 0) ∧
      (f ≠ 0 → ∀ i : Fin fs.length, ∀ h : i.1 < gs.length,
        fs[i] ≠ 0 → gs[i.1]'h ∈ F.V (ord F f - ord F fs[i])) ∧
      (f ≠ 0 → ∀ i : Fin fs.length, ∀ h : i.1 < gs.length,
        gs[i.1]'h * fs[i] ∈ F.V (ord F f)) := by
  by_cases hf : f = 0
  · refine ⟨List.replicate fs.length 0, by simp, ?_, ?_, fun h => (h hf).elim, fun h => (h hf).elim⟩
    · simp only [hf]
      have hzero : ∀ s : List G, (List.zipWith (· * ·) (List.replicate s.length 0) s).sum = 0 := by
        intro s
        induction s with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.sum_cons,
            zero_mul, zero_add, ih]
      exact (hzero fs).symm
    · intro _ i
      simp
  · let k := fs.length
    let fFn : Fin k → G := fun i => fs[i]
    let r : Fin k → GrRing F := fun i => sigma F (fFn i)
    let dr : Fin k → ℤ := fun i => ord F (fFn i)
    have hmap : fs.map (sigma F) = List.ofFn r := by
      apply List.ext_getElem <;> simp [r, fFn, k]
    have hreg' : RingTheory.Sequence.IsWeaklyRegular (GrRing F) (List.ofFn r) := hmap ▸ hreg
    have hhom_r : ∀ i : Fin k, ∃ y : GrPiece F (dr i), r i = DirectSum.of (GrPiece F) (dr i) y := by
      intro i
      by_cases hi : fFn i = 0
      · exact ⟨0, by simp [r, hi, sigma_zero]⟩
      · exact ⟨QuotientAddGroup.mk ⟨fFn i, (ord_spec F hi).1⟩, by simp [r, dr, sigma_eq_of F hi]⟩
    have hsum_of_raw : ∀ (s : List G) {u : G}, u ∈ Ideal.ofList s →
        ∃ q : Fin s.length → G, u = ∑ i : Fin s.length, q i * s[i] := by
      intro s
      induction s with
      | nil =>
        intro u hu
        simp only [Ideal.ofList_nil, Ideal.mem_bot] at hu
        exact ⟨fun i => Fin.elim0 i, by simp [hu]⟩
      | cons x xs ih =>
        intro u hu
        rw [Ideal.ofList_cons, Submodule.mem_sup] at hu
        rcases hu with ⟨u1, hu1, u2, hu2, rfl⟩
        rw [Ideal.mem_span_singleton'] at hu1
        rcases hu1 with ⟨c1, rfl⟩
        rcases ih hu2 with ⟨q, hq⟩
        refine ⟨fun i => Fin.cases c1 q (i.cast rfl), ?_⟩
        change c1 * x + u2 = ∑ i : Fin (xs.length + 1), Fin.cases c1 q i * (x :: xs)[i.1]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ]
        exact congrArg (c1 * x + ·) hq
    -- Good representation at level `d`: `f = ∑ g i * fFn i` and `∀ i, g i * fFn i ∈ F.V d`
    -- (more precisely: `g i ∈ F.V (d - dr i)` whenever `fFn i ≠ 0`, and `g i = 0` when `fFn i = 0`).
    have hrep_at : ∀ d : ℤ, (∃ g : Fin k → G, f = ∑ i : Fin k, g i * fFn i ∧
        (∀ i : Fin k, fFn i = 0 → g i = 0) ∧
        (∀ i : Fin k, fFn i ≠ 0 → g i ∈ F.V (d - dr i))) →
        d ≤ ord F f := by
      intro d ⟨g, hgsum, hgz, hgm⟩
      refine ord_le_of_mem F hf ?_
      rw [hgsum]
      refine (F.V d).sum_mem fun i _ => ?_
      by_cases hi : fFn i = 0
      · simp [hi]
      · have hprod : g i * fFn i ∈ F.V ((d - dr i) + dr i) :=
          F.mul_mem (hgm i hi) (ord_spec F hi).1
        have heq : (d - dr i) + dr i = d := sub_add_cancel d (dr i)
        exact heq ▸ hprod
    have hstep : ∀ d : ℤ, d < ord F f →
        (∃ g : Fin k → G, f = ∑ i : Fin k, g i * fFn i ∧
          (∀ i : Fin k, fFn i = 0 → g i = 0) ∧
          (∀ i : Fin k, fFn i ≠ 0 → g i ∈ F.V (d - dr i))) →
        (∃ g' : Fin k → G, f = ∑ i : Fin k, g' i * fFn i ∧
          (∀ i : Fin k, fFn i = 0 → g' i = 0) ∧
          (∀ i : Fin k, fFn i ≠ 0 → g' i ∈ F.V (d + 1 - dr i))) := by
      intro d hlt ⟨g, hgsum, hgz, hgm⟩
      let a : Fin k → GrRing F := fun i =>
        if hi : fFn i ≠ 0 then
          DirectSum.of (GrPiece F) (d - dr i) (QuotientAddGroup.mk ⟨g i, hgm i hi⟩)
        else 0
      have ha_hom : ∀ i : Fin k, ∃ y : GrPiece F (d - dr i),
          a i = DirectSum.of (GrPiece F) (d - dr i) y := by
        intro i
        by_cases hi : fFn i ≠ 0
        · exact ⟨QuotientAddGroup.mk ⟨g i, hgm i hi⟩, by simp [a, hi]⟩
        · exact ⟨0, by simp [a, hi]⟩
      have hf_in_next : f ∈ F.V (d + 1) := mem_of_le_ord F hf (by omega)
      have hf_in_d : f ∈ F.V d := F.antitone (by omega) hf_in_next
      have ha_sum : ∑ i : Fin k, a i * r i = 0 := by
        have hterm : ∀ i : Fin k, a i * r i =
            DirectSum.of (GrPiece F) d (QuotientAddGroup.mk ⟨g i * fFn i, by
              by_cases hi : fFn i = 0
              · rw [hi, mul_zero]; exact (F.V d).zero_mem
              · exact (sub_add_cancel d (dr i)) ▸ F.mul_mem (hgm i hi) (ord_spec F hi).1⟩) := by
          intro i
          by_cases hi : fFn i = 0
          · simp [a, hi]
            exact (of_mk_zero F _ (F.V (d + 1)).zero_mem).symm
          · simp only [a, hi, ne_eq, not_false_eq_true, ↓reduceDIte, r, sigma_eq_of F hi]
            rw [of_mk_mul]
            exact of_mk_cast F (sub_add_cancel d (dr i)) _ _ rfl
        calc ∑ i : Fin k, a i * r i
            = ∑ i : Fin k, DirectSum.of (GrPiece F) d
                (QuotientAddGroup.mk ⟨g i * fFn i, _⟩ : GrPiece F d) :=
              Finset.sum_congr rfl fun i _ => hterm i
          _ = DirectSum.of (GrPiece F) d
                (QuotientAddGroup.mk ⟨∑ i : Fin k, g i * fFn i, by
                  rw [← hgsum]; exact hf_in_d⟩ : GrPiece F d) := by
              rw [← map_sum]
              congr 1
              have hall : ∀ i : Fin k, g i * fFn i ∈ F.V d := fun i => by
                by_cases hi : fFn i = 0
                · rw [hi, mul_zero]; exact (F.V d).zero_mem
                · exact (sub_add_cancel d (dr i)) ▸ F.mul_mem (hgm i hi) (ord_spec F hi).1
              exact (mk_sum_sub F Finset.univ (fun i => ⟨g i * fFn i, hall i⟩)
                (∑ i : Fin k, g i * fFn i) (by rw [← hgsum]; exact hf_in_d) rfl).symm

          _ = DirectSum.of (GrPiece F) d (QuotientAddGroup.mk ⟨f, hf_in_d⟩) :=
              of_mk_cast F rfl _ _ hgsum.symm
          _ = 0 := of_mk_zero F hf_in_d hf_in_next
      rcases graded_koszul_syzygy F k r dr hhom_r hreg' d a ha_hom ha_sum with
        ⟨H, hHzero, hHhom, hHeq⟩
      have hLift : ∀ i j : Fin k, ∃ (hval : G) (hmem : hval ∈ F.V (d - dr j - dr i)),
          (i < j → fFn i ≠ 0 → fFn j ≠ 0 →
            H i j = DirectSum.of (GrPiece F) (d - dr j - dr i) (QuotientAddGroup.mk ⟨hval, hmem⟩)) ∧
          (¬(i < j ∧ fFn i ≠ 0 ∧ fFn j ≠ 0) → hval = 0) := by
        intro i j
        by_cases hcond : i < j ∧ fFn i ≠ 0 ∧ fFn j ≠ 0
        · rcases hHhom i j with ⟨y, hy⟩
          rcases QuotientAddGroup.mk_surjective y with ⟨hv, hvy⟩
          exact ⟨hv.1, hv.2, fun _ _ _ => by rw [hy, ← hvy], fun hn => (hn hcond).elim⟩
        · exact ⟨0, (F.V _).zero_mem, fun h1 h2 h3 => (hcond ⟨h1, h2, h3⟩).elim, fun _ => rfl⟩
      choose Hval hHmem hHsig hHzero' using hLift
      let A : Fin k → Fin k → G := fun i j =>
        if j < i then Hval j i else if i < j then -(Hval i j) else 0
      have hA_skew : ∀ i j, A i j = -A j i := by
        intro i j
        by_cases h1 : j < i
        · have h2 : ¬ i < j := not_lt_of_gt h1
          simp [A, h1, h2]
        · by_cases h2 : i < j
          · simp [A, h1, h2]
          · simp [A, h1, h2]
      let g' : Fin k → G := fun i =>
        if fFn i = 0 then 0 else g i - ∑ j : Fin k, A i j * fFn j
      refine ⟨g', ?_, fun i hi => by simp [g', hi], ?_⟩
      · have hsimp_g' : ∀ i : Fin k, g' i * fFn i = (g i - ∑ j : Fin k, A i j * fFn j) * fFn i := by
          intro i
          by_cases hi : fFn i = 0
          · simp [g', hi]
          · simp [g', hi]
        calc f = ∑ i : Fin k, g i * fFn i := hgsum
          _ = ∑ i : Fin k, g i * fFn i - ∑ i : Fin k, ∑ j : Fin k, A i j * (fFn j * fFn i) := by
              suffices hzero_dbl : ∑ i : Fin k, ∑ j : Fin k, A i j * (fFn j * fFn i) = 0 by
                rw [hzero_dbl, sub_zero]
              -- Pair (i, j) with (j, i) so the argument works in every characteristic (including 2).
              have hdiag : ∀ i : Fin k, A i i = 0 := fun i => by simp [A]
              have hsplit : ∑ i : Fin k, ∑ j : Fin k, A i j * (fFn j * fFn i) =
                  (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => j < i),
                    A i j * (fFn j * fFn i)) +
                  (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                    A i j * (fFn j * fFn i)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hpart : ∀ j : Fin k,
                    A i j * (fFn j * fFn i) =
                    (if j < i then A i j * (fFn j * fFn i) else 0) +
                    (if i < j then A i j * (fFn j * fFn i) else 0) := by
                  intro j
                  rcases lt_trichotomy j i with hlt | rfl | hgt
                  · simp [hlt, not_lt_of_gt hlt]
                  · simp [hdiag]
                  · simp [hgt, not_lt_of_gt hgt]
                simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← hpart]
              rw [hsplit]
              have hneg_eq : ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                  A i j * (fFn j * fFn i) =
                  -(∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => j < i),
                    A i j * (fFn j * fFn i)) := by
                simp_rw [Finset.sum_filter]
                rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hlt : i < j
                · simp only [hlt, ↓reduceIte]
                  rw [hA_skew i j]; ring
                · simp [hlt]
              rw [hneg_eq, add_neg_cancel]
          _ = ∑ i : Fin k, (g i - ∑ j : Fin k, A i j * fFn j) * fFn i := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sub_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i : Fin k, g' i * fFn i := Finset.sum_congr rfl fun i _ => (hsimp_g' i).symm
      · intro i hi
        simp only [g', hi, ↓reduceIte]
        have hAi_mem : ∀ j : Fin k, A i j * fFn j ∈ F.V (d - dr i) := by
          intro j
          by_cases hj : fFn j = 0
          · rw [hj, mul_zero]; exact (F.V _).zero_mem
          · have hA_mem : A i j ∈ F.V (d - dr i - dr j) := by
              by_cases h1 : j < i
              · simp only [A, h1, ↓reduceIte]
                exact hHmem j i
              · by_cases h2 : i < j
                · simp only [A, h1, h2, ↓reduceIte]
                  exact F.antitone (by omega) ((F.V _).neg_mem (hHmem i j))
                · simp only [A, h1, h2, ↓reduceIte]
                  exact (F.V _).zero_mem
            have hp := F.mul_mem hA_mem (ord_spec F hj).1
            exact F.antitone (by change d - dr i ≤ (d - dr i - dr j) + ord F (fFn j); dsimp only [dr]; omega) hp
        have hsub_mem : g i - ∑ j : Fin k, A i j * fFn j ∈ F.V (d - dr i) :=
          (F.V (d - dr i)).sub_mem (hgm i hi) ((F.V (d - dr i)).sum_mem fun j _ => hAi_mem j)
        have hgr_eq : DirectSum.of (GrPiece F) (d - dr i)
            (QuotientAddGroup.mk ⟨g i - ∑ j : Fin k, A i j * fFn j, hsub_mem⟩) = 0 := by
          rw [← of_mk_sub F ⟨g i, hgm i hi⟩ ⟨∑ j : Fin k, A i j * fFn j,
            (F.V (d - dr i)).sum_mem fun j _ => hAi_mem j⟩]
          have hsum_gr : DirectSum.of (GrPiece F) (d - dr i)
              (QuotientAddGroup.mk ⟨∑ j : Fin k, A i j * fFn j,
                (F.V (d - dr i)).sum_mem fun j _ => hAi_mem j⟩ : GrPiece F (d - dr i)) =
              ∑ j : Fin k, (if j < i then H j i * r j
                else if i < j then -(H i j * r j) else 0) := by
            have hdist : DirectSum.of (GrPiece F) (d - dr i)
                (QuotientAddGroup.mk ⟨∑ j : Fin k, A i j * fFn j,
                  (F.V (d - dr i)).sum_mem fun j _ => hAi_mem j⟩ : GrPiece F (d - dr i)) =
                ∑ j : Fin k, DirectSum.of (GrPiece F) (d - dr i)
                  (QuotientAddGroup.mk ⟨A i j * fFn j, hAi_mem j⟩ : GrPiece F (d - dr i)) := by
              rw [← map_sum]
              congr 1
              exact mk_sum_sub F Finset.univ (fun j => ⟨A i j * fFn j, hAi_mem j⟩)
                (∑ j : Fin k, A i j * fFn j) ((F.V (d - dr i)).sum_mem fun j _ => hAi_mem j) rfl
            rw [hdist]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : fFn j = 0
            · have hrz : r j = 0 := by simp [r, hj, sigma_zero]
              simp only [hrz, mul_zero, neg_zero, ite_self]
              exact of_mk_zero F (hAi_mem j) (by rw [hj, mul_zero]; exact (F.V _).zero_mem)
            · by_cases h1 : j < i
              · simp only [h1, ↓reduceIte, r, sigma_eq_of F hj]
                rw [hHsig j i h1 hj hi, of_mk_mul]
                exact of_mk_cast F (by dsimp only [dr]; omega) _ _ (by simp [A, h1])
              · by_cases h2 : i < j
                · simp only [h1, h2, ↓reduceIte, r, sigma_eq_of F hj]
                  rw [hHsig i j h2 hi hj, of_mk_mul, of_mk_neg]
                  exact of_mk_cast F (by dsimp only [dr]; omega) _ _ (by simp [A, h1, h2])
                · simp only [h1, h2, ↓reduceIte]
                  exact of_mk_zero F (hAi_mem j) (by simp [A, h1, h2])
          have hai : DirectSum.of (GrPiece F) (d - dr i)
              (QuotientAddGroup.mk ⟨g i, hgm i hi⟩ : GrPiece F (d - dr i)) = a i := by
            simp [a, hi]
          rw [hai, hsum_gr, ← hHeq i, sub_self]
        have h1 := congrArg (fun z : GrRing F => z (d - dr i)) hgr_eq
        rw [DirectSum.of_eq_same, DirectSum.zero_apply, QuotientAddGroup.eq_zero_iff] at h1
        exact F.antitone (by omega) h1
    -- Initial representation exists because `f ∈ Ideal.ofList fs`.
    rcases hsum_of_raw fs hf_mem with ⟨q0, hq0⟩
    let g0 : Fin k → G := fun i => if fFn i = 0 then 0 else q0 i
    have hg0_sum : f = ∑ i : Fin k, g0 i * fFn i := by
      rw [hq0]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : fFn i = 0
      · simp only [g0, hi, ↓reduceIte, zero_mul]
        rw [show fs[i] = fFn i from rfl, hi, mul_zero]
      · simp only [g0, hi, ↓reduceIte]; rfl
    have hg0_exists : ∃ d : ℤ, ∀ i : Fin k, fFn i ≠ 0 → g0 i ∈ F.V (d - dr i) := by
      let vals : Finset ℤ := Finset.univ.image (fun i : Fin k => if g0 i = 0 then ord F f else ord F (g0 i) + dr i)
      let d0 : ℤ := vals.fold min (ord F f) id
      refine ⟨d0, fun i hi => ?_⟩
      by_cases hgi : g0 i = 0
      · rw [hgi]; exact (F.V _).zero_mem
      · have hle : d0 ≤ ord F (g0 i) + dr i := by
          have hmem : ord F (g0 i) + dr i ∈ vals :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hgi]⟩
          have hfold : ∀ (s : Finset ℤ) (a : ℤ), a ∈ s → s.fold min (ord F f) id ≤ a := by
            intro s a ha
            induction s using Finset.induction_on with
            | empty => cases ha
            | insert b s hb ih =>
              rw [Finset.fold_insert hb]
              rcases Finset.mem_insert.mp ha with rfl | hs
              · exact min_le_left _ _
              · exact le_trans (min_le_right _ _) (ih hs)
          exact hfold vals _ hmem
        exact mem_of_le_ord F hgi (by omega)
    rcases hg0_exists with ⟨d0, hd0⟩
    have hreach : ∀ m : ℕ, ∀ d : ℤ, ord F f - d ≤ m →
        (∃ g : Fin k → G, f = ∑ i : Fin k, g i * fFn i ∧
          (∀ i : Fin k, fFn i = 0 → g i = 0) ∧
          (∀ i : Fin k, fFn i ≠ 0 → g i ∈ F.V (d - dr i))) →
        ∃ g : Fin k → G, f = ∑ i : Fin k, g i * fFn i ∧
          (∀ i : Fin k, fFn i = 0 → g i = 0) ∧
          (∀ i : Fin k, fFn i ≠ 0 → g i ∈ F.V (ord F f - dr i)) := by
      intro m
      induction m with
      | zero =>
        intro d hle ⟨g, h1, h2, h3⟩
        have hge : d ≤ ord F f := hrep_at d ⟨g, h1, h2, h3⟩
        have heq : d = ord F f := by omega
        subst heq
        exact ⟨g, h1, h2, h3⟩
      | succ m ih =>
        intro d hle hgood
        have hge : d ≤ ord F f := hrep_at d hgood
        by_cases heq : d = ord F f
        · subst heq; exact hgood
        · have hlt : d < ord F f := lt_of_le_of_ne hge heq
          exact ih (d + 1) (by omega) (hstep d hlt hgood)
    have hgap : ord F f - d0 ≤ (ord F f - d0).toNat := by omega
    rcases hreach (ord F f - d0).toNat d0 hgap
      ⟨g0, hg0_sum, fun i hi => by simp [g0, hi], hd0⟩ with ⟨gf, hgfs, hgfz, hgfm⟩
    refine ⟨List.ofFn gf, by simp [k], ?_, fun h => (hf h).elim, ?_, ?_⟩
    · rw [hgfs]
      have hzw : ∀ (s1 s2 : List G) (h : s1.length = s2.length),
          (List.zipWith (· * ·) s1 s2).sum = ∑ i : Fin s2.length, s1[i.1]'(h.symm ▸ i.2) * s2[i] := by
        intro s1 s2 h
        induction s1 generalizing s2 with
        | nil =>
          cases s2 with
          | nil => simp
          | cons _ _ => simp at h
        | cons a as ih =>
          cases s2 with
          | nil => simp at h
          | cons b bs =>
            rw [List.zipWith_cons_cons, List.sum_cons, ih bs (by simpa using h)]
            change a * b + ∑ i : Fin bs.length, _ = ∑ i : Fin (bs.length + 1), _
            rw [Fin.sum_univ_succ]; rfl
      rw [hzw (List.ofFn gf) fs (by simp [k])]
      refine Finset.sum_congr rfl fun i _ => by simp [fFn]
    · intro _ i hi hfi
      simp only [List.getElem_ofFn]
      exact hgfm i hfi
    · intro _ i hi
      simp only [List.getElem_ofFn]
      by_cases hfi : fs[i] = 0
      · simp [hfi]
      · have hp := F.mul_mem (hgfm i hfi) (ord_spec F hfi).1
        have heq : (ord F f - dr i) + dr i = ord F f := sub_add_cancel (ord F f) (dr i)
        exact heq ▸ hp


private lemma vtilde_antitone (n : ℕ) {a b : ℤ} (h : a ≤ b) :
    vtildeSubgroup n b ≤ vtildeSubgroup n a := by
  intro p hp β α hne
  exact le_trans h (hp β α hne)

private lemma vtilde_one_mem (n : ℕ) : (1 : VtildeAmbient n) ∈ vtildeSubgroup n 0 := by
  intro β α hne
  by_cases hβ : β = 0
  · subst hβ
    rw [MvPolynomial.coeff_one, if_pos rfl] at hne
    by_cases hα : α = 0
    · subst hα; simp
    · rw [MvPowerSeries.coeff_one, if_neg hα] at hne
      exact (hne rfl).elim
  · rw [MvPolynomial.coeff_one, if_neg (Ne.symm hβ), map_zero] at hne
    exact (hne rfl).elim

private lemma vtilde_mul_mem (n : ℕ) {a b : ℤ} {p q : VtildeAmbient n}
    (hp : p ∈ vtildeSubgroup n a) (hq : q ∈ vtildeSubgroup n b) :
    p * q ∈ vtildeSubgroup n (a + b) := by
  intro β α hne
  rw [MvPolynomial.coeff_mul] at hne
  rw [map_sum] at hne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨⟨β1, β2⟩, hβmem, hterm⟩
  have hβeq : β1 + β2 = β := by simpa using hβmem
  rw [MvPowerSeries.coeff_mul] at hterm
  rcases Finset.exists_ne_zero_of_sum_ne_zero hterm with ⟨⟨α1, α2⟩, hαmem, hprod⟩
  have hαeq : α1 + α2 = α := by simpa using hαmem
  have h1 : MvPowerSeries.coeff α1 (MvPolynomial.coeff β1 p) ≠ 0 := left_ne_zero_of_mul hprod
  have h2 : MvPowerSeries.coeff α2 (MvPolynomial.coeff β2 q) ≠ 0 := right_ne_zero_of_mul hprod
  have hp1 := hp β1 α1 h1
  have hq2 := hq β2 α2 h2
  have hα0 : α 0 = α1 0 + α2 0 := by rw [← hαeq]; rfl
  have hβ0 : β 0 = β1 0 + β2 0 := by rw [← hβeq]; rfl
  omega

private lemma vtilde_exists_ord (n : ℕ) (p : VtildeAmbient n) (hp : p ≠ 0) :
    ∃ d : ℤ, p ∈ vtildeSubgroup n d ∧ p ∉ vtildeSubgroup n (d + 1) := by
  have hsupp_ne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  have hβ_exists : ∀ β ∈ p.support, ∃ k : ℕ,
      (∃ α : Fin (n + 1) →₀ ℕ, α 0 = k ∧ MvPowerSeries.coeff α (MvPolynomial.coeff β p) ≠ 0) ∧
      (∀ α : Fin (n + 1) →₀ ℕ, MvPowerSeries.coeff α (MvPolynomial.coeff β p) ≠ 0 → k ≤ α 0) := by
    intro β hβ
    have hc : MvPolynomial.coeff β p ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    have hne : ∃ k : ℕ, ∃ α : Fin (n + 1) →₀ ℕ,
        α 0 = k ∧ MvPowerSeries.coeff α (MvPolynomial.coeff β p) ≠ 0 := by
      have : ∃ α : Fin (n + 1) →₀ ℕ, MvPowerSeries.coeff α (MvPolynomial.coeff β p) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hc (MvPowerSeries.ext fun α => by simpa using hall α)
      rcases this with ⟨α, hα⟩
      exact ⟨α 0, α, rfl, hα⟩
    classical
    refine ⟨Nat.find hne, Nat.find_spec hne, fun α hα => Nat.find_min' hne ⟨α, rfl, hα⟩⟩
  classical
  let kOf : (Fin (n + 1) →₀ ℕ) → ℤ := fun β =>
    if hβ : β ∈ p.support then ((hβ_exists β hβ).choose : ℤ) - (β 0 : ℤ) else 0
  let vals : Finset ℤ := p.support.image kOf
  have hvals_ne : vals.Nonempty := hsupp_ne.image kOf
  let d : ℤ := vals.min' hvals_ne
  refine ⟨d, ?_, ?_⟩
  · intro β α hne
    have hβ : β ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hc
      rw [hc, map_zero] at hne
      exact hne rfl
    have hle_d : d ≤ kOf β := Finset.min'_le vals _ (Finset.mem_image_of_mem kOf hβ)
    have hle_k := (hβ_exists β hβ).choose_spec.2 α hne
    simp only [kOf, hβ, ↓reduceDIte] at hle_d
    omega
  · intro hmem
    have hd_mem : d ∈ vals := Finset.min'_mem vals hvals_ne
    rcases Finset.mem_image.mp hd_mem with ⟨β, hβ, hβd⟩
    rcases (hβ_exists β hβ).choose_spec.1 with ⟨α, hα0, hαne⟩
    have hbad := hmem β α hαne
    simp only [kOf, hβ, ↓reduceDIte] at hβd
    omega

private def vtildeFiltration (n : ℕ) : ZFiltration (VtildeAmbient n) where
  V := vtildeSubgroup n
  antitone := vtilde_antitone n
  one_mem := vtilde_one_mem n
  mul_mem := vtilde_mul_mem n
  exists_ord := vtilde_exists_ord n

private lemma coeff_C_X (i : Fin 2) (β α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (MvPolynomial.coeff β
      (MvPolynomial.C (MvPowerSeries.X i) : VtildeAmbient 1)) =
    if β = 0 ∧ α = Finsupp.single i 1 then 1 else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    simp only [MvPolynomial.coeff_C, ↓reduceIte, true_and]
    rw [MvPowerSeries.coeff_X]
  · simp [MvPolynomial.coeff_C, hβ, Ne.symm hβ]

private lemma coeff_C_X_add (β α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (MvPolynomial.coeff β
      (MvPolynomial.C (MvPowerSeries.X 1) + MvPolynomial.C (MvPowerSeries.X 0) : VtildeAmbient 1)) =
    (if β = 0 ∧ α = Finsupp.single 1 1 then 1 else 0) +
    (if β = 0 ∧ α = Finsupp.single 0 1 then 1 else 0) := by
  rw [MvPolynomial.coeff_add, map_add, coeff_C_X, coeff_C_X]

private lemma vtilde_mem_C_X_iff (i : Fin 2) (d : ℤ) :
    (MvPolynomial.C (MvPowerSeries.X i) : VtildeAmbient 1) ∈ vtildeSubgroup 1 d ↔
      d ≤ (if i = 0 then (1 : ℤ) else 0) := by
  constructor
  · intro h
    have h1 := h 0 (Finsupp.single i 1) (by rw [coeff_C_X]; simp)
    fin_cases i <;> simpa using h1
  · intro h β α hne
    rw [coeff_C_X] at hne
    by_cases hc : β = 0 ∧ α = Finsupp.single i 1
    · rcases hc with ⟨rfl, rfl⟩
      fin_cases i <;> simpa using h
    · simp [hc] at hne

private lemma ord_C_X (F1 : ZFiltration (VtildeAmbient 1))
    (hF1 : ∀ d, F1.V d = vtildeSubgroup 1 d) (i : Fin 2) :
    ord F1 (MvPolynomial.C (MvPowerSeries.X i)) = if i = 0 then 1 else 0 := by
  refine ord_eq_of_mem_not_mem F1 ?_ ?_
  · rw [hF1, vtilde_mem_C_X_iff]
  · rw [hF1, vtilde_mem_C_X_iff]; fin_cases i <;> omega

private lemma sharpness_part :
    ∃ (F1 : ZFiltration (VtildeAmbient 1)),
      (∀ d : ℤ, F1.V d = vtildeSubgroup 1 d) ∧
      let t : VtildeAmbient 1 := MvPolynomial.C (MvPowerSeries.X (0 : Fin 2))
      let x : VtildeAmbient 1 := MvPolynomial.C (MvPowerSeries.X (1 : Fin 2))
      t ∈ Ideal.ofList [x + t, x] ∧
      sigma F1 t ∉ Ideal.ofList ([x + t, x].map (sigma F1)) := by
  let F1 := vtildeFiltration 1
  refine ⟨F1, fun _ => rfl, ?_, ?_⟩
  · let t : VtildeAmbient 1 := MvPolynomial.C (MvPowerSeries.X (0 : Fin 2))
    let x : VtildeAmbient 1 := MvPolynomial.C (MvPowerSeries.X (1 : Fin 2))
    have h1 : x + t ∈ Ideal.ofList [x + t, x] := Ideal.subset_span (by simp)
    have h2 : x ∈ Ideal.ofList [x + t, x] := Ideal.subset_span (by simp)
    have heq : (x + t) - x = t := by ring
    have hsub := (Ideal.ofList [x + t, x]).sub_mem h1 h2
    change (x + t) - x ∈ Ideal.ofList [x + t, x] at hsub
    simpa only [heq] using hsub
  · let t : VtildeAmbient 1 := MvPolynomial.C (MvPowerSeries.X (0 : Fin 2))
    let x : VtildeAmbient 1 := MvPolynomial.C (MvPowerSeries.X (1 : Fin 2))
    have ht_ne : t ≠ 0 := by
      intro h
      have := congrArg (fun p => MvPowerSeries.coeff (Finsupp.single 0 1) (MvPolynomial.coeff 0 p)) h
      simp [t] at this
    have hx_ne : x ≠ 0 := by
      intro h
      have := congrArg (fun p => MvPowerSeries.coeff (Finsupp.single 1 1) (MvPolynomial.coeff 0 p)) h
      simp [x] at this
    have hxt_ne : x + t ≠ 0 := by
      intro h
      have := congrArg (fun p => MvPowerSeries.coeff (Finsupp.single 1 1) (MvPolynomial.coeff 0 p)) h
      have hne10 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro heq
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at this
      rw [show MvPowerSeries.coeff (Finsupp.single 1 1) (MvPolynomial.coeff 0 (x + t)) = 1 by
        rw [coeff_C_X_add]; simp [hne10]] at this
      exact one_ne_zero this
    have hord_t : ord F1 t = 1 := by simpa [t] using ord_C_X F1 (fun _ => rfl) 0
    have hord_x : ord F1 x = 0 := by simpa [x] using ord_C_X F1 (fun _ => rfl) 1
    have hord_xt : ord F1 (x + t) = 0 := by
      refine ord_eq_of_mem_not_mem F1 ?_ ?_
      · exact (F1.V 0).add_mem ((vtilde_mem_C_X_iff 1 0).mpr (by simp))
          ((vtilde_mem_C_X_iff 0 0).mpr (by simp))
      · intro hmem
        have h1 := hmem 0 (Finsupp.single 1 1) (by
          rw [coeff_C_X_add]
          have hne10 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
            intro heq
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simp at this
          simp [hne10])
        simp at h1
    have hsig_eq : sigma F1 (x + t) = sigma F1 x := by
      rw [sigma_eq_of F1 hxt_ne, sigma_eq_of F1 hx_ne]
      have h1 : DirectSum.of (GrPiece F1) (ord F1 (x + t)) (QuotientAddGroup.mk ⟨x + t, (ord_spec F1 hxt_ne).1⟩) =
          DirectSum.of (GrPiece F1) 0 (QuotientAddGroup.mk ⟨x + t, (vtilde_mem_C_X_iff 1 0).mpr (by simp) |>
            fun hx0 => (F1.V 0).add_mem hx0 ((vtilde_mem_C_X_iff 0 0).mpr (by simp))⟩) :=
        of_mk_cast F1 hord_xt _ _ rfl
      have h2 : DirectSum.of (GrPiece F1) (ord F1 x) (QuotientAddGroup.mk ⟨x, (ord_spec F1 hx_ne).1⟩) =
          DirectSum.of (GrPiece F1) 0 (QuotientAddGroup.mk ⟨x, (vtilde_mem_C_X_iff 1 0).mpr (by simp)⟩) :=
        of_mk_cast F1 hord_x _ _ rfl
      rw [h1, h2]
      apply congrArg (DirectSum.of (GrPiece F1) 0)
      rw [QuotientAddGroup.eq_iff_sub_mem]
      change (x + t) - x ∈ F1.V (0 + 1)
      have hsub : (x + t) - x = t := by ring
      rw [hsub]
      exact (vtilde_mem_C_X_iff 0 1).mpr (by simp)
    intro hmem
    -- Since `sigma (x + t) = sigma x`, `sigma t ∈ Ideal.span {sigma x}`.
    have hmem' : sigma F1 t ∈ Ideal.span {sigma F1 x} := by
      have heq_id : Ideal.ofList ([x + t, x].map (sigma F1)) = Ideal.span {sigma F1 x} := by
        simp only [List.map_cons, List.map_nil, Ideal.ofList_cons, Ideal.ofList_nil,
          sup_bot_eq, hsig_eq, sup_idem]
      exact heq_id ▸ hmem
    rw [Ideal.mem_span_singleton'] at hmem'
    rcases hmem' with ⟨c, hc⟩
    -- Project onto degree 1: `sigma t = proj 1 c * sigma x`.
    have hp1 : proj F1 1 (sigma F1 t) = proj F1 (1 - 0) c * sigma F1 x := by
      have hcx : sigma F1 x = DirectSum.of (GrPiece F1) 0
          (QuotientAddGroup.mk ⟨x, (vtilde_mem_C_X_iff 1 0).mpr (by simp)⟩) := by
        rw [sigma_eq_of F1 hx_ne]
        exact of_mk_cast F1 hord_x _ _ rfl
      rw [← hc, hcx, proj_mul_hom]
    have hst1 : proj F1 1 (sigma F1 t) = sigma F1 t := by
      have : sigma F1 t = DirectSum.of (GrPiece F1) 1
          (QuotientAddGroup.mk ⟨t, (vtilde_mem_C_X_iff 0 1).mpr (by simp)⟩) := by
        rw [sigma_eq_of F1 ht_ne]
        exact of_mk_cast F1 hord_t _ _ rfl
      rw [this, proj_of_same]
    rw [hst1] at hp1
    rcases QuotientAddGroup.mk_surjective (c (1 - 0)) with ⟨⟨q, hq⟩, hqmk⟩
    have hcx : sigma F1 x = DirectSum.of (GrPiece F1) 0
        (QuotientAddGroup.mk ⟨x, (vtilde_mem_C_X_iff 1 0).mpr (by simp)⟩) := by
      rw [sigma_eq_of F1 hx_ne]
      exact of_mk_cast F1 hord_x _ _ rfl
    have hst : sigma F1 t = DirectSum.of (GrPiece F1) 1
        (QuotientAddGroup.mk ⟨t, (vtilde_mem_C_X_iff 0 1).mpr (by simp)⟩) := by
      rw [sigma_eq_of F1 ht_ne]
      exact of_mk_cast F1 hord_t _ _ rfl
    rw [hst, hcx] at hp1
    simp only [proj, ← hqmk, of_mk_mul] at hp1
    have hp1' : DirectSum.of (GrPiece F1) 1
        (QuotientAddGroup.mk ⟨t, (vtilde_mem_C_X_iff 0 1).mpr (by simp)⟩ : GrPiece F1 1) =
        DirectSum.of (GrPiece F1) 1
          (QuotientAddGroup.mk ⟨q * x, by
            have := F1.mul_mem hq ((vtilde_mem_C_X_iff 1 0).mpr (by simp))
            simpa using this⟩ : GrPiece F1 1) :=
      hp1.trans (of_mk_cast F1 (by omega) _ _ rfl)
    have h1 := congrArg (fun z : GrRing F1 => z 1) hp1'
    rw [DirectSum.of_eq_same, DirectSum.of_eq_same, QuotientAddGroup.eq_iff_sub_mem] at h1
    change t - q * x ∈ vtildeSubgroup 1 2 at h1
    -- Evaluate at β = 0, α = single 0 1: coeff of t is 1, coeff of q * x is 0!
    have hcoeff_qx : MvPowerSeries.coeff (Finsupp.single 0 1) (MvPolynomial.coeff 0 (q * x)) = 0 := by
      rw [MvPolynomial.coeff_mul]
      rw [map_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp0 : p = (0, 0) := by simpa using hp
      by_cases h2 : p.2 = 0
      · have hp1 : p.1 = 0 := congrArg Prod.fst hp0
        rw [hp1, h2]
        have hx0 : MvPolynomial.coeff (0 : Fin 2 →₀ ℕ) x = MvPowerSeries.X 1 := by
          simp [x, MvPolynomial.coeff_C]
        rw [hx0]
        change MvPowerSeries.coeff (Finsupp.single 0 1)
          (MvPolynomial.coeff 0 q * MvPowerSeries.X 1) = 0
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun a ha => ?_
        have ha_ex : ∃ a1 b1 : ℕ, a1 + b1 = 1 ∧ (Finsupp.single (0 : Fin 2) a1, Finsupp.single (0 : Fin 2) b1) = a := by
          simpa using ha
        rcases ha_ex with ⟨a1, b1, _, rfl⟩
        rw [MvPowerSeries.coeff_X, if_neg]
        · simp
        · intro heq
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp at this
      · simp [x, MvPolynomial.coeff_C, Ne.symm h2]
    have hcoeff_sub : MvPowerSeries.coeff (Finsupp.single 0 1)
        (MvPolynomial.coeff 0 (t - q * x)) = 1 := by
      rw [MvPolynomial.coeff_sub, map_sub, hcoeff_qx, sub_zero]
      simp [t]
    have hbad := h1 0 (Finsupp.single 0 1) (by rw [hcoeff_sub]; exact one_ne_zero)
    simp at hbad

private lemma part1_full {G : Type*} [CommRing G] (F : ZFiltration G) (fs : List G)
    (hreg : RingTheory.Sequence.IsRegular (GrRing F) (fs.map (sigma F))) :
    (∀ f ∈ Ideal.ofList fs, sigma F f ∈ Ideal.ofList (fs.map (sigma F))) ∧
    Ideal.span (sigma F '' (Ideal.ofList fs : Set G)) = Ideal.ofList (fs.map (sigma F)) ∧
    (∀ f ∈ Ideal.ofList fs, ∃ gs : List G,
      gs.length = fs.length ∧
      f = (List.zipWith (· * ·) gs fs).sum ∧
      (f = 0 → ∀ i : Fin gs.length, gs[i] = 0) ∧
      (f ≠ 0 → ∀ i : Fin fs.length, ∀ h : i.1 < gs.length,
        gs[i.1]'h * fs[i] ∈ F.V (ord F f))) := by
  have hmem_sigma : ∀ f ∈ Ideal.ofList fs, sigma F f ∈ Ideal.ofList (fs.map (sigma F)) := by
    intro f hf_mem
    by_cases hf : f = 0
    · rw [hf, sigma_zero]; exact (Ideal.ofList _).zero_mem
    · rcases part1_standard_rep F fs hreg.toIsWeaklyRegular hf_mem with
        ⟨gs, hlen, hfsum, _, hgmem, hprod⟩
      let d := ord F f
      have hf_d : f ∈ F.V d := (ord_spec F hf).1
      have hterm_mem : ∀ i : Fin fs.length, gs[i.1]'(hlen.symm ▸ i.2) * fs[i] ∈ F.V d :=
        fun i => hprod hf i (hlen.symm ▸ i.2)
      have hzw : (List.zipWith (· * ·) gs fs).sum =
          ∑ i : Fin fs.length, gs[i.1]'(hlen.symm ▸ i.2) * fs[i] := by
        have aux : ∀ (s1 s2 : List G) (h : s1.length = s2.length),
            (List.zipWith (· * ·) s1 s2).sum =
              ∑ i : Fin s2.length, s1[i.1]'(h.symm ▸ i.2) * s2[i] := by
          intro s1 s2 h
          induction s1 generalizing s2 with
          | nil =>
            cases s2 with
            | nil => simp
            | cons _ _ => simp at h
          | cons a as ih =>
            cases s2 with
            | nil => simp at h
            | cons b bs =>
              rw [List.zipWith_cons_cons, List.sum_cons, ih bs (by simpa using h)]
              change a * b + ∑ i : Fin bs.length, _ = ∑ i : Fin (bs.length + 1), _
              rw [Fin.sum_univ_succ]; rfl
        exact aux gs fs hlen
      have hfsum' : f = ∑ i : Fin fs.length, gs[i.1]'(hlen.symm ▸ i.2) * fs[i] := hfsum.trans hzw
      have hsig_eq : sigma F f =
          ∑ i : Fin fs.length,
            DirectSum.of (GrPiece F) d
              (QuotientAddGroup.mk ⟨gs[i.1]'(hlen.symm ▸ i.2) * fs[i], hterm_mem i⟩ : GrPiece F d) := by
        rw [sigma_eq_of F hf]
        have h1 : DirectSum.of (GrPiece F) d (QuotientAddGroup.mk ⟨f, hf_d⟩ : GrPiece F d) =
            DirectSum.of (GrPiece F) d
              (QuotientAddGroup.mk ⟨∑ i : Fin fs.length, gs[i.1]'(hlen.symm ▸ i.2) * fs[i],
                (F.V d).sum_mem fun i _ => hterm_mem i⟩ : GrPiece F d) :=
          of_mk_cast F rfl _ _ hfsum'
        rw [h1, ← map_sum]
        congr 1
        exact mk_sum_sub F Finset.univ (fun i => ⟨gs[i.1]'(hlen.symm ▸ i.2) * fs[i], hterm_mem i⟩)
          (∑ i : Fin fs.length, gs[i.1]'(hlen.symm ▸ i.2) * fs[i])
          ((F.V d).sum_mem fun i _ => hterm_mem i) rfl
      rw [hsig_eq]
      refine (Ideal.ofList (fs.map (sigma F))).sum_mem fun i _ => ?_
      set gi := gs[i.1]'(hlen.symm ▸ i.2)
      set fi := fs[i]
      by_cases hfi : fi = 0
      · have hz : gi * fi ∈ F.V (d + 1) := by rw [hfi, mul_zero]; exact (F.V (d + 1)).zero_mem
        rw [of_mk_zero F (hterm_mem i) hz]
        exact (Ideal.ofList _).zero_mem
      · have hgi_mem : gi ∈ F.V (d - ord F fi) := hgmem hf i (hlen.symm ▸ i.2) hfi
        have hfac : DirectSum.of (GrPiece F) d
            (QuotientAddGroup.mk ⟨gi * fi, hterm_mem i⟩ : GrPiece F d) =
            DirectSum.of (GrPiece F) (d - ord F fi) (QuotientAddGroup.mk ⟨gi, hgi_mem⟩) *
            sigma F fi := by
          rw [sigma_eq_of F hfi, of_mk_mul]
          exact of_mk_cast F (sub_add_cancel d (ord F fi)).symm _ _ rfl
        rw [hfac]
        have hsfi : sigma F fi ∈ Ideal.ofList (fs.map (sigma F)) :=
          Ideal.subset_span (List.mem_map_of_mem (List.getElem_mem i.2))
        exact Ideal.mul_mem_left _ _ hsfi
  refine ⟨hmem_sigma, ?_, fun f hf => by
    rcases part1_standard_rep F fs hreg.toIsWeaklyRegular hf with ⟨gs, h1, h2, h3, _, h5⟩
    exact ⟨gs, h1, h2, h3, h5⟩⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact hmem_sigma f hf
  · rw [Ideal.span_le]
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Ideal.subset_span ⟨x, Ideal.subset_span hx, rfl⟩

end OMA1912Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_09786.main := by
  refine ⟨fun G _ F fs hreg => OMA1912Proof.part1_full F fs hreg, ?_, OMA1912Proof.sharpness_part⟩
  intro n
  refine ⟨OMA1912Proof.vtildeFiltration n, fun _ => rfl, ?_⟩
  intro S fs hreg
  exact (OMA1912Proof.part1_full (restrictFiltration (OMA1912Proof.vtildeFiltration n) S) fs hreg).2.1
