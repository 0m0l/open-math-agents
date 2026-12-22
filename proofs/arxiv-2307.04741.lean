import OMAStatements.S_arxiv_2307_04741
import Mathlib

-- Problem: arxiv-2307.04741
-- Credit: @apullin
-- The odd cycle idea is inspired by Mészáros, arXiv:2404.02308, sections 3–4.
-- The uniform counting argument instead switches bases and bounds its inverse fibers.

namespace OMA.HypertreeLemmas

open S_arxiv_2307_04741
open scoped BigOperators

noncomputable section

theorem gram_det_eq_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (B : Matrix ι κ ℤ) (e : ι ≃ κ) :
    (B * B.transpose).det = (B.submatrix id e).det ^ 2 := by
  have h : B.submatrix id e * (B.submatrix id e).transpose = B * B.transpose :=
    Matrix.submatrix_mul_equiv B B.transpose id e id
  rw [← h, Matrix.det_mul, Matrix.det_transpose, pow_two]

private theorem last_not_mem_edge {n : ℕ} (A : Edge n) :
    Fin.last n ∉ A.1.map Fin.castSuccEmb := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact i.castSucc_ne_last hi

-- The cone hypertree of Jung, arXiv:2612.16909v2, Example 2.1(a).
def coneTriangle {n : ℕ} (A : Edge n) : Triangle n :=
  ⟨insert (Fin.last n) (A.1.map Fin.castSuccEmb), by
    rw [Finset.card_insert_of_notMem (last_not_mem_edge A), Finset.card_map, A.2]⟩

private theorem coneTriangle_injective {n : ℕ} :
    Function.Injective (coneTriangle (n := n)) := by
  intro A C h
  apply Subtype.ext
  apply Finset.map_injective Fin.castSuccEmb
  have h' := congrArg (fun T : Triangle n => T.1.erase (Fin.last n)) h
  simpa only [coneTriangle, Finset.erase_insert (last_not_mem_edge A),
    Finset.erase_insert (last_not_mem_edge C)] using h'

def cone {n : ℕ} : Finset (Triangle n) := Finset.univ.image coneTriangle

def coneColumns (n : ℕ) : Edge n ≃ ↥(cone (n := n)) :=
  Equiv.ofBijective (fun A => ⟨coneTriangle A, Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => coneTriangle_injective (congrArg Subtype.val h), fun T => by
      obtain ⟨A, _, h⟩ := Finset.mem_image.mp T.2
      exact ⟨A, Subtype.ext h⟩⟩

theorem cone_boundary (n : ℕ) :
    (boundary (cone (n := n))).submatrix id (coneColumns n) = -(1 : Matrix (Edge n) (Edge n) ℤ) := by
  classical
  ext A C
  change (∑ v ∈ (coneTriangle C).1,
    if (coneTriangle C).1.erase v = A.1.map Fin.castSuccEmb then
      (-1 : ℤ) ^ ((coneTriangle C).1.filter (fun w => w ≤ v)).card else 0) =
    (-(1 : Matrix (Edge n) (Edge n) ℤ)) A C
  have hm : Fin.last n ∈ (coneTriangle C).1 := Finset.mem_insert_self _ _
  rw [Finset.sum_eq_single_of_mem (Fin.last n) hm]
  · have hfilter : (coneTriangle C).1.filter (fun w => w ≤ Fin.last n) = (coneTriangle C).1 :=
      Finset.filter_eq_self.mpr fun w _ => Fin.le_last w
    have hEq : (coneTriangle C).1.erase (Fin.last n) = A.1.map Fin.castSuccEmb ↔ A = C := by
      rw [show (coneTriangle C).1.erase (Fin.last n) = C.1.map Fin.castSuccEmb from
        Finset.erase_insert (last_not_mem_edge C)]
      exact ⟨fun h => Subtype.ext (Finset.map_injective _ h.symm), fun h => by rw [h]⟩
    rw [hfilter, (coneTriangle C).2]
    by_cases h : A = C
    · rw [if_pos (hEq.mpr h)]
      norm_num [Matrix.one_apply, h]
    · simp [Matrix.one_apply, if_neg (mt hEq.mp h), h]
  · intro v _ hv
    have hlast : Fin.last n ∈ (coneTriangle C).1.erase v := Finset.mem_erase.mpr ⟨Ne.symm hv, hm⟩
    rw [if_neg]
    intro h
    rw [h] at hlast
    exact last_not_mem_edge A hlast

theorem card_cokernel_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (h : A.det ≠ 0) : Nat.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  have hl : LinearMap.det A.mulVecLin = A.det := by
    change LinearMap.det (Matrix.toLin' A) = A.det
    rw [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin']
  have hi : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    exact h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hn, hx⟩)
  let e := LinearEquiv.ofInjective A.mulVecLin hi
  have hh := (Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) e.toAddEquiv).symm
  change Nat.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) = (LinearMap.det A.mulVecLin).natAbs at hh
  rwa [hl] at hh

theorem range_submatrix_cols {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℤ) (e : ι ≃ κ) :
    LinearMap.range (B.submatrix id e).mulVecLin = LinearMap.range B.mulVecLin := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v ∘ e.symm, (Matrix.submatrix_mulVec_equiv B v id e).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨v ∘ e, ?_⟩
    change (B.submatrix id e).mulVec (v ∘ e) = B.mulVec v
    rw [Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_def]

theorem subsingleton_primary_iff {G : Type*} [AddCommGroup G] [Finite G] (p : ℕ) [Fact p.Prime] :
    Subsingleton (AddCommGroup.primaryComponent G p) ↔ ¬ p ∣ Nat.card G := by
  classical
  letI := Fintype.ofFinite G
  constructor
  · intro h hp
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p (by simpa [Nat.card_eq_fintype_card] using hp)
    let g : AddCommGroup.primaryComponent G p :=
      ⟨x, AddCommGroup.mem_primaryComponent_iff_addOrderOf.mpr ⟨1, by simpa using hx⟩⟩
    have hz : g = 0 := Subsingleton.elim _ _
    have hx0 : x = 0 := congrArg Subtype.val hz
    have hprime : p.Prime := Fact.out
    exact hprime.ne_one (by simpa [hx0] using hx.symm)
  · intro hn
    suffices ∀ x : AddCommGroup.primaryComponent G p, x = 0 from
      ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent_iff_addOrderOf.mp x.property
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k =>
        exfalso
        apply hn
        have hdiv := addOrderOf_dvd_natCard x.val
        rw [hk, pow_succ] at hdiv
        exact dvd_trans (dvd_mul_left p (p ^ k)) hdiv
    apply Subtype.ext
    exact AddMonoid.addOrderOf_eq_one_iff.mp (by simpa [hk0] using hk)

theorem equiv_zmod_one_iff {G : Type*} [AddCommGroup G] :
    Nonempty (G ≃+ ZMod 1) ↔ Subsingleton G := by
  constructor
  · rintro ⟨e⟩
    exact e.injective.subsingleton
  · intro h
    exact ⟨{
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => by simp }⟩

theorem firstHomology_card {n : ℕ} {K : Finset (Triangle n)} (e : Edge n ≃ ↥K)
    (h : ((boundary K).submatrix id e).det ≠ 0) :
    Nat.card (FirstHomology K) = ((boundary K).submatrix id e).det.natAbs := by
  unfold FirstHomology
  rw [← range_submatrix_cols (boundary K) e]
  exact card_cokernel_of_det_ne_zero _ h

theorem primary_trivial_iff_det_map_ne_zero {n p : ℕ} [Fact p.Prime]
    {K : Finset (Triangle n)} (e : Edge n ≃ ↥K) (h : ((boundary K).submatrix id e).det ≠ 0) :
    Nonempty ((AddCommGroup.primaryComponent (FirstHomology K) p) ≃+ ZMod 1) ↔
      (((boundary K).submatrix id e).map (Int.castRingHom (ZMod p))).det ≠ 0 := by
  have hcard := firstHomology_card e h
  letI : Finite (FirstHomology K) := Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.mpr h)
  rw [equiv_zmod_one_iff, subsingleton_primary_iff, hcard]
  change (¬ p ∣ ((boundary K).submatrix id e).det.natAbs) ↔
    ((Int.castRingHom (ZMod p)).mapMatrix ((boundary K).submatrix id e)).det ≠ 0
  rw [← RingHom.map_det]
  change (¬ p ∣ ((boundary K).submatrix id e).det.natAbs) ↔
    (↑((boundary K).submatrix id e).det : ZMod p) ≠ 0
  let d := ((boundary K).submatrix id e).det
  change (¬ p ∣ d.natAbs) ↔ ¬ ((d : ZMod p) = 0)
  apply not_congr
  calc
    p ∣ d.natAbs ↔ (p : ℤ) ∣ d := by rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    _ ↔ (d : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).symm

def hypertrees (n : ℕ) : Finset (Finset (Triangle n)) := by
  classical
  exact Finset.univ.filter fun K => K.card = Fintype.card (Edge n) ∧
    (boundary K * (boundary K).transpose).det ≠ 0

def classHypertrees (n p : ℕ) (G : Type) [AddCommGroup G] : Finset (Finset (Triangle n)) := by
  classical
  exact (hypertrees n).filter fun K =>
    Nonempty ((AddCommGroup.primaryComponent (FirstHomology K) p) ≃+ G)

theorem uniform_classProbability_eq_card_ratio (n p : ℕ) (G : Type) [AddCommGroup G] :
    classProbability true n p G = (classHypertrees n p G).card / ((hypertrees n).card : ℝ) := by
  classical
  have hw : ∀ K : Finset (Triangle n), weight true K = if K ∈ hypertrees n then 1 else 0 := by
    intro K
    simp [hypertrees, weight]
  have hden : (∑ K : Finset (Triangle n), weight true K) = ((hypertrees n).card : ℝ) := by
    calc
      _ = ∑ K ∈ hypertrees n, weight true K :=
        (Finset.sum_subset (Finset.subset_univ _) (fun K _ hK => by simp [hw, hK])).symm
      _ = ∑ _K ∈ hypertrees n, (1 : ℝ) := Finset.sum_congr rfl (fun K hK => by simp [hw, hK])
      _ = _ := by simp
  let f : Finset (Triangle n) → ℝ := fun K =>
    if Nonempty ((AddCommGroup.primaryComponent (FirstHomology K) p) ≃+ G) then weight true K else 0
  have hf : ∀ K, f K = if K ∈ classHypertrees n p G then 1 else 0 := by
    intro K
    by_cases h : Nonempty ((AddCommGroup.primaryComponent (FirstHomology K) p) ≃+ G) <;>
      simp [f, hw, classHypertrees, h]
  have hnum : (∑ K, f K) = ((classHypertrees n p G).card : ℝ) := by
    calc
      _ = ∑ K ∈ classHypertrees n p G, f K :=
        (Finset.sum_subset (Finset.subset_univ _) (fun K _ hK => by simp [hf, hK])).symm
      _ = ∑ _K ∈ classHypertrees n p G, (1 : ℝ) :=
        Finset.sum_congr rfl (fun K hK => by simp [hf, hK])
      _ = _ := by simp
  change (∑ K, f K) / (∑ K : Finset (Triangle n), weight true K) = _
  rw [hnum, hden]

def cohenLenstraFactor (p : ℕ) : ℝ := ∏' j : ℕ, (1 - 1 / (p : ℝ) ^ (j + 1))

theorem cohenLenstraFactor_pos {p : ℕ} (hp : 1 < p) : 0 < cohenLenstraFactor p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ 1 / (p : ℝ))
    (one_div_lt_one_div_of_lt zero_lt_one hp' |>.trans_eq (one_div_one : (1 : ℝ) / 1 = 1))
  have hs : Summable (fun j : ℕ => -(1 / (p : ℝ) ^ (j + 1))) := by
    apply (hg.mul_left (1 / (p : ℝ))).neg.congr
    intro j
    simp only [← one_div_pow, pow_succ]
    ring
  unfold cohenLenstraFactor
  rw [← Real.rexp_tsum_eq_tprod]
  · exact Real.exp_pos _
  · intro j
    apply sub_pos.mpr
    have hj : 1 < (p : ℝ) ^ (j + 1) := one_lt_pow₀ hp' (by omega)
    exact (div_lt_iff₀ (by positivity : 0 < (p : ℝ) ^ (j + 1))).mpr (by simpa using hj)
  · simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs

end

end OMA.HypertreeLemmas
namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

abbrev F₂ := ZMod 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def entry {α : Type*} [LinearOrder α] (e t : Finset α) : ℤ :=
  ∑ v ∈ t, if t.erase v = e then (-1 : ℤ) ^ (t.filter (fun w => w ≤ v)).card else 0

theorem entry_eq_zero {α : Type*} [LinearOrder α] {e t : Finset α}
    (h : ¬ e ⊆ t) : entry e t = 0 := by
  unfold entry
  apply Finset.sum_eq_zero
  intro v _
  rw [if_neg]
  intro he
  exact h (he ▸ Finset.erase_subset _ _)

theorem entry_map {α β : Type*} [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    (e t : Finset α) : entry (e.map f.toEmbedding) (t.map f.toEmbedding) = entry e t := by
  unfold entry
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro v hv
  have he : (t.map f.toEmbedding).erase (f v) = (t.erase v).map f.toEmbedding := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨h, y, hy, rfl⟩
      exact ⟨y, ⟨fun he => h (congrArg f he), hy⟩, rfl⟩
    · rintro ⟨y, ⟨h, hy⟩, rfl⟩
      exact ⟨fun he => h (f.injective he), y, hy, rfl⟩
  have hf : (t.map f.toEmbedding).filter (fun w => w ≤ f v) =
      (t.filter (fun w => w ≤ v)).map f.toEmbedding := by
    rw [Finset.filter_map]
    congr 1
    apply Finset.filter_congr
    intro x hx
    exact f.le_iff_le
  change (if (t.map f.toEmbedding).erase (f v) = e.map f.toEmbedding then
    (-1 : ℤ) ^ ((t.map f.toEmbedding).filter (fun w => w ≤ f v)).card else 0) = _
  rw [he, hf, Finset.card_map]
  simp only [Finset.map_inj]

theorem entry_cast {α : Type*} [LinearOrder α] {e t : Finset α}
    (he : e.card = 2) (ht : t.card = 3) :
    (entry e t : F₂) = if e ⊆ t then 1 else 0 := by
  split_ifs with hs
  · have hc : (t \ e).card = 1 := by rw [Finset.card_sdiff_of_subset hs, he, ht]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    have hvt : v ∈ t := Finset.mem_sdiff.mp (hv.symm ▸ Finset.mem_singleton_self v) |>.1
    have hev : t.erase v = e := by
      ext x
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxt⟩
        by_contra hn
        apply hx
        simpa [hv] using Finset.mem_sdiff.mpr ⟨hxt, hn⟩
      · intro hx
        exact ⟨fun h => (Finset.mem_sdiff.mp
          (hv.symm ▸ Finset.mem_singleton_self v)).2 (h ▸ hx), hs hx⟩
    unfold entry
    rw [Finset.sum_eq_single_of_mem v hvt]
    · rw [if_pos hev, Int.cast_pow]
      have hne : ((-1 : ℤ) : F₂) = 1 := by decide
      rw [hne, one_pow]
    · intro w hw hne
      apply if_neg
      intro h
      have hmem : v ∈ t.erase w := Finset.mem_erase.mpr ⟨Ne.symm hne, hvt⟩
      have hv' : v ∈ t \ e := hv.symm ▸ Finset.mem_singleton_self v
      exact (Finset.mem_sdiff.mp hv').2 (h ▸ hmem)
  · simp [entry_eq_zero hs]

def edgeFull {n : ℕ} (e : Edge n) : Finset (Fin (n + 1)) := e.1.map Fin.castSuccEmb

def col {n : ℕ} (t : Triangle n) (e : Edge n) : F₂ := (entry (edgeFull e) t.1 : ℤ)

theorem col_apply {n : ℕ} (t : Triangle n) (e : Edge n) :
    col t e = if edgeFull e ⊆ t.1 then 1 else 0 :=
  entry_cast (by simpa [edgeFull] using e.2) t.2

theorem col_cone {n : ℕ} (a b : Edge n) :
    col (coneTriangle a) b = if b = a then 1 else 0 := by
  have h := congrFun (congrFun (cone_boundary n) b) a
  change entry (edgeFull b) (coneTriangle a).1 = (-1 : Matrix (Edge n) (Edge n) ℤ) b a at h
  change ((entry (edgeFull b) (coneTriangle a).1 : ℤ) : F₂) = _
  rw [h]
  by_cases hab : b = a <;> simp [Matrix.one_apply, hab, show (-(1 : F₂)) = 1 by decide]

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

theorem indie_square_iff {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq ι] (M : Matrix ι κ F) (e : ι ≃ κ) :
    LinearIndependent F M.col ↔ (M.submatrix id e).det ≠ 0 := by
  rw [← linearIndependent_equiv e]
  change LinearIndependent F (M.submatrix id e).col ↔ _
  rw [← Matrix.mulVec_injective_iff, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem mem_trivial_iff {n : ℕ} {T : Finset (Triangle n)} :
    T ∈ classHypertrees n 2 (ZMod 1) ↔
      T.card = Fintype.card (Edge n) ∧ LinearIndepOn F₂ col (T : Set (Triangle n)) := by
  classical
  simp only [classHypertrees, hypertrees, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hcard, hd⟩, hcl⟩
    refine ⟨hcard, ?_⟩
    let e : Edge n ≃ ↥T := Fintype.equivOfCardEq (by simpa using hcard.symm)
    have hint : ((boundary T).submatrix id e).det ≠ 0 := by
      rw [gram_det_eq_sq _ e] at hd
      exact fun h => hd (by simp [h])
    apply (indie_square_iff ((boundary T).map (Int.castRingHom F₂)) e).mpr
    exact (primary_trivial_iff_det_map_ne_zero e hint).mp hcl
  · rintro ⟨hcard, hi⟩
    let e : Edge n ≃ ↥T := Fintype.equivOfCardEq (by simpa using hcard.symm)
    have hm := (indie_square_iff ((boundary T).map (Int.castRingHom F₂)) e).mp hi
    have hm' := hm
    change ((Int.castRingHom F₂).mapMatrix ((boundary T).submatrix id e)).det ≠ 0 at hm
    rw [← RingHom.map_det] at hm
    have h : ((boundary T).submatrix id e).det ≠ 0 := fun hn => hm (by simp [hn])
    exact ⟨⟨hcard, by rw [gram_det_eq_sq _ e]; exact pow_ne_zero _ h⟩,
      (primary_trivial_iff_det_map_ne_zero e h).mpr hm'⟩

theorem range_finset_eq_image {α β : Type*} (v : α → β) (T : Finset α) :
    Set.range (fun t : ↥T => v t) = v '' (T : Set α) := by
  ext x
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem span_eq_top_of_card {F : Type*} [Field F] {ι α : Type*} [Fintype ι]
    {v : α → ι → F} {T : Finset α} (hi : LinearIndepOn F v (T : Set α))
    (hc : T.card = Fintype.card ι) : Submodule.span F (v '' (T : Set α)) = ⊤ := by
  change LinearIndependent F (fun t : ↥T => v t) at hi
  have h := hi.span_eq_top_of_card_eq_finrank'
    (show Fintype.card ↥T = Module.finrank F (ι → F) by
      simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using hc)
  rwa [range_finset_eq_image] at h

theorem card_eq_of_span_top {F : Type*} [Field F] {ι α : Type*} [Fintype ι]
    {v : α → ι → F} {T : Finset α} (hi : LinearIndepOn F v (T : Set α))
    (hs : Submodule.span F (v '' (T : Set α)) = ⊤) : T.card = Fintype.card ι := by
  let b := Module.Basis.mk (v := fun t : ↥T => v t) hi (by
    rw [range_finset_eq_image, hs])
  simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using
    (Module.finrank_eq_card_basis b).symm

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

abbrev Good {ι : Type*} [DecidableEq ι] (E : Finset ι) := {e : ι // e ∉ E}

def restrictGood {F ι : Type*} [Semiring F] [DecidableEq ι] (E : Finset ι) :
    (ι → F) →ₗ[F] (Good E → F) where
  toFun x e := x e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictGood_surjective {F ι : Type*} [Semiring F] [DecidableEq ι] (E : Finset ι) :
    Function.Surjective (restrictGood (F := F) E) := by
  intro y
  exact ⟨fun i => if hi : i ∉ E then y ⟨i, hi⟩ else 0,
    funext fun j => by simp [restrictGood, j.2]⟩

theorem good_indep {F ι α : Type*} [Field F] [DecidableEq ι] {E : Finset ι}
    {v : α → ι → F} {U : Finset α}
    (hU : LinearIndepOn F v (U : Set α))
    (hzero : ∀ a ∈ U, ∀ i ∈ E, v a i = 0) :
    LinearIndepOn F ((restrictGood E) ∘ v) (U : Set α) := by
  rw [linearIndepOn_iff'] at hU ⊢
  intro s g hs hz a ha
  apply hU s g hs _ a ha
  ext i
  by_cases hi : i ∈ E
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact Finset.sum_eq_zero fun x hx => by rw [hzero x (hs hx) i hi, mul_zero]
  · have h := congrFun hz ⟨i, hi⟩
    simpa [Finset.sum_apply, restrictGood] using h

theorem extend_projected {F ι α : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {E : Finset ι} {v : α → ι → F} {T U : Finset α}
    (hUT : U ⊆ T) (hT : LinearIndepOn F v (T : Set α))
    (hcard : T.card = Fintype.card ι) (hzero : ∀ a ∈ U, ∀ i ∈ E, v a i = 0) :
    ∃ V : Finset α, U ⊆ V ∧ V ⊆ T ∧
      LinearIndepOn F ((restrictGood E) ∘ v) (V : Set α) ∧
      V.card = Fintype.card (Good E) := by
  classical
  let r := restrictGood (F := F) E
  let w := r ∘ v
  have hU : LinearIndepOn F w (U : Set α) := good_indep (hT.mono (by exact hUT)) hzero
  have hUT' : (U : Set α) ⊆ T := hUT
  let S := hU.extend hUT'
  have hST : S ⊆ T := hU.extend_subset hUT'
  let V := ((T.finite_toSet).subset hST).toFinset
  have hV : (V : Set α) = S := Set.Finite.coe_toFinset _
  have hVS : Submodule.span F (w '' S) = ⊤ := by
    rw [hU.span_image_extend_eq_span_image hUT']
    change Submodule.span F ((⇑r ∘ v) '' (T : Set α)) = ⊤
    rw [Set.image_comp, Submodule.span_image,
      span_eq_top_of_card hT hcard, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (restrictGood_surjective E)
  have hi : LinearIndepOn F w (V : Set α) := by
    rw [hV]
    exact hU.linearIndepOn_extend hUT'
  exact ⟨V, fun a ha => by change a ∈ (V : Set α); rw [hV]; exact hU.subset_extend hUT' ha,
    fun a ha => hST (by change a ∈ (V : Set α) at ha; rwa [hV] at ha), hi,
    card_eq_of_span_top hi (by rw [hV]; exact hVS)⟩

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

abbrev Pattern (n h : ℕ) := {P : Finset (Fin n) // P.card = h * 5}

def pos {n h : ℕ} (P : Pattern n h) (q : Fin h × Fin 5) : Fin n :=
  P.1.orderEmbOfFin P.2 (finProdFinEquiv q)

theorem pos_inj {n h : ℕ} (P : Pattern n h) : Function.Injective (pos P) :=
  (P.1.orderEmbOfFin P.2).injective.comp finProdFinEquiv.injective

theorem pos_mem {n h : ℕ} (P : Pattern n h) (q : Fin h × Fin 5) : pos P q ∈ P.1 :=
  (P.1.orderIsoOfFin P.2 (finProdFinEquiv q)).property

theorem pos_surj {n h : ℕ} (P : Pattern n h) {x : Fin n} (hx : x ∈ P.1) :
    ∃ q, pos P q = x := by
  refine ⟨finProdFinEquiv.symm ((P.1.orderIsoOfFin P.2).symm ⟨x, hx⟩), ?_⟩
  change ((P.1.orderIsoOfFin P.2) (finProdFinEquiv (finProdFinEquiv.symm _))).val = x
  rw [Equiv.apply_symm_apply, OrderIso.apply_symm_apply]

def block {n h : ℕ} (P : Pattern n h) (i : Fin h) : Fin 5 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun j => pos P (i, j)) (by
    intro a b hab
    apply (P.1.orderEmbOfFin P.2).strictMono
    change (b.val + 5 * i.val > a.val + 5 * i.val)
    exact Nat.add_lt_add_right hab _)

def fullBlock {n h : ℕ} (P : Pattern n h) (i : Fin h) : Fin 5 ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun j => (pos P (i, j)).castSucc) (by
    intro a b hab
    exact (block P i).strictMono hab)

def localEdge (j : Fin 5) : Finset (Fin 5) := {j, j + 1}
def localFace (j : Fin 5) : Finset (Fin 5) := {j, j + 1, j + 2}

theorem localEdge_card : ∀ j, (localEdge j).card = 2 := by decide
theorem localFace_card : ∀ j, (localFace j).card = 3 := by decide
theorem localEdge_inj : ∀ i j, localEdge i = localEdge j → i = j := by decide
theorem localFace_inj : ∀ i j, localFace i = localFace j → i = j := by decide

def badEdge {n h : ℕ} (P : Pattern n h) (q : Fin h × Fin 5) : Edge n :=
  ⟨(localEdge q.2).map (block P q.1).toEmbedding,
    (Finset.card_map _).trans (localEdge_card q.2)⟩

def forcedFace {n h : ℕ} (P : Pattern n h) (q : Fin h × Fin 5) : Triangle n :=
  ⟨(localFace q.2).map (fullBlock P q.1).toEmbedding,
    (Finset.card_map _).trans (localFace_card q.2)⟩

theorem lift_inj {α : Type*} {h : ℕ} (f : Fin h × Fin 5 → α)
    (hf : Function.Injective f) (L : Fin 5 → Finset (Fin 5))
    (hL : Function.Injective L) (hm : ∀ j, j ∈ L j) :
    Function.Injective (fun q : Fin h × Fin 5 =>
      (L q.2).map (⟨fun j => f (q.1,j), fun _ _ h => congrArg Prod.snd (hf h)⟩ :
        Fin 5 ↪ α)) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ he
  change (L j).map (⟨fun x => f (i,x), fun _ _ h => congrArg Prod.snd (hf h)⟩ : Fin 5 ↪ α) =
    (L b).map (⟨fun x => f (a,x), fun _ _ h => congrArg Prod.snd (hf h)⟩ : Fin 5 ↪ α) at he
  have hmem : f (i,j) ∈ (L b).map
      (⟨fun x => f (a,x), fun _ _ h => congrArg Prod.snd (hf h)⟩ : Fin 5 ↪ α) :=
    he ▸ Finset.mem_map.mpr ⟨j, hm j, rfl⟩
  obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hmem
  have hia : a = i := congrArg Prod.fst (hf hz)
  subst a
  exact Prod.ext rfl (hL (Finset.map_injective _ he))

theorem badEdge_inj {n h : ℕ} (P : Pattern n h) : Function.Injective (badEdge P) := by
  intro a b he
  exact lift_inj (pos P) (pos_inj P) localEdge localEdge_inj
    (fun j => Finset.mem_insert_self ..) (congrArg Subtype.val he)

theorem forcedFace_inj {n h : ℕ} (P : Pattern n h) : Function.Injective (forcedFace P) := by
  intro a b he
  exact lift_inj (fun q => (pos P q).castSucc)
    (Fin.castSucc_injective _ |>.comp (pos_inj P)) localFace localFace_inj
    (fun j => Finset.mem_insert_self ..) (congrArg Subtype.val he)

def badEdges {n h : ℕ} (P : Pattern n h) : Finset (Edge n) := Finset.univ.image (badEdge P)
def forcedFaces {n h : ℕ} (P : Pattern n h) : Finset (Triangle n) :=
  Finset.univ.image (forcedFace P)

theorem badEdges_card {n h : ℕ} (P : Pattern n h) : (badEdges P).card = h * 5 := by
  simp [badEdges, Finset.card_image_of_injective, badEdge_inj]

theorem forcedFaces_card {n h : ℕ} (P : Pattern n h) : (forcedFaces P).card = h * 5 := by
  simp [forcedFaces, Finset.card_image_of_injective, forcedFace_inj]

theorem edgeFull_badEdge {n h : ℕ} (P : Pattern n h) (q : Fin h × Fin 5) :
    edgeFull (badEdge P q) = (localEdge q.2).map (fullBlock P q.1).toEmbedding := by
  unfold edgeFull badEdge
  rw [Finset.map_map]
  rfl

theorem badEdges_endpoints {n h : ℕ} (P : Pattern n h) (x : Fin n) :
    (∃ e ∈ badEdges P, x ∈ e.1) ↔ x ∈ P.1 := by
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact pos_mem P _
  · intro hx
    obtain ⟨q, rfl⟩ := pos_surj P hx
    exact ⟨badEdge P q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩,
      Finset.mem_map.mpr ⟨q.2, Finset.mem_insert_self .., rfl⟩⟩

def localMatrix : Matrix (Fin 5) (Fin 5) ℤ := fun i j => entry (localEdge i) (localFace j)

theorem localMatrix_det : localMatrix.det = 2 := by decide +kernel

theorem localMatrix_parity : ∀ j : Fin 5, (∑ i : Fin 5, (localMatrix i j : F₂)) = 0 := by
  decide +kernel

theorem forced_entry {n h : ℕ} (P : Pattern n h) (i j : Fin h × Fin 5) :
    entry (edgeFull (badEdge P i)) (forcedFace P j).1 =
      if i.1 = j.1 then localMatrix i.2 j.2 else 0 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  rw [edgeFull_badEdge]
  change entry ((localEdge b).map (fullBlock P a).toEmbedding)
    ((localFace d).map (fullBlock P c).toEmbedding) = if a = c then _ else 0
  split_ifs with he
  · subst c
    exact entry_map _ _ _
  · apply entry_eq_zero
    intro h
    have hm := h (Finset.mem_map.mpr ⟨b, Finset.mem_insert_self .., rfl⟩)
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hm
    have hz' : (pos P (c,z)).castSucc = (pos P (a,b)).castSucc := hz
    exact he (congrArg Prod.fst (pos_inj P (Fin.castSucc_injective _ hz'))).symm

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

def covers {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (u : Finset α) :
    Finset {s : Finset α // s.card = d} :=
  Finset.univ.filter (fun s => u ⊆ s.1)

theorem covers_card_le {α : Type*} [Fintype α] [DecidableEq α] (u : Finset α) :
    (covers (u.card + 1) u).card ≤ Fintype.card α := by
  calc
    _ ≤ ((Finset.univ : Finset α).powersetCard 1).card := by
      apply Finset.card_le_card_of_injOn (fun t => t.1 \ u)
      · intro t ht
        have hu := (Finset.mem_filter.mp ht).2
        change t.1 \ u ∈ Finset.univ.powersetCard 1
        rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset hu, t.2]
        simp
      · intro t ht s hs h
        have htu := (Finset.mem_filter.mp ht).2
        have hsu := (Finset.mem_filter.mp hs).2
        change t.1 \ u = s.1 \ u at h
        exact Subtype.ext (by
          rw [← Finset.sdiff_union_of_subset htu, ← Finset.sdiff_union_of_subset hsu, h])
    _ = _ := by simp

def badFaces {n h : ℕ} (P : Pattern n h) : Finset (Triangle n) :=
  (badEdges P).biUnion (fun e => covers 3 (edgeFull e))

theorem mem_badFaces {n h : ℕ} {P : Pattern n h} {t : Triangle n} :
    t ∈ badFaces P ↔ ∃ e ∈ badEdges P, edgeFull e ⊆ t.1 := by
  simp [badFaces, covers]

theorem badFaces_card_le {n h : ℕ} (P : Pattern n h) :
    (badFaces P).card ≤ (h * 5) * (n + 1) := by
  calc
    _ ≤ ∑ e ∈ badEdges P, (covers 3 (edgeFull e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ badEdges P, (n + 1) := by
      apply Finset.sum_le_sum
      intro e he
      have hh : (edgeFull e).card = 2 := by simpa [edgeFull] using e.2
      have h := covers_card_le (edgeFull e)
      rw [hh] at h
      simpa using h
    _ = _ := by simp [badEdges_card, mul_comm]

def slots {n h : ℕ} (P : Pattern n h) : Finset (Triangle n) :=
  (P.1.biUnion (fun x => covers 2 {x})).image coneTriangle

theorem slots_card_le {n h : ℕ} (P : Pattern n h) : (slots P).card ≤ (h * 5) * (n + 1) := by
  calc
    _ ≤ (P.1.biUnion (fun x => covers 2 {x})).card := Finset.card_image_le
    _ ≤ ∑ x ∈ P.1, (covers 2 {x}).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ P.1, (n + 1) := by
      apply Finset.sum_le_sum
      intro x hx
      have h := covers_card_le ({x} : Finset (Fin n))
      rw [Finset.card_singleton] at h
      exact h.trans (by simp)
    _ = _ := by simp [P.2, mul_comm]

def choices {n h : ℕ} (P : Pattern n h) (t : Triangle n) : Finset (Triangle n) :=
  (Finset.univ.filter fun e : Edge n => e ∉ badEdges P ∧ edgeFull e ⊆ t.1).image coneTriangle

theorem mem_choices {n h : ℕ} {P : Pattern n h} {t s : Triangle n} :
    s ∈ choices P t ↔ ∃ e : Edge n, e ∉ badEdges P ∧ edgeFull e ⊆ t.1 ∧ coneTriangle e = s := by
  simp [choices, and_assoc]

theorem coneTriangle_inj {n : ℕ} : Function.Injective (coneTriangle (n := n)) := by
  intro a b h
  by_contra hab
  have hh := congrArg (fun t => col t a) h
  simp [col_cone, hab] at hh

theorem different_edges_cover {α : Type*} [DecidableEq α] {a b t : Finset α}
    (ha : a.card = 2) (hb : b.card = 2) (ht : t.card = 3) (hne : a ≠ b)
    (hat : a ⊆ t) (hbt : b ⊆ t) :
    a ∪ b = t ∧ (a ∩ b).Nonempty := by
  have hsub : a ∪ b ⊆ t := Finset.union_subset hat hbt
  have hna : a ⊂ a ∪ b := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left, fun he => hne ?_⟩
    exact (Finset.eq_of_subset_of_card_le (he ▸ Finset.subset_union_right) (by omega)).symm
  have hle := Finset.card_lt_card hna
  have hge := Finset.card_le_card hsub
  refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), ?_⟩
  by_contra! hz
  have hd : Disjoint a b := Finset.disjoint_iff_inter_eq_empty.mpr hz
  rw [Finset.card_union_of_disjoint hd] at hge
  omega

theorem choices_subset_slots {n h : ℕ} {P : Pattern n h} {t : Triangle n} (ht : t ∈ badFaces P) :
    choices P t ⊆ slots P := by
  intro s hs
  obtain ⟨a, ha, hat, rfl⟩ := mem_choices.mp hs
  obtain ⟨b, hb, hbt⟩ := mem_badFaces.mp ht
  have hne : edgeFull a ≠ edgeFull b := fun he =>
    ha ((Subtype.ext (Finset.map_injective _ he) : a = b).symm ▸ hb)
  obtain ⟨y, hy⟩ := (different_edges_cover (by simpa [edgeFull] using a.2)
    (by simpa [edgeFull] using b.2) t.2 hne hat hbt).2
  obtain ⟨x, hxa, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).1
  obtain ⟨z, hzb, hz⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).2
  have hxb : x ∈ b.1 := (Fin.castSucc_injective _ hz : z = x) ▸ hzb
  have hp := (badEdges_endpoints P x).mp ⟨b, hb, hxb⟩
  exact Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨x, hp, by simp [covers, hxa]⟩, rfl⟩

theorem choices_clean {n h : ℕ} {P : Pattern n h} {t s : Triangle n} (hs : s ∈ choices P t) :
    s ∉ badFaces P := by
  obtain ⟨a, ha, _, rfl⟩ := mem_choices.mp hs
  intro hb
  obtain ⟨b, hb, hba⟩ := mem_badFaces.mp hb
  have hcol : col (coneTriangle a) b = 1 := by rw [col_apply, if_pos hba]
  by_cases he : b = a
  · exact ha (he ▸ hb)
  · simp [col_cone, he] at hcol

def predecessors {n h : ℕ} (P : Pattern n h) (s : Triangle n) : Finset (Triangle n) :=
  (badFaces P).filter fun t => s ∈ choices P t

theorem predecessors_card_le {n h : ℕ} (P : Pattern n h) (s : Triangle n) :
    (predecessors P s).card ≤ h * 5 := by
  classical
  rw [← badEdges_card P]
  by_cases hne : (predecessors P s).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨a, ha, _, rfl⟩ := mem_choices.mp (Finset.mem_filter.mp ht₀).2
    have hx (t : ↥(predecessors P (coneTriangle a))) :
        ∃ b ∈ badEdges P, edgeFull b ⊆ t.val.1 :=
      mem_badFaces.mp (Finset.mem_filter.mp t.2).1
    choose f hf hft using hx
    have hta (t : ↥(predecessors P (coneTriangle a))) : edgeFull a ⊆ t.val.1 := by
      obtain ⟨b, _, hb, he⟩ := mem_choices.mp (Finset.mem_filter.mp t.2).2
      rwa [coneTriangle_inj he] at hb
    have hu (t : ↥(predecessors P (coneTriangle a))) : edgeFull a ∪ edgeFull (f t) = t.val.1 := by
      apply (different_edges_cover (by simpa [edgeFull] using a.2)
        (by simpa [edgeFull] using (f t).2) t.val.2 ?_ (hta t) (hft t)).1
      intro he
      exact ha ((Subtype.ext (Finset.map_injective _ he) : a = f t).symm ▸ hf t)
    have hh : Function.Injective (fun t : ↥(predecessors P (coneTriangle a)) =>
        (⟨f t, hf t⟩ : ↥(badEdges P))) := by
      intro t u he
      have he' : f t = f u := congrArg Subtype.val he
      apply Subtype.ext
      apply Subtype.ext
      rw [← hu t, ← hu u, he']
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hh
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem clean_entry_zero {n h : ℕ} {P : Pattern n h} {t : Triangle n} (ht : t ∉ badFaces P)
    {e : Edge n} (he : e ∈ badEdges P) : entry (edgeFull e) t.1 = 0 :=
  entry_eq_zero fun h => ht (mem_badFaces.mpr ⟨e, he, h⟩)

theorem forced_mem_badFaces {n h : ℕ} (P : Pattern n h) :
    forcedFaces P ⊆ badFaces P := by
  intro t ht
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht
  apply mem_badFaces.mpr
  refine ⟨badEdge P q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩
  rw [edgeFull_badEdge]
  exact Finset.map_subset_map.mpr (by simp [localEdge, localFace])

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open scoped BigOperators

noncomputable section

theorem primary_of_projection {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] {h q : ℕ} (f : A →+ B) (hf : Function.Surjective f)
    (hB : Nat.card B = 2 ^ h) (h2 : ∀ b : B, 2 • b = 0)
    (hA : Nat.card A = 2 ^ h * q) (hq : ¬ 2 ∣ q) :
    Nonempty (AddCommGroup.primaryComponent A 2 ≃+ B) := by
  let g := f.comp (AddCommGroup.primaryComponent A 2).subtype
  have hindex : f.ker.index = Nat.card B := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hf, AddSubgroup.card_top]
  have hk := f.ker.card_mul_index
  rw [hindex, hB, hA, mul_comm (2 ^ h) q] at hk
  have hker := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ h) hk
  have hcop : (2 : ℕ).Coprime q := Nat.prime_two.coprime_iff_not_dvd.mpr hq
  have hginj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    let z : f.ker := ⟨x.val, hx⟩
    obtain ⟨r, hr⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    have hz : (2 ^ r) • z = 0 := Subtype.ext hr
    have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hz) (addOrderOf_dvd_natCard z)
    rw [hker, (hcop.pow_left r).gcd_eq_one] at hd
    have hz0 : z = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
    have hx0 : x.val = 0 := congrArg (fun z : f.ker => z.val) hz0
    exact Subtype.ext hx0
  have hgsurj : Function.Surjective g := by
    intro b
    obtain ⟨a, ha⟩ := hf b
    have hmem : q • a ∈ AddCommGroup.primaryComponent A 2 := by
      apply AddCommGroup.mem_primaryComponent.mpr
      refine ⟨h, ?_⟩
      rw [smul_smul, ← hA]
      exact card_nsmul_eq_zero'
    refine ⟨⟨q • a, hmem⟩, ?_⟩
    change f (q • a) = b
    rw [map_nsmul, ha]
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hq)
    rw [hr, add_nsmul, one_nsmul, mul_comm 2 r, mul_nsmul, h2, zero_add]
  exact ⟨AddEquiv.ofBijective g ⟨hginj, hgsurj⟩⟩

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

variable {n h : ℕ}

structure CleanBasis (P : Pattern n h) (C : Finset (Triangle n)) : Prop where
  clean : ∀ t ∈ C, t ∉ badFaces P
  indep : LinearIndepOn F₂ ((restrictGood (badEdges P)) ∘ col) (C : Set (Triangle n))
  card : C.card = Fintype.card (Good (badEdges P))

def output (P : Pattern n h) (C : Finset (Triangle n)) := forcedFaces P ∪ C

theorem CleanBasis.disjoint {P : Pattern n h} {C : Finset (Triangle n)}
    (H : CleanBasis P C) : Disjoint (forcedFaces P) C :=
  Finset.disjoint_left.mpr fun t ht hc => H.clean t hc (forced_mem_badFaces P ht)

theorem CleanBasis.output_sdiff {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    output P C \ forcedFaces P = C := by
  ext t
  have hh : ¬(t ∈ forcedFaces P ∧ t ∈ C) := fun ht => (Finset.disjoint_left.mp H.disjoint) ht.1 ht.2
  simp only [output, Finset.mem_sdiff, Finset.mem_union]
  tauto

def imageEquiv {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (h : Function.Injective f) : α ≃ ↥(Finset.univ.image f) :=
  Equiv.ofBijective (fun a => ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ he => h (congrArg Subtype.val he), fun b => by
      obtain ⟨a, _, he⟩ := Finset.mem_image.mp b.2
      exact ⟨a, Subtype.ext he⟩⟩

def rows (P : Pattern n h) : (Fin 5 × Fin h) ⊕ Good (badEdges P) ≃ Edge n :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans (imageEquiv _ (badEdge_inj P))) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun e => e ∈ badEdges P))

def goodColumns {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    Good (badEdges P) ≃ ↥C := Fintype.equivOfCardEq (by simpa using H.card.symm)

def columns {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    (Fin 5 × Fin h) ⊕ Good (badEdges P) ≃ ↥(output P C) :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans (imageEquiv _ (forcedFace_inj P)))
    (goodColumns H)).trans (Equiv.Finset.union _ _ H.disjoint)

def goodBlock {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    Matrix (Good (badEdges P)) (Good (badEdges P)) ℤ :=
  fun a b => entry (edgeFull a.val) (goodColumns H b).val.1

theorem goodBlock_odd {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    ¬ 2 ∣ (goodBlock H).det.natAbs := by
  let M : Matrix (Good (badEdges P)) ↥C ℤ := fun a b => entry (edgeFull a.val) b.val.1
  have hm := (indie_square_iff (M.map (Int.castRingHom F₂)) (goodColumns H)).mp H.indep
  change ((Int.castRingHom F₂).mapMatrix (goodBlock H)).det ≠ 0 at hm
  rw [← RingHom.map_det] at hm
  intro hd
  apply hm
  change ((goodBlock H).det : F₂) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
  exact Int.dvd_natAbs.mp (by exact_mod_cast hd)

theorem output_det {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    ((boundary (output P C)).submatrix id ((rows P).symm.trans (columns H))).det =
      (2 : ℤ) ^ h * (goodBlock H).det := by
  let B := boundary (output P C)
  let r := rows P
  let c := columns H
  let D := goodBlock H
  let E : Matrix (Good (badEdges P)) (Fin 5 × Fin h) ℤ :=
    fun a b => entry (edgeFull a.val) (forcedFace P (b.2,b.1)).1
  have hh : B.submatrix r c = Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : Fin h => localMatrix)) 0 E D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change entry (edgeFull (badEdge P (i.2,i.1))) (forcedFace P (j.2,j.1)).1 =
          Matrix.blockDiagonal (fun _ : Fin h => localMatrix) i j
        rw [forced_entry, Matrix.blockDiagonal_apply]
      | inr j =>
        change entry (edgeFull (badEdge P (i.2,i.1))) (goodColumns H j).val.1 = 0
        exact clean_entry_zero (H.clean _ (goodColumns H j).2)
          (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    | inr i => cases j <;> rfl
  have hsub : B.submatrix r c = (B.submatrix id (r.symm.trans c)).submatrix r r := by
    ext i j
    simp [Matrix.submatrix]
  rw [← Matrix.det_submatrix_equiv_self r, ← hsub, hh, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_blockDiagonal]
  simp [localMatrix_det, D]

theorem output_card_cok {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    output P C ∈ hypertrees n ∧
      Nat.card (FirstHomology (output P C)) = 2 ^ h * (goodBlock H).det.natAbs := by
  let e := (rows P).symm.trans (columns H)
  have hdet := output_det H
  have hne : ((boundary (output P C)).submatrix id e).det ≠ 0 := by
    change _ ≠ 0
    rw [hdet]
    apply mul_ne_zero (by positivity)
    intro hz
    exact goodBlock_odd H (by simp [hz])
  have hc := firstHomology_card e hne
  rw [hdet, Int.natAbs_mul, Int.natAbs_pow] at hc
  refine ⟨?_, by simpa using hc⟩
  simp only [hypertrees, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by simpa using (Fintype.card_congr e).symm, ?_⟩
  rw [gram_det_eq_sq _ e]
  exact pow_ne_zero _ hne

def parity {n h : ℕ} (P : Pattern n h) : (Edge n → ℤ) →+ (Fin h → F₂) where
  toFun x i := ∑ j : Fin 5, (x (badEdge P (i,j)) : F₂)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]

theorem parity_column {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C)
    (t : ↥(output P C)) : parity P ((boundary (output P C)).col t) = 0 := by
  ext i
  change (∑ j : Fin 5, (entry (edgeFull (badEdge P (i,j))) t.val.1 : F₂)) = 0
  rcases Finset.mem_union.mp t.2 with hf | hc
  · obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hf
    have ht : t.val = forcedFace P q := hq.symm
    by_cases he : i = q.1
    · simp only [ht, forced_entry, he, Prod.fst, Prod.snd, if_true]
      exact localMatrix_parity q.2
    · simp [ht, forced_entry, he]
  · apply Finset.sum_eq_zero
    intro j _
    rw [clean_entry_zero (H.clean _ hc) (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩), Int.cast_zero]

theorem parity_surj (P : Pattern n h) : Function.Surjective (parity P) := by
  classical
  intro y
  let f : Fin h × Fin 5 → ℤ := fun q => if q.2 = 0 then (y q.1).val else 0
  let x := Function.extend (badEdge P) f 0
  have hx (q : Fin h × Fin 5) : x (badEdge P q) = f q :=
    (badEdge_inj P).extend_apply _ _ _
  refine ⟨x, ?_⟩
  ext i
  change (∑ j : Fin 5, (x (badEdge P (i,j)) : F₂)) = y i
  rw [Finset.sum_eq_single (0 : Fin 5)]
  · simp [hx, f, ZMod.natCast_zmod_val]
  · intro j _ hj
    simp [hx, f, hj]
  · simp

def parityQuot {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    FirstHomology (output P C) →+ (Fin h → F₂) :=
  ((LinearMap.range (boundary (output P C)).mulVecLin).liftQ (parity P).toIntLinearMap
    (by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨t,rfl⟩
      exact LinearMap.mem_ker.mpr (parity_column H t))).toAddMonoidHom

theorem parityQuot_surj {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    Function.Surjective (parityQuot H) := by
  intro y
  obtain ⟨x, hx⟩ := parity_surj P y
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  simpa only [parityQuot, LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply,
    AddMonoidHom.coe_toIntLinearMap] using hx

theorem output_primary {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    Nonempty (AddCommGroup.primaryComponent (FirstHomology (output P C)) 2 ≃+ (Fin h → F₂)) := by
  have hcard := (output_card_cok H).2
  have hodd := goodBlock_odd H
  letI : Finite (FirstHomology (output P C)) := Nat.finite_of_card_ne_zero (hcard ▸
    mul_ne_zero (by positivity) (fun hz => hodd (by simp [hz])))
  apply primary_of_projection (parityQuot H) (parityQuot_surj H) _ _ hcard hodd
  · simp [Nat.card_eq_fintype_card, Fintype.card_fun]
  · intro b
    ext i
    change (2 : ℕ) • b i = 0
    rw [nsmul_eq_mul]
    simp [show (2 : F₂) = 0 by decide]

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

variable {n h : ℕ}

def columnSpan (K : Finset (Triangle n)) : Submodule F₂ (Edge n → F₂) :=
  Submodule.span F₂ (col '' (K : Set (Triangle n)))

def detected (K : Finset (Triangle n)) : Set (Edge n) :=
  {a | Pi.single a 1 ∉ columnSpan K}

def cycleSum (P : Pattern n h) (i : Fin h) : (Edge n → F₂) →ₗ[F₂] F₂ :=
  ∑ j : Fin 5, LinearMap.proj (badEdge P (i,j))

theorem cycleSum_column {P : Pattern n h} {C : Finset (Triangle n)}
    (H : CleanBasis P C) (i : Fin h) {t : Triangle n} (ht : t ∈ output P C) :
    cycleSum P i (col t) = 0 := by
  rw [cycleSum, LinearMap.sum_apply]
  exact congrFun (parity_column H ⟨t, ht⟩) i

theorem cycleSum_single (P : Pattern n h) (i : Fin h) (j : Fin 5) :
    cycleSum P i (Pi.single (badEdge P (i,j)) 1) = 1 := by
  rw [cycleSum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro b hb hne
    apply Pi.single_eq_of_ne
    intro he
    exact hne (congrArg Prod.snd ((badEdge_inj P) he))
  · simp

theorem output_detected {P : Pattern n h} {C : Finset (Triangle n)} (H : CleanBasis P C) :
    detected (output P C) = (badEdges P : Set (Edge n)) := by
  classical
  ext a
  change (Pi.single a 1 ∉ columnSpan (output P C)) ↔ a ∈ badEdges P
  constructor
  · intro hd
    by_contra ha
    apply hd
    let r := restrictGood (F := F₂) (badEdges P)
    let u : Edge n → F₂ := Pi.single a 1
    have hmem : r u ∈ Submodule.map r (columnSpan C) := by
      rw [columnSpan, Submodule.map_span, ← Set.image_comp,
        span_eq_top_of_card H.indep H.card]
      trivial
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp hmem
    have hv0 (e : Edge n) (he : e ∈ badEdges P) : v e = 0 := by
      have hle : columnSpan C ≤ LinearMap.ker (LinearMap.proj e) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨t, ht, rfl⟩
        apply LinearMap.mem_ker.mpr
        change (entry (edgeFull e) t.1 : F₂) = 0
        rw [clean_entry_zero (H.clean _ ht) he, Int.cast_zero]
      exact LinearMap.mem_ker.mp (hle hv)
    have heq : v = u := by
      ext e
      by_cases hmm : e ∈ badEdges P
      · have hn : e ≠ a := fun h => ha (h ▸ hmm)
        rw [hv0 e hmm]
        exact (show u e = 0 by simp [u, Pi.single_eq_of_ne hn]).symm
      · exact congrFun he ⟨e, hmm⟩
    have hle : columnSpan C ≤ columnSpan (output P C) :=
      Submodule.span_mono (Set.image_mono (by exact Finset.subset_union_right))
    change u ∈ columnSpan (output P C)
    rw [← heq]
    exact hle hv
  · intro ha hm
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp ha
    have hle : columnSpan (output P C) ≤ (cycleSum P i).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, ht, rfl⟩
      exact LinearMap.mem_ker.mpr (cycleSum_column H i ht)
    have hz := LinearMap.mem_ker.mp (hle hm)
    rw [cycleSum_single] at hz
    exact one_ne_zero hz

theorem output_recover {P Q : Pattern n h} {C D : Finset (Triangle n)}
    (HC : CleanBasis P C) (HD : CleanBasis Q D) (he : output P C = output Q D) :
    P = Q ∧ C = D := by
  have hm : (badEdges P : Set (Edge n)) = badEdges Q := by
    rw [← output_detected HC, ← output_detected HD, he]
  have hbad : badEdges P = badEdges Q := Finset.coe_injective hm
  have hpq : P = Q := by
    apply Subtype.ext
    ext x
    rw [← badEdges_endpoints P, ← badEdges_endpoints Q, hbad]
  subst Q
  exact ⟨rfl, by rw [← HC.output_sdiff, ← HD.output_sdiff, he]⟩

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

variable {n h : ℕ}

abbrev SlotCode (P : Pattern n h) (C : Finset (Triangle n)) :=
  (s : ↥(C ∩ slots P)) → Option ↥(predecessors P s.val)

abbrev Codes (P : Pattern n h) (C : Finset (Triangle n)) :=
  SlotCode P C × ↥((badFaces P).powersetCard (h*5))

def codeSlots {P : Pattern n h} {C : Finset (Triangle n)} (o : SlotCode P C) :
    Finset (Triangle n) :=
  ((Finset.univ : Finset ↥(C ∩ slots P)).filter fun s => (o s).isSome).image Subtype.val

def codeOld {P : Pattern n h} {C : Finset (Triangle n)} (o : SlotCode P C) :
    Finset (Triangle n) :=
  (Finset.univ : Finset ↥(C ∩ slots P)).biUnion fun s => ((o s).map Subtype.val).toFinset

def restore (P : Pattern n h) (C : Finset (Triangle n)) (d : Codes P C) : Finset (Triangle n) :=
  ((C \ codeSlots d.1) ∪ codeOld d.1) ∪ d.2.val

theorem codes_card_le {P : Pattern n h} {C : Finset (Triangle n)}
    (hc : (C ∩ slots P).card ≤ 24 * (h*5)) :
    Fintype.card (Codes P C) ≤ (h*5 + 1) ^ (24*(h*5)) * ((h*5)*(n+1)) ^ (h*5) := by
  classical
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, Finset.card_powersetCard]
  apply Nat.mul_le_mul
  · calc
      _ ≤ ∏ _s : ↥(C ∩ slots P), (h*5 + 1) := by
        apply Finset.prod_le_prod'
        intro s hs
        simp only [Fintype.card_option, Fintype.card_coe]
        exact Nat.add_le_add_right (predecessors_card_le P s.val) 1
      _ ≤ _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        exact Nat.pow_le_pow_right (by positivity) hc
  · exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (badFaces_card_le P) _)

theorem encode_switch {P : Pattern n h} {T V W C : Finset (Triangle n)}
    (hVT : V ⊆ T) (hWV : W ⊆ V)
    (hf : Triangle n → Triangle n) (hfi : Set.InjOn hf (V : Set (Triangle n)))
    (hkeep : ∀ a ∉ W, hf a = a) (hrep : ∀ a ∈ W, a ∈ badFaces P ∧ hf a ∈ choices P a)
    (hC : C = V.image hf) (hd : T \ V ∈ (badFaces P).powersetCard (h*5)) :
    ∃ d : Codes P C, T = restore P C d := by
  classical
  let o (s : ↥(C ∩ slots P)) : Option ↥(predecessors P s.val) :=
    if hs : ∃ a ∈ W, hf a = s.val then
      some ⟨Classical.choose hs, Finset.mem_filter.mpr
        ⟨(hrep _ (Classical.choose_spec hs).1).1,
          Eq.mp (congrArg (fun z => z ∈ choices P (Classical.choose hs))
            (Classical.choose_spec hs).2) (hrep _ (Classical.choose_spec hs).1).2⟩⟩
    else none
  have hs_eq : codeSlots o = W.image hf := by
    ext t
    constructor
    · intro ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      have hs' := (Finset.mem_filter.mp hs).2
      by_cases H : ∃ a ∈ W, hf a = s.val
      · exact Finset.mem_image.mpr H
      · simp only [o, dif_neg H, Option.isSome_none, Bool.false_eq_true] at hs'
    · intro ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      have hmem : hf a ∈ C ∩ slots P := Finset.mem_inter.mpr
        ⟨hC.symm ▸ Finset.mem_image.mpr ⟨a, hWV ha, rfl⟩,
          choices_subset_slots (hrep a ha).1 (hrep a ha).2⟩
      let s : ↥(C ∩ slots P) := ⟨hf a, hmem⟩
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have H : ∃ b ∈ W, hf b = s.val := ⟨a, ha, rfl⟩
      simp only [o, dif_pos H, Option.isSome_some]
  have ho_eq : codeOld o = W := by
    ext t
    constructor
    · intro ht
      obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp ht
      by_cases H : ∃ a ∈ W, hf a = s.val
      · have ht' : t = Classical.choose H := by simpa only [o, dif_pos H, Option.map_some, Option.toFinset_some, Finset.mem_singleton] using hs
        exact ht'.symm ▸ (Classical.choose_spec H).1
      · simp only [o, dif_neg H, Option.map_none, Option.toFinset_none, Finset.notMem_empty] at hs
    · intro ht
      have hmem : hf t ∈ C ∩ slots P := Finset.mem_inter.mpr
        ⟨hC.symm ▸ Finset.mem_image.mpr ⟨t, hWV ht, rfl⟩,
          choices_subset_slots (hrep t ht).1 (hrep t ht).2⟩
      let s : ↥(C ∩ slots P) := ⟨hf t, hmem⟩
      have H : ∃ a ∈ W, hf a = s.val := ⟨t, ht, rfl⟩
      have ht' : Classical.choose H = t :=
        hfi (hWV (Classical.choose_spec H).1) (hWV ht) (Classical.choose_spec H).2
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by simp only [o, dif_pos H, Option.map_some, Option.toFinset_some, Finset.mem_singleton, ht']⟩
  have hdif : C \ W.image hf = V \ W := by
    ext a
    simp only [hC, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hn⟩
      have hbw : b ∉ W := fun hw => hn ⟨b, hw, rfl⟩
      simpa [hkeep b hbw] using And.intro hb hbw
    · rintro ⟨ha, haw⟩
      refine ⟨⟨a, ha, hkeep a haw⟩, ?_⟩
      rintro ⟨b, hb, he⟩
      exact haw ((hfi (hWV hb) ha (he.trans (hkeep a haw).symm)) ▸ hb)
  refine ⟨⟨o, ⟨T \ V, hd⟩⟩, ?_⟩
  change T = ((C \ codeSlots o) ∪ codeOld o) ∪ (T \ V)
  rw [hs_eq, ho_eq, hdif, Finset.sdiff_union_of_subset hWV, Finset.union_comm V,
    Finset.sdiff_union_of_subset hVT]

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

def fullCol {n : ℕ} (t : Triangle n) (x y : Fin (n + 1)) : F₂ :=
  if x ≠ y ∧ x ∈ t.1 ∧ y ∈ t.1 then 1 else 0

theorem fullCol_symm {n : ℕ} (t : Triangle n) (x y : Fin (n + 1)) :
    fullCol t x y = fullCol t y x := by
  simp [fullCol, ne_comm, and_left_comm, and_comm]

theorem fullCol_sum {n : ℕ} (t : Triangle n) (x : Fin (n + 1)) :
    ∑ y, fullCol t x y = 0 := by
  classical
  by_cases hx : x ∈ t.1
  · calc
      _ = ∑ y, if y ∈ t.1.erase x then (1 : F₂) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        simp [fullCol, hx, Finset.mem_erase, ne_comm]
      _ = ∑ y ∈ t.1.erase x, (1 : F₂) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = 0 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hx, t.2]
        decide
  · simp [fullCol, hx]

def pairEdge {n : ℕ} (x y : Fin n) (h : x ≠ y) : Edge n :=
  ⟨{x, y}, Finset.card_pair h⟩

theorem fullCol_pair {n : ℕ} (t : Triangle n) (x y : Fin n) (h : x ≠ y) :
    fullCol t x.castSucc y.castSucc = col t (pairEdge x y h) := by
  rw [col_apply]
  simp [fullCol, edgeFull, pairEdge, h, Finset.insert_subset_iff]

theorem indep_full_iff {n : ℕ} (T : Finset (Triangle n)) :
    LinearIndepOn F₂ fullCol (T : Set (Triangle n)) ↔
      LinearIndepOn F₂ col (T : Set (Triangle n)) := by
  rw [linearIndepOn_iff', linearIndepOn_iff']
  constructor
  · intro hi s g hs hz
    apply hi s g hs
    have hcast (x y : Fin n) : (∑ t ∈ s, g t • fullCol t) x.castSucc y.castSucc = 0 := by
      by_cases h : x = y
      · subst y
        simp [Finset.sum_apply, fullCol]
      · simpa only [Finset.sum_apply, Pi.smul_apply, fullCol_pair _ _ _ h, Pi.zero_apply] using
          congrFun hz (pairEdge x y h)
    have hlast (x : Fin n) : (∑ t ∈ s, g t • fullCol t) x.castSucc (Fin.last n) = 0 := by
      have hsum : ∑ y, (∑ t ∈ s, g t • fullCol t) x.castSucc y = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, fullCol_sum]
      rwa [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun y _ => hcast x y),
        Finset.sum_const_zero, zero_add] at hsum
    ext x y
    refine Fin.lastCases ?_ (fun a => ?_) x
    · refine Fin.lastCases ?_ (fun b => ?_) y
      · simp [Finset.sum_apply, fullCol]
      · simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
          fullCol_symm _ (Fin.last n) b.castSucc] using hlast b
    · exact Fin.lastCases (hlast a) (hcast a) y
  · intro hi s g hs hz
    apply hi s g hs
    ext e
    obtain ⟨x, y, h, he⟩ := Finset.card_eq_two.mp e.2
    have he' : e = pairEdge x y h := Subtype.ext he
    rw [he']
    simpa only [Finset.sum_apply, Pi.smul_apply, fullCol_pair _ _ _ h, Pi.zero_apply] using
      congrFun (congrFun hz x.castSucc) y.castSucc

def permTriangle {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Triangle n) :=
  σ.finsetCongr.subtypeEquiv fun _ => by simp [Equiv.finsetCongr_apply]

theorem permTriangle_val {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (t : Triangle n) :
    (permTriangle σ t).1 = t.1.map σ.toEmbedding := rfl

def reindexFull {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (Fin (n + 1) → Fin (n + 1) → F₂) →ₗ[F₂] (Fin (n + 1) → Fin (n + 1) → F₂) where
  toFun f x y := f (σ.symm x) (σ.symm y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reindexFull_injective {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (reindexFull σ) := by
  intro f g h
  ext x y
  have he := congrFun (congrFun h (σ x)) (σ y)
  simpa [reindexFull] using he

theorem fullCol_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (t : Triangle n) :
    fullCol (permTriangle σ t) = reindexFull σ (fullCol t) := by
  ext x y
  simp [fullCol, permTriangle_val, reindexFull, Finset.mem_map_equiv]

theorem mem_trivial_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) {T : Finset (Triangle n)}
    (h : T ∈ classHypertrees n 2 (ZMod 1)) :
    T.map (permTriangle σ).toEmbedding ∈ classHypertrees n 2 (ZMod 1) := by
  obtain ⟨hc, hi⟩ := mem_trivial_iff.mp h
  refine mem_trivial_iff.mpr ⟨by simpa using hc, (indep_full_iff _).mp ?_⟩
  have hfull := (indep_full_iff T).mpr hi
  have hm := hfull.map_injOn (reindexFull σ) (reindexFull_injective σ).injOn
  have hp : LinearIndepOn F₂ (fullCol ∘ permTriangle σ) (T : Set (Triangle n)) :=
    hm.congr fun t _ => (fullCol_perm σ t).symm
  simpa only [Finset.coe_map, Equiv.toEmbedding_apply] using
    hp.image_of_comp (permTriangle σ) fullCol

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

abbrev Trivial (n : ℕ) := classHypertrees n 2 (ZMod 1)

def through {n : ℕ} (t : Triangle n) : Finset (Finset (Triangle n)) :=
  (Trivial n).filter (fun T => t ∈ T)

theorem through_mono_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (t : Triangle n) :
    (through t).card ≤ (through (permTriangle σ t)).card := by
  apply Finset.card_le_card_of_injOn (permTriangle σ).finsetCongr
  · intro T hT
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨mem_trivial_perm σ h₁, Finset.mem_map.mpr ⟨t, h₂, rfl⟩⟩
  · exact (permTriangle σ).finsetCongr.injective.injOn

theorem through_eq {n : ℕ} (t u : Triangle n) : (through t).card = (through u).card := by
  have H (x y : Triangle n) : (through x).card ≤ (through y).card := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq x.1 y.1 (x.2.trans y.2.symm)
    have he : permTriangle σ x = y := Subtype.ext hσ
    simpa only [he] using through_mono_perm σ x
  exact le_antisymm (H t u) (H u t)

theorem through_card_mul {n : ℕ} (t : Triangle n) :
    (through t).card * (n + 1) = (Trivial n).card * 3 := by
  classical
  have hcount : (∑ T ∈ Trivial n, T.card) = ∑ u : Triangle n, (through u).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, through, Finset.filter_mem_eq_inter] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun
        (T : Finset (Triangle n)) u => u ∈ T) (s := Trivial n) (t := Finset.univ))
  have hcount' : (Trivial n).card * n.choose 2 = ((n + 1).choose 3) * (through t).card := by
    calc
      _ = ∑ T ∈ Trivial n, T.card := by
        rw [Finset.sum_congr rfl (fun T hT => (mem_trivial_iff.mp hT).1)]
        simp [Edge, Fintype.card_finset_len]
      _ = _ := by
        rw [hcount, Finset.sum_congr rfl (fun u _ => through_eq u t)]
        simp [Triangle, Fintype.card_finset_len]
  have hn : 2 ≤ n := by
    have hh := Finset.card_le_univ t.1
    simp only [t.2, Fintype.card_fin] at hh
    omega
  have hp : 0 < n.choose 2 := Nat.choose_pos hn
  apply Nat.eq_of_mul_eq_mul_right hp
  have hb := Nat.add_one_mul_choose_eq n 2
  calc
    _ = (through t).card * (((n + 1).choose 3) * 3) := by rw [mul_assoc, hb]
    _ = (((n + 1).choose 3) * (through t).card) * 3 := by ac_rfl
    _ = _ := by rw [← hcount']; ac_rfl

def smallInput {n : ℕ} (S : Finset (Triangle n)) (r : ℕ) : Finset (Finset (Triangle n)) :=
  (Trivial n).filter (fun T => (T ∩ S).card ≤ r)

theorem two_mul_smallInput {n m : ℕ} (S : Finset (Triangle n)) (hm : 0 < m)
    (hS : S.card ≤ 2 * m * (n + 1)) :
    (Trivial n).card ≤ 2 * (smallInput S (12 * m)).card := by
  classical
  let B := (Trivial n) \ smallInput S (12 * m)
  have hB : B ⊆ Trivial n := Finset.sdiff_subset
  have hsum : (∑ T ∈ B, (T ∩ S).card) = ∑ t ∈ S, (B.filter fun T => t ∈ T).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_mem_eq_inter, Finset.inter_comm] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun
        (T : Finset (Triangle n)) t => t ∈ T) (s := B) (t := S))
  have hcalc : (2 * B.card) * (6 * m * (n + 1)) ≤ (Trivial n).card * (6 * m * (n + 1)) := calc
    _ = (B.card * (12 * m)) * (n + 1) := by ring
    _ ≤ (∑ T ∈ B, (T ∩ S).card) * (n + 1) := by
      apply Nat.mul_le_mul_right
      have hrewrite : B.card * (12 * m) = ∑ _T ∈ B, 12 * m := by simp
      rw [hrewrite]
      apply Finset.sum_le_sum
      intro T hT
      have h' := Finset.mem_sdiff.mp hT
      have hh : ¬ (T ∩ S).card ≤ 12 * m := fun hc => h'.2 (Finset.mem_filter.mpr ⟨h'.1, hc⟩)
      omega
    _ ≤ S.card * ((Trivial n).card * 3) := by
      rw [hsum, Finset.sum_mul]
      calc
        _ ≤ ∑ t ∈ S, (through t).card * (n + 1) := by
          apply Finset.sum_le_sum
          intro t _
          exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset_filter _ hB))
        _ = _ := by
          rw [Finset.sum_congr rfl (fun t _ => through_card_mul t)]
          simp
    _ ≤ (Trivial n).card * (6 * m * (n + 1)) := by
      calc
        _ ≤ (2 * m * (n + 1)) * ((Trivial n).card * 3) := Nat.mul_le_mul_right _ hS
        _ = _ := by ring
  have hle := Nat.le_of_mul_le_mul_right hcalc (by positivity : 0 < 6 * m * (n + 1))
  change 2 * ((Trivial n) \ smallInput S (12 * m)).card ≤ (Trivial n).card at hle
  have hsub : smallInput S (12 * m) ⊆ Trivial n := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hsub] at hle
  have hc := Finset.card_le_card hsub
  omega

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open scoped BigOperators

noncomputable section

variable {F V α : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [DecidableEq α]

theorem replace_columns (v : α → V) (R : α → Finset α) (U W : Finset α)
    (hWU : W ⊆ U) (hU : LinearIndepOn F v (U : Set α))
    (hW : ∀ a ∈ W, v a ∈ Submodule.span F (v '' (R a : Set α))) :
    ∃ f : α → α, LinearIndepOn F (v ∘ f) (U : Set α) ∧
      (∀ a ∈ W, f a ∈ R a) ∧ ∀ a ∉ W, f a = a := by
  induction W using Finset.induction_on with
  | empty =>
    exact ⟨id, hU, by simp, by simp⟩
  | @insert a W ha ih =>
    have hs : W ⊆ U := fun x hx => hWU (Finset.mem_insert_of_mem hx)
    have haU : a ∈ (U : Set α) := hWU (Finset.mem_insert_self _ _)
    obtain ⟨f, hf, hfW, hfI⟩ := ih hs (fun x hx => hW x (Finset.mem_insert_of_mem hx))
    let S : Set α := (U : Set α) \ {a}
    have haS : a ∉ S := by simp [S]
    have hS : insert a S = (U : Set α) := by
      change insert a ((U : Set α) \ {a}) = _
      rw [Set.insert_diff_singleton, Set.insert_eq_of_mem haU]
    have hout : v a ∉ Submodule.span F ((v ∘ f) '' S) := by
      have hf' : LinearIndepOn F (v ∘ f) (insert a S) := hS ▸ hf
      have ht := hf'.notMem_span_of_insert haS
      simpa only [Function.comp_apply, hfI a ha] using ht
    obtain ⟨b, hbR, hb⟩ : ∃ b ∈ R a, v b ∉ Submodule.span F ((v ∘ f) '' S) := by
      by_contra! hn
      apply hout
      apply Submodule.span_le.mpr (Set.image_subset_iff.mpr hn)
      exact hW a (Finset.mem_insert_self _ _)
    refine ⟨Function.update f a b, ?_, ?_, ?_⟩
    · have hrest : Set.EqOn (v ∘ Function.update f a b) (v ∘ f) S := by
        intro x hx
        exact congrArg v (Function.update_of_ne (by simpa [S] using hx.2) b f)
      rw [← hS, linearIndepOn_insert haS, hrest.image_eq]
      refine ⟨((hf.mono Set.diff_subset).congr hrest.symm), ?_⟩
      simpa [Function.comp_apply] using hb
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simpa using hbR
      · have hh : x ≠ a := fun h => ha (h ▸ hx)
        simpa [hh] using hfW x hx
    · intro x hx
      have hn : x ≠ a ∧ x ∉ W := by simpa using hx
      simpa [hn.1] using hfI x hn.2

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas
open scoped BigOperators

noncomputable section

variable {n h : ℕ}

def considered (P : Pattern n h) := badFaces P ∪ slots P

def inputs (P : Pattern n h) := smallInput (considered P) (12*(h*5))

theorem inputs_large (P : Pattern n h) (hh : 0 < h) :
    (Trivial n).card ≤ 2 * (inputs P).card := by
  apply two_mul_smallInput _ (by positivity)
  unfold considered
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (badFaces_card_le P) (slots_card_le P)).trans_eq (by ring))

theorem choices_span (P : Pattern n h) (t : Triangle n) :
    restrictGood (F := F₂) (badEdges P) (col t) ∈
      Submodule.span F₂ (((restrictGood (F := F₂) (badEdges P)) ∘ col) '' (choices P t : Set _)) := by
  classical
  let S : Finset (Edge n) := Finset.univ.filter fun e => e ∉ badEdges P ∧ edgeFull e ⊆ t.1
  let w := (restrictGood (F := F₂) (badEdges P)) ∘ col
  change w t ∈ _
  have heq : w t = ∑ e ∈ S, w (coneTriangle e) := by
    ext a
    change (col t a.val) = _
    rw [Finset.sum_apply]
    have hc : (fun j => w (coneTriangle j) a) = fun j => if a.val = j then 1 else 0 := by
      funext j
      change col (coneTriangle j) a.val = _
      rw [col_cone]
    simp_rw [hc]
    rw [Finset.sum_ite_eq, col_apply]
    simp [S, a.2]
  rw [heq]
  apply Submodule.sum_mem
  intro e he
  apply Submodule.subset_span
  exact ⟨coneTriangle e, Finset.mem_image.mpr ⟨e, he, rfl⟩, rfl⟩

theorem switch_exists {P : Pattern n h} {T : Finset (Triangle n)} (ht : T ∈ inputs P) :
    ∃ C : Finset (Triangle n), CleanBasis P C ∧ (C ∩ slots P).card ≤ 24*(h*5) ∧
      ∃ d : Codes P C, T = restore P C d := by
  classical
  obtain ⟨htA, htFew⟩ := Finset.mem_filter.mp ht
  obtain ⟨hc, hi⟩ := mem_trivial_iff.mp htA
  let U := T \ badFaces P
  let w := (restrictGood (F := F₂) (badEdges P)) ∘ col
  have hzero : ∀ t ∈ U, ∀ e ∈ badEdges P, col t e = 0 := fun t ht e he => by
    change ((entry (edgeFull e) t.1 : ℤ) : F₂) = 0
    rw [clean_entry_zero (Finset.mem_sdiff.mp ht).2 he, Int.cast_zero]
  obtain ⟨V, hUV, hVT, hVi, hVc⟩ :=
    extend_projected (U := U) Finset.sdiff_subset hi hc hzero
  let W := V ∩ badFaces P
  have hWV : W ⊆ V := Finset.inter_subset_left
  obtain ⟨f, hfi, hfW, hfkeep⟩ :=
    replace_columns w (choices P) V W hWV hVi (fun t _ => choices_span P t)
  have hfinj : Set.InjOn f (V : Set (Triangle n)) := by
    intro a ha b hb he
    exact hfi.injOn ha hb (congrArg w he)
  let C := V.image f
  have hCi : LinearIndepOn F₂ w (C : Set (Triangle n)) := by
    rw [show (C : Set (Triangle n)) = f '' (V : Set (Triangle n)) by simp [C]]
    exact hfi.image_of_comp f w
  have hclean : CleanBasis P C := by
    refine ⟨?_, hCi, (Finset.card_image_of_injOn hfinj).trans hVc⟩
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    by_cases hw : a ∈ W
    · exact choices_clean (hfW a hw)
    · rw [hfkeep a hw]
      exact fun hbad => hw (Finset.mem_inter.mpr ⟨ha, hbad⟩)
  have hfewC : (C ∩ slots P).card ≤ 24*(h*5) := by
    have hle : C ∩ slots P ⊆ (T ∩ slots P) ∪ W.image f := by
      intro a ha
      obtain ⟨hca, hs⟩ := Finset.mem_inter.mp ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hca
      by_cases hw : b ∈ W
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hw, rfl⟩)
      · rw [hfkeep b hw] at hs ⊢
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hVT hb, hs⟩)
    have hTs : (T ∩ slots P).card ≤ 12*(h*5) := by
      have hh : T ∩ slots P ⊆ T ∩ considered P := fun s hs =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hs).1, Finset.mem_union_right _ (Finset.mem_inter.mp hs).2⟩
      exact (Finset.card_le_card hh).trans htFew
    have hWc : W.card ≤ 12*(h*5) := by
      have hh : W ⊆ T ∩ considered P := fun t ht =>
        Finset.mem_inter.mpr ⟨hVT (Finset.mem_inter.mp ht).1, Finset.mem_union_left _ (Finset.mem_inter.mp ht).2⟩
      exact (Finset.card_le_card hh).trans htFew
    calc
      _ ≤ ((T ∩ slots P) ∪ W.image f).card := Finset.card_le_card hle
      _ ≤ (T ∩ slots P).card + (W.image f).card := Finset.card_union_le _ _
      _ ≤ 24*(h*5) := by have hh := (Finset.card_image_le (s := W) (f := f)).trans hWc; omega
  have hd : T \ V ∈ (badFaces P).powersetCard (h*5) := by
    rw [Finset.mem_powersetCard]
    constructor
    · intro t ht
      obtain ⟨ht, hv⟩ := Finset.mem_sdiff.mp ht
      exact by_contra fun hh => hv (hUV (Finset.mem_sdiff.mpr ⟨ht, hh⟩))
    · have hh := Fintype.card_congr (Equiv.sumCompl (fun e => e ∈ badEdges P))
      simp only [Fintype.card_sum, ← Finset.coe_sort_coe, Fintype.card_coe, badEdges_card] at hh
      rw [Finset.card_sdiff_of_subset hVT, hc, hVc]
      change _ = h*5
      rw [← hh]
      simpa using badEdges_card P
  exact ⟨C, hclean, hfewC,
    encode_switch hVT hWV f hfinj hfkeep (fun a ha => ⟨(Finset.mem_inter.mp ha).2, hfW a ha⟩)
      rfl hd⟩

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas Filter
open scoped BigOperators Topology

noncomputable section

def binaryPair (k : ℕ) := (Fin k → ZMod 2) × (Fin k → ZMod 2)

instance (k : ℕ) : AddCommGroup (binaryPair k) :=
  inferInstanceAs (AddCommGroup ((Fin k → ZMod 2) × (Fin k → ZMod 2)))

instance (k : ℕ) : Fintype (binaryPair k) :=
  inferInstanceAs (Fintype ((Fin k → ZMod 2) × (Fin k → ZMod 2)))

theorem binaryPair_card (k : ℕ) : Nat.card (binaryPair k) = 2 ^ (k + k) := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card ((Fin k → ZMod 2) × (Fin k → ZMod 2)) = _
  simp [Fintype.card_prod, Fintype.card_fun, pow_add]

def shear {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    binaryPair k ≃+ binaryPair k where
  toFun x := (x.1 + A.mulVec x.2, x.2)
  invFun x := (x.1 - A.mulVec x.2, x.2)
  left_inv x := by rcases x with ⟨a, b⟩; change (a + A.mulVec b - A.mulVec b, b) = (a, b); simp
  right_inv x := by rcases x with ⟨a, b⟩; change (a - A.mulVec b + A.mulVec b, b) = (a, b); simp
  map_add' x y := by
    change (x.1 + y.1 + A.mulVec (x.2 + y.2), x.2 + y.2) =
      (x.1 + A.mulVec x.2 + (y.1 + A.mulVec y.2), x.2 + y.2)
    rw [Matrix.mulVec_add]
    congr 1
    abel

theorem shear_injective (k : ℕ) : Function.Injective (shear (k := k)) := by
  intro A B hab
  ext i j
  have h := congrArg (fun e : binaryPair k ≃+ binaryPair k =>
    (e (0, Pi.single j 1)).1 i) hab
  change (0 + A.mulVec (Pi.single j 1)) i = (0 + B.mulVec (Pi.single j 1)) i at h
  simpa [Matrix.mulVec_single_one] using h

theorem binaryPair_aut_lower (k : ℕ) :
    2 ^ (k * k) ≤ Nat.card (binaryPair k ≃+ binaryPair k) := by
  calc
    _ = Nat.card (Matrix (Fin k) (Fin k) (ZMod 2)) := by
      simp [Nat.card_eq_fintype_card, Matrix, Fintype.card_fun, pow_mul]
    _ ≤ _ := Nat.card_le_card_of_injective _ (shear_injective k)

theorem trivial_aut_card : Nat.card (ZMod 1 ≃+ ZMod 1) = 1 := by
  letI : Unique (ZMod 1 ≃+ ZMod 1) := {
    default := AddEquiv.refl _
    uniq := fun _ => AddEquiv.ext fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

theorem limit_ratio_contradiction {k C : ℕ} (hlt : C < 2 ^ (k * k))
    (hevent : ∀ᶠ n in atTop, classProbability true n 2 (ZMod 1) ≤
      (C : ℝ) * classProbability true n 2 (binaryPair k)) :
    ¬ (type_of% @OMA.S_arxiv_2307_04741.main) := by
  intro h
  have HT := (h 2 Nat.prime_two (ZMod 1)
    ⟨0, by simp [Nat.card_eq_fintype_card]⟩).2
  have HB := (h 2 Nat.prime_two (binaryPair k) ⟨k + k, binaryPair_card k⟩).2
  have hw : (cohenLenstraFactor 2) ≤
      (C : ℝ) * (cohenLenstraFactor 2 / (Nat.card (binaryPair k ≃+ binaryPair k) : ℝ)) := by
    have ht := le_of_tendsto_of_tendsto HT (tendsto_const_nhds.mul HB) hevent
    simpa [cohenLenstraWeight, cohenLenstraFactor, trivial_aut_card] using ht
  have hp : 0 < cohenLenstraFactor 2 := cohenLenstraFactor_pos (by decide)
  have hc : (C : ℝ) < (Nat.card (binaryPair k ≃+ binaryPair k) : ℝ) := by
    exact_mod_cast hlt.trans_le (binaryPair_aut_lower k)
  have hden : 0 < (Nat.card (binaryPair k ≃+ binaryPair k) : ℝ) :=
    lt_of_le_of_lt (by positivity) hc
  rw [← mul_div_assoc, le_div_iff₀ hden] at hw
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hc hp)) (by simpa [mul_comm] using hw)

end

end OMA.HypertreeClosure

namespace OMA.HypertreeClosure

open S_arxiv_2307_04741 HypertreeLemmas Filter
open scoped BigOperators Topology

noncomputable section

def splitBinary (k : ℕ) : (Fin (k+k) → F₂) ≃+ binaryPair k where
  toEquiv :=
    (Equiv.arrowCongr (finSumFinEquiv (m := k) (n := k)).symm (Equiv.refl F₂)).trans
      (Equiv.sumPiEquivProdPi (fun _ => F₂))
  map_add' _ _ := rfl

abbrev OutputClass (n k : ℕ) := classHypertrees n 2 (binaryPair k)

theorem output_mem_class {n k : ℕ} {P : Pattern n (k+k)} {C : Finset (Triangle n)}
    (H : CleanBasis P C) : output P C ∈ OutputClass n k := by
  classical
  apply Finset.mem_filter.mpr
  obtain ⟨e⟩ := output_primary H
  exact ⟨(output_card_cok H).1, ⟨e.trans (splitBinary k)⟩⟩

def paired (n h : ℕ) : Finset (Pattern n h × Finset (Triangle n)) :=
  Finset.univ.biUnion fun P : Pattern n h => (inputs P).image (Prod.mk P)

theorem mem_paired {n h : ℕ} {x : Pattern n h × Finset (Triangle n)} :
    x ∈ paired n h ↔ x.2 ∈ inputs x.1 := by
  rcases x with ⟨P,T⟩
  simp [paired]

theorem paired_card (n h : ℕ) :
    (paired n h).card = ∑ P : Pattern n h, (inputs P).card := by
  unfold paired
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro P _
    exact Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)
  · intro P _ Q _ hn
    apply Finset.disjoint_left.mpr
    intro x hP hQ
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hP
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hQ
    exact hn (congrArg Prod.fst (ht.trans hu.symm))

theorem paired_large {n h : ℕ} (hh : 0 < h) :
    n.choose (h*5) * (Trivial n).card ≤ 2 * (paired n h).card := by
  classical
  calc
    _ = ∑ _P : Pattern n h, (Trivial n).card := by
      simp [Fintype.card_finset_len]
    _ ≤ ∑ P : Pattern n h, 2 * (inputs P).card :=
      Finset.sum_le_sum fun P _ => inputs_large P hh
    _ = _ := by rw [← Finset.mul_sum, paired_card]

def reaches {n h : ℕ} (x : Pattern n h × Finset (Triangle n)) (K : Finset (Triangle n)) : Prop :=
  ∃ C : Finset (Triangle n), CleanBasis x.1 C ∧ (C ∩ slots x.1).card ≤ 24*(h*5) ∧
    (∃ d : Codes x.1 C, x.2 = restore x.1 C d) ∧ output x.1 C = K

def fiberBound (n h : ℕ) := (h*5+1) ^ (24*(h*5)) * ((h*5)*(n+1)) ^ (h*5)

def reachesFiber {n h : ℕ} (K : Finset (Triangle n)) : Finset (Pattern n h × Finset (Triangle n)) := by
  classical
  exact Finset.bipartiteBelow reaches (paired n h) K

theorem reaches_fiber {n h : ℕ} (K : Finset (Triangle n)) :
    (reachesFiber (h := h) K).card ≤ fiberBound n h := by
  classical
  let I := reachesFiber (h := h) K
  change I.card ≤ _
  by_cases H : I.Nonempty
  · obtain ⟨x, hx⟩ := H
    obtain ⟨C, hc, hfew, _, he⟩ := (Finset.mem_filter.mp hx).2
    let f : Codes x.1 C → Pattern n h × Finset (Triangle n) :=
      fun d => (x.1, restore x.1 C d)
    have hsub : I ⊆ Finset.univ.image f := by
      intro y hy
      obtain ⟨D, hd, _, ⟨d,hrestore⟩, hde⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨hp,hC⟩ := output_recover hc hd (he.trans hde.symm)
      rcases x with ⟨P,T⟩
      rcases y with ⟨Q,U⟩
      change P = Q at hp
      subst Q
      subst D
      exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, Prod.ext rfl hrestore.symm⟩
    calc
      _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ Fintype.card (Codes x.1 C) := (Finset.card_image_le (s := Finset.univ) (f := f)).trans_eq Finset.card_univ
      _ ≤ _ := codes_card_le hfew
  · simp [Finset.not_nonempty_iff_eq_empty.mp H, fiberBound]

theorem paired_upper (n k : ℕ) :
    (paired n (k+k)).card ≤ (OutputClass n k).card * fiberBound n (k+k) := by
  classical
  simpa using (Finset.card_mul_le_card_mul reaches (m := 1)
    (s := paired n (k+k)) (t := OutputClass n k)
    (fun x hx => by
      obtain ⟨C, hc, hfew, hd⟩ := switch_exists (mem_paired.mp hx)
      exact Finset.one_le_card.mpr ⟨output x.1 C, Finset.mem_filter.mpr
        ⟨output_mem_class hc, ⟨C, hc, hfew, hd, rfl⟩⟩⟩)
    (fun K _ => by simpa only [reachesFiber] using reaches_fiber (h := k+k) K))

theorem choose_pow_compare {n m : ℕ} (hn : 2*m ≤ n) :
    (n+1)^m ≤ (n.choose m) * (2*m)^m := by
  have hnu : n+1 ≤ 2 * (n+1-m) := by omega
  have hchoose : (n+1-m)^m ≤ n.choose m * m.factorial := by
    have hf := Nat.pow_le_choose (α := ℝ) m n
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < (m.factorial : ℝ))).mp hf
  calc
    _ ≤ (2 * (n+1-m))^m := Nat.pow_le_pow_left hnu _
    _ = 2^m * (n+1-m)^m := mul_pow _ _ _
    _ ≤ 2^m * (n.choose m * m.factorial) := Nat.mul_le_mul_left _ hchoose
    _ ≤ 2^m * (n.choose m * m^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.factorial_le_pow _))
    _ = _ := by rw [mul_pow]; ac_rfl

def countConstant (k : ℕ) : ℕ :=
  let m := (k+k)*5
  2 * (m+1)^(24*m) * m^m * (2*m)^m

theorem class_card_comparison {n k : ℕ} (hk : 0 < k) (hn : 2*((k+k)*5) ≤ n) :
    (Trivial n).card ≤ countConstant k * (OutputClass n k).card := by
  let m := (k+k)*5
  have hn' : 2*m ≤ n := hn
  have hpos : 0 < n.choose m := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ hpos
  have hl := paired_large (n := n) (h := k+k) (by positivity)
  have hu := paired_upper n k
  calc
    n.choose m * (Trivial n).card ≤ 2 * (paired n (k+k)).card := hl
    _ ≤ 2 * ((OutputClass n k).card * fiberBound n (k+k)) := Nat.mul_le_mul_left _ hu
    _ = (2 * (m+1)^(24*m) * m^m * (OutputClass n k).card) * (n+1)^m := by
      change 2 * ((OutputClass n k).card * ((m+1)^(24*m) * (m*(n+1))^m)) = _
      rw [mul_pow]
      ring
    _ ≤ (2 * (m+1)^(24*m) * m^m * (OutputClass n k).card) * (n.choose m * (2*m)^m) :=
      Nat.mul_le_mul_left _ (choose_pow_compare hn')
    _ = _ := by
      change _ = n.choose m * ((2 * (m+1)^(24*m) * m^m * (2*m)^m) * (OutputClass n k).card)
      ac_rfl

theorem probability_comparison {n k : ℕ} (hk : 0 < k) (hn : 2*((k+k)*5) ≤ n) :
    classProbability true n 2 (ZMod 1) ≤
      (countConstant k : ℝ) * classProbability true n 2 (binaryPair k) := by
  rw [uniform_classProbability_eq_card_ratio, uniform_classProbability_eq_card_ratio, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast class_card_comparison hk hn) (by positivity)

theorem constant_lt_of (k m : ℕ) (hm : m = (k+k)*5)
    (hm₁ : m+1 ≤ 2^17) (hm₂ : m ≤ 2^17) (hm₃ : 2*m ≤ 2^18)
    (hlt : 1+17*(24*m)+17*m+18*m < k*k) : countConstant k < 2 ^ (k*k) := by
  unfold countConstant
  rw [← hm]
  calc
    _ ≤ 2^1 * (2^17)^(24*m) * (2^17)^m * (2^18)^m := by
      rw [pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm₁ _)) (Nat.pow_le_pow_left hm₂ _))
        (Nat.pow_le_pow_left hm₃ _)
    _ = 2^(1+17*(24*m)+17*m+18*m) := by simp only [← pow_mul, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) hlt

theorem constant_lt : countConstant 8192 < 2 ^ (8192 * 8192) :=
  constant_lt_of 8192 81920 rfl (by decide) (by decide) (by decide) (by decide)

end

end OMA.HypertreeClosure

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_04741.main) := by
  apply OMA.HypertreeClosure.limit_ratio_contradiction OMA.HypertreeClosure.constant_lt
  exact Filter.eventually_atTop.mpr ⟨2*((8192+8192)*5), fun _ hn =>
    OMA.HypertreeClosure.probability_comparison (by decide) hn⟩
