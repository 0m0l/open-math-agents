import OMAStatements.S_mo_444177

open scoped BigOperators
open Matrix Finset

namespace MO444177

open OMA.S_mo_444177

/-! ## Module BasicIdentities -/




/-! ### Helper: `Vertex` splitting equivalence -/

noncomputable def splitEquiv (n : ℕ) : Vertex (n + 1) ≃ Vertex n ⊕ Vertex n where
  toFun s :=
    if Fin.last n ∈ s then
      Sum.inr (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
    else
      Sum.inl (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
  invFun
    | Sum.inl u => u.map Fin.castSuccEmb
    | Sum.inr u => insert (Fin.last n) (u.map Fin.castSuccEmb)
  left_inv s := by
    by_cases h : Fin.last n ∈ s
    · simp only [h, ↓reduceIte]
      ext x
      simp only [mem_insert, mem_map, Fin.castSuccEmb_apply, mem_preimage]
      refine Fin.lastCases ?_ ?_ x
      · simp [h]
      · intro i
        simp [Fin.castSucc_ne_last]
    · simp only [h, ↓reduceIte]
      ext x
      simp only [mem_map, Fin.castSuccEmb_apply, mem_preimage]
      refine Fin.lastCases ?_ ?_ x
      · simp [h]
      · intro i
        simp
  right_inv x := by
    cases x with
    | inl u =>
      have hnot : Fin.last n ∉ u.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      simp only [hnot, ↓reduceIte]
      congr 1; ext i; simp
    | inr u =>
      have hmem : Fin.last n ∈ insert (Fin.last n) (u.map Fin.castSuccEmb) := mem_insert_self _ _
      simp only [hmem, ↓reduceIte]
      congr 1; ext i; simp [Fin.castSucc_ne_last]

lemma card_sdiff_map_castSucc {n : ℕ} (u v : Vertex n) :
    (u.map Fin.castSuccEmb \ v.map Fin.castSuccEmb).card = (u \ v).card := by
  have h : u.map Fin.castSuccEmb \ v.map Fin.castSuccEmb = (u \ v).map Fin.castSuccEmb := by
    ext x
    simp only [mem_sdiff, mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnv⟩
      exact ⟨a, ⟨ha, fun hav => hnv ⟨a, hav, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hav⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => hav ((Fin.castSucc_injective n hba) ▸ hb)⟩
  rw [h, card_map]

lemma card_sdiff_insert_last_left {n : ℕ} (u v : Vertex n) :
    (insert (Fin.last n) (u.map Fin.castSuccEmb) \ v.map Fin.castSuccEmb).card =
      (u \ v).card + 1 := by
  have hlast : Fin.last n ∉ v.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  have hlast_u : Fin.last n ∉ u.map Fin.castSuccEmb \ v.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  have h : insert (Fin.last n) (u.map Fin.castSuccEmb) \ v.map Fin.castSuccEmb =
      insert (Fin.last n) (u.map Fin.castSuccEmb \ v.map Fin.castSuccEmb) := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | hu, hnv⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hu, hnv⟩
    · rintro (rfl | ⟨hu, hnv⟩)
      · exact ⟨Or.inl rfl, hlast⟩
      · exact ⟨Or.inr hu, hnv⟩
  rw [h, card_insert_of_notMem hlast_u, card_sdiff_map_castSucc]

lemma card_sdiff_insert_last_right {n : ℕ} (u v : Vertex n) :
    (u.map Fin.castSuccEmb \ insert (Fin.last n) (v.map Fin.castSuccEmb)).card =
      (u \ v).card := by
  have h : u.map Fin.castSuccEmb \ insert (Fin.last n) (v.map Fin.castSuccEmb) =
      u.map Fin.castSuccEmb \ v.map Fin.castSuccEmb := by
    ext x
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨hu, _, hnv⟩; exact ⟨hu, hnv⟩
    · rintro ⟨hu, hnv⟩
      refine ⟨hu, ?_, hnv⟩
      rcases mem_map.mp hu with ⟨a, _, rfl⟩
      exact Fin.castSucc_ne_last a
  rw [h, card_sdiff_map_castSucc]

lemma card_sdiff_insert_last_both {n : ℕ} (u v : Vertex n) :
    (insert (Fin.last n) (u.map Fin.castSuccEmb) \ insert (Fin.last n) (v.map Fin.castSuccEmb)).card =
      (u \ v).card := by
  have h : insert (Fin.last n) (u.map Fin.castSuccEmb) \ insert (Fin.last n) (v.map Fin.castSuccEmb) =
      u.map Fin.castSuccEmb \ v.map Fin.castSuccEmb := by
    ext x
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨rfl | hu, hne, hnv⟩
      · exact (hne rfl).elim
      · exact ⟨hu, hnv⟩
    · rintro ⟨hu, hnv⟩
      refine ⟨Or.inr hu, ?_, hnv⟩
      rcases mem_map.mp hu with ⟨a, _, rfl⟩
      exact Fin.castSucc_ne_last a
  rw [h, card_sdiff_map_castSucc]

lemma laplacian_eq_splitLaplacian (n : ℕ) (s t : Vertex (n + 1)) :
    laplacian (n + 1) s t = splitLaplacian n (splitEquiv n s) (splitEquiv n t) := by
  suffices h : ∀ x y : Vertex n ⊕ Vertex n,
      laplacian (n + 1) ((splitEquiv n).symm x) ((splitEquiv n).symm y) = splitLaplacian n x y by
    simpa using h (splitEquiv n s) (splitEquiv n t)
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, laplacian, splitLaplacian,
        fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply, card_sdiff_map_castSucc]
      have heq : (u.map Fin.castSuccEmb = v.map Fin.castSuccEmb) ↔ u = v :=
        (Finset.map_injective Fin.castSuccEmb).eq_iff
      by_cases huv : u = v
      · subst huv; simp
      · simp [heq, huv]
    | inr v =>
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, laplacian, splitLaplacian,
        fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply,
        card_sdiff_insert_last_right, card_sdiff_insert_last_left]
      have hne : u.map Fin.castSuccEmb ≠ insert (Fin.last n) (v.map Fin.castSuccEmb) := by
        intro h
        have hmem : Fin.last n ∈ u.map Fin.castSuccEmb := h ▸ mem_insert_self _ _
        simp [Fin.castSucc_ne_last] at hmem
      simp only [hne, ↓reduceIte]
      have hsum : (u \ v).card + ((v \ u).card + 1) = 1 ↔ u = v := by
        constructor
        · intro h
          have h1 : (u \ v).card = 0 := by omega
          have h2 : (v \ u).card = 0 := by omega
          exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h1))
            (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h2))
        · rintro rfl; simp
      by_cases huv : u = v <;> simp [hsum, huv]
  | inr u =>
    cases y with
    | inl v =>
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, laplacian, splitLaplacian,
        fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply,
        card_sdiff_insert_last_right, card_sdiff_insert_last_left]
      have hne : insert (Fin.last n) (u.map Fin.castSuccEmb) ≠ v.map Fin.castSuccEmb := by
        intro h
        have hmem : Fin.last n ∈ v.map Fin.castSuccEmb := h ▸ mem_insert_self _ _
        simp [Fin.castSucc_ne_last] at hmem
      simp only [hne, ↓reduceIte]
      have hsum : (u \ v).card + 1 + (v \ u).card = 1 ↔ u = v := by
        constructor
        · intro h
          have h1 : (u \ v).card = 0 := by omega
          have h2 : (v \ u).card = 0 := by omega
          exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h1))
            (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h2))
        · rintro rfl; simp
      by_cases huv : u = v <;> simp [hsum, huv]
    | inr v =>
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, laplacian, splitLaplacian,
        fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply, card_sdiff_insert_last_both]
      have heq : (insert (Fin.last n) (u.map Fin.castSuccEmb) =
          insert (Fin.last n) (v.map Fin.castSuccEmb)) ↔ u = v := by
        constructor
        · intro h
          ext i
          have h1 : Fin.castSucc i ∈ insert (Fin.last n) (u.map Fin.castSuccEmb) ↔
              Fin.castSucc i ∈ insert (Fin.last n) (v.map Fin.castSuccEmb) := by rw [h]
          simpa [Fin.castSucc_ne_last] using h1
        · rintro rfl; rfl
      by_cases huv : u = v
      · subst huv; simp
      · simp [heq, huv]

lemma isUnit_det_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℤ} (h : A * B = 1) : IsUnit A.det := by
  refine isUnit_iff_exists_inv.mpr ⟨B.det, ?_⟩
  rw [← Matrix.det_mul, h, Matrix.det_one]

def splitU (n : ℕ) : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ :=
  fromBlocks 0 (-1) 1 (laplacian n + 1)

def splitUInv (n : ℕ) : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ :=
  fromBlocks (laplacian n + 1) 1 (-1) 0

def splitV (n : ℕ) : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ :=
  fromBlocks 1 (laplacian n + 1) 0 1

def splitVInv (n : ℕ) : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ :=
  fromBlocks 1 (-(laplacian n + 1)) 0 1

lemma splitU_mul_inv (n : ℕ) : splitU n * splitUInv n = 1 := by
  simp only [splitU, splitUInv, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg, zero_add, add_zero,
    add_neg_cancel, fromBlocks_one]

lemma splitV_mul_inv (n : ℕ) : splitV n * splitVInv n = 1 := by
  simp only [splitV, splitVInv, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_zero, zero_add, add_zero,
    neg_add_cancel, fromBlocks_one]

lemma splitU_mul_splitLaplacian_mul_splitV (n : ℕ) :
    splitU n * splitLaplacian n * splitV n = compressed n := by
  simp only [splitU, splitLaplacian, splitV, compressed, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
    Matrix.mul_one, neg_neg, zero_add, add_zero]
  congr 1
  · abel
  · simp [add_neg_cancel]
  · have h1 : laplacian n + 1 + -(laplacian n + 1) = 0 := add_neg_cancel _
    rw [h1, Matrix.zero_mul, zero_add]
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, two_smul]
    abel

theorem clause1 (n : ℕ) :
    (∃ e : Vertex (n + 1) ≃ Vertex n ⊕ Vertex n,
      ∀ s t, laplacian (n + 1) s t = splitLaplacian n (e s) (e t)) ∧
    (∃ U V : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ,
      IsUnit U.det ∧ IsUnit V.det ∧ U * splitLaplacian n * V = compressed n) :=
  ⟨⟨splitEquiv n, laplacian_eq_splitLaplacian n⟩,
   ⟨splitU n, splitV n,
     isUnit_det_of_mul_eq_one (splitU_mul_inv n),
     isUnit_det_of_mul_eq_one (splitV_mul_inv n),
     splitU_mul_splitLaplacian_mul_splitV n⟩⟩

/-! ### Clause 2: Group-ring `(z_i - 1)` basis change `Q * L = B * Q` -/

/-- Upper-triangular matrix of `laplacian n` in the basis `b_s = ∏_{i ∈ s} (z_i - 1)`. -/
def upperLap (n : ℕ) : Matrix (Vertex n) (Vertex n) ℤ :=
  fun s t =>
    if s = t then 2 * (s.card : ℤ)
    else if s ⊆ t ∧ s.card + 1 = t.card then -1
    else 0

/-- Change-of-basis matrix `Q s u = (-1)^(|s \ u|)` if `u ⊆ s`, else `0`. -/
def basisQ (n : ℕ) : Matrix (Vertex n) (Vertex n) ℤ :=
  fun s u => if u ⊆ s then (-1 : ℤ) ^ (s \ u).card else 0

/-- Inverse of `basisQ`: `QInv s u = 1` if `u ⊆ s`, else `0`. -/
def basisQInv (n : ℕ) : Matrix (Vertex n) (Vertex n) ℤ :=
  fun s u => if u ⊆ s then 1 else 0

lemma basisQ_mul_inv (n : ℕ) : basisQ n * basisQInv n = 1 := by
  ext s u
  simp only [Matrix.mul_apply, basisQ, basisQInv, Matrix.one_apply]
  have hterm : ∀ t : Vertex n,
      (if t ⊆ s then (-1 : ℤ) ^ (s \ t).card else 0) * (if u ⊆ t then 1 else 0) =
      if t ⊆ s ∧ u ⊆ t then (-1 : ℤ) ^ (s \ t).card else 0 := by
    intro t; by_cases h1 : t ⊆ s <;> by_cases h2 : u ⊆ t <;> simp [h1, h2]
  simp_rw [hterm, ← Finset.sum_filter]
  by_cases hus : u ⊆ s
  · by_cases heq : s = u
    · subst heq
      have hfilt : (univ.filter fun t : Vertex n => t ⊆ s ∧ s ⊆ t) = {s} := by
        ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Subset.antisymm h1 h2, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
      rw [hfilt, sum_singleton]; simp
    · simp only [heq, ↓reduceIte]
      have hne : (s \ u).Nonempty := by
        rw [sdiff_nonempty]
        intro hsu
        exact heq (Subset.antisymm hsu hus)
      have hsum : ∑ t ∈ univ.filter (fun t : Vertex n => t ⊆ s ∧ u ⊆ t), (-1 : ℤ) ^ (s \ t).card =
          ∑ a ∈ (s \ u).powerset, (-1 : ℤ) ^ a.card := by
        refine Finset.sum_bij (fun t _ => s \ t) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [mem_filter, mem_univ, true_and] at ht
          rw [mem_powerset]
          exact sdiff_subset_sdiff Subset.rfl ht.2
        · intro t1 ht1 t2 ht2 hEq
          simp only [mem_filter, mem_univ, true_and] at ht1 ht2
          have h1 : s \ (s \ t1) = t1 := Finset.sdiff_sdiff_eq_self ht1.1
          have h2 : s \ (s \ t2) = t2 := Finset.sdiff_sdiff_eq_self ht2.1
          rw [← h1, ← h2, hEq]
        · intro a ha
          rw [mem_powerset] at ha
          refine ⟨s \ a, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            refine ⟨sdiff_subset, ?_⟩
            intro x hxu
            rw [mem_sdiff]
            refine ⟨hus hxu, fun hxa => (mem_sdiff.mp (ha hxa)).2 hxu⟩
          · exact Finset.sdiff_sdiff_eq_self (ha.trans sdiff_subset)
        · intro t _; rfl
      rw [hsum]
      rcases hne with ⟨x, hx⟩
      have hsplit := Finset.sum_powerset_insert (s := (s \ u).erase x) (a := x) (notMem_erase x _)
        (f := fun a => (-1 : ℤ) ^ a.card)
      rw [insert_erase hx] at hsplit
      rw [hsplit]
      have hneg : ∀ a ∈ ((s \ u).erase x).powerset,
          (-1 : ℤ) ^ (insert x a).card = -((-1 : ℤ) ^ a.card) := by
        intro a ha
        rw [mem_powerset] at ha
        have hxa : x ∉ a := fun h => (notMem_erase x (s \ u)) (ha h)
        rw [card_insert_of_notMem hxa, pow_succ]; ring
      rw [sum_congr rfl hneg, sum_neg_distrib, add_neg_cancel]
  · have hne : s ≠ u := fun h => hus (h ▸ Subset.rfl)
    simp only [hne, ↓reduceIte]
    refine sum_eq_zero fun t ht => ?_
    simp only [mem_filter, mem_univ, true_and] at ht
    exact (hus (ht.2.trans ht.1)).elim

lemma isUnit_det_basisQ (n : ℕ) : IsUnit (basisQ n).det :=
  isUnit_det_of_mul_eq_one (basisQ_mul_inv n)

lemma basisQ_mul_laplacian (n : ℕ) : basisQ n * laplacian n = upperLap n * basisQ n := by
  ext s v
  simp only [Matrix.mul_apply, basisQ, laplacian, upperLap]
  have hRHS : (∑ t : Vertex n,
      (if s = t then 2 * (s.card : ℤ) else if s ⊆ t ∧ s.card + 1 = t.card then -1 else 0) *
      (if v ⊆ t then (-1 : ℤ) ^ (t \ v).card else 0)) =
      2 * (s.card : ℤ) * (if v ⊆ s then (-1 : ℤ) ^ (s \ v).card else 0) -
      ∑ i ∈ univ.filter (fun i : Fin n => i ∉ s),
        (if v ⊆ insert i s then (-1 : ℤ) ^ (insert i s \ v).card else 0) := by
    rw [← add_sum_erase _ _ (mem_univ s)]
    have hfirst : (if s = s then 2 * (s.card : ℤ) else if s ⊆ s ∧ s.card + 1 = s.card then -1 else 0) *
        (if v ⊆ s then (-1 : ℤ) ^ (s \ v).card else 0) =
        2 * (s.card : ℤ) * (if v ⊆ s then (-1 : ℤ) ^ (s \ v).card else 0) := by simp
    rw [hfirst, sub_eq_add_neg]
    congr 1
    rw [← sum_neg_distrib]
    have hfilt : ∑ t ∈ univ.erase s,
        (if s = t then 2 * (s.card : ℤ) else if s ⊆ t ∧ s.card + 1 = t.card then -1 else 0) *
        (if v ⊆ t then (-1 : ℤ) ^ (t \ v).card else 0) =
        ∑ t ∈ univ.filter (fun t : Vertex n => s ⊆ t ∧ s.card + 1 = t.card),
          -(if v ⊆ t then (-1 : ℤ) ^ (t \ v).card else 0) := by
      have hterm : ∀ t ∈ univ.erase s,
          (if s = t then 2 * (s.card : ℤ) else if s ⊆ t ∧ s.card + 1 = t.card then -1 else 0) *
          (if v ⊆ t then (-1 : ℤ) ^ (t \ v).card else 0) =
          if s ⊆ t ∧ s.card + 1 = t.card then
            -(if v ⊆ t then (-1 : ℤ) ^ (t \ v).card else 0)
          else 0 := by
        intro t ht
        have hne : s ≠ t := (mem_erase.mp ht).1.symm
        by_cases hc : s ⊆ t ∧ s.card + 1 = t.card
        · by_cases hvt : v ⊆ t <;> simp [hne, hc, hvt]
        · simp [hne, hc]
      rw [sum_congr rfl hterm, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext t
      simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
      exact ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨fun h => by subst h; omega, hc⟩⟩
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun i _ => insert i s) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨subset_insert i s, by rw [card_insert_of_notMem hi]⟩
    · intro i hi j hj hEq
      simp only [mem_filter, mem_univ, true_and] at hi hj
      have h1 : i ∈ insert j s := hEq ▸ mem_insert_self i s
      rcases mem_insert.mp h1 with rfl | his
      · rfl
      · exact (hi his).elim
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      have hcard1 : (t \ s).card = 1 := by
        rw [card_sdiff_of_subset ht.1]; omega
      rcases card_eq_one.mp hcard1 with ⟨i, hi⟩
      have his : i ∉ s := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).2
      have hit : i ∈ t := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
      refine ⟨i, by simp [his], ?_⟩
      ext x
      simp only [mem_insert]
      constructor
      · rintro (rfl | hxs); exact hit; exact ht.1 hxs
      · intro hxt
        by_cases hxs : x ∈ s
        · exact Or.inr hxs
        · have : x ∈ t \ s := mem_sdiff.mpr ⟨hxt, hxs⟩
          rw [hi, mem_singleton] at this
          exact Or.inl this
    · intro i _; rfl
  have hLHS : (∑ t : Vertex n,
      (if t ⊆ s then (-1 : ℤ) ^ (s \ t).card else 0) *
      (if t = v then (n : ℤ) else if (t \ v).card + (v \ t).card = 1 then -1 else 0)) =
      (n : ℤ) * (if v ⊆ s then (-1 : ℤ) ^ (s \ v).card else 0) -
      ∑ i : Fin n,
        (if (if i ∈ v then v.erase i else insert i v) ⊆ s then
          (-1 : ℤ) ^ (s \ (if i ∈ v then v.erase i else insert i v)).card else 0) := by
    rw [← add_sum_erase _ _ (mem_univ v)]
    have hfirst : (if v ⊆ s then (-1 : ℤ) ^ (s \ v).card else 0) *
        (if v = v then (n : ℤ) else if (v \ v).card + (v \ v).card = 1 then -1 else 0) =
        (n : ℤ) * (if v ⊆ s then (-1 : ℤ) ^ (s \ v).card else 0) := by simp [mul_comm]
    rw [hfirst, sub_eq_add_neg]
    congr 1
    rw [← sum_neg_distrib]
    have hfilt : ∑ t ∈ univ.erase v,
        (if t ⊆ s then (-1 : ℤ) ^ (s \ t).card else 0) *
        (if t = v then (n : ℤ) else if (t \ v).card + (v \ t).card = 1 then -1 else 0) =
        ∑ t ∈ univ.filter (fun t : Vertex n => (t \ v).card + (v \ t).card = 1),
          -(if t ⊆ s then (-1 : ℤ) ^ (s \ t).card else 0) := by
      have hterm : ∀ t ∈ univ.erase v,
          (if t ⊆ s then (-1 : ℤ) ^ (s \ t).card else 0) *
          (if t = v then (n : ℤ) else if (t \ v).card + (v \ t).card = 1 then -1 else 0) =
          if (t \ v).card + (v \ t).card = 1 then
            -(if t ⊆ s then (-1 : ℤ) ^ (s \ t).card else 0)
          else 0 := by
        intro t ht
        have hne : t ≠ v := (mem_erase.mp ht).1
        by_cases hc : (t \ v).card + (v \ t).card = 1
        · by_cases hts : t ⊆ s <;> simp [hne, hc, hts]
        · simp [hne, hc]
      rw [sum_congr rfl hterm, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext t
      simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
      exact ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨fun h => by subst h; simp at hc, hc⟩⟩
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun i _ => if i ∈ v then v.erase i else insert i v) ?_ ?_ ?_ ?_
    · intro i _
      simp only [mem_filter, mem_univ, true_and]
      by_cases hiv : i ∈ v
      · simp only [hiv, ↓reduceIte]
        have h1 : v.erase i \ v = ∅ := sdiff_eq_empty_iff_subset.mpr (erase_subset i v)
        have h2 : v \ v.erase i = {i} := by
          ext x; simp only [mem_sdiff, mem_erase, not_and, mem_singleton]
          constructor
          · rintro ⟨hxv, h⟩; by_contra hne; exact h hne hxv
          · rintro rfl; exact ⟨hiv, fun hne _ => hne rfl⟩
        rw [h1, h2]; simp
      · simp only [hiv, ↓reduceIte]
        have h1 : insert i v \ v = {i} := by
          ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h, hnv⟩; exact h.resolve_right hnv
          · rintro rfl; exact ⟨Or.inl rfl, hiv⟩
        have h2 : v \ insert i v = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert i v)
        rw [h1, h2]; simp
    · intro i _ j _ hEq
      by_contra hij
      by_cases hiv : i ∈ v <;> by_cases hjv : j ∈ v
      · simp only [hiv, hjv, ↓reduceIte] at hEq
        have : i ∈ v.erase j := mem_erase.mpr ⟨hij, hiv⟩
        rw [← hEq] at this
        exact (notMem_erase i v) this
      · simp only [hiv, hjv, ↓reduceIte] at hEq
        have : j ∈ insert j v := mem_insert_self j v
        rw [← hEq] at this
        exact hjv (erase_subset i v this)
      · simp only [hiv, hjv, ↓reduceIte] at hEq
        have : i ∈ insert i v := mem_insert_self i v
        rw [hEq] at this
        exact hiv (erase_subset j v this)
      · simp only [hiv, hjv, ↓reduceIte] at hEq
        have : i ∈ insert i v := mem_insert_self i v
        rw [hEq, mem_insert] at this
        exact (this.resolve_left hij |> hiv).elim
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      by_cases h1 : (t \ v).card = 1
      · have h2 : (v \ t).card = 0 := by omega
        have hvt : v ⊆ t := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h2)
        rcases card_eq_one.mp h1 with ⟨i, hi⟩
        have hiv : i ∉ v := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).2
        have hit : i ∈ t := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
        refine ⟨i, mem_univ i, ?_⟩
        simp only [hiv, ↓reduceIte]
        ext x; simp only [mem_insert]
        exact ⟨fun h => h.elim (· ▸ hit) (fun hxv => hvt hxv), fun hxt =>
          if hxv : x ∈ v then Or.inr hxv
          else Or.inl (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hxt, hxv⟩))⟩
      · have h2 : (v \ t).card = 1 := by omega
        have h0 : (t \ v).card = 0 := by omega
        have htv : t ⊆ v := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
        rcases card_eq_one.mp h2 with ⟨i, hi⟩
        have hiv : i ∈ v := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
        have hit : i ∉ t := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).2
        refine ⟨i, mem_univ i, ?_⟩
        simp only [hiv, ↓reduceIte]
        ext x; simp only [mem_erase]
        exact ⟨fun ⟨hxi, hxv⟩ => by
          by_contra hxt
          exact hxi (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hxv, hxt⟩)),
          fun hxt => ⟨fun h => hit (h ▸ hxt), htv hxt⟩⟩
    · intro i _; rfl
  rw [hLHS, hRHS]
  by_cases hvs : v ⊆ s
  · simp only [hvs, ↓reduceIte]
    have hRHS_sum : ∑ i ∈ univ.filter (fun i : Fin n => i ∉ s),
        (if v ⊆ insert i s then (-1 : ℤ) ^ (insert i s \ v).card else 0) =
        -((n - s.card : ℕ) : ℤ) * (-1 : ℤ) ^ (s \ v).card := by
      have hterm : ∀ i ∈ univ.filter (fun i : Fin n => i ∉ s),
          (if v ⊆ insert i s then (-1 : ℤ) ^ (insert i s \ v).card else 0) =
          -((-1 : ℤ) ^ (s \ v).card) := by
        intro i hi
        have his : i ∉ s := (mem_filter.mp hi).2
        have hiv : i ∉ v := fun h => his (hvs h)
        have hsub : v ⊆ insert i s := hvs.trans (subset_insert i s)
        have hsdiff : insert i s \ v = insert i (s \ v) := by
          ext x; simp only [mem_sdiff, mem_insert]
          exact ⟨fun ⟨h, hnv⟩ => h.elim Or.inl (fun hxs => Or.inr ⟨hxs, hnv⟩),
            fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hiv⟩) (fun ⟨hxs, hnv⟩ => ⟨Or.inr hxs, hnv⟩)⟩
        have hins : i ∉ s \ v := fun h => his (mem_sdiff.mp h).1
        rw [if_pos hsub, hsdiff, card_insert_of_notMem hins, pow_succ]; ring
      rw [sum_congr rfl hterm, sum_const]
      have hcard : (univ.filter (fun i : Fin n => i ∉ s)).card = n - s.card := by
        have hcomp : univ.filter (fun i : Fin n => i ∉ s) = sᶜ := by ext i; simp
        rw [hcomp, card_compl, Fintype.card_fin]
      rw [hcard, nsmul_eq_mul]; ring
    have hLHS_sum : ∑ i : Fin n,
        (if (if i ∈ v then v.erase i else insert i v) ⊆ s then
          (-1 : ℤ) ^ (s \ (if i ∈ v then v.erase i else insert i v)).card else 0) =
        -((s.card : ℤ) * (-1 : ℤ) ^ (s \ v).card) := by
      have hterm : ∀ i : Fin n,
          (if (if i ∈ v then v.erase i else insert i v) ⊆ s then
            (-1 : ℤ) ^ (s \ (if i ∈ v then v.erase i else insert i v)).card else 0) =
          if i ∈ s then -((-1 : ℤ) ^ (s \ v).card) else 0 := by
        intro i
        by_cases his : i ∈ s
        · rw [if_pos his]
          by_cases hiv : i ∈ v
          · simp only [hiv, ↓reduceIte]
            have hsub : v.erase i ⊆ s := (erase_subset i v).trans hvs
            have hsdiff : s \ v.erase i = insert i (s \ v) := by
              ext x; simp only [mem_sdiff, mem_erase, not_and, mem_insert]
              constructor
              · intro ⟨hxs, h⟩
                by_cases hxi : x = i
                · exact Or.inl hxi
                · exact Or.inr ⟨hxs, fun hxv => h hxi hxv⟩
              · rintro (rfl | ⟨hxs, hxv⟩)
                · exact ⟨his, fun h _ => (h rfl).elim⟩
                · exact ⟨hxs, fun _ h => (hxv h).elim⟩
            have hins : i ∉ s \ v := fun h => (mem_sdiff.mp h).2 hiv
            rw [if_pos hsub, hsdiff, card_insert_of_notMem hins, pow_succ]; ring
          · simp only [hiv, ↓reduceIte]
            have hsub : insert i v ⊆ s := insert_subset_iff.mpr ⟨his, hvs⟩
            have hsdiff : s \ insert i v = (s \ v).erase i := by
              ext x; simp only [mem_sdiff, mem_insert, not_or, mem_erase]
              tauto
            have hmem : i ∈ s \ v := mem_sdiff.mpr ⟨his, hiv⟩
            have hcard : ((s \ v).erase i).card + 1 = (s \ v).card := by
              rw [card_erase_add_one hmem]
            rw [if_pos hsub, hsdiff]
            have : (-1 : ℤ) ^ (s \ v).card = (-1 : ℤ) ^ ((s \ v).erase i).card * (-1) := by
              rw [← hcard, pow_succ]
            linarith
        · rw [if_neg his]
          have hiv : i ∉ v := fun h => his (hvs h)
          simp only [hiv, ↓reduceIte]
          have hnsub : ¬ insert i v ⊆ s := fun h => his (h (mem_insert_self i v))
          rw [if_neg hnsub]
      simp_rw [hterm, ← sum_filter]
      have hfilt : (univ.filter fun i : Fin n => i ∈ s) = s := by ext i; simp
      rw [hfilt, sum_const, nsmul_eq_mul]; ring
    rw [hLHS_sum, hRHS_sum]
    have hle : s.card ≤ n := by simpa using card_le_univ s
    have hcast : ((n - s.card : ℕ) : ℤ) = (n : ℤ) - (s.card : ℤ) := Nat.cast_sub hle
    rw [hcast]; ring
  · simp only [hvs, ↓reduceIte, mul_zero, zero_sub]
    have hne : (v \ s).Nonempty := sdiff_nonempty.mpr hvs
    by_cases h1 : (v \ s).card = 1
    · rcases card_eq_one.mp h1 with ⟨j, hj⟩
      have hjv : j ∈ v := (mem_sdiff.mp (hj ▸ mem_singleton_self j)).1
      have hjs : j ∉ s := (mem_sdiff.mp (hj ▸ mem_singleton_self j)).2
      have hsub_ins : v ⊆ insert j s := by
        intro x hxv
        by_cases hxs : x ∈ s
        · exact mem_insert_of_mem hxs
        · have : x ∈ v \ s := mem_sdiff.mpr ⟨hxv, hxs⟩
          rw [hj, mem_singleton] at this
          exact this ▸ mem_insert_self j s
      have hsub_er : v.erase j ⊆ s := by
        intro x hx
        rcases mem_erase.mp hx with ⟨hxj, hxv⟩
        by_contra hxs
        have : x ∈ v \ s := mem_sdiff.mpr ⟨hxv, hxs⟩
        rw [hj, mem_singleton] at this
        exact hxj this
      have hsdiff_eq : insert j s \ v = s \ v.erase j := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_and]
        constructor
        · rintro ⟨rfl | hxs, hnv⟩
          · exact (hnv hjv).elim
          · exact ⟨hxs, fun _ hxv => hnv hxv⟩
        · rintro ⟨hxs, h⟩
          refine ⟨Or.inr hxs, fun hxv => ?_⟩
          by_cases hxj : x = j
          · exact hjs (hxj ▸ hxs)
          · exact h hxj hxv
      have hLHS_j : ∑ i : Fin n,
          (if (if i ∈ v then v.erase i else insert i v) ⊆ s then
            (-1 : ℤ) ^ (s \ (if i ∈ v then v.erase i else insert i v)).card else 0) =
          (-1 : ℤ) ^ (s \ v.erase j).card := by
        rw [Finset.sum_eq_single j]
        · simp [hjv, hsub_er]
        · intro i _ hij
          by_cases hiv : i ∈ v
          · simp only [hiv, ↓reduceIte]
            have hnsub : ¬ v.erase i ⊆ s := fun h => hjs (h (mem_erase.mpr ⟨hij.symm, hjv⟩))
            rw [if_neg hnsub]
          · simp only [hiv, ↓reduceIte]
            have hnsub : ¬ insert i v ⊆ s := fun h => hjs (h (mem_insert_of_mem hjv))
            rw [if_neg hnsub]
        · intro h; exact (h (mem_univ j)).elim
      have hRHS_j : ∑ i ∈ univ.filter (fun i : Fin n => i ∉ s),
          (if v ⊆ insert i s then (-1 : ℤ) ^ (insert i s \ v).card else 0) =
          (-1 : ℤ) ^ (insert j s \ v).card := by
        rw [Finset.sum_eq_single j]
        · simp [hsub_ins]
        · intro i _ hij
          have hnsub : ¬ v ⊆ insert i s := fun h => by
            rcases mem_insert.mp (h hjv) with hji | hjs'
            · exact hij hji.symm
            · exact hjs hjs'
          rw [if_neg hnsub]
        · intro h; exact (h (mem_filter.mpr ⟨mem_univ j, hjs⟩)).elim
      rw [hLHS_j, hRHS_j, hsdiff_eq]
    · have hge2 : 2 ≤ (v \ s).card := by
        have hpos : 0 < (v \ s).card := card_pos.mpr hne
        omega
      have hLHS_0 : ∑ i : Fin n,
          (if (if i ∈ v then v.erase i else insert i v) ⊆ s then
            (-1 : ℤ) ^ (s \ (if i ∈ v then v.erase i else insert i v)).card else 0) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        by_cases hiv : i ∈ v
        · simp only [hiv, ↓reduceIte]
          have hnsub : ¬ v.erase i ⊆ s := by
            intro hsub
            have hsub2 : v \ s ⊆ {i} := by
              intro x hx
              rcases mem_sdiff.mp hx with ⟨hxv, hxs⟩
              rw [mem_singleton]
              by_contra hxi
              exact hxs (hsub (mem_erase.mpr ⟨hxi, hxv⟩))
            have := card_le_card hsub2
            simp at this; omega
          rw [if_neg hnsub]
        · simp only [hiv, ↓reduceIte]
          have hnsub : ¬ insert i v ⊆ s := fun h => hvs ((subset_insert i v).trans h)
          rw [if_neg hnsub]
      have hRHS_0 : ∑ i ∈ univ.filter (fun i : Fin n => i ∉ s),
          (if v ⊆ insert i s then (-1 : ℤ) ^ (insert i s \ v).card else 0) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        have hnsub : ¬ v ⊆ insert i s := by
          intro hsub
          have hsub2 : v \ s ⊆ {i} := by
            intro x hx
            rcases mem_sdiff.mp hx with ⟨hxv, hxs⟩
            rw [mem_singleton]
            exact (mem_insert.mp (hsub hxv)).resolve_right hxs
          have := card_le_card hsub2
          simp at this; omega
        rw [if_neg hnsub]
      rw [hLHS_0, hRHS_0]

lemma upperLap_mul_add_two (n : ℕ) :
    upperLap n * (upperLap n + 2 • (1 : Matrix (Vertex n) (Vertex n) ℤ)) =
      2 • sparseRemainder n := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    upperLap, sparseRemainder]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hst : s = t
  · subst hst
    rw [Finset.sum_eq_single s]
    · simp; ring
    · intro u _ hus
      by_cases h1 : s ⊆ u ∧ s.card + 1 = u.card
      · have h2 : ¬ (u ⊆ s ∧ u.card + 1 = s.card) := fun ⟨_, hc⟩ => by omega
        simp [hus.symm, hus, h1, h2]
      · simp [hus.symm, h1]
    · intro h; exact (h (mem_univ s)).elim
  · simp only [hst, ↓reduceIte]
    by_cases hsub : s ⊆ t
    · simp only [hsub, ↓reduceIte]
      by_cases h1 : s.card + 1 = t.card
      · simp only [h1, ↓reduceIte]
        rw [← add_sum_erase _ _ (mem_univ s)]
        rw [← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hst, mem_univ t⟩)]
        have hrest : ∑ u ∈ (univ.erase s).erase t,
            (if s = u then 2 * (s.card : ℤ) else if s ⊆ u ∧ t.card = u.card then -1 else 0) *
            ((if u = t then 2 * (u.card : ℤ) else if u ⊆ t ∧ u.card + 1 = t.card then -1 else 0) +
              2 * if u = t then 1 else 0) = 0 := by
          refine sum_eq_zero fun u hu => ?_
          have hut : u ≠ t := (mem_erase.mp hu).1
          have hus : u ≠ s := (mem_erase.mp (mem_erase.mp hu).2).1
          by_cases hsu : s ⊆ u ∧ t.card = u.card
          · simp [hus.symm, hut, hsu]
          · simp [hus.symm, hsu]
        rw [hrest, add_zero]
        have h1' : (t.card : ℤ) = (s.card : ℤ) + 1 := by exact_mod_cast h1.symm
        simp [hst, hsub, h1, h1']; ring
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s.card + 2 = t.card
        · simp only [h2, ↓reduceIte]
          have hterm : ∀ u : Vertex n,
              (if s = u then 2 * (s.card : ℤ) else if s ⊆ u ∧ s.card + 1 = u.card then -1 else 0) *
              ((if u = t then 2 * (u.card : ℤ) else if u ⊆ t ∧ u.card + 1 = t.card then -1 else 0) +
                2 * if u = t then 1 else 0) =
              if s ⊆ u ∧ u ⊆ t ∧ s.card + 1 = u.card then 1 else 0 := by
            intro u
            by_cases hsu : s = u
            · subst hsu
              have : ¬ (s.card + 1 = t.card) := h1
              simp [hst, this]
            · by_cases hut : u = t
              · subst hut
                simp [hsu, h1]
              · by_cases hc : s ⊆ u ∧ s.card + 1 = u.card
                · have huc : u.card + 1 = t.card := by omega
                  by_cases hu2 : u ⊆ t <;> simp [hsu, hut, hc, huc, hu2]
                · simp [hsu, hut, hc]; tauto
          simp_rw [hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have hcard2 : (t \ s).card = 2 := by rw [card_sdiff_of_subset hsub]; omega
          have hbij : (univ.filter fun u : Vertex n => s ⊆ u ∧ u ⊆ t ∧ s.card + 1 = u.card).card =
              (t \ s).card := by
            symm
            refine Finset.card_bij (fun i _ => insert i s) ?_ ?_ ?_
            · intro i hi
              rcases mem_sdiff.mp hi with ⟨hit, his⟩
              simp only [mem_filter, mem_univ, true_and]
              exact ⟨subset_insert i s, insert_subset_iff.mpr ⟨hit, hsub⟩,
                by rw [card_insert_of_notMem his]⟩
            · intro i hi j hj hEq
              have his : i ∉ s := (mem_sdiff.mp hi).2
              have : i ∈ insert j s := hEq ▸ mem_insert_self i s
              exact (mem_insert.mp this).resolve_right his
            · intro u hu
              simp only [mem_filter, mem_univ, true_and] at hu
              have h1u : (u \ s).card = 1 := by rw [card_sdiff_of_subset hu.1]; omega
              rcases card_eq_one.mp h1u with ⟨i, hi⟩
              have hiu : i ∈ u := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
              have his : i ∉ s := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).2
              refine ⟨i, mem_sdiff.mpr ⟨hu.2.1 hiu, his⟩, ?_⟩
              ext x; simp only [mem_insert]
              exact ⟨fun h => h.elim (· ▸ hiu) (fun hxs => hu.1 hxs), fun hxu =>
                if hxs : x ∈ s then Or.inr hxs
                else Or.inl (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hxu, hxs⟩))⟩
          rw [hbij, hcard2]; norm_num
        · simp only [h2, ↓reduceIte, mul_zero]
          refine sum_eq_zero fun u _ => ?_
          by_cases hsu : s = u
          · subst hsu; simp [hst, h1]
          · by_cases hut : u = t
            · subst hut; simp [hsu, h1]
            · by_cases hc : s ⊆ u ∧ s.card + 1 = u.card
              · have hnut : ¬ (u ⊆ t ∧ u.card + 1 = t.card) := fun ⟨_, huc⟩ => h2 (by omega)
                simp [hsu, hut, hc, hnut]
              · simp [hsu, hut, hc]
    · simp only [hsub, ↓reduceIte, mul_zero]
      refine sum_eq_zero fun u _ => ?_
      by_cases hsu : s = u
      · subst hsu; simp [hst, hsub]
      · by_cases hut : u = t
        · subst hut; simp [hsu, hsub]
        · by_cases hc : s ⊆ u ∧ s.card + 1 = u.card
          · have hnut : ¬ (u ⊆ t ∧ u.card + 1 = t.card) := fun ⟨hut', _⟩ => hsub (hc.1.trans hut')
            simp [hsu, hut, hc, hnut]
          · simp [hsu, hut, hc]

theorem clause2 (n : ℕ) :
    ∃ P : Matrix (Vertex n) (Vertex n) ℤ,
      IsUnit P.det ∧
        P * (laplacian n * (laplacian n + 2 • (1 : Matrix (Vertex n) (Vertex n) ℤ))) =
        (2 • sparseRemainder n) * P := by
  refine ⟨basisQ n, isUnit_det_basisQ n, ?_⟩
  have h1 := basisQ_mul_laplacian n
  have h2 := upperLap_mul_add_two n
  calc
    basisQ n * (laplacian n * (laplacian n + 2 • 1))
        = (basisQ n * laplacian n) * (laplacian n + 2 • 1) := by rw [Matrix.mul_assoc]
    _ = (upperLap n * basisQ n) * (laplacian n + 2 • 1) := by rw [h1]
    _ = upperLap n * (basisQ n * laplacian n + 2 • basisQ n) := by
          rw [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    _ = upperLap n * (upperLap n * basisQ n + 2 • basisQ n) := by rw [h1]
    _ = (upperLap n * (upperLap n + 2 • 1)) * basisQ n := by
          rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    _ = (2 • sparseRemainder n) * basisQ n := by rw [h2]


/-! ## Module SmithNF -/




/-! ### Part 1: Unimodular Equivalence and Existence of Smith Normal Form over `ℤ` -/

/-- Two square integer matrices are unimodularly equivalent with explicit inverses. -/
def UnimodEquiv {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ U Uinv V Vinv : Matrix (Fin m) (Fin m) ℤ,
    U * Uinv = 1 ∧ Uinv * U = 1 ∧ V * Vinv = 1 ∧ Vinv * V = 1 ∧ U * A * V = B

lemma unimodEquiv_refl {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : UnimodEquiv A A :=
  ⟨1, 1, 1, 1, Matrix.one_mul 1, Matrix.one_mul 1, Matrix.one_mul 1, Matrix.one_mul 1,
    by simp⟩

lemma unimodEquiv_trans {m : ℕ} {A B C : Matrix (Fin m) (Fin m) ℤ}
    (h1 : UnimodEquiv A B) (h2 : UnimodEquiv B C) : UnimodEquiv A C := by
  rcases h1 with ⟨U1, U1i, V1, V1i, hU1, hU1i, hV1, hV1i, hAB⟩
  rcases h2 with ⟨U2, U2i, V2, V2i, hU2, hU2i, hV2, hV2i, hBC⟩
  refine ⟨U2 * U1, U1i * U2i, V1 * V2, V2i * V1i, ?_, ?_, ?_, ?_, ?_⟩
  · calc (U2 * U1) * (U1i * U2i) = U2 * (U1 * U1i) * U2i := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hU1, Matrix.mul_one, hU2]
  · calc (U1i * U2i) * (U2 * U1) = U1i * (U2i * U2) * U1 := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hU2i, Matrix.mul_one, hU1i]
  · calc (V1 * V2) * (V2i * V1i) = V1 * (V2 * V2i) * V1i := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hV2, Matrix.mul_one, hV1]
  · calc (V2i * V1i) * (V1 * V2) = V2i * (V1i * V1) * V2 := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hV1i, Matrix.mul_one, hV2i]
  · calc (U2 * U1) * A * (V1 * V2) = U2 * (U1 * A * V1) * V2 := by simp [Matrix.mul_assoc]
      _ = C := by rw [hAB, hBC]

lemma unimodEquiv_left {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ}
    (U Uinv : Matrix (Fin m) (Fin m) ℤ) (h1 : U * Uinv = 1) (h2 : Uinv * U = 1) :
    UnimodEquiv A (U * A) :=
  ⟨U, Uinv, 1, 1, h1, h2, Matrix.one_mul 1, Matrix.one_mul 1, by simp⟩

lemma unimodEquiv_right {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ}
    (V Vinv : Matrix (Fin m) (Fin m) ℤ) (h1 : V * Vinv = 1) (h2 : Vinv * V = 1) :
    UnimodEquiv A (A * V) :=
  ⟨1, 1, V, Vinv, Matrix.one_mul 1, Matrix.one_mul 1, h1, h2, by simp⟩

/-- Permutation matrix for a permutation `σ`. -/
def permMat {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

lemma permMat_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    permMat σ * permMat τ = permMat (σ.trans τ) := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte, one_mul]
    rfl
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (mem_univ _)).elim

lemma permMat_one {m : ℕ} : permMat (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i j; simp only [permMat, Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Matrix.one_apply]; rfl

lemma permMat_mul_left {m : ℕ} (σ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) ℤ) :
    permMat σ * A = Matrix.of fun i j => A (σ i) j := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (mem_univ _)).elim

lemma permMat_mul_right {m : ℕ} (σ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) ℤ) :
    A * permMat σ = Matrix.of fun i j => A i (σ.symm j) := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro k _ hk
    have : σ k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact (h (mem_univ _)).elim

lemma unimodEquiv_swapRows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
    UnimodEquiv A (Matrix.of fun r c => A (Equiv.swap i j r) c) := by
  rw [← permMat_mul_left (Equiv.swap i j) A]
  refine unimodEquiv_left (permMat (Equiv.swap i j)) (permMat (Equiv.swap i j)) ?_ ?_
  · rw [permMat_mul]; convert permMat_one (m := m); ext x; simp
  · rw [permMat_mul]; convert permMat_one (m := m); ext x; simp

lemma unimodEquiv_swapCols {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
    UnimodEquiv A (Matrix.of fun r c => A r (Equiv.swap i j c)) := by
  have h : (Matrix.of fun r c => A r (Equiv.swap i j c)) = A * permMat (Equiv.swap i j) := by
    rw [permMat_mul_right]; ext r c; simp
  rw [h]
  refine unimodEquiv_right (permMat (Equiv.swap i j)) (permMat (Equiv.swap i j)) ?_ ?_
  · rw [permMat_mul]; convert permMat_one (m := m); ext x; simp
  · rw [permMat_mul]; convert permMat_one (m := m); ext x; simp

lemma unimodEquiv_negRow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    UnimodEquiv A (Matrix.of fun r c => if r = i then -A r c else A r c) := by
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal (fun r => if r = i then (-1 : ℤ) else 1)
  have hD : D * D = 1 := by
    ext r c
    simp only [D, diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; by_cases hri : r = i <;> simp [hri]
    · simp [hrc]
  have hDA : D * A = Matrix.of fun r c => if r = i then -A r c else A r c := by
    ext r c
    simp only [D, diagonal_mul, Matrix.of_apply]
    by_cases hri : r = i <;> simp [hri]
  rw [← hDA]
  exact unimodEquiv_left D D hD hD

/-- Transvection matrix `I + c * E_{i, j}` (`i ≠ j`). -/
def transv {m : ℕ} (i j : Fin m) (c : ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun r s => (if r = s then 1 else 0) + (if r = i ∧ s = j then c else 0)

lemma transv_mul_neg {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) :
    transv i j c * transv i j (-c) = 1 := by
  ext r s
  simp only [Matrix.mul_apply, transv, Matrix.of_apply, Matrix.one_apply]
  have hsum : ∀ k : Fin m,
      ((if r = k then (1 : ℤ) else 0) + (if r = i ∧ k = j then c else 0)) *
      ((if k = s then (1 : ℤ) else 0) + (if k = i ∧ s = j then -c else 0)) =
      (if r = k ∧ k = s then (1 : ℤ) else 0) +
      (if r = k ∧ k = i ∧ s = j then (-c : ℤ) else 0) +
      (if r = i ∧ k = j ∧ k = s then (c : ℤ) else 0) := by
    intro k
    by_cases h1 : r = k <;> by_cases h2 : k = s <;> by_cases h3 : r = i <;>
      by_cases h4 : k = j <;> by_cases h5 : k = i <;> by_cases h6 : s = j <;>
      simp_all
  simp_rw [hsum, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin m, if r = k ∧ k = s then (1 : ℤ) else 0) = if r = s then 1 else 0 := by
    by_cases hrs : r = s
    · rw [hrs, if_pos rfl, Finset.sum_eq_single s]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (mem_univ _)).elim
    · rw [if_neg hrs]
      refine sum_eq_zero fun k _ => ?_
      split_ifs with h
      · exact (hrs (h.1.trans h.2)).elim
      · rfl
  have s2 : (∑ k : Fin m, if r = k ∧ k = i ∧ s = j then (-c : ℤ) else 0) =
      if r = i ∧ s = j then -c else 0 := by
    by_cases h : r = i ∧ s = j
    · rw [if_pos h, Finset.sum_eq_single i]
      · simp [h.1, h.2]
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (mem_univ _)).elim
    · rw [if_neg h]
      refine sum_eq_zero fun k _ => ?_
      split_ifs with hk
      · exact (h ⟨hk.1.trans hk.2.1, hk.2.2⟩).elim
      · rfl
  have s3 : (∑ k : Fin m, if r = i ∧ k = j ∧ k = s then (c : ℤ) else 0) =
      if r = i ∧ s = j then c else 0 := by
    by_cases h : r = i ∧ s = j
    · rw [if_pos h, Finset.sum_eq_single j]
      · simp [h.1, h.2]
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (mem_univ _)).elim
    · rw [if_neg h]
      refine sum_eq_zero fun k _ => ?_
      split_ifs with hk
      · exact (h ⟨hk.1, hk.2.2.symm.trans hk.2.1⟩).elim
      · rfl
  rw [s1, s2, s3]
  by_cases h : r = i ∧ s = j <;> simp [h]

lemma transv_mul_left {m : ℕ} {i j : Fin m} (c : ℤ) (A : Matrix (Fin m) (Fin m) ℤ) :
    transv i j c * A = Matrix.of fun r s => if r = i then A i s + c * A j s else A r s := by
  ext r s
  simp only [Matrix.mul_apply, transv, Matrix.of_apply]
  have h1 : ∀ k : Fin m,
      ((if r = k then (1 : ℤ) else 0) + (if r = i ∧ k = j then c else 0)) * A k s =
      (if r = k then A k s else 0) + (if r = i ∧ k = j then c * A k s else 0) := by
    intro k; split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin m, if r = k then A k s else 0) = A r s := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (mem_univ _)).elim
  have s2 : (∑ k : Fin m, if r = i ∧ k = j then c * A k s else 0) =
      if r = i then c * A j s else 0 := by
    by_cases hri : r = i
    · rw [if_pos hri, Finset.sum_eq_single j]
      · simp [hri]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (mem_univ _)).elim
    · simp [hri]
  rw [s1, s2]
  by_cases hri : r = i <;> simp [hri]

lemma unimodEquiv_addRow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) {i j : Fin m}
    (hij : i ≠ j) (c : ℤ) :
    UnimodEquiv A (Matrix.of fun r s => if r = i then A i s + c * A j s else A r s) := by
  rw [← transv_mul_left c A]
  refine unimodEquiv_left (transv i j c) (transv i j (-c)) (transv_mul_neg hij c) ?_
  simpa using transv_mul_neg hij (-c)

/-- 2×2 unimodular block matrix on rows/cols `i, j` (`i ≠ j`): `[[a, b], [c, d]]`. -/
def twoByTwo {m : ℕ} (i j : Fin m) (a b c d : ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun r s =>
    if r = i then (if s = i then a else if s = j then b else 0)
    else if r = j then (if s = i then c else if s = j then d else 0)
    else if r = s then 1 else 0

lemma twoByTwo_mul {m : ℕ} {i j : Fin m} (hij : i ≠ j) (a b c d a' b' c' d' : ℤ) :
    twoByTwo i j a b c d * twoByTwo i j a' b' c' d' =
      twoByTwo i j (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext r s
  simp only [Matrix.mul_apply, twoByTwo, Matrix.of_apply]
  by_cases hri : r = i
  · simp only [hri, ↓reduceIte]
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
    have h0 : ∑ k ∈ (univ.erase i).erase j,
        (if k = i then a else if k = j then b else 0) *
        (if k = i then (if s = i then a' else if s = j then b' else 0)
         else if k = j then (if s = i then c' else if s = j then d' else 0)
         else if k = s then 1 else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [h0, add_zero]
    by_cases hsi : s = i
    · simp [hij.symm, hsi]
    · by_cases hsj : s = j
      · simp [hij.symm, hsj]
      · simp [hij.symm, hsi, hsj]
  · by_cases hrj : r = j
    · simp only [hrj, hij.symm, ↓reduceIte]
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
      have h0 : ∑ k ∈ (univ.erase i).erase j,
          (if k = i then c else if k = j then d else 0) *
          (if k = i then (if s = i then a' else if s = j then b' else 0)
           else if k = j then (if s = i then c' else if s = j then d' else 0)
           else if k = s then 1 else 0) = 0 := by
        refine sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (mem_erase.mp hk).1
        have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [h0, add_zero]
      by_cases hsi : s = i
      · simp [hij.symm, hsi]
      · by_cases hsj : s = j
        · simp [hij.symm, hsj]
        · simp [hij.symm, hsi, hsj]
    · simp only [hri, hrj, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [hri, hrj]
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact (h (mem_univ r)).elim

lemma twoByTwo_one {m : ℕ} {i j : Fin m} (hij : i ≠ j) : twoByTwo i j 1 0 0 1 = 1 := by
  ext r s
  simp only [twoByTwo, Matrix.of_apply, Matrix.one_apply]
  by_cases hri : r = i
  · rw [if_pos hri, hri]
    by_cases hsi : s = i
    · simp [hsi]
    · by_cases hsj : s = j
      · simp [hsj, hij, hij.symm]
      · simp [hsi, hsj, Ne.symm hsi]
  · by_cases hrj : r = j
    · rw [if_neg hri, if_pos hrj, hrj]
      by_cases hsi : s = i
      · simp [hsi, hij.symm]
      · by_cases hsj : s = j
        · simp [hsj, hij.symm]
        · simp [hsi, hsj, Ne.symm hsj]
    · rw [if_neg hri, if_neg hrj]

lemma twoByTwo_mul_left_apply {m : ℕ} {i j : Fin m} (hij : i ≠ j) (a b c d : ℤ)
    (A : Matrix (Fin m) (Fin m) ℤ) (s : Fin m) :
    (twoByTwo i j a b c d * A) i s = a * A i s + b * A j s := by
  simp only [Matrix.mul_apply, twoByTwo, Matrix.of_apply, ↓reduceIte]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have h0 : ∑ k ∈ (univ.erase i).erase j,
      (if k = i then a else if k = j then b else 0) * A k s = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    simp [hki, hkj]
  rw [h0, add_zero]
  simp [hij.symm]

lemma twoByTwo_mul_right_apply {m : ℕ} {i j : Fin m} (hij : i ≠ j) (a b c d : ℤ)
    (A : Matrix (Fin m) (Fin m) ℤ) (r : Fin m) :
    (A * twoByTwo i j a b c d) r i = a * A r i + c * A r j := by
  simp only [Matrix.mul_apply, twoByTwo, Matrix.of_apply]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have h0 : ∑ k ∈ (univ.erase i).erase j,
      A r k * (if k = i then a else if k = j then c else if k = i then 1 else 0) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    simp [hki, hkj]
  simp only [↓reduceIte]
  rw [h0, add_zero]
  simp [hij.symm]; ring

lemma unimodEquiv_twoByTwo_left {m : ℕ} {i j : Fin m} (hij : i ≠ j) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (A : Matrix (Fin m) (Fin m) ℤ) :
    UnimodEquiv A (twoByTwo i j a b c d * A) := by
  refine unimodEquiv_left (twoByTwo i j a b c d) (twoByTwo i j d (-b) (-c) a) ?_ ?_
  · rw [twoByTwo_mul hij]
    have h1 : a * d + b * -c = 1 := by linarith
    have h2 : a * -b + b * a = 0 := by ring
    have h3 : c * d + d * -c = 0 := by ring
    have h4 : c * -b + d * a = 1 := by linarith
    rw [h1, h2, h3, h4, twoByTwo_one hij]
  · rw [twoByTwo_mul hij]
    have h1 : d * a + -b * c = 1 := by linarith
    have h2 : d * b + -b * d = 0 := by ring
    have h3 : -c * a + a * c = 0 := by ring
    have h4 : -c * b + a * d = 1 := by linarith
    rw [h1, h2, h3, h4, twoByTwo_one hij]

lemma unimodEquiv_twoByTwo_right {m : ℕ} {i j : Fin m} (hij : i ≠ j) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (A : Matrix (Fin m) (Fin m) ℤ) :
    UnimodEquiv A (A * twoByTwo i j a b c d) := by
  refine unimodEquiv_right (twoByTwo i j a b c d) (twoByTwo i j d (-b) (-c) a) ?_ ?_
  · rw [twoByTwo_mul hij]
    have h1 : a * d + b * -c = 1 := by linarith
    have h2 : a * -b + b * a = 0 := by ring
    have h3 : c * d + d * -c = 0 := by ring
    have h4 : c * -b + d * a = 1 := by linarith
    rw [h1, h2, h3, h4, twoByTwo_one hij]
  · rw [twoByTwo_mul hij]
    have h1 : d * a + -b * c = 1 := by linarith
    have h2 : d * b + -b * d = 0 := by ring
    have h3 : -c * a + a * c = 0 := by ring
    have h4 : -c * b + a * d = 1 := by linarith
    rw [h1, h2, h3, h4, twoByTwo_one hij]

/-- Lower-triangular column-0 elimination matrix. -/
def col0Mat {m : ℕ} (q : Fin m → ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun r s => (if r = s then 1 else 0) + Fin.cases 0 (fun i => if s = 0 then q i else 0) r

lemma col0Mat_mul {m : ℕ} (q1 q2 : Fin m → ℤ) :
    col0Mat q1 * col0Mat q2 = col0Mat (fun i => q1 i + q2 i) := by
  ext r s
  simp only [Matrix.mul_apply, col0Mat, Matrix.of_apply]
  refine Fin.cases ?_ ?_ r
  · simp only [Fin.cases_zero, add_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (mem_univ _)).elim
  · intro i
    simp only [Fin.cases_succ]
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin (m + 1)))]
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨Fin.succ_ne_zero i, mem_univ i.succ⟩)]
    have h0 : ∑ k ∈ (univ.erase (0 : Fin (m + 1))).erase i.succ,
        ((if i.succ = k then (1 : ℤ) else 0) + (if k = 0 then q1 i else 0)) *
        ((if k = s then (1 : ℤ) else 0) +
          Fin.cases 0 (fun j => if s = 0 then q2 j else 0) k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hki : k ≠ i.succ := (mem_erase.mp hk).1
      have hk0 : k ≠ 0 := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [hki.symm, hk0]
    rw [h0, add_zero]
    by_cases hs0 : s = 0
    · subst hs0; simp [Fin.succ_ne_zero]
    · simp [hs0, Ne.symm hs0, Fin.succ_ne_zero]

lemma col0Mat_zero {m : ℕ} : col0Mat (0 : Fin m → ℤ) = 1 := by
  ext r s
  simp only [col0Mat, Matrix.of_apply, Matrix.one_apply, Pi.zero_apply]
  refine Fin.cases (by simp) (fun i => by simp) r

/-- Eliminate all entries below `(0, 0)` when `A 0 0` divides them. -/
lemma elim_col0 {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hdiv : ∀ i : Fin m, A 0 0 ∣ A i.succ 0) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      UnimodEquiv A B ∧ B 0 0 = A 0 0 ∧ (∀ j, B 0 j = A 0 j) ∧ (∀ i : Fin m, B i.succ 0 = 0) := by
  let q : Fin m → ℤ := fun i => -(A i.succ 0 / A 0 0)
  have h1 : col0Mat q * col0Mat (-q) = 1 := by
    rw [col0Mat_mul]; convert col0Mat_zero (m := m); simp
  have h2 : col0Mat (-q) * col0Mat q = 1 := by
    rw [col0Mat_mul]; convert col0Mat_zero (m := m); simp
  refine ⟨col0Mat q * A, unimodEquiv_left (col0Mat q) (col0Mat (-q)) h1 h2, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, col0Mat, Matrix.of_apply, Fin.cases_zero, add_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (mem_univ _)).elim
  · intro j
    simp only [Matrix.mul_apply, col0Mat, Matrix.of_apply, Fin.cases_zero, add_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (mem_univ _)).elim
  · intro i
    simp only [Matrix.mul_apply, col0Mat, Matrix.of_apply, Fin.cases_succ]
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin (m + 1)))]
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨Fin.succ_ne_zero i, mem_univ i.succ⟩)]
    have h0 : ∑ k ∈ (univ.erase (0 : Fin (m + 1))).erase i.succ,
        ((if i.succ = k then (1 : ℤ) else 0) + (if k = 0 then q i else 0)) * A k 0 = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hki : k ≠ i.succ := (mem_erase.mp hk).1
      have hk0 : k ≠ 0 := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [hki.symm, hk0]
    rw [h0, add_zero]
    simp only [Fin.succ_ne_zero, ↓reduceIte, zero_add, add_zero, one_mul, q]
    have hd := Int.mul_ediv_cancel' (hdiv i)
    linarith

/-- Upper-triangular row-0 elimination matrix. -/
def row0Mat {m : ℕ} (q : Fin m → ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun r s => (if r = s then 1 else 0) + Fin.cases 0 (fun j => if r = 0 then q j else 0) s

lemma row0Mat_mul {m : ℕ} (q1 q2 : Fin m → ℤ) :
    row0Mat q1 * row0Mat q2 = row0Mat (fun j => q1 j + q2 j) := by
  ext r s
  simp only [Matrix.mul_apply, row0Mat, Matrix.of_apply]
  refine Fin.cases ?_ ?_ s
  · simp only [Fin.cases_zero, add_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (mem_univ _)).elim
  · intro j
    simp only [Fin.cases_succ]
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin (m + 1)))]
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_univ j.succ⟩)]
    have h0 : ∑ k ∈ (univ.erase (0 : Fin (m + 1))).erase j.succ,
        ((if r = k then (1 : ℤ) else 0) + Fin.cases 0 (fun t => if r = 0 then q1 t else 0) k) *
        ((if k = j.succ then (1 : ℤ) else 0) + (if k = 0 then q2 j else 0)) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j.succ := (mem_erase.mp hk).1
      have hk0 : k ≠ 0 := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [hkj, hk0]
    rw [h0, add_zero]
    by_cases hr0 : r = 0
    · subst hr0; simp [Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]; ring
    · simp [hr0, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]

lemma row0Mat_zero {m : ℕ} : row0Mat (0 : Fin m → ℤ) = 1 := by
  ext r s
  simp only [row0Mat, Matrix.of_apply, Matrix.one_apply, Pi.zero_apply]
  refine Fin.cases (by simp) (fun j => by simp) s

/-- Eliminate all entries right of `(0, 0)` when column 0 below row 0 is already 0. -/
lemma elim_row0 {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hcol : ∀ i : Fin m, A i.succ 0 = 0) (hdiv : ∀ j : Fin m, A 0 0 ∣ A 0 j.succ) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      UnimodEquiv A B ∧ B 0 0 = A 0 0 ∧ (∀ i : Fin m, B i.succ 0 = 0) ∧
        (∀ j : Fin m, B 0 j.succ = 0) := by
  let q : Fin m → ℤ := fun j => -(A 0 j.succ / A 0 0)
  have h1 : row0Mat q * row0Mat (-q) = 1 := by
    rw [row0Mat_mul]; convert row0Mat_zero (m := m); simp
  have h2 : row0Mat (-q) * row0Mat q = 1 := by
    rw [row0Mat_mul]; convert row0Mat_zero (m := m); simp
  refine ⟨A * row0Mat q, unimodEquiv_right (row0Mat q) (row0Mat (-q)) h1 h2, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, row0Mat, Matrix.of_apply, Fin.cases_zero, add_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (mem_univ _)).elim
  · intro i
    simp only [Matrix.mul_apply, row0Mat, Matrix.of_apply, Fin.cases_zero, add_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [hcol i]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (mem_univ _)).elim
  · intro j
    simp only [Matrix.mul_apply, row0Mat, Matrix.of_apply, Fin.cases_succ]
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin (m + 1)))]
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_univ j.succ⟩)]
    have h0 : ∑ k ∈ (univ.erase (0 : Fin (m + 1))).erase j.succ,
        A 0 k * ((if k = j.succ then (1 : ℤ) else 0) + (if k = 0 then q j else 0)) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j.succ := (mem_erase.mp hk).1
      have hk0 : k ≠ 0 := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [hkj, hk0]
    rw [h0, add_zero]
    simp only [Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, ↓reduceIte, zero_add, add_zero, mul_one, q]
    have hd := Int.mul_ediv_cancel' (hdiv j)
    linarith

/-- Core descent lemma: given `0 < A 0 0`, reduce to a unimodularly equivalent `B` with `0 < B 0 0`,
`B 0 0 ∣ B i j` for all `i, j`, and zeros along row 0 and col 0 outside `(0, 0)`. -/
lemma smith_pivot_step {m : ℕ} :
    ∀ k : ℕ, ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      0 < A 0 0 → (A 0 0).natAbs = k →
      ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        UnimodEquiv A B ∧ 0 < B 0 0 ∧ (∀ i j, B 0 0 ∣ B i j) ∧
          (∀ i : Fin m, B i.succ 0 = 0) ∧ (∀ j : Fin m, B 0 j.succ = 0) := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih A hpos hnat
  by_cases hcol : ∀ i : Fin m, A 0 0 ∣ A i.succ 0
  · by_cases hrow : ∀ j : Fin m, A 0 0 ∣ A 0 j.succ
    · rcases elim_col0 A hcol with ⟨A1, hA1, hA100, hA1row, hA1col⟩
      have hrow1 : ∀ j : Fin m, A1 0 0 ∣ A1 0 j.succ := by
        intro j; rw [hA100, hA1row]; exact hrow j
      rcases elim_row0 A1 hA1col hrow1 with ⟨A2, hA2, hA200, hA2col, hA2row⟩
      by_cases hall : ∀ (i j : Fin m), A2 0 0 ∣ A2 i.succ j.succ
      · refine ⟨A2, unimodEquiv_trans hA1 hA2, hA200 ▸ hA100 ▸ hpos, ?_, hA2col, hA2row⟩
        intro r s
        refine Fin.cases ?_ ?_ r
        · refine Fin.cases (dvd_refl _) ?_ s
          intro j; rw [hA2row j]; exact dvd_zero _
        · intro i
          refine Fin.cases ?_ ?_ s
          · rw [hA2col i]; exact dvd_zero _
          · intro j; exact hall i j
      · push Not at hall
        rcases hall with ⟨i, j, hndiv⟩
        let A3 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
          Matrix.of fun r s => if r = 0 then A2 0 s + 1 * A2 i.succ s else A2 r s
        have hA3 : UnimodEquiv A2 A3 := unimodEquiv_addRow A2 (Fin.succ_ne_zero i).symm 1
        have hA300 : A3 0 0 = A2 0 0 := by simp [A3, hA2col i]
        have hA30j : A3 0 j.succ = A2 i.succ j.succ := by simp [A3, hA2row j]
        let a := A3 0 0
        let b := A3 0 j.succ
        let g : ℤ := (Int.gcd a b : ℤ)
        have ha_pos : 0 < a := by dsimp only [a]; rw [hA300, hA200, hA100]; exact hpos
        have hg_pos : 0 < g := by
          have : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b (ne_of_gt ha_pos)
          dsimp only [g]; exact_mod_cast this
        have hga : g ∣ a := Int.gcd_dvd_left a b
        have hgb : g ∣ b := Int.gcd_dvd_right a b
        let x := Int.gcdA a b
        let y := Int.gcdB a b
        have hbez : a * x + b * y = g := by have := Int.gcd_eq_gcd_ab a b; linarith
        let u := a / g
        let v := b / g
        have hu : g * u = a := Int.mul_ediv_cancel' hga
        have hv : g * v = b := Int.mul_ediv_cancel' hgb
        have hdet : x * u - (-v) * y = 1 := by
          apply mul_left_cancel₀ (ne_of_gt hg_pos)
          calc g * (x * u - -v * y) = (g * u) * x + (g * v) * y := by ring
            _ = a * x + b * y := by rw [hu, hv]
            _ = g * 1 := by rw [hbez, mul_one]
        let A4 := A3 * twoByTwo (0 : Fin (m + 1)) j.succ x (-v) y u
        have hA4 : UnimodEquiv A3 A4 := unimodEquiv_twoByTwo_right (Fin.succ_ne_zero j).symm hdet A3
        have hA400 : A4 0 0 = g := by
          dsimp only [A4]
          rw [twoByTwo_mul_right_apply (Fin.succ_ne_zero j).symm]
          dsimp only [a, b] at hbez ⊢
          linarith
        have hlt : (A4 0 0).natAbs < k := by
          rw [hA400]
          have hle : Int.gcd a b ≤ a.natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt ha_pos)) (Int.gcd_dvd_natAbs_left a b)
          have hne : Int.gcd a b ≠ a.natAbs := by
            intro heq
            have h1 : g = a := by dsimp only [g]; rw [heq, Int.natAbs_of_nonneg (le_of_lt ha_pos)]
            rw [h1] at hgb
            dsimp only [a, b] at hgb
            rw [hA300, hA30j] at hgb
            exact hndiv hgb
          have ha_nat : a.natAbs = k := by dsimp only [a]; rw [hA300, hA200, hA100]; exact hnat
          have : g.natAbs = Int.gcd a b := Int.natAbs_natCast _
          rw [this]; omega
        rcases ih (A4 0 0).natAbs hlt A4 (hA400 ▸ hg_pos) rfl with ⟨B, hB, hBpos, hBdiv, hBcol, hBrow⟩
        exact ⟨B, unimodEquiv_trans hA1 (unimodEquiv_trans hA2 (unimodEquiv_trans hA3 (unimodEquiv_trans hA4 hB))),
          hBpos, hBdiv, hBcol, hBrow⟩
    · push Not at hrow
      rcases hrow with ⟨j, hndiv⟩
      let a := A 0 0
      let b := A 0 j.succ
      let g : ℤ := (Int.gcd a b : ℤ)
      have hg_pos : 0 < g := by
        have : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b (ne_of_gt hpos)
        dsimp only [g]; exact_mod_cast this
      have hga : g ∣ a := Int.gcd_dvd_left a b
      have hgb : g ∣ b := Int.gcd_dvd_right a b
      let x := Int.gcdA a b
      let y := Int.gcdB a b
      have hbez : a * x + b * y = g := by have := Int.gcd_eq_gcd_ab a b; linarith
      let u := a / g
      let v := b / g
      have hu : g * u = a := Int.mul_ediv_cancel' hga
      have hv : g * v = b := Int.mul_ediv_cancel' hgb
      have hdet : x * u - (-v) * y = 1 := by
        apply mul_left_cancel₀ (ne_of_gt hg_pos)
        calc g * (x * u - -v * y) = (g * u) * x + (g * v) * y := by ring
          _ = a * x + b * y := by rw [hu, hv]
          _ = g * 1 := by rw [hbez, mul_one]
      let A1 := A * twoByTwo (0 : Fin (m + 1)) j.succ x (-v) y u
      have hA1 : UnimodEquiv A A1 := unimodEquiv_twoByTwo_right (Fin.succ_ne_zero j).symm hdet A
      have hA100 : A1 0 0 = g := by
        dsimp only [A1]
        rw [twoByTwo_mul_right_apply (Fin.succ_ne_zero j).symm]
        dsimp only [a, b] at hbez ⊢
        linarith
      have hlt : (A1 0 0).natAbs < k := by
        rw [hA100]
        have hle : Int.gcd a b ≤ a.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt hpos)) (Int.gcd_dvd_natAbs_left a b)
        have hne : Int.gcd a b ≠ a.natAbs := by
          intro heq
          have h1 : g = a := by dsimp only [g]; rw [heq, Int.natAbs_of_nonneg (le_of_lt hpos)]
          rw [h1] at hgb; exact hndiv hgb
        have : g.natAbs = Int.gcd a b := Int.natAbs_natCast _
        rw [this]; omega
      rcases ih (A1 0 0).natAbs hlt A1 (hA100 ▸ hg_pos) rfl with ⟨B, hB, hBpos, hBdiv, hBcol, hBrow⟩
      exact ⟨B, unimodEquiv_trans hA1 hB, hBpos, hBdiv, hBcol, hBrow⟩
  · push Not at hcol
    rcases hcol with ⟨i, hndiv⟩
    let a := A 0 0
    let b := A i.succ 0
    let g : ℤ := (Int.gcd a b : ℤ)
    have hg_pos : 0 < g := by
      have : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b (ne_of_gt hpos)
      dsimp only [g]; exact_mod_cast this
    have hga : g ∣ a := Int.gcd_dvd_left a b
    have hgb : g ∣ b := Int.gcd_dvd_right a b
    let x := Int.gcdA a b
    let y := Int.gcdB a b
    have hbez : a * x + b * y = g := by have := Int.gcd_eq_gcd_ab a b; linarith
    let u := a / g
    let v := b / g
    have hu : g * u = a := Int.mul_ediv_cancel' hga
    have hv : g * v = b := Int.mul_ediv_cancel' hgb
    have hdet : x * u - y * (-v) = 1 := by
      apply mul_left_cancel₀ (ne_of_gt hg_pos)
      calc g * (x * u - y * -v) = (g * u) * x + (g * v) * y := by ring
        _ = a * x + b * y := by rw [hu, hv]
        _ = g * 1 := by rw [hbez, mul_one]
    let A1 := twoByTwo (0 : Fin (m + 1)) i.succ x y (-v) u * A
    have hA1 : UnimodEquiv A A1 := unimodEquiv_twoByTwo_left (Fin.succ_ne_zero i).symm hdet A
    have hA100 : A1 0 0 = g := by
      dsimp only [A1]
      rw [twoByTwo_mul_left_apply (Fin.succ_ne_zero i).symm]
      dsimp only [a, b] at hbez ⊢
      linarith
    have hlt : (A1 0 0).natAbs < k := by
      rw [hA100]
      have hle : Int.gcd a b ≤ a.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt hpos)) (Int.gcd_dvd_natAbs_left a b)
      have hne : Int.gcd a b ≠ a.natAbs := by
        intro heq
        have h1 : g = a := by dsimp only [g]; rw [heq, Int.natAbs_of_nonneg (le_of_lt hpos)]
        rw [h1] at hgb; exact hndiv hgb
      have : g.natAbs = Int.gcd a b := Int.natAbs_natCast _
      rw [this]; omega
    rcases ih (A1 0 0).natAbs hlt A1 (hA100 ▸ hg_pos) rfl with ⟨B, hB, hBpos, hBdiv, hBcol, hBrow⟩
    exact ⟨B, unimodEquiv_trans hA1 hB, hBpos, hBdiv, hBcol, hBrow⟩

/-- Lift a `Fin m` matrix `M` to `Fin (m + 1)` by putting `1` at `(0, 0)` and `M` on `succ × succ`. -/
def liftSucc {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun r s =>
    Fin.cases (Fin.cases 1 (fun _ => 0) s) (fun i => Fin.cases 0 (fun j => M i j) s) r

lemma liftSucc_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    liftSucc A * liftSucc B = liftSucc (A * B) := by
  ext r s
  simp only [Matrix.mul_apply, liftSucc, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ s
  · simp
  · intro j; simp
  · intro i; simp
  · intro i j; simp

lemma liftSucc_one {m : ℕ} : liftSucc (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
  ext r s
  refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ s
  · simp [liftSucc]
  · intro j; simp [liftSucc, (Fin.succ_ne_zero j).symm]
  · intro i; simp [liftSucc, Fin.succ_ne_zero i]
  · intro i j; simp [liftSucc, Matrix.one_apply]

lemma exists_smith_fin :
    ∀ m : ℕ, ∀ A : Matrix (Fin m) (Fin m) ℤ,
      ∃ d : Fin m → ℤ, (∀ i, 0 ≤ d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
        UnimodEquiv A (Matrix.diagonal d) := by
  intro m
  induction m with
  | zero =>
    intro A
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    have h : A = Matrix.diagonal Fin.elim0 := by ext i; exact Fin.elim0 i
    rw [h]; exact unimodEquiv_refl _
  | succ m ih =>
    intro A
    by_cases h0 : A = 0
    · refine ⟨0, fun _ => le_refl 0, fun _ _ _ => dvd_refl 0, ?_⟩
      have hd : Matrix.diagonal (0 : Fin (m + 1) → ℤ) = 0 := by ext i j; simp [diagonal_apply]
      rw [h0, hd]; exact unimodEquiv_refl 0
    · have hex : ∃ r0 c0 : Fin (m + 1), A r0 c0 ≠ 0 := by
        by_contra hall; push Not at hall
        exact h0 (by ext r c; exact hall r c)
      rcases hex with ⟨r0, c0, hne⟩
      let A1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun r c => A (Equiv.swap 0 r0 r) c
      let A2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun r c => A1 r (Equiv.swap 0 c0 c)
      have hA1 : UnimodEquiv A A1 := unimodEquiv_swapRows A 0 r0
      have hA2 : UnimodEquiv A1 A2 := unimodEquiv_swapCols A1 0 c0
      have hA200 : A2 0 0 ≠ 0 := by simpa [A2, A1] using hne
      have hpos_step : ∃ A3 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
          UnimodEquiv A2 A3 ∧ 0 < A3 0 0 := by
        rcases lt_or_gt_of_ne hA200 with hlt | hgt
        · exact ⟨Matrix.of fun r c => if r = 0 then -A2 r c else A2 r c,
            unimodEquiv_negRow A2 0, by simp; omega⟩
        · exact ⟨A2, unimodEquiv_refl A2, hgt⟩
      rcases hpos_step with ⟨A3, hA3, hA3pos⟩
      rcases smith_pivot_step (A3 0 0).natAbs A3 hA3pos rfl with
        ⟨B, hB, hBpos, hBdiv, hBcol, hBrow⟩
      let C : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => B i.succ j.succ
      rcases ih C with ⟨d', hd'0, hd'div, U, Ui, V, Vi, hU, hUi, hV, hVi, hUCV⟩
      have hB0_dvd_d' : ∀ i : Fin m, B 0 0 ∣ d' i := by
        intro i
        have hdi : d' i = (U * C * V) i i := by rw [hUCV]; simp
        rw [hdi]
        simp only [Matrix.mul_apply, C, Matrix.of_apply]
        refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
        refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hBdiv l.succ k.succ) _
      have hEq : liftSucc U * B * liftSucc V = Matrix.diagonal (Fin.cons (B 0 0) d') := by
        ext r s
        simp only [Matrix.mul_apply, liftSucc, Matrix.of_apply, diagonal_apply]
        rw [Fin.sum_univ_succ]
        refine Fin.cases ?_ ?_ r
        · refine Fin.cases ?_ ?_ s
          · simp only [Fin.cases_zero, Fin.cons_zero, ↓reduceIte, mul_one]
            rw [Fin.sum_univ_succ]; simp
          · intro j
            simp only [Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte,
              mul_zero, zero_add]
            refine sum_eq_zero fun k _ => ?_
            rw [Fin.sum_univ_succ]
            simp [hBrow]
        · intro i
          refine Fin.cases ?_ ?_ s
          · simp only [Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero i, ↓reduceIte,
              mul_zero, mul_one, sum_const_zero, add_zero]
            rw [Fin.sum_univ_succ]
            simp [hBcol]
          · intro j
            simp only [Fin.cases_zero, Fin.cases_succ, Fin.succ_inj, Fin.cons_succ,
              mul_zero, zero_add]
            have hgoal : ∑ k : Fin m, (∑ l : Fin (m + 1),
                (Fin.cases 0 (fun t => U i t) l) * B l k.succ) * V k j =
                (U * C * V) i j := by
              simp only [Matrix.mul_apply, C, Matrix.of_apply]
              refine sum_congr rfl fun k _ => ?_
              congr 1
              rw [Fin.sum_univ_succ]
              simp
            rw [hgoal, hUCV, diagonal_apply]
      have hBU : UnimodEquiv B (Matrix.diagonal (Fin.cons (B 0 0) d')) :=
        ⟨liftSucc U, liftSucc Ui, liftSucc V, liftSucc Vi,
          by rw [liftSucc_mul, hU, liftSucc_one],
          by rw [liftSucc_mul, hUi, liftSucc_one],
          by rw [liftSucc_mul, hV, liftSucc_one],
          by rw [liftSucc_mul, hVi, liftSucc_one],
          hEq⟩
      refine ⟨Fin.cons (B 0 0) d', ?_, ?_,
        unimodEquiv_trans hA1 (unimodEquiv_trans hA2 (unimodEquiv_trans hA3 (unimodEquiv_trans hB hBU)))⟩
      · intro r; refine Fin.cases (le_of_lt hBpos) hd'0 r
      · intro r s
        refine Fin.cases ?_ ?_ r
        · refine Fin.cases (fun _ => dvd_refl _) (fun j _ => hB0_dvd_d' j) s
        · intro i
          refine Fin.cases (fun h => by simp at h) (fun j h => hd'div i j (by simpa using h)) s

/-- Every square integer matrix over any `Fintype` has a `SmithDiagonal`. -/
theorem exists_smithDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : Fintype.card ι = m) (L : Matrix ι ι ℤ) :
    ∃ d : Fin m → ℤ, SmithDiagonal L d := by
  let e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j : Fin m => L (e i) (e j))
  rcases exists_smith_fin m A with ⟨d, hd0, hddiv, U, Ui, V, Vi, hU, _, hV, _, hUAV⟩
  refine ⟨d, hd0, hddiv, e, U, V, ?_, ?_, hUAV⟩
  · refine isUnit_iff_exists_inv.mpr ⟨Ui.det, ?_⟩
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  · refine isUnit_iff_exists_inv.mpr ⟨Vi.det, ?_⟩
    rw [← Matrix.det_mul, hV, Matrix.det_one]

/-! ### Part 2: `ZMod (p ^ r)` Kernel Cardinality Invariance and Multiplicity Extraction -/

/-- Number of solutions `x : ι → ZMod N` to `A *ᵥ x = 0`. -/
noncomputable def kerCard {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (A : Matrix ι ι (ZMod N)) : ℕ :=
  Nat.card {x : ι → ZMod N // A.mulVec x = 0}

/-- Matrix equivalence over `ZMod N` with explicit inverses. -/
def ZModEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {N : ℕ} (A : Matrix ι ι (ZMod N)) (B : Matrix κ κ (ZMod N)) : Prop :=
  ∃ (e : ι ≃ κ) (U Uinv V Vinv : Matrix κ κ (ZMod N)),
    U * Uinv = 1 ∧ Uinv * U = 1 ∧ V * Vinv = 1 ∧ Vinv * V = 1 ∧
      U * (Matrix.of fun i j => A (e.symm i) (e.symm j)) * V = B

lemma kerCard_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ} [NeZero N]
    (e : ι ≃ κ) (A : Matrix ι ι (ZMod N)) :
    kerCard (Matrix.of fun i j => A (e.symm i) (e.symm j)) = kerCard A := by
  unfold kerCard
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨x, hx⟩ => ⟨fun i => x (e i), ?_⟩
      invFun := fun ⟨y, hy⟩ => ⟨fun k => y (e.symm k), ?_⟩
      left_inv := fun ⟨x, _⟩ => by ext k; simp
      right_inv := fun ⟨y, _⟩ => by ext i; simp }
  · ext i
    have h := congr_fun hx (e i)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Equiv.symm_apply_apply] at h ⊢
    rw [← Equiv.sum_comp e (fun k => A i (e.symm k) * x k)] at h
    simpa using h
  · ext k
    have h := congr_fun hy (e.symm k)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h ⊢
    rw [← h]
    exact Equiv.sum_comp e.symm (fun i => A (e.symm k) i * y i)

lemma kerCard_mul_units {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ} [NeZero N]
    (A U Uinv V Vinv : Matrix κ κ (ZMod N))
    (_hU : U * Uinv = 1) (hUi : Uinv * U = 1)
    (hV : V * Vinv = 1) (hVi : Vinv * V = 1) :
    kerCard (U * A * V) = kerCard A := by
  unfold kerCard
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨x, hx⟩ => ⟨V.mulVec x, ?_⟩
      invFun := fun ⟨y, hy⟩ => ⟨Vinv.mulVec y, ?_⟩
      left_inv := fun ⟨x, _⟩ => by ext i; simp [Matrix.mulVec_mulVec, hVi]
      right_inv := fun ⟨y, _⟩ => by ext i; simp [Matrix.mulVec_mulVec, hV] }
  · have h1 : U.mulVec (A.mulVec (V.mulVec x)) = 0 := by
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hx
    calc A.mulVec (V.mulVec x)
        = (Uinv * U).mulVec (A.mulVec (V.mulVec x)) := by rw [hUi, Matrix.one_mulVec]
      _ = Uinv.mulVec (U.mulVec (A.mulVec (V.mulVec x))) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h1, Matrix.mulVec_zero]
  · calc (U * A * V).mulVec (Vinv.mulVec y)
        = U.mulVec (A.mulVec ((V * Vinv).mulVec y)) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec (A.mulVec y) := by rw [hV, Matrix.one_mulVec]
      _ = 0 := by rw [hy, Matrix.mulVec_zero]

lemma kerCard_eq_of_zmodEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {N : ℕ} [NeZero N] {A : Matrix ι ι (ZMod N)} {B : Matrix κ κ (ZMod N)}
    (h : ZModEquiv A B) : kerCard A = kerCard B := by
  rcases h with ⟨e, U, Ui, V, Vi, hU, hUi, hV, hVi, hEq⟩
  rw [← hEq, kerCard_mul_units _ U Ui V Vi hU hUi hV hVi, kerCard_reindex]

/-- Casting a `ZMod M` equivalence down to `ZMod N` when `N ∣ M`. -/
lemma zmodEquiv_cast {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M N : ℕ} (hdvd : N ∣ M) {A : Matrix ι ι (ZMod M)} {B : Matrix κ κ (ZMod M)}
    (h : ZModEquiv A B) :
    ZModEquiv (A.map (ZMod.castHom hdvd (ZMod N))) (B.map (ZMod.castHom hdvd (ZMod N))) := by
  rcases h with ⟨e, U, Ui, V, Vi, hU, hUi, hV, hVi, hEq⟩
  let f := ZMod.castHom hdvd (ZMod N)
  refine ⟨e, U.map f, Ui.map f, V.map f, Vi.map f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hU, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hUi, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hV, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hVi, Matrix.map_one f (map_zero f) (map_one f)]
  · have hsub : (Matrix.of fun i j => A.map f (e.symm i) (e.symm j)) =
        (Matrix.of fun i j => A (e.symm i) (e.symm j)).map f := by ext i j; rfl
    rw [hsub, ← Matrix.map_mul, ← Matrix.map_mul, hEq]

/-- Casting an integer `SmithDiagonal` down to `ZMod N`. -/
lemma zmodEquiv_of_smithDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {L : Matrix ι ι ℤ} {d : Fin m → ℤ} (hS : SmithDiagonal L d) (N : ℕ) :
    ZModEquiv (L.map (Int.castRingHom (ZMod N)))
      (Matrix.diagonal fun i => (d i : ZMod N)) := by
  rcases hS with ⟨_, _, e, U, V, hU, hV, hEq⟩
  let f := Int.castRingHom (ZMod N)
  have hU_inv : ∃ Ui : Matrix (Fin m) (Fin m) ℤ, U * Ui = 1 ∧ Ui * U = 1 := by
    rcases isUnit_iff_exists_inv.mp hU with ⟨u, hu⟩
    refine ⟨u • U.adjugate, ?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hu, one_smul]
    · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hu, one_smul]
  have hV_inv : ∃ Vi : Matrix (Fin m) (Fin m) ℤ, V * Vi = 1 ∧ Vi * V = 1 := by
    rcases isUnit_iff_exists_inv.mp hV with ⟨v, hv⟩
    refine ⟨v • V.adjugate, ?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hv, one_smul]
    · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hv, one_smul]
  rcases hU_inv with ⟨Ui, hU1, hU2⟩
  rcases hV_inv with ⟨Vi, hV1, hV2⟩
  refine ⟨e.symm, U.map f, Ui.map f, V.map f, Vi.map f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hU1, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hU2, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hV1, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hV2, Matrix.map_one f (map_zero f) (map_one f)]
  · have hsub : (Matrix.of fun i j => (L.map f) (e.symm.symm i) (e.symm.symm j)) =
        (Matrix.of fun i j => L (e i) (e j)).map f := by ext i j; rfl
    have hdiag : (Matrix.diagonal d).map f = Matrix.diagonal fun i => (d i : ZMod N) := by
      ext i j; by_cases h : i = j <;> simp [h, f]
    have hEq' := congrArg (Matrix.map · f) hEq
    rw [Matrix.map_mul, Matrix.map_mul, hdiag] at hEq'
    rw [hsub]
    exact hEq'

lemma kerCard_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ} [NeZero N]
    (A : Matrix ι ι (ZMod N)) (B : Matrix κ κ (ZMod N)) :
    kerCard (Matrix.fromBlocks A 0 0 B) = kerCard A * kerCard B := by
  unfold kerCard
  rw [← Nat.card_prod]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨x, hx⟩ =>
        (⟨fun i => x (Sum.inl i), by
          ext i
          have h := congr_fun hx (Sum.inl i)
          simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h⟩,
         ⟨fun j => x (Sum.inr j), by
          ext j
          have h := congr_fun hx (Sum.inr j)
          simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ =>
        ⟨Sum.elim a b, by
          ext x
          cases x with
          | inl i =>
            have h := congr_fun ha i
            simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
          | inr j =>
            have h := congr_fun hb j
            simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h⟩
      left_inv := fun ⟨x, _⟩ => by ext s; cases s <;> rfl
      right_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ => by ext <;> rfl }

lemma kerCard_one {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] :
    kerCard (1 : Matrix ι ι (ZMod N)) = 1 := by
  unfold kerCard
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
    rw [Matrix.one_mulVec] at hx hy; exact hx.trans hy.symm)⟩, ⟨⟨0, by simp⟩⟩⟩

/-- Kernel size of a scalar multiplication `a * x = 0` in `ZMod (p ^ r)`. -/
lemma card_mul_eq_zero_zmod_pow {p r : ℕ} [NeZero (p ^ r)] (hp : p.Prime) (a : ℤ) :
    Nat.card {x : ZMod (p ^ r) // (a : ZMod (p ^ r)) * x = 0} =
      p ^ (if a = 0 then r else min r (padicValNat p a.natAbs)) := by
  have hcard : Nat.card {x : ZMod (p ^ r) // (a : ZMod (p ^ r)) * x = 0} =
      Nat.gcd a.natAbs (p ^ r) := by
    let g := Nat.gcd a.natAbs (p ^ r)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos r)
    have hg_dvd : g ∣ p ^ r := Nat.gcd_dvd_right _ _
    let q := p ^ r / g
    have hqg : q * g = p ^ r := Nat.div_mul_cancel hg_dvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqp
      · rw [hq0, zero_mul] at hqg
        exact (pow_ne_zero r hp.ne_zero hqg.symm).elim
      · exact hqp
    have hiff : ∀ x : ZMod (p ^ r), (a : ZMod (p ^ r)) * x = 0 ↔ q ∣ x.val := by
      intro x
      have hx : ((x.val : ℕ) : ZMod (p ^ r)) = x := ZMod.natCast_zmod_val x
      have h0 : ((a : ZMod (p ^ r)) * x = 0) ↔ (p ^ r ∣ a.natAbs * x.val) := by
        conv_lhs => rw [← hx, ← Int.cast_natCast x.val, ← Int.cast_mul]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs,
          Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      rw [h0]
      have hcop : Nat.Coprime (a.natAbs / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
      constructor
      · intro h
        have h1 : g * q ∣ g * ((a.natAbs / g) * x.val) := by
          rw [mul_comm g q, hqg, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
          exact h
        have h2 : q ∣ (a.natAbs / g) * x.val := (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
        exact hcop.symm.dvd_of_dvd_mul_left h2
      · intro h
        have h1 : g * q ∣ a.natAbs * x.val :=
          calc g * q ∣ a.natAbs * q := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) q
            _ ∣ a.natAbs * x.val := Nat.mul_dvd_mul_left a.natAbs h
        have hpr : p ^ r ∣ g * q := by rw [mul_comm, hqg]
        exact dvd_trans hpr h1
    change Nat.card {x : ZMod (p ^ r) // (a : ZMod (p ^ r)) * x = 0} = g
    have hfin : Nat.card (Fin g) = g := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← hfin]
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨x, _⟩ =>
          ⟨x.val / q, by
            have hlt : x.val < q * g := lt_of_lt_of_eq (ZMod.val_lt x) hqg.symm
            exact Nat.div_lt_of_lt_mul hlt⟩
        invFun := fun k =>
          ⟨((k.val * q : ℕ) : ZMod (p ^ r)), by
            rw [hiff]
            have hlt : k.val * q < p ^ r := by
              rw [← hqg, mul_comm q g]
              exact Nat.mul_lt_mul_of_pos_right k.isLt hq_pos
            rw [ZMod.val_natCast_of_lt hlt]
            exact dvd_mul_left q k.val⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          have hdvd : q ∣ x.val := (hiff x).mp hx
          have hmul : x.val / q * q = x.val := Nat.div_mul_cancel hdvd
          simp only [hmul, ZMod.natCast_zmod_val]
        right_inv := fun k => by
          apply Fin.ext
          have hlt : k.val * q < p ^ r := by
            rw [← hqg, mul_comm q g]
            exact Nat.mul_lt_mul_of_pos_right k.isLt hq_pos
          dsimp only
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel k.val hq_pos] }
  rw [hcard]
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have : Fact p.Prime := ⟨hp⟩
    have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
    have hg_dvd : Nat.gcd a.natAbs (p ^ r) ∣ p ^ r := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime_pow hp).mp hg_dvd with ⟨e, her, heq⟩
    rw [heq]
    congr 1
    have hle1 : e ≤ min r (padicValNat p a.natAbs) := by
      refine le_min her ?_
      have hd1 : p ^ e ∣ a.natAbs := heq ▸ Nat.gcd_dvd_left _ _
      exact (padicValNat_dvd_iff_le hna).mp hd1
    have hle2 : min r (padicValNat p a.natAbs) ≤ e := by
      have hd1 : p ^ min r (padicValNat p a.natAbs) ∣ a.natAbs :=
        (padicValNat_dvd_iff_le hna).mpr (min_le_right _ _)
      have hd2 : p ^ min r (padicValNat p a.natAbs) ∣ p ^ r :=
        Nat.pow_dvd_pow p (min_le_left _ _)
      have hd3 : p ^ min r (padicValNat p a.natAbs) ∣ p ^ e :=
        heq ▸ Nat.dvd_gcd hd1 hd2
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd3
    omega

/-- Kernel size of a diagonal matrix over `ZMod (p ^ r)`. -/
lemma kerCard_diagonal_zmod_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℕ} [NeZero (p ^ r)] (hp : p.Prime) (d : ι → ℤ) :
    kerCard (Matrix.diagonal fun i => (d i : ZMod (p ^ r))) =
      p ^ (∑ i : ι, if d i = 0 then r else min r (padicValNat p (d i).natAbs)) := by
  classical
  unfold kerCard
  have heq : Nat.card {x : ι → ZMod (p ^ r) //
      (Matrix.diagonal fun i => (d i : ZMod (p ^ r))).mulVec x = 0} =
      Nat.card (∀ i : ι, {y : ZMod (p ^ r) // (d i : ZMod (p ^ r)) * y = 0}) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨x, hx⟩ i => ⟨x i, by simpa [Matrix.mulVec_diagonal] using congr_fun hx i⟩
        invFun := fun f => ⟨fun i => (f i).1, by ext i; simpa [Matrix.mulVec_diagonal] using (f i).2⟩
        left_inv := fun ⟨x, _⟩ => by ext i; rfl
        right_inv := fun f => by ext i; rfl }
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card, card_mul_eq_zero_zmod_pow hp, Finset.prod_pow_eq_pow_sum]

/-- Kernel exponent of a diagonal vector `d : ι → ℤ` at prime `p` and level `r`. -/
noncomputable def kerExp {ι : Type*} [Fintype ι] (d : ι → ℤ) (p r : ℕ) : ℕ :=
  ∑ i : ι, if d i = 0 then r else min r (padicValNat p (d i).natAbs)

lemma kerExp_succ_sub {ι : Type*} [Fintype ι] {p : ℕ} (d : ι → ℤ) (r : ℕ) :
    kerExp d p (r + 1) = kerExp d p r +
      (univ.filter fun i : ι => d i = 0 ∨ r + 1 ≤ padicValNat p (d i).natAbs).card := by
  unfold kerExp
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h0 : d i = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, false_or]
    by_cases hle : r + 1 ≤ padicValNat p (d i).natAbs <;> simp [hle] <;> omega

lemma multiplicity_eq_iff_padicVal {m : ℕ} {p : ℕ} (hp : p.Prime) (d : Fin m → ℤ) (k : ℕ) :
    OMA.S_mo_444177.multiplicity d p k =
      (univ.filter fun i : Fin m => d i ≠ 0 ∧ padicValNat p (d i).natAbs = k).card := by
  have : Fact p.Prime := ⟨hp⟩
  unfold OMA.S_mo_444177.multiplicity
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hne, h1, h2⟩
    have hna : (d i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    have hge : k ≤ padicValNat p (d i).natAbs := (padicValNat_dvd_iff_le hna).mp h1
    have hlt : ¬ k + 1 ≤ padicValNat p (d i).natAbs := fun h => h2 ((padicValNat_dvd_iff_le hna).mpr h)
    exact ⟨hne, by omega⟩
  · rintro ⟨hne, hval⟩
    have hna : (d i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    refine ⟨hne, (padicValNat_dvd_iff_le hna).mpr (le_of_eq hval.symm), ?_⟩
    intro h
    have := (padicValNat_dvd_iff_le hna).mp h
    omega

/-- Second-difference extraction: `multiplicity d p (k + 1)` from `kerExp d p`! -/
lemma multiplicity_from_kerExp {m : ℕ} {p : ℕ} (hp : p.Prime) (d : Fin m → ℤ) (k : ℕ) :
    (kerExp d p (k + 1) - kerExp d p k) =
      (kerExp d p (k + 2) - kerExp d p (k + 1)) + OMA.S_mo_444177.multiplicity d p (k + 1) := by
  have h1 : kerExp d p (k + 1) - kerExp d p k =
      (univ.filter fun i : Fin m => d i = 0 ∨ k + 1 ≤ padicValNat p (d i).natAbs).card := by
    rw [kerExp_succ_sub d k, Nat.add_sub_cancel_left]
  have h2 : kerExp d p (k + 2) - kerExp d p (k + 1) =
      (univ.filter fun i : Fin m => d i = 0 ∨ k + 2 ≤ padicValNat p (d i).natAbs).card := by
    rw [kerExp_succ_sub d (k + 1), Nat.add_sub_cancel_left]
  rw [h1, h2, multiplicity_eq_iff_padicVal hp d (k + 1), ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_union, mem_univ, true_and]
    by_cases h0 : d i = 0
    · simp [h0]
    · simp only [h0, false_or, ne_eq, not_false_eq_true, true_and]
      omega
  · rw [Finset.disjoint_filter]
    intro i _ h1' h2'
    rcases h1' with h0 | hge
    · exact h2'.1 h0
    · omega

lemma multiplicity_zero_from_kerExp {m : ℕ} {p : ℕ} (hp : p.Prime) (d : Fin m → ℤ) :
    m = (kerExp d p 1 - kerExp d p 0) + OMA.S_mo_444177.multiplicity d p 0 := by
  have h1 : kerExp d p 1 - kerExp d p 0 =
      (univ.filter fun i : Fin m => d i = 0 ∨ 1 ≤ padicValNat p (d i).natAbs).card := by
    rw [kerExp_succ_sub d 0, Nat.add_sub_cancel_left]
  rw [h1, multiplicity_eq_iff_padicVal hp d 0, ← Finset.card_union_of_disjoint]
  · have hEq : (univ.filter fun i : Fin m => d i = 0 ∨ 1 ≤ padicValNat p (d i).natAbs) ∪
        (univ.filter fun i : Fin m => d i ≠ 0 ∧ padicValNat p (d i).natAbs = 0) = univ := by
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h0 : d i = 0
      · exact Or.inl (Or.inl h0)
      · by_cases hv : padicValNat p (d i).natAbs = 0
        · exact Or.inr ⟨h0, hv⟩
        · exact Or.inl (Or.inr (by omega))
    rw [hEq, card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]
    intro i _ h1' h2'
    rcases h1' with h0 | hge
    · exact h2'.1 h0
    · omega

/-- If `kerExp d p (K + 1) - kerExp d p K = card {i | d i = 0}`, then `multiplicity d p k = 0` for all `k > K`. -/
lemma multiplicity_eq_zero_of_tail {m : ℕ} {p : ℕ} (hp : p.Prime) (d : Fin m → ℤ) (K : ℕ)
    (htail : kerExp d p (K + 1) - kerExp d p K = (univ.filter fun i : Fin m => d i = 0).card)
    {k : ℕ} (hk : K < k) : OMA.S_mo_444177.multiplicity d p k = 0 := by
  rw [kerExp_succ_sub d K, Nat.add_sub_cancel_left] at htail
  have hsub : (univ.filter fun i : Fin m => d i = 0) ⊆
      (univ.filter fun i : Fin m => d i = 0 ∨ K + 1 ≤ padicValNat p (d i).natAbs) := by
    intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact Or.inl hi
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq htail)
  rw [multiplicity_eq_iff_padicVal hp d k, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨hne, hval⟩
  have hmem : i ∈ univ.filter fun i : Fin m => d i = 0 ∨ K + 1 ≤ padicValNat p (d i).natAbs := by
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inr (by omega)
  rw [← heq, mem_filter] at hmem
  exact hne hmem.2

/-- If two diagonal vectors `d1, d2` over `Fin m` and `ι` (same cardinality) have equal `kerExp` at all `r`,
then they have the same `multiplicity` at every `k`. -/
lemma multiplicity_eq_of_kerExp_eq {m : ℕ} {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (d1 : Fin m → ℤ) (d2 : ι → ℤ) (hm : Fintype.card ι = m)
    (hker : ∀ r : ℕ, kerExp d1 p r = kerExp d2 p r) (k : ℕ) :
    OMA.S_mo_444177.multiplicity d1 p k =
      (univ.filter fun i : ι => d2 i ≠ 0 ∧ padicValNat p (d2 i).natAbs = k).card := by
  let e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  let d2' : Fin m → ℤ := fun i => d2 (e i)
  have hker' : ∀ r : ℕ, kerExp d1 p r = kerExp d2' p r := by
    intro r
    rw [hker r]
    unfold kerExp d2'
    exact (Equiv.sum_comp e _).symm
  have hcard : (univ.filter fun i : ι => d2 i ≠ 0 ∧ padicValNat p (d2 i).natAbs = k).card =
      OMA.S_mo_444177.multiplicity d2' p k := by
    rw [multiplicity_eq_iff_padicVal hp d2' k]
    refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and, d2', Equiv.apply_symm_apply] at hi ⊢; exact hi
    · intro i _ j _ h; exact e.symm.injective h
    · intro j hj; refine ⟨e j, ?_, Equiv.symm_apply_apply e j⟩
      simp only [mem_filter, mem_univ, true_and, d2'] at hj ⊢; exact hj
  rw [hcard]
  cases k with
  | zero =>
    have h1 := multiplicity_zero_from_kerExp hp d1
    have h2 := multiplicity_zero_from_kerExp hp d2'
    rw [hker' 1, hker' 0] at h1
    omega
  | succ k =>
    have h1 := multiplicity_from_kerExp hp d1 k
    have h2 := multiplicity_from_kerExp hp d2' k
    rw [hker' (k + 1), hker' k, hker' (k + 2)] at h1
    omega


/-! ## Module OddPrimes -/




/-! ### Walsh–Hadamard diagonalization of `laplacian n` over `ℤ[1/2]` -/

/-- Walsh–Hadamard matrix `H s t = (-1)^(|s ∩ t|)`. -/
def walsh (n : ℕ) : Matrix (Vertex n) (Vertex n) ℤ :=
  fun s t => (-1 : ℤ) ^ (s ∩ t).card

lemma neg_one_pow_inter_add {n : ℕ} (s t u : Vertex n) :
    (-1 : ℤ) ^ ((s ∩ t).card + (t ∩ u).card) = (-1 : ℤ) ^ (((s \ u) ∪ (u \ s)) ∩ t).card := by
  have h1 : s ∩ t = ((s \ u) ∩ t) ∪ ((s ∩ u) ∩ t) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have h1d : Disjoint ((s \ u) ∩ t) ((s ∩ u) ∩ t) := by
    rw [disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.2
  have h2 : t ∩ u = ((u \ s) ∩ t) ∪ ((s ∩ u) ∩ t) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have h2d : Disjoint ((u \ s) ∩ t) ((s ∩ u) ∩ t) := by
    rw [disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.1
  have h3 : ((s \ u) ∪ (u \ s)) ∩ t = ((s \ u) ∩ t) ∪ ((u \ s) ∩ t) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have h3d : Disjoint ((s \ u) ∩ t) ((u \ s) ∩ t) := by
    rw [disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1.1
  have hcard : (s ∩ t).card + (t ∩ u).card =
      (((s \ u) ∪ (u \ s)) ∩ t).card + 2 * ((s ∩ u) ∩ t).card := by
    rw [h1, card_union_of_disjoint h1d, h2, card_union_of_disjoint h2d, h3,
      card_union_of_disjoint h3d]
    omega
  rw [hcard, pow_add, pow_mul]; norm_num

lemma sum_neg_one_pow_inter {n : ℕ} (a : Vertex n) (ha : a.Nonempty) :
    ∑ t : Vertex n, (-1 : ℤ) ^ (a ∩ t).card = 0 := by
  rcases ha with ⟨x, hxa⟩
  let flip : Vertex n → Vertex n := fun t => if x ∈ t then t.erase x else insert x t
  have hflip_inv : ∀ t : Vertex n, flip (flip t) = t := by
    intro t
    by_cases hxt : x ∈ t
    · simp only [flip, hxt, ↓reduceIte, notMem_erase, insert_erase hxt]
    · simp only [flip, hxt, ↓reduceIte, mem_insert_self, erase_insert hxt]
  have hflip_neg : ∀ t : Vertex n, (-1 : ℤ) ^ (a ∩ flip t).card = -((-1 : ℤ) ^ (a ∩ t).card) := by
    intro t
    by_cases hxt : x ∈ t
    · simp only [flip, hxt, ↓reduceIte]
      have heq : a ∩ t.erase x = (a ∩ t).erase x := by
        ext y; simp only [mem_inter, mem_erase]; tauto
      have hmem : x ∈ a ∩ t := mem_inter.mpr ⟨hxa, hxt⟩
      have hc : ((a ∩ t).erase x).card + 1 = (a ∩ t).card := card_erase_add_one hmem
      rw [heq]
      have : (-1 : ℤ) ^ (a ∩ t).card = (-1 : ℤ) ^ ((a ∩ t).erase x).card * (-1) := by
        rw [← hc, pow_succ]
      linarith
    · simp only [flip, hxt, ↓reduceIte]
      have heq : a ∩ insert x t = insert x (a ∩ t) := by
        ext y; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨hya, rfl | hyt⟩; exact Or.inl rfl; exact Or.inr ⟨hya, hyt⟩
        · rintro (rfl | ⟨hya, hyt⟩); exact ⟨hxa, Or.inl rfl⟩; exact ⟨hya, Or.inr hyt⟩
      have hnot : x ∉ a ∩ t := fun h => hxt (mem_inter.mp h).2
      rw [heq, card_insert_of_notMem hnot, pow_succ]; ring
  let e : Vertex n ≃ Vertex n :=
    { toFun := flip, invFun := flip, left_inv := hflip_inv, right_inv := hflip_inv }
  have hsum : ∑ t : Vertex n, (-1 : ℤ) ^ (a ∩ t).card =
      ∑ t : Vertex n, (-1 : ℤ) ^ (a ∩ flip t).card := (Equiv.sum_comp e _).symm
  have hneg : ∑ t : Vertex n, (-1 : ℤ) ^ (a ∩ flip t).card =
      -∑ t : Vertex n, (-1 : ℤ) ^ (a ∩ t).card := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun t _ => hflip_neg t
  linarith

lemma walsh_mul_walsh (n : ℕ) :
    walsh n * walsh n = (2 ^ n : ℤ) • (1 : Matrix (Vertex n) (Vertex n) ℤ) := by
  ext s u
  simp only [Matrix.mul_apply, walsh, Matrix.smul_apply, Matrix.one_apply, zsmul_eq_mul]
  have hterm : ∀ t : Vertex n,
      (-1 : ℤ) ^ (s ∩ t).card * (-1 : ℤ) ^ (t ∩ u).card =
      (-1 : ℤ) ^ (((s \ u) ∪ (u \ s)) ∩ t).card := by
    intro t; rw [← pow_add, neg_one_pow_inter_add]
  simp_rw [hterm]
  by_cases hsu : s = u
  · subst hsu
    simp only [sdiff_self, Finset.bot_eq_empty, union_empty, empty_inter, card_empty, pow_zero,
      sum_const, card_univ, nsmul_eq_mul, mul_one, ↓reduceIte]
    have hc : Fintype.card (Vertex n) = 2 ^ n := by
      simp [Vertex, Fintype.card_finset, Fintype.card_fin]
    rw [hc]; push_cast; rfl
  · simp only [hsu, ↓reduceIte, mul_zero]
    have hne : ((s \ u) ∪ (u \ s)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, union_eq_empty] at hempty
      exact hsu (Subset.antisymm (sdiff_eq_empty_iff_subset.mp hempty.1)
        (sdiff_eq_empty_iff_subset.mp hempty.2))
    exact sum_neg_one_pow_inter _ hne

lemma laplacian_mul_walsh (n : ℕ) :
    laplacian n * walsh n = walsh n * Matrix.diagonal (fun u : Vertex n => (2 * u.card : ℤ)) := by
  ext s u
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, laplacian, walsh]
  rw [← add_sum_erase _ _ (mem_univ s)]
  have hfirst : (if s = s then (n : ℤ) else if (s \ s).card + (s \ s).card = 1 then -1 else 0) *
      (-1 : ℤ) ^ (s ∩ u).card = (n : ℤ) * (-1 : ℤ) ^ (s ∩ u).card := by simp
  rw [hfirst]
  have hrest : ∑ t ∈ univ.erase s,
      (if s = t then (n : ℤ) else if (s \ t).card + (t \ s).card = 1 then -1 else 0) *
      (-1 : ℤ) ^ (t ∩ u).card =
      -∑ i : Fin n, (-1 : ℤ) ^ ((if i ∈ s then s.erase i else insert i s) ∩ u).card := by
    rw [← sum_neg_distrib]
    have hfilt : ∑ t ∈ univ.erase s,
        (if s = t then (n : ℤ) else if (s \ t).card + (t \ s).card = 1 then -1 else 0) *
        (-1 : ℤ) ^ (t ∩ u).card =
        ∑ t ∈ univ.filter (fun t : Vertex n => (s \ t).card + (t \ s).card = 1),
          -((-1 : ℤ) ^ (t ∩ u).card) := by
      have hterm : ∀ t ∈ univ.erase s,
          (if s = t then (n : ℤ) else if (s \ t).card + (t \ s).card = 1 then -1 else 0) *
          (-1 : ℤ) ^ (t ∩ u).card =
          if (s \ t).card + (t \ s).card = 1 then -((-1 : ℤ) ^ (t ∩ u).card) else 0 := by
        intro t ht
        have hne : s ≠ t := (mem_erase.mp ht).1.symm
        by_cases hc : (s \ t).card + (t \ s).card = 1 <;> simp [hne, hc]
      rw [sum_congr rfl hterm, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext t
      simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
      exact ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨fun h => by subst h; simp at hc, hc⟩⟩
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun i _ => if i ∈ s then s.erase i else insert i s) ?_ ?_ ?_ ?_
    · intro i _
      simp only [mem_filter, mem_univ, true_and]
      by_cases his : i ∈ s
      · simp only [his, ↓reduceIte]
        have h1 : s \ s.erase i = {i} := by
          ext x; simp only [mem_sdiff, mem_erase, not_and, mem_singleton]
          constructor
          · rintro ⟨hxs, h⟩; by_contra hne; exact h hne hxs
          · rintro rfl; exact ⟨his, fun hne _ => hne rfl⟩
        have h2 : s.erase i \ s = ∅ := sdiff_eq_empty_iff_subset.mpr (erase_subset i s)
        rw [h1, h2]; simp
      · simp only [his, ↓reduceIte]
        have h1 : s \ insert i s = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert i s)
        have h2 : insert i s \ s = {i} := by
          ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h, hns⟩; exact h.resolve_right hns
          · rintro rfl; exact ⟨Or.inl rfl, his⟩
        rw [h1, h2]; simp
    · intro i _ j _ hEq
      by_contra hij
      by_cases his : i ∈ s <;> by_cases hjs : j ∈ s
      · simp only [his, hjs, ↓reduceIte] at hEq
        have : i ∈ s.erase j := mem_erase.mpr ⟨hij, his⟩
        rw [← hEq] at this
        exact (notMem_erase i s) this
      · simp only [his, hjs, ↓reduceIte] at hEq
        have : j ∈ insert j s := mem_insert_self j s
        rw [← hEq] at this
        exact hjs (erase_subset i s this)
      · simp only [his, hjs, ↓reduceIte] at hEq
        have : i ∈ insert i s := mem_insert_self i s
        rw [hEq] at this
        exact his (erase_subset j s this)
      · simp only [his, hjs, ↓reduceIte] at hEq
        have : i ∈ insert i s := mem_insert_self i s
        rw [hEq, mem_insert] at this
        exact (this.resolve_left hij |> his).elim
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      by_cases h1 : (t \ s).card = 1
      · have h2 : (s \ t).card = 0 := by omega
        have hst : s ⊆ t := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h2)
        rcases card_eq_one.mp h1 with ⟨i, hi⟩
        have his : i ∉ s := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).2
        have hit : i ∈ t := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
        refine ⟨i, mem_univ i, ?_⟩
        simp only [his, ↓reduceIte]
        ext x; simp only [mem_insert]
        exact ⟨fun h => h.elim (· ▸ hit) (fun hxs => hst hxs), fun hxt =>
          if hxs : x ∈ s then Or.inr hxs
          else Or.inl (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hxt, hxs⟩))⟩
      · have h2 : (s \ t).card = 1 := by omega
        have h0 : (t \ s).card = 0 := by omega
        have hts : t ⊆ s := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
        rcases card_eq_one.mp h2 with ⟨i, hi⟩
        have his : i ∈ s := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
        have hit : i ∉ t := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).2
        refine ⟨i, mem_univ i, ?_⟩
        simp only [his, ↓reduceIte]
        ext x; simp only [mem_erase]
        exact ⟨fun ⟨hxi, hxs⟩ => by
          by_contra hxt
          exact hxi (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hxs, hxt⟩)),
          fun hxt => ⟨fun h => hit (h ▸ hxt), hts hxt⟩⟩
    · intro i _; rfl
  rw [hrest]
  have hflip : ∀ i : Fin n,
      (-1 : ℤ) ^ ((if i ∈ s then s.erase i else insert i s) ∩ u).card =
      if i ∈ u then -((-1 : ℤ) ^ (s ∩ u).card) else (-1 : ℤ) ^ (s ∩ u).card := by
    intro i
    by_cases hiu : i ∈ u
    · rw [if_pos hiu]
      by_cases his : i ∈ s
      · simp only [his, ↓reduceIte]
        have heq : s.erase i ∩ u = (s ∩ u).erase i := by ext x; simp only [mem_inter, mem_erase]; tauto
        have hmem : i ∈ s ∩ u := mem_inter.mpr ⟨his, hiu⟩
        have hc : ((s ∩ u).erase i).card + 1 = (s ∩ u).card := card_erase_add_one hmem
        rw [heq]
        have : (-1 : ℤ) ^ (s ∩ u).card = (-1 : ℤ) ^ ((s ∩ u).erase i).card * (-1) := by
          rw [← hc, pow_succ]
        linarith
      · simp only [his, ↓reduceIte]
        have heq : insert i s ∩ u = insert i (s ∩ u) := by
          ext x; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hxu⟩; exact Or.inl rfl; exact Or.inr ⟨hxs, hxu⟩
          · rintro (rfl | ⟨hxs, hxu⟩); exact ⟨Or.inl rfl, hiu⟩; exact ⟨Or.inr hxs, hxu⟩
        have hnot : i ∉ s ∩ u := fun h => his (mem_inter.mp h).1
        rw [heq, card_insert_of_notMem hnot, pow_succ]; ring
    · rw [if_neg hiu]
      have heq : (if i ∈ s then s.erase i else insert i s) ∩ u = s ∩ u := by
        ext x
        by_cases his : i ∈ s <;> simp only [his, ↓reduceIte, mem_inter, mem_erase, mem_insert]
        · constructor
          · rintro ⟨⟨_, hxs⟩, hxu⟩; exact ⟨hxs, hxu⟩
          · rintro ⟨hxs, hxu⟩; exact ⟨⟨fun h => hiu (h ▸ hxu), hxs⟩, hxu⟩
        · constructor
          · rintro ⟨rfl | hxs, hxu⟩; exact (hiu hxu).elim; exact ⟨hxs, hxu⟩
          · rintro ⟨hxs, hxu⟩; exact ⟨Or.inr hxs, hxu⟩
      rw [heq]
  simp_rw [hflip]
  have hsum : ∑ i : Fin n, (if i ∈ u then -((-1 : ℤ) ^ (s ∩ u).card) else (-1 : ℤ) ^ (s ∩ u).card) =
      ((n : ℤ) - 2 * (u.card : ℤ)) * (-1 : ℤ) ^ (s ∩ u).card := by
    rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (univ.filter fun i : Fin n => i ∈ u) = u := by ext i; simp
    have h2 : (univ.filter fun i : Fin n => i ∉ u) = uᶜ := by ext i; simp
    rw [h1, h2, card_compl, Fintype.card_fin]
    have hle : u.card ≤ n := by simpa using card_le_univ u
    have hcast : ((n - u.card : ℕ) : ℤ) = (n : ℤ) - (u.card : ℤ) := Nat.cast_sub hle
    rw [hcast]; ring
  rw [hsum]; ring

/-- Over `ZMod (p ^ r)` for an odd prime `p`, `laplacian n` is equivalent to `diagonal (2 * s.card)`. -/
lemma zmodEquiv_laplacian_odd (n p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ZModEquiv ((laplacian n).map (Int.castRingHom (ZMod (p ^ r))))
      (Matrix.diagonal fun u : Vertex n => ((2 * u.card : ℤ) : ZMod (p ^ r))) := by
  have hcop : Nat.Coprime (2 ^ n) (p ^ r) := by
    refine Nat.Coprime.pow n r ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).symm
  have hunit : IsUnit ((2 ^ n : ℕ) : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases isUnit_iff_exists_inv.mp hunit with ⟨inv2n, hinv⟩
  let f := Int.castRingHom (ZMod (p ^ r))
  let H : Matrix (Vertex n) (Vertex n) (ZMod (p ^ r)) := (walsh n).map f
  let Hi : Matrix (Vertex n) (Vertex n) (ZMod (p ^ r)) := inv2n • H
  have hHH : H * H = ((2 ^ n : ℕ) : ZMod (p ^ r)) • (1 : Matrix (Vertex n) (Vertex n) (ZMod (p ^ r))) := by
    have h := congrArg (Matrix.map · f) (walsh_mul_walsh n)
    rw [Matrix.map_mul] at h
    have hR : ((2 ^ n : ℤ) • (1 : Matrix (Vertex n) (Vertex n) ℤ)).map f =
        ((2 ^ n : ℕ) : ZMod (p ^ r)) • (1 : Matrix (Vertex n) (Vertex n) (ZMod (p ^ r))) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, f]
      by_cases hij : i = j <;> simp [hij]
    rw [hR] at h
    exact h
  have hHHi : H * Hi = 1 := by
    simp only [Hi, Matrix.mul_smul, hHH, smul_smul, mul_comm inv2n, hinv, one_smul]
  have hHiH : Hi * H = 1 := by
    simp only [Hi, Matrix.smul_mul, hHH, smul_smul, mul_comm inv2n, hinv, one_smul]
  have hconj : Hi * ((laplacian n).map f) * H =
      Matrix.diagonal fun u : Vertex n => ((2 * u.card : ℤ) : ZMod (p ^ r)) := by
    have h := congrArg (Matrix.map · f) (laplacian_mul_walsh n)
    rw [Matrix.map_mul, Matrix.map_mul] at h
    have hdiag : (Matrix.diagonal fun u : Vertex n => (2 * u.card : ℤ)).map f =
        Matrix.diagonal fun u : Vertex n => ((2 * u.card : ℤ) : ZMod (p ^ r)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, f]
    rw [hdiag] at h
    calc Hi * (laplacian n).map f * H
        = Hi * ((laplacian n).map f * H) := by rw [Matrix.mul_assoc]
      _ = Hi * (H * Matrix.diagonal fun u : Vertex n => ((2 * u.card : ℤ) : ZMod (p ^ r))) := by
            rw [h]
      _ = (Hi * H) * Matrix.diagonal fun u : Vertex n => ((2 * u.card : ℤ) : ZMod (p ^ r)) := by
            rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal fun u : Vertex n => ((2 * u.card : ℤ) : ZMod (p ^ r)) := by
            rw [hHiH, Matrix.one_mul]
  refine ⟨Equiv.refl _, Hi, H, H, Hi, hHiH, hHHi, hHHi, hHiH, ?_⟩
  have hsub : (Matrix.of fun i j => ((laplacian n).map (Int.castRingHom (ZMod (p ^ r)))) i j) =
      (laplacian n).map f := by
    ext i j; rfl
  simpa only [Equiv.refl_symm, Equiv.refl_apply, hsub] using hconj

lemma card_vertex (n : ℕ) : Fintype.card (Vertex n) = 2 ^ n := by
  simp [Vertex, Fintype.card_finset, Fintype.card_fin]

/-- Any `SmithDiagonal` of `laplacian n` has exactly one zero and matches `oddMultiplicity` at all odd primes. -/
theorem smithDiagonal_nullity_and_odd (n : ℕ) {d : Fin (2 ^ n) → ℤ}
    (hS : SmithDiagonal (laplacian n) d) :
    (univ.filter fun i => d i = 0).card = 1 ∧
    ∀ p k : ℕ, p.Prime → p ≠ 2 → multiplicity d p k = oddMultiplicity n p k := by
  have hker_odd : ∀ (p r : ℕ), p.Prime → p ≠ 2 →
      kerExp d p r = kerExp (fun u : Vertex n => (2 * u.card : ℤ)) p r := by
    intro p r hp hp2
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have h1 := kerCard_eq_of_zmodEquiv (zmodEquiv_of_smithDiagonal hS (p ^ r))
    have h2 := kerCard_eq_of_zmodEquiv (zmodEquiv_laplacian_odd n p r hp hp2)
    have h3 : kerCard (Matrix.diagonal fun i => (d i : ZMod (p ^ r))) =
        kerCard (Matrix.diagonal fun u : Vertex n => ((2 * u.card : ℤ) : ZMod (p ^ r))) := by
      rw [← h1, h2]
    rw [kerCard_diagonal_zmod_pow hp, kerCard_diagonal_zmod_pow hp] at h3
    exact Nat.pow_right_injective hp.one_lt h3
  constructor
  · let M := 2 * n + (∑ i : Fin (2 ^ n), (d i).natAbs) + 3
    rcases Nat.exists_infinite_primes M with ⟨p, hMp, hp⟩
    have hp2 : p ≠ 2 := by omega
    have h1 := hker_odd p 1 hp hp2
    have hLHS : kerExp d p 1 = (univ.filter fun i : Fin (2 ^ n) => d i = 0).card := by
      unfold kerExp
      rw [Finset.card_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h0 : d i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hlt : (d i).natAbs < p := by
          have hle : (d i).natAbs ≤ ∑ j : Fin (2 ^ n), (d j).natAbs :=
            Finset.single_le_sum (f := fun j : Fin (2 ^ n) => (d j).natAbs)
              (fun _ _ => Nat.zero_le _) (mem_univ i)
          omega
        have hndvd : ¬ p ∣ (d i).natAbs := Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr h0) hlt
        have hval0 : padicValNat p (d i).natAbs = 0 := padicValNat.eq_zero_of_not_dvd hndvd
        simp [hval0]
    have hRHS : kerExp (fun u : Vertex n => (2 * u.card : ℤ)) p 1 = 1 := by
      unfold kerExp
      rw [Finset.sum_eq_single (∅ : Vertex n)]
      · simp
      · intro u _ hne
        have hpos : 0 < u.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have h0 : (2 * u.card : ℤ) ≠ 0 := by omega
        simp only [h0, ↓reduceIte]
        have hle : u.card ≤ n := by simpa using card_le_univ u
        have hlt : (2 * u.card : ℤ).natAbs < p := by
          have : (2 * u.card : ℤ).natAbs = 2 * u.card := by omega
          omega
        have hndvd : ¬ p ∣ (2 * u.card : ℤ).natAbs := Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr h0) hlt
        have hval0 : padicValNat p (2 * u.card : ℤ).natAbs = 0 := padicValNat.eq_zero_of_not_dvd hndvd
        simp [hval0]
      · intro h; exact (h (mem_univ _)).elim
    rw [hLHS, hRHS] at h1
    exact h1
  · intro p k hp hp2
    rw [multiplicity_eq_of_kerExp_eq hp d (fun u : Vertex n => (2 * u.card : ℤ)) (card_vertex n)
      (fun r => hker_odd p r hp hp2) k]
    have : Fact p.Prime := ⟨hp⟩
    unfold oddMultiplicity
    have hpred : ∀ u : Vertex n,
        ((2 * u.card : ℤ) ≠ 0 ∧ padicValNat p (2 * u.card : ℤ).natAbs = k) ↔
        (u.card ∈ Icc 1 n ∧ p ^ k ∣ 2 * u.card ∧ ¬ p ^ (k + 1) ∣ 2 * u.card) := by
      intro u
      have habs : (2 * u.card : ℤ).natAbs = 2 * u.card := by omega
      rw [habs]
      have hle : u.card ≤ n := by simpa using card_le_univ u
      constructor
      · rintro ⟨hne, hval⟩
        have hpos : 1 ≤ u.card := by omega
        have hna : 2 * u.card ≠ 0 := by omega
        refine ⟨mem_Icc.mpr ⟨hpos, hle⟩, (padicValNat_dvd_iff_le hna).mpr (le_of_eq hval.symm), ?_⟩
        intro h; have := (padicValNat_dvd_iff_le hna).mp h; omega
      · rintro ⟨hmem, h1, h2⟩
        have hpos : 1 ≤ u.card := (mem_Icc.mp hmem).1
        have hna : 2 * u.card ≠ 0 := by omega
        have hge : k ≤ padicValNat p (2 * u.card) := (padicValNat_dvd_iff_le hna).mp h1
        have hlt : ¬ k + 1 ≤ padicValNat p (2 * u.card) := fun h => h2 ((padicValNat_dvd_iff_le hna).mpr h)
        exact ⟨by omega, by omega⟩
    have hfilt : (univ.filter fun u : Vertex n => (2 * u.card : ℤ) ≠ 0 ∧ padicValNat p (2 * u.card : ℤ).natAbs = k) =
        (Icc 1 n).biUnion fun i =>
          if p ^ k ∣ 2 * i ∧ ¬ p ^ (k + 1) ∣ 2 * i then (univ : Finset (Fin n)).powersetCard i else ∅ := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, hpred]
      constructor
      · rintro ⟨hi, hdiv⟩
        exact ⟨u.card, hi, by rw [if_pos hdiv, mem_powersetCard]; exact ⟨subset_univ _, rfl⟩⟩
      · rintro ⟨i, hi, hu⟩
        by_cases hdiv : p ^ k ∣ 2 * i ∧ ¬ p ^ (k + 1) ∣ 2 * i
        · rw [if_pos hdiv, mem_powersetCard] at hu
          rw [hu.2]; exact ⟨hi, hdiv⟩
        · rw [if_neg hdiv] at hu; exact (notMem_empty _ hu).elim
    rw [hfilt, Finset.card_biUnion]
    · refine sum_congr rfl fun i _ => ?_
      by_cases hdiv : p ^ k ∣ 2 * i ∧ ¬ p ^ (k + 1) ∣ 2 * i
      · simp [hdiv, Finset.card_powersetCard]
      · simp [hdiv]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hui huj
      dsimp only at hui huj
      by_cases hdi : p ^ k ∣ 2 * i ∧ ¬ p ^ (k + 1) ∣ 2 * i
      · rw [if_pos hdi, mem_powersetCard] at hui
        by_cases hdj : p ^ k ∣ 2 * j ∧ ¬ p ^ (k + 1) ∣ 2 * j
        · rw [if_pos hdj, mem_powersetCard] at huj
          exact hij (hui.2.symm.trans huj.2)
        · rw [if_neg hdj] at huj; exact notMem_empty _ huj
      · rw [if_neg hdi] at hui; exact notMem_empty _ hui

theorem clause3 (n : ℕ) :
    ∃ d : Fin (2 ^ n) → ℤ, SmithDiagonal (laplacian n) d ∧
      (univ.filter fun i => d i = 0).card = 1 ∧
      ∀ p k : ℕ, p.Prime → p ≠ 2 → multiplicity d p k = oddMultiplicity n p k := by
  rcases exists_smithDiagonal (card_vertex n) (laplacian n) with ⟨d, hS⟩
  rcases smithDiagonal_nullity_and_odd n hS with ⟨h0, hodd⟩
  exact ⟨d, hS, h0, hodd⟩


/-! ## Module SparseMod -/



/-- Modulus `2 ^ 15 = 32768` used for all 2-adic calculations on `Q_{13}`. -/
def MOD : ℕ := 32768

abbrev M32 := ZMod 32768

/-! ### Sparse Row Representation and Operations over `M32` -/

/-- Strictly sorted column indices. -/
def SortedRow (r : List (ℕ × ℕ)) : Prop :=
  r.Pairwise (fun a b => a.1 < b.1)

/-- Lookup column `j` in a sparse row. -/
def rowGet : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (c, v) :: t, j => if c == j then v else rowGet t j

lemma rowGet_eq_zero_of_lt {c v j : ℕ} {t : List (ℕ × ℕ)}
    (hs : SortedRow ((c, v) :: t)) (hjc : j < c) : rowGet ((c, v) :: t) j = 0 := by
  induction t generalizing c v with
  | nil =>
    have hne : (c == j) = false := beq_false_of_ne (Nat.ne_of_gt hjc)
    simp [rowGet, hne]
  | cons hd tl ih =>
    have hne : (c == j) = false := beq_false_of_ne (Nat.ne_of_gt hjc)
    simp only [rowGet, hne, Bool.false_eq_true, ↓reduceIte]
    rcases List.pairwise_cons.mp hs with ⟨h1, h2⟩
    have hchd : c < hd.1 := h1 hd (List.mem_cons_self ..)
    exact ih h2 (lt_trans hjc hchd)

lemma rowGet_eq_zero_of_not_mem {r : List (ℕ × ℕ)} {j : ℕ}
    (h : ∀ p ∈ r, p.1 ≠ j) : rowGet r j = 0 := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    have hne : (hd.1 == j) = false := beq_false_of_ne (h hd (List.mem_cons_self ..))
    simp only [rowGet, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

lemma mem_of_rowGet_ne_zero {r : List (ℕ × ℕ)} {j : ℕ} (h : rowGet r j ≠ 0) :
    ∃ v, (j, v) ∈ r := by
  induction r with
  | nil => simp [rowGet] at h
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    by_cases hcj : c = j
    · subst hcj; exact ⟨v, List.mem_cons_self ..⟩
    · have hne : (c == j) = false := beq_false_of_ne hcj
      simp only [rowGet, hne, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨w, hw⟩
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

lemma nat_cast_mod32 (x : ℕ) : ((x % MOD : ℕ) : M32) = (x : M32) := by
  change ((x % 32768 : ℕ) : ZMod 32768) = (x : ZMod 32768)
  exact ZMod.natCast_mod x 32768

lemma neg_mul_mod_cast (q v : ℕ) :
    (((MOD - (q * v) % MOD) % MOD : ℕ) : M32) = -((q : M32) * (v : M32)) := by
  rw [nat_cast_mod32]
  have hle : (q * v) % MOD ≤ MOD := le_of_lt (Nat.mod_lt _ (by decide))
  rw [Nat.cast_sub hle]
  have hM : (MOD : M32) = 0 := by decide
  rw [hM, zero_sub, nat_cast_mod32, Nat.cast_mul]

lemma sub_mul_mod_cast (v1 q v2 : ℕ) :
    (((v1 + MOD - (q * v2) % MOD) % MOD : ℕ) : M32) = (v1 : M32) - (q : M32) * (v2 : M32) := by
  rw [nat_cast_mod32]
  have hle : (q * v2) % MOD ≤ v1 + MOD := by
    have : (q * v2) % MOD < MOD := Nat.mod_lt _ (by decide)
    omega
  rw [Nat.cast_sub hle, Nat.cast_add]
  have hM : (MOD : M32) = 0 := by decide
  rw [hM, add_zero, nat_cast_mod32, Nat.cast_mul]

/-- Compute `-q * r` mod `MOD`. -/
def rowScaleNeg (q : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (c, v) :: t =>
      let w := (MOD - (q * v) % MOD) % MOD
      if w == 0 then rowScaleNeg q t else (c, w) :: rowScaleNeg q t

lemma rowScaleNeg_mem {q c v : ℕ} {r : List (ℕ × ℕ)} (h : (c, v) ∈ rowScaleNeg q r) :
    ∃ v', (c, v') ∈ r := by
  induction r with
  | nil => simp [rowScaleNeg] at h
  | cons hd tl ih =>
    rcases hd with ⟨c0, v0⟩
    simp only [rowScaleNeg] at h
    split_ifs at h with hw
    · rcases ih h with ⟨v', hv'⟩; exact ⟨v', List.mem_cons_of_mem _ hv'⟩
    · rcases List.mem_cons.mp h with heq | htl
      · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact ⟨v0, List.mem_cons_self ..⟩
      · rcases ih htl with ⟨v', hv'⟩; exact ⟨v', List.mem_cons_of_mem _ hv'⟩

lemma rowScaleNeg_sorted {q : ℕ} {r : List (ℕ × ℕ)} (hs : SortedRow r) :
    SortedRow (rowScaleNeg q r) := by
  induction r with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    rcases hd with ⟨c0, v0⟩
    rcases List.pairwise_cons.mp hs with ⟨h1, h2⟩
    simp only [rowScaleNeg]
    split_ifs
    · exact ih h2
    · refine List.pairwise_cons.mpr ⟨?_, ih h2⟩
      intro p hp
      rcases rowScaleNeg_mem hp with ⟨v', hv'⟩
      exact h1 (p.1, v') hv'

lemma rowScaleNeg_val (q : ℕ) {r : List (ℕ × ℕ)} (hs : SortedRow r) (j : ℕ) :
    (rowGet (rowScaleNeg q r) j : M32) = -((q : M32) * (rowGet r j : M32)) := by
  induction r with
  | nil => simp [rowScaleNeg, rowGet]
  | cons hd tl ih =>
    rcases hd with ⟨c0, v0⟩
    rcases List.pairwise_cons.mp hs with ⟨h1, h2⟩
    simp only [rowScaleNeg, rowGet]
    by_cases hcj : c0 = j
    · subst hcj
      have hnot : ∀ p ∈ tl, p.1 ≠ c0 := fun p hp => Nat.ne_of_gt (h1 p hp)
      have hnot' : ∀ p ∈ rowScaleNeg q tl, p.1 ≠ c0 := fun p hp => by
        rcases rowScaleNeg_mem hp with ⟨v', hv'⟩; exact hnot (p.1, v') hv'
      simp only [beq_self_eq_true, ↓reduceIte]
      split_ifs with hw
      · have hw0 : (MOD - (q * v0) % MOD) % MOD = 0 := beq_iff_eq.mp hw
        rw [rowGet_eq_zero_of_not_mem hnot']
        have hc := neg_mul_mod_cast q v0
        rw [hw0, Nat.cast_zero] at hc
        exact hc
      · simp only [rowGet, beq_self_eq_true, ↓reduceIte]
        exact neg_mul_mod_cast q v0
    · have hne : (c0 == j) = false := beq_false_of_ne hcj
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact ih h2
      · simp only [rowGet, hne, Bool.false_eq_true, ↓reduceIte]
        exact ih h2

/-- Structurally recursive `r1 - q * r2` mod `MOD` on sorted sparse rows. -/
def rowSubMulAux (q : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, r1, _ => r1
  | _ + 1, [], r2 => rowScaleNeg q r2
  | _ + 1, r1, [] => r1
  | k + 1, (c1, v1) :: t1, (c2, v2) :: t2 =>
      if c1 < c2 then (c1, v1) :: rowSubMulAux q k t1 ((c2, v2) :: t2)
      else if c2 < c1 then
        let w := (MOD - (q * v2) % MOD) % MOD
        if w == 0 then rowSubMulAux q k ((c1, v1) :: t1) t2
        else (c2, w) :: rowSubMulAux q k ((c1, v1) :: t1) t2
      else
        let w := (v1 + MOD - (q * v2) % MOD) % MOD
        if w == 0 then rowSubMulAux q k t1 t2
        else (c1, w) :: rowSubMulAux q k t1 t2

def rowSubMul (q : ℕ) (r1 r2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  rowSubMulAux q (r1.length + r2.length + 1) r1 r2

def rowAddMul (q : ℕ) (r1 r2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  rowSubMul ((MOD - q % MOD) % MOD) r1 r2

lemma rowSubMulAux_mem (q : ℕ) :
    ∀ k r1 r2, ∀ p ∈ rowSubMulAux q k r1 r2,
      (∃ v, (p.1, v) ∈ r1) ∨ (∃ v, (p.1, v) ∈ r2) := by
  intro k
  induction k with
  | zero =>
    intro r1 r2 p hp
    exact Or.inl ⟨p.2, hp⟩
  | succ k ih =>
    intro r1 r2 p hp
    cases r1 with
    | nil =>
      simp only [rowSubMulAux] at hp
      exact Or.inr (rowScaleNeg_mem hp)
    | cons h1 t1 =>
      cases r2 with
      | nil =>
        simp only [rowSubMulAux] at hp
        exact Or.inl ⟨p.2, hp⟩
      | cons h2 t2 =>
        rcases h1 with ⟨c1, v1⟩
        rcases h2 with ⟨c2, v2⟩
        simp only [rowSubMulAux] at hp
        by_cases hlt1 : c1 < c2
        · simp only [hlt1, ↓reduceIte] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inl ⟨v1, List.mem_cons_self ..⟩
          · rcases ih t1 ((c2, v2) :: t2) p hp' with ⟨v, hv⟩ | ⟨v, hv⟩
            · exact Or.inl ⟨v, List.mem_cons_of_mem _ hv⟩
            · exact Or.inr ⟨v, hv⟩
        · by_cases hlt2 : c2 < c1
          · simp only [hlt1, hlt2, ↓reduceIte] at hp
            split_ifs at hp with hw
            · rcases ih ((c1, v1) :: t1) t2 p hp with ⟨v, hv⟩ | ⟨v, hv⟩
              · exact Or.inl ⟨v, hv⟩
              · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact Or.inr ⟨v2, List.mem_cons_self ..⟩
              · rcases ih ((c1, v1) :: t1) t2 p hp' with ⟨v, hv⟩ | ⟨v, hv⟩
                · exact Or.inl ⟨v, hv⟩
                · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩
          · simp only [hlt1, hlt2, ↓reduceIte] at hp
            split_ifs at hp with hw
            · rcases ih t1 t2 p hp with ⟨v, hv⟩ | ⟨v, hv⟩
              · exact Or.inl ⟨v, List.mem_cons_of_mem _ hv⟩
              · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact Or.inl ⟨v1, List.mem_cons_self ..⟩
              · rcases ih t1 t2 p hp' with ⟨v, hv⟩ | ⟨v, hv⟩
                · exact Or.inl ⟨v, List.mem_cons_of_mem _ hv⟩
                · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩

lemma rowSubMulAux_sorted (q : ℕ) :
    ∀ k r1 r2, SortedRow r1 → SortedRow r2 → SortedRow (rowSubMulAux q k r1 r2) := by
  intro k
  induction k with
  | zero => intro r1 _ hs1 _; exact hs1
  | succ k ih =>
    intro r1 r2 hs1 hs2
    cases r1 with
    | nil => exact rowScaleNeg_sorted hs2
    | cons h1 t1 =>
      cases r2 with
      | nil => exact hs1
      | cons h2 t2 =>
        rcases h1 with ⟨c1, v1⟩
        rcases h2 with ⟨c2, v2⟩
        rcases List.pairwise_cons.mp hs1 with ⟨ha1, ht1⟩
        rcases List.pairwise_cons.mp hs2 with ⟨ha2, ht2⟩
        simp only [rowSubMulAux]
        by_cases hlt1 : c1 < c2
        · simp only [hlt1, ↓reduceIte]
          refine List.pairwise_cons.mpr ⟨?_, ih t1 ((c2, v2) :: t2) ht1 hs2⟩
          intro p hp
          rcases rowSubMulAux_mem q k t1 ((c2, v2) :: t2) p hp with ⟨v, hv⟩ | ⟨v, hv⟩
          · exact ha1 (p.1, v) hv
          · rcases List.mem_cons.mp hv with heq | hv'
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact hlt1
            · exact lt_trans hlt1 (ha2 (p.1, v) hv')
        · by_cases hlt2 : c2 < c1
          · simp only [hlt1, hlt2, ↓reduceIte]
            split_ifs
            · exact ih ((c1, v1) :: t1) t2 hs1 ht2
            · refine List.pairwise_cons.mpr ⟨?_, ih ((c1, v1) :: t1) t2 hs1 ht2⟩
              intro p hp
              rcases rowSubMulAux_mem q k ((c1, v1) :: t1) t2 p hp with ⟨v, hv⟩ | ⟨v, hv⟩
              · rcases List.mem_cons.mp hv with heq | hv'
                · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact hlt2
                · exact lt_trans hlt2 (ha1 (p.1, v) hv')
              · exact ha2 (p.1, v) hv
          · have hce : c1 = c2 := by omega
            subst hce
            simp only [hlt1, ↓reduceIte]
            split_ifs
            · exact ih t1 t2 ht1 ht2
            · refine List.pairwise_cons.mpr ⟨?_, ih t1 t2 ht1 ht2⟩
              intro p hp
              rcases rowSubMulAux_mem q k t1 t2 p hp with ⟨v, hv⟩ | ⟨v, hv⟩
              · exact ha1 (p.1, v) hv
              · exact ha2 (p.1, v) hv

lemma rowSubMulAux_val (q : ℕ) :
    ∀ k r1 r2, SortedRow r1 → SortedRow r2 → r1.length + r2.length < k → ∀ j,
      (rowGet (rowSubMulAux q k r1 r2) j : M32) = (rowGet r1 j : M32) - (q : M32) * (rowGet r2 j : M32) := by
  intro k
  induction k with
  | zero => intro r1 r2 _ _ hlt; omega
  | succ k ih =>
    intro r1 r2 hs1 hs2 hlt j
    cases r1 with
    | nil =>
      simp only [rowSubMulAux, rowGet, Nat.cast_zero, zero_sub]
      exact rowScaleNeg_val q hs2 j
    | cons h1 t1 =>
      cases r2 with
      | nil => simp [rowSubMulAux, rowGet]
      | cons h2 t2 =>
        rcases h1 with ⟨c1, v1⟩
        rcases h2 with ⟨c2, v2⟩
        rcases List.pairwise_cons.mp hs1 with ⟨ha1, ht1⟩
        rcases List.pairwise_cons.mp hs2 with ⟨ha2, ht2⟩
        simp only [List.length_cons] at hlt
        simp only [rowSubMulAux]
        by_cases hlt1 : c1 < c2
        · simp only [hlt1, ↓reduceIte]
          by_cases hj : c1 = j
          · subst hj
            have h2z : rowGet ((c2, v2) :: t2) c1 = 0 := rowGet_eq_zero_of_lt hs2 hlt1
            rw [h2z]
            simp only [rowGet, beq_self_eq_true, ↓reduceIte]
            simp
          · have hne : (c1 == j) = false := beq_false_of_ne hj
            simp only [rowGet, hne, Bool.false_eq_true, ↓reduceIte]
            exact ih t1 ((c2, v2) :: t2) ht1 hs2 (by simp; omega) j
        · by_cases hlt2 : c2 < c1
          · simp only [hlt1, hlt2, ↓reduceIte]
            by_cases hj : c2 = j
            · subst hj
              have h1z : rowGet ((c1, v1) :: t1) c2 = 0 := rowGet_eq_zero_of_lt hs1 hlt2
              have hnot : ∀ p ∈ rowSubMulAux q k ((c1, v1) :: t1) t2, p.1 ≠ c2 := by
                intro p hp
                rcases rowSubMulAux_mem q k ((c1, v1) :: t1) t2 p hp with ⟨v, hv⟩ | ⟨v, hv⟩
                · rcases List.mem_cons.mp hv with heq | hv'
                  · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact Nat.ne_of_gt hlt2
                  · exact Nat.ne_of_gt (lt_trans hlt2 (ha1 (p.1, v) hv'))
                · exact Nat.ne_of_gt (ha2 (p.1, v) hv)
              rw [h1z]; simp only [rowGet, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_sub]
              split_ifs with hw
              · have hw0 : (MOD - (q * v2) % MOD) % MOD = 0 := beq_iff_eq.mp hw
                rw [rowGet_eq_zero_of_not_mem hnot]
                have hc := neg_mul_mod_cast q v2
                rw [hw0, Nat.cast_zero] at hc
                exact hc
              · simp only [rowGet, beq_self_eq_true, ↓reduceIte]
                exact neg_mul_mod_cast q v2
            · have hne : (c2 == j) = false := beq_false_of_ne hj
              split_ifs
              · have h := ih ((c1, v1) :: t1) t2 hs1 ht2 (by simp; omega) j
                simpa [rowGet, hne] using h
              · have h := ih ((c1, v1) :: t1) t2 hs1 ht2 (by simp; omega) j
                simpa [rowGet, hne] using h
          · have hce : c1 = c2 := by omega
            subst hce
            simp only [hlt1, ↓reduceIte]
            by_cases hj : c1 = j
            · subst hj
              have hnot : ∀ p ∈ rowSubMulAux q k t1 t2, p.1 ≠ c1 := by
                intro p hp
                rcases rowSubMulAux_mem q k t1 t2 p hp with ⟨v, hv⟩ | ⟨v, hv⟩
                · exact Nat.ne_of_gt (ha1 (p.1, v) hv)
                · exact Nat.ne_of_gt (ha2 (p.1, v) hv)
              simp only [rowGet, beq_self_eq_true, ↓reduceIte]
              split_ifs with hw
              · have hw0 : (v1 + MOD - (q * v2) % MOD) % MOD = 0 := beq_iff_eq.mp hw
                rw [rowGet_eq_zero_of_not_mem hnot]
                have hc := sub_mul_mod_cast v1 q v2
                rw [hw0, Nat.cast_zero] at hc
                exact hc
              · simp only [rowGet, beq_self_eq_true, ↓reduceIte]
                exact sub_mul_mod_cast v1 q v2
            · have hne : (c1 == j) = false := beq_false_of_ne hj
              split_ifs
              · have h := ih t1 t2 ht1 ht2 (by omega) j
                simpa [rowGet, hne] using h
              · have h := ih t1 t2 ht1 ht2 (by omega) j
                simpa [rowGet, hne] using h

lemma rowSubMul_sorted (q : ℕ) {r1 r2 : List (ℕ × ℕ)} (h1 : SortedRow r1) (h2 : SortedRow r2) :
    SortedRow (rowSubMul q r1 r2) :=
  rowSubMulAux_sorted q _ r1 r2 h1 h2

lemma rowSubMul_mem (q : ℕ) {r1 r2 : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ rowSubMul q r1 r2) :
    (∃ v, (p.1, v) ∈ r1) ∨ (∃ v, (p.1, v) ∈ r2) :=
  rowSubMulAux_mem q _ r1 r2 p hp

lemma rowSubMul_val (q : ℕ) {r1 r2 : List (ℕ × ℕ)} (h1 : SortedRow r1) (h2 : SortedRow r2) (j : ℕ) :
    (rowGet (rowSubMul q r1 r2) j : M32) = (rowGet r1 j : M32) - (q : M32) * (rowGet r2 j : M32) :=
  rowSubMulAux_val q _ r1 r2 h1 h2 (by omega) j

lemma rowAddMul_sorted (q : ℕ) {r1 r2 : List (ℕ × ℕ)} (h1 : SortedRow r1) (h2 : SortedRow r2) :
    SortedRow (rowAddMul q r1 r2) :=
  rowSubMul_sorted _ h1 h2

lemma rowAddMul_val (q : ℕ) {r1 r2 : List (ℕ × ℕ)} (h1 : SortedRow r1) (h2 : SortedRow r2) (j : ℕ) :
    (rowGet (rowAddMul q r1 r2) j : M32) = (rowGet r1 j : M32) + (q : M32) * (rowGet r2 j : M32) := by
  unfold rowAddMul
  rw [rowSubMul_val _ h1 h2 j]
  have hneg : (((MOD - q % MOD) % MOD : ℕ) : M32) = -(q : M32) := by
    have h := neg_mul_mod_cast q 1
    simpa using h
  rw [hneg]; ring

/-! ### Sparse Matrices and Fast Verified Multiplication -/

abbrev SparseMat := List (ℕ × List (ℕ × ℕ))

def findRow (pi : ℕ) : SparseMat → Option (List (ℕ × ℕ))
  | [] => none
  | (i, r) :: t => if i == pi then some r else findRow pi t

def sparseToMat (n : ℕ) (S : SparseMat) : Matrix (Fin n) (Fin n) M32 :=
  Matrix.of fun i j =>
    match findRow i.val S with
    | none => 0
    | some r => (rowGet r j.val : M32)

def sortedRowB : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (c1, _) :: (c2, v2) :: tl => (c1 < c2) && sortedRowB ((c2, v2) :: tl)

lemma sortedRow_of_sortedRowB : ∀ r : List (ℕ × ℕ), sortedRowB r = true → SortedRow r
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | (c1, v1) :: (c2, v2) :: tl, h => by
    simp only [sortedRowB, Bool.and_eq_true, decide_eq_true_eq] at h
    have htl := sortedRow_of_sortedRowB ((c2, v2) :: tl) h.2
    refine List.pairwise_cons.mpr ⟨?_, htl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp htl).1 p hp')

def rowColsLtB (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (c, _) :: tl => (c < n) && rowColsLtB n tl

lemma cols_lt_of_rowColsLtB {n : ℕ} :
    ∀ r : List (ℕ × ℕ), rowColsLtB n r = true → ∀ p ∈ r, p.1 < n
  | [], _, _, hp => nomatch hp
  | (c, v) :: tl, h, p, hp => by
    simp only [rowColsLtB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h.1
    · exact cols_lt_of_rowColsLtB tl h.2 p hp'

def validSparseB (n : ℕ) : SparseMat → Bool
  | [] => true
  | (i, r) :: tl => (i < n) && sortedRowB r && rowColsLtB n r && validSparseB n tl

lemma findRow_sorted {n : ℕ} {S : SparseMat} (hS : validSparseB n S = true) {i : ℕ} {r : List (ℕ × ℕ)}
    (hf : findRow i S = some r) : SortedRow r ∧ ∀ p ∈ r, p.1 < n := by
  induction S with
  | nil => simp [findRow] at hf
  | cons hd tl ih =>
    rcases hd with ⟨i0, r0⟩
    simp only [validSparseB, Bool.and_eq_true, decide_eq_true_eq] at hS
    simp only [findRow] at hf
    by_cases h : i0 = i
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      exact ⟨sortedRow_of_sortedRowB _ hS.1.1.2, cols_lt_of_rowColsLtB _ hS.1.2⟩
    · have hne : (i0 == i) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hf
      exact ih hS.2 hf

def sparseRowMul (B : SparseMat) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (k, v) :: tl =>
    let acc := sparseRowMul B tl
    match findRow k B with
    | none => acc
    | some rowB => rowAddMul v acc rowB

def sparseMul (A B : SparseMat) : SparseMat :=
  A.map fun p => (p.1, sparseRowMul B p.2)

lemma findRow_map {f : List (ℕ × ℕ) → List (ℕ × ℕ)} (S : SparseMat) (i : ℕ) :
    findRow i (S.map fun p => (p.1, f p.2)) = (findRow i S).map f := by
  induction S with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i0, r0⟩
    simp only [List.map_cons, findRow]
    by_cases h : (i0 == i) = true
    · simp [h]
    · simp [h, ih]

lemma sparseRowMul_spec {n : ℕ} {B : SparseMat} (hB : validSparseB n B = true) :
    ∀ r : List (ℕ × ℕ), SortedRow r → (∀ p ∈ r, p.1 < n) →
      SortedRow (sparseRowMul B r) ∧
      ∀ j : Fin n, (rowGet (sparseRowMul B r) j.val : M32) =
        ∑ k : Fin n, (rowGet r k.val : M32) * sparseToMat n B k j := by
  intro r
  induction r with
  | nil =>
    intro _ _
    exact ⟨List.Pairwise.nil, fun j => by simp [sparseRowMul, rowGet]⟩
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    intro hs hlt
    rcases List.pairwise_cons.mp hs with ⟨h1, h2⟩
    have hlt_tl : ∀ p ∈ tl, p.1 < n := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hk0 : k0 < n := hlt (k0, v0) (List.mem_cons_self ..)
    rcases ih h2 hlt_tl with ⟨hs_acc, hval_acc⟩
    have hsplit : ∀ j : Fin n,
        ∑ k : Fin n, (rowGet ((k0, v0) :: tl) k.val : M32) * sparseToMat n B k j =
        (∑ k : Fin n, (rowGet tl k.val : M32) * sparseToMat n B k j) +
        (v0 : M32) * sparseToMat n B ⟨k0, hk0⟩ j := by
      intro j
      rw [← Finset.add_sum_erase _ _ (mem_univ (⟨k0, hk0⟩ : Fin n))]
      rw [← Finset.add_sum_erase _ _ (mem_univ (⟨k0, hk0⟩ : Fin n))]
      have htl0 : rowGet tl k0 = 0 :=
        rowGet_eq_zero_of_not_mem fun p hp => Nat.ne_of_gt (h1 p hp)
      have hsame : ∑ x ∈ univ.erase (⟨k0, hk0⟩ : Fin n),
          (rowGet ((k0, v0) :: tl) x.val : M32) * sparseToMat n B x j =
          ∑ x ∈ univ.erase (⟨k0, hk0⟩ : Fin n),
          (rowGet tl x.val : M32) * sparseToMat n B x j := by
        refine sum_congr rfl fun x hx => ?_
        have hne : k0 ≠ x.val := fun h => (mem_erase.mp hx).1 (Fin.ext h.symm)
        simp [rowGet, beq_false_of_ne hne]
      rw [hsame, htl0]
      simp [rowGet, add_comm]
    simp only [sparseRowMul]
    cases hf : findRow k0 B with
    | none =>
      refine ⟨hs_acc, fun j => ?_⟩
      rw [hsplit j, ← hval_acc j]
      simp [sparseToMat, hf]
    | some rowB =>
      have hsB := (findRow_sorted hB hf).1
      refine ⟨rowAddMul_sorted v0 hs_acc hsB, fun j => ?_⟩
      rw [rowAddMul_val v0 hs_acc hsB j.val, hsplit j, ← hval_acc j]
      simp [sparseToMat, hf]

lemma sparseToMat_mul {n : ℕ} {A B : SparseMat}
    (hA : validSparseB n A = true) (hB : validSparseB n B = true) :
    sparseToMat n (sparseMul A B) = sparseToMat n A * sparseToMat n B := by
  ext i j
  simp only [sparseToMat, Matrix.of_apply, Matrix.mul_apply, sparseMul, findRow_map]
  cases hf : findRow i.val A with
  | none => simp
  | some rA =>
    rcases findRow_sorted hA hf with ⟨hsA, hltA⟩
    simpa [sparseToMat] using (sparseRowMul_spec hB rA hsA hltA).2 j

/-- Boolean pointwise equality of two `n × n` sparse matrices mod `32768`. -/
def sparseRowEqOn (r1 r2 : List (ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | j + 1 => ((rowGet r1 j % MOD) == (rowGet r2 j % MOD)) && sparseRowEqOn r1 r2 j

def sparseMatEqOn (n : ℕ) (A B : SparseMat) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let rA := (findRow i A).getD []
    let rB := (findRow i B).getD []
    sparseRowEqOn rA rB n && sparseMatEqOn n A B i

lemma rowGet_eq_of_sparseRowEqOn {r1 r2 : List (ℕ × ℕ)} :
    ∀ k, sparseRowEqOn r1 r2 k = true → ∀ j < k, (rowGet r1 j : M32) = (rowGet r2 j : M32)
  | 0, _, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | k + 1, h, j, hlt => by
    simp only [sparseRowEqOn, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hjlt | rfl
    · exact rowGet_eq_of_sparseRowEqOn k h.2 j hjlt
    · rw [← nat_cast_mod32 (rowGet r1 j), h.1, nat_cast_mod32]

lemma sparseToMat_eq_of_eqOn {n : ℕ} {A B : SparseMat} :
    ∀ k, sparseMatEqOn n A B k = true → ∀ i : Fin n, i.val < k → ∀ j : Fin n,
      sparseToMat n A i j = sparseToMat n B i j
  | 0, _, _, hlt, _ => (Nat.not_lt_zero _ hlt).elim
  | k + 1, h, i, hlt, j => by
    simp only [sparseMatEqOn, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hilt | heq
    · exact sparseToMat_eq_of_eqOn k h.2 i hilt j
    · have hrow := rowGet_eq_of_sparseRowEqOn n h.1 j.val j.isLt
      simp only [sparseToMat, Matrix.of_apply, heq]
      cases hfa : findRow k A <;> cases hfb : findRow k B <;>
        simp [hfa, hfb, rowGet] at hrow ⊢
      all_goals exact hrow

lemma sparseToMat_eq_of_bool {n : ℕ} {A B : SparseMat} (h : sparseMatEqOn n A B n = true) :
    sparseToMat n A = sparseToMat n B := by
  ext i j
  exact sparseToMat_eq_of_eqOn n h i i.isLt j

/-! ### Verified Sparse 2-Adic Smith Elimination over `M32` -/

def rowAllDiv (mask : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (_, v) :: t => (v % mask == 0) && rowAllDiv mask t

lemma rowGet_dvd_of_rowAllDiv {mask : ℕ} :
    ∀ r : List (ℕ × ℕ), rowAllDiv mask r = true → ∀ j, mask ∣ rowGet r j
  | [], _, _ => dvd_zero _
  | (c, v) :: tl, h, j => by
    simp only [rowAllDiv, Bool.and_eq_true, beq_iff_eq] at h
    simp only [rowGet]
    split_ifs
    · exact Nat.dvd_of_mod_eq_zero h.1
    · exact rowGet_dvd_of_rowAllDiv tl h.2 j

def elimRest (pi pj mask uinv : ℕ) (prow : List (ℕ × ℕ)) : SparseMat → Option SparseMat
  | [] => some []
  | (i, row) :: tl =>
    if i == pi then elimRest pi pj mask uinv prow tl
    else
      let x := rowGet row pj
      if x == 0 then
        match elimRest pi pj mask uinv prow tl with
        | none => none
        | some r => some ((i, row) :: r)
      else if x % mask != 0 then none
      else
        let q := ((x / mask) * uinv) % MOD
        let row' := rowSubMul q row prow
        match elimRest pi pj mask uinv prow tl with
        | none => none
        | some r => some ((i, row') :: r)

def elimStep (n : ℕ) (mat : SparseMat) (pi pj v uinv : ℕ) : Option SparseMat :=
  if v >= 15 || pj >= n then none
  else
    match findRow pi mat with
    | none => none
    | some prow =>
      let pv := rowGet prow pj
      let mask := 2 ^ v
      if pv % mask != 0 then none
      else if (uinv % 2 != 1) || ((pv * uinv) % MOD != mask) then none
      else if !(rowAllDiv mask prow) then none
      else elimRest pi pj mask uinv prow mat

def runSteps (n : ℕ) (mat : SparseMat) : List (ℕ × ℕ × ℕ × ℕ) → Option SparseMat
  | [] => some mat
  | (pi, pj, v, uinv) :: tl =>
    match elimStep n mat pi pj v uinv with
    | none => none
    | some mat' => runSteps n mat' tl

def allEmpty : SparseMat → Bool
  | [] => true
  | (_, []) :: t => allEmpty t
  | (_, _ :: _) :: _ => false

/-- Rectangular kernel cardinality `|{x : ι₂ → ZMod N | A *ᵥ x = 0}|`. -/
noncomputable def kerCardRect {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {N : ℕ} [NeZero N]
    (A : Matrix ι₁ ι₂ (ZMod N)) : ℕ :=
  Nat.card {x : ι₂ → ZMod N // A.mulVec x = 0}

/-- Rectangular equivalence over `ZMod N`. -/
def ZModEquivRect {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {N : ℕ} (A : Matrix ι₁ ι₂ (ZMod N)) (B : Matrix κ₁ κ₂ (ZMod N)) : Prop :=
  ∃ (e₁ : ι₁ ≃ κ₁) (e₂ : ι₂ ≃ κ₂)
    (U Uinv : Matrix κ₁ κ₁ (ZMod N)) (V Vinv : Matrix κ₂ κ₂ (ZMod N)),
    U * Uinv = 1 ∧ Uinv * U = 1 ∧ V * Vinv = 1 ∧ Vinv * V = 1 ∧
      U * (Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)) * V = B

lemma kerCardRect_eq_of_equiv {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {N : ℕ} [NeZero N] {A : Matrix ι₁ ι₂ (ZMod N)} {B : Matrix κ₁ κ₂ (ZMod N)}
    (h : ZModEquivRect A B) : kerCardRect A = kerCardRect B := by
  rcases h with ⟨e₁, e₂, U, Ui, V, Vi, hU, hUi, hV, hVi, hEq⟩
  have h1 : kerCardRect (Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)) = kerCardRect A := by
    unfold kerCardRect
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨x, hx⟩ => ⟨fun j => x (e₂ j), ?_⟩
        invFun := fun ⟨y, hy⟩ => ⟨fun k => y (e₂.symm k), ?_⟩
        left_inv := fun ⟨x, _⟩ => by ext k; simp
        right_inv := fun ⟨y, _⟩ => by ext j; simp }
    · ext i
      have h' := congr_fun hx (e₁ i)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Equiv.symm_apply_apply] at h' ⊢
      rw [← Equiv.sum_comp e₂ (fun k => A i (e₂.symm k) * x k)] at h'
      simpa using h'
    · ext k
      have h' := congr_fun hy (e₁.symm k)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h' ⊢
      rw [← h']
      exact Equiv.sum_comp e₂.symm (fun j => A (e₁.symm k) j * y j)
  have h2 : kerCardRect (U * (Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)) * V) =
      kerCardRect (Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)) := by
    unfold kerCardRect
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨x, hx⟩ => ⟨V.mulVec x, ?_⟩
        invFun := fun ⟨y, hy⟩ => ⟨Vi.mulVec y, ?_⟩
        left_inv := fun ⟨x, _⟩ => by ext i; simp [Matrix.mulVec_mulVec, hVi]
        right_inv := fun ⟨y, _⟩ => by ext i; simp [Matrix.mulVec_mulVec, hV] }
    · have hu : U.mulVec ((Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)).mulVec (V.mulVec x)) = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hx
      calc (Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)).mulVec (V.mulVec x)
          = (Ui * U).mulVec ((Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)).mulVec (V.mulVec x)) := by
              rw [hUi, Matrix.one_mulVec]
        _ = Ui.mulVec (U.mulVec ((Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)).mulVec (V.mulVec x))) := by
              rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hu, Matrix.mulVec_zero]
    · calc (U * (Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)) * V).mulVec (Vi.mulVec y)
          = U.mulVec ((Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)).mulVec ((V * Vi).mulVec y)) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U.mulVec ((Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)).mulVec y) := by
              rw [hV, Matrix.one_mulVec]
        _ = 0 := by rw [hy, Matrix.mulVec_zero]
  rw [← hEq, h2, h1]

lemma zmodEquivRect_cast {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {M N : ℕ} (hdvd : N ∣ M) {A : Matrix ι₁ ι₂ (ZMod M)} {B : Matrix κ₁ κ₂ (ZMod M)}
    (h : ZModEquivRect A B) :
    ZModEquivRect (A.map (ZMod.castHom hdvd (ZMod N))) (B.map (ZMod.castHom hdvd (ZMod N))) := by
  rcases h with ⟨e₁, e₂, U, Ui, V, Vi, hU, hUi, hV, hVi, hEq⟩
  let f := ZMod.castHom hdvd (ZMod N)
  refine ⟨e₁, e₂, U.map f, Ui.map f, V.map f, Vi.map f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hU, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hUi, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hV, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, hVi, Matrix.map_one f (map_zero f) (map_one f)]
  · have hsub : (Matrix.of fun i j => A.map f (e₁.symm i) (e₂.symm j)) =
        (Matrix.of fun i j => A (e₁.symm i) (e₂.symm j)).map f := by ext i j; rfl
    rw [hsub, ← Matrix.map_mul, ← Matrix.map_mul, hEq]

lemma kerCardRect_fromBlocks_zero {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] {N : ℕ} [NeZero N]
    (A : Matrix ι₁ ι₂ (ZMod N)) (B : Matrix κ₁ κ₂ (ZMod N)) :
    kerCardRect (Matrix.fromBlocks A 0 0 B) = kerCardRect A * kerCardRect B := by
  unfold kerCardRect
  rw [← Nat.card_prod]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨x, hx⟩ =>
        (⟨fun i => x (Sum.inl i), by
          ext i
          have h := congr_fun hx (Sum.inl i)
          simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h⟩,
         ⟨fun j => x (Sum.inr j), by
          ext j
          have h := congr_fun hx (Sum.inr j)
          simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ =>
        ⟨Sum.elim a b, by
          ext x
          cases x with
          | inl i =>
            have h := congr_fun ha i
            simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
          | inr j =>
            have h := congr_fun hb j
            simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h⟩
      left_inv := fun ⟨x, _⟩ => by ext s; cases s <;> rfl
      right_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ => by ext <;> rfl }

/-- Submatrix of a sparse matrix on active rows `R` and active columns `C`. -/
def subMatOf {n : ℕ} (S : SparseMat) (R C : Finset (Fin n)) : Matrix R C M32 :=
  Matrix.of fun r c =>
    match findRow r.val.val S with
    | none => 0
    | some row => (rowGet row c.val.val : M32)

/-- Well-formedness invariant of an active sparse submatrix during elimination. -/
structure SparseInv {n : ℕ} (S : SparseMat) (R C : Finset (Fin n)) : Prop where
  nodup : (S.map Prod.fst).Nodup
  rows_eq : ∀ i : Fin n, i ∈ R ↔ i.val ∈ S.map Prod.fst
  rows_lt : ∀ p ∈ S, p.1 < n
  sorted : ∀ p ∈ S, SortedRow p.2
  cols_zero : ∀ p ∈ S, ∀ j : Fin n, j ∉ C → (rowGet p.2 j.val : M32) = 0
  sq : R.card = C.card

lemma findRow_some_of_mem {S : SparseMat} {i : ℕ} (h : i ∈ S.map Prod.fst) :
    ∃ row, findRow i S = some row ∧ (i, row) ∈ S := by
  induction S with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨i0, r0⟩
    by_cases heq : i0 = i
    · subst heq; exact ⟨r0, by simp [findRow], List.mem_cons_self ..⟩
    · simp only [List.map_cons, List.mem_cons] at h
      have htl : i ∈ tl.map Prod.fst := h.resolve_left (Ne.symm heq)
      rcases ih htl with ⟨row, hf, hmem⟩
      exact ⟨row, by simp [findRow, beq_false_of_ne heq, hf], List.mem_cons_of_mem _ hmem⟩

lemma findRow_mem_of_some {S : SparseMat} {i : ℕ} {row : List (ℕ × ℕ)}
    (hf : findRow i S = some row) : (i, row) ∈ S := by
  induction S with
  | nil => simp [findRow] at hf
  | cons hd tl ih =>
    rcases hd with ⟨i0, r0⟩
    simp only [findRow] at hf
    by_cases heq : i0 = i
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
      subst hf; exact List.mem_cons_self ..
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hf
      exact List.mem_cons_of_mem _ (ih hf)

lemma elimRest_props {pi pj mask uinv : ℕ} {prow : List (ℕ × ℕ)}
    (hs_p : SortedRow prow) (hdiv_p : (rowGet prow pj : M32) * (uinv : M32) = (mask : M32)) :
    ∀ S S', (S.map Prod.fst).Nodup → (∀ p ∈ S, SortedRow p.2) →
      elimRest pi pj mask uinv prow S = some S' →
      (S'.map Prod.fst).Nodup ∧
      (∀ i, i ∈ S'.map Prod.fst ↔ i ∈ S.map Prod.fst ∧ i ≠ pi) ∧
      (∀ p ∈ S', SortedRow p.2) ∧
      (∀ p ∈ S', ∀ q ∈ p.2, (∃ p0 ∈ S, ∃ v, (q.1, v) ∈ p0.2) ∨ (∃ v, (q.1, v) ∈ prow)) ∧
      (∀ i, i ≠ pi → ∀ j,
        ∃ mult : M32,
          (match findRow i S' with | none => (0 : M32) | some r => (rowGet r j : M32)) =
          (match findRow i S with | none => (0 : M32) | some r => (rowGet r j : M32)) -
            mult * (rowGet prow j : M32)) ∧
      (∀ i r, findRow i S' = some r → (rowGet r pj : M32) = 0) := by
  intro S
  induction S with
  | nil =>
    intro S' _ _ h
    simp only [elimRest, Option.some.injEq] at h
    subst h
    refine ⟨List.nodup_nil, by simp, by simp, by simp, fun i _ j => ⟨0, by simp [findRow]⟩, ?_⟩
    intro i r hf; simp [findRow] at hf
  | cons hd tl ih =>
    intro S' hnd hs h
    rcases hd with ⟨i0, row0⟩
    rcases List.nodup_cons.mp hnd with ⟨hni0, hnd_tl⟩
    have hs0 : SortedRow row0 := hs (i0, row0) (List.mem_cons_self ..)
    have hs_tl : ∀ p ∈ tl, SortedRow p.2 := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    simp only [elimRest] at h
    by_cases hi0 : i0 = pi
    · subst hi0
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rcases ih S' hnd_tl hs_tl h with ⟨p1, p2, p3, p4, p5, p6⟩
      refine ⟨p1, ?_, p3, ?_, ?_, p6⟩
      · intro i; rw [p2 i]; simp only [List.map_cons, List.mem_cons]
        exact ⟨fun ⟨hm, hne⟩ => ⟨Or.inr hm, hne⟩, fun ⟨hm, hne⟩ => ⟨hm.resolve_left hne, hne⟩⟩
      · intro p hp q hq
        rcases p4 p hp q hq with ⟨p0, hp0, v, hv⟩ | hpr
        · exact Or.inl ⟨p0, List.mem_cons_of_mem _ hp0, v, hv⟩
        · exact Or.inr hpr
      · intro i hne j
        simp only [findRow, beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte]
        exact p5 i hne j
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hx0 : rowGet row0 pj = 0
      · simp only [hx0, beq_self_eq_true, ↓reduceIte] at h
        cases hrec : elimRest pi pj mask uinv prow tl with
        | none => rw [hrec] at h; simp at h
        | some tl' =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          rcases ih tl' hnd_tl hs_tl hrec with ⟨p1, p2, p3, p4, p5, p6⟩
          refine ⟨List.nodup_cons.mpr ⟨fun hmem => hni0 ((p2 i0).mp hmem).1, p1⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro i; simp only [List.map_cons, List.mem_cons, p2 i]
            constructor
            · rintro (rfl | ⟨hm, hne⟩); exact ⟨Or.inl rfl, hi0⟩; exact ⟨Or.inr hm, hne⟩
            · rintro ⟨rfl | hm, hne⟩; exact Or.inl rfl; exact Or.inr ⟨hm, hne⟩
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hs0; exact p3 p hp'
          · intro p hp q hq
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact Or.inl ⟨(i0, row0), List.mem_cons_self .., q.2, hq⟩
            · rcases p4 p hp' q hq with ⟨p0, hp0, v, hv⟩ | hpr
              · exact Or.inl ⟨p0, List.mem_cons_of_mem _ hp0, v, hv⟩
              · exact Or.inr hpr
          · intro i hne j
            by_cases hii0 : i0 = i
            · subst hii0; exact ⟨0, by simp [findRow]⟩
            · simp only [findRow, beq_false_of_ne hii0, Bool.false_eq_true, ↓reduceIte]
              exact p5 i hne j
          · intro i r hf
            simp only [findRow] at hf
            by_cases hii0 : i0 = i
            · subst hii0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
              subst hf; simp [hx0]
            · simp only [beq_false_of_ne hii0, Bool.false_eq_true, ↓reduceIte] at hf
              exact p6 i r hf
      · simp only [beq_false_of_ne hx0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hmod : rowGet row0 pj % mask = 0
        · simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          cases hrec : elimRest pi pj mask uinv prow tl with
          | none => rw [hrec] at h; simp at h
          | some tl' =>
            rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
            rcases ih tl' hnd_tl hs_tl hrec with ⟨p1, p2, p3, p4, p5, p6⟩
            let q := ((rowGet row0 pj / mask) * uinv) % MOD
            let row0' := rowSubMul q row0 prow
            have hs0' : SortedRow row0' := rowSubMul_sorted q hs0 hs_p
            have hzero_pj : (rowGet row0' pj : M32) = 0 := by
              rw [rowSubMul_val q hs0 hs_p pj]
              have hq_cast : (q : M32) = ((rowGet row0 pj / mask : ℕ) : M32) * (uinv : M32) := by
                dsimp only [q]; rw [nat_cast_mod32, Nat.cast_mul]
              rw [hq_cast, mul_assoc, mul_comm (uinv : M32), hdiv_p, ← Nat.cast_mul]
              have hdvd : mask ∣ rowGet row0 pj := Nat.dvd_of_mod_eq_zero hmod
              rw [Nat.div_mul_cancel hdvd, sub_self]
            refine ⟨List.nodup_cons.mpr ⟨fun hmem => hni0 ((p2 i0).mp hmem).1, p1⟩, ?_, ?_, ?_, ?_, ?_⟩
            · intro i; simp only [List.map_cons, List.mem_cons, p2 i]
              constructor
              · rintro (rfl | ⟨hm, hne⟩); exact ⟨Or.inl rfl, hi0⟩; exact ⟨Or.inr hm, hne⟩
              · rintro ⟨rfl | hm, hne⟩; exact Or.inl rfl; exact Or.inr ⟨hm, hne⟩
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hs0'; exact p3 p hp'
            · intro p hp q' hq'
              rcases List.mem_cons.mp hp with rfl | hp'
              · rcases rowSubMul_mem q hq' with ⟨v, hv⟩ | ⟨v, hv⟩
                · exact Or.inl ⟨(i0, row0), List.mem_cons_self .., v, hv⟩
                · exact Or.inr ⟨v, hv⟩
              · rcases p4 p hp' q' hq' with ⟨p0, hp0, v, hv⟩ | hpr
                · exact Or.inl ⟨p0, List.mem_cons_of_mem _ hp0, v, hv⟩
                · exact Or.inr hpr
            · intro i hne j
              by_cases hii0 : i0 = i
              · subst hii0
                refine ⟨(q : M32), ?_⟩
                simp only [findRow, beq_self_eq_true, ↓reduceIte]
                exact rowSubMul_val q hs0 hs_p j
              · simp only [findRow, beq_false_of_ne hii0, Bool.false_eq_true, ↓reduceIte]
                exact p5 i hne j
            · intro i r hf
              simp only [findRow] at hf
              by_cases hii0 : i0 = i
              · subst hii0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
                subst hf; exact hzero_pj
              · simp only [beq_false_of_ne hii0, Bool.false_eq_true, ↓reduceIte] at hf
                exact p6 i r hf
        · simp only [bne_iff_ne, ne_eq, hmod, not_false_eq_true, ↓reduceIte] at h
          simp at h

/-- Stronger version of `elimRest_props` giving the multiplier `mult(i)` independent of `j`! -/
def elimMult (pi pj mask uinv : ℕ) (S : SparseMat) (i : ℕ) : M32 :=
  if i == pi then 0
  else
    match findRow i S with
    | none => 0
    | some row =>
      let x := rowGet row pj
      if x == 0 then 0 else (((x / mask) * uinv) % MOD : M32)

lemma elimRest_val_eq {pi pj mask uinv : ℕ} {prow : List (ℕ × ℕ)} (hs_p : SortedRow prow) :
    ∀ S S', (S.map Prod.fst).Nodup → (∀ p ∈ S, SortedRow p.2) →
      elimRest pi pj mask uinv prow S = some S' →
      ∀ i, i ≠ pi → ∀ j,
        (match findRow i S' with | none => (0 : M32) | some r => (rowGet r j : M32)) =
        (match findRow i S with | none => (0 : M32) | some r => (rowGet r j : M32)) -
          elimMult pi pj mask uinv S i * (rowGet prow j : M32) := by
  intro S
  induction S with
  | nil =>
    intro S' _ _ h i _ j
    simp only [elimRest, Option.some.injEq] at h; subst h
    simp [findRow, elimMult]
  | cons hd tl ih =>
    intro S' hnd hs h i hne j
    rcases hd with ⟨i0, row0⟩
    rcases List.nodup_cons.mp hnd with ⟨_, hnd_tl⟩
    have hs0 : SortedRow row0 := hs (i0, row0) (List.mem_cons_self ..)
    have hs_tl : ∀ p ∈ tl, SortedRow p.2 := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    simp only [elimRest] at h
    by_cases hi0 : i0 = pi
    · subst hi0
      simp only [beq_self_eq_true, ↓reduceIte] at h
      have hi_ne : (i0 == i) = false := beq_false_of_ne hne.symm
      have hi_ne2 : (i == i0) = false := beq_false_of_ne hne
      simpa [findRow, elimMult, hi_ne, hi_ne2] using ih S' hnd_tl hs_tl h i hne j
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hx0 : rowGet row0 pj = 0
      · simp only [hx0, beq_self_eq_true, ↓reduceIte] at h
        cases hrec : elimRest pi pj mask uinv prow tl with
        | none => rw [hrec] at h; simp at h
        | some tl' =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          by_cases hii0 : i0 = i
          · subst hii0
            simp [findRow, elimMult, beq_false_of_ne hi0, hx0]
          · simp only [findRow, elimMult, beq_false_of_ne hii0, beq_false_of_ne hne,
              Bool.false_eq_true, ↓reduceIte]
            simpa [elimMult, beq_false_of_ne hne] using ih tl' hnd_tl hs_tl hrec i hne j
      · simp only [beq_false_of_ne hx0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hmod : rowGet row0 pj % mask = 0
        · simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          cases hrec : elimRest pi pj mask uinv prow tl with
          | none => rw [hrec] at h; simp at h
          | some tl' =>
            rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
            by_cases hii0 : i0 = i
            · subst hii0
              simp only [findRow, elimMult, beq_self_eq_true, beq_false_of_ne hi0,
                beq_false_of_ne hx0, Bool.false_eq_true, ↓reduceIte]
              exact rowSubMul_val _ hs0 hs_p j
            · simp only [findRow, elimMult, beq_false_of_ne hii0, beq_false_of_ne hne,
                Bool.false_eq_true, ↓reduceIte]
              simpa [elimMult, beq_false_of_ne hne] using ih tl' hnd_tl hs_tl hrec i hne j
        · simp only [bne_iff_ne, ne_eq, hmod, not_false_eq_true, ↓reduceIte] at h
          simp at h

lemma findRow_eq_some_of_mem {S : SparseMat} (hnd : (S.map Prod.fst).Nodup)
    {i : ℕ} {r : List (ℕ × ℕ)} (h : (i, r) ∈ S) : findRow i S = some r := by
  induction S with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨i0, r0⟩
    rcases List.nodup_cons.mp hnd with ⟨hni0, hnd_tl⟩
    simp only [findRow]
    rcases List.mem_cons.mp h with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · have hne : i0 ≠ i := fun he => hni0 (he ▸ List.mem_map.mpr ⟨(i, r), htl, rfl⟩)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd_tl htl

/-- Equivalence `R ≃ Unit ⊕ ↥(R.erase a)` for `a ∈ R`. -/
def finsetEraseEquiv {α : Type*} [DecidableEq α] {R : Finset α} {a : α} (ha : a ∈ R) :
    ↥R ≃ Unit ⊕ ↥(R.erase a) where
  toFun x := if h : x.val = a then Sum.inl () else Sum.inr ⟨x.val, mem_erase.mpr ⟨h, x.prop⟩⟩
  invFun
    | Sum.inl _ => ⟨a, ha⟩
    | Sum.inr y => ⟨y.val, erase_subset a R y.prop⟩
  left_inv x := by
    by_cases h : x.val = a
    · simp [h, Subtype.ext_iff]
    · simp [h]
  right_inv y := by
    cases y with
    | inl u => cases u; simp
    | inr y =>
      have hne : y.val ≠ a := (mem_erase.mp y.prop).1
      simp [hne]

/-- Single-step algebraic soundness of `elimStep` over `M32`. -/
lemma elimStep_sound {n : ℕ} {S S' : SparseMat} {R C : Finset (Fin n)}
    (hInv : SparseInv S R C) {pi pj v uinv : ℕ}
    (hstep : elimStep n S pi pj v uinv = some S') :
    ∃ (hpi : pi < n) (hpj : pj < n),
      ⟨pi, hpi⟩ ∈ R ∧ ⟨pj, hpj⟩ ∈ C ∧
      SparseInv S' (R.erase ⟨pi, hpi⟩) (C.erase ⟨pj, hpj⟩) ∧
      ZModEquivRect (subMatOf S R C)
        (Matrix.fromBlocks
          (Matrix.diagonal fun _ : Unit => ((2 ^ v : ℕ) : M32)) 0 0
          (subMatOf S' (R.erase ⟨pi, hpi⟩) (C.erase ⟨pj, hpj⟩))) := by
  simp only [elimStep] at hstep
  by_cases hv : 15 ≤ v
  · have hcond : (decide (v ≥ 15) || decide (pj ≥ n)) = true := by simp [show v ≥ 15 by omega]
    rw [hcond] at hstep; simp at hstep
  by_cases hpj : n ≤ pj
  · have hcond : (decide (v ≥ 15) || decide (pj ≥ n)) = true := by simp [show pj ≥ n by omega]
    rw [hcond] at hstep; simp at hstep
  have hv_lt : v < 15 := by omega
  have hpj_lt : pj < n := by omega
  have hcond : (decide (v ≥ 15) || decide (pj ≥ n)) = false := by
    simp [show ¬ v ≥ 15 by omega, show ¬ pj ≥ n by omega]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hfp : findRow pi S with
  | none => rw [hfp] at hstep; simp at hstep
  | some prow =>
    rw [hfp] at hstep
    have hmem_pi : (pi, prow) ∈ S := findRow_mem_of_some hfp
    have hpi_lt : pi < n := hInv.rows_lt (pi, prow) hmem_pi
    have hpi_R : ⟨pi, hpi_lt⟩ ∈ R :=
      (hInv.rows_eq ⟨pi, hpi_lt⟩).mpr (List.mem_map.mpr ⟨(pi, prow), hmem_pi, rfl⟩)
    have hs_p : SortedRow prow := hInv.sorted (pi, prow) hmem_pi
    by_cases h1 : rowGet prow pj % 2 ^ v ≠ 0
    · simp [h1] at hstep
    push Not at h1
    by_cases h2a : uinv % 2 ≠ 1
    · simp [h1, h2a] at hstep
    push Not at h2a
    by_cases h2b : (rowGet prow pj * uinv) % MOD ≠ 2 ^ v
    · simp [h1, h2a, h2b] at hstep
    push Not at h2b
    have huinv_odd : uinv % 2 = 1 := h2a
    have hpu : (rowGet prow pj * uinv) % MOD = 2 ^ v := h2b
    by_cases h3 : rowAllDiv (2 ^ v) prow = false
    · simp [h1, huinv_odd, hpu, h3] at hstep
    have halldiv : rowAllDiv (2 ^ v) prow = true := by cases h : rowAllDiv (2 ^ v) prow <;> simp_all
    simp only [h1, bne_self_eq_false, huinv_odd, hpu, Bool.or_self, halldiv, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hstep
    have hdiv_p : (rowGet prow pj : M32) * (uinv : M32) = ((2 ^ v : ℕ) : M32) := by
      rw [← Nat.cast_mul, ← nat_cast_mod32, hpu]
    have h2v_ne0 : ((2 ^ v : ℕ) : M32) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hlt : 2 ^ v < 32768 := by
        calc 2 ^ v < 2 ^ 15 := Nat.pow_lt_pow_right (by norm_num) hv_lt
          _ = 32768 := by norm_num
      exact Nat.not_dvd_of_pos_of_lt (pow_pos (by norm_num) v) hlt h0
    have hpv_m32_ne0 : (rowGet prow pj : M32) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdiv_p; exact h2v_ne0 hdiv_p.symm
    have hpj_C : ⟨pj, hpj_lt⟩ ∈ C := by
      by_contra hnot
      exact hpv_m32_ne0 (hInv.cols_zero (pi, prow) hmem_pi ⟨pj, hpj_lt⟩ hnot)
    rcases elimRest_props hs_p hdiv_p S S' hInv.nodup hInv.sorted hstep with
      ⟨hnd', hrows', hsort', _, _, hpj_zero⟩
    have hval_eq := elimRest_val_eq hs_p S S' hInv.nodup hInv.sorted hstep
    have hInv' : SparseInv S' (R.erase ⟨pi, hpi_lt⟩) (C.erase ⟨pj, hpj_lt⟩) := by
      refine ⟨hnd', ?_, ?_, hsort', ?_, ?_⟩
      · intro i
        rw [mem_erase, hrows' i.val, hInv.rows_eq i]
        constructor
        · rintro ⟨hne, hm⟩; exact ⟨hm, fun h => hne (Fin.ext h)⟩
        · rintro ⟨hm, hne⟩; exact ⟨fun h => hne (congrArg Fin.val h), hm⟩
      · intro p hp
        have hm : p.1 ∈ S.map Prod.fst := ((hrows' p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩)).1
        rcases List.mem_map.mp hm with ⟨p0, hp0, heq⟩
        exact heq ▸ hInv.rows_lt p0 hp0
      · intro p hp j hj
        have hf' : findRow p.1 S' = some p.2 := findRow_eq_some_of_mem hnd' hp
        by_cases hjpj : j = ⟨pj, hpj_lt⟩
        · subst hjpj; exact hpj_zero p.1 p.2 hf'
        · have hjC : j ∉ C := fun hmem => hj (mem_erase.mpr ⟨hjpj, hmem⟩)
          have hpne : p.1 ≠ pi := ((hrows' p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩)).2
          have hv' := hval_eq p.1 hpne j.val
          rw [hf'] at hv'
          dsimp only at hv'
          have hprow0 : (rowGet prow j.val : M32) = 0 := hInv.cols_zero (pi, prow) hmem_pi j hjC
          rw [hv', hprow0, mul_zero, sub_zero]
          cases hfold : findRow p.1 S with
          | none => rfl
          | some rold => exact hInv.cols_zero (p.1, rold) (findRow_mem_of_some hfold) j hjC
      · rw [card_erase_of_mem hpi_R, card_erase_of_mem hpj_C, hInv.sq]
    -- Now construct `ZModEquivRect` explicitly!
    refine ⟨hpi_lt, hpj_lt, hpi_R, hpj_C, hInv', ?_⟩
    let eR := finsetEraseEquiv hpi_R
    let eC := finsetEraseEquiv hpj_C
    let Lcol : Matrix ↥(R.erase ⟨pi, hpi_lt⟩) Unit M32 :=
      Matrix.of fun r _ => elimMult pi pj (2 ^ v) uinv S r.val.val
    let Rrow : Matrix Unit ↥(C.erase ⟨pj, hpj_lt⟩) M32 :=
      Matrix.of fun _ c => ((rowGet prow c.val.val / 2 ^ v : ℕ) : M32) * (uinv : M32)
    have hcop_uinv : Nat.Coprime uinv 32768 := by
      have h2 : Nat.Coprime uinv 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by omega
      have hpow : Nat.Coprime uinv (2 ^ 15) := h2.pow_right 15
      simpa using hpow
    have huinv_unit : IsUnit (uinv : M32) := (ZMod.isUnit_iff_coprime uinv 32768).mpr hcop_uinv
    rcases isUnit_iff_exists_inv.mp huinv_unit with ⟨u, hu⟩
    let U : Matrix (Unit ⊕ ↥(R.erase ⟨pi, hpi_lt⟩)) (Unit ⊕ ↥(R.erase ⟨pi, hpi_lt⟩)) M32 :=
      Matrix.fromBlocks 1 0 (-Lcol) 1
    let Ui : Matrix (Unit ⊕ ↥(R.erase ⟨pi, hpi_lt⟩)) (Unit ⊕ ↥(R.erase ⟨pi, hpi_lt⟩)) M32 :=
      Matrix.fromBlocks 1 0 Lcol 1
    let V1 : Matrix (Unit ⊕ ↥(C.erase ⟨pj, hpj_lt⟩)) (Unit ⊕ ↥(C.erase ⟨pj, hpj_lt⟩)) M32 :=
      Matrix.fromBlocks 1 (-Rrow) 0 1
    let V1i : Matrix (Unit ⊕ ↥(C.erase ⟨pj, hpj_lt⟩)) (Unit ⊕ ↥(C.erase ⟨pj, hpj_lt⟩)) M32 :=
      Matrix.fromBlocks 1 Rrow 0 1
    let D2 : Matrix Unit Unit M32 := Matrix.diagonal fun _ => (uinv : M32)
    let D2i : Matrix Unit Unit M32 := Matrix.diagonal fun _ => u
    let V2 : Matrix (Unit ⊕ ↥(C.erase ⟨pj, hpj_lt⟩)) (Unit ⊕ ↥(C.erase ⟨pj, hpj_lt⟩)) M32 :=
      Matrix.fromBlocks D2 0 0 1
    let V2i : Matrix (Unit ⊕ ↥(C.erase ⟨pj, hpj_lt⟩)) (Unit ⊕ ↥(C.erase ⟨pj, hpj_lt⟩)) M32 :=
      Matrix.fromBlocks D2i 0 0 1
    have hD2 : D2 * D2i = 1 := by
      ext a b; cases a; cases b
      simp [D2, D2i, hu]
    have hD2i : D2i * D2 = 1 := by
      ext a b; cases a; cases b
      simp [D2, D2i, mul_comm u _, hu]
    have hU : U * Ui = 1 := by
      simp [U, Ui, fromBlocks_multiply, fromBlocks_one]
    have hUi : Ui * U = 1 := by
      simp [U, Ui, fromBlocks_multiply, fromBlocks_one]
    have hV1 : V1 * V1i = 1 := by
      simp [V1, V1i, fromBlocks_multiply, fromBlocks_one]
    have hV1i : V1i * V1 = 1 := by
      simp [V1, V1i, fromBlocks_multiply, fromBlocks_one]
    have hV2 : V2 * V2i = 1 := by
      simp [V2, V2i, fromBlocks_multiply, hD2, fromBlocks_one]
    have hV2i : V2i * V2 = 1 := by
      simp [V2, V2i, fromBlocks_multiply, hD2i, fromBlocks_one]
    refine ⟨eR, eC, U, Ui, V1 * V2, V2i * V1i, hU, hUi, ?_, ?_, ?_⟩
    · calc (V1 * V2) * (V2i * V1i) = V1 * (V2 * V2i) * V1i := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hV2, Matrix.mul_one, hV1]
    · calc (V2i * V1i) * (V1 * V2) = V2i * (V1i * V1) * V2 := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hV1i, Matrix.mul_one, hV2i]
    · -- Compute `U * A_reindexed * (V1 * V2)` entrywise!
      let Are := Matrix.of fun i j => subMatOf S R C (eR.symm i) (eC.symm j)
      have hUA : ∀ i j,
          (U * Are) i j =
            match i with
            | Sum.inl _ => (rowGet prow (eC.symm j).val.val : M32)
            | Sum.inr r =>
                match findRow r.val.val S' with
                | none => 0
                | some row => (rowGet row (eC.symm j).val.val : M32) := by
        intro i j
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, U, Are,
          Matrix.of_apply, subMatOf, eR, finsetEraseEquiv, Equiv.coe_fn_symm_mk]
        cases i with
        | inl u1 =>
          cases u1
          simp [hfp]
        | inr r =>
          have hr_ne : r.val.val ≠ pi := fun h => (mem_erase.mp r.prop).1 (Fin.ext h)
          have h1 : ∑ x : ↥(R.erase ⟨pi, hpi_lt⟩),
              (if r = x then (1 : M32) else 0) *
              (match findRow x.val.val S with | none => 0 | some row => (rowGet row (eC.symm j).val.val : M32)) =
              match findRow r.val.val S with | none => 0 | some row => (rowGet row (eC.symm j).val.val : M32) := by
            rw [Finset.sum_eq_single r]
            · simp
            · intro x _ hx; simp [Ne.symm hx]
            · intro h; exact (h (mem_univ r)).elim
          simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply,
            Lcol, Matrix.of_apply, hfp]
          rw [h1]
          have hv' := hval_eq r.val.val hr_ne (eC.symm j).val.val
          rw [hv']; ring
      have hUA_col0 : ∀ r : ↥(R.erase ⟨pi, hpi_lt⟩), (U * Are) (Sum.inr r) (Sum.inl ()) = 0 := by
        intro r
        rw [hUA (Sum.inr r) (Sum.inl ())]
        simp only [eC, finsetEraseEquiv, Equiv.coe_fn_symm_mk]
        cases hf' : findRow r.val.val S' with
        | none => rfl
        | some row => exact hpj_zero r.val.val row hf'
      -- Step 2: compute `(U * Are * V1)`
      have hUAV1 : ∀ i j,
          (U * Are * V1) i j =
            match i, j with
            | Sum.inl _, Sum.inl _ => (rowGet prow pj : M32)
            | Sum.inl _, Sum.inr _ => 0
            | Sum.inr _, Sum.inl _ => 0
            | Sum.inr r, Sum.inr c => subMatOf S' (R.erase ⟨pi, hpi_lt⟩) (C.erase ⟨pj, hpj_lt⟩) r c := by
        intro i j
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
        change (U * Are) i (Sum.inl ()) * V1 (Sum.inl ()) j +
          ∑ x : ↥(C.erase ⟨pj, hpj_lt⟩), (U * Are) i (Sum.inr x) * V1 (Sum.inr x) j = _
        cases i with
        | inl u1 =>
          cases u1
          cases j with
          | inl u2 =>
            cases u2
            simp [V1, hUA, eC, finsetEraseEquiv]
          | inr c =>
            simp only [V1, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.neg_apply,
              Matrix.one_apply, Rrow, Matrix.of_apply]
            have hsum : ∑ x : ↥(C.erase ⟨pj, hpj_lt⟩),
                (U * Are) (Sum.inl ()) (Sum.inr x) * (if x = c then (1 : M32) else 0) =
                (U * Are) (Sum.inl ()) (Sum.inr c) := by
              rw [Finset.sum_eq_single c]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact (h (mem_univ c)).elim
            rw [hsum, hUA (Sum.inl ()) (Sum.inl ()), hUA (Sum.inl ()) (Sum.inr c)]
            simp only [eC, finsetEraseEquiv, Equiv.coe_fn_symm_mk]
            have hdvd : 2 ^ v ∣ rowGet prow c.val.val := rowGet_dvd_of_rowAllDiv prow halldiv c.val.val
            have hmul : (rowGet prow pj : M32) * -(((rowGet prow c.val.val / 2 ^ v : ℕ) : M32) * (uinv : M32)) =
                -(rowGet prow c.val.val : M32) := by
              calc (rowGet prow pj : M32) * -(((rowGet prow c.val.val / 2 ^ v : ℕ) : M32) * (uinv : M32))
                  = -(((rowGet prow c.val.val / 2 ^ v : ℕ) : M32) * ((rowGet prow pj : M32) * (uinv : M32))) := by ring
                _ = -(((rowGet prow c.val.val / 2 ^ v : ℕ) : M32) * ((2 ^ v : ℕ) : M32)) := by rw [hdiv_p]
                _ = -(((rowGet prow c.val.val / 2 ^ v * 2 ^ v : ℕ) : M32)) := by rw [Nat.cast_mul]
                _ = -(rowGet prow c.val.val : M32) := by rw [Nat.div_mul_cancel hdvd]
            rw [hmul, neg_add_cancel]
        | inr r =>
          cases j with
          | inl u2 =>
            cases u2
            simp [V1, hUA_col0 r]
          | inr c =>
            simp only [V1, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.neg_apply,
              Matrix.one_apply, hUA_col0 r, zero_mul, zero_add]
            rw [Finset.sum_eq_single c]
            · simp [hUA, subMatOf, eC, finsetEraseEquiv]
            · intro x _ hxc; simp [hxc]
            · intro h; exact (h (mem_univ c)).elim
      -- Step 3: multiply on the right by `V2`
      rw [← Matrix.mul_assoc]
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
      change (U * Are * V1) i (Sum.inl ()) * V2 (Sum.inl ()) j +
        ∑ x : ↥(C.erase ⟨pj, hpj_lt⟩), (U * Are * V1) i (Sum.inr x) * V2 (Sum.inr x) j = _
      cases i with
      | inl u1 =>
        cases u1
        cases j with
        | inl u2 =>
          cases u2
          simp [V2, hUAV1, D2, hdiv_p]
        | inr c =>
          simp [V2, hUAV1]
      | inr r =>
        cases j with
        | inl u2 =>
          cases u2
          simp [V2, hUAV1]
        | inr c =>
          simp only [V2, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.one_apply, hUAV1]
          rw [Finset.sum_eq_single c]
          · simp
          · intro x _ hxc; simp [hxc]
          · intro h; exact (h (mem_univ c)).elim

/-- Multi-step soundness: `runSteps` reduces `subMatOf S R C` to its pivot powers plus remaining zero block. -/
lemma runSteps_kerCardRect {n : ℕ} :
    ∀ (steps : List (ℕ × ℕ × ℕ × ℕ)) (S Sfin : SparseMat) (R C : Finset (Fin n)),
      SparseInv S R C →
      runSteps n S steps = some Sfin →
      allEmpty Sfin = true →
      ∀ (r : ℕ) (hr : r ≤ 15),
        letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
        kerCardRect ((subMatOf S R C).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
          2 ^ ((steps.map fun p => min r p.2.2.1).sum + Sfin.length * r) := by
  intro steps
  induction steps with
  | nil =>
    intro S Sfin R C hInv hrun hempty r hr
    have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    simp only [runSteps, Option.some.injEq] at hrun
    subst hrun
    simp only [List.map_nil, List.sum_nil, zero_add]
    have hzero : (subMatOf S R C).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r))) = 0 := by
      ext i j
      simp only [Matrix.map_apply, subMatOf, Matrix.of_apply, Matrix.zero_apply]
      cases hf : findRow i.val.val S with
      | none => simp
      | some row =>
        have hmem := findRow_mem_of_some hf
        have hrow_nil : row = [] := by
          clear hf hInv
          induction S with
          | nil => simp at hmem
          | cons hd tl ih =>
            rcases hd with ⟨i0, r0⟩
            cases r0 with
            | nil =>
              simp only [allEmpty] at hempty
              rcases List.mem_cons.mp hmem with heq | htl
              · exact (Prod.mk.inj heq).2
              · exact ih hempty htl
            | cons _ _ => simp [allEmpty] at hempty
        subst hrow_nil; simp [rowGet]
    rw [hzero]
    unfold kerCardRect
    have hcard_eq : Nat.card {x : ↥C → ZMod (2 ^ r) // (0 : Matrix ↥R ↥C (ZMod (2 ^ r))).mulVec x = 0} =
        Nat.card (↥C → ZMod (2 ^ r)) := by
      refine Nat.card_congr ?_
      exact
        { toFun := Subtype.val
          invFun := fun x => ⟨x, by simp⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [ZMod.card, prod_const, card_univ, Fintype.card_coe, ← pow_mul]
    congr 1
    have hcardR : R.card = S.length := by
      have hcard_map : (S.map Prod.fst).length = S.length := List.length_map ..
      rw [← hcard_map, ← List.toFinset_card_of_nodup hInv.nodup]
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; rw [List.mem_toFinset]; exact (hInv.rows_eq i).mp hi
      · intro i _ j _ h; exact Fin.ext h
      · intro k hk
        rw [List.mem_toFinset] at hk
        rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
        exact ⟨⟨p.1, hInv.rows_lt p hp⟩, (hInv.rows_eq _).mpr hk, rfl⟩
    rw [← hInv.sq, hcardR, mul_comm]
  | cons hd tl ih =>
    intro S Sfin R C hInv hrun hempty r hr
    have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    rcases hd with ⟨pi, pj, v, uinv⟩
    simp only [runSteps] at hrun
    cases hstep : elimStep n S pi pj v uinv with
    | none => rw [hstep] at hrun; simp at hrun
    | some S' =>
      rw [hstep] at hrun
      rcases elimStep_sound hInv hstep with ⟨hpi, hpj, _, _, hInv', hEq⟩
      have hdvd : 2 ^ r ∣ 32768 := Nat.pow_dvd_pow 2 hr
      have hEq_r := zmodEquivRect_cast hdvd hEq
      have hkc := kerCardRect_eq_of_equiv hEq_r
      rw [hkc]
      have hmap_fb : (Matrix.fromBlocks (Matrix.diagonal fun _ : Unit => ((2 ^ v : ℕ) : M32)) 0 0
          (subMatOf S' (R.erase ⟨pi, hpi⟩) (C.erase ⟨pj, hpj⟩))).map (ZMod.castHom hdvd (ZMod (2 ^ r))) =
          Matrix.fromBlocks (Matrix.diagonal fun _ : Unit => (((2 ^ v : ℤ) : ZMod (2 ^ r)))) 0 0
          ((subMatOf S' (R.erase ⟨pi, hpi⟩) (C.erase ⟨pj, hpj⟩)).map (ZMod.castHom hdvd (ZMod (2 ^ r)))) := by
        ext x y
        cases x with
        | inl u1 =>
          cases u1
          cases y with
          | inl u2 =>
            cases u2
            simp only [Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq,
              Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
          | inr c => simp [Matrix.fromBlocks]
        | inr a =>
          cases y with
          | inl u2 => cases u2; simp [Matrix.fromBlocks]
          | inr c => simp [Matrix.fromBlocks]
      rw [hmap_fb, kerCardRect_fromBlocks_zero]
      have h1x1 : kerCardRect (Matrix.diagonal fun _ : Unit => (((2 ^ v : ℤ) : ZMod (2 ^ r)))) =
          2 ^ min r v := by
        change kerCard (Matrix.diagonal fun _ : Unit => (((2 ^ v : ℤ) : ZMod (2 ^ r)))) = 2 ^ min r v
        rw [kerCard_diagonal_zmod_pow Nat.prime_two]
        have hne0 : (2 ^ v : ℤ) ≠ 0 := by positivity
        have habs : (2 ^ v : ℤ).natAbs = 2 ^ v := by exact_mod_cast Int.natAbs_pow 2 v
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        simp [hne0, habs]
      rw [h1x1, ih S' Sfin (R.erase ⟨pi, hpi⟩) (C.erase ⟨pj, hpj⟩) hInv' hrun hempty r hr,
        ← pow_add]
      congr 1
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Initial `SparseInv` for a canonical `n`-row sparse matrix with rows `0, 1, ..., n-1`. -/
def initRowsOk (n : ℕ) (S : SparseMat) : Bool :=
  (S.map Prod.fst == List.range n) && validSparseB n S

lemma sparseInv_of_initRowsOk {n : ℕ} {S : SparseMat} (h : initRowsOk n S = true) :
    SparseInv S (univ : Finset (Fin n)) (univ : Finset (Fin n)) := by
  simp only [initRowsOk, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hmap, hval⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [hmap]; exact List.nodup_range
  · intro i; rw [hmap, List.mem_range]; simp
  · intro p hp
    have hmem : p.1 ∈ List.range n := hmap ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
    exact List.mem_range.mp hmem
  · intro p hp
    have hf := findRow_eq_some_of_mem (hmap ▸ List.nodup_range) hp
    exact (findRow_sorted hval hf).1
  · intro p _ j hj; exact (hj (mem_univ j)).elim

/-- Top-level verified 2-adic kernel size theorem for any `n × n` sparse matrix `S`. -/
theorem sparseToMat_kerCard_of_runSteps {n : ℕ} {S Sfin : SparseMat}
    {steps : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : initRowsOk n S = true)
    (hrun : runSteps n S steps = some Sfin)
    (hempty : allEmpty Sfin = true)
    (r : ℕ) (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((sparseToMat n S).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      2 ^ ((steps.map fun p => min r p.2.2.1).sum + Sfin.length * r) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  have hInv := sparseInv_of_initRowsOk hok
  have hrect := runSteps_kerCardRect steps S Sfin (univ : Finset (Fin n)) (univ : Finset (Fin n)) hInv hrun hempty r hr
  have heq_sub : ZModEquivRect (sparseToMat n S) (subMatOf S (univ : Finset (Fin n)) (univ : Finset (Fin n))) := by
    let e : Fin n ≃ ↥(univ : Finset (Fin n)) :=
      { toFun := fun i => ⟨i, mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨e, e, 1, 1, 1, 1, Matrix.one_mul 1, Matrix.one_mul 1, Matrix.one_mul 1, Matrix.one_mul 1, ?_⟩
    ext i j; simp [sparseToMat, subMatOf, e]
  have hkc := kerCardRect_eq_of_equiv (zmodEquivRect_cast (Nat.pow_dvd_pow 2 hr) heq_sub)
  change kerCardRect ((sparseToMat n S).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) = _
  rw [hkc, hrect]


/-! ## Module DecompData -/


def spM1 : SparseMat :=
[
  (0, [(1, 32767)]),
  (1, [(1, 2)])
]

def spV3 : SparseMat :=
[
  (0, [(1, 32767)]),
  (1, [(1, 2), (2, 32766)]),
  (2, [(2, 4), (3, 32765)]),
  (3, [(3, 6)])
]

def spA8 : SparseMat :=
[
  (0, [(1, 32767)]),
  (1, [(1, 2), (2, 32766), (3, 32766)]),
  (2, [(2, 4), (4, 32766), (5, 32767)]),
  (3, [(3, 4), (4, 32767), (5, 32766)]),
  (4, [(4, 6), (6, 32766)]),
  (5, [(5, 6), (6, 32766)]),
  (6, [(6, 8), (7, 32763)]),
  (7, [(7, 10)])
]

def spV7 : SparseMat :=
[
  (0, [(1, 32767)]),
  (1, [(1, 2), (2, 32766)]),
  (2, [(2, 4), (3, 32765)]),
  (3, [(3, 6), (4, 32764)]),
  (4, [(4, 8), (5, 32763)]),
  (5, [(5, 10), (6, 32762)]),
  (6, [(6, 12), (7, 32761)]),
  (7, [(7, 14)])
]

def spQ8 : SparseMat :=
[
  (0, [(0, 1)]),
  (1, [(1, 1), (2, 1), (4, 1)]),
  (2, [(3, 1), (5, 1), (6, 1)]),
  (3, [(7, 1)]),
  (4, [(1, 7), (3, 2), (4, 32767), (5, 3), (7, 1)]),
  (5, [(3, 3), (6, 32767), (7, 1)]),
  (6, [(1, 6), (2, 32767), (3, 2), (4, 32767), (5, 3), (6, 32767), (7, 1)]),
  (7, [(3, 1), (5, 32767)])
]

def spQ8inv : SparseMat :=
[
  (0, [(0, 1)]),
  (1, [(1, 28087), (2, 8426), (3, 24342), (5, 13107), (6, 28087), (7, 27151)]),
  (2, [(1, 4681), (2, 30895), (3, 1872), (4, 1), (5, 26215), (6, 4680), (7, 12170)]),
  (3, [(2, 19661), (3, 13107), (5, 19661), (7, 19661)]),
  (4, [(1, 1), (2, 26215), (3, 6554), (4, 32767), (5, 26214), (6, 1), (7, 26215)]),
  (5, [(2, 19661), (3, 13107), (5, 19661), (7, 19660)]),
  (6, [(2, 26215), (3, 6554), (5, 26214), (7, 26215)]),
  (7, [(3, 1)])
]

def spQ16 : SparseMat :=
[
  (0, [(0, 51), (1, 18), (2, 9), (3, 3), (4, 6308), (5, 14570), (6, 14567), (7, 7283), (8, 10928), (9, 21847), (10, 21846), (11, 10923), (12, 1)]),
  (1, [(1, 15), (2, 33), (3, 15), (4, 20203), (5, 13582), (6, 13585), (7, 18210), (8, 1672), (9, 7290), (10, 7290), (11, 3643), (12, 10), (13, 6), (14, 3), (15, 1)]),
  (2, [(3, 24448), (5, 30800), (6, 10704), (7, 14152), (8, 3981), (9, 7309), (10, 29048), (11, 23834), (12, 21314), (13, 32766), (14, 23107), (15, 3)]),
  (3, [(3, 8329), (5, 14879), (6, 2213), (7, 28555), (8, 14550), (9, 8913), (10, 19945), (11, 23505), (12, 30326), (13, 10924), (14, 20592), (15, 21846)]),
  (4, [(7, 24739), (9, 25148), (10, 7012), (11, 15002), (12, 7056), (13, 2531), (14, 8089), (15, 7205)]),
  (5, [(7, 20938), (9, 667), (10, 18805), (11, 4857), (12, 20739), (13, 5419), (14, 32620), (15, 14643)]),
  (6, [(11, 25817), (13, 5951), (14, 5957), (15, 29787)]),
  (7, [(15, 5957)]),
  (8, [(2, 13), (4, 3445), (6, 15526), (8, 32764), (10, 28745), (12, 32765)]),
  (9, [(3, 13), (5, 3445), (6, 5174), (7, 15526), (8, 6898), (9, 32764), (10, 14372), (11, 28745), (13, 32765), (14, 20696)]),
  (10, [(7, 5174), (9, 6898), (10, 27019), (11, 14372), (12, 10347), (14, 29318), (15, 20696)]),
  (11, [(11, 27019), (13, 10347), (15, 29318)]),
  (12, [(1, 15), (2, 19662), (3, 1), (4, 29125), (5, 14568), (6, 14566), (7, 7282), (8, 32765), (9, 21846), (10, 8740), (12, 32766), (14, 19662)]),
  (13, [(3, 19675), (5, 4), (6, 19655), (7, 7), (8, 25488), (9, 7285), (10, 26937), (11, 12382), (12, 32767), (14, 6550), (15, 19662)]),
  (14, [(7, 19660), (9, 21847), (10, 21846), (11, 8738), (12, 21849), (13, 10927), (14, 10921), (15, 28398)]),
  (15, [(11, 10923), (14, 3), (15, 2)])
]

def spQ16inv : SparseMat :=
[
  (0, [(0, 31483), (1, 21775), (2, 4569), (3, 6091), (4, 4121), (5, 10426), (6, 13773), (7, 14246), (8, 20076), (9, 23819), (10, 2584), (11, 6333), (12, 12535), (13, 20767), (14, 32742), (15, 6652)]),
  (1, [(1, 11125), (2, 1486), (3, 7768), (4, 18727), (5, 5665), (6, 18242), (7, 29255), (8, 27131), (9, 14), (10, 1977), (11, 15958), (12, 17274), (13, 5543), (14, 18920), (15, 6090)]),
  (2, [(1, 26741), (2, 7441), (3, 29545), (4, 26201), (5, 12633), (6, 16452), (7, 8940), (8, 26842), (9, 7495), (10, 9202), (11, 29354), (12, 6027), (13, 330), (14, 9611), (15, 28128)]),
  (3, [(2, 27608), (3, 18983), (4, 6210), (5, 6271), (6, 26287), (7, 10514), (9, 21383), (10, 12121), (11, 7112), (13, 3333), (14, 25987), (15, 17008)]),
  (4, [(1, 15603), (2, 16347), (3, 14641), (4, 11111), (5, 1433), (6, 15288), (7, 19282), (8, 4179), (9, 15595), (10, 20955), (11, 10080), (12, 17165), (13, 21898), (14, 13159), (15, 10792)]),
  (5, [(2, 24438), (3, 20499), (4, 27926), (5, 20859), (6, 11349), (7, 10496), (9, 5720), (10, 12767), (11, 1375), (13, 2855), (14, 7723), (15, 3212)]),
  (6, [(2, 10992), (3, 8177), (4, 31717), (5, 9728), (6, 18205), (7, 226), (9, 23237), (10, 31597), (11, 8210), (13, 2034), (14, 1765), (15, 6897)]),
  (7, [(4, 29011), (5, 20264), (6, 18118), (7, 2815), (10, 18524), (11, 7915), (14, 20228), (15, 9929)]),
  (8, [(2, 30693), (3, 19392), (4, 20776), (5, 21039), (6, 1055), (7, 4883), (9, 4784), (10, 655), (11, 29168), (13, 17008), (14, 7220), (15, 31460)]),
  (9, [(4, 25024), (5, 1727), (6, 644), (7, 11861), (10, 16459), (11, 28827), (14, 17786), (15, 16580)]),
  (10, [(4, 1626), (5, 10197), (6, 12360), (7, 10659), (10, 15146), (11, 27018), (14, 22923), (15, 16657)]),
  (11, [(6, 31157), (7, 23281), (11, 19871), (15, 20413)]),
  (12, [(4, 4192), (5, 16081), (6, 290), (7, 6331), (10, 14063), (11, 19608), (14, 14801), (15, 30653)]),
  (13, [(6, 7019), (7, 21189), (11, 1540), (15, 10851)]),
  (14, [(6, 179), (7, 20473), (11, 1433), (15, 5014)]),
  (15, [(7, 25485)])
]

def spQ32 : SparseMat :=
[
  (0, [(0, 32507), (1, 21229), (2, 752), (3, 26958), (4, 4536), (5, 4108), (6, 22070), (7, 28601), (8, 8089), (9, 18881), (10, 4270), (11, 20179), (12, 27144), (13, 18963), (14, 21881), (15, 16), (16, 28505), (17, 28466), (18, 15136), (19, 18490), (20, 20976), (21, 22485), (22, 17476), (23, 5888), (24, 10970), (25, 30589), (26, 27264), (27, 15294), (28, 4), (29, 2), (30, 2), (31, 1)]),
  (1, [(1, 22817), (2, 31003), (3, 12453), (4, 23435), (5, 9333), (6, 15312), (7, 12602), (8, 9484), (9, 1323), (10, 26609), (11, 17225), (12, 31568), (13, 19886), (14, 5534), (15, 32382), (16, 3364), (17, 21342), (18, 3374), (19, 30148), (20, 2057), (21, 28975), (22, 27504), (23, 1292), (24, 11202), (25, 3590), (26, 162), (27, 21385), (28, 22042), (29, 21853), (30, 5228), (31, 10924)]),
  (2, [(3, 30841), (5, 30177), (6, 11907), (7, 26113), (8, 13951), (9, 27813), (10, 15988), (11, 24045), (12, 24635), (13, 18113), (14, 20028), (15, 10086), (16, 18540), (17, 30842), (18, 20936), (19, 7102), (20, 15812), (21, 16571), (22, 2891), (23, 31298), (24, 4583), (25, 8790), (26, 3063), (27, 24695), (28, 5373), (29, 25419), (30, 1670), (31, 17843)]),
  (3, [(7, 28745), (9, 17149), (10, 23775), (11, 32717), (13, 27177), (14, 24643), (15, 27597), (16, 16075), (17, 22405), (18, 28368), (19, 602), (20, 21455), (21, 15445), (22, 31020), (23, 2321), (24, 5868), (25, 26479), (26, 22209), (27, 18311), (28, 7815), (29, 14193), (30, 24288), (31, 1634)]),
  (4, [(11, 53), (15, 5337), (17, 24569), (18, 16075), (19, 27157), (21, 31901), (22, 16311), (23, 23081), (24, 32215), (25, 18489), (26, 760), (27, 18935), (28, 7712), (29, 13763), (30, 9667), (31, 4665)]),
  (5, [(19, 24569), (23, 9109), (25, 28189), (26, 25647), (27, 8797), (28, 16023), (29, 9021), (30, 7676), (31, 18023)]),
  (6, [(27, 28189), (29, 17693), (30, 16023), (31, 9021)]),
  (7, [(31, 17693)]),
  (8, [(1, 32168), (2, 10063), (3, 5132), (4, 3959), (5, 13544), (6, 17833), (7, 17680), (8, 7786), (9, 40), (10, 2867), (11, 13), (12, 2608), (13, 7602), (14, 13946), (15, 20178), (16, 30922), (17, 855), (18, 26034), (19, 27731), (20, 11530), (21, 26061), (22, 30306), (23, 7566), (24, 27625), (25, 21850), (26, 15985), (27, 1), (28, 32758), (29, 1), (30, 32762)]),
  (9, [(3, 31967), (5, 9039), (6, 11124), (7, 31325), (8, 25114), (9, 1946), (10, 31984), (11, 5421), (12, 2702), (13, 32056), (14, 15258), (15, 1376), (16, 25564), (17, 706), (18, 25470), (19, 21853), (20, 32418), (21, 1480), (22, 24293), (23, 3440), (24, 17458), (25, 4961), (26, 12425), (27, 10115), (28, 7133), (29, 10926), (30, 14439)]),
  (10, [(7, 26296), (9, 2866), (10, 16938), (11, 21316), (13, 24442), (14, 27553), (15, 31567), (16, 12775), (17, 25951), (18, 544), (19, 15565), (20, 17628), (21, 19080), (22, 32582), (23, 30361), (24, 23851), (25, 26188), (26, 27754), (27, 15268), (28, 3993), (29, 13011), (30, 22393), (31, 27650)]),
  (11, [(7, 17596), (9, 400), (10, 23911), (11, 32516), (13, 19428), (14, 2432), (15, 20663), (16, 20894), (17, 19777), (18, 17295), (19, 19993), (20, 14365), (21, 10814), (22, 31827), (23, 9060), (24, 31983), (25, 18996), (26, 9847), (27, 27410), (28, 1869), (29, 8406), (30, 20016), (31, 10320)]),
  (12, [(11, 10763), (15, 548), (17, 15354), (18, 3790), (19, 435), (21, 31993), (22, 12254), (23, 15799), (24, 6552), (25, 11303), (26, 32237), (27, 29193), (28, 28965), (29, 595), (30, 17678), (31, 30464)]),
  (13, [(11, 8238), (15, 7589), (17, 25875), (19, 4796), (23, 15838), (25, 19323), (26, 12917), (27, 28568), (28, 12585), (29, 22909), (30, 5817), (31, 26224)]),
  (14, [(19, 3790), (23, 12254), (25, 6552), (26, 19851), (27, 12386), (28, 20183), (29, 8782), (30, 26951), (31, 23495)]),
  (15, [(27, 19851), (29, 20183), (31, 26951)]),
  (16, [(1, 1481), (2, 9448), (3, 10938), (4, 3353), (5, 20984), (6, 6312), (7, 21853), (8, 763), (9, 29807), (10, 30506), (11, 21847), (12, 884), (13, 18932), (14, 8162), (15, 10927), (16, 15984), (17, 24251), (18, 4074), (20, 12325), (21, 16408), (22, 16085), (23, 10924), (24, 485), (25, 5414), (26, 19993), (27, 4369), (28, 10916), (30, 27818)]),
  (17, [(3, 21821), (5, 28402), (6, 177), (7, 16358), (8, 5180), (9, 21807), (10, 22435), (11, 5705), (12, 4938), (13, 32660), (14, 13628), (15, 5238), (16, 4010), (17, 14560), (18, 27946), (19, 17410), (20, 18767), (21, 14316), (22, 28181), (23, 21570), (24, 20940), (25, 5723), (26, 11931), (27, 3565), (28, 13401), (29, 5218), (30, 29309), (31, 16895)]),
  (18, [(7, 21238), (9, 1352), (10, 22324), (11, 31241), (13, 21343), (14, 6030), (15, 31867), (16, 17587), (17, 5041), (18, 1263), (19, 592), (20, 15260), (21, 9507), (22, 5845), (23, 8527), (24, 3333), (25, 26895), (26, 29927), (27, 14693), (28, 8860), (29, 10302), (30, 30197), (31, 17075)]),
  (19, [(7, 3988), (9, 7833), (10, 23544), (11, 12212), (13, 9636), (14, 15756), (15, 13543), (16, 18820), (17, 5981), (18, 23251), (19, 25907), (20, 6269), (21, 31192), (22, 4790), (23, 21638), (24, 10332), (25, 11666), (26, 17261), (27, 2470), (28, 19671), (29, 22602), (30, 3783), (31, 6546)]),
  (20, [(11, 8393), (15, 23828), (17, 32160), (18, 10260), (19, 23053), (21, 3758), (22, 18977), (23, 21802), (24, 29514), (25, 2764), (26, 20152), (27, 20405), (28, 7414), (29, 18939), (30, 22652), (31, 11299)]),
  (21, [(11, 19652), (15, 23995), (18, 12451), (19, 19411), (23, 32615), (25, 17625), (26, 21377), (27, 11628), (28, 31933), (29, 10877), (30, 30313), (31, 20302)]),
  (22, [(19, 18464), (23, 1206), (25, 15143), (26, 23842), (27, 15503), (28, 835), (29, 21891), (30, 25167), (31, 21527)]),
  (23, [(27, 22571), (30, 835), (31, 7693)]),
  (24, [(3, 10936), (5, 24524), (6, 4132), (7, 21852), (8, 20417), (9, 6318), (10, 22144), (11, 21848), (12, 18947), (13, 24522), (14, 24996), (15, 10926), (16, 524), (17, 28403), (18, 9648), (19, 1), (20, 16556), (21, 17480), (22, 11785), (23, 10924), (24, 12133), (25, 10439), (26, 29104), (27, 10923), (28, 29489), (29, 31555), (30, 22940)]),
  (25, [(7, 28656), (9, 24061), (10, 17161), (11, 17542), (13, 18951), (14, 9987), (15, 16750), (16, 25965), (17, 22374), (18, 31216), (19, 27131), (20, 25199), (21, 1998), (22, 8784), (23, 7421), (24, 18396), (25, 8497), (26, 11447), (27, 6777), (28, 14803), (29, 25852), (30, 24257), (31, 10806)]),
  (26, [(11, 31725), (15, 9991), (17, 7761), (18, 3921), (19, 31218), (21, 25199), (22, 5999), (23, 16070), (25, 192), (26, 9920), (27, 7809), (29, 240), (30, 28784), (31, 31541)]),
  (27, [(19, 18485), (23, 5999), (27, 24484), (31, 14221)]),
  (28, [(3, 10969), (5, 6703), (6, 27051), (7, 32468), (8, 16045), (9, 31743), (10, 31344), (11, 10934), (12, 80), (13, 28431), (14, 30598), (15, 6591), (16, 2319), (17, 17475), (18, 2934), (19, 25932), (20, 28985), (21, 26100), (22, 10924), (23, 2509), (24, 10965), (25, 12667), (26, 29906), (27, 1392), (28, 31939), (29, 19262), (30, 24620), (31, 1)]),
  (29, [(7, 12555), (9, 31501), (10, 7459), (11, 18751), (13, 22160), (14, 25754), (15, 32065), (16, 27532), (17, 24336), (18, 18333), (19, 24348), (20, 23771), (21, 13190), (22, 12293), (23, 13318), (24, 18748), (25, 22113), (26, 23085), (27, 22783), (28, 27031), (29, 6714), (30, 17277), (31, 18064)]),
  (30, [(11, 13284), (15, 20831), (17, 32011), (18, 32153), (19, 7422), (21, 3838), (22, 29076), (23, 27546), (24, 32555), (25, 2674), (26, 26598), (27, 8300), (28, 25576), (29, 32272), (30, 19397), (31, 13081)]),
  (31, [(19, 21317), (25, 11123), (26, 1171), (27, 11080), (28, 26285), (29, 24566), (30, 16070), (31, 15817)])
]

def spQ32inv : SparseMat :=
[
  (0, [(0, 23603), (1, 16497), (2, 6966), (3, 4653), (4, 24363), (5, 32603), (6, 19924), (7, 28831), (8, 21803), (9, 23780), (10, 10986), (11, 6489), (12, 3643), (13, 25474), (14, 9956), (15, 5036), (16, 13312), (17, 728), (18, 18125), (19, 21560), (20, 20650), (21, 6887), (22, 30845), (23, 10079), (24, 24426), (25, 11436), (26, 11481), (27, 16405), (28, 2699), (29, 19306), (30, 637), (31, 319)]),
  (1, [(1, 22929), (2, 32487), (3, 3943), (4, 3308), (5, 22263), (6, 9572), (7, 4405), (8, 12923), (9, 27708), (10, 8943), (11, 7265), (12, 20155), (13, 16826), (14, 168), (15, 26499), (16, 10968), (17, 7976), (18, 30062), (19, 29595), (20, 17100), (21, 620), (22, 23409), (23, 14648), (24, 13945), (25, 9080), (26, 14427), (27, 12704), (28, 29316), (29, 148), (30, 31481), (31, 13037)]),
  (2, [(1, 28649), (2, 12177), (3, 8016), (4, 1694), (5, 25997), (6, 10511), (7, 24723), (8, 7754), (9, 23781), (10, 28925), (11, 9083), (12, 29917), (13, 2897), (14, 2128), (15, 736), (16, 17327), (17, 6988), (18, 19425), (19, 14360), (20, 24771), (21, 24120), (22, 8405), (23, 20591), (24, 28761), (25, 1345), (26, 17120), (27, 29272), (28, 13029), (29, 1381), (30, 25867), (31, 17112)]),
  (3, [(2, 14479), (3, 6679), (4, 23303), (5, 13722), (6, 4358), (7, 6989), (9, 3509), (10, 31023), (11, 22563), (12, 8099), (13, 13072), (14, 18), (15, 19611), (17, 12239), (18, 31378), (19, 4082), (20, 25201), (21, 27084), (22, 6136), (23, 25220), (24, 5253), (25, 7192), (26, 12960), (27, 4612), (28, 22772), (29, 14641), (30, 32751), (31, 18599)]),
  (4, [(1, 4567), (2, 26002), (3, 13789), (4, 15314), (5, 9669), (6, 1983), (7, 1618), (8, 1253), (9, 6266), (10, 9312), (11, 25046), (12, 14781), (13, 29825), (14, 21914), (15, 27649), (16, 10617), (17, 28204), (18, 7059), (19, 24749), (20, 14579), (21, 14177), (22, 9722), (23, 30806), (24, 23430), (25, 10921), (26, 30549), (27, 25025), (28, 12395), (29, 16406), (30, 8936), (31, 1340)]),
  (5, [(2, 31941), (3, 9474), (4, 5389), (5, 21322), (6, 732), (7, 7155), (9, 19534), (10, 21389), (11, 3793), (12, 27194), (13, 7749), (14, 7064), (15, 11151), (17, 15545), (18, 28166), (19, 24562), (20, 27454), (21, 25680), (22, 5872), (23, 10881), (24, 32393), (25, 3201), (26, 16942), (27, 2573), (28, 16900), (29, 14083), (30, 8035), (31, 4316)]),
  (6, [(2, 18465), (3, 30556), (4, 31365), (5, 16148), (6, 13746), (7, 32056), (9, 22219), (10, 31911), (11, 21435), (12, 10404), (13, 16637), (14, 15818), (15, 16437), (17, 23880), (18, 3202), (19, 17990), (20, 10455), (21, 7413), (22, 24406), (23, 7503), (24, 2761), (25, 16189), (26, 18082), (27, 9180), (28, 16706), (29, 25632), (30, 11417), (31, 20410)]),
  (7, [(3, 30079), (4, 31808), (5, 1415), (6, 14700), (7, 26152), (10, 10508), (11, 27428), (12, 19445), (13, 23861), (14, 9466), (15, 7042), (18, 27258), (19, 16314), (20, 31570), (21, 29510), (22, 2218), (23, 25528), (25, 23637), (26, 28080), (27, 11208), (29, 26258), (30, 29350), (31, 19427)]),
  (8, [(2, 20623), (3, 6715), (4, 16382), (5, 19731), (6, 15352), (7, 4836), (9, 12296), (10, 1013), (11, 3971), (12, 2149), (13, 18173), (14, 31401), (15, 12412), (17, 8642), (18, 4421), (19, 3097), (20, 2158), (21, 28541), (22, 1332), (23, 28184), (24, 8477), (25, 30306), (26, 27116), (27, 30491), (28, 8951), (29, 14604), (30, 26800), (31, 2928)]),
  (9, [(3, 22037), (4, 9883), (5, 17741), (6, 18511), (7, 29049), (10, 30134), (11, 4009), (12, 20318), (13, 23209), (14, 10042), (15, 1099), (18, 22550), (19, 10860), (20, 22689), (21, 4025), (22, 1618), (23, 15808), (25, 8959), (26, 13320), (27, 19715), (29, 32313), (30, 16146), (31, 31253)]),
  (10, [(3, 28173), (4, 23021), (5, 19708), (6, 24918), (7, 21715), (10, 14640), (11, 14626), (12, 16165), (13, 31565), (14, 28784), (15, 3252), (18, 24928), (19, 24369), (20, 7841), (21, 17829), (22, 23416), (23, 7411), (25, 7257), (26, 19303), (27, 6549), (29, 18381), (30, 20591), (31, 12665)]),
  (11, [(4, 11361), (5, 19031), (6, 26891), (7, 5189), (12, 14963), (13, 2050), (14, 7017), (15, 12441), (20, 11803), (21, 23082), (22, 6014), (23, 15234), (26, 768), (27, 3661), (30, 2777), (31, 12381)]),
  (12, [(2, 31043), (3, 1079), (4, 12413), (5, 10295), (6, 29269), (7, 5559), (9, 26724), (10, 9131), (11, 21509), (12, 5696), (13, 24549), (14, 28796), (15, 21406), (17, 14286), (18, 26749), (19, 19869), (20, 20120), (21, 6196), (22, 22549), (23, 13123), (24, 16052), (25, 15408), (26, 22102), (27, 7660), (28, 11003), (29, 20844), (30, 2224), (31, 9137)]),
  (13, [(3, 1361), (4, 31535), (5, 29362), (6, 18793), (7, 6582), (10, 28293), (11, 30786), (12, 20777), (13, 13002), (14, 15360), (15, 17588), (18, 16736), (19, 4734), (20, 12601), (21, 1273), (22, 23), (23, 24504), (25, 8602), (26, 7493), (27, 8759), (29, 14461), (30, 32728), (31, 23674)]),
  (14, [(3, 19465), (4, 8609), (5, 9553), (6, 10344), (7, 496), (10, 3182), (11, 5212), (12, 28701), (13, 26157), (14, 27990), (15, 32560), (18, 14889), (19, 6132), (20, 429), (21, 4949), (22, 18429), (23, 10828), (25, 15268), (26, 12218), (27, 20198), (29, 363), (30, 300), (31, 15437)]),
  (15, [(4, 16989), (5, 8507), (6, 31558), (7, 23573), (12, 22582), (13, 6771), (14, 17357), (15, 6482), (20, 24810), (21, 10119), (22, 17862), (23, 12031), (26, 27557), (27, 16043), (30, 26899), (31, 25558)]),
  (16, [(3, 30051), (4, 2624), (5, 29126), (6, 2499), (7, 23691), (10, 5803), (11, 18122), (12, 6621), (13, 4008), (14, 14868), (15, 6764), (18, 3749), (19, 2174), (20, 10411), (21, 2875), (22, 30774), (23, 22599), (25, 21924), (26, 26731), (27, 15933), (29, 637), (30, 10974), (31, 19851)]),
  (17, [(4, 19195), (5, 6064), (6, 1142), (7, 29706), (12, 30808), (13, 28706), (14, 19403), (15, 32520), (20, 14044), (21, 26091), (22, 24030), (23, 28676), (26, 23965), (27, 24850), (30, 8081), (31, 24512)]),
  (18, [(4, 463), (5, 23642), (6, 6102), (7, 3901), (12, 9622), (13, 22813), (14, 32429), (15, 7894), (20, 27746), (21, 7572), (22, 5638), (23, 22282), (26, 23347), (27, 27839), (30, 15049), (31, 17034)]),
  (19, [(5, 11697), (6, 29478), (7, 12710), (14, 27176), (15, 13619), (22, 16194), (23, 31230), (27, 12561), (31, 1031)]),
  (20, [(3, 3663), (4, 21484), (5, 31663), (6, 12679), (7, 26494), (10, 31722), (11, 27307), (12, 13212), (13, 4545), (14, 13052), (15, 7062), (18, 19002), (19, 4281), (20, 17491), (21, 32687), (22, 32360), (23, 7683), (25, 18873), (26, 29903), (27, 4112), (29, 26079), (30, 27163), (31, 11980)]),
  (21, [(4, 18631), (5, 12828), (6, 31741), (7, 29192), (12, 12598), (13, 30576), (14, 1063), (15, 31671), (20, 3459), (21, 26492), (22, 25650), (23, 4496), (26, 8116), (27, 6043), (30, 13395), (31, 25861)]),
  (22, [(4, 21595), (5, 2726), (6, 27949), (7, 20483), (12, 10137), (13, 31390), (14, 6753), (15, 30643), (20, 24016), (21, 32550), (22, 5922), (23, 12816), (26, 26750), (27, 5142), (30, 28241), (31, 30200)]),
  (23, [(5, 28117), (6, 13202), (7, 611), (14, 31176), (15, 23619), (22, 25354), (23, 4978), (27, 2628), (31, 14275)]),
  (24, [(4, 14881), (5, 15375), (6, 10723), (7, 28251), (12, 4412), (13, 7640), (14, 4129), (15, 29439), (20, 6298), (21, 726), (22, 18824), (23, 43), (26, 20689), (27, 14654), (30, 10866), (31, 21522)]),
  (25, [(5, 3307), (6, 1169), (7, 23212), (14, 26523), (15, 25810), (22, 24392), (23, 19876), (27, 21201), (31, 3478)]),
  (26, [(5, 4435), (6, 11215), (7, 19683), (14, 19186), (15, 25707), (22, 5199), (23, 3068), (27, 901), (31, 21408)]),
  (27, [(6, 5613), (7, 12217), (15, 21553), (23, 25639)]),
  (28, [(5, 629), (6, 20502), (7, 5300), (14, 581), (15, 9596), (22, 2469), (23, 27308), (27, 8685), (31, 19148)]),
  (29, [(6, 22039), (7, 6838), (15, 18442), (23, 24421)]),
  (30, [(6, 6267), (7, 17172), (15, 30807), (23, 31612)]),
  (31, [(7, 9525)])
]

def piv_b_V7_A8_0 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 2, 1, 1),
  (7, 23, 1, 1),
  (8, 24, 1, 10923),
  (15, 31, 1, 10923),
  (32, 48, 1, 28399),
  (39, 55, 1, 28399),
  (47, 63, 1, 20285),
  (56, 58, 1, 1),
  (57, 60, 1, 10923),
  (1, 4, 1, 10923),
  (6, 22, 1, 1),
  (9, 25, 1, 10923),
  (14, 30, 1, 10923),
  (33, 49, 1, 28399),
  (38, 54, 1, 28399),
  (46, 62, 1, 20285),
  (5, 21, 1, 1),
  (34, 50, 1, 28399),
  (35, 51, 1, 28399),
  (36, 52, 1, 28399),
  (37, 53, 1, 28399),
  (12, 28, 1, 10923),
  (13, 29, 1, 10923),
  (10, 26, 1, 10923),
  (11, 27, 1, 10923),
  (43, 59, 1, 20285),
  (45, 61, 1, 20285),
  (16, 18, 1, 5461),
  (2, 19, 1, 16383),
  (40, 42, 1, 5461),
  (48, 57, 1, 28087),
  (4, 20, 1, 1),
  (23, 39, 2, 10923),
  (31, 47, 2, 19661),
  (30, 46, 2, 19661),
  (22, 38, 2, 10923),
  (29, 45, 2, 19661),
  (3, 12, 2, 1),
  (21, 37, 2, 10923),
  (27, 43, 2, 19661),
  (20, 36, 2, 10923),
  (28, 44, 2, 19661),
  (26, 56, 2, 12171),
  (24, 40, 2, 19661),
  (17, 33, 2, 10923),
  (25, 41, 2, 19661),
  (19, 35, 2, 10923),
  (18, 34, 2, 10923),
  (41, 15, 5, 1911),
  (42, 14, 8, 31483),
  (49, 7, 8, 22771),
  (44, 32, 10, 3641),
  (54, 6, 11, 3641),
  (50, 3, 11, 28087),
  (51, 16, 11, 10923),
  (61, 13, 11, 10923),
  (52, 5, 11, 10923),
  (53, 17, 11, 1),
  (58, 10, 11, 28087),
  (59, 11, 11, 28399),
  (60, 9, 12, 1),
  (55, 1, 14, 1),
  (62, 8, 14, 1)
]

def piv_b_A8_A8_2 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 2, 1, 1),
  (39, 63, 1, 19661),
  (4, 7, 1, 19661),
  (32, 56, 1, 19661),
  (3, 6, 1, 10923),
  (16, 48, 1, 10923),
  (58, 62, 1, 10923),
  (15, 47, 1, 10923),
  (1, 4, 1, 10923),
  (8, 32, 1, 10923),
  (33, 57, 1, 19661),
  (35, 59, 1, 19661),
  (23, 55, 1, 10923),
  (17, 49, 1, 10923),
  (36, 60, 1, 19661),
  (37, 61, 1, 19661),
  (10, 14, 1, 10923),
  (19, 51, 1, 10923),
  (42, 46, 1, 10923),
  (26, 30, 1, 10923),
  (9, 12, 1, 10923),
  (50, 54, 1, 12743),
  (18, 22, 1, 10923),
  (24, 27, 1, 1),
  (34, 38, 1, 10923),
  (40, 35, 1, 16383),
  (25, 28, 1, 10923),
  (20, 23, 1, 19661),
  (21, 52, 1, 5461),
  (41, 36, 1, 5461),
  (28, 31, 1, 19661),
  (6, 15, 1, 19661),
  (11, 43, 2, 10923),
  (57, 39, 2, 1),
  (2, 26, 2, 1),
  (14, 58, 2, 28399),
  (5, 20, 2, 24575),
  (49, 53, 2, 4915),
  (12, 50, 2, 13653),
  (13, 44, 2, 13653),
  (27, 37, 2, 24575),
  (48, 45, 2, 10923),
  (43, 34, 4, 26819),
  (56, 42, 4, 25367),
  (29, 21, 4, 2113),
  (7, 29, 4, 11271),
  (30, 13, 7, 16497),
  (22, 18, 7, 19563),
  (45, 19, 7, 28061),
  (44, 41, 7, 6203),
  (51, 33, 8, 18127),
  (31, 25, 9, 20389),
  (52, 5, 9, 14247),
  (59, 10, 9, 28399),
  (38, 11, 9, 18127),
  (60, 3, 11, 10923),
  (47, 24, 11, 20165),
  (46, 8, 11, 28399),
  (53, 1, 11, 28087),
  (54, 9, 11, 2979),
  (55, 17, 11, 2979),
  (62, 40, 11, 3641),
  (61, 16, 11, 19661),
  (63, 0, 14, 1)
]

def piv_b_V7_V3_2 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 2, 1, 1),
  (3, 11, 1, 1),
  (4, 12, 1, 10923),
  (7, 15, 1, 10923),
  (16, 24, 1, 28399),
  (19, 27, 1, 28399),
  (23, 31, 1, 20285),
  (28, 30, 1, 1),
  (5, 13, 1, 10923),
  (6, 14, 1, 10923),
  (17, 25, 1, 28399),
  (18, 26, 1, 28399),
  (1, 9, 1, 1),
  (21, 29, 1, 20285),
  (20, 28, 1, 20285),
  (2, 7, 1, 10923),
  (24, 23, 2, 1),
  (8, 10, 2, 24575),
  (12, 20, 2, 19661),
  (9, 17, 2, 10923),
  (11, 19, 2, 10923),
  (13, 21, 2, 19661),
  (10, 18, 2, 10923),
  (14, 22, 2, 19661),
  (15, 16, 8, 29177),
  (27, 3, 11, 20165),
  (26, 5, 11, 10923),
  (22, 4, 11, 19661),
  (25, 1, 11, 1),
  (29, 8, 11, 19661),
  (30, 6, 11, 2979),
  (31, 0, 14, 1)
]

def piv_b_A8_V3_4 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 2, 1, 1),
  (19, 31, 1, 19661),
  (28, 30, 1, 1),
  (3, 11, 1, 1),
  (7, 23, 1, 10923),
  (4, 16, 1, 10923),
  (11, 27, 1, 10923),
  (24, 26, 1, 1),
  (20, 22, 1, 1),
  (1, 9, 1, 1),
  (2, 10, 1, 1),
  (17, 29, 1, 20753),
  (8, 14, 1, 16383),
  (12, 21, 1, 10923),
  (6, 18, 1, 10923),
  (13, 25, 1, 16383),
  (5, 24, 2, 13653),
  (14, 19, 2, 13653),
  (16, 28, 2, 28945),
  (9, 15, 2, 13653),
  (10, 17, 4, 28607),
  (21, 7, 4, 2061),
  (15, 3, 7, 12171),
  (18, 6, 7, 20165),
  (25, 13, 7, 11331),
  (22, 20, 7, 11101),
  (23, 8, 9, 1),
  (26, 5, 9, 28087),
  (27, 1, 11, 28399),
  (29, 0, 11, 20165),
  (30, 4, 11, 1),
  (31, 12, 11, 1)
]

def piv_b_V7_M1_4 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 4, 1, 1),
  (1, 5, 1, 1),
  (2, 6, 1, 10923),
  (3, 7, 1, 10923),
  (8, 12, 1, 28399),
  (9, 13, 1, 28399),
  (10, 14, 1, 20285),
  (11, 15, 1, 20285),
  (4, 8, 2, 10923),
  (6, 10, 2, 19661),
  (5, 9, 2, 10923),
  (7, 11, 2, 19661),
  (12, 0, 11, 3641),
  (14, 2, 11, 2979),
  (13, 1, 11, 20165),
  (15, 3, 11, 10923)
]

def piv_b_A8_M1_6 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 4, 1, 1),
  (9, 15, 1, 19661),
  (1, 5, 1, 1),
  (8, 14, 1, 19661),
  (2, 10, 1, 10923),
  (7, 13, 1, 10923),
  (3, 9, 1, 10923),
  (4, 12, 1, 10923),
  (6, 11, 2, 1),
  (5, 7, 4, 20285),
  (10, 8, 4, 2113),
  (11, 3, 7, 12171),
  (12, 6, 7, 6203),
  (13, 1, 9, 19661),
  (14, 2, 9, 7085),
  (15, 0, 11, 20165)
]

def piv_b_V3_V3_6 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 2, 1, 1),
  (3, 11, 1, 1),
  (4, 12, 1, 10923),
  (7, 15, 1, 10923),
  (5, 13, 1, 10923),
  (6, 14, 1, 10923),
  (1, 9, 1, 1),
  (2, 7, 1, 10923),
  (8, 10, 2, 24575),
  (9, 3, 4, 9337),
  (12, 6, 4, 24225),
  (10, 5, 7, 18609),
  (13, 8, 7, 22095),
  (11, 1, 9, 10923),
  (14, 4, 9, 18971),
  (15, 0, 11, 20165)
]

def piv_b_V3_M1_8 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 4, 1, 1),
  (1, 5, 1, 1),
  (2, 6, 1, 10923),
  (3, 7, 1, 10923),
  (4, 3, 4, 28607),
  (5, 1, 7, 32551),
  (6, 2, 7, 15597),
  (7, 0, 9, 28607)
]

def piv_b_M1_M1_10 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (0, 3, 1, 1),
  (1, 1, 3, 8387),
  (2, 2, 3, 28607),
  (3, 0, 7, 12171)
]


/-! ## Module TensorDecomp -/




/-! ### Similarity, Kronecker sum, and block repetition over `M32` -/

lemma mat_mul_comm_one {α : Type} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]
    {A B : Matrix α α R} (h : A * B = 1) : B * A = 1 := by
  have hdet : IsUnit A.det := isUnit_iff_exists_inv.mpr
    ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩
  rcases isUnit_iff_exists_inv.mp hdet with ⟨u, hu⟩
  have hL : (u • A.adjugate) * A = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hu, one_smul]
  have hB : B = u • A.adjugate := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = ((u • A.adjugate) * A) * B := by rw [hL]
      _ = (u • A.adjugate) * (A * B) := by rw [Matrix.mul_assoc]
      _ = u • A.adjugate := by rw [h, Matrix.mul_one]
  rw [hB]; exact hL

def polyF {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α M32) : Matrix α α M32 :=
  A * (A + (2 : M32) • 1)

def shiftMat {α : Type} [DecidableEq α] (c : ℕ) (A : Matrix α α M32) : Matrix α α M32 :=
  A + (c : M32) • 1

def kronSum {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Matrix α α M32) (B : Matrix β β M32) : Matrix (α × β) (α × β) M32 :=
  Matrix.kroneckerMap (· * ·) A 1 + Matrix.kroneckerMap (· * ·) 1 B

def repMat (k : ℕ) {α : Type} (A : Matrix α α M32) : Matrix (Fin k × α) (Fin k × α) M32 :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) M32) A

def ZModSim {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α M32) (B : Matrix β β M32) : Prop :=
  ∃ (e : α ≃ β) (Q Qi : Matrix β β M32),
    Q * Qi = 1 ∧ Qi * Q = 1 ∧
    Q * (Matrix.of fun i j => A (e.symm i) (e.symm j)) = B * Q

lemma reindex_mul {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix α α M32) :
    (Matrix.of fun i j => (A * B) (e.symm i) (e.symm j)) =
      (Matrix.of fun i j => A (e.symm i) (e.symm j)) *
      (Matrix.of fun i j => B (e.symm i) (e.symm j)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm fun k => A (e.symm i) k * B k (e.symm j)).symm

lemma reindex_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (Matrix.of fun i j => (1 : Matrix α α M32) (e.symm i) (e.symm j)) = 1 := by
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply, e.symm.injective.eq_iff]

lemma ZModSim.refl {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α M32) :
    ZModSim A A := by
  refine ⟨Equiv.refl α, 1, 1, Matrix.one_mul 1, Matrix.one_mul 1, ?_⟩
  ext i j; simp

lemma ZModSim.of_eq {α : Type} [Fintype α] [DecidableEq α] {A B : Matrix α α M32}
    (h : A = B) : ZModSim A B := h ▸ ZModSim.refl A

lemma ZModSim.of_reindex {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α M32) :
    ZModSim A (Matrix.of fun i j => A (e.symm i) (e.symm j)) :=
  ⟨e, 1, 1, Matrix.one_mul 1, Matrix.one_mul 1, by simp⟩

lemma ZModSim.of_equiv_eq {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α M32} {B : Matrix β β M32}
    (h : ∀ i j, A (e.symm i) (e.symm j) = B i j) : ZModSim A B := by
  have hEq : (Matrix.of fun i j => A (e.symm i) (e.symm j)) = B := by ext i j; exact h i j
  rw [← hEq]; exact ZModSim.of_reindex e A

lemma ZModSim.symm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α M32} {B : Matrix β β M32} (h : ZModSim A B) : ZModSim B A := by
  rcases h with ⟨e, Q, Qi, hQ, hQi, hmul⟩
  let Q' : Matrix α α M32 := Matrix.of fun i j => Q (e i) (e j)
  let Qi' : Matrix α α M32 := Matrix.of fun i j => Qi (e i) (e j)
  have h1 : Qi * B = (Matrix.of fun i j => A (e.symm i) (e.symm j)) * Qi := by
    calc Qi * B = Qi * (B * 1) := by rw [Matrix.mul_one]
      _ = Qi * (B * (Q * Qi)) := by rw [hQ]
      _ = Qi * ((B * Q) * Qi) := by rw [Matrix.mul_assoc]
      _ = Qi * ((Q * (Matrix.of fun i j => A (e.symm i) (e.symm j))) * Qi) := by rw [← hmul]
      _ = (Qi * Q) * (Matrix.of fun i j => A (e.symm i) (e.symm j)) * Qi := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.of fun i j => A (e.symm i) (e.symm j)) * Qi := by rw [hQi, Matrix.one_mul]
  refine ⟨e.symm, Qi', Q', ?_, ?_, ?_⟩
  · have := reindex_mul e.symm Qi Q
    rw [hQi, reindex_one] at this; exact this.symm
  · have := reindex_mul e.symm Q Qi
    rw [hQ, reindex_one] at this; exact this.symm
  · have hsub : (Matrix.of fun i j => B (e.symm.symm i) (e.symm.symm j)) =
        Matrix.of fun i j => B (e i) (e j) := by ext i j; simp
    rw [hsub]
    have hL : (Matrix.of fun i j => (Qi * B) (e i) (e j)) =
        Qi' * (Matrix.of fun i j => B (e i) (e j)) := reindex_mul e.symm Qi B
    have hR : (Matrix.of fun i j => ((Matrix.of fun a b => A (e.symm a) (e.symm b)) * Qi) (e i) (e j)) =
        A * Qi' := by
      have h0 := reindex_mul e.symm (Matrix.of fun a b => A (e.symm a) (e.symm b)) Qi
      have hA : (Matrix.of fun i j => (Matrix.of fun a b => A (e.symm a) (e.symm b)) (e i) (e j)) = A := by
        ext i j; simp
      change _ = (Matrix.of fun i j => (Matrix.of fun a b => A (e.symm a) (e.symm b)) (e i) (e j)) * Qi' at h0
      rw [hA] at h0
      exact h0
    rw [← hL, h1, hR]

lemma ZModSim.trans {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A : Matrix α α M32} {B : Matrix β β M32} {C : Matrix γ γ M32}
    (h1 : ZModSim A B) (h2 : ZModSim B C) : ZModSim A C := by
  rcases h1 with ⟨e1, Q1, Q1i, hQ1, hQ1i, hmul1⟩
  rcases h2 with ⟨e2, Q2, Q2i, hQ2, hQ2i, hmul2⟩
  let Q1' : Matrix γ γ M32 := Matrix.of fun i j => Q1 (e2.symm i) (e2.symm j)
  let Q1i' : Matrix γ γ M32 := Matrix.of fun i j => Q1i (e2.symm i) (e2.symm j)
  have hQ1' : Q1' * Q1i' = 1 := by
    have := reindex_mul e2 Q1 Q1i; rw [hQ1, reindex_one] at this; exact this.symm
  have hQ1i' : Q1i' * Q1' = 1 := by
    have := reindex_mul e2 Q1i Q1; rw [hQ1i, reindex_one] at this; exact this.symm
  have hmul1' : Q1' * (Matrix.of fun i j => A ((e1.trans e2).symm i) ((e1.trans e2).symm j)) =
      (Matrix.of fun i j => B (e2.symm i) (e2.symm j)) * Q1' := by
    have hL := reindex_mul e2 Q1 (Matrix.of fun i j => A (e1.symm i) (e1.symm j))
    have hR := reindex_mul e2 B Q1
    rw [hmul1] at hL
    have hEq := hL.symm.trans hR
    simpa [Q1', Equiv.symm_trans_apply] using hEq
  refine ⟨e1.trans e2, Q2 * Q1', Q1i' * Q2i, ?_, ?_, ?_⟩
  · calc (Q2 * Q1') * (Q1i' * Q2i) = Q2 * (Q1' * Q1i') * Q2i := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ1', Matrix.mul_one, hQ2]
  · calc (Q1i' * Q2i) * (Q2 * Q1') = Q1i' * (Q2i * Q2) * Q1' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ2i, Matrix.mul_one, hQ1i']
  · calc (Q2 * Q1') * (Matrix.of fun i j => A ((e1.trans e2).symm i) ((e1.trans e2).symm j))
        = Q2 * (Q1' * (Matrix.of fun i j => A ((e1.trans e2).symm i) ((e1.trans e2).symm j))) := by
            rw [Matrix.mul_assoc]
      _ = Q2 * ((Matrix.of fun i j => B (e2.symm i) (e2.symm j)) * Q1') := by rw [hmul1']
      _ = (Q2 * (Matrix.of fun i j => B (e2.symm i) (e2.symm j))) * Q1' := by rw [Matrix.mul_assoc]
      _ = (C * Q2) * Q1' := by rw [hmul2]
      _ = C * (Q2 * Q1') := by rw [Matrix.mul_assoc]

lemma ZModSim.toZModEquiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α M32} {B : Matrix β β M32} (h : ZModSim A B) : ZModEquiv A B := by
  rcases h with ⟨e, Q, Qi, hQ, hQi, hmul⟩
  refine ⟨e, Q, Qi, Qi, Q, hQ, hQi, hQi, hQ, ?_⟩
  rw [hmul, Matrix.mul_assoc, hQ, Matrix.mul_one]

lemma ZModSim.map_shift {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (c : ℕ) {A : Matrix α α M32} {B : Matrix β β M32} (h : ZModSim A B) :
    ZModSim (shiftMat c A) (shiftMat c B) := by
  rcases h with ⟨e, Q, Qi, hQ, hQi, hmul⟩
  refine ⟨e, Q, Qi, hQ, hQi, ?_⟩
  have hre : (Matrix.of fun i j => shiftMat c A (e.symm i) (e.symm j)) =
      (Matrix.of fun i j => A (e.symm i) (e.symm j)) + (c : M32) • 1 := by
    ext i j
    simp only [shiftMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      e.symm.injective.eq_iff]
  rw [hre, shiftMat, Matrix.mul_add, Matrix.add_mul, hmul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

lemma ZModSim.map_polyF {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α M32} {B : Matrix β β M32} (h : ZModSim A B) :
    ZModSim (polyF A) (polyF B) := by
  rcases h with ⟨e, Q, Qi, hQ, hQi, hmul⟩
  refine ⟨e, Q, Qi, hQ, hQi, ?_⟩
  have hre : (Matrix.of fun i j => polyF A (e.symm i) (e.symm j)) =
      (Matrix.of fun i j => A (e.symm i) (e.symm j)) *
      ((Matrix.of fun i j => A (e.symm i) (e.symm j)) + (2 : M32) • 1) := by
    have h1 := reindex_mul e A (A + (2 : M32) • 1)
    have h2 : (Matrix.of fun i j => (A + (2 : M32) • 1) (e.symm i) (e.symm j)) =
        (Matrix.of fun i j => A (e.symm i) (e.symm j)) + (2 : M32) • 1 := by
      ext i j; simp [Matrix.one_apply, e.symm.injective.eq_iff]
    rw [polyF, h1, h2]
  rw [hre, polyF]
  let Are := Matrix.of fun i j => A (e.symm i) (e.symm j)
  calc Q * (Are * (Are + (2 : M32) • 1))
      = (Q * Are) * (Are + (2 : M32) • 1) := by rw [Matrix.mul_assoc]
    _ = (B * Q) * (Are + (2 : M32) • 1) := by rw [hmul]
    _ = B * (Q * Are + (2 : M32) • Q) := by
          rw [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    _ = B * (B * Q + (2 : M32) • Q) := by rw [hmul]
    _ = (B * (B + (2 : M32) • 1)) * Q := by
          rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]

lemma ZModSim.map_fromBlocks {α1 α2 β1 β2 : Type}
    [Fintype α1] [Fintype α2] [Fintype β1] [Fintype β2]
    [DecidableEq α1] [DecidableEq α2] [DecidableEq β1] [DecidableEq β2]
    {A1 : Matrix α1 α1 M32} {B1 : Matrix β1 β1 M32}
    {A2 : Matrix α2 α2 M32} {B2 : Matrix β2 β2 M32}
    (h1 : ZModSim A1 B1) (h2 : ZModSim A2 B2) :
    ZModSim (Matrix.fromBlocks A1 0 0 A2) (Matrix.fromBlocks B1 0 0 B2) := by
  rcases h1 with ⟨e1, Q1, Q1i, hQ1, hQ1i, hmul1⟩
  rcases h2 with ⟨e2, Q2, Q2i, hQ2, hQ2i, hmul2⟩
  refine ⟨e1.sumCongr e2, Matrix.fromBlocks Q1 0 0 Q2, Matrix.fromBlocks Q1i 0 0 Q2i, ?_, ?_, ?_⟩
  · simp [fromBlocks_multiply, hQ1, hQ2, fromBlocks_one]
  · simp [fromBlocks_multiply, hQ1i, hQ2i, fromBlocks_one]
  · have hre : (Matrix.of fun i j =>
        Matrix.fromBlocks A1 0 0 A2 ((e1.sumCongr e2).symm i) ((e1.sumCongr e2).symm j)) =
        Matrix.fromBlocks
          (Matrix.of fun i j => A1 (e1.symm i) (e1.symm j)) 0 0
          (Matrix.of fun i j => A2 (e2.symm i) (e2.symm j)) := by
      ext i j; cases i <;> cases j <;> simp
    rw [hre, fromBlocks_multiply, fromBlocks_multiply]
    simp [hmul1, hmul2]

lemma ZModSim.map_kronSum {α1 α2 β1 β2 : Type}
    [Fintype α1] [Fintype α2] [Fintype β1] [Fintype β2]
    [DecidableEq α1] [DecidableEq α2] [DecidableEq β1] [DecidableEq β2]
    {A1 : Matrix α1 α1 M32} {B1 : Matrix β1 β1 M32}
    {A2 : Matrix α2 α2 M32} {B2 : Matrix β2 β2 M32}
    (h1 : ZModSim A1 B1) (h2 : ZModSim A2 B2) :
    ZModSim (kronSum A1 A2) (kronSum B1 B2) := by
  rcases h1 with ⟨e1, Q1, Q1i, hQ1, hQ1i, hmul1⟩
  rcases h2 with ⟨e2, Q2, Q2i, hQ2, hQ2i, hmul2⟩
  refine ⟨e1.prodCongr e2, Matrix.kroneckerMap (· * ·) Q1 Q2, Matrix.kroneckerMap (· * ·) Q1i Q2i,
    ?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, hQ1, hQ2, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, hQ1i, hQ2i, Matrix.one_kronecker_one]
  · have hre : (Matrix.of fun i j =>
        kronSum A1 A2 ((e1.prodCongr e2).symm i) ((e1.prodCongr e2).symm j)) =
        kronSum (Matrix.of fun i j => A1 (e1.symm i) (e1.symm j))
          (Matrix.of fun i j => A2 (e2.symm i) (e2.symm j)) := by
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      simp [kronSum, Matrix.kroneckerMap, Matrix.one_apply, e1.symm.injective.eq_iff,
        e2.symm.injective.eq_iff]
    rw [hre, kronSum, kronSum, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, hmul1, hmul2]

lemma ZModSim.map_repMat {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (k : ℕ) {A : Matrix α α M32} {B : Matrix β β M32} (h : ZModSim A B) :
    ZModSim (repMat k A) (repMat k B) := by
  rcases h with ⟨e, Q, Qi, hQ, hQi, hmul⟩
  refine ⟨(Equiv.refl (Fin k)).prodCongr e,
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) M32) Q,
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) M32) Qi, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQi, Matrix.one_kronecker_one]
  · have hre : (Matrix.of fun i j =>
        repMat k A (((Equiv.refl (Fin k)).prodCongr e).symm i)
          (((Equiv.refl (Fin k)).prodCongr e).symm j)) =
        repMat k (Matrix.of fun i j => A (e.symm i) (e.symm j)) := by
      ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp only [repMat, Matrix.kroneckerMap_apply]; rfl
    rw [hre, repMat, repMat, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, hmul]

/-! ### Structural algebraic laws for `kronSum`, `shiftMat`, `polyF`, `repMat`, `fromBlocks` -/

lemma kronSum_comm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α M32) (B : Matrix β β M32) :
    ZModSim (kronSum A B) (kronSum B A) := by
  refine ZModSim.of_equiv_eq (Equiv.prodComm α β) fun ⟨i1, i2⟩ ⟨j1, j2⟩ => ?_
  simp only [kronSum, Matrix.add_apply, Matrix.kroneckerMap_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.one_apply]
  ring

lemma kronSum_assoc {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Matrix α α M32) (B : Matrix β β M32) (C : Matrix γ γ M32) :
    ZModSim (kronSum (kronSum A B) C) (kronSum A (kronSum B C)) := by
  refine ZModSim.of_equiv_eq (Equiv.prodAssoc α β γ) fun ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩ => ?_
  simp only [kronSum, Matrix.add_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> by_cases h3 : i3 = j3 <;>
    simp [h1, h2, h3, add_assoc]

lemma kronSum_shift_left {α β : Type} [DecidableEq α] [DecidableEq β]
    (c : ℕ) (A : Matrix α α M32) (B : Matrix β β M32) :
    kronSum (shiftMat c A) B = shiftMat c (kronSum A B) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kronSum, shiftMat, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;>
    (simp [h1, h2]; try ring)

lemma kronSum_shift_right {α β : Type} [DecidableEq α] [DecidableEq β]
    (c : ℕ) (A : Matrix α α M32) (B : Matrix β β M32) :
    kronSum A (shiftMat c B) = shiftMat c (kronSum A B) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kronSum, shiftMat, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;>
    (simp [h1, h2]; try ring)

lemma shiftMat_shiftMat {α : Type} [DecidableEq α] (a b : ℕ) (A : Matrix α α M32) :
    shiftMat a (shiftMat b A) = shiftMat (a + b) A := by
  ext i j
  simp only [shiftMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Nat.cast_add,
    smul_eq_mul]
  by_cases h : i = j
  · simp [h]; ring
  · simp [h]

lemma shiftMat_zero {α : Type} [DecidableEq α] (A : Matrix α α M32) :
    shiftMat 0 A = A := by
  ext i j; simp [shiftMat]

lemma shiftMat_fromBlocks {α β : Type} [DecidableEq α] [DecidableEq β]
    (c : ℕ) (A : Matrix α α M32) (B : Matrix β β M32) :
    shiftMat c (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (shiftMat c A) 0 0 (shiftMat c B) := by
  ext i j
  cases i <;> cases j <;> simp [shiftMat, Matrix.one_apply]

lemma shiftMat_repMat {α : Type} [DecidableEq α] (c k : ℕ) (A : Matrix α α M32) :
    shiftMat c (repMat k A) = repMat k (shiftMat c A) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [shiftMat, repMat, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

lemma polyF_fromBlocks {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α M32) (B : Matrix β β M32) :
    polyF (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (polyF A) 0 0 (polyF B) := by
  simp only [polyF, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add, fromBlocks_multiply,
    smul_zero, add_zero, zero_add, Matrix.zero_mul, Matrix.mul_zero]

lemma polyF_repMat {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (A : Matrix α α M32) :
    polyF (repMat k A) = repMat k (polyF A) := by
  have h1 : repMat k A + (2 : M32) • 1 = repMat k (A + (2 : M32) • 1) := by
    simpa [shiftMat] using shiftMat_repMat 2 k A
  rw [polyF, polyF, h1, repMat, repMat, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

lemma kronSum_fromBlocks_left {α1 α2 β : Type} [Fintype α1] [Fintype α2] [Fintype β]
    [DecidableEq α1] [DecidableEq α2] [DecidableEq β]
    (A1 : Matrix α1 α1 M32) (A2 : Matrix α2 α2 M32) (B : Matrix β β M32) :
    ZModSim (kronSum (Matrix.fromBlocks A1 0 0 A2) B)
      (Matrix.fromBlocks (kronSum A1 B) 0 0 (kronSum A2 B)) := by
  refine ZModSim.of_equiv_eq (Equiv.sumProdDistrib α1 α2 β) fun i j => ?_
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
      simp [kronSum, Matrix.kroneckerMap, Matrix.one_apply]
    | inr y =>
      rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
      simp [kronSum, Matrix.kroneckerMap, Matrix.one_apply]
  | inr x =>
    cases j with
    | inl y =>
      rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
      simp [kronSum, Matrix.kroneckerMap, Matrix.one_apply]
    | inr y =>
      rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
      simp [kronSum, Matrix.kroneckerMap, Matrix.one_apply]

lemma kronSum_fromBlocks_right {α β1 β2 : Type} [Fintype α] [Fintype β1] [Fintype β2]
    [DecidableEq α] [DecidableEq β1] [DecidableEq β2]
    (A : Matrix α α M32) (B1 : Matrix β1 β1 M32) (B2 : Matrix β2 β2 M32) :
    ZModSim (kronSum A (Matrix.fromBlocks B1 0 0 B2))
      (Matrix.fromBlocks (kronSum A B1) 0 0 (kronSum A B2)) :=
  (kronSum_comm A _).trans
    ((kronSum_fromBlocks_left B1 B2 A).trans
      (ZModSim.map_fromBlocks (kronSum_comm B1 A) (kronSum_comm B2 A)))

lemma kronSum_repMat_left {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (k : ℕ) (A : Matrix α α M32) (B : Matrix β β M32) :
    ZModSim (kronSum (repMat k A) B) (repMat k (kronSum A B)) := by
  refine ZModSim.of_equiv_eq (Equiv.prodAssoc (Fin k) α β) fun ⟨i0, i1, i2⟩ ⟨j0, j1, j2⟩ => ?_
  simp only [kronSum, repMat, Matrix.add_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h0 : i0 = j0 <;> by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;>
    simp [h0, h1, h2]

lemma kronSum_repMat_right {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (k : ℕ) (A : Matrix α α M32) (B : Matrix β β M32) :
    ZModSim (kronSum A (repMat k B)) (repMat k (kronSum A B)) :=
  (kronSum_comm A (repMat k B)).trans
    ((kronSum_repMat_left k B A).trans (ZModSim.map_repMat k (kronSum_comm B A)))

def finTwoSumEquiv (α : Type) : α ⊕ α ≃ Fin 2 × α where
  toFun
    | Sum.inl a => (0, a)
    | Sum.inr a => (1, a)
  invFun p := if p.1.val = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv x := by cases x <;> simp
  right_inv p := by
    rcases p with ⟨i, a⟩
    fin_cases i <;> simp

lemma repMat_two {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α M32) :
    ZModSim (Matrix.fromBlocks A 0 0 A) (repMat 2 A) := by
  refine ZModSim.of_equiv_eq (finTwoSumEquiv α) fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  fin_cases i <;> fin_cases j <;> simp [finTwoSumEquiv, repMat, Matrix.kroneckerMap, Matrix.one_apply]

def sumFinEquiv (na nb : ℕ) : Fin na ⊕ Fin nb ≃ Fin (na + nb) where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨na + j.val, by omega⟩
  invFun k := if h : k.val < na then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - na, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j =>
      have h : ¬ na + j.val < na := by omega
      simp [h]
  right_inv k := by
    by_cases h : k.val < na
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext; dsimp; omega

lemma pos_of_fin_mul {na nb : ℕ} (k : Fin (na * nb)) : 0 < nb := by
  by_contra h0
  have hnb0 : nb = 0 := by omega
  have hk : k.val < 0 := lt_of_lt_of_eq k.isLt (by rw [hnb0, Nat.mul_zero])
  exact Nat.not_lt_zero _ hk

lemma div_lt_of_fin_mul {na nb : ℕ} (k : Fin (na * nb)) : k.val / nb < na :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm na nb))

def prodFinEquiv (na nb : ℕ) : Fin na × Fin nb ≃ Fin (na * nb) where
  toFun p := ⟨p.1.val * nb + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    calc p.1.val * nb + p.2.val < p.1.val * nb + nb := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * nb := by ring
      _ ≤ na * nb := Nat.mul_le_mul_right nb h1⟩
  invFun k :=
    (⟨k.val / nb, div_lt_of_fin_mul k⟩, ⟨k.val % nb, Nat.mod_lt k.val (pos_of_fin_mul k)⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    have hnb : 0 < nb := Nat.pos_of_ne_zero (by intro h0; rw [h0] at b; exact Fin.elim0 b)
    ext
    · dsimp; rw [mul_comm, Nat.mul_add_div hnb, Nat.div_eq_of_lt b.isLt, add_zero]
    · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  right_inv k := by
    ext; dsimp
    have h := Nat.div_add_mod k.val nb
    linarith

lemma repMat_add {α : Type} [Fintype α] [DecidableEq α] (a b : ℕ) (A : Matrix α α M32) :
    ZModSim (Matrix.fromBlocks (repMat a A) 0 0 (repMat b A)) (repMat (a + b) A) := by
  let e : (Fin a × α) ⊕ (Fin b × α) ≃ Fin (a + b) × α :=
    (Equiv.sumProdDistrib (Fin a) (Fin b) α).symm.trans ((sumFinEquiv a b).prodCongr (Equiv.refl α))
  refine ZModSim.of_equiv_eq e fun ⟨i, x⟩ ⟨j, y⟩ => ?_
  have he_lt : ∀ (k : Fin (a + b)) (z : α) (hk : k.val < a),
      e.symm (k, z) = Sum.inl (⟨k.val, hk⟩, z) := by
    intro k z hk; simp [e, sumFinEquiv, hk, Equiv.sumProdDistrib]
  have he_ge : ∀ (k : Fin (a + b)) (z : α) (hk : ¬ k.val < a),
      e.symm (k, z) = Sum.inr (⟨k.val - a, by omega⟩, z) := by
    intro k z hk; simp [e, sumFinEquiv, hk, Equiv.sumProdDistrib]
  by_cases hi : i.val < a <;> by_cases hj : j.val < a
  · rw [he_lt i x hi, he_lt j y hj]
    simp [repMat, Matrix.kroneckerMap, Matrix.one_apply, Fin.ext_iff]
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    rw [he_lt i x hi, he_ge j y hj]
    simp [hne, repMat, Matrix.kroneckerMap, Matrix.one_apply]
  · have hne : i ≠ j := fun h => hi (h ▸ hj)
    rw [he_ge i x hi, he_lt j y hj]
    simp [hne, repMat, Matrix.kroneckerMap, Matrix.one_apply]
  · have hiff : i.val - a = j.val - a ↔ i = j := by rw [Fin.ext_iff]; omega
    rw [he_ge i x hi, he_ge j y hj]
    simp [repMat, Matrix.kroneckerMap, Matrix.one_apply, Fin.ext_iff, hiff]

lemma repMat_repMat {α : Type} [Fintype α] [DecidableEq α] (k m : ℕ) (A : Matrix α α M32) :
    ZModSim (repMat k (repMat m A)) (repMat (k * m) A) := by
  let e : Fin k × (Fin m × α) ≃ Fin (k * m) × α :=
    (Equiv.prodAssoc (Fin k) (Fin m) α).symm.trans ((prodFinEquiv k m).prodCongr (Equiv.refl α))
  refine ZModSim.of_equiv_eq e fun ⟨i, x⟩ ⟨j, y⟩ => ?_
  have hiff : (prodFinEquiv k m).symm i = (prodFinEquiv k m).symm j ↔ i = j :=
    (prodFinEquiv k m).symm.injective.eq_iff
  simp only [e, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.symm_symm, Equiv.prodAssoc_apply, repMat,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (prodFinEquiv k m).symm i ≠ (prodFinEquiv k m).symm j := fun h => hij (hiff.mp h)
    rcases hp1 : (prodFinEquiv k m).symm i with ⟨a1, b1⟩
    rcases hp2 : (prodFinEquiv k m).symm j with ⟨a2, b2⟩
    rw [hp1, hp2] at hne
    by_cases ha : a1 = a2
    · have hb : b1 ≠ b2 := fun hb => hne (by rw [ha, hb])
      simp [hij, hp1, hp2, ha, hb]
    · simp [hij, hp1, hp2, ha]

lemma repMat_fromBlocks {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (k : ℕ) (A : Matrix α α M32) (B : Matrix β β M32) :
    ZModSim (repMat k (Matrix.fromBlocks A 0 0 B))
      (Matrix.fromBlocks (repMat k A) 0 0 (repMat k B)) := by
  refine ZModSim.of_equiv_eq (Equiv.prodSumDistrib (Fin k) α β) fun i j => ?_
  cases i <;> cases j <;> simp [repMat, Matrix.kroneckerMap, Matrix.one_apply]

lemma fromBlocks_assoc {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Matrix α α M32) (B : Matrix β β M32) (C : Matrix γ γ M32) :
    ZModSim (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 C)
      (Matrix.fromBlocks A 0 0 (Matrix.fromBlocks B 0 0 C)) := by
  refine ZModSim.of_equiv_eq (Equiv.sumAssoc α β γ) fun i j => ?_
  cases i with
  | inl a => cases j with | inl a' => simp | inr bc => cases bc <;> simp
  | inr bc =>
    cases bc with
    | inl b => cases j with | inl a' => simp | inr bc' => cases bc' <;> simp
    | inr c => cases j with | inl a' => simp | inr bc' => cases bc' <;> simp

lemma fromBlocks_comm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α M32) (B : Matrix β β M32) :
    ZModSim (Matrix.fromBlocks A 0 0 B) (Matrix.fromBlocks B 0 0 A) := by
  refine ZModSim.of_equiv_eq (Equiv.sumComm α β) fun i j => ?_
  cases i <;> cases j <;> simp

/-! ### `kerCard` preservation under `ZModSim`, `fromBlocks`, `repMat`, and `ZMod.castHom` -/

lemma kerCard_zmodSim_cast {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α M32} {B : Matrix β β M32} (h : ZModSim A B)
    {r : ℕ} (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard (A.map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      kerCard (B.map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  exact kerCard_eq_of_zmodEquiv (zmodEquiv_cast (Nat.pow_dvd_pow 2 hr) h.toZModEquiv)

lemma kerCard_fromBlocks_cast {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α α M32) (B : Matrix β β M32) {r : ℕ} (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((Matrix.fromBlocks A 0 0 B).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      kerCard (A.map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) *
      kerCard (B.map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  let f := ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r))
  have hmap : (Matrix.fromBlocks A 0 0 B).map f = Matrix.fromBlocks (A.map f) 0 0 (B.map f) := by
    ext i j; cases i <;> cases j <;> simp [f]
  rw [hmap, kerCard_fromBlocks_zero]

lemma kerCard_repMat_cast {α : Type} [Fintype α] (k : ℕ) (A : Matrix α α M32)
    {r : ℕ} (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((repMat k A).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      (kerCard (A.map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r))))) ^ k := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  let f := ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r))
  unfold kerCard
  have heq : Nat.card {x : Fin k × α → ZMod (2 ^ r) // ((repMat k A).map f).mulVec x = 0} =
      Nat.card (Fin k → {y : α → ZMod (2 ^ r) // (A.map f).mulVec y = 0}) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨x, hx⟩ i =>
          ⟨fun a => x (i, a), by
            ext a
            have h := congr_fun hx (i, a)
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, repMat,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
              Pi.zero_apply] at h ⊢
            have hsum : ∑ i' : Fin k, ∑ b : α,
                f ((if i = i' then (1 : M32) else 0) * A a b) * x (i', b) =
                ∑ b : α, f (A a b) * x (i, b) := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro i' _ hi'; simp [Ne.symm hi']
              · intro hm; exact (hm (mem_univ i)).elim
            exact hsum.symm.trans h⟩
        invFun := fun g =>
          ⟨fun p => (g p.1).val p.2, by
            ext ⟨i, a⟩
            have h := congr_fun (g i).prop a
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, repMat,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
              Pi.zero_apply] at h ⊢
            rw [Finset.sum_eq_single i]
            · simpa using h
            · intro i' _ hi'; simp [Ne.symm hi']
            · intro hm; exact (hm (mem_univ i)).elim⟩
        left_inv := fun ⟨x, _⟩ => by ext ⟨i, a⟩; rfl
        right_inv := fun g => by ext i a; rfl }
  have hfin : Nat.card (Fin k) = k := by simp
  rw [heq, Nat.card_fun, hfin]

/-! ### Verified sparse matrix constructors (`spId`, `spAdd`, `spScale`, `spShift`, `spFromBlocks`, `spKronSum`, `spPolyF`) -/

def spId (n : ℕ) : SparseMat :=
  (List.range n).map fun i => (i, [(i, 1)])

def spAdd (n : ℕ) (A B : SparseMat) : SparseMat :=
  (List.range n).map fun i =>
    (i, rowAddMul 1 ((findRow i A).getD []) ((findRow i B).getD []))

def spScale (c n : ℕ) (A : SparseMat) : SparseMat :=
  (List.range n).map fun i =>
    (i, rowAddMul c [] ((findRow i A).getD []))

def spShift (n c : ℕ) (A : SparseMat) : SparseMat :=
  spAdd n A (spScale c n (spId n))

def spPolyF (n : ℕ) (A : SparseMat) : SparseMat :=
  sparseMul A (spShift n 2 A)

def spShiftCols (scale off : ℕ) (r : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  r.map fun p => (p.1 * scale + off, p.2)

def spFromBlocks (na nb : ℕ) (A B : SparseMat) : SparseMat :=
  (List.range na).map (fun i => (i, (findRow i A).getD [])) ++
  (List.range nb).map (fun i => (na + i, spShiftCols 1 na ((findRow i B).getD [])))

def spKronSum (na nb : ℕ) (A B : SparseMat) : SparseMat :=
  (List.range na).flatMap fun i =>
    let rA := (findRow i A).getD []
    (List.range nb).map fun j =>
      let rB := (findRow j B).getD []
      (i * nb + j, rowAddMul 1 (spShiftCols nb j rA) (spShiftCols 1 (i * nb) rB))

lemma findRow_append (i : ℕ) : ∀ L1 L2 : SparseMat,
    findRow i (L1 ++ L2) =
      match findRow i L1 with
      | some r => some r
      | none => findRow i L2
  | [], _ => rfl
  | (i0, r0) :: tl, L2 => by
    simp only [List.cons_append, findRow]
    by_cases h : i0 = i
    · simp [h]
    · simp [beq_false_of_ne h, findRow_append i tl L2]

lemma findRow_map_range_gen (off : ℕ) (f : ℕ → List (ℕ × ℕ)) (i : ℕ) :
    ∀ n : ℕ, findRow i ((List.range n).map fun k => (off + k, f k)) =
      if off ≤ i ∧ i < off + n then some (f (i - off)) else none
  | 0 => by simp [findRow]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, findRow_append,
      findRow_map_range_gen off f i n]
    by_cases h1 : off ≤ i ∧ i < off + n
    · have h2 : off ≤ i ∧ i < off + (n + 1) := ⟨h1.1, by omega⟩
      simp [h1, h2]
    · simp only [h1, ↓reduceIte, findRow]
      by_cases heq : off + n = i
      · subst heq
        have h2 : off ≤ off + n ∧ off + n < off + (n + 1) := by omega
        simp [h2]
      · have h2 : ¬ (off ≤ i ∧ i < off + (n + 1)) := by omega
        simp [beq_false_of_ne heq, h2]

lemma findRow_map_range (n : ℕ) (f : ℕ → List (ℕ × ℕ)) (i : ℕ) :
    findRow i ((List.range n).map fun k => (k, f k)) = if i < n then some (f i) else none := by
  simpa using findRow_map_range_gen 0 f i n

lemma findRow_flatMap_range (nb : ℕ) (g : ℕ → ℕ → List (ℕ × ℕ)) (i : ℕ) :
    ∀ na : ℕ,
      findRow i ((List.range na).flatMap fun a => (List.range nb).map fun b => (a * nb + b, g a b)) =
        if 0 < nb then
          if i < na * nb then some (g (i / nb) (i % nb)) else none
        else none
  | 0 => by simp [findRow]
  | na + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, findRow_append,
      findRow_flatMap_range nb g i na, findRow_map_range_gen (na * nb) (g na) i nb]
    by_cases hnb : 0 < nb
    · simp only [hnb, ↓reduceIte]
      by_cases h1 : i < na * nb
      · have h2 : i < (na + 1) * nb := by nlinarith
        simp [h1, h2]
      · simp only [h1, ↓reduceIte]
        have hmul : (na + 1) * nb = na * nb + nb := by ring
        by_cases h2 : i < (na + 1) * nb
        · have h3 : na * nb ≤ i ∧ i < na * nb + nb := by omega
          have hdiv : i / nb = na := by
            have hq : (i - na * nb) / nb = 0 := Nat.div_eq_of_lt (by omega)
            have heq : i = (i - na * nb) + na * nb := by omega
            conv_lhs => rw [heq, Nat.add_mul_div_right _ _ hnb, hq, zero_add]
          have hmod : i % nb = i - na * nb := by
            have heq : i = (i - na * nb) + na * nb := by omega
            conv_lhs => rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          simp [h3, h2, hdiv, hmod]
        · have h3 : ¬ (na * nb ≤ i ∧ i < na * nb + nb) := by omega
          simp [h2, h3]
    · have hnb0 : nb = 0 := by omega
      subst hnb0; simp

lemma sortedRow_spShiftCols {scale off : ℕ} (hpos : 0 < scale) {r : List (ℕ × ℕ)}
    (hs : SortedRow r) : SortedRow (spShiftCols scale off r) := by
  unfold SortedRow spShiftCols
  rw [List.pairwise_map]
  exact hs.imp fun {a b} h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h hpos) off

lemma rowGet_spShiftCols_mul {scale off : ℕ} (hpos : 0 < scale) (hoff : off < scale)
    {k l : ℕ} (hl : l < scale) :
    ∀ r : List (ℕ × ℕ), rowGet (spShiftCols scale off r) (k * scale + l) =
      if off = l then rowGet r k else 0
  | [] => by simp [spShiftCols, rowGet]
  | (c, v) :: tl => by
    have ih := rowGet_spShiftCols_mul (k := k) hpos hoff hl tl
    simp only [spShiftCols, List.map_cons, rowGet] at ih ⊢
    by_cases hEq : c * scale + off = k * scale + l
    · have hmod : off = l := by
        have h1 : (c * scale + off) % scale = off := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
        have h2 : (k * scale + l) % scale = l := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
        rw [← h1, hEq, h2]
      have hck : c = k := by
        have hmul : c * scale = k * scale := by omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      simp [hmod, hck]
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
      by_cases hmod : off = l
      · subst hmod
        have hck : c ≠ k := fun h => hEq (by rw [h])
        simp only [↓reduceIte, beq_false_of_ne hck, Bool.false_eq_true] at ih ⊢
        exact ih
      · simp only [hmod, ↓reduceIte] at ih ⊢
        exact ih

lemma rowGet_spShiftCols_add {off nb : ℕ} {k l : ℕ} (hl : l < nb) :
    ∀ r : List (ℕ × ℕ), (∀ p ∈ r, p.1 < nb) →
      rowGet (spShiftCols 1 (off * nb) r) (k * nb + l) =
        if off = k then rowGet r l else 0
  | [], _ => by simp [spShiftCols, rowGet]
  | (c, v) :: tl, hlt => by
    have hc : c < nb := hlt (c, v) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 < nb := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have ih := rowGet_spShiftCols_add (off := off) (k := k) hl tl htl
    simp only [spShiftCols, List.map_cons, mul_one, rowGet] at ih ⊢
    by_cases hEq : c + off * nb = k * nb + l
    · have hnb : 0 < nb := by omega
      have hok : off = k := by
        have h1 : (c + off * nb) / nb = off := by
          rw [Nat.add_mul_div_right _ _ hnb, Nat.div_eq_of_lt hc, zero_add]
        have h2 : (k * nb + l) / nb = k := by
          rw [mul_comm, Nat.mul_add_div hnb, Nat.div_eq_of_lt hl, add_zero]
        rw [← h1, hEq, h2]
      have hcl : c = l := by rw [hok] at hEq; omega
      simp [hok, hcl, add_comm]
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
      by_cases hok : off = k
      · subst hok
        have hcl : c ≠ l := fun h => hEq (by omega)
        simp only [↓reduceIte, beq_false_of_ne hcl, Bool.false_eq_true] at ih ⊢
        exact ih
      · simp only [hok, ↓reduceIte] at ih ⊢
        exact ih

lemma rowGet_spShiftCols_off {off : ℕ} (j : ℕ) :
    ∀ r : List (ℕ × ℕ), rowGet (spShiftCols 1 off r) j =
      if off ≤ j then rowGet r (j - off) else 0
  | [] => by simp [spShiftCols, rowGet]
  | (c, v) :: tl => by
    have ih := rowGet_spShiftCols_off (off := off) j tl
    simp only [spShiftCols, List.map_cons, mul_one, rowGet] at ih ⊢
    by_cases hEq : c + off = j
    · have hle : off ≤ j := by omega
      have hsub : c = j - off := by omega
      simp [hle, hsub, Nat.sub_add_cancel hle]
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : off ≤ j
      · have hne : c ≠ j - off := fun h => hEq (by omega)
        simp only [hle, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true] at ih ⊢
        exact ih
      · simp only [hle, ↓reduceIte] at ih ⊢
        exact ih

lemma sorted_getD {n : ℕ} {A : SparseMat} (hA : validSparseB n A = true) (i : ℕ) :
    SortedRow ((findRow i A).getD []) ∧ ∀ p ∈ (findRow i A).getD [], p.1 < n := by
  cases hf : findRow i A with
  | none => exact ⟨List.Pairwise.nil, fun _ h => by simp at h⟩
  | some r => exact findRow_sorted hA hf

lemma sparseToMat_getD {n : ℕ} (A : SparseMat) (i j : Fin n) :
    ((rowGet ((findRow i.val A).getD []) j.val : ℕ) : M32) = sparseToMat n A i j := by
  simp only [sparseToMat, Matrix.of_apply]
  cases findRow i.val A <;> simp [rowGet]

lemma sparseToMat_id (n : ℕ) : sparseToMat n (spId n) = 1 := by
  ext i j
  simp only [sparseToMat, Matrix.of_apply, spId, findRow_map_range, i.isLt, ↓reduceIte,
    rowGet, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [beq_false_of_ne hne, hij]

lemma sparseToMat_add {n : ℕ} {A B : SparseMat}
    (hA : validSparseB n A = true) (hB : validSparseB n B = true) :
    sparseToMat n (spAdd n A B) = sparseToMat n A + sparseToMat n B := by
  ext i j
  rw [Matrix.add_apply, ← sparseToMat_getD A i j, ← sparseToMat_getD B i j]
  simp only [sparseToMat, Matrix.of_apply, spAdd, findRow_map_range, i.isLt, ↓reduceIte]
  rw [rowAddMul_val 1 (sorted_getD hA i.val).1 (sorted_getD hB i.val).1 j.val]
  simp

lemma sparseToMat_scale {n : ℕ} (c : ℕ) {A : SparseMat} (hA : validSparseB n A = true) :
    sparseToMat n (spScale c n A) = (c : M32) • sparseToMat n A := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, ← sparseToMat_getD A i j]
  simp only [sparseToMat, Matrix.of_apply, spScale, findRow_map_range, i.isLt, ↓reduceIte]
  rw [rowAddMul_val c List.Pairwise.nil (sorted_getD hA i.val).1 j.val]
  simp [rowGet]

lemma sortedRowB_of_spec : ∀ r : List (ℕ × ℕ), SortedRow r → sortedRowB r = true
  | [], _ => rfl
  | [_], _ => rfl
  | (c1, _) :: (c2, v2) :: tl, hs => by
    rcases List.pairwise_cons.mp hs with ⟨h1, h2⟩
    have hab : c1 < c2 := h1 (c2, v2) (List.mem_cons_self ..)
    simp only [sortedRowB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hab, sortedRowB_of_spec ((c2, v2) :: tl) h2⟩

lemma rowColsLtB_of_spec {n : ℕ} : ∀ r : List (ℕ × ℕ), (∀ p ∈ r, p.1 < n) → rowColsLtB n r = true
  | [], _ => rfl
  | (c, v) :: tl, hlt => by
    simp only [rowColsLtB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlt (c, v) (List.mem_cons_self ..),
      rowColsLtB_of_spec tl fun p hp => hlt p (List.mem_cons_of_mem _ hp)⟩

lemma validSparseB_of_rows {n : ℕ} : ∀ S : SparseMat,
    (∀ p ∈ S, p.1 < n ∧ SortedRow p.2 ∧ ∀ q ∈ p.2, q.1 < n) → validSparseB n S = true
  | [], _ => rfl
  | (i, r) :: tl, h => by
    rcases h (i, r) (List.mem_cons_self ..) with ⟨hi, hs, hlt⟩
    simp only [validSparseB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hi, sortedRowB_of_spec r hs⟩, rowColsLtB_of_spec r hlt⟩,
      validSparseB_of_rows tl fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

lemma validSparseB_id (n : ℕ) : validSparseB n (spId n) = true := by
  refine validSparseB_of_rows _ fun p hp => ?_
  rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
  have hilt : i < n := List.mem_range.mp hi
  refine ⟨hilt, List.pairwise_singleton _ _, fun q hq => ?_⟩
  rcases List.mem_singleton.mp hq with rfl
  exact hilt

lemma rowAddMul_mem_col {c : ℕ} {r1 r2 : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hp : p ∈ rowAddMul c r1 r2) : (∃ v, (p.1, v) ∈ r1) ∨ (∃ v, (p.1, v) ∈ r2) :=
  rowSubMul_mem _ hp

lemma validSparseB_scale {n : ℕ} (c : ℕ) {A : SparseMat} (hA : validSparseB n A = true) :
    validSparseB n (spScale c n A) = true := by
  refine validSparseB_of_rows _ fun p hp => ?_
  rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
  rcases sorted_getD hA i with ⟨hs, hlt⟩
  refine ⟨List.mem_range.mp hi, rowAddMul_sorted c List.Pairwise.nil hs, fun q hq => ?_⟩
  rcases rowAddMul_mem_col hq with ⟨v, hv⟩ | ⟨v, hv⟩
  · simp at hv
  · exact hlt (q.1, v) hv

lemma validSparseB_add {n : ℕ} {A B : SparseMat}
    (hA : validSparseB n A = true) (hB : validSparseB n B = true) :
    validSparseB n (spAdd n A B) = true := by
  refine validSparseB_of_rows _ fun p hp => ?_
  rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
  rcases sorted_getD hA i with ⟨hsA, hltA⟩
  rcases sorted_getD hB i with ⟨hsB, hltB⟩
  refine ⟨List.mem_range.mp hi, rowAddMul_sorted 1 hsA hsB, fun q hq => ?_⟩
  rcases rowAddMul_mem_col hq with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact hltA (q.1, v) hv
  · exact hltB (q.1, v) hv

lemma validSparseB_shift {n c : ℕ} {A : SparseMat} (hA : validSparseB n A = true) :
    validSparseB n (spShift n c A) = true :=
  validSparseB_add hA (validSparseB_scale c (validSparseB_id n))

lemma sparseToMat_shift {n c : ℕ} {A : SparseMat} (hA : validSparseB n A = true) :
    sparseToMat n (spShift n c A) = shiftMat c (sparseToMat n A) := by
  rw [spShift, sparseToMat_add hA (validSparseB_scale c (validSparseB_id n)),
    sparseToMat_scale c (validSparseB_id n), sparseToMat_id n, shiftMat]

lemma sparseToMat_polyF {n : ℕ} {A : SparseMat} (hA : validSparseB n A = true) :
    sparseToMat n (spPolyF n A) = polyF (sparseToMat n A) := by
  rw [spPolyF, sparseToMat_mul hA (validSparseB_shift hA), sparseToMat_shift hA, polyF, shiftMat]
  simp

lemma sparseToMat_fromBlocks {na nb : ℕ} {A B : SparseMat}
    (hA : validSparseB na A = true) :
    ZModSim (Matrix.fromBlocks (sparseToMat na A) 0 0 (sparseToMat nb B))
      (sparseToMat (na + nb) (spFromBlocks na nb A B)) := by
  refine ZModSim.of_equiv_eq (sumFinEquiv na nb) fun i j => ?_
  simp only [sumFinEquiv, Equiv.coe_fn_symm_mk, sparseToMat, Matrix.of_apply, spFromBlocks,
    findRow_append, findRow_map_range, findRow_map_range_gen]
  by_cases hi : i.val < na
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    by_cases hj : j.val < na
    · simp only [hj, ↓reduceDIte, fromBlocks_apply₁₁]
      exact (sparseToMat_getD A ⟨i.val, hi⟩ ⟨j.val, hj⟩).symm
    · simp only [hj, ↓reduceDIte, fromBlocks_apply₁₂, Matrix.zero_apply]
      have hnot : ∀ p ∈ (findRow i.val A).getD [], p.1 ≠ j.val := by
        intro p hp
        have hlt := (sorted_getD hA i.val).2 p hp
        omega
      rw [rowGet_eq_zero_of_not_mem hnot]; simp
  · have hi2 : na ≤ i.val ∧ i.val < na + nb := ⟨by omega, i.isLt⟩
    simp only [hi, ↓reduceDIte, ↓reduceIte, hi2, and_self]
    rw [rowGet_spShiftCols_off]
    by_cases hj : j.val < na
    · have hle : ¬ na ≤ j.val := by omega
      simp [hj, hle]
    · have hle : na ≤ j.val := by omega
      have hil : i.val - na < nb := by have := i.isLt; omega
      have hjl : j.val - na < nb := by have := j.isLt; omega
      simp only [hj, ↓reduceDIte, hle, ↓reduceIte, fromBlocks_apply₂₂]
      exact (sparseToMat_getD B ⟨i.val - na, hil⟩ ⟨j.val - na, hjl⟩).symm

lemma sparseToMat_kronSum {na nb : ℕ} {A B : SparseMat}
    (hA : validSparseB na A = true) (hB : validSparseB nb B = true) :
    ZModSim (kronSum (sparseToMat na A) (sparseToMat nb B))
      (sparseToMat (na * nb) (spKronSum na nb A B)) := by
  refine ZModSim.of_equiv_eq (prodFinEquiv na nb) fun i j => ?_
  have hnb : 0 < nb := pos_of_fin_mul i
  have hia : i.val / nb < na := div_lt_of_fin_mul i
  have hib : i.val % nb < nb := Nat.mod_lt i.val hnb
  have hja : j.val / nb < na := div_lt_of_fin_mul j
  have hjb : j.val % nb < nb := Nat.mod_lt j.val hnb
  have hj_eq : j.val = (j.val / nb) * nb + (j.val % nb) := by
    have h := Nat.div_add_mod j.val nb; linarith
  simp only [sparseToMat, Matrix.of_apply, spKronSum, findRow_flatMap_range, hnb, ↓reduceIte,
    i.isLt]
  rcases sorted_getD hA (i.val / nb) with ⟨hsA, _⟩
  rcases sorted_getD hB (i.val % nb) with ⟨hsB, hltB⟩
  rw [rowAddMul_val 1 (sortedRow_spShiftCols hnb hsA) (sortedRow_spShiftCols Nat.zero_lt_one hsB) j.val]
  conv_rhs => rw [hj_eq]
  rw [rowGet_spShiftCols_mul hnb hib hjb, rowGet_spShiftCols_add hjb _ hltB]
  simp only [prodFinEquiv, Equiv.coe_fn_symm_mk, kronSum, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Nat.cast_one, one_mul]
  have h1 : (⟨i.val % nb, hib⟩ : Fin nb) = ⟨j.val % nb, hjb⟩ ↔ i.val % nb = j.val % nb := Fin.ext_iff
  have h2 : (⟨i.val / nb, hia⟩ : Fin na) = ⟨j.val / nb, hja⟩ ↔ i.val / nb = j.val / nb := Fin.ext_iff
  by_cases hm : i.val % nb = j.val % nb <;> by_cases hd : i.val / nb = j.val / nb
  · simp only [hm, hd, ↓reduceIte, mul_one, one_mul]
    cases hfa : findRow (j.val / nb) A <;> cases hfb : findRow (j.val % nb) B <;>
      simp [hfa, hfb, rowGet]
  · simp only [h2, hm, hd, ↓reduceIte, mul_one, zero_mul, add_zero, Nat.cast_zero]
    cases hfa : findRow (i.val / nb) A <;> simp [hfa, rowGet]
  · simp only [h1, hm, hd, ↓reduceIte, mul_zero, one_mul, zero_add, Nat.cast_zero]
    cases hfb : findRow (i.val % nb) B <;> simp [hfb, rowGet]
  · simp [h1, h2, hm, hd]

/-! ### Concrete matrices and verification of the 3 conjugations (`Q8`, `Q16`, `Q32`) -/

def matM1 : Matrix (Fin 2) (Fin 2) M32 := sparseToMat 2 spM1
def matV3 : Matrix (Fin 4) (Fin 4) M32 := sparseToMat 4 spV3
def matA8 : Matrix (Fin 8) (Fin 8) M32 := sparseToMat 8 spA8
def matV7 : Matrix (Fin 8) (Fin 8) M32 := sparseToMat 8 spV7
def matM2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) M32 := kronSum matM1 matM1

def spM2 : SparseMat := spKronSum 2 2 spM1 spM1

def spL8 : SparseMat := spKronSum 2 4 spM1 spM2
def spR8 : SparseMat :=
  spFromBlocks 4 4 spV3 (spFromBlocks 2 2 (spShift 2 2 spM1) (spShift 2 2 spM1))

def spL16 : SparseMat := spKronSum 4 4 spV3 spM2
def spR16 : SparseMat :=
  spFromBlocks 8 8 spA8 (spFromBlocks 4 4 (spShift 4 2 spV3) (spShift 4 2 spV3))

def spL32 : SparseMat := spKronSum 8 4 spA8 spM2
def spR32 : SparseMat :=
  spFromBlocks 8 24 spV7
    (spFromBlocks 16 8
      (spFromBlocks 8 8 (spShift 8 2 spA8) (spShift 8 2 spA8))
      (spFromBlocks 4 4 (spShift 4 4 spV3) (spShift 4 4 spV3)))

def rowDot (B : SparseMat) (j : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc % MOD
  | (k, v) :: tl, acc => rowDot B j tl (acc + v * rowGet ((findRow k B).getD []) j)

def spMulEqIdRow (n : ℕ) (rA : List (ℕ × ℕ)) (B : SparseMat) (i : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (rowDot B j rA 0 == (if i == j then 1 else 0)) && spMulEqIdRow n rA B i j

def spMulEqId (n : ℕ) (A B : SparseMat) : ℕ → Bool
  | 0 => true
  | i + 1 => spMulEqIdRow n ((findRow i A).getD []) B i n && spMulEqId n A B i

def spMulEqMulRow (n : ℕ) (rA : List (ℕ × ℕ)) (B : SparseMat) (rC : List (ℕ × ℕ)) (D : SparseMat) : ℕ → Bool
  | 0 => true
  | j + 1 => (rowDot B j rA 0 == rowDot D j rC 0) && spMulEqMulRow n rA B rC D j

def spMulEqMul (n : ℕ) (A B C D : SparseMat) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    spMulEqMulRow n ((findRow i A).getD []) B ((findRow i C).getD []) D n &&
    spMulEqMul n A B C D i

lemma rowDot_spec {n : ℕ} (B : SparseMat) (j : Fin n) :
    ∀ (r : List (ℕ × ℕ)) (acc : ℕ), SortedRow r → (∀ p ∈ r, p.1 < n) →
      (rowDot B j.val r acc : M32) =
        (acc : M32) + ∑ k : Fin n, (rowGet r k.val : M32) * sparseToMat n B k j
  | [], acc, _, _ => by simp [rowDot, rowGet, nat_cast_mod32]
  | (k0, v0) :: tl, acc, hs, hlt => by
    rcases List.pairwise_cons.mp hs with ⟨h1, h2⟩
    have hk0 : k0 < n := hlt (k0, v0) (List.mem_cons_self ..)
    have hlt_tl : ∀ p ∈ tl, p.1 < n := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have ih := rowDot_spec B j tl (acc + v0 * rowGet ((findRow k0 B).getD []) j.val) h2 hlt_tl
    simp only [rowDot]
    rw [ih, Nat.cast_add, Nat.cast_mul, sparseToMat_getD B ⟨k0, hk0⟩ j]
    have hsplit : ∑ k : Fin n, (rowGet ((k0, v0) :: tl) k.val : M32) * sparseToMat n B k j =
        (v0 : M32) * sparseToMat n B ⟨k0, hk0⟩ j +
        ∑ k : Fin n, (rowGet tl k.val : M32) * sparseToMat n B k j := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (⟨k0, hk0⟩ : Fin n)),
        ← Finset.add_sum_erase _ _ (mem_univ (⟨k0, hk0⟩ : Fin n))]
      have htl0 : rowGet tl k0 = 0 :=
        rowGet_eq_zero_of_not_mem fun p hp => Nat.ne_of_gt (h1 p hp)
      have hsame : ∑ x ∈ univ.erase (⟨k0, hk0⟩ : Fin n),
          (rowGet ((k0, v0) :: tl) x.val : M32) * sparseToMat n B x j =
          ∑ x ∈ univ.erase (⟨k0, hk0⟩ : Fin n),
          (rowGet tl x.val : M32) * sparseToMat n B x j := by
        refine sum_congr rfl fun x hx => ?_
        have hne : k0 ≠ x.val := fun h => (mem_erase.mp hx).1 (Fin.ext h.symm)
        simp [rowGet, beq_false_of_ne hne]
      rw [hsame, htl0]; simp [rowGet]
    rw [hsplit]; ring

lemma sparseToMat_mul_eq_one_of_bool {n : ℕ} {A B : SparseMat}
    (hA : validSparseB n A = true) (h : spMulEqId n A B n = true) :
    sparseToMat n A * sparseToMat n B = 1 := by
  have hrow : ∀ (i : Fin n) (k : ℕ), spMulEqIdRow n ((findRow i.val A).getD []) B i.val k = true →
      ∀ j : Fin n, j.val < k → (sparseToMat n A * sparseToMat n B) i j = (1 : Matrix (Fin n) (Fin n) M32) i j := by
    intro i k
    induction k with
    | zero => intro _ _ hj; exact (Nat.not_lt_zero _ hj).elim
    | succ k ih =>
      intro hr j hj
      simp only [spMulEqIdRow, Bool.and_eq_true, beq_iff_eq] at hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact ih hr.2 j hlt
      · rcases sorted_getD hA i.val with ⟨hs, hltA⟩
        have hd := rowDot_spec B j ((findRow i.val A).getD []) 0 hs hltA
        rw [Nat.cast_zero, zero_add] at hd
        have hmul : (sparseToMat n A * sparseToMat n B) i j = (rowDot B j.val ((findRow i.val A).getD []) 0 : M32) := by
          rw [hd, Matrix.mul_apply]
          refine sum_congr rfl fun x _ => by rw [sparseToMat_getD]
        rw [hmul, heq, hr.1]
        by_cases hij : i = j
        · subst hij; simp [heq]
        · have hne : i.val ≠ k := fun h0 => hij (Fin.ext (h0.trans heq.symm))
          simp [hij, hne]
  have hall : ∀ m, spMulEqId n A B m = true → ∀ i : Fin n, i.val < m → ∀ j : Fin n,
      (sparseToMat n A * sparseToMat n B) i j = (1 : Matrix (Fin n) (Fin n) M32) i j := by
    intro m
    induction m with
    | zero => intro _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ m ih =>
      intro hm i hi j
      simp only [spMulEqId, Bool.and_eq_true] at hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih hm.2 i hlt j
      · exact hrow i n (by simpa [heq] using hm.1) j j.isLt
  ext i j
  exact hall n h i i.isLt j

lemma sparseToMat_mul_eq_mul_of_bool {n : ℕ} {A B C D : SparseMat}
    (hA : validSparseB n A = true) (hC : validSparseB n C = true)
    (h : spMulEqMul n A B C D n = true) :
    sparseToMat n A * sparseToMat n B = sparseToMat n C * sparseToMat n D := by
  have hrow : ∀ (i : Fin n) (k : ℕ),
      spMulEqMulRow n ((findRow i.val A).getD []) B ((findRow i.val C).getD []) D k = true →
      ∀ j : Fin n, j.val < k →
        (sparseToMat n A * sparseToMat n B) i j = (sparseToMat n C * sparseToMat n D) i j := by
    intro i k
    induction k with
    | zero => intro _ _ hj; exact (Nat.not_lt_zero _ hj).elim
    | succ k ih =>
      intro hr j hj
      simp only [spMulEqMulRow, Bool.and_eq_true, beq_iff_eq] at hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact ih hr.2 j hlt
      · rcases sorted_getD hA i.val with ⟨hsA, hltA⟩
        rcases sorted_getD hC i.val with ⟨hsC, hltC⟩
        have hd1 := rowDot_spec B j ((findRow i.val A).getD []) 0 hsA hltA
        have hd2 := rowDot_spec D j ((findRow i.val C).getD []) 0 hsC hltC
        rw [Nat.cast_zero, zero_add] at hd1 hd2
        have hm1 : (sparseToMat n A * sparseToMat n B) i j =
            (rowDot B j.val ((findRow i.val A).getD []) 0 : M32) := by
          rw [hd1, Matrix.mul_apply]; exact sum_congr rfl fun x _ => by rw [sparseToMat_getD]
        have hm2 : (sparseToMat n C * sparseToMat n D) i j =
            (rowDot D j.val ((findRow i.val C).getD []) 0 : M32) := by
          rw [hd2, Matrix.mul_apply]; exact sum_congr rfl fun x _ => by rw [sparseToMat_getD]
        rw [hm1, hm2, heq, hr.1]
  have hall : ∀ m, spMulEqMul n A B C D m = true → ∀ i : Fin n, i.val < m → ∀ j : Fin n,
      (sparseToMat n A * sparseToMat n B) i j = (sparseToMat n C * sparseToMat n D) i j := by
    intro m
    induction m with
    | zero => intro _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ m ih =>
      intro hm i hi j
      simp only [spMulEqMul, Bool.and_eq_true] at hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih hm.2 i hlt j
      · exact hrow i n (by simpa [heq] using hm.1) j j.isLt
  ext i j
  exact hall n h i i.isLt j

lemma zmodSim_of_sparse {n : ℕ} (Q Qi : SparseMat) {L R : SparseMat}
    (hQ : validSparseB n Q = true)
    (hR : validSparseB n R = true)
    (hinv : spMulEqId n Q Qi n = true)
    (hmul : spMulEqMul n Q L R Q n = true) :
    ZModSim (sparseToMat n L) (sparseToMat n R) := by
  have hQ_inv : sparseToMat n Q * sparseToMat n Qi = 1 :=
    sparseToMat_mul_eq_one_of_bool hQ hinv
  have hQi_inv : sparseToMat n Qi * sparseToMat n Q = 1 :=
    mat_mul_comm_one hQ_inv
  have hQ_mul : sparseToMat n Q * sparseToMat n L = sparseToMat n R * sparseToMat n Q :=
    sparseToMat_mul_eq_mul_of_bool hQ hR hmul
  refine ⟨Equiv.refl (Fin n), sparseToMat n Q, sparseToMat n Qi, hQ_inv, hQi_inv, ?_⟩
  have hre : (Matrix.of fun i j => sparseToMat n L ((Equiv.refl (Fin n)).symm i) ((Equiv.refl (Fin n)).symm j)) =
      sparseToMat n L := by ext i j; rfl
  rw [hre]; exact hQ_mul

lemma valid_spM1 : validSparseB 2 spM1 = true := by rfl
lemma valid_spV3 : validSparseB 4 spV3 = true := by rfl
lemma valid_spA8 : validSparseB 8 spA8 = true := by rfl
lemma valid_spV7 : validSparseB 8 spV7 = true := by rfl
lemma valid_spM2 : validSparseB 4 spM2 = true := by rfl

lemma sim_M2_sp : ZModSim matM2 (sparseToMat 4 spM2) :=
  sparseToMat_kronSum valid_spM1 valid_spM1

lemma sim_Q8_raw : ZModSim (sparseToMat 8 spL8) (sparseToMat 8 spR8) :=
  zmodSim_of_sparse spQ8 spQ8inv (by rfl) (by rfl) (by rfl) (by rfl)

lemma sim_Q16_raw : ZModSim (sparseToMat 16 spL16) (sparseToMat 16 spR16) :=
  zmodSim_of_sparse spQ16 spQ16inv (by rfl) (by rfl) (by rfl) (by rfl)

lemma sim_Q32_raw : ZModSim (sparseToMat 32 spL32) (sparseToMat 32 spR32) :=
  zmodSim_of_sparse spQ32 spQ32inv (by rfl) (by rfl) (by rfl) (by rfl)

lemma sim_Q8 :
    ZModSim (kronSum matM1 matM2)
      (Matrix.fromBlocks matV3 0 0 (repMat 2 (shiftMat 2 matM1))) := by
  have hL : ZModSim (kronSum matM1 matM2) (sparseToMat 8 spL8) :=
    (ZModSim.map_kronSum (ZModSim.refl matM1) sim_M2_sp).trans
      (sparseToMat_kronSum valid_spM1 valid_spM2)
  have hsh : sparseToMat 2 (spShift 2 2 spM1) = shiftMat 2 matM1 :=
    sparseToMat_shift valid_spM1
  have hR1 : ZModSim (Matrix.fromBlocks (shiftMat 2 matM1) 0 0 (shiftMat 2 matM1))
      (sparseToMat 4 (spFromBlocks 2 2 (spShift 2 2 spM1) (spShift 2 2 spM1))) := by
    rw [← hsh]
    exact sparseToMat_fromBlocks (validSparseB_shift valid_spM1)
  have hR2 : ZModSim (Matrix.fromBlocks matV3 0 0 (Matrix.fromBlocks (shiftMat 2 matM1) 0 0 (shiftMat 2 matM1)))
      (sparseToMat 8 spR8) :=
    (ZModSim.map_fromBlocks (ZModSim.refl matV3) hR1).trans (sparseToMat_fromBlocks valid_spV3)
  exact hL.trans (sim_Q8_raw.trans (hR2.symm.trans
    (ZModSim.map_fromBlocks (ZModSim.refl matV3) (repMat_two (shiftMat 2 matM1)))))

lemma sim_Q16 :
    ZModSim (kronSum matV3 matM2)
      (Matrix.fromBlocks matA8 0 0 (repMat 2 (shiftMat 2 matV3))) := by
  have hL : ZModSim (kronSum matV3 matM2) (sparseToMat 16 spL16) :=
    (ZModSim.map_kronSum (ZModSim.refl matV3) sim_M2_sp).trans
      (sparseToMat_kronSum valid_spV3 valid_spM2)
  have hsh : sparseToMat 4 (spShift 4 2 spV3) = shiftMat 2 matV3 :=
    sparseToMat_shift valid_spV3
  have hR1 : ZModSim (Matrix.fromBlocks (shiftMat 2 matV3) 0 0 (shiftMat 2 matV3))
      (sparseToMat 8 (spFromBlocks 4 4 (spShift 4 2 spV3) (spShift 4 2 spV3))) := by
    rw [← hsh]
    exact sparseToMat_fromBlocks (validSparseB_shift valid_spV3)
  have hR2 : ZModSim (Matrix.fromBlocks matA8 0 0 (Matrix.fromBlocks (shiftMat 2 matV3) 0 0 (shiftMat 2 matV3)))
      (sparseToMat 16 spR16) :=
    (ZModSim.map_fromBlocks (ZModSim.refl matA8) hR1).trans (sparseToMat_fromBlocks valid_spA8)
  exact hL.trans (sim_Q16_raw.trans (hR2.symm.trans
    (ZModSim.map_fromBlocks (ZModSim.refl matA8) (repMat_two (shiftMat 2 matV3)))))

lemma sim_Q32 :
    ZModSim (kronSum matA8 matM2)
      (Matrix.fromBlocks matV7 0 0
        (Matrix.fromBlocks (repMat 2 (shiftMat 2 matA8)) 0 0 (repMat 2 (shiftMat 4 matV3)))) := by
  have hL : ZModSim (kronSum matA8 matM2) (sparseToMat 32 spL32) :=
    (ZModSim.map_kronSum (ZModSim.refl matA8) sim_M2_sp).trans
      (sparseToMat_kronSum valid_spA8 valid_spM2)
  have hshA : sparseToMat 8 (spShift 8 2 spA8) = shiftMat 2 matA8 :=
    sparseToMat_shift valid_spA8
  have hshV : sparseToMat 4 (spShift 4 4 spV3) = shiftMat 4 matV3 :=
    sparseToMat_shift valid_spV3
  have hA2 : ZModSim (Matrix.fromBlocks (shiftMat 2 matA8) 0 0 (shiftMat 2 matA8))
      (sparseToMat 16 (spFromBlocks 8 8 (spShift 8 2 spA8) (spShift 8 2 spA8))) := by
    rw [← hshA]
    exact sparseToMat_fromBlocks (validSparseB_shift valid_spA8)
  have hV2 : ZModSim (Matrix.fromBlocks (shiftMat 4 matV3) 0 0 (shiftMat 4 matV3))
      (sparseToMat 8 (spFromBlocks 4 4 (spShift 4 4 spV3) (spShift 4 4 spV3))) := by
    rw [← hshV]
    exact sparseToMat_fromBlocks (validSparseB_shift valid_spV3)
  have h24 : ZModSim
      (Matrix.fromBlocks
        (Matrix.fromBlocks (shiftMat 2 matA8) 0 0 (shiftMat 2 matA8)) 0 0
        (Matrix.fromBlocks (shiftMat 4 matV3) 0 0 (shiftMat 4 matV3)))
      (sparseToMat 24
        (spFromBlocks 16 8
          (spFromBlocks 8 8 (spShift 8 2 spA8) (spShift 8 2 spA8))
          (spFromBlocks 4 4 (spShift 4 4 spV3) (spShift 4 4 spV3)))) :=
    (ZModSim.map_fromBlocks hA2 hV2).trans (sparseToMat_fromBlocks (by rfl))
  have hR : ZModSim
      (Matrix.fromBlocks matV7 0 0
        (Matrix.fromBlocks
          (Matrix.fromBlocks (shiftMat 2 matA8) 0 0 (shiftMat 2 matA8)) 0 0
          (Matrix.fromBlocks (shiftMat 4 matV3) 0 0 (shiftMat 4 matV3))))
      (sparseToMat 32 spR32) :=
    (ZModSim.map_fromBlocks (ZModSim.refl matV7) h24).trans (sparseToMat_fromBlocks valid_spV7)
  exact hL.trans (sim_Q32_raw.trans (hR.symm.trans
    (ZModSim.map_fromBlocks (ZModSim.refl matV7)
      (ZModSim.map_fromBlocks (repMat_two (shiftMat 2 matA8)) (repMat_two (shiftMat 4 matV3))))))

/-! ### Linking `upperLap n` to `matM1` and `kronSum` -/

def upperLap32 (n : ℕ) : Matrix (Vertex n) (Vertex n) M32 :=
  (upperLap n).map (Int.castRingHom M32)

lemma matM1_entries :
    matM1 0 0 = 0 ∧ matM1 0 1 = -1 ∧ matM1 1 0 = 0 ∧ matM1 1 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

def vertex1Equiv : Vertex 1 ≃ Fin 2 where
  toFun s := if (0 : Fin 1) ∈ s then 1 else 0
  invFun i := if i.val = 0 then ∅ else {0}
  left_inv s := by
    by_cases h : (0 : Fin 1) ∈ s
    · simp only [h, ↓reduceIte]
      ext x; fin_cases x; simp [h]
    · simp only [h, ↓reduceIte]
      ext x; fin_cases x; simp [h]
  right_inv i := by fin_cases i <;> simp

lemma upperLap1_sim : ZModSim (upperLap32 1) matM1 := by
  rcases matM1_entries with ⟨h00, h01, h10, h11⟩
  refine ZModSim.of_equiv_eq vertex1Equiv fun i j => ?_
  fin_cases i <;> fin_cases j
  · simp [vertex1Equiv, upperLap32, upperLap, h00]
  · simp [vertex1Equiv, upperLap32, upperLap, h01]
  · simp [vertex1Equiv, upperLap32, upperLap, h10]
  · simp [vertex1Equiv, upperLap32, upperLap, h11]

noncomputable def vertexSuccEquiv (n : ℕ) : Vertex (n + 1) ≃ Vertex n × Fin 2 :=
  ((splitEquiv n).trans (finTwoSumEquiv (Vertex n))).trans (Equiv.prodComm (Fin 2) (Vertex n))

lemma vertexSuccEquiv_symm_zero (n : ℕ) (u : Vertex n) :
    (vertexSuccEquiv n).symm (u, 0) = u.map Fin.castSuccEmb := by
  simp [vertexSuccEquiv, finTwoSumEquiv, splitEquiv]

lemma vertexSuccEquiv_symm_one (n : ℕ) (u : Vertex n) :
    (vertexSuccEquiv n).symm (u, 1) = insert (Fin.last n) (u.map Fin.castSuccEmb) := by
  simp [vertexSuccEquiv, finTwoSumEquiv, splitEquiv]

lemma upperLap_succ_sim (n : ℕ) :
    ZModSim (upperLap32 (n + 1)) (kronSum (upperLap32 n) matM1) := by
  rcases matM1_entries with ⟨h00, h01, h10, h11⟩
  refine ZModSim.of_equiv_eq (vertexSuccEquiv n) fun ⟨u, a⟩ ⟨v, b⟩ => ?_
  have hmap_eq : (u.map Fin.castSuccEmb = v.map Fin.castSuccEmb) ↔ u = v := by
    constructor
    · intro h; ext i
      have hi : Fin.castSucc i ∈ u.map Fin.castSuccEmb ↔ Fin.castSucc i ∈ v.map Fin.castSuccEmb := by rw [h]
      simpa using hi
    · rintro rfl; rfl
  have hmap_sub : (u.map Fin.castSuccEmb ⊆ v.map Fin.castSuccEmb) ↔ u ⊆ v := by
    constructor
    · intro h i hi
      have := h (mem_map.mpr ⟨i, hi, rfl⟩)
      simpa using this
    · intro h x hx
      rcases mem_map.mp hx with ⟨i, hi, rfl⟩
      exact mem_map.mpr ⟨i, h hi, rfl⟩
  have hlast : ∀ w : Vertex n, Fin.last n ∉ w.map Fin.castSuccEmb := by
    intro w; simp [Fin.castSucc_ne_last]
  fin_cases a <;> fin_cases b
  · change upperLap32 (n + 1) ((vertexSuccEquiv n).symm (u, 0)) ((vertexSuccEquiv n).symm (v, 0)) =
      kronSum (upperLap32 n) matM1 (u, 0) (v, 0)
    rw [vertexSuccEquiv_symm_zero, vertexSuccEquiv_symm_zero]
    simp only [upperLap32, Matrix.map_apply, upperLap, kronSum, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, h00, mul_zero, add_zero, mul_one,
      hmap_eq, hmap_sub, card_map, ↓reduceIte]
  · change upperLap32 (n + 1) ((vertexSuccEquiv n).symm (u, 0)) ((vertexSuccEquiv n).symm (v, 1)) =
      kronSum (upperLap32 n) matM1 (u, 0) (v, 1)
    rw [vertexSuccEquiv_symm_zero, vertexSuccEquiv_symm_one]
    simp only [upperLap32, Matrix.map_apply, upperLap, kronSum, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, h01, zero_ne_one, ↓reduceIte, mul_zero, zero_add]
    have hne : u.map Fin.castSuccEmb ≠ insert (Fin.last n) (v.map Fin.castSuccEmb) := by
      intro h
      have hm : Fin.last n ∈ u.map Fin.castSuccEmb := h ▸ mem_insert_self _ _
      exact hlast u hm
    have hsub_iff : (u.map Fin.castSuccEmb ⊆ insert (Fin.last n) (v.map Fin.castSuccEmb) ∧
        (u.map Fin.castSuccEmb).card + 1 = (insert (Fin.last n) (v.map Fin.castSuccEmb)).card) ↔
        u = v := by
      rw [card_map, card_insert_of_notMem (hlast v), card_map]
      constructor
      · rintro ⟨hsub, hcard⟩
        have huv : u ⊆ v := by
          intro i hi
          have hm := hsub (mem_map.mpr ⟨i, hi, rfl⟩)
          rcases mem_insert.mp hm with hfl | hvm
          · exact (Fin.castSucc_ne_last i hfl).elim
          · simpa using hvm
        exact Finset.eq_of_subset_of_card_le huv (by omega)
      · rintro rfl
        exact ⟨subset_insert _ _, rfl⟩
    simp only [hne, ↓reduceIte, hsub_iff]
    by_cases huv : u = v <;> simp [huv]
  · change upperLap32 (n + 1) ((vertexSuccEquiv n).symm (u, 1)) ((vertexSuccEquiv n).symm (v, 0)) =
      kronSum (upperLap32 n) matM1 (u, 1) (v, 0)
    rw [vertexSuccEquiv_symm_one, vertexSuccEquiv_symm_zero]
    simp only [upperLap32, Matrix.map_apply, upperLap, kronSum, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, h10, one_ne_zero, ↓reduceIte, mul_zero, zero_add]
    have hne : insert (Fin.last n) (u.map Fin.castSuccEmb) ≠ v.map Fin.castSuccEmb := by
      intro h
      have hm : Fin.last n ∈ v.map Fin.castSuccEmb := h ▸ mem_insert_self _ _
      exact hlast v hm
    have hnsub : ¬ insert (Fin.last n) (u.map Fin.castSuccEmb) ⊆ v.map Fin.castSuccEmb := by
      intro h
      exact hlast v (h (mem_insert_self _ _))
    simp [hne, hnsub]
  · change upperLap32 (n + 1) ((vertexSuccEquiv n).symm (u, 1)) ((vertexSuccEquiv n).symm (v, 1)) =
      kronSum (upperLap32 n) matM1 (u, 1) (v, 1)
    rw [vertexSuccEquiv_symm_one, vertexSuccEquiv_symm_one]
    simp only [upperLap32, Matrix.map_apply, upperLap, kronSum, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, h11, ↓reduceIte, mul_one]
    have hins_eq : (insert (Fin.last n) (u.map Fin.castSuccEmb) =
        insert (Fin.last n) (v.map Fin.castSuccEmb)) ↔ u = v := by
      constructor
      · intro h; ext i
        have hi : Fin.castSucc i ∈ insert (Fin.last n) (u.map Fin.castSuccEmb) ↔
            Fin.castSucc i ∈ insert (Fin.last n) (v.map Fin.castSuccEmb) := by rw [h]
        simpa [Fin.castSucc_ne_last] using hi
      · rintro rfl; rfl
    have hins_sub : (insert (Fin.last n) (u.map Fin.castSuccEmb) ⊆
        insert (Fin.last n) (v.map Fin.castSuccEmb)) ↔ u ⊆ v := by
      constructor
      · intro h i hi
        have hm := h (mem_insert_of_mem (mem_map.mpr ⟨i, hi, rfl⟩))
        rcases mem_insert.mp hm with hfl | hvm
        · exact (Fin.castSucc_ne_last i hfl).elim
        · simpa using hvm
      · intro h
        exact insert_subset_insert _ (hmap_sub.mpr h)
    simp only [hins_eq, hins_sub, card_insert_of_notMem (hlast u), card_insert_of_notMem (hlast v),
      card_map]
    by_cases huv : u = v
    · subst huv; simp; ring
    · by_cases hc : u ⊆ v ∧ u.card + 1 = v.card
      · simp [huv, hc]
      · simp [huv, hc]

lemma upperLap_add_sim (a : ℕ) : ∀ b, 1 ≤ b →
    ZModSim (upperLap32 (a + b)) (kronSum (upperLap32 a) (upperLap32 b))
  | 0, hb => (Nat.not_succ_le_zero 0 hb).elim
  | 1, _ => (upperLap_succ_sim a).trans (ZModSim.map_kronSum (ZModSim.refl _) upperLap1_sim.symm)
  | b + 2, _ => by
      have ih := upperLap_add_sim a (b + 1) (by omega)
      have h1 : ZModSim (upperLap32 (a + (b + 2))) (kronSum (upperLap32 (a + (b + 1))) matM1) :=
        upperLap_succ_sim (a + (b + 1))
      have h2 : ZModSim (kronSum (upperLap32 (a + (b + 1))) matM1)
          (kronSum (kronSum (upperLap32 a) (upperLap32 (b + 1))) matM1) :=
        ZModSim.map_kronSum ih (ZModSim.refl matM1)
      have h3 : ZModSim (kronSum (kronSum (upperLap32 a) (upperLap32 (b + 1))) matM1)
          (kronSum (upperLap32 a) (kronSum (upperLap32 (b + 1)) matM1)) :=
        kronSum_assoc _ _ _
      have h4 : ZModSim (kronSum (upperLap32 a) (kronSum (upperLap32 (b + 1)) matM1))
          (kronSum (upperLap32 a) (upperLap32 (b + 2))) :=
        ZModSim.map_kronSum (ZModSim.refl _) (upperLap_succ_sim (b + 1)).symm
      exact h1.trans (h2.trans (h3.trans h4))

/-! ### Chaining `upperLap32` decompositions: `n = 2, 3, 5, 7, 12` -/

lemma sim_upperLap2 : ZModSim (upperLap32 2) matM2 :=
  (upperLap_succ_sim 1).trans (ZModSim.map_kronSum upperLap1_sim (ZModSim.refl matM1))

lemma sim_upperLap3 :
    ZModSim (upperLap32 3)
      (Matrix.fromBlocks matV3 0 0 (repMat 2 (shiftMat 2 matM1))) :=
  (upperLap_add_sim 1 2 (by omega)).trans
    ((ZModSim.map_kronSum upperLap1_sim sim_upperLap2).trans sim_Q8)

lemma sim_upperLap5 :
    ZModSim (upperLap32 5)
      (Matrix.fromBlocks matA8 0 0
        (Matrix.fromBlocks (repMat 4 (shiftMat 2 matV3)) 0 0 (repMat 4 (shiftMat 4 matM1)))) := by
  have h1 : ZModSim (upperLap32 5) (kronSum (upperLap32 3) (upperLap32 2)) :=
    upperLap_add_sim 3 2 (by omega)
  have h2 : ZModSim (kronSum (upperLap32 3) (upperLap32 2))
      (kronSum (Matrix.fromBlocks matV3 0 0 (repMat 2 (shiftMat 2 matM1))) matM2) :=
    ZModSim.map_kronSum sim_upperLap3 sim_upperLap2
  have h3 : ZModSim (kronSum (Matrix.fromBlocks matV3 0 0 (repMat 2 (shiftMat 2 matM1))) matM2)
      (Matrix.fromBlocks (kronSum matV3 matM2) 0 0 (kronSum (repMat 2 (shiftMat 2 matM1)) matM2)) :=
    kronSum_fromBlocks_left _ _ _
  have h4b : ZModSim (kronSum (repMat 2 (shiftMat 2 matM1)) matM2)
      (Matrix.fromBlocks (repMat 2 (shiftMat 2 matV3)) 0 0 (repMat 4 (shiftMat 4 matM1))) := by
    have s1 := kronSum_repMat_left 2 (shiftMat 2 matM1) matM2
    rw [kronSum_shift_left] at s1
    have s2 : ZModSim (repMat 2 (shiftMat 2 (kronSum matM1 matM2)))
        (repMat 2 (shiftMat 2 (Matrix.fromBlocks matV3 0 0 (repMat 2 (shiftMat 2 matM1))))) :=
      ZModSim.map_repMat 2 (ZModSim.map_shift 2 sim_Q8)
    rw [shiftMat_fromBlocks, shiftMat_repMat, shiftMat_shiftMat] at s2
    have s3 := repMat_fromBlocks 2 (shiftMat 2 matV3) (repMat 2 (shiftMat 4 matM1))
    have s4 := ZModSim.map_fromBlocks (ZModSim.refl (repMat 2 (shiftMat 2 matV3)))
      (repMat_repMat 2 2 (shiftMat 4 matM1))
    exact s1.trans (s2.trans (s3.trans s4))
  have h4 := ZModSim.map_fromBlocks sim_Q16 h4b
  have h5 := fromBlocks_assoc matA8 (repMat 2 (shiftMat 2 matV3))
    (Matrix.fromBlocks (repMat 2 (shiftMat 2 matV3)) 0 0 (repMat 4 (shiftMat 4 matM1)))
  have h6 := ZModSim.map_fromBlocks (ZModSim.refl matA8)
    ((fromBlocks_assoc (repMat 2 (shiftMat 2 matV3)) (repMat 2 (shiftMat 2 matV3))
      (repMat 4 (shiftMat 4 matM1))).symm.trans
      (ZModSim.map_fromBlocks (repMat_add 2 2 (shiftMat 2 matV3)) (ZModSim.refl _)))
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

lemma sim_upperLap7 :
    ZModSim (upperLap32 7)
      (Matrix.fromBlocks matV7 0 0
        (Matrix.fromBlocks (repMat 6 (shiftMat 2 matA8)) 0 0
          (Matrix.fromBlocks (repMat 14 (shiftMat 4 matV3)) 0 0 (repMat 8 (shiftMat 6 matM1))))) := by
  have h1 : ZModSim (upperLap32 7) (kronSum (upperLap32 5) (upperLap32 2)) :=
    upperLap_add_sim 5 2 (by omega)
  have h2 : ZModSim (kronSum (upperLap32 5) (upperLap32 2))
      (kronSum
        (Matrix.fromBlocks matA8 0 0
          (Matrix.fromBlocks (repMat 4 (shiftMat 2 matV3)) 0 0 (repMat 4 (shiftMat 4 matM1))))
        matM2) :=
    ZModSim.map_kronSum sim_upperLap5 sim_upperLap2
  have h3a := kronSum_fromBlocks_left matA8
    (Matrix.fromBlocks (repMat 4 (shiftMat 2 matV3)) 0 0 (repMat 4 (shiftMat 4 matM1))) matM2
  have h3b := ZModSim.map_fromBlocks (ZModSim.refl (kronSum matA8 matM2))
    (kronSum_fromBlocks_left (repMat 4 (shiftMat 2 matV3)) (repMat 4 (shiftMat 4 matM1)) matM2)
  have hp2 : ZModSim (kronSum (repMat 4 (shiftMat 2 matV3)) matM2)
      (Matrix.fromBlocks (repMat 4 (shiftMat 2 matA8)) 0 0 (repMat 8 (shiftMat 4 matV3))) := by
    have s1 := kronSum_repMat_left 4 (shiftMat 2 matV3) matM2
    rw [kronSum_shift_left] at s1
    have s2 := ZModSim.map_repMat 4 (ZModSim.map_shift 2 sim_Q16)
    rw [shiftMat_fromBlocks, shiftMat_repMat, shiftMat_shiftMat] at s2
    have s3 := repMat_fromBlocks 4 (shiftMat 2 matA8) (repMat 2 (shiftMat 4 matV3))
    have s4 := ZModSim.map_fromBlocks (ZModSim.refl (repMat 4 (shiftMat 2 matA8))) (repMat_repMat 4 2 (shiftMat 4 matV3))
    exact s1.trans (s2.trans (s3.trans s4))
  have hp3 : ZModSim (kronSum (repMat 4 (shiftMat 4 matM1)) matM2)
      (Matrix.fromBlocks (repMat 4 (shiftMat 4 matV3)) 0 0 (repMat 8 (shiftMat 6 matM1))) := by
    have s1 := kronSum_repMat_left 4 (shiftMat 4 matM1) matM2
    rw [kronSum_shift_left] at s1
    have s2 := ZModSim.map_repMat 4 (ZModSim.map_shift 4 sim_Q8)
    rw [shiftMat_fromBlocks, shiftMat_repMat, shiftMat_shiftMat] at s2
    have s3 := repMat_fromBlocks 4 (shiftMat 4 matV3) (repMat 2 (shiftMat 6 matM1))
    have s4 := ZModSim.map_fromBlocks (ZModSim.refl (repMat 4 (shiftMat 4 matV3))) (repMat_repMat 4 2 (shiftMat 6 matM1))
    exact s1.trans (s2.trans (s3.trans s4))
  have h4 := ZModSim.map_fromBlocks sim_Q32 (ZModSim.map_fromBlocks hp2 hp3)
  let A2 := repMat 2 (shiftMat 2 matA8)
  let A4 := repMat 4 (shiftMat 2 matA8)
  let V2 := repMat 2 (shiftMat 4 matV3)
  let V4 := repMat 4 (shiftMat 4 matV3)
  let V8 := repMat 8 (shiftMat 4 matV3)
  let V12 := repMat 12 (shiftMat 4 matV3)
  let M8 := repMat 8 (shiftMat 6 matM1)
  have hR1 : ZModSim
      (Matrix.fromBlocks (Matrix.fromBlocks A4 0 0 V8) 0 0 (Matrix.fromBlocks V4 0 0 M8))
      (Matrix.fromBlocks A4 0 0 (Matrix.fromBlocks V12 0 0 M8)) :=
    (fromBlocks_assoc A4 V8 (Matrix.fromBlocks V4 0 0 M8)).trans
      (ZModSim.map_fromBlocks (ZModSim.refl A4)
        ((fromBlocks_assoc V8 V4 M8).symm.trans
          (ZModSim.map_fromBlocks (repMat_add 8 4 (shiftMat 4 matV3)) (ZModSim.refl M8))))
  have hMid : ZModSim
      (Matrix.fromBlocks (Matrix.fromBlocks A2 0 0 V2) 0 0
        (Matrix.fromBlocks A4 0 0 (Matrix.fromBlocks V12 0 0 M8)))
      (Matrix.fromBlocks (repMat 6 (shiftMat 2 matA8)) 0 0
        (Matrix.fromBlocks (repMat 14 (shiftMat 4 matV3)) 0 0 M8)) := by
    have t1 := fromBlocks_assoc A2 V2 (Matrix.fromBlocks A4 0 0 (Matrix.fromBlocks V12 0 0 M8))
    have t2 : ZModSim
        (Matrix.fromBlocks V2 0 0 (Matrix.fromBlocks A4 0 0 (Matrix.fromBlocks V12 0 0 M8)))
        (Matrix.fromBlocks A4 0 0 (Matrix.fromBlocks (repMat 14 (shiftMat 4 matV3)) 0 0 M8)) :=
      ((fromBlocks_assoc V2 A4 (Matrix.fromBlocks V12 0 0 M8)).symm.trans
        ((ZModSim.map_fromBlocks (fromBlocks_comm V2 A4) (ZModSim.refl (Matrix.fromBlocks V12 0 0 M8))).trans
          (fromBlocks_assoc A4 V2 (Matrix.fromBlocks V12 0 0 M8)))).trans
        (ZModSim.map_fromBlocks (ZModSim.refl A4)
          ((fromBlocks_assoc V2 V12 M8).symm.trans
            (ZModSim.map_fromBlocks (repMat_add 2 12 (shiftMat 4 matV3)) (ZModSim.refl M8))))
    have t3 := (t1.trans (ZModSim.map_fromBlocks (ZModSim.refl A2) t2)).trans
      ((fromBlocks_assoc A2 A4 (Matrix.fromBlocks (repMat 14 (shiftMat 4 matV3)) 0 0 M8)).symm.trans
        (ZModSim.map_fromBlocks (repMat_add 2 4 (shiftMat 2 matA8))
          (ZModSim.refl (Matrix.fromBlocks (repMat 14 (shiftMat 4 matV3)) 0 0 M8))))
    exact t3
  have h5 := (ZModSim.map_fromBlocks (ZModSim.refl (Matrix.fromBlocks matV7 0 0 (Matrix.fromBlocks A2 0 0 V2))) hR1).trans
    ((fromBlocks_assoc matV7 (Matrix.fromBlocks A2 0 0 V2)
      (Matrix.fromBlocks A4 0 0 (Matrix.fromBlocks V12 0 0 M8))).trans
      (ZModSim.map_fromBlocks (ZModSim.refl matV7) hMid))
  exact h1.trans (h2.trans (h3a.trans (h3b.trans (h4.trans h5))))

/-! ### The 9 sparse block matrices of `f(M_12)` and the 2-adic kernel product theorem -/

def sp_b_V7_A8_0 : SparseMat := spPolyF 64 (spKronSum 8 8 spV7 spA8)
def sp_b_A8_A8_2 : SparseMat := spPolyF 64 (spShift 64 2 (spKronSum 8 8 spA8 spA8))
def sp_b_V7_V3_2 : SparseMat := spPolyF 32 (spShift 32 2 (spKronSum 8 4 spV7 spV3))
def sp_b_A8_V3_4 : SparseMat := spPolyF 32 (spShift 32 4 (spKronSum 8 4 spA8 spV3))
def sp_b_V7_M1_4 : SparseMat := spPolyF 16 (spShift 16 4 (spKronSum 8 2 spV7 spM1))
def sp_b_A8_M1_6 : SparseMat := spPolyF 16 (spShift 16 6 (spKronSum 8 2 spA8 spM1))
def sp_b_V3_V3_6 : SparseMat := spPolyF 16 (spShift 16 6 (spKronSum 4 4 spV3 spV3))
def sp_b_V3_M1_8 : SparseMat := spPolyF 8 (spShift 8 8 (spKronSum 4 2 spV3 spM1))
def sp_b_M1_M1_10 : SparseMat := spPolyF 4 (spShift 4 10 (spKronSum 2 2 spM1 spM1))

lemma kerCard_polyF_shift_kronSum {na nb : ℕ} {A B : SparseMat}
    (hA : validSparseB na A = true) (hB : validSparseB nb B = true)
    (hK : validSparseB (na * nb) (spKronSum na nb A B) = true)
    (c r : ℕ) (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((polyF (shiftMat c (kronSum (sparseToMat na A) (sparseToMat nb B)))).map
        (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      kerCard ((sparseToMat (na * nb) (spPolyF (na * nb) (spShift (na * nb) c (spKronSum na nb A B)))).map
        (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) := by
  have h1 : ZModSim (polyF (shiftMat c (kronSum (sparseToMat na A) (sparseToMat nb B))))
      (polyF (shiftMat c (sparseToMat (na * nb) (spKronSum na nb A B)))) :=
    ZModSim.map_polyF (ZModSim.map_shift c (sparseToMat_kronSum hA hB))
  rw [← sparseToMat_shift hK, ← sparseToMat_polyF (validSparseB_shift hK)] at h1
  exact kerCard_zmodSim_cast h1 hr

lemma kerCard_polyF_kronSum_zero {na nb : ℕ} {A B : SparseMat}
    (hA : validSparseB na A = true) (hB : validSparseB nb B = true)
    (hK : validSparseB (na * nb) (spKronSum na nb A B) = true)
    (r : ℕ) (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((polyF (kronSum (sparseToMat na A) (sparseToMat nb B))).map
        (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      kerCard ((sparseToMat (na * nb) (spPolyF (na * nb) (spKronSum na nb A B))).map
        (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) := by
  have h1 : ZModSim (polyF (kronSum (sparseToMat na A) (sparseToMat nb B)))
      (polyF (sparseToMat (na * nb) (spKronSum na nb A B))) :=
    ZModSim.map_polyF (sparseToMat_kronSum hA hB)
  rw [← sparseToMat_polyF hK] at h1
  exact kerCard_zmodSim_cast h1 hr

lemma kerCard_polyF_kronSum_M5 {α : Type} [Fintype α] [DecidableEq α]
    (X : Matrix α α M32) (c : ℕ) (r : ℕ) (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((polyF (kronSum (shiftMat c X) (upperLap32 5))).map
        (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      kerCard ((polyF (shiftMat c (kronSum X matA8))).map
        (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) *
      kerCard ((polyF (shiftMat (c + 2) (kronSum X matV3))).map
        (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 4 *
      kerCard ((polyF (shiftMat (c + 4) (kronSum X matM1))).map
        (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 4 := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  have hs1 : ZModSim (kronSum (shiftMat c X) (upperLap32 5))
      (Matrix.fromBlocks (shiftMat c (kronSum X matA8)) 0 0
        (Matrix.fromBlocks
          (repMat 4 (shiftMat (c + 2) (kronSum X matV3))) 0 0
          (repMat 4 (shiftMat (c + 4) (kronSum X matM1))))) := by
    have t1 := ZModSim.map_kronSum (ZModSim.refl (shiftMat c X)) sim_upperLap5
    have t2 := kronSum_fromBlocks_right (shiftMat c X) matA8
      (Matrix.fromBlocks (repMat 4 (shiftMat 2 matV3)) 0 0 (repMat 4 (shiftMat 4 matM1)))
    have t3 := ZModSim.map_fromBlocks (ZModSim.refl (kronSum (shiftMat c X) matA8))
      (kronSum_fromBlocks_right (shiftMat c X) (repMat 4 (shiftMat 2 matV3)) (repMat 4 (shiftMat 4 matM1)))
    have tA : kronSum (shiftMat c X) matA8 = shiftMat c (kronSum X matA8) :=
      kronSum_shift_left c X matA8
    have tV : ZModSim (kronSum (shiftMat c X) (repMat 4 (shiftMat 2 matV3)))
        (repMat 4 (shiftMat (c + 2) (kronSum X matV3))) := by
      have u := kronSum_repMat_right 4 (shiftMat c X) (shiftMat 2 matV3)
      have hR : kronSum (shiftMat c X) (shiftMat 2 matV3) = shiftMat (c + 2) (kronSum X matV3) := by
        rw [kronSum_shift_left, kronSum_shift_right, shiftMat_shiftMat]
      rw [hR] at u
      exact u
    have tM : ZModSim (kronSum (shiftMat c X) (repMat 4 (shiftMat 4 matM1)))
        (repMat 4 (shiftMat (c + 4) (kronSum X matM1))) := by
      have u := kronSum_repMat_right 4 (shiftMat c X) (shiftMat 4 matM1)
      have hR : kronSum (shiftMat c X) (shiftMat 4 matM1) = shiftMat (c + 4) (kronSum X matM1) := by
        rw [kronSum_shift_left, kronSum_shift_right, shiftMat_shiftMat]
      rw [hR] at u
      exact u
    exact t1.trans (t2.trans (t3.trans
      (ZModSim.map_fromBlocks (ZModSim.of_eq tA) (ZModSim.map_fromBlocks tV tM))))
  have hpf := ZModSim.map_polyF hs1
  rw [polyF_fromBlocks, polyF_fromBlocks, polyF_repMat, polyF_repMat] at hpf
  rw [kerCard_zmodSim_cast hpf hr, kerCard_fromBlocks_cast _ _ hr, kerCard_fromBlocks_cast _ _ hr,
    kerCard_repMat_cast 4 _ hr, kerCard_repMat_cast 4 _ hr, mul_assoc]

lemma kerCard_laplacian_succ_eq_polyF_upperLap (n r : ℕ) (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((laplacian (n + 1)).map (Int.castRingHom (ZMod (2 ^ r)))) =
      kerCard ((polyF (upperLap32 n)).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  let g32 := Int.castRingHom M32
  let f := ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r))
  have hcomp : ∀ (α : Type) (M : Matrix α α ℤ),
      (M.map g32).map f = M.map (Int.castRingHom (ZMod (2 ^ r))) := by
    intro α M; ext i j
    simp [Matrix.map_apply, g32, f]
  have hEq1 : ZModEquiv ((laplacian (n + 1)).map g32) ((compressed n).map g32) := by
    have hU1 := splitU_mul_inv n
    have hU2 : splitUInv n * splitU n = 1 := mat_mul_comm_one hU1
    have hV1 := splitV_mul_inv n
    have hV2 : splitVInv n * splitV n = 1 := mat_mul_comm_one hV1
    refine ⟨splitEquiv n, (splitU n).map g32, (splitUInv n).map g32,
      (splitV n).map g32, (splitVInv n).map g32, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Matrix.map_mul, hU1, Matrix.map_one g32 (map_zero g32) (map_one g32)]
    · rw [← Matrix.map_mul, hU2, Matrix.map_one g32 (map_zero g32) (map_one g32)]
    · rw [← Matrix.map_mul, hV1, Matrix.map_one g32 (map_zero g32) (map_one g32)]
    · rw [← Matrix.map_mul, hV2, Matrix.map_one g32 (map_zero g32) (map_one g32)]
    · have hsub : (Matrix.of fun i j => ((laplacian (n + 1)).map g32) ((splitEquiv n).symm i) ((splitEquiv n).symm j)) =
          (splitLaplacian n).map g32 := by
        ext i j
        simp only [Matrix.of_apply, Matrix.map_apply, laplacian_eq_splitLaplacian n,
          Equiv.apply_symm_apply]
      rw [hsub, ← Matrix.map_mul, ← Matrix.map_mul, splitU_mul_splitLaplacian_mul_splitV n]
  have hcomp_n : (compressed n).map g32 =
      Matrix.fromBlocks (1 : Matrix (Vertex n) (Vertex n) M32) 0 0
        (polyF ((laplacian n).map g32)) := by
    ext i j
    cases i with
    | inl u =>
      cases j with
      | inl v =>
        simp only [compressed, Matrix.map_apply, fromBlocks_apply₁₁, Matrix.one_apply]
        by_cases h : u = v <;> simp [h]
      | inr v => simp [compressed]
    | inr u =>
      cases j with
      | inl v => simp [compressed]
      | inr v =>
        simp only [compressed, Matrix.map_apply, fromBlocks_apply₂₂, polyF]
        have hm : (laplacian n * (laplacian n + 2 • (1 : Matrix (Vertex n) (Vertex n) ℤ))).map g32 =
            (laplacian n).map g32 * ((laplacian n).map g32 + (2 : M32) • 1) := by
          rw [Matrix.map_mul, Matrix.map_add g32 (map_add g32)]
          congr 2
          ext a b
          simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, g32]
          by_cases hab : a = b <;> simp [hab]
        exact congrArg (fun M : Matrix (Vertex n) (Vertex n) M32 => M u v) hm
  have hsim_n : ZModSim ((laplacian n).map g32) (upperLap32 n) := by
    have hQ1 := basisQ_mul_inv n
    have hQ2 : basisQInv n * basisQ n = 1 := mat_mul_comm_one hQ1
    refine ⟨Equiv.refl (Vertex n), (basisQ n).map g32, (basisQInv n).map g32, ?_, ?_, ?_⟩
    · rw [← Matrix.map_mul, hQ1, Matrix.map_one g32 (map_zero g32) (map_one g32)]
    · rw [← Matrix.map_mul, hQ2, Matrix.map_one g32 (map_zero g32) (map_one g32)]
    · have hre : (Matrix.of fun i j => ((laplacian n).map g32) ((Equiv.refl _).symm i) ((Equiv.refl _).symm j)) =
          (laplacian n).map g32 := by ext i j; rfl
      rw [hre, upperLap32, ← Matrix.map_mul, ← Matrix.map_mul, basisQ_mul_laplacian n]
  have h1 := kerCard_eq_of_zmodEquiv (zmodEquiv_cast (Nat.pow_dvd_pow 2 hr) hEq1)
  rw [hcomp (Vertex (n + 1)) (laplacian (n + 1)), hcomp_n, kerCard_fromBlocks_cast _ _ hr] at h1
  have h1_one : (1 : Matrix (Vertex n) (Vertex n) M32).map f = 1 :=
    Matrix.map_one f (map_zero f) (map_one f)
  rw [h1_one, kerCard_one, one_mul] at h1
  rw [h1]
  exact kerCard_zmodSim_cast (ZModSim.map_polyF hsim_n) hr

theorem laplacian13_kerCard_prod (r : ℕ) (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((laplacian 13).map (Int.castRingHom (ZMod (2 ^ r)))) =
      kerCard ((sparseToMat 64 sp_b_V7_A8_0).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 1 *
      kerCard ((sparseToMat 64 sp_b_A8_A8_2).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 6 *
      kerCard ((sparseToMat 32 sp_b_V7_V3_2).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 4 *
      kerCard ((sparseToMat 32 sp_b_A8_V3_4).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 38 *
      kerCard ((sparseToMat 16 sp_b_V7_M1_4).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 4 *
      kerCard ((sparseToMat 16 sp_b_A8_M1_6).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 32 *
      kerCard ((sparseToMat 16 sp_b_V3_V3_6).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 56 *
      kerCard ((sparseToMat 8 sp_b_V3_M1_8).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 88 *
      kerCard ((sparseToMat 4 sp_b_M1_M1_10).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) ^ 32 := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  rw [kerCard_laplacian_succ_eq_polyF_upperLap 12 r hr]
  have h12 : ZModSim (upperLap32 12)
      (Matrix.fromBlocks (kronSum (shiftMat 0 matV7) (upperLap32 5)) 0 0
        (Matrix.fromBlocks
          (repMat 6 (kronSum (shiftMat 2 matA8) (upperLap32 5))) 0 0
          (Matrix.fromBlocks
            (repMat 14 (kronSum (shiftMat 4 matV3) (upperLap32 5))) 0 0
            (repMat 8 (kronSum (shiftMat 6 matM1) (upperLap32 5)))))) := by
    have s0 : ZModSim (upperLap32 12) (kronSum (upperLap32 7) (upperLap32 5)) :=
      upperLap_add_sim 7 5 (by omega)
    have s1 := ZModSim.map_kronSum sim_upperLap7 (ZModSim.refl (upperLap32 5))
    have s2 := kronSum_fromBlocks_left matV7
      (Matrix.fromBlocks (repMat 6 (shiftMat 2 matA8)) 0 0
        (Matrix.fromBlocks (repMat 14 (shiftMat 4 matV3)) 0 0 (repMat 8 (shiftMat 6 matM1))))
      (upperLap32 5)
    have s3 := ZModSim.map_fromBlocks
      (ZModSim.of_eq (by rw [shiftMat_zero] : kronSum matV7 (upperLap32 5) = kronSum (shiftMat 0 matV7) (upperLap32 5)))
      (kronSum_fromBlocks_left (repMat 6 (shiftMat 2 matA8))
        (Matrix.fromBlocks (repMat 14 (shiftMat 4 matV3)) 0 0 (repMat 8 (shiftMat 6 matM1)))
        (upperLap32 5))
    have s4 := ZModSim.map_fromBlocks (ZModSim.refl (kronSum (shiftMat 0 matV7) (upperLap32 5)))
      (ZModSim.map_fromBlocks (kronSum_repMat_left 6 (shiftMat 2 matA8) (upperLap32 5))
        ((kronSum_fromBlocks_left (repMat 14 (shiftMat 4 matV3)) (repMat 8 (shiftMat 6 matM1)) (upperLap32 5)).trans
          (ZModSim.map_fromBlocks
            (kronSum_repMat_left 14 (shiftMat 4 matV3) (upperLap32 5))
            (kronSum_repMat_left 8 (shiftMat 6 matM1) (upperLap32 5)))))
    exact s0.trans (s1.trans (s2.trans (s3.trans s4)))
  have hpf := ZModSim.map_polyF h12
  rw [polyF_fromBlocks, polyF_fromBlocks, polyF_fromBlocks, polyF_repMat, polyF_repMat, polyF_repMat] at hpf
  rw [kerCard_zmodSim_cast hpf hr,
    kerCard_fromBlocks_cast _ _ hr, kerCard_fromBlocks_cast _ _ hr, kerCard_fromBlocks_cast _ _ hr,
    kerCard_repMat_cast 6 _ hr, kerCard_repMat_cast 14 _ hr, kerCard_repMat_cast 8 _ hr,
    kerCard_polyF_kronSum_M5 matV7 0 r hr,
    kerCard_polyF_kronSum_M5 matA8 2 r hr,
    kerCard_polyF_kronSum_M5 matV3 4 r hr,
    kerCard_polyF_kronSum_M5 matM1 6 r hr]
  have hswap1 : kerCard ((polyF (shiftMat 4 (kronSum matV3 matA8))).map
      (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      kerCard ((polyF (shiftMat 4 (kronSum matA8 matV3))).map
      (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) :=
    kerCard_zmodSim_cast (ZModSim.map_polyF (ZModSim.map_shift 4 (kronSum_comm matV3 matA8))) hr
  have hswap2 : kerCard ((polyF (shiftMat 6 (kronSum matM1 matA8))).map
      (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      kerCard ((polyF (shiftMat 6 (kronSum matA8 matM1))).map
      (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) :=
    kerCard_zmodSim_cast (ZModSim.map_polyF (ZModSim.map_shift 6 (kronSum_comm matM1 matA8))) hr
  have hswap3 : kerCard ((polyF (shiftMat 8 (kronSum matM1 matV3))).map
      (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      kerCard ((polyF (shiftMat 8 (kronSum matV3 matM1))).map
      (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) :=
    kerCard_zmodSim_cast (ZModSim.map_polyF (ZModSim.map_shift 8 (kronSum_comm matM1 matV3))) hr
  simp only [Nat.zero_add, Nat.reduceAdd, shiftMat_zero]
  rw [hswap1, hswap2, hswap3]
  simp only [matM1, matV3, matA8, matV7]
  rw [kerCard_polyF_kronSum_zero valid_spV7 valid_spA8 (by rfl) r hr,
    kerCard_polyF_shift_kronSum valid_spA8 valid_spA8 (by rfl) 2 r hr,
    kerCard_polyF_shift_kronSum valid_spV7 valid_spV3 (by rfl) 2 r hr,
    kerCard_polyF_shift_kronSum valid_spA8 valid_spV3 (by rfl) 4 r hr,
    kerCard_polyF_shift_kronSum valid_spV7 valid_spM1 (by rfl) 4 r hr,
    kerCard_polyF_shift_kronSum valid_spA8 valid_spM1 (by rfl) 6 r hr,
    kerCard_polyF_shift_kronSum valid_spV3 valid_spV3 (by rfl) 6 r hr,
    kerCard_polyF_shift_kronSum valid_spV3 valid_spM1 (by rfl) 8 r hr,
    kerCard_polyF_shift_kronSum valid_spM1 valid_spM1 (by rfl) 10 r hr]
  simp only [sp_b_V7_A8_0, sp_b_A8_A8_2, sp_b_V7_V3_2, sp_b_A8_V3_4, sp_b_V7_M1_4, sp_b_A8_M1_6,
    sp_b_V3_V3_6, sp_b_V3_M1_8, sp_b_M1_M1_10, Nat.reduceMul]
  ring


/-! ## Module BlockSNF -/




/-! ### Verified pure-kernel sparse SNF replay on all 9 blocks of `f(M_12)` -/

def checkBlock (n : ℕ) (S : SparseMat) (steps : List (ℕ × ℕ × ℕ × ℕ)) (zrem : ℕ) : Bool :=
  initRowsOk n S &&
  match runSteps n S steps with
  | none => false
  | some Sfin => allEmpty Sfin && (Sfin.length == zrem)

def blkExp (steps : List (ℕ × ℕ × ℕ × ℕ)) (zrem r : ℕ) : ℕ :=
  (steps.map fun p => min r p.2.2.1).sum + zrem * r

lemma kerCard_of_checkBlock {n : ℕ} {S : SparseMat} {steps : List (ℕ × ℕ × ℕ × ℕ)} {zrem : ℕ}
    (h : checkBlock n S steps zrem = true) (r : ℕ) (hr : r ≤ 15) :
    letI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
    kerCard ((sparseToMat n S).map (ZMod.castHom (Nat.pow_dvd_pow 2 hr) (ZMod (2 ^ r)))) =
      2 ^ blkExp steps zrem r := by
  simp only [checkBlock, Bool.and_eq_true] at h
  cases hrun : runSteps n S steps with
  | none => rw [hrun] at h; simp at h
  | some Sfin =>
    rw [hrun] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hk := sparseToMat_kerCard_of_runSteps h.1 hrun h.2.1 r hr
    unfold blkExp
    rwa [h.2.2] at hk

lemma chk_b_V7_A8_0 : checkBlock 64 sp_b_V7_A8_0 piv_b_V7_A8_0 1 = true := by rfl
lemma chk_b_A8_A8_2 : checkBlock 64 sp_b_A8_A8_2 piv_b_A8_A8_2 0 = true := by rfl
lemma chk_b_V7_V3_2 : checkBlock 32 sp_b_V7_V3_2 piv_b_V7_V3_2 0 = true := by rfl
lemma chk_b_A8_V3_4 : checkBlock 32 sp_b_A8_V3_4 piv_b_A8_V3_4 0 = true := by rfl
lemma chk_b_V7_M1_4 : checkBlock 16 sp_b_V7_M1_4 piv_b_V7_M1_4 0 = true := by rfl
lemma chk_b_A8_M1_6 : checkBlock 16 sp_b_A8_M1_6 piv_b_A8_M1_6 0 = true := by rfl
lemma chk_b_V3_V3_6 : checkBlock 16 sp_b_V3_V3_6 piv_b_V3_V3_6 0 = true := by rfl
lemma chk_b_V3_M1_8 : checkBlock 8 sp_b_V3_M1_8 piv_b_V3_M1_8 0 = true := by rfl
lemma chk_b_M1_M1_10 : checkBlock 4 sp_b_M1_M1_10 piv_b_M1_M1_10 0 = true := by rfl

def totKerExp13 (r : ℕ) : ℕ :=
  1 * blkExp piv_b_V7_A8_0 1 r +
  6 * blkExp piv_b_A8_A8_2 0 r +
  4 * blkExp piv_b_V7_V3_2 0 r +
  38 * blkExp piv_b_A8_V3_4 0 r +
  4 * blkExp piv_b_V7_M1_4 0 r +
  32 * blkExp piv_b_A8_M1_6 0 r +
  56 * blkExp piv_b_V3_V3_6 0 r +
  88 * blkExp piv_b_V3_M1_8 0 r +
  32 * blkExp piv_b_M1_M1_10 0 r

lemma kerExp_laplacian13_eq {d : Fin (2 ^ 13) → ℤ} (hS : SmithDiagonal (laplacian 13) d)
    (r : ℕ) (hr : r ≤ 15) :
    kerExp d 2 r = totKerExp13 r := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  have hL : kerCard ((laplacian 13).map (Int.castRingHom (ZMod (2 ^ r)))) = 2 ^ kerExp d 2 r := by
    rw [kerCard_eq_of_zmodEquiv (zmodEquiv_of_smithDiagonal hS (2 ^ r)),
      kerCard_diagonal_zmod_pow Nat.prime_two]
    rfl
  have hR : kerCard ((laplacian 13).map (Int.castRingHom (ZMod (2 ^ r)))) = 2 ^ totKerExp13 r := by
    rw [laplacian13_kerCard_prod r hr,
      kerCard_of_checkBlock chk_b_V7_A8_0 r hr,
      kerCard_of_checkBlock chk_b_A8_A8_2 r hr,
      kerCard_of_checkBlock chk_b_V7_V3_2 r hr,
      kerCard_of_checkBlock chk_b_A8_V3_4 r hr,
      kerCard_of_checkBlock chk_b_V7_M1_4 r hr,
      kerCard_of_checkBlock chk_b_A8_M1_6 r hr,
      kerCard_of_checkBlock chk_b_V3_V3_6 r hr,
      kerCard_of_checkBlock chk_b_V3_M1_8 r hr,
      kerCard_of_checkBlock chk_b_M1_M1_10 r hr]
    simp only [← pow_mul, ← pow_add, totKerExp13]
    congr 1
    ring
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (hL.symm.trans hR)

lemma totKerExp13_zero_step :
    2 ^ 13 = (totKerExp13 1 - totKerExp13 0) + twoMultiplicities13.getD 0 0 := by rfl

lemma totKerExp13_succ_step (k : ℕ) (hk : k < 14) :
    (totKerExp13 (k + 1) - totKerExp13 k) =
      (totKerExp13 (k + 2) - totKerExp13 (k + 1)) + twoMultiplicities13.getD (k + 1) 0 := by
  interval_cases k <;> rfl

lemma totKerExp13_tail : totKerExp13 15 - totKerExp13 14 = 1 := by rfl

theorem clause4 :
    ∃ d : Fin (2 ^ 13) → ℤ, SmithDiagonal (laplacian 13) d ∧
      (univ.filter fun i => d i = 0).card = 1 ∧
      (∀ k : ℕ, multiplicity d 2 k = twoMultiplicities13.getD k 0) ∧
      ∀ p k : ℕ, p.Prime → p ≠ 2 → multiplicity d p k = oddMultiplicity 13 p k := by
  rcases clause3 13 with ⟨d, hS, h0, hodd⟩
  refine ⟨d, hS, h0, ?_, hodd⟩
  intro k
  cases k with
  | zero =>
    have hm := multiplicity_zero_from_kerExp Nat.prime_two d
    rw [kerExp_laplacian13_eq hS 1 (by omega), kerExp_laplacian13_eq hS 0 (by omega)] at hm
    have hz := totKerExp13_zero_step
    omega
  | succ k =>
    by_cases hk : k < 14
    · have hm := multiplicity_from_kerExp Nat.prime_two d k
      rw [kerExp_laplacian13_eq hS (k + 1) (by omega),
        kerExp_laplacian13_eq hS k (by omega),
        kerExp_laplacian13_eq hS (k + 2) (by omega)] at hm
      have hs := totKerExp13_succ_step k hk
      omega
    · have hgt : 14 < k + 1 := by omega
      have htail : kerExp d 2 15 - kerExp d 2 14 = (univ.filter fun i : Fin (2 ^ 13) => d i = 0).card := by
        rw [kerExp_laplacian13_eq hS 15 (by omega), kerExp_laplacian13_eq hS 14 (by omega), h0,
          totKerExp13_tail]
      have hm0 := multiplicity_eq_zero_of_tail Nat.prime_two d 14 htail hgt
      have hdef : twoMultiplicities13.getD (k + 1) 0 = 0 := by
        have hlen : twoMultiplicities13.length ≤ k + 1 := by
          have : twoMultiplicities13.length = 15 := rfl
          omega
        simp [List.getD, List.getElem?_eq_none hlen]
      rw [hm0, hdef]


end MO444177

theorem OMA.solution : type_of% @OMA.S_mo_444177.main :=
  ⟨MO444177.clause1, MO444177.clause2, MO444177.clause3, MO444177.clause4⟩
