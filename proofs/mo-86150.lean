import OMAStatements.S_mo_86150
import Mathlib

open OMA.S_mo_86150

private lemma chainForm_eq (r : ℕ) (hr : 1 ≤ r) (c : Fin r → ℝ) :
    chainForm r c =
      -(c ⟨0, by omega⟩) ^ 2 -
        ∑ i : Fin r, if h : i.val + 1 < r then (c i - c ⟨i.val + 1, h⟩) ^ 2 else 0 := by
  unfold chainForm
  have hexp :
      ∑ i : Fin r, (if h : i.val + 1 < r then (c i - c ⟨i.val + 1, h⟩) ^ 2 else 0) =
      (∑ i : Fin r, if i.val + 1 < r then (c i) ^ 2 else 0)
      - 2 * (∑ i : Fin r, if h : i.val + 1 < r then c i * c ⟨i.val + 1, h⟩ else 0)
      + (∑ i : Fin r, if h : i.val + 1 < r then (c ⟨i.val + 1, h⟩) ^ 2 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val + 1 < r
    · simp only [dif_pos h, if_pos h]; ring
    · simp only [dif_neg h, if_neg h]; ring
  have hshift :
      (c ⟨0, by omega⟩) ^ 2 +
        (∑ i : Fin r, if h : i.val + 1 < r then (c ⟨i.val + 1, h⟩) ^ 2 else 0) =
      ∑ i : Fin r, (c i) ^ 2 := by
    have hsplit : ∑ i : Fin r, (c i) ^ 2 =
        (c ⟨0, by omega⟩) ^ 2 +
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r), (c i) ^ 2 := by
      exact (Finset.add_sum_erase Finset.univ (fun i : Fin r => (c i) ^ 2) (Finset.mem_univ _)).symm
    rw [hsplit]; congr 1
    have hfilt :
        ∑ i : Fin r, (if h : i.val + 1 < r then (c ⟨i.val + 1, h⟩) ^ 2 else 0) =
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r), (c i) ^ 2 := by
      rw [← Finset.sum_filter_of_ne (p := fun i : Fin r => i.val + 1 < r)]
      · let φ : Fin r → Fin r := fun i => if h : i.val + 1 < r then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
        refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
        · intro i hi
          have hlt : i.val + 1 < r := (Finset.mem_filter.mp hi).2
          change φ i ∈ Finset.univ.erase ⟨0, by omega⟩
          simp only [φ, dif_pos hlt, Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have hv := congrArg Fin.val h; change i.val + 1 = 0 at hv; omega
        · intro a ha b hb hab
          have ha' : a.val + 1 < r := (Finset.mem_filter.mp ha).2
          have hb' : b.val + 1 < r := (Finset.mem_filter.mp hb).2
          have hφa : φ a = ⟨a.val + 1, ha'⟩ := dif_pos ha'
          have hφb : φ b = ⟨b.val + 1, hb'⟩ := dif_pos hb'
          rw [hφa, hφb] at hab
          have hv : a.val + 1 = b.val + 1 := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro j hj
          have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hpos : 0 < j.val := by
            by_contra h0; exact hj0 (Fin.ext (by change j.val = 0; omega))
          refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
          · change (⟨j.val - 1, by omega⟩ : Fin r) ∈ Finset.univ.filter (fun i : Fin r => i.val + 1 < r)
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by change j.val - 1 + 1 < r; omega⟩
          · change φ ⟨j.val - 1, by omega⟩ = j
            have hlt : (⟨j.val - 1, by omega⟩ : Fin r).val + 1 < r := by change j.val - 1 + 1 < r; omega
            rw [show φ ⟨j.val - 1, by omega⟩ = ⟨j.val - 1 + 1, hlt⟩ from dif_pos hlt]
            exact Fin.ext (by change j.val - 1 + 1 = j.val; omega)
        · intro i hi
          have hlt : i.val + 1 < r := (Finset.mem_filter.mp hi).2
          rw [dif_pos hlt]
          change (c ⟨i.val + 1, hlt⟩) ^ 2 = (c (φ i)) ^ 2
          rw [show φ i = ⟨i.val + 1, hlt⟩ from dif_pos hlt]
      · intro i _ hne
        by_contra hnot; exact hne (dif_neg hnot)
    exact hfilt
  have hpart :
      (∑ i : Fin r, if i.val + 1 < r then (c i) ^ 2 else 0) +
        (∑ i : Fin r, if i.val + 1 = r then (c i) ^ 2 else 0) =
      ∑ i : Fin r, (c i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val + 1 < r
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_86150.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro NY NX _ _ _ _ fStar fPush hcomp
    have hsec : ∀ y : NY, fPush (fStar y) = y := fun y =>
      congrFun (congrArg DFunLike.coe hcomp) y
    have hinj : Function.Injective fStar := fun a b h => by
      rw [← hsec a, ← hsec b, h]
    have hsurj : Function.Surjective fPush := fun y => ⟨fStar y, hsec y⟩
    have hdisj : Disjoint (LinearMap.range fStar) (LinearMap.ker fPush) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨y, rfl⟩ hk
      have hy : y = 0 := by rw [← hsec y]; exact hk
      rw [hy, map_zero]
    have hcodisj : Codisjoint (LinearMap.range fStar) (LinearMap.ker fPush) := by
      rw [codisjoint_iff, eq_top_iff]
      intro D _
      have hdecomp : D = fStar (fPush D) + (D - fStar (fPush D)) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ⟨fPush D, rfl⟩ ?_
      change fPush (D - fStar (fPush D)) = 0
      rw [map_sub, hsec, sub_self]
    refine ⟨hinj, hsurj, ⟨hdisj, hcodisj⟩, fun D => ?_⟩
    refine ⟨(fPush D, ⟨D - fStar (fPush D), by
      change fPush (D - fStar (fPush D)) = 0; rw [map_sub, hsec, sub_self]⟩),
      add_sub_cancel _ _, ?_⟩
    rintro ⟨y, ⟨e, he⟩⟩ hsum
    have hy : y = fPush D := by
      have := congrArg fPush hsum
      rw [map_add, hsec, show fPush e = 0 from he, add_zero] at this
      exact this
    have he_eq : e = D - fStar (fPush D) := by
      rw [hy] at hsum; exact eq_sub_of_add_eq' hsum
    exact Prod.ext hy (Subtype.ext he_eq)
  · intro NY NX _ _ _ _ _ _ fStar fPush hcomp
    have hsec : ∀ y : NY, fPush (fStar y) = y := fun y =>
      congrFun (congrArg DFunLike.coe hcomp) y
    have hsurj : Function.Surjective fPush := fun y => ⟨fStar y, hsec y⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker fPush
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    omega
  · intro NX _ _ r E B hneg hzero
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hcne : c ≠ 0 := by
      intro h0; exact hne fun i => by simp [h0]
    have hlt := hneg c hcne
    rw [hzero c hc] at hlt
    exact lt_irrefl 0 hlt
  · intro r c hc
    have hex : ∃ i : Fin r, c i ≠ 0 := by
      by_contra h; push Not at h; exact hc (funext h)
    obtain ⟨i, hi⟩ := hex
    have hpos : 0 < ∑ j : Fin r, (c j) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i))
    linarith
  · intro c1 c2 h
    have hsq : -2 * c1 ^ 2 + 2 * c1 * c2 - c2 ^ 2 = -(c1 ^ 2 + (c1 - c2) ^ 2) := by ring
    rw [hsq]
    rcases h with h1 | h2
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (c1 - c2)]
    · by_cases h1 : c1 = 0
      · subst h1; linarith [sq_pos_of_ne_zero h2]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (c1 - c2)]
  · intro r hr c hc
    rw [chainForm_eq r hr c]
    have hsum_nn : 0 ≤ ∑ i : Fin r, (if h : i.val + 1 < r then (c i - c ⟨i.val + 1, h⟩) ^ 2 else 0) :=
      Finset.sum_nonneg fun i _ => by
        by_cases h : i.val + 1 < r
        · simp only [dif_pos h]; exact sq_nonneg _
        · simp only [dif_neg h]; exact le_rfl
    by_contra hge
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      by_contra hne
      linarith [sq_pos_of_ne_zero hne]
    have hsum0 : ∑ i : Fin r, (if h : i.val + 1 < r then (c i - c ⟨i.val + 1, h⟩) ^ 2 else 0) = 0 := by
      linarith [sq_nonneg (c ⟨0, by omega⟩)]
    have hdiff0 : ∀ i : Fin r, ∀ h : i.val + 1 < r, c i = c ⟨i.val + 1, h⟩ := by
      intro i h
      have hterm : (if h' : i.val + 1 < r then (c i - c ⟨i.val + 1, h'⟩) ^ 2 else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
          by_cases hj : j.val + 1 < r
          · simp only [dif_pos hj]; exact sq_nonneg _
          · simp only [dif_neg hj]; exact le_rfl)).mp hsum0 i (Finset.mem_univ i)
      simp only [dif_pos h] at hterm
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    have hall : ∀ k : ℕ, ∀ hk : k < r, c ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hc0
      | succ k ih =>
        intro hk
        rw [← hdiff0 ⟨k, by omega⟩ hk]
        exact ih (by omega)
    exact hc (funext fun i => hall i.val i.isLt)
  · intro GY GX _ _ fStar fPush r e hcomp
    have hsec : ∀ y : GY, fPush (fStar y) = y := fun y =>
      congrFun (congrArg DFunLike.coe hcomp) y
    exact ⟨{
      toFun := fun x => (fPush x, e.symm ⟨x - fStar (fPush x), by
        change fPush (x - fStar (fPush x)) = 0; rw [map_sub, hsec, sub_self]⟩)
      invFun := fun p => fStar p.1 + (e p.2).1
      left_inv := fun x => by
        dsimp only
        rw [e.apply_symm_apply]
        exact add_sub_cancel _ _
      right_inv := fun ⟨y, v⟩ => by
        dsimp only
        have hpush : fPush (fStar y + (e v).1) = y := by
          rw [map_add, hsec, show fPush (e v).1 = 0 from (e v).2, add_zero]
        apply Prod.ext hpush
        change e.symm ⟨fStar y + (e v).1 - fStar (fPush (fStar y + (e v).1)), _⟩ = v
        have hsub : fStar y + (e v).1 - fStar (fPush (fStar y + (e v).1)) = (e v).1 := by
          rw [hpush]; abel
        rw [show (⟨fStar y + (e v).1 - fStar (fPush (fStar y + (e v).1)), _⟩ : fPush.ker) = e v from
          Subtype.ext hsub, e.symm_apply_apply]
      map_add' := fun a b => by
        apply Prod.ext (map_add fPush a b)
        change e.symm ⟨a + b - fStar (fPush (a + b)), _⟩ =
          e.symm ⟨a - fStar (fPush a), _⟩ + e.symm ⟨b - fStar (fPush b), _⟩
        rw [← map_add e.symm]
        congr 1; apply Subtype.ext
        change a + b - fStar (fPush (a + b)) = (a - fStar (fPush a)) + (b - fStar (fPush b))
        rw [map_add, map_add]; abel }⟩
  · intro NY NX _ _ _ _ _ _ fStar fPush hcomp
    have hsec : ∀ y : NY, fPush (fStar y) = y := fun y =>
      congrFun (congrArg DFunLike.coe hcomp) y
    have hinj : Function.Injective fStar := fun a b h => by rw [← hsec a, ← hsec b, h]
    have hsurj : Function.Surjective fPush := fun y => ⟨fStar y, hsec y⟩
    constructor
    · constructor
      · intro hker
        refine ⟨hinj, fun D => ⟨fPush D, ?_⟩⟩
        have hmem : D - fStar (fPush D) ∈ LinearMap.ker fPush := by
          change fPush (D - fStar (fPush D)) = 0; rw [map_sub, hsec, sub_self]
        rw [hker, Submodule.mem_bot] at hmem
        exact (sub_eq_zero.mp hmem).symm
      · intro hbij
        rw [eq_bot_iff]
        intro D hD
        obtain ⟨y, rfl⟩ := hbij.2 D
        have hy : y = 0 := by rw [← hsec y]; exact hD
        rw [hy, map_zero, Submodule.mem_bot]
    · intro hlt
      have hrn := LinearMap.finrank_range_add_finrank_ker fPush
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
      intro hbot
      rw [hbot, finrank_bot, add_zero] at hrn
      omega
