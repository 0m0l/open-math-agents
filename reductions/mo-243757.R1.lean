import OMAStatements.S_mo_243757
import Mathlib

open Finset Filter OMA.S_mo_243757
open scoped ENNReal Asymptotics
namespace OMA.R_mo_243757_R1

/-- The binomial weights give the geometric holding time for draws confined
to a specified proper subset of the sampling ball. -/
private theorem weights {α : Type*} (D : Finset α) {b : ℕ} (hb : D.card < b) :
    (∑ E ∈ D.powerset, (((b-1).choose E.card : ℕ) : ℝ)⁻¹) = (1 - (D.card:ℝ)/b)⁻¹ := by
  classical
  cases b with
  | zero => omega
  | succ m =>
    let a := D.card
    have ham : a ≤ m := Nat.le_of_lt_succ hb
    have hpos : (0:ℝ) < m.choose a := by exact_mod_cast Nat.choose_pos ham
    have hockey : ∑ j ∈ range (a+1), (m-j).choose (m-a) = (m+1).choose a := by
      calc
        _ = ∑ l ∈ Icc (m-a) m, l.choose (m-a) := by
          apply sum_bij (fun j _ => m-j)
          · intro j hj
            simp only [mem_range] at hj
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro i hi j hj h
            simp only [mem_range] at hi hj
            omega
          · intro j hj
            obtain ⟨hl,hu⟩ := mem_Icc.mp hj
            exact ⟨m-j, mem_range.mpr (by omega), by omega⟩
          · intro j _
            rfl
        _ = _ := (Nat.sum_Icc_choose m (m-a)).trans (Nat.choose_symm_of_eq_add (by omega))
    simp only [Nat.add_one_sub_one]
    rw [Finset.sum_powerset_apply_card (fun j => (m.choose j : ℝ)⁻¹)]
    simp only [nsmul_eq_mul]
    change (∑ j ∈ range (a+1), (a.choose j : ℝ) * (m.choose j : ℝ)⁻¹) = _
    calc
      _ = (∑ j ∈ range (a+1), ((m-j).choose (m-a) : ℝ)) / (m.choose a : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        have hja : j ≤ a := Nat.le_of_lt_succ (mem_range.mp hj)
        have hjpos : (0:ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos (hja.trans ham)
        have heq := Nat.choose_mul (n := m) hja
        rw [Nat.choose_symm_of_eq_add (show m-j = (a-j)+(m-a) by omega)] at heq
        field_simp
        exact_mod_cast (by simpa [mul_comm] using heq)
      _ = _ := by
        rw [← Nat.cast_sum, hockey]
        have h := Nat.choose_mul_succ_eq m a
        have hc : (m.choose a : ℝ) * ((m:ℝ)+1) =
            ((m+1).choose a : ℝ) * ((m:ℝ)+1-a) := by
          simpa only [Nat.cast_mul, Nat.cast_sub (show a ≤ m+1 by omega),
            Nat.cast_add, Nat.cast_one] using congrArg (fun v : ℕ => (v:ℝ)) h
        have hma : (a:ℝ) ≤ m := by exact_mod_cast ham
        push_cast
        change _ = (1-(a:ℝ)/(m+1 : ℝ))⁻¹
        have hm : (m:ℝ)+1 ≠ 0 := by positivity
        have ha : (m:ℝ)+1-a ≠ 0 := by linarith
        rw [one_sub_div hm, inv_div, div_eq_div_iff hpos.ne' ha]
        linarith

/-- In every proper subcollection D of a finite alphabet, the total
expected occupation of the exact range D equals the reciprocal binomial
weight. Grouping by range first gives the geometric series for staying in D. -/
private theorem occupation {α : Type*} [DecidableEq α] (B : Finset α)
    (im : ∀ t : ℕ, (Fin t → B) → Finset α)
    (him : ∀ t (f : Fin t → B), im t f = univ.image (fun j => (f j).val))
    (cnt : Finset α → ℕ → ℕ)
    (hcnt : ∀ D t, cnt D t = (univ.filter fun f : Fin t → B => im t f = D).card)
    {D : Finset α} (hDB : D ⊆ B) (hlt : D.card < B.card) :
    HasSum (fun t => (cnt D t : ℝ) / (B.card : ℝ)^t)
      (((B.card-1).choose D.card : ℕ) : ℝ)⁻¹ := by
  classical
  have imageCount (D : Finset α) (hD : D ⊆ B) (t : ℕ) :
      ∑ E ∈ D.powerset, cnt E t = D.card^t := by
    let good := univ.filter (fun f : Fin t → B => im t f ⊆ D)
    have hg (f : Fin t → B) : f ∈ good ↔ ∀ i, (f i).val ∈ D := by
      simp [good, him, Finset.image_subset_iff]
    have card : good.card = D.card^t := by
      let e : ↥good ≃ (Fin t → D) :=
        { toFun := fun f i => ⟨(f.val i).val,(hg f.val).mp f.property i⟩
          invFun := fun g => ⟨fun i => ⟨(g i).val,hD (g i).property⟩,
            (hg _).mpr fun i => (g i).property⟩
          left_inv := by intro f; rfl
          right_inv := by intro g; rfl }
      simpa using Fintype.card_congr e
    rw [← card, Finset.card_eq_sum_card_fiberwise (f := im t) (t := D.powerset)
      (fun f hf => mem_powerset.mpr (mem_filter.mp hf).2)]
    apply sum_congr rfl
    intro E hE
    rw [hcnt]
    apply congrArg Finset.card
    ext f
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ mem_powerset.mp hE,h⟩, And.right⟩
  have summ (D : Finset α) (hD : D ⊆ B) (hd : D.card < B.card) :
      Summable (fun t => (cnt D t : ℝ) / (B.card : ℝ)^t) := by
    have hb : (0:ℝ) < B.card := by exact_mod_cast (Nat.zero_le D.card).trans_lt hd
    have hd' : (D.card:ℝ) / B.card < 1 := (div_lt_one hb).mpr (by exact_mod_cast hd)
    apply Summable.of_nonneg_of_le (fun t => by positivity) _ (summable_geometric_of_lt_one (by positivity) hd')
    intro t
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Finset.single_le_sum (fun E _ => Nat.zero_le (cnt E t))
      (show D ∈ D.powerset from mem_powerset.mpr Subset.rfl)).trans_eq (imageCount D hD t)
  have total (D : Finset α) (hD : D ⊆ B) (hd : D.card < B.card) :
      (∑ E ∈ D.powerset, ∑' t, (cnt E t : ℝ)/(B.card:ℝ)^t) = (1-(D.card:ℝ)/B.card)⁻¹ := by
    have hb : (0:ℝ) < B.card := by exact_mod_cast (Nat.zero_le D.card).trans_lt hd
    rw [← Summable.tsum_finsetSum (fun E hE => summ E ((mem_powerset.mp hE).trans hD)
      ((card_le_card (mem_powerset.mp hE)).trans_lt hd))]
    simp only [← Finset.sum_div, ← Nat.cast_sum, imageCount D hD, Nat.cast_pow, ← div_pow]
    exact tsum_geometric_of_lt_one (by positivity) ((div_lt_one hb).mpr (by exact_mod_cast hd))
  apply (summ D hDB hlt).hasSum_iff.mpr
  revert hDB hlt
  refine Finset.strongInductionOn D ?_
  intro D ih hDB hlt
  have hmem : D ∈ D.powerset := mem_powerset.mpr Subset.rfl
  have h := (total D hDB hlt).trans (weights D hlt).symm
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ (fun E : Finset α =>
    (((B.card-1).choose E.card : ℕ) : ℝ)⁻¹) hmem] at h
  have other : (∑ E ∈ D.powerset.erase D, ∑' t, (cnt E t : ℝ)/(B.card:ℝ)^t) =
      ∑ E ∈ D.powerset.erase D, (((B.card-1).choose E.card : ℕ) : ℝ)⁻¹ := by
    apply sum_congr rfl
    intro E hE
    obtain ⟨hne,hs⟩ := mem_erase.mp hE
    have sub := mem_powerset.mp hs
    exact ih E (ssubset_of_subset_of_ne sub hne) (sub.trans hDB) ((card_le_card sub).trans_lt hlt)
  linarith

/-- Sum the exact-range occupation times over all ranges missing the target
from their span, as in the finite recovery-set formula of Gruica et al. -/
private theorem finite_formula (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    mean n k = ENNReal.ofReal (subsetSum n k) := by
  classical
  let B := ball n k
  let im (t : ℕ) (f : Fin t → B) := univ.image (fun j => (f j).val)
  let cnt (D : Finset (Vec n)) (t : ℕ) :=
    (univ.filter fun f : Fin t → B => im t f = D).card
  let bad := B.powerset.filter fun (D : Finset (Vec n)) => target n ∉ Submodule.span (ZMod 2) (D : Set _)
  have ht : target n ∈ B := by
    let i : Fin n := ⟨0,hn⟩
    have hsub : (univ.filter fun j : Fin n => target n j ≠ 0) ⊆ {i} := by
      intro j hj
      apply mem_singleton.mpr
      apply Fin.ext
      by_contra h
      exact (mem_filter.mp hj).2 (if_neg h)
    exact mem_filter.mpr ⟨mem_univ _, (card_le_card hsub).trans (by rw [card_singleton]; omega)⟩
  have hb : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨_,ht⟩
  have occ (D : Finset (Vec n)) (hd : D ∈ bad) : HasSum (fun t => (cnt D t:ℝ)/(B.card:ℝ)^t)
      (((B.card-1).choose D.card : ℕ) : ℝ)⁻¹ := by
    obtain ⟨hs,hfail⟩ := mem_filter.mp hd
    have sub := mem_powerset.mp hs
    have ne : D ≠ B := by
      rintro rfl
      exact hfail (Submodule.subset_span ht)
    exact occupation B im (fun _ _ => rfl) cnt (fun _ _ => rfl) sub
      (card_lt_card (ssubset_of_subset_of_ne sub ne))
  have bad_iff (t) (f : Fin t → B) : im t f ∈ bad ↔
      target n ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j).val) := by
    have sub : im t f ⊆ B := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (f j).property
    have coeim : (im t f : Set (Vec n)) = Set.range (fun j => (f j).val) := by
      ext x
      simp [im]
    simp only [bad,mem_filter,mem_powerset,sub,true_and,coeim]
  have term (t : ℕ) : failure n k t =
      ENNReal.ofReal (∑ D ∈ bad, (cnt D t:ℝ)/(B.card:ℝ)^t) := by
    let failed := univ.filter fun f : Fin t → B =>
      target n ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j).val)
    have hc : failed.card = ∑ D ∈ bad, cnt D t := by
      rw [Finset.card_eq_sum_card_fiberwise (f := im t) (t := bad)
        (fun f hf => (bad_iff t f).mpr (mem_filter.mp hf).2)]
      apply sum_congr rfl
      intro D hd
      apply congrArg Finset.card
      ext f
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right, fun h => ⟨(bad_iff t f).mp (h ▸ hd),h⟩⟩
    change (failed.card:ℝ≥0∞)/(B.card:ℝ≥0∞)^t = _
    rw [← Finset.sum_div, ← Nat.cast_sum, ← hc, ENNReal.ofReal_div_of_pos (pow_pos hb _),
      ENNReal.ofReal_pow hb.le]
    simp
  have total : HasSum (fun t => ∑ D ∈ bad, (cnt D t:ℝ)/(B.card:ℝ)^t) (subsetSum n k) :=
    hasSum_sum (fun D hd => occ D hd)
  unfold mean
  simp_rw [term]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => Finset.sum_nonneg (fun D _ => by positivity))
    total.summable, total.tsum_eq]

def H1 : Prop :=
  ∀ k : ℕ → ℕ, (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
    (fun n => (mean n (k n)).toReal) =Θ[atTop] (fun n : ℕ => (n : ℝ))

def H2 : Prop :=
  ∃ k : ℕ → ℕ, (∀ n : ℕ, 0 < n → 1 ≤ k n ∧ k n ≤ n ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n → mean n (k n) ≤ mean n j) ∧
    (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_243757.main := by
  intro rate opt
  obtain ⟨k,hmin,hlog⟩ := opt
  exact ⟨finite_formula,rate,k,hmin,hlog,rate k hlog⟩

end OMA.R_mo_243757_R1
