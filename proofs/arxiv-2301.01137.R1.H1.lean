import OMAReductions.R_arxiv_2301_01137_R1
import Mathlib

-- Credit: @longvvy

namespace GerbnerH1

open Finset SimpleGraph OMA.S_arxiv_2301_01137
open scoped Classical

/-! ### Part 1: Elementary symmetric polynomial upper bound & Zykov's theorem -/

def esym {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ S.powersetCard s, ∏ i ∈ t, x i

lemma esym_nonneg {α : Type*} [DecidableEq α] (S : Finset α) {x : α → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i) (s : ℕ) : 0 ≤ esym S x s :=
  sum_nonneg fun _ ht => prod_nonneg fun i hi => hx i ((mem_powersetCard.mp ht).1 hi)

lemma esym_const {α : Type*} [DecidableEq α] (S : Finset α) (c : ℝ) (s : ℕ) :
    esym S (fun _ => c) s = (S.card.choose s : ℝ) * c ^ s := by
  unfold esym
  have h : ∀ t ∈ S.powersetCard s, (∏ _i ∈ t, c) = c ^ s := fun t ht => by
    rw [prod_const, (mem_powersetCard.mp ht).2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, nsmul_eq_mul]

/-- Decomposition of `esym S x s` with respect to two distinct elements `a, b ∈ S`. -/
lemma esym_split_pair {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (x : α → ℝ) (s : ℕ) (hs : 2 ≤ s) :
    esym S x s = esym (S \ {a, b}) x s
      + (x a + x b) * esym (S \ {a, b}) x (s - 1)
      + (x a * x b) * esym (S \ {a, b}) x (s - 2) := by
  let T := S \ {a, b}
  have haT : a ∉ T := by simp [T]
  have hbT : b ∉ T := by simp [T]
  let P := S.powersetCard s
  let P0 := P.filter (fun t => a ∉ t ∧ b ∉ t)
  let Pa := P.filter (fun t => a ∈ t ∧ b ∉ t)
  let Pb := P.filter (fun t => a ∉ t ∧ b ∈ t)
  let Pab := P.filter (fun t => a ∈ t ∧ b ∈ t)
  have hpart : P = P0 ∪ Pa ∪ Pb ∪ Pab := by
    ext t
    simp only [P0, Pa, Pb, Pab, mem_union, mem_filter]
    by_cases h1 : a ∈ t <;> by_cases h2 : b ∈ t <;> tauto
  have h0 : ∑ t ∈ P0, ∏ i ∈ t, x i = esym T x s := by
    unfold esym
    refine sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [P0, P, T, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨htS, htc⟩, hat, hbt⟩
      refine ⟨fun u hu => mem_sdiff.mpr ⟨htS hu, ?_⟩, htc⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hat (h ▸ hu), fun h => hbt (h ▸ hu)⟩
    · rintro ⟨htT, htc⟩
      refine ⟨⟨htT.trans sdiff_subset, htc⟩, fun h => haT (htT h), fun h => hbT (htT h)⟩
  have hPa : ∑ t ∈ Pa, ∏ i ∈ t, x i = x a * esym T x (s - 1) := by
    unfold esym
    rw [mul_sum]
    refine sum_nbij (fun t => t.erase a) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Pa, P, T, mem_filter, mem_powersetCard] at ht ⊢
      refine ⟨fun u hu => mem_sdiff.mpr ⟨ht.1.1 (mem_of_mem_erase hu), ?_⟩, ?_⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_mem_erase hu, fun h => ht.2.2 (h ▸ mem_of_mem_erase hu)⟩
      · rw [card_erase_of_mem ht.2.1, ht.1.2]
    · intro t1 h1 t2 h2 heq
      rw [mem_coe] at h1 h2
      simp only [Pa, mem_filter] at h1 h2
      have := congrArg (insert a) heq
      rwa [insert_erase h1.2.1, insert_erase h2.2.1] at this
    · intro u hu
      rw [mem_coe, mem_powersetCard] at hu
      refine ⟨insert a u, ?_, erase_insert (fun h => haT (hu.1 h))⟩
      rw [mem_coe]
      simp only [Pa, P, mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset ha (hu.1.trans sdiff_subset), ?_⟩, mem_insert_self _ _, ?_⟩
      · rw [card_insert_of_notMem (fun h => haT (hu.1 h)), hu.2]; omega
      · simp only [mem_insert, not_or]; exact ⟨hab.symm, fun h => hbT (hu.1 h)⟩
    · intro t ht
      simp only [Pa, mem_filter] at ht
      exact (mul_prod_erase t x ht.2.1).symm
  have hPb : ∑ t ∈ Pb, ∏ i ∈ t, x i = x b * esym T x (s - 1) := by
    unfold esym
    rw [mul_sum]
    refine sum_nbij (fun t => t.erase b) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Pb, P, T, mem_filter, mem_powersetCard] at ht ⊢
      refine ⟨fun u hu => mem_sdiff.mpr ⟨ht.1.1 (mem_of_mem_erase hu), ?_⟩, ?_⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => ht.2.1 (h ▸ mem_of_mem_erase hu), ne_of_mem_erase hu⟩
      · rw [card_erase_of_mem ht.2.2, ht.1.2]
    · intro t1 h1 t2 h2 heq
      rw [mem_coe] at h1 h2
      simp only [Pb, mem_filter] at h1 h2
      have := congrArg (insert b) heq
      rwa [insert_erase h1.2.2, insert_erase h2.2.2] at this
    · intro u hu
      rw [mem_coe, mem_powersetCard] at hu
      refine ⟨insert b u, ?_, erase_insert (fun h => hbT (hu.1 h))⟩
      rw [mem_coe]
      simp only [Pb, P, mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset hb (hu.1.trans sdiff_subset), ?_⟩, ?_, mem_insert_self _ _⟩
      · rw [card_insert_of_notMem (fun h => hbT (hu.1 h)), hu.2]; omega
      · simp only [mem_insert, not_or]; exact ⟨hab, fun h => haT (hu.1 h)⟩
    · intro t ht
      simp only [Pb, mem_filter] at ht
      exact (mul_prod_erase t x ht.2.2).symm
  have hPab : ∑ t ∈ Pab, ∏ i ∈ t, x i = x a * x b * esym T x (s - 2) := by
    unfold esym
    rw [mul_sum]
    refine sum_nbij (fun t => (t.erase a).erase b) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Pab, P, T, mem_filter, mem_powersetCard] at ht ⊢
      have hb_ea : b ∈ t.erase a := mem_erase.mpr ⟨hab.symm, ht.2.2⟩
      refine ⟨fun u hu => mem_sdiff.mpr ⟨ht.1.1 (mem_of_mem_erase (mem_of_mem_erase hu)), ?_⟩, ?_⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_mem_erase (mem_of_mem_erase hu), ne_of_mem_erase hu⟩
      · rw [card_erase_of_mem hb_ea, card_erase_of_mem ht.2.1, ht.1.2]; omega
    · intro t1 h1 t2 h2 heq
      rw [mem_coe] at h1 h2
      simp only [Pab, mem_filter] at h1 h2
      have hb1 : b ∈ t1.erase a := mem_erase.mpr ⟨hab.symm, h1.2.2⟩
      have hb2 : b ∈ t2.erase a := mem_erase.mpr ⟨hab.symm, h2.2.2⟩
      have h' := congrArg (insert b) heq
      rw [insert_erase hb1, insert_erase hb2] at h'
      have h'' := congrArg (insert a) h'
      rwa [insert_erase h1.2.1, insert_erase h2.2.1] at h''
    · intro u hu
      rw [mem_coe, mem_powersetCard] at hu
      have hau : a ∉ u := fun h => haT (hu.1 h)
      have hbu : b ∉ u := fun h => hbT (hu.1 h)
      have han : a ∉ insert b u := by simp [hab, hau]
      refine ⟨insert a (insert b u), ?_, ?_⟩
      · rw [mem_coe]
        simp only [Pab, P, mem_filter, mem_powersetCard]
        refine ⟨⟨insert_subset ha (insert_subset hb (hu.1.trans sdiff_subset)), ?_⟩,
          mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
        rw [card_insert_of_notMem han, card_insert_of_notMem hbu, hu.2]; omega
      · dsimp only
        rw [erase_insert han, erase_insert hbu]
    · intro t ht
      simp only [Pab, mem_filter] at ht
      have hb_ea : b ∈ t.erase a := mem_erase.mpr ⟨hab.symm, ht.2.2⟩
      rw [← mul_prod_erase t x ht.2.1, ← mul_prod_erase (t.erase a) x hb_ea, mul_assoc]
  have hd1 : Disjoint P0 Pa := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
  have hd2 : Disjoint (P0 ∪ Pa) Pb := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [P0, Pa, Pb, mem_union, mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> exact h1.2.2 h2.2.2
  have hd3 : Disjoint (P0 ∪ Pa ∪ Pb) Pab := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [P0, Pa, Pb, Pab, mem_union, mem_filter] at h1 h2
    rcases h1 with (h1 | h1) | h1
    · exact h1.2.1 h2.2.1
    · exact h1.2.2 h2.2.2
    · exact h1.2.1 h2.2.1
  change ∑ t ∈ P, ∏ i ∈ t, x i = _
  rw [hpart, sum_union hd3, sum_union hd2, sum_union hd1, h0, hPa, hPb, hPab]
  ring

/-- Maclaurin `e_s(x) ≤ C(r, s) * (e_1(x) / r)^s` for `x ≥ 0` on `Fin r`. -/
lemma esym_le_pow {r s : ℕ} (hr : 0 < r) (hs : 2 ≤ s) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    esym univ x s ≤ (r.choose s : ℝ) * ((∑ i : Fin r, x i) / r) ^ s := by
  by_cases hsum : ∑ i : Fin r, x i = 0
  · have hzero : ∀ i : Fin r, x i = 0 := fun i =>
      le_antisymm (by
        have hle := single_le_sum (f := x) (fun j _ => hx j) (mem_univ i)
        linarith) (hx i)
    have he : esym univ x s = 0 := by
      unfold esym
      apply sum_eq_zero
      intro t ht
      have hne : t.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp ht).2]; omega)
      obtain ⟨i, hi⟩ := hne
      exact prod_eq_zero hi (hzero i)
    rw [he, hsum, zero_div, zero_pow (by omega)]
    simp
  have hsum_pos : 0 < ∑ i : Fin r, x i :=
    lt_of_le_of_ne (sum_nonneg fun i _ => hx i) (Ne.symm hsum)
  suffices hnorm : ∀ y : Fin r → ℝ, (∀ i, 0 ≤ y i) → ∑ i : Fin r, y i = 1 →
      esym univ y s ≤ (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s by
    let c := ∑ i : Fin r, x i
    let y : Fin r → ℝ := fun i => x i / c
    have hy0 : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx i) hsum_pos.le
    have hy1 : ∑ i : Fin r, y i = 1 := by
      simp only [y, ← sum_div]
      exact div_self hsum_pos.ne'
    have hspec := hnorm y hy0 hy1
    have hscale : esym univ x s = c ^ s * esym univ y s := by
      unfold esym
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have hcard : t.card = s := (mem_powersetCard.mp ht).2
      calc ∏ i ∈ t, x i = ∏ i ∈ t, (c * y i) :=
            prod_congr rfl fun i _ => (mul_div_cancel₀ (x i) hsum_pos.ne').symm
        _ = c ^ t.card * ∏ i ∈ t, y i := by rw [prod_mul_distrib, prod_const]
        _ = c ^ s * ∏ i ∈ t, y i := by rw [hcard]
    rw [hscale]
    calc c ^ s * esym univ y s ≤ c ^ s * ((r.choose s : ℝ) * (1 / (r : ℝ)) ^ s) :=
          mul_le_mul_of_nonneg_left hspec (pow_nonneg hsum_pos.le s)
      _ = (r.choose s : ℝ) * (c / r) ^ s := by
          rw [div_pow, one_pow]; ring
  intro y hy0 hy1
  let Δ : Set (Fin r → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i : Fin r, z i = 1}
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1) := by
      intro z ⟨hz0, hz1⟩ i _
      refine ⟨hz0 i, ?_⟩
      have := single_le_sum (f := z) (fun j _ => hz0 j) (mem_univ i)
      linarith
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {z : Fin r → ℝ | ∀ i, 0 ≤ z i} := by
        have heq : {z : Fin r → ℝ | ∀ i, 0 ≤ z i} = ⋂ i : Fin r, {z : Fin r → ℝ | (0 : ℝ) ≤ z i} := by
          ext z; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {z : Fin r → ℝ | ∑ i : Fin r, z i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hΔ_nonempty : Δ.Nonempty := ⟨y, hy0, hy1⟩
  suffices hε : ∀ ε : ℝ, 0 < ε →
      esym univ y s - ε * ∑ i : Fin r, (y i) ^ 2 ≤ (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s by
    by_contra hlt
    push Not at hlt
    let gap := esym univ y s - (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s
    have hgap : 0 < gap := sub_pos.mpr hlt
    let S2 := ∑ i : Fin r, (y i) ^ 2
    have hS2 : 0 ≤ S2 := sum_nonneg fun i _ => sq_nonneg _
    let ε := gap / (2 * (S2 + 1))
    have hεpos : 0 < ε := by positivity
    have hspec := hε ε hεpos
    have hεS2 : ε * S2 < gap := by
      have h1 : S2 / (S2 + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc ε * S2 = (gap / 2) * (S2 / (S2 + 1)) := by dsimp only [ε]; field_simp
        _ < (gap / 2) * 1 := mul_lt_mul_of_pos_left h1 (by linarith)
        _ < gap := by linarith
    dsimp only [gap, S2] at hεS2
    linarith
  intro ε hε
  let F : (Fin r → ℝ) → ℝ := fun z => esym univ z s - ε * ∑ i : Fin r, (z i) ^ 2
  have hF_cont : ContinuousOn F Δ := by
    apply Continuous.continuousOn
    refine Continuous.sub ?_ (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).pow 2))
    exact continuous_finsetSum _ fun t _ => continuous_finsetProd _ fun i _ => continuous_apply i
  obtain ⟨z, hzΔ, hzmax⟩ := hΔ_compact.exists_isMaxOn hΔ_nonempty hF_cont
  have hz0 : ∀ i, 0 ≤ z i := hzΔ.1
  have hz1 : ∑ i : Fin r, z i = 1 := hzΔ.2
  have hall_eq : ∀ a b : Fin r, z a = z b := by
    intro a b
    by_contra hne
    have hab : a ≠ b := fun h => hne (congrArg z h)
    let avg := (z a + z b) / 2
    let z' : Fin r → ℝ := fun i => if i = a ∨ i = b then avg else z i
    have hz'Δ : z' ∈ Δ := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = a ∨ i = b
        · simp only [z', if_pos hi]; dsimp only [avg]; linarith [hz0 a, hz0 b]
        · simp only [z', if_neg hi]; exact hz0 i
      · have hpair : ({a, b} : Finset (Fin r)) ⊆ univ := subset_univ _
        have hsum_z : ∑ i ∈ univ \ {a, b}, z i + ∑ i ∈ ({a, b} : Finset (Fin r)), z i = 1 := by
          rw [sum_sdiff hpair]; exact hz1
        rw [← sum_sdiff hpair]
        have h1 : ∑ i ∈ univ \ {a, b}, z' i = ∑ i ∈ univ \ {a, b}, z i :=
          sum_congr rfl fun i hi => by
            have hni : ¬(i = a ∨ i = b) := by
              simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi
              tauto
            simp [z', hni]
        rw [h1, sum_pair hab]
        rw [sum_pair hab] at hsum_z
        simp only [z', true_or, or_true, ↓reduceIte, avg]
        linarith
    have hsplit_z := esym_split_pair (mem_univ a) (mem_univ b) hab z s hs
    have hsplit_z' := esym_split_pair (mem_univ a) (mem_univ b) hab z' s hs
    have hT_eq : ∀ j, esym (univ \ {a, b}) z' j = esym (univ \ {a, b}) z j := fun j => by
      unfold esym
      refine sum_congr rfl fun t ht => prod_congr rfl fun i hi => ?_
      have hiT := (mem_powersetCard.mp ht).1 hi
      have hni : ¬(i = a ∨ i = b) := by
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hiT
        tauto
      simp [z', hni]
    have hes : esym univ z s ≤ esym univ z' s := by
      rw [hsplit_z, hsplit_z', hT_eq s, hT_eq (s - 1), hT_eq (s - 2)]
      have hza' : z' a = avg := by simp [z']
      have hzb' : z' b = avg := by simp [z']
      rw [hza', hzb']
      have hsum_ab : avg + avg = z a + z b := by dsimp [avg]; ring
      have hprod_le : z a * z b ≤ avg * avg := by
        dsimp [avg]; nlinarith [sq_nonneg (z a - z b)]
      have he2_nn : 0 ≤ esym (univ \ {a, b}) z (s - 2) :=
        esym_nonneg _ (fun i _ => hz0 i) _
      rw [hsum_ab]
      nlinarith
    have hsq : ∑ i : Fin r, (z' i) ^ 2 < ∑ i : Fin r, (z i) ^ 2 := by
      have hpair : ({a, b} : Finset (Fin r)) ⊆ univ := subset_univ _
      rw [← sum_sdiff hpair, ← sum_sdiff (s₁ := {a, b}) hpair]
      have h1 : ∑ i ∈ univ \ {a, b}, (z' i) ^ 2 = ∑ i ∈ univ \ {a, b}, (z i) ^ 2 :=
        sum_congr rfl fun i hi => by
          have hni : ¬(i = a ∨ i = b) := by
            simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi
            tauto
          simp [z', hni]
      rw [h1, sum_pair hab, sum_pair hab]
      simp only [z', true_or, or_true, ↓reduceIte, avg]
      have hpos : 0 < (z a - z b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
    have hFlt : F z < F z' := by
      dsimp only [F]
      nlinarith
    exact not_lt.mpr (hzmax hz'Δ) hFlt
  have hval : ∀ i : Fin r, z i = 1 / (r : ℝ) := by
    let i0 : Fin r := ⟨0, hr⟩
    have h1 : ∑ i : Fin r, z i = (r : ℝ) * z i0 := by
      rw [sum_congr rfl (fun i _ => hall_eq i i0), sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hzi0 : z i0 = 1 / (r : ℝ) := by
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      rw [h1] at hz1
      field_simp at hz1 ⊢
      linarith
    intro i
    rw [hall_eq i i0, hzi0]
  have hFy : F y ≤ F z := hzmax ⟨hy0, hy1⟩
  have hFz_le : F z ≤ (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s := by
    dsimp only [F]
    have h1 : esym univ z s = (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s := by
      have heq : esym (univ : Finset (Fin r)) z s = esym (univ : Finset (Fin r)) (fun _ : Fin r => (1 / (r : ℝ))) s := by
        unfold esym; exact sum_congr rfl fun t _ => prod_congr rfl fun i _ => hval i
      have huc : (univ : Finset (Fin r)).card = r := by simp
      rw [heq, esym_const (univ : Finset (Fin r)), huc]
    have h2 : 0 ≤ ε * ∑ i : Fin r, (z i) ^ 2 :=
      mul_nonneg hε.le (sum_nonneg fun i _ => sq_nonneg _)
    linarith
  exact hFy.trans hFz_le

/-- Weighted clique polynomial `p_s(G, w) = ∑_{K ∈ cliqueFinset s} ∏_{v ∈ K} w v`. -/
noncomputable def weightedCliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (s : ℕ) : ℝ :=
  ∑ K ∈ G.cliqueFinset s, ∏ v ∈ K, w v

/-- Helper: if `supp(w)` is a clique of size `≤ r`, then `p_s(G, w) ≤ C(r, s) * ((∑ w)/r)^s`. -/
lemma zykov_weighted_of_clique_supp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ}
    (hr : 0 < r) (hs : 2 ≤ s) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hscard : (univ.filter (fun v => w v ≠ 0)).card ≤ r) :
    weightedCliques G w s ≤ (r.choose s : ℝ) * ((∑ v : V, w v) / r) ^ s := by
  let supp := univ.filter (fun v => w v ≠ 0)
  by_cases hne : supp.card = 0
  · have hzero : ∀ v : V, w v = 0 := by
      intro v
      by_contra hv
      have : v ∈ supp := mem_filter.mpr ⟨mem_univ _, hv⟩
      exact notMem_empty v (card_eq_zero.mp hne ▸ this)
    have hpw : weightedCliques G w s = 0 := by
      unfold weightedCliques
      apply sum_eq_zero
      intro K hK
      have hKne : K.Nonempty := card_pos.mp (by rw [(mem_cliqueFinset_iff.mp hK).2]; omega)
      obtain ⟨v, hv⟩ := hKne
      exact prod_eq_zero hv (hzero v)
    rw [hpw]
    have hsum_nn : 0 ≤ ∑ v : V, w v := sum_nonneg fun v _ => hw v
    positivity
  have hpos : 0 < supp.card := Nat.pos_of_ne_zero hne
  let e : Fin supp.card ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  let x : Fin r → ℝ := fun i =>
    if h : i.val < supp.card then w (e ⟨i.val, h⟩).val else 0
  have hx0 : ∀ i, 0 ≤ x i := fun i => by
    dsimp only [x]; split_ifs
    · exact hw _
    · exact le_rfl
  have hxsum : ∑ i : Fin r, x i = ∑ v : V, w v := by
    have h1 : ∑ v : V, w v = ∑ v ∈ supp, w v := by
      rw [← sum_subset (subset_univ supp)]
      intro v _ hv
      simp only [supp, mem_filter, mem_univ, true_and, not_not] at hv
      exact hv
    rw [h1]
    have h2 : ∑ i : Fin r, x i =
        ∑ i ∈ univ.filter (fun i : Fin r => i.val < supp.card), x i := by
      rw [← sum_subset (subset_univ _)]
      intro i _ hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [x, hi]
    rw [h2]
    refine sum_nbij (fun i => if h : i.val < supp.card then (e ⟨i.val, h⟩).val else (e ⟨0, hpos⟩).val)
      ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [dif_pos hi]
    · intro i1 h1 i2 h2 heq
      rw [mem_coe] at h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      simp only [dif_pos h1, dif_pos h2] at heq
      have hfin : (⟨i1.val, h1⟩ : Fin supp.card) = ⟨i2.val, h2⟩ := e.injective (Subtype.ext heq)
      have hval : i1.val = i2.val := by simpa using congrArg Fin.val hfin
      exact Fin.ext hval
    · intro v hv
      rw [mem_coe] at hv
      let idx := e.symm ⟨v, hv⟩
      refine ⟨⟨idx.val, idx.isLt.trans_le hscard⟩, ?_, ?_⟩
      · rw [mem_coe]; simp [idx.isLt]
      · dsimp only
        rw [dif_pos idx.isLt]
        have : (⟨idx.val, idx.isLt⟩ : Fin supp.card) = idx := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [x, dif_pos hi]
  -- Embed each clique K ⊆ supp into Fin r via e.symm
  let emb : supp ↪ Fin r :=
    ⟨fun v => ⟨(e.symm v).val, (e.symm v).isLt.trans_le hscard⟩,
     fun v1 v2 h => by
       have hval : (e.symm v1).val = (e.symm v2).val := by
         simpa using congrArg Fin.val h
       exact e.symm.injective (Fin.ext hval)⟩
  have hx_emb : ∀ v : supp, x (emb v) = w v.val := fun v => by
    have hlt : (emb v).val < supp.card := (e.symm v).isLt
    change (if h : (emb v).val < supp.card then w (e ⟨(emb v).val, h⟩).val else 0) = w v.val
    rw [dif_pos hlt]
    have heq_fin : (⟨(emb v).val, hlt⟩ : Fin supp.card) = e.symm v := Fin.ext rfl
    rw [heq_fin, Equiv.apply_symm_apply]
  let f : Finset V → Finset (Fin r) := fun K => (K.subtype (fun v : V => v ∈ supp)).map emb
  have hpw : weightedCliques G w s ≤ esym univ x s := by
    unfold weightedCliques esym
    have h1 : ∑ K ∈ G.cliqueFinset s, ∏ v ∈ K, w v =
        ∑ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), ∏ v ∈ K, w v := by
      rw [← sum_subset (filter_subset (fun K => K ⊆ supp) (G.cliqueFinset s))]
      intro K hK hnot
      simp only [mem_filter] at hnot
      have hns : ¬(K ⊆ supp) := fun h => hnot ⟨hK, h⟩
      rw [subset_iff] at hns
      push Not at hns
      obtain ⟨v, hvK, hvns⟩ := hns
      simp only [supp, mem_filter, mem_univ, true_and, not_not] at hvns
      exact prod_eq_zero hvK hvns
    rw [h1]
    have hf_sub : ∀ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp),
        f K ∈ (univ : Finset (Fin r)).powersetCard s := by
      intro K hK
      simp only [mem_filter, mem_cliqueFinset_iff] at hK
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      simp only [f, card_map, card_subtype,
        filter_true_of_mem (fun v hv => hK.2 hv), hK.1.2]
    have hf_inj : ∀ K1 ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp),
        ∀ K2 ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), f K1 = f K2 → K1 = K2 := by
      intro K1 h1 K2 h2 heq
      simp only [mem_filter] at h1 h2
      have hsub_eq : K1.subtype (fun v : V => v ∈ supp) = K2.subtype (fun v : V => v ∈ supp) :=
        Finset.map_injective emb heq
      ext v
      constructor <;> intro hv
      · have hvs := h1.2 hv
        have hm : (⟨v, hvs⟩ : supp) ∈ K1.subtype (fun u : V => u ∈ supp) := mem_subtype.mpr hv
        rw [hsub_eq] at hm
        exact mem_subtype.mp hm
      · have hvs := h2.2 hv
        have hm : (⟨v, hvs⟩ : supp) ∈ K2.subtype (fun u : V => u ∈ supp) := mem_subtype.mpr hv
        rw [← hsub_eq] at hm
        exact mem_subtype.mp hm
    have hf_prod : ∀ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp),
        ∏ v ∈ K, w v = ∏ i ∈ f K, x i := by
      intro K hK
      simp only [mem_filter] at hK
      simp only [f, prod_map]
      symm
      calc ∏ v ∈ K.subtype (fun u : V => u ∈ supp), x (emb v)
          = ∏ v ∈ K.subtype (fun u : V => u ∈ supp), w v.val :=
            prod_congr rfl fun v _ => hx_emb v
        _ = ∏ v ∈ K.filter (fun u : V => u ∈ supp), w v := prod_subtype_eq_prod_filter w
        _ = ∏ v ∈ K, w v := by rw [filter_true_of_mem (fun v hv => hK.2 hv)]
    have hsum_img : ∑ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), ∏ i ∈ f K, x i =
        ∑ t ∈ ((G.cliqueFinset s).filter (fun K => K ⊆ supp)).image f, ∏ i ∈ t, x i :=
      (sum_image (f := fun t => ∏ i ∈ t, x i) (g := f) fun K1 h1 K2 h2 => hf_inj K1 h1 K2 h2).symm
    calc ∑ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), ∏ v ∈ K, w v
        = ∑ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), ∏ i ∈ f K, x i :=
          sum_congr rfl hf_prod
      _ = ∑ t ∈ ((G.cliqueFinset s).filter (fun K => K ⊆ supp)).image f, ∏ i ∈ t, x i := hsum_img
      _ ≤ ∑ t ∈ (univ : Finset (Fin r)).powersetCard s, ∏ i ∈ t, x i := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun i _ => hx0 i)
          intro t ht
          obtain ⟨K, hK, rfl⟩ := mem_image.mp ht
          exact hf_sub K hK
  calc weightedCliques G w s ≤ esym univ x s := hpw
    _ ≤ (r.choose s : ℝ) * ((∑ i : Fin r, x i) / r) ^ s := esym_le_pow hr hs x hx0
    _ = (r.choose s : ℝ) * ((∑ v : V, w v) / r) ^ s := by rw [hxsum]

/-- Weighted Zykov theorem: for a `K_{r+1}`-free graph `G` and `w ≥ 0`,
`p_s(G, w) ≤ C(r, s) * ((∑ w) / r)^s`. -/
lemma zykov_weighted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ}
    (hr : 0 < r) (hs : 2 ≤ s) (hfree : G.CliqueFree (r + 1)) :
    ∀ (k : ℕ) (w : V → ℝ), (∀ v, 0 ≤ w v) → (univ.filter (fun v => w v ≠ 0)).card ≤ k →
      weightedCliques G w s ≤ (r.choose s : ℝ) * ((∑ v : V, w v) / r) ^ s := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hw hcard
    let supp := univ.filter (fun v => w v ≠ 0)
    by_cases hclique : G.IsClique (supp : Set V)
    · have hscard : supp.card ≤ r := by
        by_contra hgt
        push Not at hgt
        obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hgt)
        exact hfree T ⟨hclique.subset (by exact_mod_cast hTsub), hTcard⟩
      exact zykov_weighted_of_clique_supp G hr hs w hw hscard
    · unfold IsClique Set.Pairwise at hclique
      push Not at hclique
      obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hclique
      rw [mem_coe] at hu hv
      have hwu : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm (mem_filter.mp hu).2)
      have hwv : 0 < w v := lt_of_le_of_ne (hw v) (Ne.symm (mem_filter.mp hv).2)
      let C := G.cliqueFinset s
      let C0 := C.filter (fun K => u ∉ K ∧ v ∉ K)
      let Cu := C.filter (fun K => u ∈ K ∧ v ∉ K)
      let Cv := C.filter (fun K => u ∉ K ∧ v ∈ K)
      have hC_split : ∀ z : V → ℝ,
          weightedCliques G z s =
            (∑ K ∈ C0, ∏ a ∈ K, z a)
            + z u * (∑ K ∈ Cu, ∏ a ∈ K.erase u, z a)
            + z v * (∑ K ∈ Cv, ∏ a ∈ K.erase v, z a) := by
        intro z
        have hpart : C = C0 ∪ Cu ∪ Cv := by
          ext K
          simp only [C0, Cu, Cv, mem_union, mem_filter]
          constructor
          · intro hK
            by_cases h1 : u ∈ K <;> by_cases h2 : v ∈ K
            · exfalso
              have hcl := (mem_cliqueFinset_iff.mp hK).1
              exact hnadj (hcl h1 h2 huv)
            · exact Or.inl (Or.inr ⟨hK, h1, h2⟩)
            · exact Or.inr ⟨hK, h1, h2⟩
            · exact Or.inl (Or.inl ⟨hK, h1, h2⟩)
          · rintro ((⟨hK, _⟩ | ⟨hK, _⟩) | ⟨hK, _⟩) <;> exact hK
        have hd1 : Disjoint C0 Cu := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
        have hd2 : Disjoint (C0 ∪ Cu) Cv := Finset.disjoint_left.mpr fun K h1 h2 => by
          simp only [C0, Cu, Cv, mem_union, mem_filter] at h1 h2
          rcases h1 with h1 | h1 <;> exact h1.2.2 h2.2.2
        unfold weightedCliques
        change ∑ K ∈ C, ∏ a ∈ K, z a = _
        rw [hpart, sum_union hd2, sum_union hd1, mul_sum, mul_sum]
        congr 1
        · congr 1
          refine sum_congr rfl fun K hK => (mul_prod_erase K z (mem_filter.mp hK).2.1).symm
        · refine sum_congr rfl fun K hK => (mul_prod_erase K z (mem_filter.mp hK).2.2).symm
      let w1 : V → ℝ := fun a => if a = u then 0 else if a = v then w u + w v else w a
      let w2 : V → ℝ := fun a => if a = u then w u + w v else if a = v then 0 else w a
      have hw1_nn : ∀ a, 0 ≤ w1 a := fun a => by
        dsimp only [w1]; split_ifs <;> linarith [hw a]
      have hw2_nn : ∀ a, 0 ≤ w2 a := fun a => by
        dsimp only [w2]; split_ifs <;> linarith [hw a]
      have hsum1 : ∑ a : V, w1 a = ∑ a : V, w a := by
        have hp : ({u, v} : Finset V) ⊆ univ := subset_univ _
        rw [← sum_sdiff hp, ← sum_sdiff (s₁ := {u, v}) hp]
        have h1 : ∑ a ∈ univ \ {u, v}, w1 a = ∑ a ∈ univ \ {u, v}, w a :=
          sum_congr rfl fun a ha => by
            simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha
            simp [w1, ha.2.1, ha.2.2]
        rw [h1, sum_pair huv, sum_pair huv]
        simp [w1, huv, huv.symm]
      have hsum2 : ∑ a : V, w2 a = ∑ a : V, w a := by
        have hp : ({u, v} : Finset V) ⊆ univ := subset_univ _
        rw [← sum_sdiff hp, ← sum_sdiff (s₁ := {u, v}) hp]
        have h1 : ∑ a ∈ univ \ {u, v}, w2 a = ∑ a ∈ univ \ {u, v}, w a :=
          sum_congr rfl fun a ha => by
            simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha
            simp [w2, ha.2.1, ha.2.2]
        rw [h1, sum_pair huv, sum_pair huv]
        simp [w2, huv, huv.symm]
      have hsupp1 : (univ.filter (fun a => w1 a ≠ 0)).card < k := by
        have hsub : univ.filter (fun a => w1 a ≠ 0) ⊆ supp.erase u := by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          · intro h; subst h; simp [w1] at ha
          · by_cases hav : a = v
            · subst hav; exact hwv.ne'
            · by_cases hau : a = u
              · subst hau; simp [w1] at ha
              · simpa [w1, hau, hav] using ha
        calc (univ.filter (fun a => w1 a ≠ 0)).card ≤ (supp.erase u).card := card_le_card hsub
          _ < supp.card := card_erase_lt_of_mem hu
          _ ≤ k := hcard
      have hsupp2 : (univ.filter (fun a => w2 a ≠ 0)).card < k := by
        have hsub : univ.filter (fun a => w2 a ≠ 0) ⊆ supp.erase v := by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          · intro h; subst h; simp [w2, huv.symm] at ha
          · by_cases hau : a = u
            · subst hau; exact hwu.ne'
            · by_cases hav : a = v
              · subst hav; simp [w2, huv.symm] at ha
              · simpa [w2, hau, hav] using ha
        calc (univ.filter (fun a => w2 a ≠ 0)).card ≤ (supp.erase v).card := card_le_card hsub
          _ < supp.card := card_erase_lt_of_mem hv
          _ ≤ k := hcard
      let A0 := ∑ K ∈ C0, ∏ a ∈ K, w a
      let Bu := ∑ K ∈ Cu, ∏ a ∈ K.erase u, w a
      let Bv := ∑ K ∈ Cv, ∏ a ∈ K.erase v, w a
      have heq_other : ∀ (z : V → ℝ), (∀ a, a ≠ u → a ≠ v → z a = w a) →
          (∑ K ∈ C0, ∏ a ∈ K, z a) = A0 ∧
          (∑ K ∈ Cu, ∏ a ∈ K.erase u, z a) = Bu ∧
          (∑ K ∈ Cv, ∏ a ∈ K.erase v, z a) = Bv := by
        intro z hz
        refine ⟨sum_congr rfl fun K hK => prod_congr rfl fun a ha => ?_,
                sum_congr rfl fun K hK => prod_congr rfl fun a ha => ?_,
                sum_congr rfl fun K hK => prod_congr rfl fun a ha => ?_⟩
        · have h := (mem_filter.mp hK).2
          exact hz a (fun h' => h.1 (h' ▸ ha)) (fun h' => h.2 (h' ▸ ha))
        · have h := (mem_filter.mp hK).2
          exact hz a (ne_of_mem_erase ha) (fun h' => h.2 (h' ▸ mem_of_mem_erase ha))
        · have h := (mem_filter.mp hK).2
          exact hz a (fun h' => h.1 (h' ▸ mem_of_mem_erase ha)) (ne_of_mem_erase ha)
      have ho1 := heq_other w1 (fun a hau hav => by simp [w1, hau, hav])
      have ho2 := heq_other w2 (fun a hau hav => by simp [w2, hau, hav])
      have hpw0 : weightedCliques G w s = A0 + w u * Bu + w v * Bv := hC_split w
      have hpw1 : weightedCliques G w1 s = A0 + (w u + w v) * Bv := by
        rw [hC_split w1, ho1.1, ho1.2.1, ho1.2.2]
        simp [w1, huv.symm]
      have hpw2 : weightedCliques G w2 s = A0 + (w u + w v) * Bu := by
        rw [hC_split w2, ho2.1, ho2.2.1, ho2.2.2]
        simp [w2, huv.symm]
      by_cases hB : Bu ≤ Bv
      · have hle : weightedCliques G w s ≤ weightedCliques G w1 s := by
          rw [hpw0, hpw1]; nlinarith
        calc weightedCliques G w s ≤ weightedCliques G w1 s := hle
          _ ≤ (r.choose s : ℝ) * ((∑ a : V, w1 a) / r) ^ s :=
              ih (univ.filter (fun a => w1 a ≠ 0)).card hsupp1 w1 hw1_nn le_rfl
          _ = (r.choose s : ℝ) * ((∑ a : V, w a) / r) ^ s := by rw [hsum1]
      · have hle : weightedCliques G w s ≤ weightedCliques G w2 s := by
          rw [hpw0, hpw2]; nlinarith
        calc weightedCliques G w s ≤ weightedCliques G w2 s := hle
          _ ≤ (r.choose s : ℝ) * ((∑ a : V, w2 a) / r) ^ s :=
              ih (univ.filter (fun a => w2 a ≠ 0)).card hsupp2 w2 hw2_nn le_rfl
          _ = (r.choose s : ℝ) * ((∑ a : V, w a) / r) ^ s := by rw [hsum2]

/-- Zykov's theorem (unweighted): for any `K_{r+1}`-free graph `G` and `2 ≤ s`,
`#(G.cliqueFinset s) ≤ C(r, s) * (card V / r)^s`. -/
theorem zykov_clique_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ}
    (hr : 0 < r) (hs : 2 ≤ s) (hfree : G.CliqueFree (r + 1)) :
    ((G.cliqueFinset s).card : ℝ) ≤ (r.choose s : ℝ) * ((Fintype.card V : ℝ) / r) ^ s := by
  have h := zykov_weighted G hr hs hfree (Fintype.card V) (fun _ => 1) (fun _ => zero_le_one)
    (by simp)
  simpa [weightedCliques] using h

/-! ### Part 2: Füredi's 10-line stability theorem for `K_{r+1}`-free graphs -/

/-- Number of unordered edges of `G` with both endpoints in the same color class of `col`. -/
def monoEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (col : V → Fin r) : ℕ :=
  (G.edgeFinset.filter (fun e => ∃ c : Fin r, ∀ v ∈ e, col v = c)).card

lemma card_adj_ordered_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).card = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [← G.card_neighborFinset_eq_degree u, card_eq_sum_ones, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext v; simp [SimpleGraph.mem_neighborFinset]

/-- Number of ordered adjacent pairs `(u, v)` with `col u = col v` equals `2 * monoEdges`. -/
lemma card_mono_ordered_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (col : V → Fin r) :
    ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2)).card
      = 2 * monoEdges G col := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ col u = col v
      symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨h.symm, hc.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩ }
  have h1 : ((univ ×ˢ univ).filter (fun p : V × V => H.Adj p.1 p.2)).card = 2 * H.edgeFinset.card :=
    card_adj_ordered_eq_two_mul H
  have h2 : H.edgeFinset.card = monoEdges G col := by
    unfold monoEdges
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_filter, H, Sym2.mem_iff]
      constructor
      · rintro ⟨hadj, hcol⟩
        exact ⟨hadj, col u, fun w hw => by rcases hw with rfl | rfl <;> [rfl; exact hcol.symm]⟩
      · rintro ⟨hadj, c, hc⟩
        exact ⟨hadj, (hc u (Or.inl rfl)).trans (hc v (Or.inr rfl)).symm⟩
  simpa [H, h2] using h1

/-- Edge identity for extending an `r`-coloring on `N` to an `(r+1)`-coloring on `V`
by assigning `A = univ \ N` a fresh color `0`. -/
lemma furedi_edge_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (N : Finset V) (colN : N → Fin r) :
    let A := univ \ N
    let GN : SimpleGraph N := G.induce (N : Set V)
    let col : V → Fin (r + 1) := fun u => if hu : u ∈ N then (colN ⟨u, hu⟩).succ else 0
    monoEdges G col + G.edgeFinset.card =
      (∑ u ∈ A, G.degree u) + monoEdges GN colN + GN.edgeFinset.card := by
  intro A GN col
  suffices h2 : 2 * monoEdges G col + 2 * G.edgeFinset.card =
      2 * (∑ u ∈ A, G.degree u) + 2 * monoEdges GN colN + 2 * GN.edgeFinset.card by omega
  rw [← card_mono_ordered_eq_two_mul G col, ← card_mono_ordered_eq_two_mul GN colN,
      ← card_adj_ordered_eq_two_mul G, ← card_adj_ordered_eq_two_mul GN]
  let S_AA := (A ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)
  let S_AN := (A ×ˢ N).filter (fun p : V × V => G.Adj p.1 p.2)
  let S_NA := (N ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)
  let S_NN := (N ×ˢ N).filter (fun p : V × V => G.Adj p.1 p.2)
  let S_NNm := (N ×ˢ N).filter (fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2)
  have hAN_NA : S_AN.card = S_NA.card := by
    refine card_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp ⊢
      simp only [S_AN, S_NA, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp
      simp only [S_NA, mem_filter, mem_product] at hp
      exact ⟨(v, u), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩), rfl⟩
  have hsumA : ∑ u ∈ A, G.degree u = S_AA.card + S_AN.card := by
    have h1 : ∑ u ∈ A, G.degree u =
        ((A ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
      rw [card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_neighborFinset_eq_degree, card_eq_sum_ones, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [h1]
    have hpart : (A ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2) = S_AA ∪ S_AN := by
      ext ⟨u, v⟩
      simp only [S_AA, S_AN, mem_union, mem_filter, mem_product, mem_univ, and_true, A, mem_sdiff]
      by_cases hv : v ∈ N <;> tauto
    have hd : Disjoint S_AA S_AN := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_AN, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      exact h1.1.2.2 h2.1.2
    rw [hpart, card_union_of_disjoint hd]
  have hall_G : ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).card =
      S_AA.card + S_AN.card + S_NA.card + S_NN.card := by
    have hpart : (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2) =
        S_AA ∪ S_AN ∪ S_NA ∪ S_NN := by
      ext ⟨u, v⟩
      simp only [S_AA, S_AN, S_NA, S_NN, mem_union, mem_filter, mem_product, mem_univ,
        and_true, A, mem_sdiff]
      by_cases hu : u ∈ N <;> by_cases hv : v ∈ N <;> tauto
    have hd1 : Disjoint S_AA S_AN := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_AN, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      exact h1.1.2.2 h2.1.2
    have hd2 : Disjoint (S_AA ∪ S_AN) S_NA := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_AN, S_NA, mem_union, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      rcases h1 with h1 | h1 <;> exact h1.1.1.2 h2.1.1
    have hd3 : Disjoint (S_AA ∪ S_AN ∪ S_NA) S_NN := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_AN, S_NA, S_NN, mem_union, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      rcases h1 with (h1 | h1) | h1
      · exact h1.1.1.2 h2.1.1
      · exact h1.1.1.2 h2.1.1
      · exact h1.1.2.2 h2.1.2
    rw [hpart, card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hmono_G : ((univ ×ˢ univ).filter
      (fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2)).card =
      S_AA.card + S_NNm.card := by
    have hpart : (univ ×ˢ univ).filter
        (fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2) = S_AA ∪ S_NNm := by
      ext ⟨u, v⟩
      simp only [S_AA, S_NNm, mem_union, mem_filter, mem_product, mem_univ, and_true, A, mem_sdiff]
      by_cases hu : u ∈ N <;> by_cases hv : v ∈ N
      · simp [hu, hv]
      · simp [hu, hv, col, Fin.succ_ne_zero]
      · simp [hu, hv, col, (Fin.succ_ne_zero _).symm]
      · simp [hu, hv, col]
    have hd : Disjoint S_AA S_NNm := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_NNm, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      exact h1.1.1.2 h2.1.1
    rw [hpart, card_union_of_disjoint hd]
  have hNN_eq : ((univ ×ˢ univ).filter (fun p : N × N => GN.Adj p.1 p.2)).card = S_NN.card := by
    refine card_nbij (fun p => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp ⊢
      simp only [S_NN, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      exact ⟨⟨u.prop, v.prop⟩, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp
      simp only [S_NN, mem_filter, mem_product] at hp
      exact ⟨(⟨u, hp.1.1⟩, ⟨v, hp.1.2⟩), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hp.2⟩), rfl⟩
  have hNNm_eq : ((univ ×ˢ univ).filter
      (fun p : N × N => GN.Adj p.1 p.2 ∧ colN p.1 = colN p.2)).card = S_NNm.card := by
    refine card_nbij (fun p => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp ⊢
      simp only [S_NNm, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      refine ⟨⟨u.prop, v.prop⟩, hp.1, ?_⟩
      simp [col, u.prop, v.prop, hp.2]
    · intro p1 _ p2 _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp
      simp only [S_NNm, mem_filter, mem_product] at hp
      refine ⟨(⟨u, hp.1.1⟩, ⟨v, hp.1.2⟩), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨hp.2.1, ?_⟩⟩), rfl⟩
      have hc := hp.2.2
      simp only [col, dif_pos hp.1.1, dif_pos hp.1.2] at hc
      exact Fin.succ_injective _ hc
  omega

/-- Induced subgraph on a vertex's neighborhood in a `K_{r+1}`-free graph is `K_r`-free. -/
lemma induce_neighborFinset_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (v : V)
    (hfree : G.CliqueFree (r + 1)) :
    (G.induce (G.neighborFinset v : Set V)).CliqueFree r := by
  intro T hT
  let T' : Finset V := T.map (Function.Embedding.subtype _)
  have hv_not : v ∉ T' := by
    intro hm
    obtain ⟨x, _, hx⟩ := mem_map.mp hm
    have hxv : G.Adj v x.val := (G.mem_neighborFinset v x.val).mp x.prop
    change x.val = v at hx
    rw [hx] at hxv
    exact G.loopless.irrefl v hxv
  have hcl : G.IsNClique (r + 1) (insert v T') := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [mem_coe, mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · rw [ha]
        obtain ⟨x, _, rfl⟩ := mem_map.mp hb
        exact (G.mem_neighborFinset v x.val).mp x.prop
      · rw [hb]
        obtain ⟨x, _, rfl⟩ := mem_map.mp ha
        exact ((G.mem_neighborFinset v x.val).mp x.prop).symm
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
        exact hT.1 hx hy (fun h => hab (congrArg Subtype.val h))
    · rw [card_insert_of_notMem hv_not, card_map, hT.2]
  exact hfree (insert v T') hcl

/-- Füredi's stability theorem (2015): every `K_{r+1}`-free graph `G` on `V` (`|V| = M`)
has an `r`-coloring with at most `(r - 1) / (2 * r) * M^2 - |E(G)|` monochromatic edges. -/
theorem furedi_stability {r : ℕ} (hr : 1 ≤ r) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree (r + 1) →
      ∃ col : V → Fin r,
        (monoEdges G col : ℝ) + (G.edgeFinset.card : ℝ)
          ≤ ((r - 1 : ℝ) / (2 * (r : ℝ))) * (Fintype.card V : ℝ) ^ 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    intro V _ _ G _ hfree
    by_cases hr0 : r = 0
    · subst hr0
      have h0 : G.edgeFinset.card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          have hcl : G.IsNClique 2 {u, v} := by
            refine ⟨?_, card_pair he.ne⟩
            intro a ha b hb hab
            simp only [mem_coe, mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact he
            · exact he.symm
            · exact (hab rfl).elim
          exact hfree {u, v} hcl
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      have hm0 : monoEdges G (fun _ => (⟨0, by omega⟩ : Fin 1)) = 0 := by
        unfold monoEdges
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        have := (mem_filter.mp he).1
        rw [card_eq_zero.mp h0] at this
        exact notMem_empty e this
      rw [hm0, h0]
      norm_num
    · have hr1 : 1 ≤ r := by omega
      by_cases hV : IsEmpty V
      · refine ⟨fun v => (hV.false v).elim, ?_⟩
        have h0 : G.edgeFinset.card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro e _; induction e using Sym2.ind with | _ u _ => exact (hV.false u).elim
        have hm0 : monoEdges G (fun v : V => ((hV.false v).elim : Fin (r + 1))) = 0 := by
          unfold monoEdges
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro e he
          have := (mem_filter.mp he).1
          rw [card_eq_zero.mp h0] at this
          exact notMem_empty e this
        simp [hm0, h0]
      · rw [not_isEmpty_iff] at hV
        obtain ⟨v₀, _, hv₀_max⟩ := exists_max_image (univ : Finset V) (fun v => G.degree v)
          univ_nonempty
        let N : Finset V := G.neighborFinset v₀
        let A : Finset V := univ \ N
        let Δ := G.degree v₀
        have hN_card : N.card = Δ := G.card_neighborFinset_eq_degree v₀
        have hA_card : A.card + Δ = Fintype.card V := by
          have := card_sdiff_add_card_eq_card (subset_univ N)
          simpa [A, hN_card] using this
        let GN : SimpleGraph N := G.induce (N : Set V)
        have hGN_free : GN.CliqueFree (r + 1) := induce_neighborFinset_cliqueFree G v₀ hfree
        obtain ⟨colN, hcolN⟩ := ih hr1 GN hGN_free
        let col : V → Fin (r + 1) := fun u => if hu : u ∈ N then (colN ⟨u, hu⟩).succ else 0
        have hkey := furedi_edge_identity G N colN
        dsimp only at hkey
        have hdeg_sum : (∑ u ∈ A, G.degree u : ℝ) ≤ (A.card : ℝ) * (Δ : ℝ) := by
          have : ∑ u ∈ A, G.degree u ≤ ∑ _u ∈ A, Δ :=
            sum_le_sum fun u _ => hv₀_max u (mem_univ u)
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        have hcard_N : (Fintype.card N : ℝ) = (Δ : ℝ) := by
          rw [Fintype.card_coe, hN_card]
        rw [hcard_N] at hcolN
        refine ⟨col, ?_⟩
        have hkeyR : (monoEdges G col : ℝ) + (G.edgeFinset.card : ℝ) =
            (∑ u ∈ A, G.degree u : ℝ) + ((monoEdges GN colN : ℝ) + (GN.edgeFinset.card : ℝ)) := by
          have hnat : monoEdges G col + G.edgeFinset.card =
              (∑ u ∈ A, G.degree u) + (monoEdges GN colN + GN.edgeFinset.card) := by
            dsimp only [A, GN, col] at hkey ⊢
            omega
          exact_mod_cast hnat
        have hA_R : (A.card : ℝ) = (Fintype.card V : ℝ) - (Δ : ℝ) := by
          have : (A.card : ℝ) + (Δ : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hA_card
          linarith
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hquad : ((Fintype.card V : ℝ) - (Δ : ℝ)) * (Δ : ℝ)
            + ((r - 1 : ℝ) / (2 * (r : ℝ))) * (Δ : ℝ) ^ 2
            ≤ ((((r + 1 : ℕ) : ℝ) - 1) / (2 * ((r + 1 : ℕ) : ℝ))) * (Fintype.card V : ℝ) ^ 2 := by
          have hsq : 0 ≤ (((r : ℝ) + 1) / (2 * (r : ℝ))) *
              ((Δ : ℝ) - (r : ℝ) / ((r : ℝ) + 1) * (Fintype.card V : ℝ)) ^ 2 := by positivity
          have hid : ((((r + 1 : ℕ) : ℝ) - 1) / (2 * ((r + 1 : ℕ) : ℝ))) * (Fintype.card V : ℝ) ^ 2
              - (((Fintype.card V : ℝ) - (Δ : ℝ)) * (Δ : ℝ)
                + ((r - 1 : ℝ) / (2 * (r : ℝ))) * (Δ : ℝ) ^ 2)
              = (((r : ℝ) + 1) / (2 * (r : ℝ))) *
                ((Δ : ℝ) - (r : ℝ) / ((r : ℝ) + 1) * (Fintype.card V : ℝ)) ^ 2 := by
            push_cast
            field_simp
            ring
          linarith
        rw [hA_R] at hdeg_sum
        linarith [hkeyR, hdeg_sum, hcolN, hquad]

/-! ### Part 3: From near-maximal `k`-cliques in `K_{r+1}`-free graphs to near-Turán edges -/

lemma poly_gap_identity_aux (m : ℕ) (z : ℝ) :
    1 - z ^ (m + 1) * (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * z)
      = (1 - z) ^ 2 * ∑ j ∈ range (m + 1), ((j + 1 : ℕ) : ℝ) * z ^ j := by
  induction m with
  | zero =>
    rw [range_one, sum_singleton]
    push_cast
    ring
  | succ m ih =>
    rw [sum_range_succ, mul_add, ← ih]
    push_cast
    ring

lemma poly_gap_identity (k : ℕ) (hk : 2 ≤ k) (z : ℝ) :
    1 - z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z)
      = (1 - z) ^ 2 * ∑ j ∈ range (k - 1), ((j + 1 : ℕ) : ℝ) * z ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  exact poly_gap_identity_aux m z

lemma poly_gap_ge_sq (k : ℕ) (hk : 2 ≤ k) {z : ℝ} (hz : 0 ≤ z) :
    (1 - z) ^ 2 ≤ 1 - z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z) := by
  rw [poly_gap_identity k hk z]
  have hge1 : (1 : ℝ) ≤ ∑ j ∈ range (k - 1), ((j + 1 : ℕ) : ℝ) * z ^ j := by
    have h0 : 0 ∈ range (k - 1) := mem_range.mpr (by omega)
    have h1 := single_le_sum (f := fun j => ((j + 1 : ℕ) : ℝ) * z ^ j)
      (fun j _ => by positivity) h0
    simpa using h1
  nlinarith [sq_nonneg (1 - z)]

/-- Clique degree of a vertex `u` in `G`: number of `k`-cliques containing `u`. -/
def cliqueDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u : V) : ℕ :=
  ((G.cliqueFinset k).filter (fun K => u ∈ K)).card

lemma sum_cliqueDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∑ u : V, cliqueDeg G k u = k * (G.cliqueFinset k).card := by
  have h : ∑ u : V, ((G.cliqueFinset k).filter (fun K => u ∈ K)).card =
      ∑ u : V, ∑ K ∈ G.cliqueFinset k, (if u ∈ K then 1 else 0) := by
    refine sum_congr rfl fun u _ => ?_
    rw [card_eq_sum_ones, sum_filter]
  unfold cliqueDeg
  rw [h, sum_comm]
  calc ∑ K ∈ G.cliqueFinset k, ∑ u : V, (if u ∈ K then 1 else 0)
      = ∑ K ∈ G.cliqueFinset k, K.card := sum_congr rfl fun K _ => by
          rw [← sum_filter, card_eq_sum_ones]; congr 1; ext u; simp
    _ = ∑ _K ∈ G.cliqueFinset k, k :=
        sum_congr rfl fun K hK => (mem_cliqueFinset_iff.mp hK).2
    _ = k * (G.cliqueFinset k).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma cliqueDeg_le_zykov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hk : 3 ≤ k) (hkr : k ≤ r) (hfree : G.CliqueFree (r + 1)) (u : V) :
    (cliqueDeg G k u : ℝ) ≤
      ((r - 1).choose (k - 1) : ℝ) * ((G.degree u : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (k - 1) := by
  have hr : 0 < r := by omega
  have hr1 : 0 < r - 1 := by omega
  let Nu := G.neighborFinset u
  let Gu : SimpleGraph Nu := G.induce (Nu : Set V)
  have hGu_free : Gu.CliqueFree r := induce_neighborFinset_cliqueFree G u hfree
  have hdk_eq : cliqueDeg G k u = (Gu.cliqueFinset (k - 1)).card := by
    unfold cliqueDeg
    refine card_nbij (fun K => (K.erase u).subtype (fun w => w ∈ Nu)) ?_ ?_ ?_
    · intro K hK
      rw [mem_coe] at hK ⊢
      have hK' := mem_filter.mp hK
      have hcl := mem_cliqueFinset_iff.mp hK'.1
      rw [mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [mem_coe, mem_subtype] at hx hy
        exact hcl.1 (mem_of_mem_erase hx) (mem_of_mem_erase hy) (fun h => hxy (Subtype.ext h))
      · rw [card_subtype]
        have hsub : K.erase u ⊆ Nu := fun w hw =>
          (G.mem_neighborFinset u w).mpr (hcl.1 hK'.2 (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
        rw [filter_true_of_mem (fun w hw => hsub hw), card_erase_of_mem hK'.2, hcl.2]
    · intro K1 h1 K2 h2 heq
      rw [mem_coe] at h1 h2
      have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
      have hcl1 := mem_cliqueFinset_iff.mp h1'.1; have hcl2 := mem_cliqueFinset_iff.mp h2'.1
      have hsub1 : K1.erase u ⊆ Nu := fun w hw =>
        (G.mem_neighborFinset u w).mpr (hcl1.1 h1'.2 (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
      have hsub2 : K2.erase u ⊆ Nu := fun w hw =>
        (G.mem_neighborFinset u w).mpr (hcl2.1 h2'.2 (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
      dsimp only at heq
      ext w
      by_cases hwu : w = u
      · subst hwu; exact ⟨fun _ => h2'.2, fun _ => h1'.2⟩
      · constructor <;> intro hw
        · have h1e : w ∈ K1.erase u := mem_erase.mpr ⟨hwu, hw⟩
          have hm : (⟨w, hsub1 h1e⟩ : Nu) ∈ (K1.erase u).subtype (fun x => x ∈ Nu) :=
            mem_subtype.mpr h1e
          rw [heq] at hm
          exact mem_of_mem_erase (mem_subtype.mp hm)
        · have h2e : w ∈ K2.erase u := mem_erase.mpr ⟨hwu, hw⟩
          have hm : (⟨w, hsub2 h2e⟩ : Nu) ∈ (K2.erase u).subtype (fun x => x ∈ Nu) :=
            mem_subtype.mpr h2e
          rw [← heq] at hm
          exact mem_of_mem_erase (mem_subtype.mp hm)
    · intro T hT
      rw [mem_coe, mem_cliqueFinset_iff] at hT
      let K := insert u (T.map (Function.Embedding.subtype _))
      have hu_not : u ∉ T.map (Function.Embedding.subtype _) := by
        intro hm
        obtain ⟨x, _, hx⟩ := mem_map.mp hm
        have hxu : G.Adj u x.val := (G.mem_neighborFinset u x.val).mp x.prop
        change x.val = u at hx
        rw [hx] at hxu
        exact G.loopless.irrefl u hxu
      refine ⟨K, ?_, ?_⟩
      · rw [mem_coe, mem_filter, mem_cliqueFinset_iff]
        refine ⟨⟨?_, ?_⟩, mem_insert_self _ _⟩
        · intro a ha b hb hab
          simp only [K, mem_coe, mem_insert] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact (hab (ha.trans hb.symm)).elim
          · rw [ha]
            obtain ⟨x, _, rfl⟩ := mem_map.mp hb
            exact (G.mem_neighborFinset u x.val).mp x.prop
          · rw [hb]
            obtain ⟨x, _, rfl⟩ := mem_map.mp ha
            exact ((G.mem_neighborFinset u x.val).mp x.prop).symm
          · obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
            exact hT.1 hx hy (fun h => hab (congrArg Subtype.val h))
        · rw [card_insert_of_notMem hu_not, card_map, hT.2]; omega
      · ext ⟨x, hx⟩
        simp only [K, mem_subtype, erase_insert hu_not, mem_map, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have : y = ⟨x, hx⟩ := Subtype.ext hyx
          rwa [← this]
        · intro hxT; exact ⟨⟨x, hx⟩, hxT, rfl⟩
  rw [hdk_eq]
  have hzy := zykov_clique_bound Gu hr1 (by omega : 2 ≤ k - 1)
    (by rwa [Nat.sub_add_cancel hr] : Gu.CliqueFree ((r - 1) + 1))
  rwa [Fintype.card_coe, G.card_neighborFinset_eq_degree u] at hzy

lemma cliques_le_induce_add_outside {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    let Nv := G.neighborFinset v
    let Gv : SimpleGraph Nv := G.induce (Nv : Set V)
    (G.cliqueFinset k).card ≤ (Gv.cliqueFinset k).card + ∑ u ∈ univ \ Nv, cliqueDeg G k u := by
  intro Nv Gv
  have hsplit : G.cliqueFinset k =
      (G.cliqueFinset k).filter (fun K => K ⊆ Nv) ∪
      (G.cliqueFinset k).filter (fun K => ¬ K ⊆ Nv) := by
    ext K; simp only [mem_union, mem_filter]; tauto
  rw [hsplit]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_le_card_of_injOn (fun K => K.subtype (fun w => w ∈ Nv)) ?_ ?_
    · intro K hK
      rw [mem_coe] at hK ⊢
      have hK' := mem_filter.mp hK
      have hcl := mem_cliqueFinset_iff.mp hK'.1
      rw [mem_cliqueFinset_iff]
      refine ⟨fun x hx y hy hxy => hcl.1 (mem_subtype.mp hx) (mem_subtype.mp hy)
          (fun h => hxy (Subtype.ext h)), ?_⟩
      rw [card_subtype, filter_true_of_mem (fun w hw => hK'.2 hw), hcl.2]
    · intro K1 h1 K2 h2 heq
      rw [mem_coe] at h1 h2
      have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
      dsimp only at heq
      ext w
      constructor <;> intro hw
      · have hm : (⟨w, h1'.2 hw⟩ : Nv) ∈ K1.subtype (fun x => x ∈ Nv) := mem_subtype.mpr hw
        rw [heq] at hm; exact mem_subtype.mp hm
      · have hm : (⟨w, h2'.2 hw⟩ : Nv) ∈ K2.subtype (fun x => x ∈ Nv) := mem_subtype.mpr hw
        rw [← heq] at hm; exact mem_subtype.mp hm
  · have hsub : (G.cliqueFinset k).filter (fun K => ¬ K ⊆ Nv) ⊆
        (univ \ Nv).biUnion (fun u => (G.cliqueFinset k).filter (fun K => u ∈ K)) := by
      intro K hK
      simp only [mem_filter] at hK
      rw [subset_iff] at hK
      push Not at hK
      obtain ⟨u, huK, huNv⟩ := hK.2
      exact mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨mem_univ _, huNv⟩, mem_filter.mpr ⟨hK.1, huK⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le

lemma choose_mul_identities {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    (k : ℝ) * (r.choose k : ℝ) = (r : ℝ) * ((r - 1).choose (k - 1) : ℝ) ∧
    (k : ℝ) * ((r - 1).choose k : ℝ) = ((r - k : ℕ) : ℝ) * ((r - 1).choose (k - 1) : ℝ) := by
  constructor
  · have hnat := Nat.add_one_mul_choose_eq (r - 1) (k - 1)
    have h1 : r - 1 + 1 = r := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at hnat
    have hnat2 : k * r.choose k = r * (r - 1).choose (k - 1) := by linarith
    exact_mod_cast hnat2
  · by_cases hkeq : k = r
    · rw [hkeq, Nat.choose_eq_zero_of_lt (by omega : r - 1 < r), Nat.sub_self]
      simp
    · have hnat := Nat.choose_succ_right_eq (r - 1) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : r - 1 - (k - 1) = r - k := by omega
      rw [h1, h2] at hnat
      have hnat2 : k * (r - 1).choose k = (r - k) * (r - 1).choose (k - 1) := by linarith
      exact_mod_cast hnat2

lemma one_add_pow_le_lin {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ) :
    (1 + δ) ^ t ≤ 1 + ((2 : ℝ) ^ t - 1) * δ := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [pow_succ, pow_succ]
    calc (1 + δ) ^ t * (1 + δ) ≤ (1 + ((2 : ℝ) ^ t - 1) * δ) * (1 + δ) :=
          mul_le_mul_of_nonneg_right iht (by linarith)
      _ = 1 + (2 : ℝ) ^ t * δ + ((2 : ℝ) ^ t - 1) * (δ * δ) := by ring
      _ ≤ 1 + (2 : ℝ) ^ t * δ + ((2 : ℝ) ^ t - 1) * δ := by
          have h1t : (0 : ℝ) ≤ (2 : ℝ) ^ t - 1 := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
            linarith
          have hδsq : δ * δ ≤ δ := by nlinarith
          nlinarith
      _ = 1 + ((2 : ℝ) ^ t * 2 - 1) * δ := by ring

/-- Upper bound on the maximum clique degree `cliqueDeg G k u` in a `K_{r+1}`-free graph
with near-maximal `k`-cliques. -/
lemma max_cliqueDeg_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hk : 3 ≤ k) (hkr : k ≤ r) (hfree : G.CliqueFree (r + 1))
    (hM : 0 < Fintype.card V) {η : ℝ} (hη0 : 0 < η)
    (hη1 : (r : ℝ) ^ k * η ≤ 1)
    (hcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (Fintype.card V : ℝ) ^ k
      ≤ (G.cliqueFinset k).card) :
    let M : ℝ := Fintype.card V
    let δ1 : ℝ := Real.sqrt ((r : ℝ) ^ k * η)
    ∀ u : V, (cliqueDeg G k u : ℝ) ≤
      ((r - 1).choose (k - 1) : ℝ) * (M / (r : ℝ)) ^ (k - 1) * (1 + (2 : ℝ) ^ (k - 1) * δ1) := by
  intro M δ1
  have hr : 0 < r := by omega
  have hr1 : 0 < r - 1 := by omega
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  have hδ1_nn : 0 ≤ δ1 := Real.sqrt_nonneg _
  have hδ1_le1 : δ1 ≤ 1 := Real.sqrt_le_one.mpr hη1
  have hδ1_sq : δ1 ^ 2 = (r : ℝ) ^ k * η := Real.sq_sqrt (by positivity)
  have hchoose_pos : (0 : ℝ) < (r.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkr
  have hchoose_ge1 : (1 : ℝ) ≤ (r.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkr
  obtain ⟨hchoose_id, hchoose_id2⟩ := choose_mul_identities (by omega : 1 ≤ k) hkr
  have : Nonempty V := Fintype.card_pos_iff.mp hM
  obtain ⟨v, _, hv_max⟩ := exists_max_image (univ : Finset V) (cliqueDeg G k) univ_nonempty
  let Nv := G.neighborFinset v
  let Gv : SimpleGraph Nv := G.induce (Nv : Set V)
  have hGv_free : Gv.CliqueFree r := induce_neighborFinset_cliqueFree G v hfree
  let Δ : ℝ := G.degree v
  have hGv_k : ((Gv.cliqueFinset k).card : ℝ) ≤
      ((r - 1).choose k : ℝ) * (Δ / ((r - 1 : ℕ) : ℝ)) ^ k := by
    have hzy := zykov_clique_bound Gv hr1 (by omega : 2 ≤ k)
      (by rwa [Nat.sub_add_cancel hr] : Gv.CliqueFree ((r - 1) + 1))
    rwa [Fintype.card_coe, G.card_neighborFinset_eq_degree v] at hzy
  have hsum_out : (∑ u ∈ univ \ Nv, cliqueDeg G k u : ℝ) ≤
      (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (Δ / ((r - 1 : ℕ) : ℝ)) ^ (k - 1)) := by
    have h1 : ∑ u ∈ univ \ Nv, cliqueDeg G k u ≤ (univ \ Nv).card * cliqueDeg G k v := by
      calc ∑ u ∈ univ \ Nv, cliqueDeg G k u ≤ ∑ _u ∈ univ \ Nv, cliqueDeg G k v :=
            sum_le_sum fun u _ => hv_max u (mem_univ u)
        _ = (univ \ Nv).card * cliqueDeg G k v := by simp
    have hcard_out : ((univ \ Nv).card : ℝ) = M - Δ := by
      have hle : Nv.card ≤ (univ : Finset V).card := card_le_univ _
      rw [card_sdiff_of_subset (subset_univ _), Nat.cast_sub hle, card_univ,
        G.card_neighborFinset_eq_degree v]
    have h1R : (∑ u ∈ univ \ Nv, cliqueDeg G k u : ℝ) ≤ (M - Δ) * (cliqueDeg G k v : ℝ) := by
      rw [← hcard_out]; exact_mod_cast h1
    have hMΔ : 0 ≤ M - Δ := by rw [← hcard_out]; exact Nat.cast_nonneg _
    exact h1R.trans (mul_le_mul_of_nonneg_left (cliqueDeg_le_zykov G hk hkr hfree v) hMΔ)
  let z : ℝ := (r : ℝ) * Δ / (((r - 1 : ℕ) : ℝ) * M)
  have hz_nn : 0 ≤ z := by positivity
  have hcl_z : ((G.cliqueFinset k).card : ℝ) ≤
      ((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k *
        (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z)) := by
    have hcl_upper := cliques_le_induce_add_outside G k v
    have hclR : ((G.cliqueFinset k).card : ℝ) ≤
        ((r - 1).choose k : ℝ) * (Δ / ((r - 1 : ℕ) : ℝ)) ^ k
        + (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (Δ / ((r - 1 : ℕ) : ℝ)) ^ (k - 1)) := by
      have h1 : ((G.cliqueFinset k).card : ℝ) ≤
          ((Gv.cliqueFinset k).card : ℝ) + (∑ u ∈ univ \ Nv, cliqueDeg G k u : ℝ) := by
        exact_mod_cast hcl_upper
      linarith
    refine hclR.trans_eq ?_
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr1.ne'
    have hM_ne : M ≠ 0 := hMpos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hy : Δ / ((r - 1 : ℕ) : ℝ) = z * M / (r : ℝ) := by dsimp only [z]; field_simp
    have hΔ : Δ = ((r - 1 : ℕ) : ℝ) * (z * M / (r : ℝ)) := by dsimp only [z]; field_simp
    have hrk_cast : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub hkr
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hr
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ k by omega)
    have hpow_k : (z * M / (r : ℝ)) ^ k = (z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ)) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hMk : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hrk_pow : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * (r : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hy, hpow_k]
    have hmul_k : (k : ℝ) * (((r - 1).choose k : ℝ) * ((z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ))) +
        (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1))) =
        (k : ℝ) * (((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k *
          (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z))) := by
      calc (k : ℝ) * (((r - 1).choose k : ℝ) * ((z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ))) +
              (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1)))
          = ((k : ℝ) * ((r - 1).choose k : ℝ)) * ((z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ))) +
              (k : ℝ) * (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1)) := by ring
        _ = ((r - k : ℕ) : ℝ) * ((r - 1).choose (k - 1) : ℝ) *
              ((z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ))) +
              (k : ℝ) * (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1)) := by
            rw [hchoose_id2]
        _ = ((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1) *
              (((r : ℝ) - (k : ℝ)) * (z * M / (r : ℝ)) + (k : ℝ) * (M - ((r : ℝ) - 1) * (z * M / (r : ℝ)))) := by
            rw [hΔ, hrk_cast, hr1_cast]; ring
        _ = ((r - 1).choose (k - 1) : ℝ) * (z ^ (k - 1) * M ^ (k - 1) / (r : ℝ) ^ (k - 1)) *
              (M * ((k : ℝ) - ((k : ℝ) - 1) * z)) := by
            rw [div_pow, mul_pow]; field_simp; ring
        _ = ((r : ℝ) * ((r - 1).choose (k - 1) : ℝ)) / ((r : ℝ) ^ (k - 1) * (r : ℝ)) *
              (M ^ (k - 1) * M) * (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z)) := by
            rw [hk1_cast]; field_simp
        _ = (k : ℝ) * (((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k *
              (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z))) := by
            rw [← hchoose_id, ← hrk_pow, ← hMk]; ring
    exact mul_left_cancel₀ hk_ne hmul_k
  have h1z_sq : (1 - z) ^ 2 ≤ δ1 ^ 2 := by
    have hgap := poly_gap_ge_sq k (by omega) hz_nn
    have hMk_pos : 0 < M ^ k := pow_pos hMpos k
    have h1 : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * M ^ k ≤
        ((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k * (1 - (1 - z) ^ 2) := by
      calc ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * M ^ k
          ≤ (G.cliqueFinset k).card := hcl
        _ ≤ ((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k *
              (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z)) := hcl_z
        _ ≤ ((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k * (1 - (1 - z) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : ((r.choose k : ℝ) / (r : ℝ) ^ k) * (1 - z) ^ 2 ≤ η := by nlinarith
    have h3 : (1 - z) ^ 2 ≤ ((r : ℝ) ^ k / (r.choose k : ℝ)) * η := by
      have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hchoose_pos]
      have := mul_le_mul_of_nonneg_left h2 hrk_pos.le
      field_simp at this
      linarith
    calc (1 - z) ^ 2 ≤ ((r : ℝ) ^ k / (r.choose k : ℝ)) * η := h3
      _ ≤ (r : ℝ) ^ k * η := mul_le_mul_of_nonneg_right (div_le_self (by positivity) hchoose_ge1) hη0.le
      _ = δ1 ^ 2 := hδ1_sq.symm
  have hz_le : z ≤ 1 + δ1 := by
    have habs : |1 - z| ≤ δ1 := by
      rw [← sq_abs] at h1z_sq
      nlinarith [abs_nonneg (1 - z)]
    linarith [(abs_le.mp habs).1]
  have hdk_v_le : (cliqueDeg G k v : ℝ) ≤
      ((r - 1).choose (k - 1) : ℝ) * (M / (r : ℝ)) ^ (k - 1) * (1 + δ1) ^ (k - 1) := by
    have h1 := cliqueDeg_le_zykov G hk hkr hfree v
    have h2 : Δ / ((r - 1 : ℕ) : ℝ) = (M / (r : ℝ)) * z := by
      dsimp only [z, Δ]
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr1.ne'
      have hM_ne : M ≠ 0 := hMpos.ne'
      field_simp
    rw [h2, mul_pow, ← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_nn hz_le (k - 1)) (by positivity))
  intro u
  have h1 : (cliqueDeg G k u : ℝ) ≤ (cliqueDeg G k v : ℝ) := by
    exact_mod_cast hv_max u (mem_univ u)
  have h2 : (1 + δ1) ^ (k - 1) ≤ 1 + (2 : ℝ) ^ (k - 1) * δ1 := by
    have := one_add_pow_le_lin hδ1_nn hδ1_le1 (k - 1)
    nlinarith
  exact h1.trans (hdk_v_le.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))

lemma edges_ge_arith {r k : ℕ} (hr : 1 ≤ r) {M τ E Gc : ℝ}
    (hMpos : 0 < M) (hτ_nn : 0 ≤ τ) (hEnn : 0 ≤ E)
    (hGood_card : M - 2 * (r : ℝ) ^ k * τ * M ≤ Gc)
    (hsum_deg : Gc * ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M) ≤ 2 * E) :
    (((r - 1 : ℝ) / (2 * (r : ℝ))) - (2 * (r : ℝ) ^ k * τ + τ)) * M ^ 2 ≤ E := by
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hr
  have hrr : ((r - 1 : ℝ) / (r : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hrr_nn : 0 ≤ (r - 1 : ℝ) / (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    positivity
  by_cases hbig : 1 ≤ 2 * (r : ℝ) ^ k * τ + τ
  · have hneg : ((r - 1 : ℝ) / (2 * (r : ℝ))) - (2 * (r : ℝ) ^ k * τ + τ) ≤ 0 := by
      have : (r - 1 : ℝ) / (2 * (r : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)).trans hEnn
  · push Not at hbig
    have h1τ : 0 ≤ 1 - τ := by
      have : 0 ≤ 2 * (r : ℝ) ^ k * τ := by positivity
      linarith
    have hprod : 1 - (2 * (r : ℝ) ^ k * τ + τ) ≤ (1 - 2 * (r : ℝ) ^ k * τ) * (1 - τ) := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * (r : ℝ) ^ k * τ by positivity) hτ_nn]
    rw [hr1_cast] at hsum_deg
    have hstep1 : ((1 - 2 * (r : ℝ) ^ k * τ) * M) * (((r - 1 : ℝ) / (r : ℝ)) * (1 - τ) * M)
        ≤ 2 * E := by
      have hfactor : (1 - 2 * (r : ℝ) ^ k * τ) * M ≤ Gc := by linarith
      have hnn : 0 ≤ ((r - 1 : ℝ) / (r : ℝ)) * (1 - τ) * M := by positivity
      exact (mul_le_mul_of_nonneg_right hfactor hnn).trans hsum_deg
    have hstep2 : (((r - 1 : ℝ) / (r : ℝ)) * (1 - (2 * (r : ℝ) ^ k * τ + τ))) * M ^ 2
        ≤ ((1 - 2 * (r : ℝ) ^ k * τ) * M) * (((r - 1 : ℝ) / (r : ℝ)) * (1 - τ) * M) := by
      have : ((1 - 2 * (r : ℝ) ^ k * τ) * M) * (((r - 1 : ℝ) / (r : ℝ)) * (1 - τ) * M) =
          (((r - 1 : ℝ) / (r : ℝ)) * ((1 - 2 * (r : ℝ) ^ k * τ) * (1 - τ))) * M ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hrr_nn) (sq_nonneg M)
    have hstep3 : ((r - 1 : ℝ) / (r : ℝ) - 2 * (2 * (r : ℝ) ^ k * τ + τ)) * M ^ 2
        ≤ (((r - 1 : ℝ) / (r : ℝ)) * (1 - (2 * (r : ℝ) ^ k * τ + τ))) * M ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg M)
      nlinarith [show 0 ≤ 2 * (r : ℝ) ^ k * τ + τ by positivity]
    have hhalf : ((r - 1 : ℝ) / (2 * (r : ℝ))) - (2 * (r : ℝ) ^ k * τ + τ) =
        ((r - 1 : ℝ) / (r : ℝ) - 2 * (2 * (r : ℝ) ^ k * τ + τ)) / 2 := by ring
    rw [hhalf]
    linarith [hstep1, hstep2, hstep3]

/-- For a `K_{r+1}`-free graph `G` on `V` (`M = card V ≥ 1`) with `3 ≤ k ≤ r`,
if `#(G.cliqueFinset k) ≥ (C(r, k)/r^k - η) * M^k` with `0 < η`, then
`#G.edgeFinset ≥ ((r - 1)/(2*r) - (2 * r^k * τ + τ)) * M^2` where `τ = (r^k * η)^(1/4)`. -/
theorem edges_ge_of_cliques_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hk : 3 ≤ k) (hkr : k ≤ r) (hfree : G.CliqueFree (r + 1))
    (hM : 0 < Fintype.card V) {η : ℝ} (hη0 : 0 < η)
    (hη1 : (r : ℝ) ^ k * η ≤ 1)
    (hcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (Fintype.card V : ℝ) ^ k
      ≤ (G.cliqueFinset k).card) :
    let M : ℝ := Fintype.card V
    let δ1 : ℝ := Real.sqrt ((r : ℝ) ^ k * η)
    let τ : ℝ := Real.sqrt δ1
    (((r - 1 : ℝ) / (2 * (r : ℝ))) - (2 * (r : ℝ) ^ k * τ + τ)) * M ^ 2
      ≤ (G.edgeFinset.card : ℝ) := by
  intro M δ1 τ
  have hr : 0 < r := by omega
  have hr1 : 0 < r - 1 := by omega
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  have hδ1_nn : 0 ≤ δ1 := Real.sqrt_nonneg _
  have hδ1_le1 : δ1 ≤ 1 := Real.sqrt_le_one.mpr hη1
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ_sq : τ ^ 2 = δ1 := Real.sq_sqrt hδ1_nn
  have hδ1_sq : δ1 ^ 2 = (r : ℝ) ^ k * η := Real.sq_sqrt (by positivity)
  have hchoose_k1_pos : (0 : ℝ) < ((r - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ r - 1)
  obtain ⟨hchoose_id, _⟩ := choose_mul_identities (by omega : 1 ≤ k) hkr
  let T : ℝ := ((r - 1).choose (k - 1) : ℝ) * (M / (r : ℝ)) ^ (k - 1)
  have hT_pos : 0 < T := by positivity
  have hdk_upper : ∀ u : V, (cliqueDeg G k u : ℝ) ≤ T * (1 + (2 : ℝ) ^ (k - 1) * δ1) :=
    max_cliqueDeg_le G hk hkr hfree hM hη0 hη1 hcl
  have hsum_dk : (∑ u : V, (cliqueDeg G k u : ℝ)) = (k : ℝ) * ((G.cliqueFinset k).card : ℝ) := by
    exact_mod_cast sum_cliqueDeg G k
  have hsum_dk_ge : (T - (k : ℝ) * η * M ^ (k - 1)) * M ≤ ∑ u : V, (cliqueDeg G k u : ℝ) := by
    rw [hsum_dk]
    have h1 : (k : ℝ) * (((r.choose k : ℝ) / (r : ℝ) ^ k - η) * M ^ k) ≤
        (k : ℝ) * ((G.cliqueFinset k).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcl (by positivity)
    refine le_trans ?_ h1
    have hMk : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hrk : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * (r : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    dsimp only [T]
    rw [hMk, hrk, div_pow]
    have hterm : (k : ℝ) * ((r.choose k : ℝ) / ((r : ℝ) ^ (k - 1) * (r : ℝ))) =
        ((r - 1).choose (k - 1) : ℝ) / (r : ℝ) ^ (k - 1) := by
      field_simp; linarith [hchoose_id]
    exact le_of_eq (calc (((r - 1).choose (k - 1) : ℝ) * (M ^ (k - 1) / (r : ℝ) ^ (k - 1)) -
            (k : ℝ) * η * M ^ (k - 1)) * M
        = (((r - 1).choose (k - 1) : ℝ) / (r : ℝ) ^ (k - 1)) * (M ^ (k - 1) * M) -
            (k : ℝ) * η * (M ^ (k - 1) * M) := by ring
      _ = (k : ℝ) * ((r.choose k : ℝ) / ((r : ℝ) ^ (k - 1) * (r : ℝ))) * (M ^ (k - 1) * M) -
            (k : ℝ) * η * (M ^ (k - 1) * M) := by rw [← hterm]
      _ = (k : ℝ) * (((r.choose k : ℝ) / ((r : ℝ) ^ (k - 1) * (r : ℝ)) - η) * (M ^ (k - 1) * M)) := by
            ring)
  let Good := univ.filter (fun u : V => T * (1 - τ) ≤ (cliqueDeg G k u : ℝ))
  let Bad := univ \ Good
  have hBad_card : (Bad.card : ℝ) * (T * τ) ≤
      M * T * ((2 : ℝ) ^ (k - 1) * δ1) + (k : ℝ) * η * M ^ k := by
    have h1 : (Bad.card : ℝ) * (T * τ) ≤
        ∑ u ∈ Bad, (T * (1 + (2 : ℝ) ^ (k - 1) * δ1) - (cliqueDeg G k u : ℝ)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      simp only [Bad, Good, mem_sdiff, mem_univ, mem_filter, true_and, not_le] at hu
      have : 0 ≤ T * ((2 : ℝ) ^ (k - 1) * δ1) := by positivity
      linarith
    have h2 : ∑ u ∈ Bad, (T * (1 + (2 : ℝ) ^ (k - 1) * δ1) - (cliqueDeg G k u : ℝ)) ≤
        ∑ u : V, (T * (1 + (2 : ℝ) ^ (k - 1) * δ1) - (cliqueDeg G k u : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by linarith [hdk_upper u]
    have h3 : ∑ u : V, (T * (1 + (2 : ℝ) ^ (k - 1) * δ1) - (cliqueDeg G k u : ℝ)) =
        M * (T * (1 + (2 : ℝ) ^ (k - 1) * δ1)) - ∑ u : V, (cliqueDeg G k u : ℝ) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have hMk : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hMk]
    linarith [h1, h2, h3, hsum_dk_ge]
  have hBad_le : (Bad.card : ℝ) ≤ 2 * (r : ℝ) ^ k * τ * M := by
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hterm2 : (k : ℝ) * η * M ^ k ≤ (r : ℝ) ^ k * δ1 * (M * T) := by
      have hMk : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hT_ge : (M / (r : ℝ)) ^ (k - 1) ≤ T := by
        dsimp only [T]
        have h1 : (1 : ℝ) ≤ ((r - 1).choose (k - 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ r - 1)
        exact le_mul_of_one_le_left (by positivity) h1
      have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
      have hη_le : η ≤ δ1 / (r : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity)]
        calc η * (r : ℝ) ^ k = (r : ℝ) ^ k * η := by ring
          _ = δ1 ^ 2 := hδ1_sq.symm
          _ ≤ δ1 := by nlinarith
      have hMT : (M ^ k / (r : ℝ) ^ (k - 1)) ≤ M * T := by
        rw [div_pow] at hT_ge
        rw [hMk]
        calc M ^ (k - 1) * M / (r : ℝ) ^ (k - 1) = M * (M ^ (k - 1) / (r : ℝ) ^ (k - 1)) := by ring
          _ ≤ M * T := mul_le_mul_of_nonneg_left hT_ge hMpos.le
      calc (k : ℝ) * η * M ^ k ≤ (r : ℝ) * (δ1 / (r : ℝ) ^ k) * M ^ k := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hkrR hη_le hη0.le (by positivity)) (by positivity)
        _ = δ1 * (M ^ k / (r : ℝ) ^ (k - 1)) := by
            have hrk : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * (r : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hrk]; field_simp
        _ ≤ δ1 * (M * T) := mul_le_mul_of_nonneg_left hMT hδ1_nn
        _ ≤ (r : ℝ) ^ k * δ1 * (M * T) := by
            have hrk1 : (1 : ℝ) ≤ (r : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hr)
            nlinarith [mul_nonneg hδ1_nn (mul_nonneg hMpos.le hT_pos.le)]
    have h2k_le : (2 : ℝ) ^ (k - 1) ≤ (r : ℝ) ^ k := by
      have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      calc (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (r : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) h2r k
    have hcomb : (Bad.card : ℝ) * (T * τ) ≤ (2 * (r : ℝ) ^ k * δ1) * (M * T) := by
      calc (Bad.card : ℝ) * (T * τ)
          ≤ M * T * ((2 : ℝ) ^ (k - 1) * δ1) + (k : ℝ) * η * M ^ k := hBad_card
        _ ≤ M * T * ((r : ℝ) ^ k * δ1) + (r : ℝ) ^ k * δ1 * (M * T) := by
            have : M * T * ((2 : ℝ) ^ (k - 1) * δ1) ≤ M * T * ((r : ℝ) ^ k * δ1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2k_le hδ1_nn)
                (mul_nonneg hMpos.le hT_pos.le)
            linarith
        _ = (2 * (r : ℝ) ^ k * δ1) * (M * T) := by ring
    rw [← hτ_sq] at hcomb
    have hpos : 0 < T * τ := mul_pos hT_pos hτ_pos
    nlinarith
  have hdeg_good : ∀ u ∈ Good, (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M ≤ (G.degree u : ℝ) := by
    intro u hu
    simp only [Good, mem_filter, mem_univ, true_and] at hu
    by_cases hτ1 : 1 ≤ τ
    · have h1 : 1 - τ ≤ 0 := by linarith
      have h2 : (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
      exact (mul_nonpos_of_nonpos_of_nonneg h2 hMpos.le).trans (Nat.cast_nonneg _)
    · push Not at hτ1
      have h1 := hu.trans (cliqueDeg_le_zykov G hk hkr hfree u)
      dsimp only [T] at h1
      have h2 : (M / (r : ℝ)) ^ (k - 1) * (1 - τ) ≤
          ((G.degree u : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (k - 1) :=
        le_of_mul_le_mul_left (by linarith) hchoose_k1_pos
      have h3 : ((M / (r : ℝ)) * (1 - τ)) ^ (k - 1) ≤ (M / (r : ℝ)) ^ (k - 1) * (1 - τ) := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 - τ by linarith)
          (show (1 - τ : ℝ) ≤ 1 by linarith) (show 1 ≤ k - 1 by omega)
        simpa using this
      have h4 : (M / (r : ℝ)) * (1 - τ) ≤ (G.degree u : ℝ) / ((r - 1 : ℕ) : ℝ) := by
        have hpow := h3.trans h2
        by_contra hlt
        push Not at hlt
        have hlt' : ((G.degree u : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (k - 1) <
            ((M / (r : ℝ)) * (1 - τ)) ^ (k - 1) :=
          pow_lt_pow_left₀ hlt (by positivity) (by omega)
        linarith
      rw [le_div_iff₀ (by positivity)] at h4
      calc (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M
          = (M / (r : ℝ)) * (1 - τ) * ((r - 1 : ℕ) : ℝ) := by ring
        _ ≤ (G.degree u : ℝ) := h4
  have hGood_card : M - 2 * (r : ℝ) ^ k * τ * M ≤ (Good.card : ℝ) := by
    have hsum : Good.card + Bad.card = Fintype.card V := by
      have := card_sdiff_add_card_eq_card (subset_univ Good)
      simpa [Bad, add_comm] using this
    have hsumR : (Good.card : ℝ) + (Bad.card : ℝ) = M := by
      dsimp only [M]; exact_mod_cast hsum
    linarith
  have hsum_deg : (Good.card : ℝ) * ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M) ≤
      2 * (G.edgeFinset.card : ℝ) := by
    have h1 : ∑ u ∈ Good, (G.degree u : ℝ) ≤ ∑ u : V, (G.degree u : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    have h2 : ∑ u : V, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h3 : (Good.card : ℝ) * ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M) ≤
        ∑ u ∈ Good, (G.degree u : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hdeg_good
    linarith
  exact edges_ge_arith (by omega : 1 ≤ r) hMpos hτ_nn (Nat.cast_nonneg _) hGood_card hsum_deg

/-- If `F` is `(r+1)`-colorable and `G` contains a complete `(r+1)`-partite subgraph with each
part of size `≥ m`, then `ContainsCopy F G`. -/
lemma containsCopy_of_completeMultipartite {m n r : ℕ}
    {F : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (col : F.Coloring (Fin (r + 1)))
    (S : Fin (r + 1) → Finset (Fin n))
    (hcard : ∀ c, m ≤ (S c).card)
    (hadj : ∀ c1 c2, c1 ≠ c2 → ∀ u ∈ S c1, ∀ v ∈ S c2, G.Adj u v) :
    ContainsCopy F G := by
  classical
  -- Choose an injection `g c : Fin m ↪ Fin n` into `S c` for each color `c`
  have hex : ∀ c : Fin (r + 1), ∃ g : Fin m ↪ Fin n, ∀ i, g i ∈ S c := fun c => by
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (hcard c)
    let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hTcard)).symm
    exact ⟨⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h)⟩,
      fun i => hTsub (e i).prop⟩
  choose g hg using hex
  -- Disjointness across distinct parts follows from looplessness of G
  have hdisj : ∀ c1 c2, c1 ≠ c2 → ∀ u ∈ S c1, ∀ v ∈ S c2, u ≠ v := fun c1 c2 hne u hu v hv heq =>
    G.loopless.irrefl u (heq ▸ hadj c1 c2 hne u hu v hv)
  refine ⟨⟨fun i => g (col i) i, fun i j heq => ?_⟩, fun i j hij => ?_⟩
  · dsimp only at heq
    by_cases hc : col i = col j
    · rw [hc] at heq
      exact (g (col j)).injective heq
    · exact (hdisj (col i) (col j) hc _ (hg (col i) i) _ (hg (col j) j) heq).elim
  · exact hadj (col i) (col j) (col.valid hij) _ (hg (col i) i) _ (hg (col j) j)

/-- Key regularity lemma step: if `(U, V)` is `ε`-uniform with density `≥ d`, and `C ⊆ V` has
size `≥ ε * #V`, then fewer than `ε * #U` vertices in `U` have fewer than `(d - ε) * #C`
neighbors in `C`. -/
lemma card_bad_lt_of_isUniform {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε d : ℝ} (hε : 0 < ε) (hdpos : 0 < d) {U V C : Finset (Fin n)}
    (hunif : G.IsUniform ε U V) (hd : d ≤ (G.edgeDensity U V : ℝ))
    (hCV : C ⊆ V) (hCcard : (V.card : ℝ) * ε ≤ (C.card : ℝ)) :
    let Bad := U.filter (fun u => ((C.filter (G.Adj u)).card : ℝ) < (d - ε) * (C.card : ℝ))
    (Bad.card : ℝ) < (U.card : ℝ) * ε := by
  intro Bad
  by_contra hge
  push Not at hge
  have hBad_sub : Bad ⊆ U := filter_subset _ _
  have hunif_spec := hunif hBad_sub hCV hge hCcard
  have hU_pos : (0 : ℝ) < (Bad.card : ℝ) := by
    by_contra h0
    have hBad0 : Bad.card = 0 := by
      have : (Bad.card : ℝ) ≤ 0 := le_of_not_gt h0
      have : (Bad.card : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast this
    have hU0 : U.card = 0 := by
      have : (U.card : ℝ) * ε ≤ 0 := by simpa [hBad0] using hge
      have : (U.card : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left this hε
      have : (U.card : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast this
    have hUE : U = ∅ := card_eq_zero.mp hU0
    rw [hUE] at hd
    simp only [SimpleGraph.edgeDensity, Rel.edgeDensity_empty_left, Rat.cast_zero] at hd
    linarith
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by
    by_contra h0
    have hC0 : C.card = 0 := by
      have : (C.card : ℝ) ≤ 0 := le_of_not_gt h0
      have : (C.card : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast this
    have hBad_empty : Bad = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro u hu
      have hlt := (mem_filter.mp hu).2
      rw [hC0] at hlt
      simp at hlt
      linarith [Nat.cast_nonneg (α := ℝ) (C.filter (G.Adj u)).card]
    rw [hBad_empty, card_empty, Nat.cast_zero] at hU_pos
    exact lt_irrefl 0 hU_pos
  -- Upper bound G.edgeDensity Bad C < d - ε
  have hinter_lt : ((G.interedges Bad C).card : ℝ) < (d - ε) * (Bad.card : ℝ) * (C.card : ℝ) := by
    have hsum_eq : (G.interedges Bad C).card = ∑ u ∈ Bad, (C.filter (G.Adj u)).card := by
      unfold SimpleGraph.interedges Rel.interedges
      rw [card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [card_eq_sum_ones, ← sum_filter]
    have hsumR : ((G.interedges Bad C).card : ℝ) = ∑ u ∈ Bad, ((C.filter (G.Adj u)).card : ℝ) := by
      exact_mod_cast hsum_eq
    rw [hsumR]
    have hne : Bad.Nonempty := card_pos.mp (by exact_mod_cast hU_pos)
    calc ∑ u ∈ Bad, ((C.filter (G.Adj u)).card : ℝ)
        < ∑ _u ∈ Bad, ((d - ε) * (C.card : ℝ)) :=
          sum_lt_sum_of_nonempty hne fun u hu => (mem_filter.mp hu).2
      _ = (d - ε) * (Bad.card : ℝ) * (C.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hdens_lt : (G.edgeDensity Bad C : ℝ) < d - ε := by
    rw [SimpleGraph.edgeDensity, Rel.edgeDensity, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast]
    rw [div_lt_iff₀ (mul_pos hU_pos hC_pos)]
    change ((G.interedges Bad C).card : ℝ) < (d - ε) * ((Bad.card : ℝ) * (C.card : ℝ))
    linarith
  have hdens_gt : d - ε < (G.edgeDensity Bad C : ℝ) := by
    have := (abs_lt.mp hunif_spec).1
    linarith
  linarith

/-- Greedy blow-up embedding into an `(r+1)`-clique of `ε`-uniform dense pairs! -/
lemma regularity_blowup_embedding {n r m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε d : ℝ} (hε : 0 < ε) (hεd : 2 * ε ≤ d) (hd1 : d ≤ 1)
    (U : Fin (r + 1) → Finset (Fin n)) {s : ℕ}
    (hUcard : ∀ i, s ≤ (U i).card)
    (hunif : ∀ i j, i ≠ j → G.IsUniform ε (U i) (U j))
    (hdens : ∀ i j, i ≠ j → d ≤ (G.edgeDensity (U i) (U j) : ℝ))
    (hpow : ε ≤ (d - ε) ^ ((r + 1) * m))
    (hs : (m : ℝ) < ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * (s : ℝ)) :
    ∃ S : Fin (r + 1) → Finset (Fin n),
      (∀ i, S i ⊆ U i) ∧ (∀ i, (S i).card = m) ∧
      (∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, G.Adj u v) := by
  have hdε_pos : 0 < d - ε := by linarith
  have hdε_le1 : d - ε ≤ 1 := by linarith
  -- Build by induction on total embedded vertices `t ≤ (r + 1) * m`
  have hstep : ∀ t : ℕ, t ≤ (r + 1) * m →
      ∃ A : Fin (r + 1) → Finset (Fin n),
        (∀ i, A i ⊆ U i) ∧
        (∀ i, (A i).card ≤ m) ∧
        (∑ i : Fin (r + 1), (A i).card = t) ∧
        (∀ i j, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v) ∧
        (∀ i, ((d - ε) ^ t * ((U i).card : ℝ)) ≤
          (((U i).filter (fun u => ∀ j, j ≠ i → ∀ v ∈ A j, G.Adj u v)).card : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => empty_subset _, fun _ => Nat.zero_le _, by simp,
        fun _ _ _ _ hu => (notMem_empty _ hu).elim, fun i => ?_⟩
      simp
    | succ t ih =>
      intro ht
      obtain ⟨A, hAU, hAm, hAsum, hAadj, hAcand⟩ := ih (by omega)
      -- Pick a part i₀ with (A i₀).card < m
      have hex_i0 : ∃ i₀ : Fin (r + 1), (A i₀).card < m := by
        by_contra hall
        push Not at hall
        have : (r + 1) * m ≤ ∑ i : Fin (r + 1), (A i).card := by
          calc (r + 1) * m = ∑ _i : Fin (r + 1), m := by simp
            _ ≤ ∑ i : Fin (r + 1), (A i).card := sum_le_sum fun i _ => hall i
        omega
      obtain ⟨i₀, hi₀⟩ := hex_i0
      let C : Fin (r + 1) → Finset (Fin n) := fun i =>
        (U i).filter (fun u => ∀ j, j ≠ i → ∀ v ∈ A j, G.Adj u v)
      -- For each j ≠ i₀, define Bad j ⊆ U i₀
      let Bad : Fin (r + 1) → Finset (Fin n) := fun j =>
        (U i₀).filter (fun u => (((C j).filter (G.Adj u)).card : ℝ) < (d - ε) * ((C j).card : ℝ))
      have hBad_lt : ∀ j : Fin (r + 1), j ≠ i₀ → ((Bad j).card : ℝ) < ((U i₀).card : ℝ) * ε := by
        intro j hji
        have hCj_sub : C j ⊆ U j := filter_subset _ _
        have hCj_card : ((U j).card : ℝ) * ε ≤ ((C j).card : ℝ) := by
          have hpow_mono : ε ≤ (d - ε) ^ t :=
            hpow.trans (pow_le_pow_of_le_one hdε_pos.le hdε_le1 (by omega))
          calc ((U j).card : ℝ) * ε ≤ ((U j).card : ℝ) * (d - ε) ^ t :=
                mul_le_mul_of_nonneg_left hpow_mono (Nat.cast_nonneg _)
            _ = (d - ε) ^ t * ((U j).card : ℝ) := by ring
            _ ≤ ((C j).card : ℝ) := hAcand j
        exact card_bad_lt_of_isUniform G hε (by linarith) (hunif i₀ j hji.symm) (hdens i₀ j hji.symm)
          hCj_sub hCj_card
      let AllBad : Finset (Fin n) := (univ.erase i₀).biUnion Bad
      have hAllBad_le : (AllBad.card : ℝ) ≤ (r : ℝ) * ((U i₀).card : ℝ) * ε := by
        have h1 : (AllBad.card : ℝ) ≤ ∑ j ∈ univ.erase i₀, ((Bad j).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        have h2 : ∑ j ∈ univ.erase i₀, ((Bad j).card : ℝ) ≤
            ∑ _j ∈ univ.erase i₀, (((U i₀).card : ℝ) * ε) :=
          sum_le_sum fun j hj => (hBad_lt j (ne_of_mem_erase hj)).le
        have h3 : (univ.erase i₀).card = r := by
          rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]; omega
        rw [sum_const, h3, nsmul_eq_mul] at h2
        linarith
      -- Show C i₀ \ (A i₀ ∪ AllBad) is nonempty!
      have hgood_ne : (C i₀ \ (A i₀ ∪ AllBad)).Nonempty := by
        rw [← card_pos]
        by_contra h0
        have hle0 : (C i₀ \ (A i₀ ∪ AllBad)).card = 0 := by omega
        have hsub : C i₀ ⊆ A i₀ ∪ AllBad := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hle0)
        have hcard_le : ((C i₀).card : ℝ) ≤ ((A i₀).card : ℝ) + (AllBad.card : ℝ) := by
          have : (C i₀).card ≤ (A i₀).card + AllBad.card :=
            (card_le_card hsub).trans (card_union_le _ _)
          exact_mod_cast this
        have hpow_mono : (d - ε) ^ ((r + 1) * m) ≤ (d - ε) ^ t :=
          pow_le_pow_of_le_one hdε_pos.le hdε_le1 (by omega)
        have hAi0_le : ((A i₀).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm i₀
        have hs_le : (s : ℝ) ≤ ((U i₀).card : ℝ) := by exact_mod_cast hUcard i₀
        have hcoef_pos : 0 ≤ (d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε := by
          by_contra hneg
          push Not at hneg
          have : ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * (s : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hbig : (m : ℝ) < ((d - ε) ^ t - (r : ℝ) * ε) * ((U i₀).card : ℝ) := by
          calc (m : ℝ) < ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * (s : ℝ) := hs
            _ ≤ ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * ((U i₀).card : ℝ) :=
                mul_le_mul_of_nonneg_left hs_le hcoef_pos
            _ ≤ ((d - ε) ^ t - (r : ℝ) * ε) * ((U i₀).card : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have hCi0 := hAcand i₀
        linarith
      obtain ⟨u, hu⟩ := hgood_ne
      rw [mem_sdiff, mem_union, not_or] at hu
      obtain ⟨huC, huA, huBad⟩ := hu
      have huU : u ∈ U i₀ := (mem_filter.mp huC).1
      have huAdj : ∀ j, j ≠ i₀ → ∀ v ∈ A j, G.Adj u v := (mem_filter.mp huC).2
      let A' : Fin (r + 1) → Finset (Fin n) := fun i => if i = i₀ then insert u (A i₀) else A i
      refine ⟨A', ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [A']; split_ifs with h
        · rw [h]; exact insert_subset huU (hAU i₀)
        · exact hAU i
      · intro i; dsimp only [A']; split_ifs with h
        · rw [card_insert_of_notMem huA]; omega
        · exact hAm i
      · have h1 : ∑ i : Fin (r + 1), (A' i).card =
            (A' i₀).card + ∑ i ∈ univ.erase i₀, (A' i).card :=
          (add_sum_erase _ _ (mem_univ i₀)).symm
        have h2 : ∑ i : Fin (r + 1), (A i).card =
            (A i₀).card + ∑ i ∈ univ.erase i₀, (A i).card :=
          (add_sum_erase _ _ (mem_univ i₀)).symm
        have h3 : ∑ i ∈ univ.erase i₀, (A' i).card = ∑ i ∈ univ.erase i₀, (A i).card :=
          sum_congr rfl fun i hi => by simp [A', ne_of_mem_erase hi]
        rw [h1, h3]
        simp only [A', ↓reduceIte, card_insert_of_notMem huA]
        omega
      · intro i j hij a ha b hb
        dsimp only [A'] at ha hb
        by_cases hi : i = i₀
        · rw [hi] at hij ha
          simp only [↓reduceIte, if_neg hij.symm] at ha hb
          rcases mem_insert.mp ha with rfl | ha'
          · exact huAdj j hij.symm b hb
          · exact hAadj i₀ j hij a ha' b hb
        · by_cases hj : j = i₀
          · rw [hj] at hij hb
            simp only [if_neg hi, ↓reduceIte] at ha hb
            rcases mem_insert.mp hb with rfl | hb'
            · exact (huAdj i hi a ha).symm
            · exact hAadj i i₀ hij a ha b hb'
          · simp only [if_neg hi, if_neg hj] at ha hb
            exact hAadj i j hij a ha b hb
      · intro i
        by_cases hi : i = i₀
        · rw [hi]
          have hCeq : (U i₀).filter (fun w => ∀ j, j ≠ i₀ → ∀ v ∈ A' j, G.Adj w v) = C i₀ := by
            ext w
            simp only [C, mem_filter]
            refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hji => ?_
            simp [A', hji]
          rw [hCeq, pow_succ]
          calc (d - ε) ^ t * (d - ε) * ((U i₀).card : ℝ)
              ≤ (d - ε) ^ t * 1 * ((U i₀).card : ℝ) := by
                have : (d - ε) ^ t * (d - ε) ≤ (d - ε) ^ t * 1 :=
                  mul_le_mul_of_nonneg_left hdε_le1 (by positivity)
                exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
            _ = (d - ε) ^ t * ((U i₀).card : ℝ) := by ring
            _ ≤ ((C i₀).card : ℝ) := hAcand i₀
        · -- For i ≠ i₀, the new candidate set equals (C i).filter (G.Adj u)!
          have hCeq : (U i).filter (fun w => ∀ j, j ≠ i → ∀ v ∈ A' j, G.Adj w v) =
              (C i).filter (G.Adj u) := by
            ext w
            simp only [C, mem_filter]
            constructor
            · rintro ⟨hwU, hwA'⟩
              refine ⟨⟨hwU, fun j hji v hv => hwA' j hji v ?_⟩, ?_⟩
              · dsimp only [A']; split_ifs with h
                · rw [h] at hv; exact mem_insert_of_mem hv
                · exact hv
              · exact (hwA' i₀ (Ne.symm hi) u (by simp [A'])).symm
            · rintro ⟨⟨hwU, hwA⟩, hwu⟩
              refine ⟨hwU, fun j hji v hv => ?_⟩
              dsimp only [A'] at hv
              split_ifs at hv with h
              · rw [h] at hji
                rcases mem_insert.mp hv with rfl | hv'
                · exact hwu.symm
                · exact hwA i₀ hji v hv'
              · exact hwA j hji v hv
          rw [hCeq]
          have hu_not_Bad : u ∉ Bad i := fun h =>
            huBad (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, h⟩)
          have hdeg_ge : (d - ε) * ((C i).card : ℝ) ≤ (((C i).filter (G.Adj u)).card : ℝ) := by
            by_contra hlt
            push Not at hlt
            exact hu_not_Bad (mem_filter.mpr ⟨huU, hlt⟩)
          calc (d - ε) ^ (t + 1) * ((U i).card : ℝ)
              = (d - ε) * ((d - ε) ^ t * ((U i).card : ℝ)) := by rw [pow_succ]; ring
            _ ≤ (d - ε) * ((C i).card : ℝ) := mul_le_mul_of_nonneg_left (hAcand i) hdε_pos.le
            _ ≤ (((C i).filter (G.Adj u)).card : ℝ) := hdeg_ge
  obtain ⟨A, hAU, hAm, hAsum, hAadj, _⟩ := hstep ((r + 1) * m) le_rfl
  refine ⟨A, hAU, ?_, hAadj⟩
  intro i
  by_contra hne
  have hlt : (A i).card < m := lt_of_le_of_ne (hAm i) hne
  have hsum_lt : ∑ j : Fin (r + 1), (A j).card < ∑ _j : Fin (r + 1), m :=
    sum_lt_sum (fun j _ => hAm j) ⟨i, mem_univ i, hlt⟩
  simp at hsum_lt
  omega

/-- The reduced graph on the parts of a partition `P`: two distinct parts are adjacent iff they
are `ε`-uniform and have edge density `≥ d`. -/
def reducedGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset (Fin n))) (ε d : ℝ) : SimpleGraph P.parts where
  Adj U V := U ≠ V ∧ G.IsUniform ε U.val V.val ∧ d ≤ (G.edgeDensity U.val V.val : ℝ)
  symm := ⟨fun _ _ ⟨hne, hu, hd⟩ =>
    ⟨hne.symm, hu.symm, by rwa [SimpleGraph.edgeDensity_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩

noncomputable instance reducedGraph.decidableRel {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (P : Finpartition (univ : Finset (Fin n))) (ε d : ℝ) :
    DecidableRel (reducedGraph G P ε d).Adj :=
  Classical.decRel _

/-- If `G` is `F`-free (where `F` is `(r+1)`-colorable), then the reduced graph is `K_{r+1}`-free
whenever each part of `P` is large enough. -/
lemma reducedGraph_cliqueFree {n m r : ℕ}
    {F : SimpleGraph (Fin m)} (col : F.Coloring (Fin (r + 1)))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : ¬ ContainsCopy F G)
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    {ε d : ℝ} (hε : 0 < ε) (hεd : 2 * ε ≤ d) (hd1 : d ≤ 1)
    (hpow : ε ≤ (d - ε) ^ ((r + 1) * m))
    (hsize : (m : ℝ) < ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * ((n / P.parts.card : ℕ) : ℝ)) :
    (reducedGraph G P ε d).CliqueFree (r + 1) := by
  intro K hK
  let e : Fin (r + 1) ≃ K := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hK.2)).symm
  let U : Fin (r + 1) → Finset (Fin n) := fun i => (e i).val.val
  have hUcard : ∀ i, n / P.parts.card ≤ (U i).card := fun i => by
    simpa [U] using hP.average_le_card_part (e i).val.prop
  have hUadj : ∀ i j, i ≠ j → G.IsUniform ε (U i) (U j) ∧ d ≤ (G.edgeDensity (U i) (U j) : ℝ) := by
    intro i j hij
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    have hadj : (reducedGraph G P ε d).Adj (e i).val (e j).val := hK.1 (e i).prop (e j).prop hne
    exact ⟨hadj.2.1, hadj.2.2⟩
  obtain ⟨S, _, hScard, hSadj⟩ := regularity_blowup_embedding G hε hεd hd1 U hUcard
    (fun i j hij => (hUadj i j hij).1) (fun i j hij => (hUadj i j hij).2) hpow hsize
  exact hfree (containsCopy_of_completeMultipartite col S (fun c => (hScard c).ge) hSadj)

/-- Upper bound on the number of ordered adjacent pairs in `G` that are NOT in `regularityReduced P ε d`. -/
lemma card_unreduced_adj_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (hUnif : P.IsUniform G ε)
    (hl : 1 ≤ P.parts.card) (hn : P.parts.card ≤ n) :
    let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      G.Adj p.1 p.2 ∧ ¬ (G.regularityReduced P ε d).Adj p.1 p.2)
    (Bad.card : ℝ) ≤ (4 / (P.parts.card : ℝ) + 4 * ε + 4 * d) * (n : ℝ) ^ 2 := by
  intro Bad
  have hsub : Bad ⊆ (P.nonUniforms G ε).biUnion (fun UV => UV.1 ×ˢ UV.2) ∪
      P.parts.biUnion offDiag ∪
      (P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2) := by
    rintro ⟨x, y⟩ hxy
    simp only [Bad, mem_filter, mem_product, mem_univ, true_and,
      SimpleGraph.regularityReduced_adj, not_and, not_exists, not_le] at hxy
    obtain ⟨hadj, hnot⟩ := hxy
    replace hnot := hnot hadj
    obtain ⟨U, hU, hx⟩ := P.exists_mem (mem_univ x)
    obtain ⟨V, hV, hy⟩ := P.exists_mem (mem_univ y)
    simp only [mem_union, mem_biUnion, mem_product, mem_offDiag, SimpleGraph.mem_interedges_iff]
    obtain rfl | hUV := eq_or_ne U V
    · exact Or.inl (Or.inr ⟨U, hU, hx, hy, G.ne_of_adj hadj⟩)
    · by_cases hu : G.IsUniform ε U V
      · exact Or.inr ⟨(U, V), by rw [Finpartition.mk_mem_sparsePairs]; exact ⟨hU, hV, hUV, hnot U hU V hV hx hy hUV hu⟩, hx, hy, hadj⟩
      · exact Or.inl (Or.inl ⟨(U, V), by rw [Finpartition.mk_mem_nonUniforms]; exact ⟨hU, hV, hUV, hu⟩, hx, hy⟩)
  have h1 : (Bad.card : ℝ) ≤
      (((P.nonUniforms G ε).biUnion (fun UV => UV.1 ×ˢ UV.2)).card : ℝ) +
      ((P.parts.biUnion offDiag).card : ℝ) +
      (((P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2)).card : ℝ) := by
    have hnat : Bad.card ≤
        ((P.nonUniforms G ε).biUnion (fun UV => UV.1 ×ˢ UV.2)).card +
        (P.parts.biUnion offDiag).card +
        ((P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2)).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast hnat
  have hn_pos : 0 < n := lt_of_lt_of_le hl hn
  have hA_ne : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by simpa using hn_pos)
  have hterm1 : (((P.nonUniforms G ε).biUnion (fun UV => UV.1 ×ˢ UV.2)).card : ℝ) ≤
      4 * ε * (n : ℝ) ^ 2 := by
    have := hP.sum_nonUniforms_lt hA_ne hε hUnif
    simpa [card_univ, Fintype.card_fin] using this.le
  have hterm2 : ((P.parts.biUnion offDiag).card : ℝ) ≤ (4 / (P.parts.card : ℝ)) * (n : ℝ) ^ 2 := by
    have h0 := hP.card_biUnion_offDiag_le' (𝕜 := ℝ)
    simp only [card_univ, Fintype.card_fin] at h0
    have hMn : (P.parts.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hMpos : (0 : ℝ) < (P.parts.card : ℝ) := by positivity
    calc ((P.parts.biUnion offDiag).card : ℝ)
        ≤ (n : ℝ) * ((n : ℝ) + (P.parts.card : ℝ)) / (P.parts.card : ℝ) := h0
      _ ≤ (n : ℝ) * ((n : ℝ) + (n : ℝ)) / (P.parts.card : ℝ) := by gcongr
      _ ≤ (4 / (P.parts.card : ℝ)) * (n : ℝ) ^ 2 := by
          have : (n : ℝ) * ((n : ℝ) + (n : ℝ)) / (P.parts.card : ℝ) =
              (2 / (P.parts.card : ℝ)) * (n : ℝ) ^ 2 := by ring
          rw [this]
          have : (2 / (P.parts.card : ℝ)) ≤ 4 / (P.parts.card : ℝ) := by gcongr; norm_num
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hterm3 : (((P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2)).card : ℝ) ≤
      4 * d * (n : ℝ) ^ 2 := by
    have := hP.card_interedges_sparsePairs_le (G := G) hd
    simpa [card_univ, Fintype.card_fin] using this
  linarith

/-- Upper bound on `#(G.cliqueFinset k)` via the reduced graph `R` and unreduced pairs `Bad`. -/
lemma card_cliques_le_reduced {n k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition) (ε d : ℝ) :
    let R := reducedGraph G P ε d
    let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      G.Adj p.1 p.2 ∧ ¬ (G.regularityReduced P ε d).Adj p.1 p.2)
    (G.cliqueFinset k).card ≤
      (R.cliqueFinset k).card * (n / P.parts.card + 1) ^ k + Bad.card * n ^ (k - 2) := by
  classical
  intro R Bad
  let GoodCl := (G.cliqueFinset k).filter (fun K =>
    ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G.regularityReduced P ε d).Adj x y)
  let BadCl := (G.cliqueFinset k).filter (fun K =>
    ¬ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G.regularityReduced P ε d).Adj x y)
  have hsplit : G.cliqueFinset k = GoodCl ∪ BadCl := by
    ext K; simp only [GoodCl, BadCl, mem_union, mem_filter]; tauto
  rw [hsplit]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · -- Each K ∈ GoodCl maps to a k-clique Q ∈ R.cliqueFinset k via part(v)
    let partOf (v : Fin n) : P.parts :=
      ⟨P.part v, P.part_mem.mpr (mem_univ v)⟩
    have hmem_part : ∀ v : Fin n, v ∈ (partOf v).val := fun v => P.mem_part (mem_univ v)
    have hpart_unique : ∀ v : Fin n, ∀ U ∈ P.parts, v ∈ U → U = (partOf v).val := by
      intro v U hU hv
      exact P.eq_of_mem_parts hU (P.part_mem.mpr (mem_univ v)) hv (P.mem_part (mem_univ v))
    -- Fiber over each Q ∈ R.cliqueFinset k has size ≤ (n / M + 1)^k
    have hGood_sub : GoodCl ⊆ (R.cliqueFinset k).biUnion
        (fun Q => GoodCl.filter (fun K => K.image partOf = Q)) := by
      intro K hK
      have hK' := mem_filter.mp hK
      have hcl := mem_cliqueFinset_iff.mp hK'.1
      refine mem_biUnion.mpr ⟨K.image partOf, ?_, mem_filter.mpr ⟨hK, rfl⟩⟩
      rw [mem_cliqueFinset_iff]
      have hinj : Set.InjOn partOf (K : Set (Fin n)) := by
        intro x hx y hy hxy
        by_contra hne
        have hred := hK'.2 x hx y hy hne
        obtain ⟨_, U, hU, V, hV, hxU, hyV, hUV, _, _⟩ := hred
        have h1 := hpart_unique x U hU hxU
        have h2 := hpart_unique y V hV hyV
        exact hUV (h1.trans ((congrArg Subtype.val hxy).trans h2.symm))
      refine ⟨?_, ?_⟩
      · intro U hU V hV hUV
        rw [mem_coe, mem_image] at hU hV
        obtain ⟨x, hx, rfl⟩ := hU
        obtain ⟨y, hy, rfl⟩ := hV
        have hxy : x ≠ y := fun h => hUV (congrArg partOf h)
        have hred := hK'.2 x hx y hy hxy
        obtain ⟨_, U', hU', V', hV', hxU', hyV', _, hunif, hdens⟩ := hred
        have h1 := hpart_unique x U' hU' hxU'
        have h2 := hpart_unique y V' hV' hyV'
        exact show R.Adj (partOf x) (partOf y) from ⟨hUV, h1 ▸ h2 ▸ hunif, h1 ▸ h2 ▸ hdens⟩
      · rw [card_image_of_injOn hinj, hcl.2]
    calc GoodCl.card
        ≤ ∑ Q ∈ R.cliqueFinset k, (GoodCl.filter (fun K => K.image partOf = Q)).card :=
          (card_le_card hGood_sub).trans card_biUnion_le
      _ ≤ ∑ _Q ∈ R.cliqueFinset k, (n / P.parts.card + 1) ^ k := by
          refine sum_le_sum fun Q hQ => ?_
          have hQcard : Q.card = k := (mem_cliqueFinset_iff.mp hQ).2
          -- Every K in the fiber picks 1 vertex from each U ∈ Q!
          let piSet : Finset (∀ U : P.parts, U ∈ Q → Fin n) := Q.pi (fun U => U.val)
          have hfiber_le : (GoodCl.filter (fun K => K.image partOf = Q)).card ≤ piSet.card := by
            -- Inject K into Q.pi by picking the unique vertex of K in U!
            have hex : ∀ K ∈ GoodCl.filter (fun K => K.image partOf = Q),
                ∀ U ∈ Q, ∃ x ∈ K, partOf x = U := fun K hK U hU => by
              have himg := (mem_filter.mp hK).2
              rw [← himg] at hU
              exact mem_image.mp hU
            let toPi : Finset (Fin n) → (∀ U : P.parts, U ∈ Q → Fin n) := fun K U hU =>
              if h : ∃ x ∈ K, partOf x = U then h.choose else ⟨0, by
                have hQne : Q.Nonempty := card_pos.mp (by omega)
                obtain ⟨U0, hU0⟩ := hQne
                have hU0ne := P.nonempty_of_mem_parts U0.prop
                obtain ⟨v, _⟩ := hU0ne
                exact Nat.zero_lt_of_lt v.isLt⟩
            refine card_le_card_of_injOn toPi ?_ ?_
            · intro K hK
              rw [mem_coe] at hK ⊢
              rw [mem_pi]
              intro U hU
              have h := hex K hK U hU
              dsimp only [toPi]
              rw [dif_pos h]
              have hspec := h.choose_spec
              have hm := hmem_part h.choose
              rwa [hspec.2] at hm
            · intro K1 h1 K2 h2 heq
              rw [mem_coe] at h1 h2
              have hK1 := mem_filter.mp h1; have hK2 := mem_filter.mp h2
              have hcl1 := (mem_cliqueFinset_iff.mp (mem_filter.mp hK1.1).1).2
              have hcl2 := (mem_cliqueFinset_iff.mp (mem_filter.mp hK2.1).1).2
              -- Each U ∈ Q contains at most one vertex of K1 (since #K1 = #Q = #(K1.image partOf))
              have hinj1 : Set.InjOn partOf (K1 : Set (Fin n)) :=
                injOn_of_card_image_eq (by rw [hK1.2, hQcard, hcl1])
              have hinj2 : Set.InjOn partOf (K2 : Set (Fin n)) :=
                injOn_of_card_image_eq (by rw [hK2.2, hQcard, hcl2])
              ext x
              constructor <;> intro hx
              · have hU : partOf x ∈ Q := hK1.2 ▸ mem_image_of_mem partOf hx
                have he1 := hex K1 h1 (partOf x) hU
                have he2 := hex K2 h2 (partOf x) hU
                have hfun := congrFun (congrFun heq (partOf x)) hU
                dsimp only [toPi] at hfun
                rw [dif_pos he1, dif_pos he2] at hfun
                have hx1 : he1.choose = x := hinj1 he1.choose_spec.1 hx he1.choose_spec.2
                rw [← hx1, hfun]
                exact he2.choose_spec.1
              · have hU : partOf x ∈ Q := hK2.2 ▸ mem_image_of_mem partOf hx
                have he1 := hex K1 h1 (partOf x) hU
                have he2 := hex K2 h2 (partOf x) hU
                have hfun := congrFun (congrFun heq (partOf x)) hU
                dsimp only [toPi] at hfun
                rw [dif_pos he1, dif_pos he2] at hfun
                have hx2 : he2.choose = x := hinj2 he2.choose_spec.1 hx he2.choose_spec.2
                rw [← hx2, ← hfun]
                exact he1.choose_spec.1
          calc (GoodCl.filter (fun K => K.image partOf = Q)).card
              ≤ piSet.card := hfiber_le
            _ = ∏ U ∈ Q, U.val.card := card_pi Q (fun U => U.val)
            _ ≤ ∏ _U ∈ Q, (n / P.parts.card + 1) := by
                refine prod_le_prod' fun U _ => ?_
                simpa [card_univ, Fintype.card_fin] using hP.card_part_le_average_add_one U.prop
            _ = (n / P.parts.card + 1) ^ k := by rw [prod_const, hQcard]
      _ = (R.cliqueFinset k).card * (n / P.parts.card + 1) ^ k := by rw [sum_const, smul_eq_mul]
  · -- Each K ∈ BadCl contains some pair (x, y) ∈ Bad, plus k - 2 other vertices
    have hBad_sub : BadCl ⊆ Bad.biUnion
        (fun p => ((univ : Finset (Fin n)).powersetCard (k - 2)).image
          (fun T => insert p.1 (insert p.2 T))) := by
      intro K hK
      have hK' := mem_filter.mp hK
      have hcl := mem_cliqueFinset_iff.mp hK'.1
      have hnot := hK'.2
      push Not at hnot
      obtain ⟨x, hx, y, hy, hxy, hnotred⟩ := hnot
      refine mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, hcl.1 hx hy hxy, hnotred⟩
      · refine mem_image.mpr ⟨(K.erase x).erase y, ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          have hy_ex : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
          rw [card_erase_of_mem hy_ex, card_erase_of_mem hx, hcl.2]; omega
        · have hy_ex : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
          rw [insert_erase hy_ex, insert_erase hx]
    calc BadCl.card
        ≤ ∑ p ∈ Bad, (((univ : Finset (Fin n)).powersetCard (k - 2)).image
            (fun T => insert p.1 (insert p.2 T))).card :=
          (card_le_card hBad_sub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ Bad, n ^ (k - 2) := by
          refine sum_le_sum fun _ _ => card_image_le.trans ?_
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow n (k - 2)
      _ = Bad.card * n ^ (k - 2) := by rw [sum_const, smul_eq_mul]

/-- Number of transversal `k`-sets across a pairwise disjoint family `A : Fin r → Finset V`
equals `∑_{I ∈ univ.powersetCard k} ∏_{i ∈ I} (A i).card`. -/
lemma card_transversal_sets {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ}
    (A : Fin r → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcov : ∀ v : V, ∃ i : Fin r, v ∈ A i) :
    ((univ.powersetCard k).filter (fun K => ∀ i : Fin r, (K ∩ A i).card ≤ 1)).card =
      ∑ I ∈ (univ : Finset (Fin r)).powersetCard k, ∏ i ∈ I, (A i).card := by
  classical
  let T := (univ.powersetCard k).filter (fun K => ∀ i : Fin r, (K ∩ A i).card ≤ 1)
  -- Assign each vertex its unique part index
  let idx (v : V) : Fin r := (hcov v).choose
  have hmem_idx : ∀ v : V, v ∈ A (idx v) := fun v => (hcov v).choose_spec
  have hidx_eq : ∀ v : V, ∀ i : Fin r, v ∈ A i → idx v = i := by
    intro v i hv
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (idx v) i hne) (hmem_idx v) hv
  -- Partition T by `K.image idx`
  have hpart : T = ((univ : Finset (Fin r)).powersetCard k).biUnion
      (fun I => T.filter (fun K => K.image idx = I)) := by
    ext K
    simp only [mem_biUnion, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · intro hK
      have hK' := mem_filter.mp hK
      have hKc : K.card = k := (mem_powersetCard.mp hK'.1).2
      refine ⟨K.image idx, ?_, hK, rfl⟩
      have hinj : Set.InjOn idx (K : Set V) := by
        intro x hx y hy hxy
        by_contra hne
        have h1 : x ∈ K ∩ A (idx x) := mem_inter.mpr ⟨hx, hmem_idx x⟩
        have h2 : y ∈ K ∩ A (idx x) := mem_inter.mpr ⟨hy, hxy ▸ hmem_idx y⟩
        have hle := hK'.2 (idx x)
        have hge : 2 ≤ (K ∩ A (idx x)).card := by
          have : ({x, y} : Finset V) ⊆ K ∩ A (idx x) := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact h1
            · rw [mem_singleton.mp hz]; exact h2
          calc 2 = ({x, y} : Finset V).card := (card_pair hne).symm
            _ ≤ (K ∩ A (idx x)).card := card_le_card this
        omega
      rw [card_image_of_injOn hinj, hKc]
    · rintro ⟨_, _, hK, _⟩; exact hK
  have hdisj_bi : Set.PairwiseDisjoint
      ((univ : Finset (Fin r)).powersetCard k : Set (Finset (Fin r)))
      (fun I => T.filter (fun K => K.image idx = I)) := by
    intro I1 _ I2 _ hne
    exact Finset.disjoint_left.mpr fun K h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  change T.card = _
  rw [hpart, card_biUnion hdisj_bi]
  refine sum_congr rfl fun I hI => ?_
  have hIcard : I.card = k := (mem_powersetCard.mp hI).2
  -- Bijection between `T.filter (K.image idx = I)` and `I.pi A`
  rw [← card_pi I A]
  refine card_nbij (fun f => I.attach.image (fun i => f i.val i.prop)) ?_ ?_ ?_ |>.symm
  · intro f hf
    rw [mem_coe] at hf ⊢
    rw [mem_pi] at hf
    have hfinj : Function.Injective (fun i : {i // i ∈ I} => f i.val i.prop) := by
      intro i1 i2 heq
      dsimp only at heq
      have h1 : f i1.val i1.prop ∈ A i1.val := hf i1.val i1.prop
      have h2 : f i2.val i2.prop ∈ A i2.val := hf i2.val i2.prop
      have heq_idx : i1.val = i2.val :=
        (hidx_eq _ _ h1).symm.trans (by rw [heq]; exact hidx_eq _ _ h2)
      exact Subtype.ext heq_idx
    simp only [T, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [card_image_of_injective _ hfinj, card_attach, hIcard]
    · intro j
      refine card_le_one.mpr fun x hx y hy => ?_
      rw [mem_inter, mem_image] at hx hy
      obtain ⟨⟨i1, hi1⟩, _, rfl⟩ := hx.1
      obtain ⟨⟨i2, hi2⟩, _, rfl⟩ := hy.1
      have e1 : i1 = j := (hidx_eq _ _ (hf i1 hi1)).symm.trans (hidx_eq _ _ hx.2)
      have e2 : i2 = j := (hidx_eq _ _ (hf i2 hi2)).symm.trans (hidx_eq _ _ hy.2)
      subst e1; subst e2; rfl
    · ext j
      simp only [mem_image]
      constructor
      · rintro ⟨v, ⟨⟨i, hi⟩, _, rfl⟩, rfl⟩
        rwa [hidx_eq _ _ (hf i hi)]
      · intro hj
        exact ⟨f j hj, ⟨⟨j, hj⟩, mem_attach _ _, rfl⟩, hidx_eq _ _ (hf j hj)⟩
  · intro f1 h1 f2 h2 heq
    rw [mem_coe, mem_pi] at h1 h2
    dsimp only at heq
    funext i hi
    have hm1 : f1 i hi ∈ I.attach.image (fun j => f1 j.val j.prop) :=
      mem_image.mpr ⟨⟨i, hi⟩, mem_attach _ _, rfl⟩
    rw [heq] at hm1
    obtain ⟨⟨j, hj⟩, _, hfj⟩ := mem_image.mp hm1
    have hij : j = i := (hidx_eq _ _ (h2 j hj)).symm.trans (by rw [hfj]; exact hidx_eq _ _ (h1 i hi))
    subst hij
    exact hfj.symm
  · intro K hK
    rw [mem_coe] at hK
    have hK' := mem_filter.mp hK
    have hKT := mem_filter.mp hK'.1
    have hex : ∀ i ∈ I, ∃ v ∈ K, idx v = i := fun i hi => by
      have hm : i ∈ K.image idx := hK'.2.symm ▸ hi
      exact mem_image.mp hm
    let f : ∀ i : Fin r, i ∈ I → V := fun i hi => (hex i hi).choose
    refine ⟨f, ?_, ?_⟩
    · rw [mem_coe, mem_pi]
      intro i hi
      have hspec := (hex i hi).choose_spec
      have hm := hmem_idx (hex i hi).choose
      rwa [hspec.2] at hm
    · ext v
      simp only [mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (hex i hi).choose_spec.1
      · intro hv
        have hi : idx v ∈ I := hK'.2 ▸ mem_image_of_mem idx hv
        refine ⟨idx v, hi, ?_⟩
        have hspec := (hex (idx v) hi).choose_spec
        have hm := hmem_idx (hex (idx v) hi).choose
        rw [hspec.2] at hm
        have h1 : f (idx v) hi ∈ K ∩ A (idx v) := mem_inter.mpr ⟨hspec.1, hm⟩
        have h2 : v ∈ K ∩ A (idx v) := mem_inter.mpr ⟨hv, hmem_idx v⟩
        exact card_le_one.mp (hKT.2 (idx v)) _ h1 _ h2

/-- Missing cross edges bound from stability of `B`:
if `B` has `≥ (C(r, k)/r^k - η) * n^k` `k`-cliques and `≤ δ_int * n^2` ordered internal edges
with respect to a partition `A : Fin r → Finset (Fin n)` whose parts all have size `≥ n / (2 * r)`,
then the number of ordered missing cross edges is at most `k^2 * (2*r)^(k-2) * (η + δ_int) * n^2`. -/
lemma missing_cross_edges_bound {n r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (A : Fin r → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcov : ∀ v : Fin n, ∃ i : Fin r, v ∈ A i)
    (hpart_ge : ∀ i : Fin r, (n : ℝ) / (2 * (r : ℝ)) ≤ ((A i).card : ℝ))
    {η δ_int : ℝ}
    (hesym_le : esym univ (fun i : Fin r => ((A i).card : ℝ)) k
      ≤ (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k)
    (hcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ))
    (hint : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ)
      ≤ δ_int * (n : ℝ) ^ 2) :
    (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ)
      ≤ (k : ℝ) ^ 2 * (2 * (r : ℝ)) ^ (k - 2) * (η + δ_int) * (n : ℝ) ^ 2 := by
  classical
  have hr : 0 < r := by omega
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let IntE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)
  let MissE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)
  let TransK := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun K => ∀ i : Fin r, (K ∩ A i).card ≤ 1)
  -- Step 1: Non-transversal cliques of B have size ≤ IntE.card * n^(k - 2)
  have hNonTrans : ((B.cliqueFinset k) \ TransK).card ≤ IntE.card * n ^ (k - 2) := by
    have hsub : (B.cliqueFinset k) \ TransK ⊆
        IntE.biUnion (fun p => ((univ : Finset (Fin n)).powersetCard (k - 2)).image
          (fun S => insert p.1 (insert p.2 S))) := by
      intro K hK
      rw [mem_sdiff] at hK
      have hclK := mem_cliqueFinset_iff.mp hK.1
      have hnt : ¬ (∀ i : Fin r, (K ∩ A i).card ≤ 1) := fun h =>
        hK.2 (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hclK.2⟩, h⟩)
      push Not at hnt
      obtain ⟨i, hi⟩ := hnt
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hi
      rw [mem_inter] at hx hy
      refine mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, hclK.1 hx.1 hy.1 hxy, i, hx.2, hy.2⟩
      · refine mem_image.mpr ⟨(K.erase x).erase y, ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          have hy_ex : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy.1⟩
          rw [card_erase_of_mem hy_ex, card_erase_of_mem hx.1, hclK.2]; omega
        · have hy_ex : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy.1⟩
          rw [insert_erase hy_ex, insert_erase hx.1]
    calc ((B.cliqueFinset k) \ TransK).card
        ≤ ∑ p ∈ IntE, (((univ : Finset (Fin n)).powersetCard (k - 2)).image
            (fun S => insert p.1 (insert p.2 S))).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ IntE, n ^ (k - 2) := by
          refine sum_le_sum fun _ _ => card_image_le.trans ?_
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow n (k - 2)
      _ = IntE.card * n ^ (k - 2) := by rw [sum_const, smul_eq_mul]
  -- Step 2: #(TransK \ B.cliqueFinset k) ≤ (η + δ_int) * n^k
  let MissCl := TransK \ B.cliqueFinset k
  have hTrans_le : (TransK.card : ℝ) ≤ ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k := by
    have hcard := card_transversal_sets (k := k) A hdisj hcov
    have hcardR : (TransK.card : ℝ) = esym univ (fun i : Fin r => ((A i).card : ℝ)) k := by
      unfold esym
      rw [hcard]
      push_cast
      rfl
    rw [hcardR]
    calc esym univ (fun i : Fin r => ((A i).card : ℝ)) k
        ≤ (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k := hesym_le
      _ = ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k := by rw [div_pow]; ring
  have hMissCl_le : (MissCl.card : ℝ) ≤ (η + δ_int) * (n : ℝ) ^ k := by
    have hnat : MissCl.card + (B.cliqueFinset k).card ≤
        TransK.card + ((B.cliqueFinset k) \ TransK).card := by
      have h1 : (B.cliqueFinset k).card =
          ((B.cliqueFinset k) ∩ TransK).card + ((B.cliqueFinset k) \ TransK).card := by
        rw [add_comm, card_sdiff_add_card_inter]
      have h2 : TransK.card =
          MissCl.card + ((B.cliqueFinset k) ∩ TransK).card := by
        rw [inter_comm, card_sdiff_add_card_inter]
      omega
    have hR : (MissCl.card : ℝ) + ((B.cliqueFinset k).card : ℝ) ≤
        (TransK.card : ℝ) + (((B.cliqueFinset k) \ TransK).card : ℝ) := by exact_mod_cast hnat
    have hNT_R : (((B.cliqueFinset k) \ TransK).card : ℝ) ≤ δ_int * (n : ℝ) ^ k := by
      have h1 : (((B.cliqueFinset k) \ TransK).card : ℝ) ≤ (IntE.card : ℝ) * (n : ℝ) ^ (k - 2) := by
        exact_mod_cast hNonTrans
      have hnk : (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) = (n : ℝ) ^ k := by
        rw [← pow_add]; congr 1; omega
      calc (((B.cliqueFinset k) \ TransK).card : ℝ)
          ≤ (IntE.card : ℝ) * (n : ℝ) ^ (k - 2) := h1
        _ ≤ (δ_int * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 2) :=
            mul_le_mul_of_nonneg_right hint (by positivity)
        _ = δ_int * (n : ℝ) ^ k := by rw [mul_assoc, hnk]
    linarith [hR, hTrans_le, hcl, hNT_R]
  -- Step 3: Double count pairs (p ∈ MissE, K ∈ MissCl) with p.1 ∈ K ∧ p.2 ∈ K
  let Pairs := (MissE ×ˢ MissCl).filter (fun q => q.1.1 ∈ q.2 ∧ q.1.2 ∈ q.2)
  -- Upper bound on Pairs.card: ≤ k^2 * MissCl.card
  have hPairs_upper : (Pairs.card : ℝ) ≤ (k : ℝ) ^ 2 * (MissCl.card : ℝ) := by
    have hnat : Pairs.card ≤ MissCl.card * (k * k) := by
      have h1 : Pairs.card = ∑ K ∈ MissCl, (MissE.filter (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card := by
        rw [card_eq_sum_ones, sum_filter, sum_product_right]
        refine sum_congr rfl fun K _ => ?_
        rw [card_eq_sum_ones, ← sum_filter]
      rw [h1]
      calc ∑ K ∈ MissCl, (MissE.filter (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card
          ≤ ∑ K ∈ MissCl, (K ×ˢ K).card := by
            refine sum_le_sum fun K _ => card_le_card fun p hp => ?_
            exact mem_product.mpr (mem_filter.mp hp).2
        _ = ∑ _K ∈ MissCl, (k * k) := by
            refine sum_congr rfl fun K hK => ?_
            have hKc : K.card = k := (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp hK).1).1).2
            rw [card_product, hKc]
        _ = MissCl.card * (k * k) := by rw [sum_const, smul_eq_mul]
    have hR : (Pairs.card : ℝ) ≤ (MissCl.card : ℝ) * ((k : ℝ) * (k : ℝ)) := by exact_mod_cast hnat
    linarith [show (MissCl.card : ℝ) * ((k : ℝ) * (k : ℝ)) = (k : ℝ) ^ 2 * (MissCl.card : ℝ) by ring]
  -- Lower bound on Pairs.card: ≥ MissE.card * (n / (2 * r))^(k - 2)
  have hPairs_lower : (MissE.card : ℝ) * ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2) ≤ (Pairs.card : ℝ) := by
    have h1 : Pairs.card = ∑ p ∈ MissE, (MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card := by
      rw [card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [card_eq_sum_ones, ← sum_filter]
    have h1R : (Pairs.card : ℝ) = ∑ p ∈ MissE, ((MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by
      exact_mod_cast h1
    rw [h1R]
    calc (MissE.card : ℝ) * ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2)
        = ∑ _p ∈ MissE, ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ MissE, ((MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hnadj, i, j, hij, hxi, hyj⟩ := (mem_filter.mp hp).2
          -- Pick a subset I₀ of univ \ {i, j} of size k - 2
          have hrem : k - 2 ≤ (univ \ ({i, j} : Finset (Fin r))).card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
            omega
          obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := exists_subset_card_eq hrem
          have hi_not : i ∉ I₀ := fun hm => by
            have := hI₀_sub hm; simp at this
          have hj_not : j ∉ I₀ := fun hm => by
            have := hI₀_sub hm; simp at this
          -- Inject I₀.pi A into MissCl.filter (p.1 ∈ K ∧ p.2 ∈ K)
          let build : (∀ ℓ : Fin r, ℓ ∈ I₀ → Fin n) → Finset (Fin n) := fun f =>
            insert p.1 (insert p.2 (I₀.attach.image (fun ℓ => f ℓ.val ℓ.prop)))
          have hcard_ge : (I₀.pi A).card ≤ (MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card := by
            refine card_le_card_of_injOn build ?_ ?_
            · intro f hf
              rw [mem_coe] at hf ⊢
              rw [mem_pi] at hf
              have hxy : p.1 ≠ p.2 := fun h =>
                Finset.disjoint_left.mp (hdisj i j hij) hxi (h ▸ hyj)
              have hx_not : p.1 ∉ I₀.attach.image (fun ℓ => f ℓ.val ℓ.prop) := by
                intro hm; obtain ⟨⟨ℓ, hℓ⟩, _, hfl⟩ := mem_image.mp hm
                have hne : ℓ ≠ i := fun h => hi_not (h ▸ hℓ)
                exact Finset.disjoint_left.mp (hdisj ℓ i hne) (hf ℓ hℓ) (hfl ▸ hxi)
              have hy_not : p.2 ∉ I₀.attach.image (fun ℓ => f ℓ.val ℓ.prop) := by
                intro hm; obtain ⟨⟨ℓ, hℓ⟩, _, hfl⟩ := mem_image.mp hm
                have hne : ℓ ≠ j := fun h => hj_not (h ▸ hℓ)
                exact Finset.disjoint_left.mp (hdisj ℓ j hne) (hf ℓ hℓ) (hfl ▸ hyj)
              have hfinj : Function.Injective (fun ℓ : {ℓ // ℓ ∈ I₀} => f ℓ.val ℓ.prop) := by
                intro a b heq
                dsimp only at heq
                by_contra hne
                have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
                have h1 : f a.val a.prop ∈ A a.val := hf a.val a.prop
                have h2 : f b.val b.prop ∈ A b.val := hf b.val b.prop
                rw [← heq] at h2
                exact Finset.disjoint_left.mp (hdisj a.val b.val hne') h1 h2
              have hcard_b : (build f).card = k := by
                dsimp only [build]
                rw [card_insert_of_notMem (by simp [hxy, hx_not]), card_insert_of_notMem hy_not,
                  card_image_of_injective _ hfinj, card_attach, hI₀_card]
                omega
              refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
                ⟨subset_univ _, hcard_b⟩, ?_⟩, ?_⟩, mem_insert_self _ _,
                mem_insert_of_mem (mem_insert_self _ _)⟩
              · intro c
                refine card_le_one.mpr fun a ha b hb => ?_
                rw [mem_inter] at ha hb
                have huniq : ∀ z ∈ build f, z ∈ A c →
                    (c = i ∧ z = p.1) ∨ (c = j ∧ z = p.2) ∨
                    (∃ hc : c ∈ I₀, z = f c hc) := by
                  intro z hz hzc
                  dsimp only [build] at hz
                  rcases mem_insert.mp hz with rfl | hz
                  · left
                    refine ⟨?_, rfl⟩
                    by_contra hne
                    exact Finset.disjoint_left.mp (hdisj c i hne) hzc hxi
                  · rcases mem_insert.mp hz with rfl | hz
                    · right; left
                      refine ⟨?_, rfl⟩
                      by_contra hne
                      exact Finset.disjoint_left.mp (hdisj c j hne) hzc hyj
                    · right; right
                      obtain ⟨⟨ℓ, hℓ⟩, _, rfl⟩ := mem_image.mp hz
                      have hce : c = ℓ := by
                        by_contra hne
                        exact Finset.disjoint_left.mp (hdisj c ℓ hne) hzc (hf ℓ hℓ)
                      subst hce
                      exact ⟨hℓ, rfl⟩
                rcases huniq a ha.1 ha.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hc, rfl⟩ <;>
                rcases huniq b hb.1 hb.2 with ⟨hc2, rfl⟩ | ⟨hc2, rfl⟩ | ⟨hc2, rfl⟩
                · rfl
                · exact (hij hc2).elim
                · exact (hi_not hc2).elim
                · exact (hij hc2.symm).elim
                · rfl
                · exact (hj_not hc2).elim
                · exact (hi_not (hc2 ▸ hc)).elim
                · exact (hj_not (hc2 ▸ hc)).elim
                · rfl
              · intro hclB
                have hcl' := (mem_cliqueFinset_iff.mp hclB).1
                exact hnadj (hcl' (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hxy)
            · intro f1 h1 f2 h2 heq
              rw [mem_coe, mem_pi] at h1 h2
              funext ℓ hℓ
              have hm1 : f1 ℓ hℓ ∈ build f1 :=
                mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨⟨ℓ, hℓ⟩, mem_attach _ _, rfl⟩))
              rw [heq] at hm1
              dsimp only [build] at hm1
              rcases mem_insert.mp hm1 with h | hm1
              · exact (Finset.disjoint_left.mp (hdisj ℓ i (fun e => hi_not (e ▸ hℓ)))
                  (h1 ℓ hℓ) (h ▸ hxi)).elim
              · rcases mem_insert.mp hm1 with h | hm1
                · exact (Finset.disjoint_left.mp (hdisj ℓ j (fun e => hj_not (e ▸ hℓ)))
                    (h1 ℓ hℓ) (h ▸ hyj)).elim
                · obtain ⟨⟨ℓ', hℓ'⟩, _, hfl⟩ := mem_image.mp hm1
                  dsimp only at hfl
                  have hll : ℓ' = ℓ := by
                    by_contra hne
                    exact Finset.disjoint_left.mp (hdisj ℓ' ℓ hne) (h2 ℓ' hℓ') (hfl ▸ h1 ℓ hℓ)
                  subst hll
                  exact hfl.symm
          have hcard_geR : ((I₀.pi A).card : ℝ) ≤
              ((MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by exact_mod_cast hcard_ge
          refine le_trans ?_ hcard_geR
          rw [card_pi, Nat.cast_prod]
          calc ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2)
              = ∏ _ℓ ∈ I₀, ((n : ℝ) / (2 * (r : ℝ))) := by rw [prod_const, hI₀_card]
            _ ≤ ∏ ℓ ∈ I₀, ((A ℓ).card : ℝ) := prod_le_prod (fun _ _ => by positivity) (fun ℓ _ => hpart_ge ℓ)
  -- Combine upper and lower bounds on Pairs.card
  have hcomb : (MissE.card : ℝ) * ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2) ≤
      (k : ℝ) ^ 2 * ((η + δ_int) * (n : ℝ) ^ k) :=
    hPairs_lower.trans (hPairs_upper.trans (mul_le_mul_of_nonneg_left hMissCl_le (by positivity)))
  have hden_pos : 0 < ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2) := by positivity
  rw [← le_div_iff₀ hden_pos] at hcomb
  refine hcomb.trans_eq ?_
  have hnk : (n : ℝ) ^ k = (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hnk, div_pow]
  field_simp

/-- Lower bound on `k`-cliques in `turanGraph n r` and `F`-freeness when `¬ F.Colorable r`. -/
lemma turanGraph_F_free {m n r : ℕ} (hr : 0 < r) {F : SimpleGraph (Fin m)}
    (hnc : ¬ F.Colorable r) : ¬ ContainsCopy F (turanGraph n r) := by
  rintro ⟨f, hf⟩
  apply hnc
  refine ⟨SimpleGraph.Coloring.mk (fun i => ⟨(f i).val % r, Nat.mod_lt _ hr⟩) ?_⟩
  intro i j hij heq
  have hadj := hf i j hij
  exact hadj (congrArg Fin.val heq)

lemma turanGraph_cliques_ge {n r k : ℕ} (hr : 0 < r) :
    r.choose k * (n / r) ^ k ≤ ((turanGraph n r).cliqueFinset k).card := by
  classical
  let A : Fin r → Finset (Fin n) := fun i => univ.filter (fun v : Fin n => v.val % r = i.val)
  have hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
    Finset.disjoint_left.mpr fun v h1 h2 =>
      hij (Fin.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  have hcov : ∀ v : Fin n, ∃ i : Fin r, v ∈ A i := fun v =>
    ⟨⟨v.val % r, Nat.mod_lt _ hr⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hAcard : ∀ i : Fin r, n / r ≤ (A i).card := fun i => by
    -- Inject Fin (n / r) into A i via q ↦ q * r + i
    have hinj : Function.Injective (fun q : Fin (n / r) =>
        (⟨q.val * r + i.val, by
          have h1 : q.val + 1 ≤ n / r := q.isLt
          have h2 : (q.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r h1
          have h3 : (n / r) * r ≤ n := by rw [mul_comm]; exact Nat.mul_div_le n r
          have h4 : i.val < r := i.isLt
          nlinarith⟩ : Fin n)) := by
      intro q1 q2 h
      have hval : q1.val * r + i.val = q2.val * r + i.val := congrArg Fin.val h
      have hmul : q1.val * r = q2.val * r := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr hmul)
    have hmaps : ∀ q : Fin (n / r),
        (⟨q.val * r + i.val, by
          have h1 : q.val + 1 ≤ n / r := q.isLt
          have h2 : (q.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r h1
          have h3 : (n / r) * r ≤ n := by rw [mul_comm]; exact Nat.mul_div_le n r
          have h4 : i.val < r := i.isLt
          nlinarith⟩ : Fin n) ∈ A i := fun q => by
      simp only [A, mem_filter, mem_univ, true_and]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    calc n / r = (univ : Finset (Fin (n / r))).card := by simp
      _ ≤ (A i).card := card_le_card_of_injOn _ (fun q _ => mem_coe.mpr (hmaps q))
          (fun q1 _ q2 _ h => hinj h)
  let TransK := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun K => ∀ i : Fin r, (K ∩ A i).card ≤ 1)
  have hsub : TransK ⊆ (turanGraph n r).cliqueFinset k := by
    intro K hK
    have hK' := mem_filter.mp hK
    have hKc := (mem_powersetCard.mp hK'.1).2
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, hKc⟩
    intro u hu v hv huv hmod
    let i : Fin r := ⟨u.val % r, Nat.mod_lt _ hr⟩
    have hu' : u ∈ K ∩ A i := mem_inter.mpr ⟨hu, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hv' : v ∈ K ∩ A i := mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, hmod.symm⟩⟩
    exact huv (card_le_one.mp (hK'.2 i) u hu' v hv')
  calc r.choose k * (n / r) ^ k
      = ∑ _I ∈ (univ : Finset (Fin r)).powersetCard k, (n / r) ^ k := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ I ∈ (univ : Finset (Fin r)).powersetCard k, ∏ i ∈ I, (A i).card := by
        refine sum_le_sum fun I hI => ?_
        have hIc : I.card = k := (mem_powersetCard.mp hI).2
        calc (n / r) ^ k = ∏ _i ∈ I, (n / r) := by rw [prod_const, hIc]
          _ ≤ ∏ i ∈ I, (A i).card := prod_le_prod' fun i _ => hAcard i
    _ = TransK.card := (card_transversal_sets A hdisj hcov).symm
    _ ≤ ((turanGraph n r).cliqueFinset k).card := card_le_card hsub

/-- Existence of a maximizer `(G, B)` of `red + blue k-cliques` with MINIMUM red edges. -/
lemma exists_min_red_extremal {m n k : ℕ} (F : SimpleGraph (Fin m))
    (hbot : ¬ ContainsCopy F (⊥ : SimpleGraph (Fin n))) :
    ∃ G B : SimpleGraph (Fin n), B ≤ G ∧ ¬ ContainsCopy F G ∧
      (∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
        G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
          G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card) ∧
      (∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
        G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card =
          G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card →
        G.edgeSet.ncard - B.edgeSet.ncard ≤ G'.edgeSet.ncard - B'.edgeSet.ncard) := by
  classical
  let Valid : Finset (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    univ.filter (fun p => p.2 ≤ p.1 ∧ ¬ ContainsCopy F p.1)
  have hValid_ne : Valid.Nonempty := ⟨(⊥, ⊥), mem_filter.mpr ⟨mem_univ _, le_rfl, hbot⟩⟩
  let score : SimpleGraph (Fin n) × SimpleGraph (Fin n) → ℕ :=
    fun p => p.1.edgeSet.ncard - p.2.edgeSet.ncard + (p.2.cliqueFinset k).card
  obtain ⟨p0, hp0_mem, hp0_max⟩ := exists_max_image Valid score hValid_ne
  let Best : Finset (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    Valid.filter (fun p => score p = score p0)
  have hBest_ne : Best.Nonempty := ⟨p0, mem_filter.mpr ⟨hp0_mem, rfl⟩⟩
  let redCnt : SimpleGraph (Fin n) × SimpleGraph (Fin n) → ℕ :=
    fun p => p.1.edgeSet.ncard - p.2.edgeSet.ncard
  obtain ⟨p, hp_mem, hp_min⟩ := exists_min_image Best redCnt hBest_ne
  have hp_best := mem_filter.mp hp_mem
  have hp_val := mem_filter.mp hp_best.1
  refine ⟨p.1, p.2, hp_val.2.1, hp_val.2.2, ?_, ?_⟩
  · intro G' B' hBG' hF'
    have h1 := hp0_max (G', B') (mem_filter.mpr ⟨mem_univ _, hBG', hF'⟩)
    simpa only [score, hp_best.2] using h1
  · intro G' B' hBG' hF' heq
    have hmem : (G', B') ∈ Best :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hBG', hF'⟩, heq.trans hp_best.2⟩
    exact hp_min (G', B') hmem

/-- For a min-red maximizer `(G, B)` and any red edge `u v` (`G.Adj u v ∧ ¬ B.Adj u v`),
there is NO `B`-(k-2)-clique inside `B.neighborFinset u ∩ B.neighborFinset v`. -/
lemma red_edge_no_common_clique {m n k : ℕ} (hk : 3 ≤ k)
    {F : SimpleGraph (Fin m)} {G B : SimpleGraph (Fin n)}
    (hBG : B ≤ G) (hGfree : ¬ ContainsCopy F G)
    (hmax : ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
      G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
        G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card)
    (hmin : ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
      G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card =
        G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card →
      G.edgeSet.ncard - B.edgeSet.ncard ≤ G'.edgeSet.ncard - B'.edgeSet.ncard)
    {u v : Fin n} (hGuv : G.Adj u v) (hBuv : ¬ B.Adj u v) :
    ∀ T : Finset (Fin n), T ⊆ B.neighborFinset u ∩ B.neighborFinset v →
      ¬ B.IsNClique (k - 2) T := by
  intro T hTsub hTcl
  -- Recolor s(u, v) from red to blue: B' = B ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  let B' : SimpleGraph (Fin n) := B ⊔ SimpleGraph.edge u v
  have huv : u ≠ v := G.ne_of_adj hGuv
  have hB_le_B' : B ≤ B' := le_sup_left
  have hB'_le_G : B' ≤ G := sup_le hBG (by
    intro a b hab
    rw [SimpleGraph.edge_adj] at hab
    rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hGuv
    · exact hGuv.symm)
  -- B'.edgeSet = insert s(u, v) B.edgeSet, and s(u, v) ∉ B.edgeSet, s(u, v) ∈ G.edgeSet
  have he_not : s(u, v) ∉ B.edgeSet := hBuv
  have he_inG : s(u, v) ∈ G.edgeSet := hGuv
  have hB'_edges : B'.edgeSet = insert s(u, v) B.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [B', SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        Set.mem_insert_iff, Sym2.eq_iff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr ⟨h, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]⟩
        · exact Or.inl h
  have hB'_ncard : B'.edgeSet.ncard = B.edgeSet.ncard + 1 := by
    rw [hB'_edges, Set.ncard_insert_of_notMem he_not (Set.toFinite _)]
  have hB_lt_G : B.edgeSet.ncard < G.edgeSet.ncard := by
    have hsub : insert s(u, v) B.edgeSet ⊆ G.edgeSet :=
      Set.insert_subset he_inG (SimpleGraph.edgeSet_mono hBG)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem he_not (Set.toFinite _)] at hle
    omega
  have hred_drop : G.edgeSet.ncard - B'.edgeSet.ncard + 1 = G.edgeSet.ncard - B.edgeSet.ncard := by
    omega
  -- Every clique of B is a clique of B', PLUS K_new = insert u (insert v T) is a NEW k-clique of B'!
  have hu_notT : u ∉ T := fun hm =>
    B.loopless.irrefl u ((B.mem_neighborFinset u u).mp (mem_inter.mp (hTsub hm)).1)
  have hv_notT : v ∉ T := fun hm =>
    B.loopless.irrefl v ((B.mem_neighborFinset v v).mp (mem_inter.mp (hTsub hm)).2)
  let Knew : Finset (Fin n) := insert u (insert v T)
  have hKnew_in : Knew ∈ B'.cliqueFinset k := by
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      dsimp only [Knew] at ha hb
      simp only [mem_coe, mem_insert] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · rw [ha, hb]; exact Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
      · rw [ha]; exact Or.inl ((B.mem_neighborFinset u b).mp (mem_inter.mp (hTsub hb)).1)
      · rw [ha, hb]; exact Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩)
      · exact (hab (ha.trans hb.symm)).elim
      · rw [ha]; exact Or.inl ((B.mem_neighborFinset v b).mp (mem_inter.mp (hTsub hb)).2)
      · rw [hb]; exact Or.inl ((B.mem_neighborFinset u a).mp (mem_inter.mp (hTsub ha)).1).symm
      · rw [hb]; exact Or.inl ((B.mem_neighborFinset v a).mp (mem_inter.mp (hTsub ha)).2).symm
      · exact Or.inl (hTcl.1 ha hb hab)
    · dsimp only [Knew]
      rw [card_insert_of_notMem (by simp [huv, hu_notT]), card_insert_of_notMem hv_notT, hTcl.2]
      omega
  have hKnew_not : Knew ∉ B.cliqueFinset k := fun hm =>
    hBuv ((mem_cliqueFinset_iff.mp hm).1 (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _)) huv)
  have hcl_strict : (B.cliqueFinset k).card + 1 ≤ (B'.cliqueFinset k).card := by
    have hsub : insert Knew (B.cliqueFinset k) ⊆ B'.cliqueFinset k := by
      intro K hK
      rcases mem_insert.mp hK with rfl | hK
      · exact hKnew_in
      · rw [mem_cliqueFinset_iff] at hK ⊢
        exact ⟨hK.1.mono (fun _ _ h => hB_le_B' h), hK.2⟩
    have := card_le_card hsub
    rwa [card_insert_of_notMem hKnew_not] at this
  have hscore_le : G.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
      G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card := by
    convert hmax G B' hB'_le_G hGfree
  have hscore_eq : G.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card =
      G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card := by omega
  have hred_le : G.edgeSet.ncard - B.edgeSet.ncard ≤ G.edgeSet.ncard - B'.edgeSet.ncard := by
    apply hmin G B' hB'_le_G hGfree
    convert hscore_eq
  omega

lemma esym_le_choose {α : Type*} [DecidableEq α] (S : Finset α) {x : α → ℝ}
    (hx0 : ∀ i ∈ S, 0 ≤ x i) (hx1 : ∀ i ∈ S, x i ≤ 1) (s : ℕ) :
    esym S x s ≤ (S.card.choose s : ℝ) := by
  unfold esym
  calc ∑ t ∈ S.powersetCard s, ∏ i ∈ t, x i
      ≤ ∑ _t ∈ S.powersetCard s, (1 : ℝ) := by
        refine sum_le_sum fun t ht => prod_le_one
          (fun i hi => hx0 i ((mem_powersetCard.mp ht).1 hi))
          (fun i hi => hx1 i ((mem_powersetCard.mp ht).1 hi))
    _ = (S.card.choose s : ℝ) := by rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one]

/-- Split `esym S x s` on a single element `a ∈ S` (for `1 ≤ s`). -/
lemma esym_split_one {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) (x : α → ℝ) (s : ℕ) (hs : 1 ≤ s) :
    esym S x s = esym (S.erase a) x s + x a * esym (S.erase a) x (s - 1) := by
  let P := S.powersetCard s
  let P0 := P.filter (fun t => a ∉ t)
  let P1 := P.filter (fun t => a ∈ t)
  have hpart : P = P0 ∪ P1 := by
    ext t; simp only [P0, P1, mem_union, mem_filter]; by_cases h : a ∈ t <;> tauto
  have hdisj : Disjoint P0 P1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have h0 : ∑ t ∈ P0, ∏ i ∈ t, x i = esym (S.erase a) x s := by
    unfold esym
    refine sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [P0, P, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨htS, htc⟩, hat⟩
      exact ⟨fun u hu => mem_erase.mpr ⟨fun h => hat (h ▸ hu), htS hu⟩, htc⟩
    · rintro ⟨htE, htc⟩
      exact ⟨⟨htE.trans (erase_subset _ _), htc⟩, fun h => (mem_erase.mp (htE h)).1 rfl⟩
  have h1 : ∑ t ∈ P1, ∏ i ∈ t, x i = x a * esym (S.erase a) x (s - 1) := by
    unfold esym
    rw [mul_sum]
    refine sum_nbij (fun t => t.erase a) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [P1, P, mem_filter, mem_powersetCard] at ht ⊢
      exact ⟨fun u hu => mem_erase.mpr ⟨ne_of_mem_erase hu, ht.1.1 (mem_of_mem_erase hu)⟩,
        by rw [card_erase_of_mem ht.2, ht.1.2]⟩
    · intro t1 h1 t2 h2 heq
      rw [mem_coe] at h1 h2
      have h1' := (mem_filter.mp h1).2
      have h2' := (mem_filter.mp h2).2
      have := congrArg (insert a) heq
      rwa [insert_erase h1', insert_erase h2'] at this
    · intro u hu
      rw [mem_coe, mem_powersetCard] at hu
      have hau : a ∉ u := fun h => (mem_erase.mp (hu.1 h)).1 rfl
      refine ⟨insert a u, ?_, erase_insert hau⟩
      rw [mem_coe]
      simp only [P1, P, mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset ha (hu.1.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem hau, hu.2]; omega
    · intro t ht
      exact (mul_prod_erase t x (mem_filter.mp ht).2).symm
  change ∑ t ∈ P, ∏ i ∈ t, x i = _
  rw [hpart, sum_union hdisj, h0, h1]

/-- If `x : Fin r → [0, 1]` satisfies `esym univ x (k - 1) ≥ C(r - 1, k - 1) - 1/4`,
then at most ONE coordinate is `< 1 / (10 * r)`. -/
lemma esym_at_most_one_small {r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    {x : Fin r → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hesym : ((r - 1).choose (k - 1) : ℝ) - 1 / 4 ≤ esym univ x (k - 1)) :
    ∀ i1 i2 : Fin r, i1 ≠ i2 →
      ¬ (x i1 < 1 / (10 * (r : ℝ)) ∧ x i2 < 1 / (10 * (r : ℝ))) := by
  intro i1 i2 hne ⟨h1, h2⟩
  have hr : 0 < r := by omega
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  -- Split univ on i1, then on i2
  have hs1 := esym_split_one (mem_univ i1) x (k - 1) (by omega)
  have hi2_mem : i2 ∈ (univ : Finset (Fin r)).erase i1 := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  have hs2 := esym_split_one hi2_mem x (k - 1) (by omega)
  have hs3 := esym_split_one hi2_mem x (k - 2) (by omega)
  let T := ((univ : Finset (Fin r)).erase i1).erase i2
  have hTcard : T.card = r - 2 := by
    rw [card_erase_of_mem hi2_mem, card_erase_of_mem (mem_univ i1), card_univ, Fintype.card_fin]
    omega
  have hsplit : esym univ x (k - 1) =
      esym T x (k - 1) + (x i1 + x i2) * esym T x (k - 2) + (x i1 * x i2) * esym T x (k - 3) := by
    have hsub1 : k - 1 - 1 = k - 2 := by omega
    have hsub2 : k - 2 - 1 = k - 3 := by omega
    rw [hs1, hs2, hsub1, hs3, hsub2]
    ring
  have he1 : esym T x (k - 1) ≤ ((r - 2).choose (k - 1) : ℝ) := by
    rw [← hTcard]; exact esym_le_choose T (fun i _ => hx0 i) (fun i _ => hx1 i) (k - 1)
  have he2 : esym T x (k - 2) ≤ ((r - 2).choose (k - 2) : ℝ) := by
    rw [← hTcard]; exact esym_le_choose T (fun i _ => hx0 i) (fun i _ => hx1 i) (k - 2)
  have he3 : esym T x (k - 3) ≤ ((r - 2).choose (k - 3) : ℝ) := by
    rw [← hTcard]; exact esym_le_choose T (fun i _ => hx0 i) (fun i _ => hx1 i) (k - 3)
  have hnn2 : 0 ≤ esym T x (k - 2) :=
    sum_nonneg fun _ _ => prod_nonneg fun i _ => hx0 i
  have hnn3 : 0 ≤ esym T x (k - 3) :=
    sum_nonneg fun _ _ => prod_nonneg fun i _ => hx0 i
  have hpascal : ((r - 1).choose (k - 1) : ℝ) =
      ((r - 2).choose (k - 1) : ℝ) + ((r - 2).choose (k - 2) : ℝ) := by
    have hnat : (r - 1).choose (k - 1) = (r - 2).choose (k - 1) + (r - 2).choose (k - 2) := by
      have h1' : r - 1 = (r - 2) + 1 := by omega
      have h2' : k - 1 = (k - 2) + 1 := by omega
      rw [h1', h2', Nat.choose_succ_succ, add_comm]
    exact_mod_cast hnat
  have hratio : ((r - 2).choose (k - 3) : ℝ) ≤ (r : ℝ) * ((r - 2).choose (k - 2) : ℝ) := by
    have hnat : (r - 2).choose (k - 3) ≤ r * (r - 2).choose (k - 2) := by
      have hid := Nat.choose_succ_right_eq (r - 2) (k - 3)
      have h1' : k - 3 + 1 = k - 2 := by omega
      have h2' : 1 ≤ r - 2 - (k - 3) := by omega
      rw [h1'] at hid
      have h3' : (r - 2).choose (k - 3) ≤ (r - 2).choose (k - 3) * (r - 2 - (k - 3)) :=
        Nat.le_mul_of_pos_right _ h2'
      have h4' : (r - 2).choose (k - 2) * (k - 2) ≤ (r - 2).choose (k - 2) * r :=
        Nat.mul_le_mul_left _ (by omega)
      linarith
    exact_mod_cast hnat
  have hprod_lt : x i1 * x i2 < (1 / (10 * (r : ℝ))) ^ 2 := by
    rw [sq]; exact mul_lt_mul'' h1 h2 (hx0 i1) (hx0 i2)
  have hbound : esym univ x (k - 1) ≤
      ((r - 2).choose (k - 1) : ℝ)
      + (2 / (10 * (r : ℝ))) * ((r - 2).choose (k - 2) : ℝ)
      + (1 / (10 * (r : ℝ))) ^ 2 * ((r : ℝ) * ((r - 2).choose (k - 2) : ℝ)) := by
    have ht1 : (x i1 + x i2) * esym T x (k - 2) ≤
        (2 / (10 * (r : ℝ))) * ((r - 2).choose (k - 2) : ℝ) := by
      have : x i1 + x i2 ≤ 2 / (10 * (r : ℝ)) := by
        have hadd : (1 : ℝ) / (10 * (r : ℝ)) + 1 / (10 * (r : ℝ)) = 2 / (10 * (r : ℝ)) := by ring
        linarith
      exact mul_le_mul this he2 hnn2 (by positivity)
    have ht2 : (x i1 * x i2) * esym T x (k - 3) ≤
        (1 / (10 * (r : ℝ))) ^ 2 * ((r : ℝ) * ((r - 2).choose (k - 2) : ℝ)) := by
      have hle : esym T x (k - 3) ≤ (r : ℝ) * ((r - 2).choose (k - 2) : ℝ) := he3.trans hratio
      exact mul_le_mul hprod_lt.le hle hnn3 (by positivity)
    linarith [hsplit, he1, ht1, ht2]
  have hcoef : (2 / (10 * (r : ℝ))) + (1 / (10 * (r : ℝ))) ^ 2 * (r : ℝ) ≤ 1 / 2 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have heq : (2 / (10 * (r : ℝ))) + (1 / (10 * (r : ℝ))) ^ 2 * (r : ℝ) = 21 / (100 * (r : ℝ)) := by
      field_simp; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hc_ge1 : (1 : ℝ) ≤ ((r - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 2 ≤ r - 2)
  have hfinal : esym univ x (k - 1) ≤ ((r - 1).choose (k - 1) : ℝ) - 1 / 2 := by
    have : (2 / (10 * (r : ℝ))) * ((r - 2).choose (k - 2) : ℝ)
        + (1 / (10 * (r : ℝ))) ^ 2 * ((r : ℝ) * ((r - 2).choose (k - 2) : ℝ))
        = ((2 / (10 * (r : ℝ))) + (1 / (10 * (r : ℝ))) ^ 2 * (r : ℝ)) *
          ((r - 2).choose (k - 2) : ℝ) := by ring
    nlinarith [hbound, hpascal, hcoef, hc_ge1]
  linarith

/-- If `x i0 < ε₀` and `esym univ x (k - 1) ≥ C(r - 1, k - 1) - γ`, then for EVERY `j ≠ i0`,
`1 - γ - ε₀ * C(r - 1, k - 2) ≤ x j`. -/
lemma esym_others_large {r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    {x : Fin r → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {ε₀ γ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hesym : ((r - 1).choose (k - 1) : ℝ) - γ ≤ esym univ x (k - 1))
    {i0 : Fin r} (hi0 : x i0 < ε₀) :
    ∀ j : Fin r, j ≠ i0 → 1 - γ - ε₀ * ((r - 1).choose (k - 2) : ℝ) ≤ x j := by
  intro j hji
  have hs := esym_split_one (mem_univ i0) x (k - 1) (by omega)
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub] at hs
  let S := (univ : Finset (Fin r)).erase i0
  have hScard : S.card = r - 1 := by
    rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
  have hterm2 : x i0 * esym S x (k - 2) ≤ ε₀ * ((r - 1).choose (k - 2) : ℝ) := by
    have hnn : 0 ≤ esym S x (k - 2) := sum_nonneg fun _ _ => prod_nonneg fun i _ => hx0 i
    have hle : esym S x (k - 2) ≤ ((r - 1).choose (k - 2) : ℝ) := by
      rw [← hScard]; exact esym_le_choose S (fun i _ => hx0 i) (fun i _ => hx1 i) (k - 2)
    exact mul_le_mul hi0.le hle hnn hε₀
  -- Pick one (k - 1)-subset T₀ of S containing j
  have hjS : j ∈ S := mem_erase.mpr ⟨hji, mem_univ _⟩
  have hrem : k - 2 ≤ (S.erase j).card := by
    rw [card_erase_of_mem hjS, hScard]; omega
  obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_card_eq hrem
  have hj_not : j ∉ T' := fun hm => (mem_erase.mp (hT'sub hm)).1 rfl
  let T₀ := insert j T'
  have hT₀_mem : T₀ ∈ S.powersetCard (k - 1) := by
    rw [mem_powersetCard]
    exact ⟨insert_subset hjS (hT'sub.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hj_not, hT'card]; omega⟩
  have hT₀_le : ∏ t ∈ T₀, x t ≤ x j := by
    dsimp only [T₀]
    rw [prod_insert hj_not]
    have hp1 : ∏ t ∈ T', x t ≤ 1 := prod_le_one (fun t _ => hx0 t) (fun t _ => hx1 t)
    nlinarith [hx0 j]
  have hterm1 : esym S x (k - 1) ≤ ((r - 1).choose (k - 1) : ℝ) - 1 + x j := by
    unfold esym
    rw [← add_sum_erase _ _ hT₀_mem]
    have hrest : ∑ t ∈ (S.powersetCard (k - 1)).erase T₀, ∏ i ∈ t, x i ≤
        ((S.powersetCard (k - 1)).erase T₀).card := by
      calc ∑ t ∈ (S.powersetCard (k - 1)).erase T₀, ∏ i ∈ t, x i
          ≤ ∑ _t ∈ (S.powersetCard (k - 1)).erase T₀, (1 : ℝ) :=
            sum_le_sum fun t _ => prod_le_one (fun i _ => hx0 i) (fun i _ => hx1 i)
        _ = (((S.powersetCard (k - 1)).erase T₀).card : ℝ) := by simp
    have hcard_er : (((S.powersetCard (k - 1)).erase T₀).card : ℝ) =
        ((r - 1).choose (k - 1) : ℝ) - 1 := by
      have hpos : 1 ≤ (S.powersetCard (k - 1)).card := card_pos.mpr ⟨T₀, hT₀_mem⟩
      rw [card_erase_of_mem hT₀_mem, Nat.cast_sub hpos, card_powersetCard, hScard, Nat.cast_one]
    linarith
  linarith

/-- Rewiring ANY vertex `u` to `S ⊆ ⋃_{j ≠ 0} W j \ {u}` preserves `F`-freeness of `G`! -/
lemma rewire_vertex_F_free {m n r : ℕ} (hr : 1 ≤ r)
    {F : SimpleGraph (Fin m)} {G B : SimpleGraph (Fin n)}
    (hBG : B ≤ G) (hGfree : ¬ ContainsCopy F G)
    (A : Fin r → Finset (Fin n)) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (W : Fin r → Finset (Fin n))
    (hW_deg : ∀ j : Fin r, j ≠ ⟨0, hr⟩ → ∀ y ∈ W j,
      ((A ⟨0, hr⟩ \ B.neighborFinset y).card : ℝ) ≤ ε₁ * (n : ℝ))
    (hA0_big : (m : ℝ) + (m : ℝ) * ε₁ * (n : ℝ) < ((A ⟨0, hr⟩).card : ℝ))
    (u : Fin n) :
    let S : Finset (Fin n) := ((univ.erase (⟨0, hr⟩ : Fin r)).biUnion W).erase u
    let G' : SimpleGraph (Fin n) :=
      { Adj := fun a b =>
          if a = u then b ∈ S
          else if b = u then a ∈ S
          else G.Adj a b
        symm := ⟨fun a b h => by
          by_cases ha : a = u <;> by_cases hb : b = u
          · subst ha; subst hb; simp only [↓reduceIte] at h
            exact (notMem_erase _ _ h).elim
          · simp only [if_pos ha, if_neg hb] at h ⊢; exact h
          · simp only [if_neg ha, if_pos hb] at h ⊢; exact h
          · simp only [if_neg ha, if_neg hb] at h ⊢; exact h.symm⟩
        loopless := ⟨fun a h => by
          by_cases ha : a = u
          · simp only [if_pos ha] at h; exact (notMem_erase _ _ (ha ▸ h)).elim
          · simp only [if_neg ha] at h; exact G.loopless.irrefl a h⟩ }
    ¬ ContainsCopy F G' := by
  intro S G' ⟨f, hf⟩
  by_cases hu : ∃ i0 : Fin m, f i0 = u
  · obtain ⟨i0, hi0⟩ := hu
    let H : Finset (Fin n) := univ.image f
    let Nbrs : Finset (Fin n) := (univ.filter (fun i : Fin m => F.Adj i0 i)).image f
    -- Every y ∈ Nbrs belongs to S ⊆ ⋃_{j ≠ 0} W j, hence has ≤ ε₁ * n non-neighbors in A 0
    have hNbrs_deg : ∀ y ∈ Nbrs, ((A ⟨0, hr⟩ \ B.neighborFinset y).card : ℝ) ≤ ε₁ * (n : ℝ) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      have hadjF : F.Adj i0 i := (mem_filter.mp hi).2
      have hadjG' : G'.Adj (f i0) (f i) := hf i0 i hadjF
      have hmemS : f i ∈ S := by
        dsimp only [G'] at hadjG'
        rwa [if_pos hi0] at hadjG'
      have hbi := mem_of_mem_erase hmemS
      obtain ⟨j, hj, hyW⟩ := mem_biUnion.mp hbi
      exact hW_deg j (ne_of_mem_erase hj) (f i) hyW
    -- Bad vertices in A 0: those in H or non-adjacent in B to some y ∈ Nbrs
    let Bad0 : Finset (Fin n) :=
      H ∪ Nbrs.biUnion (fun y => A ⟨0, hr⟩ \ B.neighborFinset y)
    have hBad0_lt : (Bad0.card : ℝ) < ((A ⟨0, hr⟩).card : ℝ) := by
      have hH_le : H.card ≤ m := card_image_le.trans (by simp)
      have hNbrs_le : Nbrs.card ≤ m := card_image_le.trans ((card_filter_le _ _).trans (by simp))
      have hbi_le : ((Nbrs.biUnion (fun y => A ⟨0, hr⟩ \ B.neighborFinset y)).card : ℝ) ≤
          (m : ℝ) * (ε₁ * (n : ℝ)) := by
        have h1 : ((Nbrs.biUnion (fun y => A ⟨0, hr⟩ \ B.neighborFinset y)).card : ℝ) ≤
            ∑ y ∈ Nbrs, ((A ⟨0, hr⟩ \ B.neighborFinset y).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        have h2 : ∑ y ∈ Nbrs, ((A ⟨0, hr⟩ \ B.neighborFinset y).card : ℝ) ≤
            ∑ _y ∈ Nbrs, (ε₁ * (n : ℝ)) := sum_le_sum hNbrs_deg
        rw [sum_const, nsmul_eq_mul] at h2
        have h3 : (Nbrs.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hNbrs_le
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
      have hu_le : (Bad0.card : ℝ) ≤ (H.card : ℝ) +
          ((Nbrs.biUnion (fun y => A ⟨0, hr⟩ \ B.neighborFinset y)).card : ℝ) := by
        exact_mod_cast card_union_le _ _
      have hH_R : (H.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hH_le
      linarith
    have hex_w : (A ⟨0, hr⟩ \ Bad0).Nonempty := by
      rw [← card_pos]
      by_contra h0
      have hle0 : (A ⟨0, hr⟩ \ Bad0).card = 0 := by omega
      have hsub : A ⟨0, hr⟩ ⊆ Bad0 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hle0)
      have : ((A ⟨0, hr⟩).card : ℝ) ≤ (Bad0.card : ℝ) := by exact_mod_cast card_le_card hsub
      linarith
    obtain ⟨w, hw⟩ := hex_w
    rw [mem_sdiff] at hw
    have hw_notH : w ∉ H := fun h => hw.2 (mem_union_left _ h)
    -- Replace f i0 with w!
    let f' : Fin m ↪ Fin n :=
      ⟨fun i => if i = i0 then w else f i, fun i j heq => by
        dsimp only at heq
        by_cases hi : i = i0 <;> by_cases hj : j = i0
        · exact hi.trans hj.symm
        · simp only [if_pos hi, if_neg hj] at heq
          exact (hw_notH (mem_image.mpr ⟨j, mem_univ _, heq.symm⟩)).elim
        · simp only [if_neg hi, if_pos hj] at heq
          exact (hw_notH (mem_image.mpr ⟨i, mem_univ _, heq⟩)).elim
        · simp only [if_neg hi, if_neg hj] at heq
          exact f.injective heq⟩
    apply hGfree
    refine ⟨f', fun i j hij => ?_⟩
    change G.Adj (if i = i0 then w else f i) (if j = i0 then w else f j)
    by_cases hi : i = i0
    · rw [hi] at hij ⊢
      have hji : j ≠ i0 := (F.ne_of_adj hij).symm
      simp only [↓reduceIte, if_neg hji]
      have hmemN : f j ∈ Nbrs := mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, rfl⟩
      have hw_not_miss : w ∉ A ⟨0, hr⟩ \ B.neighborFinset (f j) := fun h =>
        hw.2 (mem_union_right _ (mem_biUnion.mpr ⟨f j, hmemN, h⟩))
      have hw_nbr : w ∈ B.neighborFinset (f j) := by
        by_contra hn; exact hw_not_miss (mem_sdiff.mpr ⟨hw.1, hn⟩)
      exact hBG ((B.mem_neighborFinset (f j) w).mp hw_nbr).symm
    · by_cases hj : j = i0
      · rw [hj] at hij ⊢
        simp only [if_neg hi, ↓reduceIte]
        have hmemN : f i ∈ Nbrs := mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hij.symm⟩, rfl⟩
        have hw_not_miss : w ∉ A ⟨0, hr⟩ \ B.neighborFinset (f i) := fun h =>
          hw.2 (mem_union_right _ (mem_biUnion.mpr ⟨f i, hmemN, h⟩))
        have hw_nbr : w ∈ B.neighborFinset (f i) := by
          by_contra hn; exact hw_not_miss (mem_sdiff.mpr ⟨hw.1, hn⟩)
        exact hBG ((B.mem_neighborFinset (f i) w).mp hw_nbr)
      · simp only [if_neg hi, if_neg hj]
        have hadjG' : G'.Adj (f i) (f j) := hf i j hij
        have hfi : f i ≠ u := fun h => hi (f.injective (h.trans hi0.symm))
        have hfj : f j ≠ u := fun h => hj (f.injective (h.trans hi0.symm))
        dsimp only [G'] at hadjG'
        rwa [if_neg hfi, if_neg hfj] at hadjG'
  · push Not at hu
    apply hGfree
    refine ⟨f, fun i j hij => ?_⟩
    have hadjG' : G'.Adj (f i) (f j) := hf i j hij
    dsimp only [G'] at hadjG'
    rwa [if_neg (hu i), if_neg (hu j)] at hadjG'

/-- Pigeonhole `r`-step embedding: if `X` has size `≥ L` and every vertex in `X` has `≥ ε₀ * #W i`
blue neighbors in each `W i`, and every vertex in `W i` has `≤ ε₁ * n` non-neighbors in `W j` (`j ≠ i`),
then `B` contains a complete `(r + 1)`-partite subgraph with all parts of size `m`. -/
lemma pigeonhole_multipartite_of_high_degree {n r m : ℕ} (hm : 1 ≤ m)
    (B : SimpleGraph (Fin n))
    (W : Fin r → Finset (Fin n))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 ≤ ε₁)
    (hW_deg : ∀ i j : Fin r, i ≠ j → ∀ v ∈ W i, ((W j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ))
    (hW_small : ∀ i : Fin r, ((r : ℝ) * (m : ℝ) * ε₁ * (n : ℝ)) ≤ (ε₀ / 4) * ((W i).card : ℝ))
    (X : Finset (Fin n))
    (hX_deg : ∀ x ∈ X, ∀ i : Fin r, ε₀ * ((W i).card : ℝ) ≤ ((W i ∩ B.neighborFinset x).card : ℝ))
    (L : ℕ) (hL_def : L = m * (Nat.ceil (4 / ε₀) + 1) ^ r)
    (hX_card : L ≤ X.card)
    (hW_big : ∀ i : Fin r, (m : ℝ) * (2 : ℝ) ^ L ≤ (ε₀ / 4) * ((W i).card : ℝ)) :
    ∃ S : Fin (r + 1) → Finset (Fin n),
      (∀ c, m ≤ (S c).card) ∧
      (∀ c1 c2, c1 ≠ c2 → ∀ u ∈ S c1, ∀ v ∈ S c2, B.Adj u v) := by
  let q := Nat.ceil (4 / ε₀) + 1
  have hq_pos : 1 ≤ q := by omega
  have hq_ge : 4 / ε₀ ≤ (q : ℝ) := by
    have : 4 / ε₀ ≤ (Nat.ceil (4 / ε₀) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (4 / ε₀) : ℝ) ≤ (q : ℝ) := by dsimp only [q]; push_cast; linarith
    linarith
  -- Induct on `t ≤ r`: build `Xt ⊆ X` of size `m * q^(r - t)` and `St 0 ⊆ W 0, ..., St (t-1) ⊆ W (t-1)`
  have hstep : ∀ t : ℕ, t ≤ r →
      ∃ (Xt : Finset (Fin n)) (St : ∀ i : Fin r, i.val < t → Finset (Fin n)),
        Xt ⊆ X ∧ m * q ^ (r - t) ≤ Xt.card ∧
        (∀ i hi, St i hi ⊆ W i) ∧
        (∀ i hi, (St i hi).card = m) ∧
        (∀ i hi, ∀ x ∈ Xt, ∀ y ∈ St i hi, B.Adj x y) ∧
        (∀ i hi j hj, i ≠ j → ∀ a ∈ St i hi, ∀ b ∈ St j hj, B.Adj a b) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨X, fun _ h => (Nat.not_lt_zero _ h).elim, Subset.rfl, by simpa [hL_def] using hX_card,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      intro ht
      obtain ⟨Xt, St, hXtX, hXtCard, hStW, hStCard, hXtAdj, hStAdj⟩ := ih (by omega)
      -- Shrink Xt to exact size `Lcur = m * q^(r - t)` so `Lcur ≤ L`
      let Lcur := m * q ^ (r - t)
      let Lnext := m * q ^ (r - (t + 1))
      have hLcur_eq : Lcur = q * Lnext := by
        dsimp only [Lcur, Lnext]
        have hexp : r - t = (r - (t + 1)) + 1 := by omega
        rw [hexp, pow_succ]; ring
      have hLcur_le : Lcur ≤ L := by
        rw [hL_def]; exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right hq_pos (by omega))
      obtain ⟨A, hAXt, hAcard⟩ := exists_subset_card_eq hXtCard
      let it : Fin r := ⟨t, ht⟩
      -- Good vertices in W it: adjacent to all previously chosen St j (j < t)
      let Wgood := (W it).filter (fun w => ∀ (j : Fin r) (hj : j.val < t), ∀ y ∈ St j hj, B.Adj w y)
      have hWrem_le : ((W it \ Wgood).card : ℝ) ≤ (ε₀ / 4) * ((W it).card : ℝ) := by
        have hsub : W it \ Wgood ⊆
            (univ.filter (fun j : Fin r => j.val < t)).biUnion fun j =>
              if hj : j.val < t then (St j hj).biUnion (fun y => W it \ B.neighborFinset y) else ∅ := by
          intro w hw
          rw [mem_sdiff] at hw
          have hnot : ¬ ∀ (j : Fin r) (hj : j.val < t), ∀ y ∈ St j hj, B.Adj w y := fun h =>
            hw.2 (mem_filter.mpr ⟨hw.1, h⟩)
          push Not at hnot
          obtain ⟨j, hj, y, hy, hnadj⟩ := hnot
          refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, ?_⟩
          rw [dif_pos hj]
          refine mem_biUnion.mpr ⟨y, hy, mem_sdiff.mpr ⟨hw.1, ?_⟩⟩
          intro hm; exact hnadj ((B.mem_neighborFinset y w).mp hm).symm
        have h1 : ((W it \ Wgood).card : ℝ) ≤
            ∑ j ∈ univ.filter (fun j : Fin r => j.val < t),
              ∑ y ∈ (if hj : j.val < t then St j hj else ∅),
                ((W it \ B.neighborFinset y).card : ℝ) := by
          have hnat : (W it \ Wgood).card ≤
              ∑ j ∈ univ.filter (fun j : Fin r => j.val < t),
                (if hj : j.val < t then (St j hj).biUnion (fun y => W it \ B.neighborFinset y) else ∅).card :=
            (card_le_card hsub).trans card_biUnion_le
          have hnat2 : ∑ j ∈ univ.filter (fun j : Fin r => j.val < t),
                (if hj : j.val < t then (St j hj).biUnion (fun y => W it \ B.neighborFinset y) else ∅).card ≤
              ∑ j ∈ univ.filter (fun j : Fin r => j.val < t),
                ∑ y ∈ (if hj : j.val < t then St j hj else ∅), (W it \ B.neighborFinset y).card := by
            refine sum_le_sum fun j _ => ?_
            split_ifs <;> [exact card_biUnion_le; simp]
          exact_mod_cast hnat.trans hnat2
        have h2 : ∑ j ∈ univ.filter (fun j : Fin r => j.val < t),
              ∑ y ∈ (if hj : j.val < t then St j hj else ∅), ((W it \ B.neighborFinset y).card : ℝ) ≤
            (r : ℝ) * (m : ℝ) * ε₁ * (n : ℝ) := by
          have hinner : ∀ j ∈ univ.filter (fun j : Fin r => j.val < t),
              ∑ y ∈ (if hj : j.val < t then St j hj else ∅), ((W it \ B.neighborFinset y).card : ℝ) ≤
              (m : ℝ) * (ε₁ * (n : ℝ)) := by
            intro j hj
            have hjt : j.val < t := (mem_filter.mp hj).2
            rw [dif_pos hjt]
            have hne : j ≠ it := fun h => by have := congrArg Fin.val h; dsimp only [it] at this; omega
            calc ∑ y ∈ St j hjt, ((W it \ B.neighborFinset y).card : ℝ)
                ≤ ∑ _y ∈ St j hjt, (ε₁ * (n : ℝ)) :=
                  sum_le_sum fun y hy => hW_deg j it hne y (hStW j hjt hy)
              _ = (m : ℝ) * (ε₁ * (n : ℝ)) := by rw [sum_const, hStCard j hjt, nsmul_eq_mul]
          calc _ ≤ ∑ _j ∈ univ.filter (fun j : Fin r => j.val < t), ((m : ℝ) * (ε₁ * (n : ℝ))) :=
                sum_le_sum hinner
            _ = (((univ.filter (fun j : Fin r => j.val < t)).card : ℝ)) * ((m : ℝ) * (ε₁ * (n : ℝ))) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ (r : ℝ) * ((m : ℝ) * (ε₁ * (n : ℝ))) := by
                have hle : ((univ.filter (fun j : Fin r => j.val < t)).card : ℝ) ≤ (r : ℝ) := by
                  have : (univ.filter (fun j : Fin r => j.val < t)).card ≤ r := by
                    calc _ ≤ (univ : Finset (Fin r)).card := card_filter_le _ _
                      _ = r := by simp
                  exact_mod_cast this
                exact mul_le_mul_of_nonneg_right hle (by positivity)
            _ = (r : ℝ) * (m : ℝ) * ε₁ * (n : ℝ) := by ring
        exact h1.trans (h2.trans (hW_small it))
      -- Every x ∈ A has ≥ (3/4)*ε₀ * #(W it) neighbors in Wgood
      have hA_deg : ∀ x ∈ A, (3 * ε₀ / 4) * ((W it).card : ℝ) ≤
          ((Wgood ∩ B.neighborFinset x).card : ℝ) := by
        intro x hx
        have h1 := hX_deg x (hXtX (hAXt hx)) it
        have hsub : W it ∩ B.neighborFinset x ⊆ (Wgood ∩ B.neighborFinset x) ∪ (W it \ Wgood) := by
          intro w hw; rw [mem_inter] at hw; by_cases h : w ∈ Wgood
          · exact mem_union_left _ (mem_inter.mpr ⟨h, hw.2⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hw.1, h⟩)
        have hcard_le : ((W it ∩ B.neighborFinset x).card : ℝ) ≤
            ((Wgood ∩ B.neighborFinset x).card : ℝ) + ((W it \ Wgood).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
        linarith
      -- Double count edges between A and Wgood to get ≥ (ε₀/4) * #(W it) vertices w ∈ Wgood
      -- with ≥ Lnext neighbors in A!
      let Wheavy := Wgood.filter (fun w => Lnext ≤ (A.filter (B.Adj w)).card)
      have hWheavy_ge : (ε₀ / 4) * ((W it).card : ℝ) ≤ (Wheavy.card : ℝ) := by
        have hsum_eq : ∑ x ∈ A, (Wgood ∩ B.neighborFinset x).card =
            ∑ w ∈ Wgood, (A.filter (B.Adj w)).card := by
          trans ∑ x ∈ A, ∑ w ∈ Wgood, (if B.Adj x w then 1 else 0)
          · refine sum_congr rfl fun x _ => ?_
            rw [card_eq_sum_ones, ← sum_filter]
            refine sum_congr ?_ (fun _ _ => rfl)
            ext w; simp [SimpleGraph.mem_neighborFinset]
          · rw [sum_comm]
            refine sum_congr rfl fun w _ => ?_
            rw [card_eq_sum_ones, ← sum_filter]
            refine sum_congr ?_ (fun _ _ => rfl)
            ext x; simp [B.adj_comm]
        have hsum_lo : (A.card : ℝ) * ((3 * ε₀ / 4) * ((W it).card : ℝ)) ≤
            ∑ w ∈ Wgood, ((A.filter (B.Adj w)).card : ℝ) := by
          have h1 : (A.card : ℝ) * ((3 * ε₀ / 4) * ((W it).card : ℝ)) ≤
              ∑ x ∈ A, ((Wgood ∩ B.neighborFinset x).card : ℝ) := by
            rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hA_deg
          have h2 : ∑ x ∈ A, ((Wgood ∩ B.neighborFinset x).card : ℝ) =
              ∑ w ∈ Wgood, ((A.filter (B.Adj w)).card : ℝ) := by exact_mod_cast hsum_eq
          linarith
        have hsum_hi : ∑ w ∈ Wgood, ((A.filter (B.Adj w)).card : ℝ) ≤
            (Wheavy.card : ℝ) * (Lcur : ℝ) + ((W it).card : ℝ) * (Lnext : ℝ) := by
          have hpart : Wgood = Wheavy ∪ (Wgood \ Wheavy) := (union_sdiff_of_subset (filter_subset _ _)).symm
          have hdisj : Disjoint Wheavy (Wgood \ Wheavy) := disjoint_sdiff
          rw [hpart, sum_union hdisj]
          have ha : ∑ w ∈ Wheavy, ((A.filter (B.Adj w)).card : ℝ) ≤ (Wheavy.card : ℝ) * (Lcur : ℝ) := by
            calc _ ≤ ∑ _w ∈ Wheavy, (Lcur : ℝ) := sum_le_sum fun w _ => by
                    dsimp only [Lcur]; rw [← hAcard]; exact_mod_cast card_filter_le _ _
              _ = (Wheavy.card : ℝ) * (Lcur : ℝ) := by rw [sum_const, nsmul_eq_mul]
          have hb : ∑ w ∈ Wgood \ Wheavy, ((A.filter (B.Adj w)).card : ℝ) ≤
              ((W it).card : ℝ) * (Lnext : ℝ) := by
            calc _ ≤ ∑ _w ∈ Wgood \ Wheavy, (Lnext : ℝ) := sum_le_sum fun w hw => by
                    have hnot : ¬ (Lnext ≤ (A.filter (B.Adj w)).card) := fun h =>
                      (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, h⟩)
                    exact_mod_cast (Nat.lt_of_not_ge hnot).le
              _ = ((Wgood \ Wheavy).card : ℝ) * (Lnext : ℝ) := by rw [sum_const, nsmul_eq_mul]
              _ ≤ ((W it).card : ℝ) * (Lnext : ℝ) := by
                  have hsub : Wgood \ Wheavy ⊆ W it := sdiff_subset.trans (filter_subset _ _)
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)
          linarith
        have hLcur_pos : (0 : ℝ) < (Lcur : ℝ) := by
          have : 0 < Lcur := by dsimp only [Lcur]; exact Nat.mul_pos hm (pow_pos hq_pos _)
          exact_mod_cast this
        have hLnext_le : (Lnext : ℝ) ≤ (ε₀ / 4) * (Lcur : ℝ) := by
          have h1 : (Lcur : ℝ) = (q : ℝ) * (Lnext : ℝ) := by exact_mod_cast hLcur_eq
          have h2 : (4 / ε₀) * (Lnext : ℝ) ≤ (Lcur : ℝ) := by
            rw [h1]; exact mul_le_mul_of_nonneg_right hq_ge (Nat.cast_nonneg _)
          have h3 : 4 * (Lnext : ℝ) ≤ ε₀ * (Lcur : ℝ) := by
            have := mul_le_mul_of_nonneg_left h2 hε₀.le
            have : ε₀ * (4 / ε₀ * (Lnext : ℝ)) = 4 * (Lnext : ℝ) := by field_simp
            linarith
          linarith
        rw [hAcard] at hsum_lo
        nlinarith [hsum_lo, hsum_hi, hLnext_le, Nat.cast_nonneg (α := ℝ) (W it).card]
      -- Pigeonhole: map each w ∈ Wheavy to A.filter (B.Adj w) ∈ A.powerset!
      have hpow_le : A.powerset.card * m ≤ Wheavy.card := by
        have h1 : (A.powerset.card : ℝ) * (m : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ L := by
          rw [card_powerset, hAcard, Nat.cast_pow, Nat.cast_ofNat]
          have : (2 : ℝ) ^ Lcur ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hLcur_le
          nlinarith
        have h2 : (A.powerset.card : ℝ) * (m : ℝ) ≤ (Wheavy.card : ℝ) :=
          h1.trans ((hW_big it).trans hWheavy_ge)
        exact_mod_cast h2
      obtain ⟨N0, hN0_mem, hfiber⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
        (f := fun w => A.filter (B.Adj w))
        (fun w _ => mem_powerset.mpr (filter_subset _ _)) ⟨∅, empty_mem_powerset A⟩ hpow_le
      -- Pick m vertices S_new from the fiber, and Lnext vertices X_new from N0
      obtain ⟨Snew, hSnew_sub, hSnew_card⟩ := exists_subset_card_eq hfiber
      have hSnew_ne : Snew.Nonempty := card_pos.mp (by omega)
      obtain ⟨w0, hw0⟩ := hSnew_ne
      have hw0_f := mem_filter.mp (hSnew_sub hw0)
      have hN0_card : Lnext ≤ N0.card := by
        rw [← hw0_f.2]
        exact (mem_filter.mp hw0_f.1).2
      have hN0_subA : N0 ⊆ A := mem_powerset.mp hN0_mem
      -- Define St' extending St with Snew at index it
      let St' : ∀ i : Fin r, i.val < t + 1 → Finset (Fin n) := fun i hi =>
        if h : i.val < t then St i h else Snew
      refine ⟨N0, St', hN0_subA.trans (hAXt.trans hXtX), hN0_card, ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only [St']; split_ifs with h
        · exact hStW i h
        · have heq : i = it := Fin.ext (by dsimp only [it]; omega)
          rw [heq]
          exact hSnew_sub.trans ((filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _)))
      · intro i hi
        dsimp only [St']; split_ifs with h
        · exact hStCard i h
        · exact hSnew_card
      · intro i hi x hx y hy
        dsimp only [St'] at hy; split_ifs at hy with h
        · exact hXtAdj i h x (hAXt (hN0_subA hx)) y hy
        · have hyf := mem_filter.mp (hSnew_sub hy)
          rw [← hyf.2] at hx
          exact (mem_filter.mp hx).2.symm
      · intro i hi j hj hij a ha b hb
        dsimp only [St'] at ha hb
        by_cases h1 : i.val < t <;> by_cases h2 : j.val < t
        · rw [dif_pos h1] at ha; rw [dif_pos h2] at hb
          exact hStAdj i h1 j h2 hij a ha b hb
        · rw [dif_pos h1] at ha; rw [dif_neg h2] at hb
          have hbf := (mem_filter.mp (hSnew_sub hb)).1
          have hbg := (mem_filter.mp hbf).1
          exact ((mem_filter.mp hbg).2 i h1 a ha).symm
        · rw [dif_neg h1] at ha; rw [dif_pos h2] at hb
          have haf := (mem_filter.mp (hSnew_sub ha)).1
          have hag := (mem_filter.mp haf).1
          exact (mem_filter.mp hag).2 j h2 b hb
        · exfalso
          exact hij (Fin.ext (by omega))
  obtain ⟨Xr, Sr, _, hXrCard, _, hSrCard, hXrAdj, hSrAdj⟩ := hstep r le_rfl
  let S : Fin (r + 1) → Finset (Fin n) := fun c =>
    if h : c.val < r then Sr ⟨c.val, h⟩ h else Xr
  refine ⟨S, fun c => ?_, fun c1 c2 hne u hu v hv => ?_⟩
  · dsimp only [S]; split_ifs with h
    · exact (hSrCard ⟨c.val, h⟩ h).ge
    · simpa using hXrCard
  · dsimp only [S] at hu hv
    by_cases h1 : c1.val < r <;> by_cases h2 : c2.val < r
    · rw [dif_pos h1] at hu; rw [dif_pos h2] at hv
      have hne' : (⟨c1.val, h1⟩ : Fin r) ≠ ⟨c2.val, h2⟩ := fun h =>
        hne (Fin.ext (by simpa using congrArg Fin.val h))
      exact hSrAdj ⟨c1.val, h1⟩ h1 ⟨c2.val, h2⟩ h2 hne' u hu v hv
    · rw [dif_pos h1] at hu; rw [dif_neg h2] at hv
      exact (hXrAdj ⟨c1.val, h1⟩ h1 v hv u hu).symm
    · rw [dif_neg h1] at hu; rw [dif_pos h2] at hv
      exact hXrAdj ⟨c2.val, h2⟩ h2 u hu v hv
    · exfalso; exact hne (Fin.ext (by omega))

/-- Greedily pick a `B`-clique of size `I.card` across disjoint subsets `S i ⊆ W i` (`i ∈ I`). -/
lemma greedy_common_clique {n r : ℕ} (B : SimpleGraph (Fin n))
    (W S : Fin r → Finset (Fin n)) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hSW : ∀ i, S i ⊆ W i)
    (hW_deg : ∀ i j : Fin r, i ≠ j → ∀ v ∈ W i, ((W j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ)) :
    ∀ (I : Finset (Fin r)),
      (∀ i ∈ I, ((I.card : ℝ) * ε₁ * (n : ℝ)) < ((S i).card : ℝ)) →
      ∃ T : Finset (Fin n), T ⊆ I.biUnion S ∧ B.IsNClique I.card T := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, empty_subset _, by simp [SimpleGraph.isNClique_iff]⟩
  | @insert a I ha ih =>
    intro hbig
    have hbigI : ∀ i ∈ I, ((I.card : ℝ) * ε₁ * (n : ℝ)) < ((S i).card : ℝ) := by
      intro i hi
      have h1 := hbig i (mem_insert_of_mem hi)
      rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at h1
      have hε_nn : 0 ≤ ε₁ * (n : ℝ) := by positivity
      nlinarith
    obtain ⟨T, hTsub, hTcl⟩ := ih hbigI
    -- Pick v ∈ S a adjacent in B to all y ∈ T
    let Bad := T.biUnion (fun y => W a \ B.neighborFinset y)
    have hBad_lt : (Bad.card : ℝ) < ((S a).card : ℝ) := by
      have h1 : (Bad.card : ℝ) ≤ ∑ y ∈ T, ((W a \ B.neighborFinset y).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      have h2 : ∑ y ∈ T, ((W a \ B.neighborFinset y).card : ℝ) ≤
          (I.card : ℝ) * (ε₁ * (n : ℝ)) := by
        calc ∑ y ∈ T, ((W a \ B.neighborFinset y).card : ℝ)
            ≤ ∑ _y ∈ T, (ε₁ * (n : ℝ)) := by
              refine sum_le_sum fun y hy => ?_
              obtain ⟨j, hjI, hyS⟩ := mem_biUnion.mp (hTsub hy)
              have hja : j ≠ a := fun h => ha (h ▸ hjI)
              exact hW_deg j a hja y (hSW j hyS)
          _ = (T.card : ℝ) * (ε₁ * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
          _ = (I.card : ℝ) * (ε₁ * (n : ℝ)) := by rw [hTcl.2]
      have h3 := hbig a (mem_insert_self _ _)
      rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at h3
      have hε_nn : 0 ≤ ε₁ * (n : ℝ) := by positivity
      nlinarith
    have hex_v : (S a \ Bad).Nonempty := by
      rw [← card_pos]
      by_contra h0
      have hle0 : (S a \ Bad).card = 0 := by omega
      have hsub : S a ⊆ Bad := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hle0)
      have : ((S a).card : ℝ) ≤ (Bad.card : ℝ) := by exact_mod_cast card_le_card hsub
      linarith
    obtain ⟨v, hv⟩ := hex_v
    rw [mem_sdiff] at hv
    have hv_adj : ∀ y ∈ T, B.Adj v y := fun y hy => by
      have hnot : v ∉ W a \ B.neighborFinset y := fun hm =>
        hv.2 (mem_biUnion.mpr ⟨y, hy, hm⟩)
      have hmem : v ∈ B.neighborFinset y := by
        by_contra h; exact hnot (mem_sdiff.mpr ⟨hSW a hv.1, h⟩)
      exact ((B.mem_neighborFinset y v).mp hmem).symm
    have hv_notT : v ∉ T := fun hm => B.loopless.irrefl v (hv_adj v hm)
    refine ⟨insert v T, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_biUnion.mpr ⟨a, mem_insert_self _ _, hv.1⟩
      · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp (hTsub hx)
        exact mem_biUnion.mpr ⟨j, mem_insert_of_mem hj, hxj⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hv_adj y hy
      · exact (hv_adj x hx).symm
      · exact hTcl.1 hx hy hxy
    · rw [card_insert_of_notMem hv_notT, card_insert_of_notMem ha, hTcl.2]

/-! ### Part 5: Gluing regularity stability, vertex rewiring, and red-edge localization -/

lemma chromaticNumber_decomp {m k : ℕ} (F : SimpleGraph (Fin m))
    (hk : 3 ≤ k) (hχ : (k : ℕ∞) < F.chromaticNumber) :
    ∃ r : ℕ, k ≤ r ∧ r + 1 ≤ m ∧ F.Colorable (r + 1) ∧ ¬ F.Colorable r ∧
      ∀ n : ℕ, ¬ ContainsCopy F (⊥ : SimpleGraph (Fin n)) := by
  have hcol_m : F.Colorable m :=
    ⟨SimpleGraph.Coloring.mk id (fun h => F.ne_of_adj h)⟩
  have hχ_le : F.chromaticNumber ≤ (m : ℕ∞) := hcol_m.chromaticNumber_le
  have hχ_ne_top : F.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hχ_le
  let χ := F.chromaticNumber.toNat
  have hχ_eq : (χ : ℕ∞) = F.chromaticNumber := ENat.natCast_toNat hχ_ne_top
  have hk_lt_χ : k < χ := by
    rw [← hχ_eq] at hχ; exact_mod_cast hχ
  have hχ_le_m : χ ≤ m := by
    rw [← hχ_eq] at hχ_le; exact_mod_cast hχ_le
  refine ⟨χ - 1, by omega, by omega, ?_, ?_, ?_⟩
  · have h1 : χ - 1 + 1 = χ := by omega
    rw [h1]
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hχ_eq])
  · intro hcr
    have hle : F.chromaticNumber ≤ ((χ - 1 : ℕ) : ℕ∞) := hcr.chromaticNumber_le
    rw [← hχ_eq] at hle
    have : χ ≤ χ - 1 := by exact_mod_cast hle
    omega
  · intro n ⟨f, hf⟩
    have hnot1 : ¬ F.Colorable 1 := by
      intro hc1
      have hle : F.chromaticNumber ≤ (1 : ℕ∞) := hc1.chromaticNumber_le
      have hk1 : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
      exact not_lt.mpr hle (hk1.trans hχ)
    have hex_edge : ∃ i j : Fin m, F.Adj i j := by
      by_contra hno
      push Not at hno
      apply hnot1
      exact ⟨SimpleGraph.Coloring.mk (fun _ => (⟨0, by omega⟩ : Fin 1))
        (fun h => (hno _ _ h).elim)⟩
    obtain ⟨i, j, hij⟩ := hex_edge
    exact hf i j hij

/-- Balanced part sizes from a near-Turán coloring of a graph `R`. -/
lemma balanced_classes_of_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj] {r : ℕ} (hr : 1 ≤ r)
    (col : V → Fin r) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmono : (monoEdges R col : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2)
    (hedge : (((r - 1 : ℝ) / (2 * (r : ℝ))) - δ) * (Fintype.card V : ℝ) ^ 2
      ≤ (R.edgeFinset.card : ℝ)) :
    ∀ i : Fin r,
      |(((univ.filter (fun v : V => col v = i)).card : ℝ) - (Fintype.card V : ℝ) / (r : ℝ))|
        ≤ 2 * Real.sqrt δ * (Fintype.card V : ℝ) := by
  let M : ℝ := Fintype.card V
  let C : Fin r → Finset V := fun i => univ.filter (fun v => col v = i)
  have hcross_ge : 2 * ((R.edgeFinset.card : ℝ) - (monoEdges R col : ℝ)) ≤
      M ^ 2 - ∑ i : Fin r, ((C i).card : ℝ) ^ 2 := by
    let AdjAll := (univ ×ˢ univ).filter (fun p : V × V => R.Adj p.1 p.2)
    let AdjMono := (univ ×ˢ univ).filter (fun p : V × V => R.Adj p.1 p.2 ∧ col p.1 = col p.2)
    let AdjCross := (univ ×ˢ univ).filter (fun p : V × V => R.Adj p.1 p.2 ∧ col p.1 ≠ col p.2)
    let AllCross := (univ ×ˢ univ).filter (fun p : V × V => col p.1 ≠ col p.2)
    let AllMono := (univ ×ˢ univ).filter (fun p : V × V => col p.1 = col p.2)
    have h1 : AdjAll.card = AdjMono.card + AdjCross.card := by
      have hp : AdjAll = AdjMono ∪ AdjCross := by
        ext ⟨u, v⟩; simp only [AdjAll, AdjMono, AdjCross, mem_union, mem_filter, mem_product,
          mem_univ, true_and]; by_cases h : col u = col v <;> tauto
      have hd : Disjoint AdjMono AdjCross := Finset.disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
      rw [hp, card_union_of_disjoint hd]
    have h2 : AdjCross.card ≤ AllCross.card := card_le_card fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
    have h3 : AllCross.card + AllMono.card = Fintype.card V * Fintype.card V := by
      have hp : (univ : Finset (V × V)) = AllCross ∪ AllMono := by
        ext ⟨u, v⟩; simp only [AllCross, AllMono, mem_union, mem_filter, mem_product, mem_univ,
          true_and]; tauto
      have hd : Disjoint AllCross AllMono := Finset.disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hcard : (univ : Finset (V × V)).card = Fintype.card V * Fintype.card V := by
        rw [card_univ, Fintype.card_prod]
      rw [← hcard, hp, card_union_of_disjoint hd]
    have h4 : AllMono.card = ∑ i : Fin r, (C i).card * (C i).card := by
      have hp : AllMono = univ.biUnion (fun i : Fin r => C i ×ˢ C i) := by
        ext ⟨u, v⟩
        simp only [AllMono, C, mem_filter, mem_product, mem_univ, true_and, mem_biUnion]
        exact ⟨fun h => ⟨col u, rfl, h.symm⟩, fun ⟨i, h1, h2⟩ => h1.trans h2.symm⟩
      have hd : Set.PairwiseDisjoint (univ : Finset (Fin r)) (fun i => C i ×ˢ C i) := by
        intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hij ((mem_filter.mp (mem_product.mp h1).1).2.symm.trans (mem_filter.mp (mem_product.mp h2).1).2)
      rw [hp, card_biUnion hd]
      exact sum_congr rfl fun i _ => card_product (C i) (C i)
    have hE : AdjAll.card = 2 * R.edgeFinset.card := card_adj_ordered_eq_two_mul R
    have hM_ord : AdjMono.card = 2 * monoEdges R col := card_mono_ordered_eq_two_mul R col
    have hnat : 2 * R.edgeFinset.card + ∑ i : Fin r, (C i).card * (C i).card ≤
        2 * monoEdges R col + Fintype.card V * Fintype.card V := by omega
    have hR : 2 * (R.edgeFinset.card : ℝ) + ∑ i : Fin r, ((C i).card : ℝ) ^ 2 ≤
        2 * (monoEdges R col : ℝ) + M ^ 2 := by
      have : (2 * R.edgeFinset.card + ∑ i : Fin r, (C i).card * (C i).card : ℝ) ≤
          (2 * monoEdges R col + Fintype.card V * Fintype.card V : ℝ) := by exact_mod_cast hnat
      push_cast at this
      simp_rw [sq]
      linarith
    linarith
  have hsumC : ∑ i : Fin r, ((C i).card : ℝ) = M := by
    have hnat : ∑ i : Fin r, (C i).card = Fintype.card V := by
      rw [← card_biUnion]
      · congr 1; ext v; simp [C]
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun v h1 h2 =>
          hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    dsimp only [M]; exact_mod_cast hnat
  have hvar : ∑ i : Fin r, (((C i).card : ℝ) - M / (r : ℝ)) ^ 2 =
      (∑ i : Fin r, ((C i).card : ℝ) ^ 2) - M ^ 2 / (r : ℝ) := by
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have h1 : ∑ i : Fin r, (((C i).card : ℝ) - M / (r : ℝ)) ^ 2 =
        (∑ i : Fin r, ((C i).card : ℝ) ^ 2) - 2 * (M / (r : ℝ)) * (∑ i : Fin r, ((C i).card : ℝ))
          + ∑ _i : Fin r, (M / (r : ℝ)) ^ 2 := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
      congr 1; congr 1
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => by ring
    rw [h1, hsumC, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hsum_sq_le : ∑ i : Fin r, (((C i).card : ℝ) - M / (r : ℝ)) ^ 2 ≤ 4 * δ * M ^ 2 := by
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have hid : M ^ 2 - M ^ 2 / (r : ℝ) = 2 * (((r - 1 : ℝ) / (2 * (r : ℝ))) * M ^ 2) := by
      field_simp
    linarith [hcross_ge, hmono, hedge, hvar, hid]
  intro i
  have hterm : (((C i).card : ℝ) - M / (r : ℝ)) ^ 2 ≤ 4 * δ * M ^ 2 :=
    (single_le_sum (f := fun j => (((C j).card : ℝ) - M / (r : ℝ)) ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans hsum_sq_le
  have hsq : |((C i).card : ℝ) - M / (r : ℝ)| ^ 2 ≤ (2 * Real.sqrt δ * M) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hδ]
    linarith
  nlinarith [abs_nonneg (((C i).card : ℝ) - M / (r : ℝ)),
    show 0 ≤ 2 * Real.sqrt δ * M by positivity]

/-- Lifting a coloring `colR` of the reduced graph `R` to an `r`-partition `A` of `Fin n`. -/
lemma lift_reduced_coloring {n r : ℕ}
    (B : SimpleGraph (Fin n))
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    (ε d : ℝ) (colR : P.parts → Fin r) :
    let A : Fin r → Finset (Fin n) := fun i =>
      (P.parts.attach.filter (fun U => colR U = i)).biUnion Subtype.val
    let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)
    let R := reducedGraph B P ε d
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ v : Fin n, ∃ i : Fin r, v ∈ A i) ∧
    (∀ i : Fin r,
      let ci := (univ.filter (fun U : P.parts => colR U = i)).card
      ci * (n / P.parts.card) ≤ (A i).card ∧ (A i).card ≤ ci * (n / P.parts.card + 1)) ∧
    (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card
      ≤ Bad.card + 2 * monoEdges R colR * (n / P.parts.card + 1) ^ 2) := by
  intro A Bad R
  have hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨U1, hU1, hvU1⟩ := mem_biUnion.mp hv1
    obtain ⟨U2, hU2, hvU2⟩ := mem_biUnion.mp hv2
    have hUeq : U1 = U2 := Subtype.ext (P.eq_of_mem_parts U1.prop U2.prop hvU1 hvU2)
    exact hij ((mem_filter.mp hU1).2.symm.trans (hUeq ▸ (mem_filter.mp hU2).2))
  have hcov : ∀ v : Fin n, ∃ i : Fin r, v ∈ A i := by
    intro v
    let U : P.parts := ⟨P.part v, P.part_mem.mpr (mem_univ v)⟩
    exact ⟨colR U, mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, P.mem_part (mem_univ v)⟩⟩
  have hcardA : ∀ i : Fin r,
      let ci := (univ.filter (fun U : P.parts => colR U = i)).card
      ci * (n / P.parts.card) ≤ (A i).card ∧ (A i).card ≤ ci * (n / P.parts.card + 1) := by
    intro i ci
    have hpd : Set.PairwiseDisjoint
        ((P.parts.attach.filter (fun U => colR U = i)) : Set P.parts) Subtype.val := by
      intro U1 _ U2 _ hne
      exact P.disjoint U1.prop U2.prop (fun h => hne (Subtype.ext h))
    have hcard_eq : (A i).card = ∑ U ∈ P.parts.attach.filter (fun U => colR U = i), U.val.card :=
      card_biUnion hpd
    have hci_eq : (P.parts.attach.filter (fun U => colR U = i)).card = ci := by
      dsimp only [ci]; congr 1
    rw [hcard_eq]
    constructor
    · calc ci * (n / P.parts.card)
          = ∑ _U ∈ P.parts.attach.filter (fun U => colR U = i), (n / P.parts.card) := by
            rw [sum_const, hci_eq, smul_eq_mul]
        _ ≤ ∑ U ∈ P.parts.attach.filter (fun U => colR U = i), U.val.card := by
            refine sum_le_sum fun U _ => ?_
            simpa [card_univ, Fintype.card_fin] using hP.average_le_card_part U.prop
    · calc ∑ U ∈ P.parts.attach.filter (fun U => colR U = i), U.val.card
          ≤ ∑ _U ∈ P.parts.attach.filter (fun U => colR U = i), (n / P.parts.card + 1) := by
            refine sum_le_sum fun U _ => ?_
            simpa [card_univ, Fintype.card_fin] using hP.card_part_le_average_add_one U.prop
        _ = ci * (n / P.parts.card + 1) := by rw [sum_const, hci_eq, smul_eq_mul]
  refine ⟨hdisj, hcov, hcardA, ?_⟩
  let IntE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)
  let MonoR := (univ ×ˢ univ).filter (fun q : P.parts × P.parts =>
    R.Adj q.1 q.2 ∧ colR q.1 = colR q.2)
  have hsub : IntE ⊆ Bad ∪ MonoR.biUnion (fun q => q.1.val ×ˢ q.2.val) := by
    rintro ⟨x, y⟩ hxy
    simp only [IntE, mem_filter, mem_product, mem_univ, true_and] at hxy
    obtain ⟨hadj, i, hxA, hyA⟩ := hxy
    by_cases hred : (B.regularityReduced P ε d).Adj x y
    · apply mem_union_right
      obtain ⟨_, U, hU, V, hV, hxU, hyV, hUV, hunif, hdens⟩ := hred
      let U' : P.parts := ⟨U, hU⟩
      let V' : P.parts := ⟨V, hV⟩
      have hcolU : colR U' = i := by
        obtain ⟨U0, hU0, hxU0⟩ := mem_biUnion.mp hxA
        have heq : U' = U0 := Subtype.ext (P.eq_of_mem_parts hU U0.prop hxU hxU0)
        rw [heq]; exact (mem_filter.mp hU0).2
      have hcolV : colR V' = i := by
        obtain ⟨V0, hV0, hyV0⟩ := mem_biUnion.mp hyA
        have heq : V' = V0 := Subtype.ext (P.eq_of_mem_parts hV V0.prop hyV hyV0)
        rw [heq]; exact (mem_filter.mp hV0).2
      refine mem_biUnion.mpr ⟨(U', V'), ?_, mem_product.mpr ⟨hxU, hyV⟩⟩
      refine mem_filter.mpr ⟨mem_univ _, ⟨?_, hcolU.trans hcolV.symm⟩⟩
      exact ⟨fun h => hUV (congrArg Subtype.val h), hunif, hdens⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hadj, hred⟩)
  have hMonoR_card : MonoR.card = 2 * monoEdges R colR := card_mono_ordered_eq_two_mul R colR
  calc IntE.card
      ≤ Bad.card + (MonoR.biUnion (fun q => q.1.val ×ˢ q.2.val)).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ Bad.card + ∑ q ∈ MonoR, (q.1.val ×ˢ q.2.val).card :=
        Nat.add_le_add_left card_biUnion_le _
    _ ≤ Bad.card + ∑ _q ∈ MonoR, (n / P.parts.card + 1) ^ 2 := by
        refine Nat.add_le_add_left (sum_le_sum fun q _ => ?_) _
        rw [card_product, sq]
        exact Nat.mul_le_mul
          (by simpa [card_univ, Fintype.card_fin] using hP.card_part_le_average_add_one q.1.prop)
          (by simpa [card_univ, Fintype.card_fin] using hP.card_part_le_average_add_one q.2.prop)
    _ = Bad.card + 2 * monoEdges R colR * (n / P.parts.card + 1) ^ 2 := by
        rw [sum_const, hMonoR_card, smul_eq_mul]

/-- Helper for `stability_of_F_free`: transferring the `k`-clique lower bound from `B` to `R`. -/
lemma reduced_cliques_lower {n r k : ℕ} (hk : 2 ≤ k)
    (B : SimpleGraph (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    {ε d η ηR : ℝ} (hηR : 0 < ηR) (hη_le : η ≤ ηR / 4)
    (hM1 : 1 ≤ P.parts.card) (hn_pos : 0 < n)
    (hpow_fac : (1 + (P.parts.card : ℝ) / (n : ℝ)) ^ k ≤ 1 + ηR / 4)
    (hBad_le : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)).card : ℝ)
      ≤ (ηR / 4) * (n : ℝ) ^ 2)
    (hBcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ)) :
    ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (Fintype.card P.parts : ℝ) ^ k
      ≤ (((reducedGraph B P ε d).cliqueFinset k).card : ℝ) := by
  let M := P.parts.card
  let R := reducedGraph B P ε d
  let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hcard_red := card_cliques_le_reduced hk B P hP ε d
  have hcard_redR : ((B.cliqueFinset k).card : ℝ) ≤
      ((R.cliqueFinset k).card : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ k +
      (Bad.card : ℝ) * (n : ℝ) ^ (k - 2) := by
    have : ((B.cliqueFinset k).card : ℝ) ≤
        ((R.cliqueFinset k).card * (n / M + 1) ^ k + Bad.card * n ^ (k - 2) : ℕ) := by
      exact_mod_cast hcard_red
    push_cast at this; exact this
  have hdiv_le : ((n / M : ℕ) : ℝ) + 1 ≤ ((n : ℝ) / (M : ℝ)) * (1 + (M : ℝ) / (n : ℝ)) := by
    have h1 : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := Nat.cast_div_le
    have h2 : ((n : ℝ) / (M : ℝ)) * (1 + (M : ℝ) / (n : ℝ)) = (n : ℝ) / (M : ℝ) + 1 := by field_simp
    linarith
  have hBad_k : (Bad.card : ℝ) * (n : ℝ) ^ (k - 2) ≤ (ηR / 4) * (n : ℝ) ^ k := by
    have hnk : (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) = (n : ℝ) ^ k := by rw [← pow_add]; congr 1; omega
    calc (Bad.card : ℝ) * (n : ℝ) ^ (k - 2)
        ≤ ((ηR / 4) * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_right hBad_le (by positivity)
      _ = (ηR / 4) * (n : ℝ) ^ k := by rw [mul_assoc, hnk]
  have hR_le_Mk : ((R.cliqueFinset k).card : ℝ) ≤ (M : ℝ) ^ k := by
    have h1 : (R.cliqueFinset k).card ≤ (univ.powersetCard k).card :=
      card_le_card fun K hK => mem_powersetCard.mpr ⟨subset_univ _, (mem_cliqueFinset_iff.mp hK).2⟩
    have h2 : (univ.powersetCard k : Finset (Finset P.parts)).card = M.choose k := by
      rw [card_powersetCard, card_univ, Fintype.card_coe]
    exact_mod_cast h1.trans (h2 ▸ Nat.choose_le_pow M k)
  have hterm_R : ((R.cliqueFinset k).card : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ k ≤
      ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k + (ηR / 4) * (n : ℝ) ^ k := by
    calc ((R.cliqueFinset k).card : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ k
        ≤ ((R.cliqueFinset k).card : ℝ) * (((n : ℝ) / (M : ℝ)) * (1 + (M : ℝ) / (n : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le k) (Nat.cast_nonneg _)
      _ = ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k * (1 + (M : ℝ) / (n : ℝ)) ^ k := by
          rw [mul_pow]; ring
      _ ≤ ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k * (1 + ηR / 4) :=
          mul_le_mul_of_nonneg_left hpow_fac (by positivity)
      _ = ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k +
          ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k * (ηR / 4) := by ring
      _ ≤ ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k + (ηR / 4) * (n : ℝ) ^ k := by
          have h1 : ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k ≤ (n : ℝ) ^ k := by
            rw [div_pow]
            calc ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) ^ k / (M : ℝ) ^ k)
                ≤ (M : ℝ) ^ k * ((n : ℝ) ^ k / (M : ℝ) ^ k) :=
                  mul_le_mul_of_nonneg_right hR_le_Mk (by positivity)
              _ = (n : ℝ) ^ k := mul_div_cancel₀ _ (by positivity)
          nlinarith
  have hcomb : ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (n : ℝ) ^ k ≤
      ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k := by
    have hη_n : η * (n : ℝ) ^ k ≤ (ηR / 4) * (n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hη_le (by positivity)
    have hηR_n : (0 : ℝ) < ηR * (n : ℝ) ^ k := mul_pos hηR (by positivity)
    have hsub1 : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k =
        ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k - η * (n : ℝ) ^ k := by ring
    have hsub2 : ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (n : ℝ) ^ k =
        ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k - ηR * (n : ℝ) ^ k := by ring
    linarith [hBcl, hcard_redR, hterm_R, hBad_k, hη_n, hηR_n, hsub1, hsub2]
  rw [Fintype.card_coe]
  rw [div_pow] at hcomb
  have h1 := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ) ≤ (M : ℝ) ^ k / (n : ℝ) ^ k by positivity)
  have hlhs : ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (n : ℝ) ^ k * ((M : ℝ) ^ k / (n : ℝ) ^ k) =
      ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (M : ℝ) ^ k := by field_simp
  have hrhs : ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) ^ k / (M : ℝ) ^ k) * ((M : ℝ) ^ k / (n : ℝ) ^ k) =
      ((R.cliqueFinset k).card : ℝ) := by field_simp
  linarith

/-- Helper for `stability_of_F_free`: lifting part-size balance from `R` to `A`. -/
lemma lifted_part_balance {n r M ci ai : ℕ} (hM1 : 1 ≤ M) (hn_pos : 0 < n)
    {δ' : ℝ} (hδ' : 0 < δ') (hci_le : ci ≤ M)
    (hci_bal : |(ci : ℝ) - (M : ℝ) / (r : ℝ)| ≤ (δ' / 2) * (M : ℝ))
    (hM_small : (M : ℝ) ≤ (δ' / 4) * (n : ℝ))
    (hlo : ci * (n / M) ≤ ai) (hhi : ai ≤ ci * (n / M + 1)) :
    |(ai : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ' * (n : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hdiv_hi : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := Nat.cast_div_le
  have hdiv_lo : (n : ℝ) / (M : ℝ) - 1 ≤ ((n / M : ℕ) : ℝ) := by
    have hlt : n < (n / M + 1) * M := by have := Nat.lt_mul_div_succ n hM1; linarith
    have hltR : (n : ℝ) < (((n / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hM_pos]; linarith
  have hA_lo : (ci : ℝ) * ((n : ℝ) / (M : ℝ) - 1) ≤ (ai : ℝ) :=
    (mul_le_mul_of_nonneg_left hdiv_lo (Nat.cast_nonneg _)).trans (by exact_mod_cast hlo)
  have hA_hi : (ai : ℝ) ≤ (ci : ℝ) * ((n : ℝ) / (M : ℝ) + 1) := by
    have h1 : (ai : ℝ) ≤ (ci : ℝ) * (((n / M : ℕ) : ℝ) + 1) := by exact_mod_cast hhi
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hci_le_M : (ci : ℝ) ≤ (M : ℝ) := by exact_mod_cast hci_le
  have hci_lo : (M : ℝ) / (r : ℝ) - (δ' / 2) * (M : ℝ) ≤ (ci : ℝ) := by
    linarith [(abs_le.mp hci_bal).1]
  have hci_hi : (ci : ℝ) ≤ (M : ℝ) / (r : ℝ) + (δ' / 2) * (M : ℝ) := by
    linarith [(abs_le.mp hci_bal).2]
  have hprod_lo : ((M : ℝ) / (r : ℝ) - (δ' / 2) * (M : ℝ)) * ((n : ℝ) / (M : ℝ)) =
      (n : ℝ) / (r : ℝ) - (δ' / 2) * (n : ℝ) := by field_simp
  have hprod_hi : ((M : ℝ) / (r : ℝ) + (δ' / 2) * (M : ℝ)) * ((n : ℝ) / (M : ℝ)) =
      (n : ℝ) / (r : ℝ) + (δ' / 2) * (n : ℝ) := by field_simp
  rw [abs_le]
  constructor
  · have h1 : (ci : ℝ) * ((n : ℝ) / (M : ℝ)) - (ci : ℝ) ≤ (ai : ℝ) := by linarith
    have h2 : ((M : ℝ) / (r : ℝ) - (δ' / 2) * (M : ℝ)) * ((n : ℝ) / (M : ℝ)) ≤
        (ci : ℝ) * ((n : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_right hci_lo (by positivity)
    linarith
  · have h1 : (ai : ℝ) ≤ (ci : ℝ) * ((n : ℝ) / (M : ℝ)) + (ci : ℝ) := by linarith
    have h2 : (ci : ℝ) * ((n : ℝ) / (M : ℝ)) ≤
        ((M : ℝ) / (r : ℝ) + (δ' / 2) * (M : ℝ)) * ((n : ℝ) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hci_hi (by positivity)
    linarith

/-- Helper for `stability_of_F_free`: turn a coloring of `R` into the desired partition `A` of `Fin n`. -/
lemma stability_from_reduced_coloring {n r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    (B : SimpleGraph (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    {ε d δ δ' δ_int δR η : ℝ} (hδ'_pos : 0 < δ') (hδ'_le_δ : δ' ≤ δ)
    (hδ'_4r : δ' ≤ 1 / (4 * (r : ℝ)))
    (hδ_int_le : δ_int ≤ δ')
    (hδ_int_K : (2 * ((k : ℝ) ^ 2 * (2 * (r : ℝ)) ^ (k - 2)) + 1) * δ_int ≤ δ')
    (hδR_pos : 0 < δR) (hδR_12 : δR ≤ δ_int / 12) (hδR_sq : δR ≤ (δ' / 4) ^ 2)
    (hη_le : η ≤ δ_int)
    (hM1 : 1 ≤ P.parts.card) (hM_le_n : P.parts.card ≤ n)
    (hM_small : (P.parts.card : ℝ) ≤ (δ' / 4) * (n : ℝ))
    (hBad_int : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)).card : ℝ)
      ≤ (δ_int / 3) * (n : ℝ) ^ 2)
    (hBcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ))
    (colR : P.parts → Fin r)
    (hR_mono : (monoEdges (reducedGraph B P ε d) colR : ℝ) ≤ δR * (Fintype.card P.parts : ℝ) ^ 2)
    (hbal : ∀ i : Fin r,
      |(((univ.filter (fun v : P.parts => colR v = i)).card : ℝ) - (Fintype.card P.parts : ℝ) / (r : ℝ))|
        ≤ 2 * Real.sqrt δR * (Fintype.card P.parts : ℝ)) :
    ∃ A : Fin r → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ v : Fin n, ∃ i : Fin r, v ∈ A i) ∧
      (∀ i : Fin r, |((A i).card : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ * (n : ℝ)) ∧
      (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
          B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ)
        ≤ δ * (n : ℝ) ^ 2 ∧
      (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
          ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ)
        ≤ δ * (n : ℝ) ^ 2 := by
  have hr : 1 ≤ r := by omega
  let M := P.parts.card
  let R := reducedGraph B P ε d
  let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hn_pos : 0 < n := lt_of_lt_of_le hM1 hM_le_n
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let A : Fin r → Finset (Fin n) := fun i =>
    (P.parts.attach.filter (fun U => colR U = i)).biUnion Subtype.val
  obtain ⟨hA_disj, hA_cov, hA_card, hA_int⟩ := lift_reduced_coloring B P hP ε d colR
  have hA_bal : ∀ i : Fin r, |((A i).card : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ' * (n : ℝ) := by
    intro i
    have hci_bal : |(((univ.filter (fun U : P.parts => colR U = i)).card : ℝ) - (M : ℝ) / (r : ℝ))|
        ≤ (δ' / 2) * (M : ℝ) := by
      have h0 := hbal i; rw [Fintype.card_coe] at h0
      have hsqrt_δR : 2 * Real.sqrt δR ≤ δ' / 2 := by
        have h2 : Real.sqrt δR ≤ δ' / 4 :=
          (Real.sqrt_le_sqrt hδR_sq).trans_eq (Real.sqrt_sq (by positivity))
        linarith
      exact h0.trans (mul_le_mul_of_nonneg_right hsqrt_δR hM_pos.le)
    have hci_le : (univ.filter (fun U : P.parts => colR U = i)).card ≤ M :=
      (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_coe])
    exact lifted_part_balance hM1 hn_pos hδ'_pos hci_le hci_bal hM_small (hA_card i).1 (hA_card i).2
  have hA_int_le : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ) ≤ δ_int * (n : ℝ) ^ 2 := by
    have h1 : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ) ≤
        (Bad.card : ℝ) + 2 * (monoEdges R colR : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ 2 := by
      have hR : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
          B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ) ≤
          ((Bad.card + 2 * monoEdges R colR * (n / M + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hA_int
      push_cast at hR; exact hR
    have hdiv2 : (((n / M : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) / (M : ℝ)) ^ 2 := by
      have h1' : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := Nat.cast_div_le
      have h2' : (1 : ℝ) ≤ (n : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr (by exact_mod_cast hM_le_n)
      have h4' := pow_le_pow_left₀ (by positivity) (show ((n / M : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) / (M : ℝ)) by linarith) 2
      linarith [show (2 * ((n : ℝ) / (M : ℝ))) ^ 2 = 4 * ((n : ℝ) / (M : ℝ)) ^ 2 by ring]
    rw [Fintype.card_coe] at hR_mono
    have hmono_term : 2 * (monoEdges R colR : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ 2 ≤
        (2 * δ_int / 3) * (n : ℝ) ^ 2 := by
      calc 2 * (monoEdges R colR : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ 2
          ≤ 2 * (δR * (M : ℝ) ^ 2) * (4 * ((n : ℝ) / (M : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR_mono (by norm_num)) hdiv2 (by positivity) (by positivity)
        _ = 8 * δR * (n : ℝ) ^ 2 := by rw [div_pow]; field_simp; ring
        _ ≤ (2 * δ_int / 3) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hA_ge_half : ∀ i : Fin r, (n : ℝ) / (2 * (r : ℝ)) ≤ ((A i).card : ℝ) := fun i => by
    have h1 := (abs_le.mp (hA_bal i)).1
    have h2 : δ' * (n : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) :=
      (mul_le_mul_of_nonneg_right hδ'_4r hnR_pos.le).trans_eq (by ring)
    have h3 : (n : ℝ) / (r : ℝ) - (n : ℝ) / (4 * (r : ℝ)) - (n : ℝ) / (2 * (r : ℝ)) =
        (n : ℝ) / (4 * (r : ℝ)) := by ring
    linarith [show (0 : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) by positivity]
  have hsumA : ∑ i : Fin r, ((A i).card : ℝ) = (n : ℝ) := by
    have hnat : ∑ i : Fin r, (A i).card = n := by
      rw [← card_biUnion (fun i _ j _ hij => hA_disj i j hij)]
      have heq : (univ : Finset (Fin r)).biUnion A = univ := by
        ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact hA_cov v
      rw [heq, card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hesym_le : esym univ (fun i : Fin r => ((A i).card : ℝ)) k ≤
      (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k := by
    have := esym_le_pow (by omega : 0 < r) (by omega : 2 ≤ k) (fun i => ((A i).card : ℝ))
      (fun _ => Nat.cast_nonneg _)
    rwa [hsumA] at this
  have hMiss_le : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ) ≤ δ' * (n : ℝ) ^ 2 := by
    refine (missing_cross_edges_bound hk hkr B A hA_disj hA_cov hA_ge_half hesym_le hBcl hA_int_le).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    let Kmult : ℝ := (k : ℝ) ^ 2 * (2 * (r : ℝ)) ^ (k - 2)
    have hKmult_pos : 0 < Kmult := by positivity
    calc Kmult * (η + δ_int)
        ≤ Kmult * (δ_int + δ_int) := mul_le_mul_of_nonneg_left (add_le_add hη_le le_rfl) hKmult_pos.le
      _ ≤ (2 * Kmult + 1) * δ_int := by linarith [hδR_pos, hδR_12]
      _ ≤ δ' := hδ_int_K
  exact ⟨A, hA_disj, hA_cov, fun i => (hA_bal i).trans (mul_le_mul_of_nonneg_right hδ'_le_δ hnR_pos.le),
    hA_int_le.trans (mul_le_mul_of_nonneg_right (hδ_int_le.trans hδ'_le_δ) (sq_nonneg _)),
    hMiss_le.trans (mul_le_mul_of_nonneg_right hδ'_le_δ (sq_nonneg _))⟩

/-- Full regularity stability theorem for `k`-cliques in `F`-free graphs! -/
theorem stability_of_F_free {m r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    {F : SimpleGraph (Fin m)} (col : F.Coloring (Fin (r + 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧ ∀ (n : ℕ), N₀ ≤ n →
      ∀ (B : SimpleGraph (Fin n)), ¬ ContainsCopy F B →
        ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ) →
        ∃ A : Fin r → Finset (Fin n),
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ v : Fin n, ∃ i : Fin r, v ∈ A i) ∧
          (∀ i : Fin r, |((A i).card : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ * (n : ℝ)) ∧
          (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
              B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ)
            ≤ δ * (n : ℝ) ^ 2 ∧
          (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
              ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ)
            ≤ δ * (n : ℝ) ^ 2 := by
  have hr : 1 ≤ r := by omega
  let δ' : ℝ := min δ (1 / (4 * (r : ℝ)))
  have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  let Kmult : ℝ := (k : ℝ) ^ 2 * (2 * (r : ℝ)) ^ (k - 2)
  have hKmult_pos : 0 < Kmult := by positivity
  let δ_int : ℝ := min δ' (δ' / (2 * Kmult + 1))
  have hδ_int_pos : 0 < δ_int := lt_min hδ'_pos (by positivity)
  let δR : ℝ := min (δ_int / 12) ((δ' / 4) ^ 2)
  have hδR_pos : 0 < δR := lt_min (by positivity) (by positivity)
  let τ₀ : ℝ := min 1 ((δR / 2) / (2 * (r : ℝ) ^ k + 1))
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (by positivity)
  let ηR : ℝ := τ₀ ^ 4 / (r : ℝ) ^ k
  have hηR_pos : 0 < ηR := by positivity
  let α : ℝ := min (ηR / 4) (δ_int / 3)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  let d : ℝ := min (1 / 2) (α / 12)
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  let ε : ℝ := min (d / 2) ((d / 2) ^ ((r + 1) * m) / (2 * (r : ℝ) + 1))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h2ε_le_d : 2 * ε ≤ d := by have : ε ≤ d / 2 := min_le_left _ _; linarith
  have hpow_ge : (2 * (r : ℝ) + 1) * ε ≤ (d - ε) ^ ((r + 1) * m) := by
    have h1 : ε ≤ (d / 2) ^ ((r + 1) * m) / (2 * (r : ℝ) + 1) := min_le_right _ _
    have h2 : (2 * (r : ℝ) + 1) * ε ≤ (d / 2) ^ ((r + 1) * m) := by
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    exact h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  let l : ℕ := max 1 (max (Nat.ceil (48 / α) + 1) (Nat.ceil (4 / δ') + 1))
  have hl1 : 1 ≤ l := le_max_left _ _
  let Mmax : ℕ := SzemerediRegularity.bound ε l
  let η : ℝ := min (ηR / 4) δ_int
  have hη_pos : 0 < η := lt_min (by positivity) hδ_int_pos
  let s_min : ℕ := Nat.ceil ((m : ℝ) / ((r : ℝ) * ε + ε)) + 1
  let c_pow : ℝ := min 1 ((ηR / 4) / (2 : ℝ) ^ k)
  have hc_pow_pos : 0 < c_pow := lt_min zero_lt_one (by positivity)
  let N₀ : ℕ := max Mmax (max (Mmax * (s_min + 1))
    (max (Nat.ceil ((Mmax : ℝ) / c_pow) + 1) (Nat.ceil (4 * (Mmax : ℝ) / δ') + 1)))
  refine ⟨η, N₀, hη_pos, fun n hn B hBfree hBcl => ?_⟩
  have hn_ge_l : l ≤ n :=
    ((SzemerediRegularity.le_initialBound ε l).trans
      (SzemerediRegularity.initialBound_le_bound ε l)).trans ((le_max_left _ _).trans hn)
  have hn_pos : 0 < n := lt_of_lt_of_le hl1 hn_ge_l
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨P, hPeq, hPl, hPMmax, hPUnif⟩ :=
    szemeredi_regularity B hε_pos (by simpa using hn_ge_l)
  let M := P.parts.card
  have hM1 : 1 ≤ M := hl1.trans hPl
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_le_n : M ≤ n := hPMmax.trans ((le_max_left _ _).trans hn)
  let R := reducedGraph B P ε d
  have hR_free : R.CliqueFree (r + 1) := by
    have hs_le : (s_min : ℝ) ≤ ((n / M : ℕ) : ℝ) := by
      have h1 : Mmax * (s_min + 1) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have h2 : M * s_min ≤ n :=
        (Nat.mul_le_mul_right _ hPMmax).trans ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h1)
      exact_mod_cast (Nat.le_div_iff_mul_le hM1).mpr (by rwa [mul_comm])
    have hsize : (m : ℝ) < ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * ((n / M : ℕ) : ℝ) := by
      have hm_lt : (m : ℝ) < ((r : ℝ) * ε + ε) * (s_min : ℝ) := by
        have h1 : (m : ℝ) / ((r : ℝ) * ε + ε) < (s_min : ℝ) := by
          dsimp only [s_min]; push_cast; linarith [Nat.le_ceil ((m : ℝ) / ((r : ℝ) * ε + ε))]
        rwa [div_lt_iff₀ (by positivity), mul_comm] at h1
      calc (m : ℝ) < ((r : ℝ) * ε + ε) * (s_min : ℝ) := hm_lt
        _ ≤ ((r : ℝ) * ε + ε) * ((n / M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ ≤ ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * ((n / M : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact reducedGraph_cliqueFree col B hBfree P hPeq hε_pos h2ε_le_d
      ((min_le_left _ _).trans (by norm_num)) (by nlinarith) hsize
  let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)
  have hBad_le : (Bad.card : ℝ) ≤ α * (n : ℝ) ^ 2 := by
    have h0 := card_unreduced_adj_le B P hPeq hε_pos hd_pos.le hPUnif hM1 hM_le_n
    have h4M : 4 / (M : ℝ) ≤ α / 3 := by
      have h1 : Nat.ceil (48 / α) ≤ l := (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hM_ge : 48 / α ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hPl)
      rw [div_le_iff₀ hM_pos]
      have : α / 3 * (48 / α) = 16 := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hM_ge (show 0 ≤ α / 3 by positivity)]
    have h4d : 4 * d ≤ α / 3 := by have : d ≤ α / 12 := min_le_right _ _; linarith
    exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hMn_le : (M : ℝ) / (n : ℝ) ≤ c_pow := by
    have h2 : Nat.ceil ((Mmax : ℝ) / c_pow) ≤ n :=
      (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have h1 : (Mmax : ℝ) / c_pow ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have hMle : (M : ℝ) ≤ (Mmax : ℝ) := by exact_mod_cast hPMmax
    rw [div_le_iff₀ hnR_pos]
    have := mul_le_mul_of_nonneg_left h1 hc_pow_pos.le
    rw [mul_div_cancel₀ _ hc_pow_pos.ne'] at this; linarith
  have hpow_fac : (1 + (M : ℝ) / (n : ℝ)) ^ k ≤ 1 + ηR / 4 := by
    have h1 := one_add_pow_le_lin (by positivity) (hMn_le.trans (min_le_left _ _)) k
    have h2 : c_pow ≤ (ηR / 4) / (2 : ℝ) ^ k := min_le_right _ _
    have h3 : (2 : ℝ) ^ k * c_pow ≤ ηR / 4 := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have h2k1 : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
    nlinarith
  have hR_cl := reduced_cliques_lower (by omega) B P hPeq hηR_pos (min_le_left _ _) hM1 hn_pos
    hpow_fac (hBad_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) hBcl
  have hηR_le1 : (r : ℝ) ^ k * ηR ≤ 1 := by
    dsimp only [ηR]; rw [mul_div_cancel₀ _ (by positivity)]; exact pow_le_one₀ hτ₀_pos.le (min_le_left _ _)
  have hR_edges := edges_ge_of_cliques_ge R hk hkr hR_free (by rw [Fintype.card_coe]; exact hM1)
    hηR_pos hηR_le1 hR_cl
  dsimp only at hR_edges
  have hsqrt2 : Real.sqrt (Real.sqrt ((r : ℝ) ^ k * ηR)) = τ₀ := by
    have h1 : Real.sqrt ((r : ℝ) ^ k * ηR) = τ₀ ^ 2 := by
      dsimp only [ηR]; rw [mul_div_cancel₀ _ (by positivity)]
      have : τ₀ ^ 4 = (τ₀ ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [h1, Real.sqrt_sq hτ₀_pos.le]
  rw [hsqrt2] at hR_edges
  have herr_le : 2 * (r : ℝ) ^ k * τ₀ + τ₀ ≤ δR / 2 := by
    have h1 : τ₀ ≤ (δR / 2) / (2 * (r : ℝ) ^ k + 1) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (r : ℝ) ^ k + 1 by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h2; linarith
  have hR_edges' : (((r - 1 : ℝ) / (2 * (r : ℝ))) - δR) * (Fintype.card P.parts : ℝ) ^ 2
      ≤ (R.edgeFinset.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hR_edges
  obtain ⟨colR, hcolR⟩ := furedi_stability hr R hR_free
  have hR_mono : (monoEdges R colR : ℝ) ≤ δR * (Fintype.card P.parts : ℝ) ^ 2 := by linarith
  have hbal := balanced_classes_of_coloring R hr colR hδR_pos.le hR_mono hR_edges'
  have hM_small : (M : ℝ) ≤ (δ' / 4) * (n : ℝ) := by
    have h2 : Nat.ceil (4 * (Mmax : ℝ) / δ') ≤ n :=
      (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have h1 : 4 * (Mmax : ℝ) / δ' ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have h2' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ' / 4 by positivity)
    have h3' : (δ' / 4) * (4 * (Mmax : ℝ) / δ') = (Mmax : ℝ) := by field_simp
    have h4' : (M : ℝ) ≤ (Mmax : ℝ) := by exact_mod_cast hPMmax
    linarith
  have hδ_int_K : (2 * Kmult + 1) * δ_int ≤ δ' := by
    have hδi : δ_int ≤ δ' / (2 * Kmult + 1) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hδi (show (0 : ℝ) ≤ 2 * Kmult + 1 by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  exact stability_from_reduced_coloring hk hkr B P hPeq hδ'_pos hδ'_le_δ (min_le_right _ _)
    (min_le_left _ _) hδ_int_K hδR_pos (min_le_left _ _) (min_le_right _ _)
    (min_le_right _ _) hM1 hM_le_n hM_small
    (hBad_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    hBcl colR hR_mono hbal

/-- Helper: `G.edgeSet.ncard - B.edgeSet.ncard = (G.edgeFinset \ B.edgeFinset).card` when `B ≤ G`. -/
lemma edgeSet_ncard_sub_eq {n : ℕ} {G B : SimpleGraph (Fin n)} (hBG : B ≤ G) :
    G.edgeSet.ncard - B.edgeSet.ncard = (G.edgeFinset \ B.edgeFinset).card := by
  have hsub : B.edgeFinset ⊆ G.edgeFinset := fun e he =>
    mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hBG (mem_edgeFinset.mp he))
  have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : B.edgeSet.ncard = B.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [h1, h2, card_sdiff_of_subset hsub]

/-- Lower bound on `cliqueDeg B k u` via rewiring `u` to `W_1 ∪ ... ∪ W_{r-1}` (Gerbner Thm 1.7(i)). -/
lemma rewire_cliqueDeg_lower {m n r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    {F : SimpleGraph (Fin m)} {G B : SimpleGraph (Fin n)}
    (hBG : B ≤ G) (hGfree : ¬ ContainsCopy F G)
    (hmax : ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
      G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
        G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card)
    (A W : Fin r → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hWA : ∀ i, W i ⊆ A i)
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hW_deg : ∀ j : Fin r, j ≠ ⟨0, by omega⟩ → ∀ y ∈ W j,
      ((A ⟨0, by omega⟩ \ B.neighborFinset y).card : ℝ) ≤ ε₁ * (n : ℝ))
    (hA0_big : (m : ℝ) + (m : ℝ) * ε₁ * (n : ℝ) < ((A ⟨0, by omega⟩).card : ℝ))
    {wmin : ℕ} (hwmin : ∀ j : Fin r, j ≠ ⟨0, by omega⟩ → wmin + 1 ≤ (W j).card)
    (u : Fin n) :
    let MissE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)
    (r - 1).choose (k - 1) * wmin ^ (k - 1) ≤
      cliqueDeg B k u + n + MissE.card * n ^ (k - 3) := by
  intro MissE
  have hr : 1 ≤ r := by omega
  let S : Finset (Fin n) := ((univ.erase (⟨0, hr⟩ : Fin r)).biUnion W).erase u
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun a b => if a = u then b ∈ S else if b = u then a ∈ S else G.Adj a b
      symm := ⟨fun a b h => by
        by_cases ha : a = u <;> by_cases hb : b = u
        · subst ha; subst hb; simp only [↓reduceIte] at h; exact (notMem_erase _ _ h).elim
        · simp only [if_pos ha, if_neg hb] at h ⊢; exact h
        · simp only [if_neg ha, if_pos hb] at h ⊢; exact h
        · simp only [if_neg ha, if_neg hb] at h ⊢; exact h.symm⟩
      loopless := ⟨fun a h => by
        by_cases ha : a = u
        · simp only [if_pos ha] at h; exact (notMem_erase _ _ (ha ▸ h)).elim
        · simp only [if_neg ha] at h; exact G.loopless.irrefl a h⟩ }
  let B' : SimpleGraph (Fin n) :=
    { Adj := fun a b => if a = u then b ∈ S else if b = u then a ∈ S else B.Adj a b
      symm := ⟨fun a b h => by
        by_cases ha : a = u <;> by_cases hb : b = u
        · subst ha; subst hb; simp only [↓reduceIte] at h; exact (notMem_erase _ _ h).elim
        · simp only [if_pos ha, if_neg hb] at h ⊢; exact h
        · simp only [if_neg ha, if_pos hb] at h ⊢; exact h
        · simp only [if_neg ha, if_neg hb] at h ⊢; exact h.symm⟩
      loopless := ⟨fun a h => by
        by_cases ha : a = u
        · simp only [if_pos ha] at h; exact (notMem_erase _ _ (ha ▸ h)).elim
        · simp only [if_neg ha] at h; exact B.loopless.irrefl a h⟩ }
  have hB'_le_G' : B' ≤ G' := fun a b h => by
    dsimp only [B', G'] at h ⊢
    by_cases ha : a = u
    · simpa [if_pos ha] using h
    · by_cases hb : b = u
      · simpa [if_neg ha, if_pos hb] using h
      · simp only [if_neg ha, if_neg hb] at h ⊢; exact hBG h
  have hG'_free : ¬ ContainsCopy F G' :=
    rewire_vertex_F_free hr hBG hGfree A hε₁ W hW_deg hA0_big u
  have hred_le : G.edgeSet.ncard - B.edgeSet.ncard ≤ G'.edgeSet.ncard - B'.edgeSet.ncard + n := by
    have hsub1 : B.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hBG
    have hsub2 : B'.edgeSet ⊆ G'.edgeSet := SimpleGraph.edgeSet_mono hB'_le_G'
    rw [← Set.ncard_sdiff hsub1 (Set.toFinite _), ← Set.ncard_sdiff hsub2 (Set.toFinite _)]
    have hset : G.edgeSet \ B.edgeSet ⊆
        (G'.edgeSet \ B'.edgeSet) ∪ (univ.image (fun v : Fin n => s(u, v)) : Set (Sym2 (Fin n))) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Set.mem_sdiff, mem_edgeSet, mem_edgeSet] at he
        by_cases ha : a = u
        · subst ha; exact Or.inr (mem_coe.mpr (mem_image.mpr ⟨b, mem_univ _, rfl⟩))
        · by_cases hb : b = u
          · subst hb; exact Or.inr (mem_coe.mpr (mem_image.mpr ⟨a, mem_univ _, Sym2.eq_swap⟩))
          · left; rw [Set.mem_sdiff, mem_edgeSet, mem_edgeSet]; simp [G', B', ha, hb, he.1, he.2]
    calc (G.edgeSet \ B.edgeSet).ncard
        ≤ ((G'.edgeSet \ B'.edgeSet) ∪ (univ.image (fun v : Fin n => s(u, v)) : Set (Sym2 (Fin n)))).ncard :=
          Set.ncard_le_ncard hset (Set.toFinite _)
      _ ≤ (G'.edgeSet \ B'.edgeSet).ncard +
            ((univ.image (fun v : Fin n => s(u, v)) : Set (Sym2 (Fin n)))).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (G'.edgeSet \ B'.edgeSet).ncard + n := by
          rw [Set.ncard_coe_finset]
          exact Nat.add_le_add_left (card_image_le.trans (by simp)) _
  let ClKeep := (B.cliqueFinset k).filter (fun K => u ∉ K)
  let ClNew := ((B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S)).image (insert u)
  have hKeep_sub : ClKeep ⊆ B'.cliqueFinset k := by
    intro K hK
    have hK' := mem_filter.mp hK
    have hcl := mem_cliqueFinset_iff.mp hK'.1
    rw [mem_cliqueFinset_iff]
    refine ⟨fun a ha b hb hab => ?_, hcl.2⟩
    have hau : a ≠ u := fun h => hK'.2 (h ▸ ha)
    have hbu : b ≠ u := fun h => hK'.2 (h ▸ hb)
    simp [B', hau, hbu, hcl.1 ha hb hab]
  have hNew_sub : ClNew ⊆ B'.cliqueFinset k := by
    intro K hK
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hK
    have hT' := mem_filter.mp hT
    have hcl := mem_cliqueFinset_iff.mp hT'.1
    have hu_notT : u ∉ T := fun hm => notMem_erase _ _ (hT'.2 hm)
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, by rw [card_insert_of_notMem hu_notT, hcl.2]; omega⟩
    intro a ha b hb hab
    simp only [mem_coe, mem_insert] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hab (ha.trans hb.symm)).elim
    · rw [ha]; simp [B', hT'.2 hb]
    · rw [hb]; have hau : a ≠ u := fun h => hu_notT (h ▸ ha); simp [B', hau, hT'.2 ha]
    · have hau : a ≠ u := fun h => hu_notT (h ▸ ha)
      have hbu : b ≠ u := fun h => hu_notT (h ▸ hb)
      simp [B', hau, hbu, hcl.1 ha hb hab]
  have hdisj_cl : Disjoint ClKeep ClNew := Finset.disjoint_left.mpr fun K h1 h2 => by
    obtain ⟨T, _, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp h1).2 (mem_insert_self _ _)
  have hNew_card : ClNew.card = ((B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S)).card := by
    refine card_image_of_injOn fun T1 h1 T2 h2 heq => ?_
    rw [mem_coe] at h1 h2
    have hu1 : u ∉ T1 := fun hm => notMem_erase _ _ ((mem_filter.mp h1).2 hm)
    have hu2 : u ∉ T2 := fun hm => notMem_erase _ _ ((mem_filter.mp h2).2 hm)
    have := congrArg (fun X => X.erase u) heq
    simpa [erase_insert hu1, erase_insert hu2] using this
  have hKeep_card : ClKeep.card + cliqueDeg B k u = (B.cliqueFinset k).card := by
    unfold cliqueDeg
    have hpart : B.cliqueFinset k = ClKeep ∪ (B.cliqueFinset k).filter (fun K => u ∈ K) := by
      ext K; simp only [ClKeep, mem_union, mem_filter]; tauto
    have hd : Disjoint ClKeep ((B.cliqueFinset k).filter (fun K => u ∈ K)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [← card_union_of_disjoint hd, ← hpart]
  have hB'_cl_ge : ClKeep.card + ((B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S)).card ≤
      (B'.cliqueFinset k).card := by
    rw [← hNew_card, ← card_union_of_disjoint hdisj_cl]
    exact card_le_card (union_subset hKeep_sub hNew_sub)
  have hscore : G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
      G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card := by
    convert hmax G' B' hB'_le_G' hG'_free
  have hcl_S_le : ((B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S)).card ≤
      cliqueDeg B k u + n := by omega
  let W' : Fin r → Finset (Fin n) := fun j => if j = ⟨0, hr⟩ then ∅ else (W j).erase u
  let Trans := ((univ : Finset (Fin n)).powersetCard (k - 1)).filter
    (fun T => T ⊆ S ∧ ∀ j : Fin r, (T ∩ W' j).card ≤ 1)
  have hTrans_ge : (r - 1).choose (k - 1) * wmin ^ (k - 1) ≤ Trans.card := by
    let Iset := (univ.erase (⟨0, hr⟩ : Fin r)).powersetCard (k - 1)
    have hIset_card : Iset.card = (r - 1).choose (k - 1) := by
      rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    let partIdx : Fin n → Fin r := fun v =>
      if h : ∃ j : Fin r, v ∈ W' j then h.choose else ⟨0, hr⟩
    have hdisjW' : ∀ i j : Fin r, i ≠ j → Disjoint (W' i) (W' j) := by
      intro i j hij
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      dsimp only [W'] at h1 h2
      split_ifs at h1 with hi
      · exact notMem_empty _ h1
      · split_ifs at h2 with hj
        · exact notMem_empty _ h2
        · exact Finset.disjoint_left.mp (hdisj i j hij)
            (hWA i (mem_of_mem_erase h1)) (hWA j (mem_of_mem_erase h2))
    have hpart_eq : ∀ v j, v ∈ W' j → partIdx v = j := by
      intro v j hv
      have hex : ∃ i, v ∈ W' i := ⟨j, hv⟩
      dsimp only [partIdx]; rw [dif_pos hex]
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjW' _ j hne) hex.choose_spec hv
    have hbi : Iset.biUnion (fun I => (I.pi W').image (fun f => I.attach.image (fun j => f j.val j.prop)))
        ⊆ Trans := by
      intro T hT
      obtain ⟨I, hI, hTimg⟩ := mem_biUnion.mp hT
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hTimg
      rw [mem_pi] at hf
      have hI' := mem_powersetCard.mp hI
      have hfinj : Function.Injective (fun j : {j // j ∈ I} => f j.val j.prop) := by
        intro a b heq; dsimp only at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hdisjW' a.val b.val (fun h => hne (Subtype.ext h)))
          (hf a.val a.prop) (heq ▸ hf b.val b.prop)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_, ?_⟩
      · rw [card_image_of_injective _ hfinj, card_attach, hI'.2]
      · intro v hv
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := mem_image.mp hv
        have hj0 : j ≠ ⟨0, hr⟩ := ne_of_mem_erase (hI'.1 hj)
        have hfv := hf j hj
        dsimp only [W'] at hfv; rw [if_neg hj0] at hfv
        exact mem_erase.mpr ⟨ne_of_mem_erase hfv, mem_biUnion.mpr ⟨j, hI'.1 hj, mem_of_mem_erase hfv⟩⟩
      · intro j
        refine card_le_one.mpr fun a ha b hb => ?_
        rw [mem_inter, mem_image] at ha hb
        obtain ⟨⟨i1, hi1⟩, _, rfl⟩ := ha.1
        obtain ⟨⟨i2, hi2⟩, _, rfl⟩ := hb.1
        have e1 : i1 = j := (hpart_eq _ _ (hf i1 hi1)).symm.trans (hpart_eq _ _ ha.2)
        have e2 : i2 = j := (hpart_eq _ _ (hf i2 hi2)).symm.trans (hpart_eq _ _ hb.2)
        subst e1; subst e2; rfl
    have hdisj_bi : Set.PairwiseDisjoint (Iset : Set (Finset (Fin r)))
        (fun I => (I.pi W').image (fun f => I.attach.image (fun j => f j.val j.prop))) := by
      intro I1 _ I2 _ hne
      refine Finset.disjoint_left.mpr fun T h1 h2 => ?_
      obtain ⟨f1, hf1, rfl⟩ := mem_image.mp h1
      obtain ⟨f2, hf2, heq⟩ := mem_image.mp h2
      rw [mem_pi] at hf1 hf2
      apply hne; ext j
      have hmem_iff : ∀ (I : Finset (Fin r)) (f : ∀ i, i ∈ I → Fin n),
          (∀ i hi, f i hi ∈ W' i) →
          (I.attach.image (fun i => f i.val i.prop)).image partIdx = I := by
        intro I f hf; ext c; simp only [mem_image, mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; rwa [hpart_eq _ _ (hf i hi)]
        · intro hc; exact ⟨f c hc, ⟨c, hc, rfl⟩, hpart_eq _ _ (hf c hc)⟩
      have := congrArg (image partIdx) heq
      rw [hmem_iff I1 f1 hf1, hmem_iff I2 f2 hf2] at this
      rw [this]
    have hcard_bi := (card_le_card hbi).trans' (by rw [card_biUnion hdisj_bi])
    refine le_trans ?_ hcard_bi
    calc (r - 1).choose (k - 1) * wmin ^ (k - 1)
        = ∑ _I ∈ Iset, wmin ^ (k - 1) := by rw [sum_const, hIset_card, smul_eq_mul]
      _ ≤ ∑ I ∈ Iset, ((I.pi W').image (fun f => I.attach.image (fun j => f j.val j.prop))).card := by
          refine sum_le_sum fun I hI => ?_
          have hI' := mem_powersetCard.mp hI
          rw [card_image_of_injOn]
          · rw [card_pi]
            calc wmin ^ (k - 1) = ∏ _j ∈ I, wmin := by rw [prod_const, hI'.2]
              _ ≤ ∏ j ∈ I, (W' j).card := by
                  refine prod_le_prod' fun j hj => ?_
                  have hj0 : j ≠ ⟨0, hr⟩ := ne_of_mem_erase (hI'.1 hj)
                  dsimp only [W']; rw [if_neg hj0]
                  have h1 := hwmin j hj0
                  have h2 : (W j).card - 1 ≤ ((W j).erase u).card := pred_card_le_card_erase
                  omega
          · intro f1 h1 f2 h2 heq
            rw [mem_coe, mem_pi] at h1 h2
            dsimp only at heq
            funext j hj
            have hm : f1 j hj ∈ I.attach.image (fun i => f1 i.val i.prop) :=
              mem_image.mpr ⟨⟨j, hj⟩, mem_attach _ _, rfl⟩
            rw [heq] at hm
            obtain ⟨⟨i, hi⟩, _, hfi⟩ := mem_image.mp hm
            dsimp only at hfi
            have hij : i = j := (hpart_eq _ _ (h2 i hi)).symm.trans (by rw [hfi]; exact hpart_eq _ _ (h1 j hj))
            subst hij; exact hfi.symm
  have hTrans_le : Trans.card ≤
      ((B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S)).card + MissE.card * n ^ (k - 3) := by
    let BadT := Trans \ (B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S)
    have hBadT_sub : BadT ⊆ MissE.biUnion
        (fun p => ((univ : Finset (Fin n)).powersetCard (k - 3)).image
          (fun R => insert p.1 (insert p.2 R))) := by
      intro T hT
      rw [mem_sdiff] at hT
      have hT1 := mem_filter.mp hT.1
      have hTcard : T.card = k - 1 := (mem_powersetCard.mp hT1.1).2
      have hnotcl : ¬ B.IsClique (T : Set (Fin n)) := fun hcl =>
        hT.2 (mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨hcl, hTcard⟩, hT1.2.1⟩)
      unfold IsClique Set.Pairwise at hnotcl
      push Not at hnotcl
      obtain ⟨x, hx, y, hy, hxy, hnadj⟩ := hnotcl
      rw [mem_coe] at hx hy
      obtain ⟨i, hi, hxW⟩ := mem_biUnion.mp (mem_of_mem_erase (hT1.2.1 hx))
      obtain ⟨j, hj, hyW⟩ := mem_biUnion.mp (mem_of_mem_erase (hT1.2.1 hy))
      have hij : i ≠ j := by
        intro heq; subst heq
        have hi0 : i ≠ ⟨0, hr⟩ := ne_of_mem_erase hi
        have hx' : x ∈ T ∩ W' i := mem_inter.mpr ⟨hx, by
          dsimp only [W']; rw [if_neg hi0]; exact mem_erase.mpr ⟨ne_of_mem_erase (hT1.2.1 hx), hxW⟩⟩
        have hy' : y ∈ T ∩ W' i := mem_inter.mpr ⟨hy, by
          dsimp only [W']; rw [if_neg hi0]; exact mem_erase.mpr ⟨ne_of_mem_erase (hT1.2.1 hy), hyW⟩⟩
        exact hxy (card_le_one.mp (hT1.2.2 i) x hx' y hy')
      refine mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, hnadj, i, j, hij, hWA i hxW, hWA j hyW⟩
      · refine mem_image.mpr ⟨(T.erase x).erase y, ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          have hy_ex : y ∈ T.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
          rw [card_erase_of_mem hy_ex, card_erase_of_mem hx, hTcard]; omega
        · have hy_ex : y ∈ T.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
          rw [insert_erase hy_ex, insert_erase hx]
    have hBadT_le : BadT.card ≤ MissE.card * n ^ (k - 3) := by
      calc BadT.card
          ≤ ∑ p ∈ MissE, (((univ : Finset (Fin n)).powersetCard (k - 3)).image
              (fun R => insert p.1 (insert p.2 R))).card :=
            (card_le_card hBadT_sub).trans card_biUnion_le
        _ ≤ ∑ _p ∈ MissE, n ^ (k - 3) := by
            refine sum_le_sum fun _ _ => card_image_le.trans ?_
            rw [card_powersetCard, card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow n (k - 3)
        _ = MissE.card * n ^ (k - 3) := by rw [sum_const, smul_eq_mul]
    have h1 : Trans.card ≤ BadT.card + ((B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S)).card := by
      have hsub : Trans ⊆ BadT ∪ (B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S) := by
        intro T hT; by_cases h : T ∈ (B.cliqueFinset (k - 1)).filter (fun T => T ⊆ S)
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hT, h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    omega
  omega

/-- Upper bound on `cliqueDeg B k u` in terms of `esym univ (fun i => #(W i ∩ N_B(u))) (k - 1)`. -/
lemma cliqueDeg_upper_esym {n r k : ℕ} (hk : 3 ≤ k)
    (B : SimpleGraph (Fin n)) (A W : Fin r → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hWA : ∀ i, W i ⊆ A i) (u : Fin n) :
    let BadV := univ \ univ.biUnion W
    let IntE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)
    (cliqueDeg B k u : ℝ) ≤
      esym univ (fun i : Fin r => ((W i ∩ B.neighborFinset u).card : ℝ)) (k - 1) +
      (BadV.card : ℝ) * (n : ℝ) ^ (k - 2) +
      (IntE.card : ℝ) * (n : ℝ) ^ (k - 3) := by
  intro BadV IntE
  let ClU := ((B.cliqueFinset k).filter (fun K => u ∈ K)).image (fun K => K.erase u)
  have hClU_card : ClU.card = cliqueDeg B k u := by
    unfold cliqueDeg
    refine card_image_of_injOn fun K1 h1 K2 h2 heq => ?_
    rw [mem_coe] at h1 h2
    have := congrArg (insert u) heq
    rwa [insert_erase (mem_filter.mp h1).2, insert_erase (mem_filter.mp h2).2] at this
  let Wu : Fin r → Finset (Fin n) := fun i => W i ∩ B.neighborFinset u
  let Cl1 := ClU.filter (fun T => ∃ x ∈ T, x ∈ BadV)
  let Cl2 := ClU.filter (fun T => (∀ x ∈ T, x ∉ BadV) ∧ ¬ ∀ i : Fin r, (T ∩ Wu i).card ≤ 1)
  let Cl3 := ClU.filter (fun T => (∀ x ∈ T, x ∉ BadV) ∧ ∀ i : Fin r, (T ∩ Wu i).card ≤ 1)
  have hpart : ClU ⊆ Cl1 ∪ Cl2 ∪ Cl3 := by
    intro T hT
    by_cases h1 : ∃ x ∈ T, x ∈ BadV
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hT, h1⟩))
    · push Not at h1
      by_cases h2 : ∀ i : Fin r, (T ∩ Wu i).card ≤ 1
      · exact mem_union_right _ (mem_filter.mpr ⟨hT, h1, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hT, h1, h2⟩))
  have hClU_spec : ∀ T ∈ ClU, T.card = k - 1 ∧ T ⊆ B.neighborFinset u ∧ B.IsClique (T : Set (Fin n)) := by
    intro T hT
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hT
    have hK' := mem_filter.mp hK
    have hcl := mem_cliqueFinset_iff.mp hK'.1
    refine ⟨by rw [card_erase_of_mem hK'.2, hcl.2], ?_, ?_⟩
    · intro x hx
      exact (B.mem_neighborFinset u x).mpr (hcl.1 hK'.2 (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm)
    · intro x hx y hy hxy
      exact hcl.1 (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy
  have hCl1_le : Cl1.card ≤ BadV.card * n ^ (k - 2) := by
    have hsub : Cl1 ⊆ BadV.biUnion
        (fun x => ((univ : Finset (Fin n)).powersetCard (k - 2)).image (insert x)) := by
      intro T hT
      have hT' := mem_filter.mp hT
      obtain ⟨x, hxT, hxB⟩ := hT'.2
      have hTc := (hClU_spec T hT'.1).1
      refine mem_biUnion.mpr ⟨x, hxB, mem_image.mpr ⟨T.erase x, ?_, insert_erase hxT⟩⟩
      rw [mem_powersetCard]
      exact ⟨subset_univ _, by rw [card_erase_of_mem hxT, hTc]; omega⟩
    calc Cl1.card
        ≤ ∑ x ∈ BadV, (((univ : Finset (Fin n)).powersetCard (k - 2)).image (insert x)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _x ∈ BadV, n ^ (k - 2) := by
          refine sum_le_sum fun _ _ => card_image_le.trans ?_
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow n (k - 2)
      _ = BadV.card * n ^ (k - 2) := by rw [sum_const, smul_eq_mul]
  have hCl2_le : Cl2.card ≤ IntE.card * n ^ (k - 3) := by
    have hsub : Cl2 ⊆ IntE.biUnion
        (fun p => ((univ : Finset (Fin n)).powersetCard (k - 3)).image
          (fun R => insert p.1 (insert p.2 R))) := by
      intro T hT
      have hT' := mem_filter.mp hT
      have hsp := hClU_spec T hT'.1
      have hnot := hT'.2.2
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hi
      rw [mem_inter] at hx hy
      refine mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, hsp.2.2 hx.1 hy.1 hxy, i,
          hWA i (mem_inter.mp hx.2).1, hWA i (mem_inter.mp hy.2).1⟩
      · refine mem_image.mpr ⟨(T.erase x).erase y, ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          have hy_ex : y ∈ T.erase x := mem_erase.mpr ⟨hxy.symm, hy.1⟩
          rw [card_erase_of_mem hy_ex, card_erase_of_mem hx.1, hsp.1]; omega
        · have hy_ex : y ∈ T.erase x := mem_erase.mpr ⟨hxy.symm, hy.1⟩
          rw [insert_erase hy_ex, insert_erase hx.1]
    calc Cl2.card
        ≤ ∑ p ∈ IntE, (((univ : Finset (Fin n)).powersetCard (k - 3)).image
            (fun R => insert p.1 (insert p.2 R))).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ IntE, n ^ (k - 3) := by
          refine sum_le_sum fun _ _ => card_image_le.trans ?_
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow n (k - 3)
      _ = IntE.card * n ^ (k - 3) := by rw [sum_const, smul_eq_mul]
  have hCl3_le : (Cl3.card : ℝ) ≤ esym univ (fun i : Fin r => ((Wu i).card : ℝ)) (k - 1) := by
    have hdisjWu : ∀ i j : Fin r, i ≠ j → Disjoint (Wu i) (Wu j) := fun i j hij =>
      (hdisj i j hij).mono ((inter_subset_left).trans (hWA i)) ((inter_subset_left).trans (hWA j))
    let U := univ.biUnion Wu
    let WuSub : Fin r → Finset U := fun i => (Wu i).subtype (fun v => v ∈ U)
    have hdisjSub : ∀ i j : Fin r, i ≠ j → Disjoint (WuSub i) (WuSub j) := fun i j hij =>
      Finset.disjoint_left.mpr fun v h1 h2 =>
        Finset.disjoint_left.mp (hdisjWu i j hij) (mem_subtype.mp h1) (mem_subtype.mp h2)
    have hcovSub : ∀ v : U, ∃ i : Fin r, v ∈ WuSub i := fun v => by
      obtain ⟨i, _, hvi⟩ := mem_biUnion.mp v.prop
      exact ⟨i, mem_subtype.mpr hvi⟩
    have hWuSub_card : ∀ i : Fin r, (WuSub i).card = (Wu i).card := fun i => by
      rw [card_subtype]
      exact congrArg card (filter_true_of_mem fun v hv => mem_biUnion.mpr ⟨i, mem_univ _, hv⟩)
    have hCl3_inj : Cl3.card ≤
        ((univ.powersetCard (k - 1)).filter (fun K : Finset U => ∀ i : Fin r, (K ∩ WuSub i).card ≤ 1)).card := by
      refine card_le_card_of_injOn (fun T => T.subtype (fun v => v ∈ U)) ?_ ?_
      · intro T hT
        rw [mem_coe] at hT ⊢
        have hT' := mem_filter.mp hT
        have hsp := hClU_spec T hT'.1
        have hTU : T ⊆ U := fun x hx => by
          have hxW : x ∈ univ.biUnion W := by
            by_contra hnot; exact hT'.2.1 x hx (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxW
          exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hxi, hsp.2.1 hx⟩⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
        · rw [card_subtype, filter_true_of_mem (fun x hx => hTU hx), hsp.1]
        · intro i
          refine card_le_one.mpr fun a ha b hb => ?_
          rw [mem_inter, mem_subtype, mem_subtype] at ha hb
          have ha' : a.val ∈ T ∩ Wu i := mem_inter.mpr ⟨ha.1, ha.2⟩
          have hb' : b.val ∈ T ∩ Wu i := mem_inter.mpr ⟨hb.1, hb.2⟩
          exact Subtype.ext (card_le_one.mp (hT'.2.2 i) a.val ha' b.val hb')
      · intro T1 h1 T2 h2 heq
        rw [mem_coe] at h1 h2
        have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
        have hsp1 := hClU_spec T1 h1'.1; have hsp2 := hClU_spec T2 h2'.1
        have hTU1 : T1 ⊆ U := fun x hx => by
          have hxW : x ∈ univ.biUnion W := by
            by_contra hnot; exact h1'.2.1 x hx (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxW
          exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hxi, hsp1.2.1 hx⟩⟩
        have hTU2 : T2 ⊆ U := fun x hx => by
          have hxW : x ∈ univ.biUnion W := by
            by_contra hnot; exact h2'.2.1 x hx (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxW
          exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hxi, hsp2.2.1 hx⟩⟩
        dsimp only at heq
        ext x
        constructor <;> intro hx
        · have hm : (⟨x, hTU1 hx⟩ : U) ∈ T1.subtype (fun v => v ∈ U) := mem_subtype.mpr hx
          rw [heq] at hm; exact mem_subtype.mp hm
        · have hm : (⟨x, hTU2 hx⟩ : U) ∈ T2.subtype (fun v => v ∈ U) := mem_subtype.mpr hx
          rw [← heq] at hm; exact mem_subtype.mp hm
    have htrans := card_transversal_sets (k := k - 1) WuSub hdisjSub hcovSub
    have hnat : Cl3.card ≤ ∑ I ∈ (univ : Finset (Fin r)).powersetCard (k - 1), ∏ i ∈ I, (Wu i).card := by
      calc Cl3.card ≤ ∑ I ∈ (univ : Finset (Fin r)).powersetCard (k - 1), ∏ i ∈ I, (WuSub i).card :=
            hCl3_inj.trans htrans.le
        _ = ∑ I ∈ (univ : Finset (Fin r)).powersetCard (k - 1), ∏ i ∈ I, (Wu i).card :=
            sum_congr rfl fun I _ => prod_congr rfl fun i _ => hWuSub_card i
    unfold esym
    have hR : (Cl3.card : ℝ) ≤
        ((∑ I ∈ (univ : Finset (Fin r)).powersetCard (k - 1), ∏ i ∈ I, (Wu i).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    exact hR
  have htot : cliqueDeg B k u ≤ Cl1.card + Cl2.card + Cl3.card := by
    rw [← hClU_card]
    exact (card_le_card hpart).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have htotR : (cliqueDeg B k u : ℝ) ≤ (Cl1.card : ℝ) + (Cl2.card : ℝ) + (Cl3.card : ℝ) := by
    exact_mod_cast htot
  have h1R : (Cl1.card : ℝ) ≤ (BadV.card : ℝ) * (n : ℝ) ^ (k - 2) := by exact_mod_cast hCl1_le
  have h2R : (Cl2.card : ℝ) ≤ (IntE.card : ℝ) * (n : ℝ) ^ (k - 3) := by exact_mod_cast hCl2_le
  linarith

/-- Helper 1 for `gerbner_H1_main`: Turán lower bound on `#(B.cliqueFinset k)`. -/
lemma turan_clique_lower_real {m n r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    {F : SimpleGraph (Fin m)} (hnc_r : ¬ F.Colorable r)
    {G B : SimpleGraph (Fin n)}
    (hmax : ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
      G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
        G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card)
    {η : ℝ} (hη_pos : 0 < η) (hn_r : r ≤ n)
    (hn_big : (2 * (r : ℝ) ^ (k + 1) + 2) / η ≤ (n : ℝ)) :
    ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ) := by
  have hr : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : 0 < n := lt_of_lt_of_le hr hn_r
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hTfree : ¬ ContainsCopy F (turanGraph n r) := turanGraph_F_free (by omega) hnc_r
  have hTscore := hmax (turanGraph n r) (turanGraph n r) le_rfl hTfree
  rw [Nat.sub_self, zero_add] at hTscore
  have hTcl_nat : r.choose k * (n / r) ^ k ≤
      G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card := by
    have h1 := turanGraph_cliques_ge (n := n) (r := r) (k := k) (by omega)
    have h2 : _ ≤ G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card := hTscore
    refine h1.trans (le_trans (le_of_eq (congrArg Finset.card ?_)) h2)
    ext s
    simp only [mem_cliqueFinset_iff]
  have hTcl : (r.choose k : ℝ) * ((n / r : ℕ) : ℝ) ^ k ≤
      ((G.edgeSet.ncard - B.edgeSet.ncard : ℕ) : ℝ) + ((B.cliqueFinset k).card : ℝ) := by
    have hR : ((r.choose k * (n / r) ^ k : ℕ) : ℝ) ≤
        ((G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hTcl_nat
    push_cast at hR; exact hR
  have hred_le_n2 : ((G.edgeSet.ncard - B.edgeSet.ncard : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : G.edgeSet.ncard - B.edgeSet.ncard ≤ G.edgeSet.ncard := Nat.sub_le _ _
    have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have h3 : G.edgeFinset.card ≤ n * n := by
      have := card_adj_ordered_eq_two_mul G
      have h4 : ((univ ×ˢ univ).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card ≤ n * n :=
        (card_filter_le _ _).trans (by simp)
      omega
    have hR : ((G.edgeSet.ncard - B.edgeSet.ncard : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast h1.trans (h2 ▸ h3)
    push_cast at hR
    linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
  have hdiv_ge : (n : ℝ) / (r : ℝ) - 1 ≤ ((n / r : ℕ) : ℝ) := by
    have hlt : n < (n / r + 1) * r := by
      have := Nat.lt_mul_div_succ n (show 0 < r by omega); linarith
    have hltR : (n : ℝ) < (((n / r : ℕ) : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hr_pos]; linarith
  have hpow_ge : ((n : ℝ) / (r : ℝ)) ^ k * (1 - (k : ℝ) * (r : ℝ) / (n : ℝ)) ≤
      ((n / r : ℕ) : ℝ) ^ k := by
    have h1 : ((n : ℝ) / (r : ℝ)) * (1 - (r : ℝ) / (n : ℝ)) = (n : ℝ) / (r : ℝ) - 1 := by field_simp
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_r
    have hbernoulli : 1 - (k : ℝ) * ((r : ℝ) / (n : ℝ)) ≤ (1 - (r : ℝ) / (n : ℝ)) ^ k := by
      have hneg : (-2 : ℝ) ≤ -((r : ℝ) / (n : ℝ)) := by
        have : (r : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR_pos).mpr hr_le_n
        linarith
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hneg k
    calc ((n : ℝ) / (r : ℝ)) ^ k * (1 - (k : ℝ) * (r : ℝ) / (n : ℝ))
        = ((n : ℝ) / (r : ℝ)) ^ k * (1 - (k : ℝ) * ((r : ℝ) / (n : ℝ))) := by ring
      _ ≤ ((n : ℝ) / (r : ℝ)) ^ k * (1 - (r : ℝ) / (n : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left hbernoulli (by positivity)
      _ = (((n : ℝ) / (r : ℝ)) * (1 - (r : ℝ) / (n : ℝ))) ^ k := (mul_pow _ _ _).symm
      _ = ((n : ℝ) / (r : ℝ) - 1) ^ k := by rw [h1]
      _ ≤ ((n / r : ℕ) : ℝ) ^ k :=
          pow_le_pow_left₀ (by rw [sub_nonneg, one_le_div hr_pos]; exact hr_le_n) hdiv_ge k
  have hη_n : 2 * (r : ℝ) ^ (k + 1) + 2 ≤ η * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn_big hη_pos.le
    rwa [mul_div_cancel₀ _ hη_pos.ne'] at this
  have hchoose_le : (r.choose k : ℝ) ≤ (r : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow r k
  have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
  have hloss1 : (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k * ((k : ℝ) * (r : ℝ) / (n : ℝ)) ≤
      (η / 2) * (n : ℝ) ^ k := by
    have hnk : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h1 : (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k * ((k : ℝ) * (r : ℝ) / (n : ℝ)) =
        ((r.choose k : ℝ) * (k : ℝ) * (r : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ (k - 1) := by
      rw [div_pow, hnk]; field_simp
    have h2 : (r.choose k : ℝ) * (k : ℝ) * (r : ℝ) / (r : ℝ) ^ k ≤ (r : ℝ) ^ (k + 1) := by
      rw [div_le_iff₀ (by positivity)]
      have hrk_ge : (r : ℝ) ≤ (r : ℝ) ^ k :=
        (pow_one _).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast hr) (by omega))
      calc (r.choose k : ℝ) * (k : ℝ) * (r : ℝ)
          ≤ (r : ℝ) ^ k * (r : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hchoose_le hkrR (by positivity) (by positivity)) hr_pos.le
        _ ≤ (r : ℝ) ^ k * (r : ℝ) * (r : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hrk_ge (by positivity)
        _ = (r : ℝ) ^ (k + 1) * (r : ℝ) ^ k := by rw [pow_succ]
    rw [h1, hnk]
    calc ((r.choose k : ℝ) * (k : ℝ) * (r : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ (k - 1)
        ≤ ((η / 2) * (n : ℝ)) * (n : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (h2.trans (by linarith)) (by positivity)
      _ = (η / 2) * ((n : ℝ) ^ (k - 1) * (n : ℝ)) := by ring
  have hloss2 : (n : ℝ) ^ 2 ≤ (η / 2) * (n : ℝ) ^ k := by
    have hnk : (n : ℝ) ^ k = (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) := by
      rw [← pow_add]; congr 1; omega
    have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (k - 2) :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast hn_pos) (by omega))
    have h1 : (1 : ℝ) ≤ (η / 2) * (n : ℝ) := by
      linarith [show (0 : ℝ) ≤ (r : ℝ) ^ (k + 1) by positivity]
    rw [hnk]
    calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 2 * ((η / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 * ((η / 2) * (n : ℝ) ^ (k - 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_le_pow (by positivity)) (sq_nonneg _)
      _ = (η / 2) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2)) := by ring
  have hmul := mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg (r.choose k))
  have hdivp : (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k = ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k := by
    rw [div_pow]; ring
  linarith [hTcl, hred_le_n2, hmul, hloss1, hloss2, hdivp]

/-- Helper 2 for `gerbner_H1_main`: clean core `W i` size and `#BadV ≤ (δ/ε₁) * n`. -/
lemma clean_core_bounds {n r : ℕ} (hr : 1 ≤ r) (hn_pos : 0 < n)
    (B : SimpleGraph (Fin n)) (A : Fin r → Finset (Fin n))
    (hA_disj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hA_cov : ∀ v : Fin n, ∃ i : Fin r, v ∈ A i)
    {δ ε₁ : ℝ} (hδ_pos : 0 < δ) (hε₁_pos : 0 < ε₁)
    (hδ_small : δ ≤ 1 / (8 * (r : ℝ))) (hδε_small : δ / ε₁ ≤ 1 / (8 * (r : ℝ)))
    (hA_bal : ∀ i : Fin r, |((A i).card : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ * (n : ℝ))
    (hA_miss : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ)
      ≤ δ * (n : ℝ) ^ 2) :
    let W : Fin r → Finset (Fin n) := fun i =>
      (A i).filter (fun v => ∀ j : Fin r, j ≠ i → ((A j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ))
    let BadV : Finset (Fin n) := univ \ univ.biUnion W
    (BadV.card : ℝ) ≤ (δ / ε₁) * (n : ℝ) ∧
    ∀ i : Fin r,
      (n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ) ≤ ((W i).card : ℝ) ∧
      ((W i).card : ℝ) ≤ (n : ℝ) / (r : ℝ) + δ * (n : ℝ) ∧
      (n : ℝ) / (2 * (r : ℝ)) ≤ ((W i).card : ℝ) := by
  intro W BadV
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let MissE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)
  have hBadV_le : (BadV.card : ℝ) ≤ (δ / ε₁) * (n : ℝ) := by
    have hsum : (BadV.card : ℝ) * (ε₁ * (n : ℝ)) ≤ (MissE.card : ℝ) := by
      have hcard_miss : ∀ v ∈ BadV, ε₁ * (n : ℝ) ≤
          ((univ.filter (fun w : Fin n => (v, w) ∈ MissE)).card : ℝ) := by
        intro v hv
        obtain ⟨i, hvi⟩ := hA_cov v
        have hv_notW : v ∉ W i := fun hw =>
          (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨i, mem_univ _, hw⟩)
        have hnot : ¬ ∀ j : Fin r, j ≠ i → ((A j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ) :=
          fun h => hv_notW (mem_filter.mpr ⟨hvi, h⟩)
        push Not at hnot
        obtain ⟨j, hji, hlt⟩ := hnot
        have hsub : A j \ B.neighborFinset v ⊆ univ.filter (fun w => (v, w) ∈ MissE) := by
          intro w hw
          rw [mem_sdiff] at hw
          refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, i, j, hji.symm, hvi, hw.1⟩⟩
          intro hadj; exact hw.2 ((B.mem_neighborFinset v w).mpr hadj)
        exact hlt.le.trans (by exact_mod_cast card_le_card hsub)
      have h1 : (BadV.card : ℝ) * (ε₁ * (n : ℝ)) ≤
          ∑ v ∈ BadV, ((univ.filter (fun w : Fin n => (v, w) ∈ MissE)).card : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hcard_miss
      have h2 : ∑ v ∈ BadV, (univ.filter (fun w : Fin n => (v, w) ∈ MissE)).card ≤ MissE.card := by
        have hsub : BadV.biUnion (fun v => (univ.filter (fun w : Fin n => (v, w) ∈ MissE)).image (fun w => (v, w)))
            ⊆ MissE := by
          intro p hp
          obtain ⟨v, _, hp'⟩ := mem_biUnion.mp hp
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hp'
          exact (mem_filter.mp hw).2
        have hpd : Set.PairwiseDisjoint (BadV : Set (Fin n))
            (fun v => (univ.filter (fun w : Fin n => (v, w) ∈ MissE)).image (fun w => (v, w))) := by
          intro v1 _ v2 _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1
          obtain ⟨_, _, heq⟩ := mem_image.mp h2
          exact hne (congrArg Prod.fst heq).symm
        calc ∑ v ∈ BadV, (univ.filter (fun w : Fin n => (v, w) ∈ MissE)).card
            = ∑ v ∈ BadV, ((univ.filter (fun w : Fin n => (v, w) ∈ MissE)).image (fun w => (v, w))).card :=
              sum_congr rfl fun v _ => (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).symm
          _ = (BadV.biUnion (fun v => (univ.filter (fun w : Fin n => (v, w) ∈ MissE)).image (fun w => (v, w)))).card :=
              (card_biUnion hpd).symm
          _ ≤ MissE.card := card_le_card hsub
      exact h1.trans (by exact_mod_cast h2)
    have hcomb := hsum.trans hA_miss
    have hpos : 0 < ε₁ * (n : ℝ) := mul_pos hε₁_pos hnR_pos
    rw [← le_div_iff₀ hpos] at hcomb
    exact hcomb.trans_eq (by field_simp)
  refine ⟨hBadV_le, fun i => ?_⟩
  have hAi_lo : (n : ℝ) / (r : ℝ) - δ * (n : ℝ) ≤ ((A i).card : ℝ) := by
    linarith [(abs_le.mp (hA_bal i)).1]
  have hAi_hi : ((A i).card : ℝ) ≤ (n : ℝ) / (r : ℝ) + δ * (n : ℝ) := by
    linarith [(abs_le.mp (hA_bal i)).2]
  have hdiff_sub : A i \ W i ⊆ BadV := by
    intro v hv; rw [mem_sdiff] at hv
    refine mem_sdiff.mpr ⟨mem_univ _, fun hbi => ?_⟩
    obtain ⟨j, _, hvW⟩ := mem_biUnion.mp hbi
    by_cases hij : i = j
    · exact hv.2 (hij ▸ hvW)
    · exact Finset.disjoint_left.mp (hA_disj i j hij) hv.1 (filter_subset _ _ hvW)
  have hdiff_le : ((A i \ W i).card : ℝ) ≤ (δ / ε₁) * (n : ℝ) :=
    (Nat.cast_le.mpr (card_le_card hdiff_sub)).trans hBadV_le
  have hW_addR : ((W i).card : ℝ) + ((A i \ W i).card : ℝ) = ((A i).card : ℝ) := by
    have : (W i).card + (A i \ W i).card = (A i).card := by
      rw [add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
    exact_mod_cast this
  have hlo : (n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ) ≤ ((W i).card : ℝ) := by linarith
  have hhi : ((W i).card : ℝ) ≤ (n : ℝ) / (r : ℝ) + δ * (n : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (A i \ W i).card]
  have hhalf : (n : ℝ) / (2 * (r : ℝ)) ≤ ((W i).card : ℝ) := by
    have h84 : 1 / (8 * (r : ℝ)) + 1 / (8 * (r : ℝ)) = 1 / (4 * (r : ℝ)) := by ring
    have h1 : (δ + δ / ε₁) * (n : ℝ) ≤ (1 / (4 * (r : ℝ))) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hnR_pos.le
    have h2 : (n : ℝ) / (r : ℝ) - (1 / (4 * (r : ℝ))) * (n : ℝ) - (n : ℝ) / (2 * (r : ℝ)) =
        (n : ℝ) / (4 * (r : ℝ)) := by ring
    linarith [show (0 : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) by positivity]
  exact ⟨hlo, hhi, hhalf⟩

/-- Pure algebraic error-budget helper for `vertex_esym_lower`. -/
lemma vertex_esym_algebra {n r k wmin : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    (hn_16r : 16 * r ≤ n)
    {δ ε₁ γ_targ es : ℝ} (hδ_pos : 0 < δ) (hε₁_pos : 0 < ε₁) (hγ_pos : 0 < γ_targ)
    (hes_nn : 0 ≤ es) (hes_le_rk1 : es ≤ (r : ℝ) ^ (k - 1))
    (hδ_s1 : δ ≤ 1 / (8 * (r : ℝ))) (hδε_s1 : δ / ε₁ ≤ 1 / (8 * (r : ℝ)))
    (hK_b1 : δ ≤ γ_targ / (8 * ((4 * (r : ℝ)) ^ k + 4 * (r : ℝ) ^ k)))
    (hK_b2 : δ / ε₁ ≤ γ_targ / (8 * ((4 * (r : ℝ)) ^ k + 4 * (r : ℝ) ^ k)))
    (hK_b3 : 1 / (n : ℝ) ≤ γ_targ / (8 * ((4 * (r : ℝ)) ^ k + 4 * (r : ℝ) ^ k)))
    (hwmin_sub : (n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ) - 2 ≤ (wmin : ℝ))
    (hmain : ((r - 1).choose (k - 1) : ℝ) * (wmin : ℝ) ^ (k - 1) ≤
      es * ((n : ℝ) / (r : ℝ) + δ * (n : ℝ)) ^ (k - 1)
      + ((δ / ε₁) * (n : ℝ)) * (n : ℝ) ^ (k - 2)
      + (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 3)
      + (n : ℝ)
      + (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 3)) :
    ((r - 1).choose (k - 1) : ℝ) - γ_targ ≤ es := by
  have hr : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let K_err : ℝ := (4 * (r : ℝ)) ^ k + 4 * (r : ℝ) ^ k
  have hK_err_pos : 0 < K_err := by positivity
  let err0 : ℝ := δ + δ / ε₁ + 2 / (n : ℝ)
  have herr0_nn : 0 ≤ err0 := by positivity
  have hwmin_ge : (n : ℝ) / (r : ℝ) * (1 - (r : ℝ) * err0) ≤ (wmin : ℝ) := by
    have h2 : (n : ℝ) / (r : ℝ) * (1 - (r : ℝ) * err0) =
        (n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ) - 2 := by dsimp only [err0]; field_simp; ring
    linarith
  have hr_err0_le : (r : ℝ) * err0 ≤ 1 / 2 := by
    have h3 : 2 / (n : ℝ) ≤ 1 / (8 * (r : ℝ)) := by
      rw [div_le_div_iff₀ hnR_pos (by positivity)]
      exact_mod_cast (by omega : 2 * (8 * r) ≤ 1 * n)
    have h38 : 1 / (8 * (r : ℝ)) + 1 / (8 * (r : ℝ)) + 1 / (8 * (r : ℝ)) = 3 / (8 * (r : ℝ)) := by ring
    have h4 : err0 ≤ 3 / (8 * (r : ℝ)) := by dsimp only [err0]; linarith
    have := mul_le_mul_of_nonneg_left h4 hr_pos.le
    have : (r : ℝ) * (3 / (8 * (r : ℝ))) = 3 / 8 := by field_simp
    linarith
  have hwmin_pow : ((n : ℝ) / (r : ℝ)) ^ (k - 1) * (1 - ((k - 1 : ℕ) : ℝ) * ((r : ℝ) * err0)) ≤
      (wmin : ℝ) ^ (k - 1) := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((r : ℝ) * err0) by linarith) (k - 1)
    calc ((n : ℝ) / (r : ℝ)) ^ (k - 1) * (1 - ((k - 1 : ℕ) : ℝ) * ((r : ℝ) * err0))
        ≤ ((n : ℝ) / (r : ℝ)) ^ (k - 1) * (1 - (r : ℝ) * err0) ^ (k - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa [sub_eq_add_neg, mul_neg] using hbern
      _ = ((n : ℝ) / (r : ℝ) * (1 - (r : ℝ) * err0)) ^ (k - 1) := (mul_pow _ _ _).symm
      _ ≤ (wmin : ℝ) ^ (k - 1) :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) hwmin_ge (k - 1)
  have hupper_scale : ((n : ℝ) / (r : ℝ) + δ * (n : ℝ)) ^ (k - 1) ≤
      ((n : ℝ) / (r : ℝ)) ^ (k - 1) * (1 + (2 : ℝ) ^ (k - 1) * ((r : ℝ) * δ)) := by
    have hfac : (n : ℝ) / (r : ℝ) + δ * (n : ℝ) = ((n : ℝ) / (r : ℝ)) * (1 + (r : ℝ) * δ) := by field_simp
    have hrδ1 : (r : ℝ) * δ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hδ_s1 hr_pos.le
      have : (r : ℝ) * (1 / (8 * (r : ℝ))) = 1 / 8 := by field_simp
      linarith
    rw [hfac, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := one_add_pow_le_lin (by positivity) hrδ1 (k - 1)
    nlinarith [show (0 : ℝ) ≤ (r : ℝ) * δ by positivity]
  have hcomb1 : ((r - 1).choose (k - 1) : ℝ) * (wmin : ℝ) ^ (k - 1) ≤
      es * (((n : ℝ) / (r : ℝ)) ^ (k - 1) * (1 + (2 : ℝ) ^ (k - 1) * ((r : ℝ) * δ)))
      + ((δ / ε₁) * (n : ℝ)) * (n : ℝ) ^ (k - 2)
      + (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 3)
      + (n : ℝ)
      + (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 3) := by
    linarith [hmain, mul_le_mul_of_nonneg_left hupper_scale hes_nn]
  have hden_pos : 0 < ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by positivity
  have hnk1 : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 3) := by rw [← pow_add]; congr 1; omega
  have hnk2 : (n : ℝ) ^ (k - 1) = (n : ℝ) * (n : ℝ) ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
  have hnr_eq : (n : ℝ) ^ (k - 1) = (r : ℝ) ^ (k - 1) * ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by
    rw [div_pow]; field_simp
  have hErr_BadV : ((δ / ε₁) * (n : ℝ)) * (n : ℝ) ^ (k - 2) =
      (δ / ε₁) * (r : ℝ) ^ (k - 1) * ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by
    calc ((δ / ε₁) * (n : ℝ)) * (n : ℝ) ^ (k - 2) = (δ / ε₁) * (n : ℝ) ^ (k - 1) := by rw [hnk2]; ring
      _ = (δ / ε₁) * (r : ℝ) ^ (k - 1) * ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by rw [hnr_eq]; ring
  have hErr_Int : (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 3) =
      δ * (r : ℝ) ^ (k - 1) * ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by
    calc (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 3) = δ * (n : ℝ) ^ (k - 1) := by rw [hnk1]; ring
      _ = δ * (r : ℝ) ^ (k - 1) * ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by rw [hnr_eq]; ring
  have hErr_n : (n : ℝ) ≤ (1 / (n : ℝ)) * (r : ℝ) ^ (k - 1) * ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by exact_mod_cast hn_pos) (by omega)
    have h2 : (1 / (n : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) := by field_simp
    calc (n : ℝ) = (1 / (n : ℝ)) * (n : ℝ) ^ 2 := h2.symm
      _ ≤ (1 / (n : ℝ)) * (n : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / (n : ℝ)) * (r : ℝ) ^ (k - 1) * ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by rw [hnr_eq]; ring
  have htot_err :
      ((r - 1).choose (k - 1) : ℝ) * (((k - 1 : ℕ) : ℝ) * ((r : ℝ) * err0))
      + es * ((2 : ℝ) ^ (k - 1) * ((r : ℝ) * δ))
      + (r : ℝ) ^ (k - 1) * (δ / ε₁ + δ + 1 / (n : ℝ) + δ) ≤ γ_targ := by
    have hrk1 : (r : ℝ) ^ (k - 1) * (r : ℝ) = (r : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hch_k1 : ((r - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ (k - 1) := by
      have hnat : (r - 1).choose (k - 1) * (k - 1) ≤ r ^ (k - 1) := by
        have h1 := Nat.add_one_mul_choose_eq (r - 2) (k - 2)
        have hr2 : r - 2 + 1 = r - 1 := by omega
        have hk2 : k - 2 + 1 = k - 1 := by omega
        rw [hr2, hk2] at h1
        have h2 : (r - 2).choose (k - 2) ≤ r ^ (k - 2) :=
          (Nat.choose_le_pow (r - 2) (k - 2)).trans (Nat.pow_le_pow_left (Nat.sub_le r 2) _)
        calc (r - 1).choose (k - 1) * (k - 1)
            = (r - 1) * (r - 2).choose (k - 2) := h1.symm
          _ ≤ r * r ^ (k - 2) := Nat.mul_le_mul (Nat.sub_le r 1) h2
          _ = r ^ (k - 1) := by rw [← pow_succ', hk2]
      exact_mod_cast hnat
    have hp1' : ((r - 1).choose (k - 1) : ℝ) * (((k - 1 : ℕ) : ℝ) * ((r : ℝ) * err0)) ≤
        (r : ℝ) ^ k * err0 := by
      calc _ = (((r - 1).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ)) * (r : ℝ) * err0 := by ring
        _ ≤ (r : ℝ) ^ (k - 1) * (r : ℝ) * err0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch_k1 hr_pos.le) herr0_nn
        _ = (r : ℝ) ^ k * err0 := by rw [hrk1]
    have hp2 : es * ((2 : ℝ) ^ (k - 1) * ((r : ℝ) * δ)) ≤ (4 * (r : ℝ)) ^ k * δ := by
      have h1 : (2 : ℝ) ^ (k - 1) ≤ (4 : ℝ) ^ k :=
        (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
      calc es * ((2 : ℝ) ^ (k - 1) * ((r : ℝ) * δ))
          ≤ (r : ℝ) ^ (k - 1) * ((4 : ℝ) ^ k * ((r : ℝ) * δ)) :=
            mul_le_mul hes_le_rk1 (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity) (by positivity)
        _ = (4 : ℝ) ^ k * ((r : ℝ) ^ (k - 1) * (r : ℝ)) * δ := by ring
        _ = (4 * (r : ℝ)) ^ k * δ := by rw [hrk1, mul_pow]
    have hp3 : (r : ℝ) ^ (k - 1) * (δ / ε₁ + δ + 1 / (n : ℝ) + δ) ≤
        (r : ℝ) ^ k * (δ / ε₁ + 2 * δ + 1 / (n : ℝ)) := by
      have h1 : (r : ℝ) ^ (k - 1) ≤ (r : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hr) (by omega)
      have : δ / ε₁ + δ + 1 / (n : ℝ) + δ = δ / ε₁ + 2 * δ + 1 / (n : ℝ) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hRHS : (r : ℝ) ^ k * err0 + (4 * (r : ℝ)) ^ k * δ + (r : ℝ) ^ k * (δ / ε₁ + 2 * δ + 1 / (n : ℝ))
        = ((4 * (r : ℝ)) ^ k + 3 * (r : ℝ) ^ k) * δ + (2 * (r : ℝ) ^ k) * (δ / ε₁) +
          (3 * (r : ℝ) ^ k) * (1 / (n : ℝ)) := by dsimp only [err0]; ring
    have hK_sum : K_err * (δ + δ / ε₁ + 1 / (n : ℝ)) ≤ γ_targ := by
      have h1 : δ + δ / ε₁ + 1 / (n : ℝ) ≤ 3 * (γ_targ / (8 * K_err)) := by
        dsimp only [K_err]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hK_err_pos.le
      have h3 : K_err * (3 * (γ_targ / (8 * K_err))) = 3 / 8 * γ_targ := by field_simp
      linarith
    have hK1 : ((4 * (r : ℝ)) ^ k + 3 * (r : ℝ) ^ k) * δ ≤ K_err * δ :=
      mul_le_mul_of_nonneg_right (by dsimp only [K_err]; linarith [show (0 : ℝ) ≤ (r : ℝ) ^ k by positivity]) hδ_pos.le
    have hK2 : (2 * (r : ℝ) ^ k) * (δ / ε₁) ≤ K_err * (δ / ε₁) :=
      mul_le_mul_of_nonneg_right (by dsimp only [K_err]; linarith [show (0 : ℝ) ≤ (4 * (r : ℝ)) ^ k by positivity, show (0 : ℝ) ≤ (r : ℝ) ^ k by positivity]) (by positivity)
    have hK3 : (3 * (r : ℝ) ^ k) * (1 / (n : ℝ)) ≤ K_err * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by dsimp only [K_err]; linarith [show (0 : ℝ) ≤ (4 * (r : ℝ)) ^ k by positivity, show (0 : ℝ) ≤ (r : ℝ) ^ k by positivity]) (by positivity)
    linarith [hp1', hp2, hp3, hRHS, hK1, hK2, hK3, hK_sum]
  have hfinal_mul : (((r - 1).choose (k - 1) : ℝ) - γ_targ) * ((n : ℝ) / (r : ℝ)) ^ (k - 1) ≤
      es * ((n : ℝ) / (r : ℝ)) ^ (k - 1) := by
    have hmul_c := mul_le_mul_of_nonneg_left hwmin_pow (Nat.cast_nonneg ((r - 1).choose (k - 1)))
    have hmul_e := mul_le_mul_of_nonneg_right htot_err hden_pos.le
    linarith [hcomb1, hmul_c, hmul_e, hErr_BadV, hErr_Int, hErr_n]
  exact le_of_mul_le_mul_right hfinal_mul hden_pos

/-- Helper 3 for `gerbner_H1_main`: `esym univ (c u) (k - 1) ≥ C(r - 1, k - 1) - γ_targ`. -/
lemma vertex_esym_lower {m n r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r) (hm : 4 ≤ m)
    {F : SimpleGraph (Fin m)} {G B : SimpleGraph (Fin n)}
    (hBG : B ≤ G) (hGfree : ¬ ContainsCopy F G)
    (hmax : ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
      G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
        G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card)
    (A : Fin r → Finset (Fin n)) (hA_disj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    {δ ε₁ γ_targ : ℝ} (hδ_pos : 0 < δ) (hε₁_pos : 0 < ε₁) (hγ_pos : 0 < γ_targ)
    (hε1_m : ε₁ ≤ 1 / (8 * (r : ℝ) * (m : ℝ)))
    (hδ_s1 : δ ≤ 1 / (8 * (r : ℝ))) (hδε_s1 : δ / ε₁ ≤ 1 / (8 * (r : ℝ)))
    (hK_b1 : δ ≤ γ_targ / (8 * ((4 * (r : ℝ)) ^ k + 4 * (r : ℝ) ^ k)))
    (hK_b2 : δ / ε₁ ≤ γ_targ / (8 * ((4 * (r : ℝ)) ^ k + 4 * (r : ℝ) ^ k)))
    (hK_b3 : 1 / (n : ℝ) ≤ γ_targ / (8 * ((4 * (r : ℝ)) ^ k + 4 * (r : ℝ) ^ k)))
    (hn_4rm : 4 * r * m + 1 ≤ n)
    (hA_int : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ) ≤ δ * (n : ℝ) ^ 2)
    (hA_miss : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ) ≤ δ * (n : ℝ) ^ 2)
    (hBadV_le : ((univ \ univ.biUnion (fun i : Fin r =>
        (A i).filter (fun v => ∀ j : Fin r, j ≠ i → ((A j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ)))).card : ℝ)
      ≤ (δ / ε₁) * (n : ℝ))
    (hW_size : ∀ i : Fin r,
      let Wi := (A i).filter (fun v => ∀ j : Fin r, j ≠ i → ((A j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ))
      (n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ) ≤ (Wi.card : ℝ) ∧
      (Wi.card : ℝ) ≤ (n : ℝ) / (r : ℝ) + δ * (n : ℝ) ∧
      (n : ℝ) / (2 * (r : ℝ)) ≤ (Wi.card : ℝ))
    (u : Fin n) :
    let W : Fin r → Finset (Fin n) := fun i =>
      (A i).filter (fun v => ∀ j : Fin r, j ≠ i → ((A j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ))
    let c : Fin r → ℝ := fun i => ((W i ∩ B.neighborFinset u).card : ℝ) / ((W i).card : ℝ)
    ((r - 1).choose (k - 1) : ℝ) - γ_targ ≤ esym univ c (k - 1) := by
  intro W c
  have hr : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let BadV : Finset (Fin n) := univ \ univ.biUnion W
  let MissE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)
  let IntE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)
  have hc_bounds : ∀ i, 0 ≤ c i ∧ c i ≤ 1 := fun i => by
    have hWi_pos : (0 : ℝ) < ((W i).card : ℝ) := lt_of_lt_of_le (by positivity) (hW_size i).2.2
    exact ⟨by positivity, (div_le_one hWi_pos).mpr (by exact_mod_cast card_le_card inter_subset_left)⟩
  let wmin : ℕ := Nat.floor ((n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ)) - 1
  have hfl_ge1 : 1 ≤ Nat.floor ((n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ)) := by
    rw [Nat.one_le_floor_iff]
    have h84 : 1 / (8 * (r : ℝ)) + 1 / (8 * (r : ℝ)) = 1 / (4 * (r : ℝ)) := by ring
    have h1 : (δ + δ / ε₁) * (n : ℝ) ≤ (1 / (4 * (r : ℝ))) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hnR_pos.le
    have h2 : (n : ℝ) / (r : ℝ) - (1 / (4 * (r : ℝ))) * (n : ℝ) - (n : ℝ) / (2 * (r : ℝ)) =
        (n : ℝ) / (4 * (r : ℝ)) := by ring
    have h3 : (1 : ℝ) ≤ (n : ℝ) / (2 * (r : ℝ)) := by
      rw [one_le_div (by positivity)]
      have : 2 * r ≤ n := by nlinarith
      exact_mod_cast this
    linarith [show (0 : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) by positivity]
  have hwmin_le : ∀ j : Fin r, j ≠ ⟨0, hr⟩ → wmin + 1 ≤ (W j).card := fun j _ => by
    have h1 : Nat.floor ((n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ)) ≤ (W j).card :=
      Nat.floor_le_of_le (hW_size j).1
    dsimp only [wmin]; omega
  have hA0_big : (m : ℝ) + (m : ℝ) * ε₁ * (n : ℝ) < ((A ⟨0, hr⟩).card : ℝ) := by
    have h1 : (n : ℝ) / (2 * (r : ℝ)) ≤ ((A ⟨0, hr⟩).card : ℝ) :=
      (hW_size ⟨0, hr⟩).2.2.trans (by exact_mod_cast card_le_card (filter_subset _ _))
    have h2 : (m : ℝ) * ε₁ ≤ 1 / (8 * (r : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hε1_m (show (0 : ℝ) ≤ (m : ℝ) by positivity)
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have : (m : ℝ) * (1 / (8 * (r : ℝ) * (m : ℝ))) = 1 / (8 * (r : ℝ)) := by field_simp
      linarith
    have h3 : (m : ℝ) < (n : ℝ) / (4 * (r : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      exact_mod_cast (by nlinarith : m * (4 * r) < n)
    have h4 : (m : ℝ) * ε₁ * (n : ℝ) ≤ (n : ℝ) / (8 * (r : ℝ)) :=
      (mul_le_mul_of_nonneg_right h2 hnR_pos.le).trans_eq (by ring)
    have h5 : (n : ℝ) / (2 * (r : ℝ)) - ((n : ℝ) / (4 * (r : ℝ)) + (n : ℝ) / (8 * (r : ℝ))) =
        (n : ℝ) / (8 * (r : ℝ)) := by ring
    linarith [show (0 : ℝ) < (n : ℝ) / (8 * (r : ℝ)) by positivity]
  have hrew := rewire_cliqueDeg_lower hk hkr hBG hGfree hmax A W hA_disj
    (fun _ => filter_subset _ _) hε₁_pos.le
    (fun j hj y hy => (mem_filter.mp hy).2 ⟨0, hr⟩ hj.symm) hA0_big hwmin_le u
  have hup := cliqueDeg_upper_esym hk B A W hA_disj (fun _ => filter_subset _ _) u
  have hes_scale : esym univ (fun i : Fin r => ((W i ∩ B.neighborFinset u).card : ℝ)) (k - 1) ≤
      esym univ c (k - 1) * ((n : ℝ) / (r : ℝ) + δ * (n : ℝ)) ^ (k - 1) := by
    unfold esym; rw [sum_mul]
    refine sum_le_sum fun I hI => ?_
    have hIc : I.card = k - 1 := (mem_powersetCard.mp hI).2
    have hprod_eq : ∏ i ∈ I, ((W i ∩ B.neighborFinset u).card : ℝ) =
        (∏ i ∈ I, c i) * (∏ i ∈ I, ((W i).card : ℝ)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have hWi_pos : (0 : ℝ) < ((W i).card : ℝ) := lt_of_lt_of_le (by positivity) (hW_size i).2.2
      dsimp only [c]; rw [div_mul_cancel₀ _ hWi_pos.ne']
    rw [hprod_eq]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => (hc_bounds i).1)
    calc ∏ i ∈ I, ((W i).card : ℝ)
        ≤ ∏ _i ∈ I, ((n : ℝ) / (r : ℝ) + δ * (n : ℝ)) :=
          prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hW_size i).2.1)
      _ = ((n : ℝ) / (r : ℝ) + δ * (n : ℝ)) ^ (k - 1) := by rw [prod_const, hIc]
  have hwmin_sub : (n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ) - 2 ≤ (wmin : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((n : ℝ) / (r : ℝ) - (δ + δ / ε₁) * (n : ℝ))
    dsimp only [wmin]; rw [Nat.cast_sub hfl_ge1, Nat.cast_one]; linarith
  have hrewR : ((r - 1).choose (k - 1) : ℝ) * (wmin : ℝ) ^ (k - 1) ≤
      (cliqueDeg B k u : ℝ) + (n : ℝ) + (MissE.card : ℝ) * (n : ℝ) ^ (k - 3) := by exact_mod_cast hrew
  have hmain : ((r - 1).choose (k - 1) : ℝ) * (wmin : ℝ) ^ (k - 1) ≤
      esym univ c (k - 1) * ((n : ℝ) / (r : ℝ) + δ * (n : ℝ)) ^ (k - 1)
      + ((δ / ε₁) * (n : ℝ)) * (n : ℝ) ^ (k - 2)
      + (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 3)
      + (n : ℝ)
      + (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 3) := by
    have h1 := mul_le_mul_of_nonneg_right hBadV_le (show (0 : ℝ) ≤ (n : ℝ) ^ (k - 2) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hA_int (show (0 : ℝ) ≤ (n : ℝ) ^ (k - 3) by positivity)
    have h3 := mul_le_mul_of_nonneg_right hA_miss (show (0 : ℝ) ≤ (n : ℝ) ^ (k - 3) by positivity)
    linarith [hrewR, hup, hes_scale, h1, h2, h3]
  have hes_le_r : esym univ c (k - 1) ≤ (r : ℝ) ^ (k - 1) := by
    have h1 : esym univ c (k - 1) ≤ (r.choose (k - 1) : ℝ) := by
      simpa using esym_le_choose (univ : Finset (Fin r)) (fun i _ => (hc_bounds i).1)
        (fun i _ => (hc_bounds i).2) (k - 1)
    exact h1.trans (by exact_mod_cast Nat.choose_le_pow r (k - 1))
  exact vertex_esym_algebra hk hkr (by nlinarith : 16 * r ≤ n) hδ_pos hε₁_pos hγ_pos
    (esym_nonneg _ (fun i _ => (hc_bounds i).1) _) hes_le_r hδ_s1 hδε_s1 hK_b1 hK_b2 hK_b3
    hwmin_sub hmain

/-- Helper 4 for `gerbner_H1_main`: every red edge has both endpoints in `X`, and `#X < L`. -/
lemma red_edges_localized_in_X {m n r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r) (hm : 1 ≤ m)
    {F : SimpleGraph (Fin m)} (col : F.Coloring (Fin (r + 1)))
    {G B : SimpleGraph (Fin n)} (hBG : B ≤ G) (hGfree : ¬ ContainsCopy F G)
    (hmax : ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
      G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
        G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card)
    (hmin : ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
      G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card =
        G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card →
      G.edgeSet.ncard - B.edgeSet.ncard ≤ G'.edgeSet.ncard - B'.edgeSet.ncard)
    (A : Fin r → Finset (Fin n)) {ε₀ ε₁ : ℝ} (hε₀_def : ε₀ = 1 / (40 * (r : ℝ) * ((r - 1).choose (k - 2) : ℝ)))
    (hε₁_pos : 0 < ε₁) (hn_pos : 0 < n)
    (hε1_p : ε₁ ≤ ε₀ / (16 * (r : ℝ) ^ 2 * (m : ℝ)))
    (hε1_g : ε₁ ≤ 1 / (80 * (r : ℝ) ^ 2 * (k : ℝ)))
    (L : ℕ) (hL_def : L = m * (Nat.ceil (4 / ε₀) + 1) ^ r)
    (hn_pigeon : 8 * (r : ℝ) * (m : ℝ) * (2 : ℝ) ^ L / ε₀ ≤ (n : ℝ))
    (hW_half : ∀ i : Fin r,
      let Wi := (A i).filter (fun v => ∀ j : Fin r, j ≠ i → ((A j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ))
      (n : ℝ) / (2 * (r : ℝ)) ≤ (Wi.card : ℝ))
    (hes_lower : ∀ u : Fin n,
      let W : Fin r → Finset (Fin n) := fun i =>
        (A i).filter (fun v => ∀ j : Fin r, j ≠ i → ((A j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ))
      ((r - 1).choose (k - 1) : ℝ) - 1 / (40 * (r : ℝ)) ≤
        esym univ (fun i => ((W i ∩ B.neighborFinset u).card : ℝ) / ((W i).card : ℝ)) (k - 1)) :
    G.edgeSet.ncard - B.edgeSet.ncard ≤ L ^ 2 := by
  have hr : 1 ≤ r := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hc_rk2_pos : (0 : ℝ) < ((r - 1).choose (k - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 2 ≤ r - 1)
  have hε₀_pos : 0 < ε₀ := by rw [hε₀_def]; positivity
  have hBfree : ¬ ContainsCopy F B := fun ⟨f, hf⟩ => hGfree ⟨f, fun i j hij => hBG (hf i j hij)⟩
  let W : Fin r → Finset (Fin n) := fun i =>
    (A i).filter (fun v => ∀ j : Fin r, j ≠ i → ((A j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ))
  let c : Fin n → Fin r → ℝ := fun u i => ((W i ∩ B.neighborFinset u).card : ℝ) / ((W i).card : ℝ)
  have hc_bounds : ∀ u i, 0 ≤ c u i ∧ c u i ≤ 1 := fun u i => by
    have hWi_pos : (0 : ℝ) < ((W i).card : ℝ) := lt_of_lt_of_le (by positivity) (hW_half i)
    exact ⟨by positivity, (div_le_one hWi_pos).mpr (by exact_mod_cast card_le_card inter_subset_left)⟩
  have hW_deg' : ∀ i j : Fin r, i ≠ j → ∀ v ∈ W i, ((W j \ B.neighborFinset v).card : ℝ) ≤ ε₁ * (n : ℝ) := by
    intro i j hij v hv
    have hsub : W j \ B.neighborFinset v ⊆ A j \ B.neighborFinset v :=
      sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans ((mem_filter.mp hv).2 j hij.symm)
  let X : Finset (Fin n) := univ.filter (fun u : Fin n => ∀ i : Fin r, ε₀ ≤ c u i)
  have hX_lt : X.card < L := by
    by_contra hge; push Not at hge
    have hW_small : ∀ i : Fin r, (r : ℝ) * (m : ℝ) * ε₁ * (n : ℝ) ≤ (ε₀ / 4) * ((W i).card : ℝ) := by
      intro i
      have h1 : (r : ℝ) * (m : ℝ) * ε₁ ≤ ε₀ / (8 * (r : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hε1_p (show (0 : ℝ) ≤ (r : ℝ) * (m : ℝ) by positivity)
        have hrm : (r : ℝ) * (m : ℝ) * (ε₀ / (16 * (r : ℝ) ^ 2 * (m : ℝ))) = ε₀ / (16 * (r : ℝ)) := by
          field_simp
        have h168 : ε₀ / (8 * (r : ℝ)) - ε₀ / (16 * (r : ℝ)) = ε₀ / (16 * (r : ℝ)) := by ring
        linarith [show (0 : ℝ) ≤ ε₀ / (16 * (r : ℝ)) by positivity]
      calc (r : ℝ) * (m : ℝ) * ε₁ * (n : ℝ)
          ≤ (ε₀ / (8 * (r : ℝ))) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hnR_pos.le
        _ = (ε₀ / 4) * ((n : ℝ) / (2 * (r : ℝ))) := by ring
        _ ≤ (ε₀ / 4) * ((W i).card : ℝ) := mul_le_mul_of_nonneg_left (hW_half i) (by positivity)
    have hX_deg : ∀ x ∈ X, ∀ i : Fin r, ε₀ * ((W i).card : ℝ) ≤ ((W i ∩ B.neighborFinset x).card : ℝ) := by
      intro x hx i
      have h1 := (mem_filter.mp hx).2 i
      have hWi_pos : (0 : ℝ) < ((W i).card : ℝ) := lt_of_lt_of_le (by positivity) (hW_half i)
      dsimp only [c] at h1; rwa [le_div_iff₀ hWi_pos] at h1
    have hW_big : ∀ i : Fin r, (m : ℝ) * (2 : ℝ) ^ L ≤ (ε₀ / 4) * ((W i).card : ℝ) := by
      intro i
      have h2 := mul_le_mul_of_nonneg_left hn_pigeon (show (0 : ℝ) ≤ ε₀ / (8 * (r : ℝ)) by positivity)
      have h3 : (ε₀ / (8 * (r : ℝ))) * (8 * (r : ℝ) * (m : ℝ) * (2 : ℝ) ^ L / ε₀) = (m : ℝ) * (2 : ℝ) ^ L := by
        field_simp
      calc (m : ℝ) * (2 : ℝ) ^ L ≤ (ε₀ / (8 * (r : ℝ))) * (n : ℝ) := by linarith
        _ = (ε₀ / 4) * ((n : ℝ) / (2 * (r : ℝ))) := by ring
        _ ≤ (ε₀ / 4) * ((W i).card : ℝ) := mul_le_mul_of_nonneg_left (hW_half i) (by positivity)
    obtain ⟨S, hScard, hSadj⟩ :=
      pigeonhole_multipartite_of_high_degree hm B W hε₀_pos hε₁_pos.le hW_deg' hW_small X hX_deg
        L hL_def hge hW_big
    exact hBfree (containsCopy_of_completeMultipartite col S hScard hSadj)
  have hnot : ∀ u v : Fin n, G.Adj u v → ¬ B.Adj u v → u ∉ X → False := by
    intro u v hGuv hBuv hu_notX
    have hex_i0 : ∃ i0 : Fin r, c u i0 < ε₀ := by
      by_contra hall; push Not at hall; exact hu_notX (mem_filter.mpr ⟨mem_univ _, hall⟩)
    obtain ⟨i0, hi0⟩ := hex_i0
    have hu_large : ∀ j : Fin r, j ≠ i0 → 1 - 1 / (20 * (r : ℝ)) ≤ c u j := by
      intro j hji
      have h1 := esym_others_large hk hkr (fun i => (hc_bounds u i).1)
        (fun i => (hc_bounds u i).2) hε₀_pos.le (hes_lower u) hi0 j hji
      have h2 : ε₀ * ((r - 1).choose (k - 2) : ℝ) = 1 / (40 * (r : ℝ)) := by rw [hε₀_def]; field_simp
      have h3 : 1 / (40 * (r : ℝ)) + ε₀ * ((r - 1).choose (k - 2) : ℝ) = 1 / (20 * (r : ℝ)) := by
        rw [h2]; ring
      linarith
    have hv_most1 : ∃ i1 : Fin r, ∀ j : Fin r, j ≠ i1 → 1 / (10 * (r : ℝ)) ≤ c v j := by
      by_cases hex : ∃ i1 : Fin r, c v i1 < 1 / (10 * (r : ℝ))
      · obtain ⟨i1, hi1⟩ := hex
        refine ⟨i1, fun j hji => ?_⟩
        by_contra hlt; push Not at hlt
        have hγ4 : ((r - 1).choose (k - 1) : ℝ) - 1 / 4 ≤ esym univ (c v) (k - 1) := by
          have h1 : 1 / (40 * (r : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
          linarith [hes_lower v]
        exact esym_at_most_one_small hk hkr (fun i => (hc_bounds v i).1)
          (fun i => (hc_bounds v i).2) hγ4 i1 j hji.symm ⟨hi1, hlt⟩
      · push Not at hex; exact ⟨⟨0, hr⟩, fun j _ => hex j⟩
    obtain ⟨i1, hv_large⟩ := hv_most1
    have hrem : k - 2 ≤ ((univ : Finset (Fin r)) \ ({i0, i1} : Finset (Fin r))).card := by
      have hcard2 : ({i0, i1} : Finset (Fin r)).card ≤ 2 := card_le_two
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := exists_subset_card_eq hrem
    let S : Fin r → Finset (Fin n) := fun j => W j ∩ (B.neighborFinset u ∩ B.neighborFinset v)
    have hS_big : ∀ j ∈ I₀, ((I₀.card : ℝ) * ε₁ * (n : ℝ)) < ((S j).card : ℝ) := by
      intro j hj
      have hj_not : j ∉ ({i0, i1} : Finset (Fin r)) := (mem_sdiff.mp (hI₀_sub hj)).2
      have hWi_pos : (0 : ℝ) < ((W j).card : ℝ) := lt_of_lt_of_le (by positivity) (hW_half j)
      have hcu : (1 - 1 / (20 * (r : ℝ))) * ((W j).card : ℝ) ≤ ((W j ∩ B.neighborFinset u).card : ℝ) := by
        have := hu_large j (fun h => hj_not (by simp [h])); dsimp only [c] at this; rwa [le_div_iff₀ hWi_pos] at this
      have hcv : (1 / (10 * (r : ℝ))) * ((W j).card : ℝ) ≤ ((W j ∩ B.neighborFinset v).card : ℝ) := by
        have := hv_large j (fun h => hj_not (by simp [h])); dsimp only [c] at this; rwa [le_div_iff₀ hWi_pos] at this
      have hie : (W j ∩ B.neighborFinset u).card + (W j ∩ B.neighborFinset v).card ≤ (W j).card + (S j).card := by
        have h1 := card_union_add_card_inter (W j ∩ B.neighborFinset u) (W j ∩ B.neighborFinset v)
        have hu_sub : (W j ∩ B.neighborFinset u) ∪ (W j ∩ B.neighborFinset v) ⊆ W j :=
          union_subset inter_subset_left inter_subset_left
        have hi_eq : (W j ∩ B.neighborFinset u) ∩ (W j ∩ B.neighborFinset v) = S j := by
          ext x; simp only [S, mem_inter]; tauto
        rw [hi_eq] at h1; have h2 := card_le_card hu_sub; omega
      have hieR : ((W j ∩ B.neighborFinset u).card : ℝ) + ((W j ∩ B.neighborFinset v).card : ℝ) ≤
          ((W j).card : ℝ) + ((S j).card : ℝ) := by exact_mod_cast hie
      have hSj_ge : (1 / (20 * (r : ℝ))) * ((W j).card : ℝ) ≤ ((S j).card : ℝ) := by
        have : (1 - 1 / (20 * (r : ℝ))) * ((W j).card : ℝ) + (1 / (10 * (r : ℝ))) * ((W j).card : ℝ) -
            ((W j).card : ℝ) = (1 / (20 * (r : ℝ))) * ((W j).card : ℝ) := by ring
        linarith
      have hSj_n : (n : ℝ) / (40 * (r : ℝ) ^ 2) ≤ ((S j).card : ℝ) := by
        calc (n : ℝ) / (40 * (r : ℝ) ^ 2) = (1 / (20 * (r : ℝ))) * ((n : ℝ) / (2 * (r : ℝ))) := by ring
          _ ≤ (1 / (20 * (r : ℝ))) * ((W j).card : ℝ) := mul_le_mul_of_nonneg_left (hW_half j) (by positivity)
          _ ≤ ((S j).card : ℝ) := hSj_ge
      have hε1_lt : ((I₀.card : ℝ) * ε₁ * (n : ℝ)) < (n : ℝ) / (40 * (r : ℝ) ^ 2) := by
        rw [hI₀_card]
        have hk2_le : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 2
        have h1 : ((k - 2 : ℕ) : ℝ) * ε₁ ≤ 1 / (80 * (r : ℝ) ^ 2) := by
          calc ((k - 2 : ℕ) : ℝ) * ε₁ ≤ (k : ℝ) * (1 / (80 * (r : ℝ) ^ 2 * (k : ℝ))) :=
                mul_le_mul hk2_le hε1_g hε₁_pos.le (by positivity)
            _ = 1 / (80 * (r : ℝ) ^ 2) := by field_simp
        calc ((k - 2 : ℕ) : ℝ) * ε₁ * (n : ℝ)
            ≤ (1 / (80 * (r : ℝ) ^ 2)) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hnR_pos.le
          _ = (n : ℝ) / (80 * (r : ℝ) ^ 2) := by ring
          _ < (n : ℝ) / (40 * (r : ℝ) ^ 2) := by
              have : (n : ℝ) / (40 * (r : ℝ) ^ 2) - (n : ℝ) / (80 * (r : ℝ) ^ 2) =
                  (n : ℝ) / (80 * (r : ℝ) ^ 2) := by ring
              linarith [show (0 : ℝ) < (n : ℝ) / (80 * (r : ℝ) ^ 2) by positivity]
      exact hε1_lt.trans_le hSj_n
    obtain ⟨T, hTsub, hTcl⟩ := greedy_common_clique B W S hε₁_pos.le
      (fun _ => inter_subset_left) hW_deg' I₀ hS_big
    rw [hI₀_card] at hTcl
    have hT_nbr : T ⊆ B.neighborFinset u ∩ B.neighborFinset v := fun x hx => by
      obtain ⟨j, _, hxj⟩ := mem_biUnion.mp (hTsub hx)
      exact (mem_inter.mp hxj).2
    exact red_edge_no_common_clique hk hBG hGfree hmax hmin hGuv hBuv T hT_nbr hTcl
  rw [edgeSet_ncard_sub_eq hBG]
  have hsub : G.edgeFinset \ B.edgeFinset ⊆ (X ×ˢ X).image (fun p => s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet] at he
      have hu : u ∈ X := by by_contra h; exact hnot u v he.1 he.2 h
      have hv : v ∈ X := by by_contra h; exact hnot v u he.1.symm (fun h' => he.2 h'.symm) h
      exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
  calc (G.edgeFinset \ B.edgeFinset).card
      ≤ ((X ×ˢ X).image (fun p => s(p.1, p.2))).card := card_le_card hsub
    _ ≤ (X ×ˢ X).card := card_image_le
    _ = X.card * X.card := card_product X X
    _ ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hX_lt.le hX_lt.le

/-- Main theorem (Gerbner's Theorem 1.7(ii) red-edge bound): `OMA.R_arxiv_2301_01137_R1.H1`. -/
theorem gerbner_H1_main :
    ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 3 ≤ k →
      (k : ℕ∞) < F.chromaticNumber → ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ G B : SimpleGraph (Fin n), B ≤ G ∧ ¬ ContainsCopy F G ∧
          G.edgeSet.ncard - B.edgeSet.ncard ≤ C ∧
          ∀ G' B' : SimpleGraph (Fin n), B' ≤ G' → ¬ ContainsCopy F G' →
            G'.edgeSet.ncard - B'.edgeSet.ncard + (B'.cliqueFinset k).card ≤
              G.edgeSet.ncard - B.edgeSet.ncard + (B.cliqueFinset k).card := by
  intro m F k hk hχ
  obtain ⟨r, hkr, hr1m, ⟨col⟩, hnc_r, hbot⟩ := chromaticNumber_decomp F hk hχ
  have hr : 1 ≤ r := by omega
  have hm : 4 ≤ m := by omega
  have hc_rk2_pos : (0 : ℝ) < ((r - 1).choose (k - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 2 ≤ r - 1)
  let ε₀ : ℝ := 1 / (40 * (r : ℝ) * ((r - 1).choose (k - 2) : ℝ))
  have hε₀_pos : 0 < ε₀ := by positivity
  let L : ℕ := m * (Nat.ceil (4 / ε₀) + 1) ^ r
  let ε₁ : ℝ := min (1 / (8 * (r : ℝ) * (m : ℝ)))
    (min (ε₀ / (16 * (r : ℝ) ^ 2 * (m : ℝ))) (1 / (80 * (r : ℝ) ^ 2 * (k : ℝ))))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let γ_targ : ℝ := 1 / (40 * (r : ℝ))
  have hγ_pos : 0 < γ_targ := by positivity
  let K_err : ℝ := (4 * (r : ℝ)) ^ k + 4 * (r : ℝ) ^ k
  have hK_err_pos : 0 < K_err := by positivity
  let δ : ℝ := min (1 / (8 * (r : ℝ)))
    (min (ε₁ / (8 * (r : ℝ))) (min (γ_targ / (8 * K_err)) (ε₁ * γ_targ / (8 * K_err))))
  have hδ_pos : 0 < δ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨η, N₀, hη_pos, hstab⟩ := stability_of_F_free hk hkr col hδ_pos
  let N_turan : ℕ := Nat.ceil ((2 * (r : ℝ) ^ (k + 1) + 2) / η) + r + 1
  let N_pigeon : ℕ := Nat.ceil (8 * (r : ℝ) * (m : ℝ) * (2 : ℝ) ^ L / ε₀) + 1
  let N_deg : ℕ := Nat.ceil (8 * K_err / γ_targ) + 4 * r * m + 1
  let N : ℕ := max N₀ (max N_turan (max N_pigeon N_deg))
  refine ⟨L ^ 2, N, fun n hn => ?_⟩
  have hn_N0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_turan : N_turan ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_pigeon : N_pigeon ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_deg : N_deg ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨G, B, hBG, hGfree, hmax, hmin⟩ := exists_min_red_extremal (n := n) (k := k) F (hbot n)
  have hBfree : ¬ ContainsCopy F B := fun ⟨f, hf⟩ => hGfree ⟨f, fun i j hij => hBG (hf i j hij)⟩
  have hn_big_turan : (2 * (r : ℝ) ^ (k + 1) + 2) / η ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 * (r : ℝ) ^ (k + 1) + 2) / η) ≤ n))
  have hBcl := turan_clique_lower_real hk hkr hnc_r hmax hη_pos (by omega) hn_big_turan
  obtain ⟨A, hA_disj, hA_cov, hA_bal, hA_int, hA_miss⟩ := hstab n hn_N0 B hBfree hBcl
  have hδ_s1 : δ ≤ 1 / (8 * (r : ℝ)) := min_le_left _ _
  have hδε_s1 : δ / ε₁ ≤ 1 / (8 * (r : ℝ)) := by
    have hδ_le : δ ≤ ε₁ / (8 * (r : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_le_iff₀ hε₁_pos]
    linarith [show (1 / (8 * (r : ℝ))) * ε₁ = ε₁ / (8 * (r : ℝ)) by ring]
  obtain ⟨hBadV_le, hW_size⟩ := clean_core_bounds hr hn_pos B A hA_disj hA_cov hδ_pos hε₁_pos
    hδ_s1 hδε_s1 hA_bal hA_miss
  have hK_b1 : δ ≤ γ_targ / (8 * K_err) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hK_b2 : δ / ε₁ ≤ γ_targ / (8 * K_err) := by
    have hδ_le : δ ≤ ε₁ * γ_targ / (8 * K_err) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [div_le_iff₀ hε₁_pos]
    linarith [show γ_targ / (8 * K_err) * ε₁ = ε₁ * γ_targ / (8 * K_err) by ring]
  have hK_b3 : 1 / (n : ℝ) ≤ γ_targ / (8 * K_err) := by
    have h1 : 8 * K_err / γ_targ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (8 * K_err / γ_targ) ≤ n))
    rw [div_le_div_iff₀ hnR_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hγ_pos.le
    rw [mul_div_cancel₀ _ hγ_pos.ne'] at this; linarith
  have hes_lower := fun u => vertex_esym_lower hk hkr hm hBG hGfree hmax A hA_disj hδ_pos hε₁_pos
    hγ_pos (min_le_left _ _) hδ_s1 hδε_s1 hK_b1 hK_b2 hK_b3 (by omega) hA_int hA_miss hBadV_le
    hW_size u
  have hn_pig : 8 * (r : ℝ) * (m : ℝ) * (2 : ℝ) ^ L / ε₀ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (8 * (r : ℝ) * (m : ℝ) * (2 : ℝ) ^ L / ε₀) ≤ n))
  have hred_le := red_edges_localized_in_X hk hkr (by omega) col hBG hGfree hmax hmin A rfl hε₁_pos
    hn_pos ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    L rfl hn_pig (fun i => (hW_size i).2.2) hes_lower
  exact ⟨G, B, hBG, hGfree, hred_le, hmax⟩

end GerbnerH1

theorem OMA.solution : OMA.R_arxiv_2301_01137_R1.H1 :=
  GerbnerH1.gerbner_H1_main
