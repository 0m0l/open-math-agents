import OMAStatements.S_mo_296623
import Mathlib

open OMA.S_mo_296623

theorem mo296623_rank_nonneg (a b : ℕ) (π : Equiv.Perm (Fin (a + b))) : 0 ≤ rankKS a b π := by
  unfold rankKS
  exact Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin (a + b + 1))) (abs_nonneg _)

theorem mo296623_rank_le_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (π : Equiv.Perm (Fin (a + b))) : rankKS a b π ≤ 1 := by
  unfold rankKS
  apply Finset.sup'_le
  intro k _
  set p := ((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ)
  set q := ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ)
  have hcard : ∀ (m : ℕ) (t : Finset (Fin m)), (t.card : ℝ) ≤ m := by
    intro m t
    have := Finset.card_le_univ t
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hp : p ≤ a := hcard a _
  have hq : q ≤ b := hcard b _
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : p / a ≤ 1 := by rw [div_le_one ha']; exact hp
  have h2 : q / b ≤ 1 := by rw [div_le_one hb']; exact hq
  have h3 : 0 ≤ p / a := div_nonneg (by positivity) ha'.le
  have h4 : 0 ≤ q / b := div_nonneg (by positivity) hb'.le
  rw [abs_le]; constructor <;> linarith

theorem mo296623_rank_id (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    1 ≤ rankKS a b (Equiv.refl _) := by
  unfold rankKS
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨a, by omega⟩ : Fin (a + b + 1))))
  have e1 : (Finset.univ.filter fun i : Fin a =>
      ((Equiv.refl (Fin (a + b))) (i.castAdd b)).val < a) = Finset.univ := by
    ext i; simp
  have e2 : (Finset.univ.filter fun j : Fin b =>
      ((Equiv.refl (Fin (a + b))) (j.natAdd a)).val < a) = ∅ := by
    ext j; simp
  simp only [e1, e2, Finset.card_univ, Fintype.card_fin, Finset.card_empty, Nat.cast_zero,
    zero_div, sub_zero]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [div_self ha', abs_one]

theorem mo296623_max_iff (a b n : ℕ) (hn : 0 < n) (ω : Fin n → Equiv.Perm (Fin (a + b)))
    (x : ℝ) : maxKS a b n ω ≤ x ↔ ∀ i, rankKS a b (ω i) ≤ x := by
  unfold maxKS
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have := h (Fin.castSucc i) (Finset.mem_univ _)
    simpa [Fin.castSucc] using this
  · intro h i _
    split_ifs with hi
    · exact h _
    · exact le_trans (mo296623_rank_nonneg a b _) (h ⟨0, hn⟩)

theorem OMA.solution : type_of% @OMA.S_mo_296623.main := by
  intro a b ha hb
  have hpart : ∀ n : ℕ, 0 < n → ∀ x : ℝ,
      ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x).card : ℝ) /
        Fintype.card (Fin n → Equiv.Perm (Fin (a+b))) =
      (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (a+b)))) ^ n := by
    intro n hn x
    have e : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x) =
        Fintype.piFinset (fun _ => Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) =>
          rankKS a b π ≤ x) := by
      ext ω
      simp [mo296623_max_iff a b n hn, Fintype.mem_piFinset]
    rw [e, Fintype.card_piFinset, Fintype.card_fun, div_pow]
    simp
  refine ⟨hpart, ?_⟩
  intro x
  apply Filter.Tendsto.congr' (f₁ := fun n : ℕ =>
    (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (a+b)))) ^ n)
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact (hpart n hn x).symm
  set r := (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (a+b)))) with hr
  have hcpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (a+b))) := by
    exact_mod_cast Fintype.card_pos
  split_ifs with hx
  · have hlt : r < 1 := by
      rw [hr, div_lt_one hcpos]
      have hss : (Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x) ⊂
          Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro h
        have := (Finset.ext_iff.mp h (Equiv.refl _)).mpr (Finset.mem_univ _)
        rw [Finset.mem_filter] at this
        linarith [this.2, mo296623_rank_id a b ha hb]
      have := Finset.card_lt_card hss
      rw [Finset.card_univ] at this
      exact_mod_cast this
    have hnn : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hcpos.le
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
  · have hone : r = 1 := by
      rw [hr, div_eq_one_iff_eq hcpos.ne']
      have : (Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x) =
          Finset.univ := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_trans (mo296623_rank_le_one a b ha hb π) (not_lt.mp hx)
      rw [this, Finset.card_univ]
    rw [hone]
    simp
