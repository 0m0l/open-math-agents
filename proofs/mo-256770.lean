import OMAStatements.S_mo_256770

open OMA.S_mo_256770

namespace OMA.S_mo_256770.Helpers

variable {N : ℕ} {x y : Fin N → Bool} {j k : ℕ}

lemma mem_cyl : y ∈ cylinder k x ↔ ∀ i : Fin N, i.val < k → y i = x i := by
  simp [cylinder]

lemma self_mem (k : ℕ) (x : Fin N → Bool) : x ∈ cylinder k x :=
  mem_cyl.mpr fun _ _ => rfl

lemma card_pos (k : ℕ) (x : Fin N → Bool) : (0 : ℝ) < (cylinder k x).card :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, self_mem k x⟩)

lemma same_cyl (hj : j ≤ k) (hy : y ∈ cylinder k x) :
    cylinder j y = cylinder j x := by
  ext z
  rw [mem_cyl, mem_cyl]
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [mem_cyl.mp hy i (hi.trans_le hj)]

lemma top_cyl (x : Fin N → Bool) : cylinder N x = {x} := by
  ext y
  rw [mem_cyl, Finset.mem_singleton]
  exact ⟨fun h => funext fun i => h i i.isLt, by rintro rfl i _; rfl⟩

lemma top_avg (u : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    condExp u N x = u x := by
  simp [condExp, top_cyl]

lemma parent_card (hk : k < N) (x : Fin N → Bool) :
    (cylinder k x).card ≤ 2 * (cylinder (k + 1) x).card := by
  let i : Fin N := ⟨k, hk⟩
  let p := fun y : Fin N → Bool => (y i, fun j => if j = i then x j else y j)
  have h : (cylinder k x).card ≤
      ((Finset.univ : Finset Bool) ×ˢ cylinder (k + 1) x).card := by
    apply Finset.card_le_card_of_injOn p
    · intro y hy
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_cyl.mpr ?_⟩
      intro j hj
      change (if j = i then x j else y j) = x j
      split
      · rfl
      · next hji =>
          apply mem_cyl.mp hy j
          have hne : j.val ≠ k := fun he => hji (Fin.ext he)
          omega
    · intro y _ z _ he
      funext j
      by_cases hj : j = i
      · subst j
        exact congrArg Prod.fst he
      · simpa [p, hj] using congrFun (congrArg Prod.snd he) j
  simpa [Finset.card_product] using h

variable (f : (Fin N → Bool) → ℝ) (l : ℝ)

lemma before (hk : k ≤ N) (ht : k < stoppingTime f l x) :
    condExp (fun z => |f z|) k x ≤ l := by
  classical
  by_contra! h
  have hex : ∃ m ≤ N, l < condExp (fun z => |f z|) m x := ⟨k, hk, h⟩
  unfold stoppingTime at ht
  rw [dif_pos hex] at ht
  exact (Nat.find_min hex ht) ⟨hk, h⟩

lemma hit (ht : stoppingTime f l x ≤ N) :
    l < condExp (fun z => |f z|) (stoppingTime f l x) x := by
  classical
  unfold stoppingTime at ht ⊢
  by_cases h : ∃ k ≤ N, l < condExp (fun z => |f z|) k x
  · rw [dif_pos h]
    exact (Nat.find_spec h).2
  · rw [dif_neg h] at ht
    omega

lemma same_time (ht : stoppingTime f l x ≤ N)
    (hy : y ∈ cylinder (stoppingTime f l x) x) :
    stoppingTime f l y = stoppingTime f l x := by
  have he (j : ℕ) (hj : j ≤ stoppingTime f l x) :
      condExp (fun z => |f z|) j y = condExp (fun z => |f z|) j x := by
    simp only [condExp, same_cyl hj hy]
  apply le_antisymm
  · by_contra! h
    have hu := before f l ht h
    rw [he _ le_rfl] at hu
    exact (hit f l ht).not_ge hu
  · by_contra! h
    have hn := h.le.trans ht
    have hu := hit f l hn
    rw [he _ h.le] at hu
    exact hu.not_ge (before f l hn h)

lemma same_cell (hy : y ∈ cylinder (min (stoppingTime f l x) N) x) :
    cylinder (min (stoppingTime f l y) N) y =
      cylinder (min (stoppingTime f l x) N) x := by
  by_cases ht : stoppingTime f l x ≤ N
  · rw [min_eq_left ht] at hy
    rw [same_time f l ht hy, min_eq_left ht]
    exact same_cyl le_rfl hy
  · rw [min_eq_right (not_le.mp ht).le, top_cyl, Finset.mem_singleton] at hy
    subst y
    rfl

lemma avg_bound (hl : 0 < l) (h0 : expectation (fun z => |f z|) ≤ l)
    (x : Fin N → Bool) :
    condExp (fun z => |f z|) (min (stoppingTime f l x) N) x ≤ 2 * l := by
  by_cases ht : stoppingTime f l x ≤ N
  · rw [min_eq_left ht]
    have hh := hit f l ht
    cases he : stoppingTime f l x with
    | zero =>
      rw [he] at hh
      have hz : cylinder 0 x = Finset.univ := by ext; simp [cylinder]
      simp only [condExp, hz, Finset.card_univ] at hh
      exact False.elim (hh.not_ge h0)
    | succ k =>
      rw [he] at ht
      have hp := before f l (x := x) (k := k) (by omega) (by omega)
      rw [condExp, div_le_iff₀ (card_pos k x)] at hp
      rw [condExp, div_le_iff₀ (card_pos (k + 1) x)]
      have hs : cylinder (k + 1) x ⊆ cylinder k x := by
        intro y hy
        exact mem_cyl.mpr fun i hi => mem_cyl.mp hy i (by omega)
      have hc : ((cylinder k x).card : ℝ) ≤ 2 * (cylinder (k + 1) x).card := by
        exact_mod_cast parent_card ht x
      calc
        _ ≤ ∑ y ∈ cylinder k x, |f y| :=
          Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
        _ ≤ l * (cylinder k x).card := hp
        _ ≤ l * (2 * (cylinder (k + 1) x).card) := mul_le_mul_of_nonneg_left hc hl.le
        _ = _ := by ring
  · rw [min_eq_right (not_le.mp ht).le]
    exact (before f l le_rfl (not_le.mp ht)).trans (by linarith)

lemma sum_cells {α : Type} [Fintype α] [DecidableEq α] (C : α → Finset α)
    (hs : ∀ x, x ∈ C x) (he : ∀ x, ∀ y ∈ C x, C y = C x)
    (u v : α → ℝ) (h : ∀ x, ∑ y ∈ C x, u y = ∑ y ∈ C x, v y) :
    ∑ y, u y = ∑ y, v y := by
  have hm : ∀ x ∈ (Finset.univ : Finset α), C x ∈ Finset.univ.image C :=
    fun x hx => Finset.mem_image_of_mem C hx
  rw [← Finset.sum_fiberwise_of_maps_to hm u, ← Finset.sum_fiberwise_of_maps_to hm v]
  refine Finset.sum_congr rfl ?_
  intro s hs'
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs'
  have hf : Finset.univ.filter (fun y => C y = C x) = C x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hy => hy ▸ hs y, he x y⟩
  rw [hf]
  exact h x

end OMA.S_mo_256770.Helpers

open OMA.S_mo_256770.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_256770.main := by
  classical
  intro N f l hl h0 τ g b B
  let C := fun x => cylinder (min (τ x) N) x
  let a := fun x => condExp (fun y => |f y|) (min (τ x) N) x
  have hc (x) : (0 : ℝ) < (C x).card := card_pos _ _
  have he (x) (y) (hy : y ∈ C x) : C y = C x := same_cell f l hy
  have havg (u : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
      ∑ y ∈ C x, condExp u (min (τ y) N) y = ∑ y ∈ C x, u y := by
    calc
      _ = ∑ _y ∈ C x, ((∑ z ∈ C x, u z) / ((C x).card : ℝ)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        change (∑ z ∈ C y, u z) / ((C y).card : ℝ) = _
        rw [he x y hy]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (hc x).ne']
  have ha : ∑ x, a x = ∑ x, |f x| :=
    sum_cells C (fun x => self_mem _ _) he a (fun x => |f x|) (havg (fun z => |f z|))
  have hg (x) : |g x| ≤ a x := by
    change |(∑ y ∈ C x, f y) / ((C x).card : ℝ)| ≤
      (∑ y ∈ C x, |f y|) / ((C x).card : ℝ)
    rw [abs_div, abs_of_pos (hc x)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hc x).le
  have ht : ∑ x, |g x| ≤ ∑ x, |f x| :=
    (Finset.sum_le_sum fun x _ => hg x).trans_eq ha
  have hcard : (0 : ℝ) ≤ Fintype.card (Fin N → Bool) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, div_le_div_of_nonneg_right ht hcard, ?_⟩
  · intro x
    change f x = g x + (f x - g x)
    ring
  · intro x
    exact (hg x).trans (avg_bound f l hl h0 x)
  · intro x hx
    have hn : N < τ x := lt_of_not_ge fun h =>
      hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    change f x - condExp f (min (τ x) N) x = 0
    rw [min_eq_right hn.le, top_avg, sub_self]
  · rw [expectation, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hcard
    calc
      _ = ∑ _x ∈ B, l := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ B, a x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' : τ x ≤ N := (Finset.mem_filter.mp hx).2
        change l ≤ condExp (fun y => |f y|) (min (τ x) N) x
        rw [min_eq_left hx']
        exact (hit f l hx').le
      _ ≤ ∑ x, a x := Finset.sum_le_univ_sum_of_nonneg fun x => (abs_nonneg _).trans (hg x)
      _ = _ := ha
  · intro x hx
    have hx' : τ x ≤ N := (Finset.mem_filter.mp hx).2
    have hs : ∑ y ∈ C x, g y = ∑ y ∈ C x, f y := havg f x
    have hC : C x = cylinder (τ x) x := by simp only [C, min_eq_left hx']
    change (∑ y ∈ cylinder (τ x) x, (f y - g y)) / ((cylinder (τ x) x).card : ℝ) = 0
    rw [← hC, Finset.sum_sub_distrib, hs, sub_self, zero_div]
  · rw [expectation, expectation, ← mul_div_assoc, two_mul]
    apply div_le_div_of_nonneg_right _ hcard
    calc
      _ ≤ ∑ x, (|f x| + |g x|) := Finset.sum_le_sum fun x _ => abs_sub (f x) (g x)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl ht
