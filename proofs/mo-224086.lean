import OMAStatements.S_mo_224086

open OMA.S_mo_224086 OMA.S_mo_224086.WordTest
open scoped commutatorElement BigOperators

namespace OMA.P_mo_224086

variable {G : Type} [Group G] {S : Finset G}

lemma sample_pos (hS : S.Nonempty) : 0 < ((S ×ˢ S).card : ℝ) := by
  rw [Finset.card_product, Nat.cast_mul]
  exact mul_pos (Nat.cast_pos.mpr hS.card_pos) (Nat.cast_pos.mpr hS.card_pos)

lemma disjoint_bound (hS : S.Nonempty) (n : ℕ) (A B : Set G)
    (h : ∀ g ∈ A, g ∉ B) : prob S n A + prob S n B ≤ 1 := by
  classical
  induction n generalizing A B with
  | zero =>
    by_cases ha : (1 : G) ∈ A
    · simp [prob, ha, h 1 ha]
    · by_cases hb : (1 : G) ∈ B <;> simp [prob, ha, hb]
  | succ n ih =>
    rw [prob, prob, ← add_div, ← Finset.sum_add_distrib]
    apply (div_le_iff₀ (sample_pos hS)).2
    rw [one_mul]
    calc
      _ ≤ ∑ p ∈ S ×ˢ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact ih _ _ (fun g hg => h _ hg)
      _ = _ := by simp

lemma shift_eq (K : Subgroup G) {t : G} (ht : t ∈ K) :
    {g : G | g * t ∈ (K : Set G)} = (K : Set G) := by
  ext g
  exact K.mul_mem_cancel_right ht

lemma passes_iff (hS : S.Nonempty) (K : Subgroup G) :
    passes S K ↔ ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ K := by
  classical
  constructor
  · rintro ⟨c, hc, bound⟩ x hx y hy
    by_contra hxy
    let D : ℝ := ((S ×ˢ S).card : ℝ)
    have hd : 0 < D := sample_pos hS
    have he : 0 < 2 * c - 1 := by linarith
    let δ : ℝ := (2 * c - 1) / D
    have hδ : 0 < δ := div_pos he hd
    have hδD : δ * D = 2 * c - 1 := div_mul_cancel₀ _ hd.ne'
    have hp : (x, y) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hx, hy⟩
    have drop (n : ℕ) : prob S (n + 1) K ≤ prob S n K - δ := by
      let gap (p : G × G) := prob S n K - prob S n {g | g * ⁅p.1, p.2⁆ ∈ (K : Set G)}
      have off (p : G × G) (ht : ⁅p.1, p.2⁆ ∉ K) : 2 * c - 1 ≤ gap p := by
        have hdis := disjoint_bound hS n (K : Set G) {g | g * ⁅p.1, p.2⁆ ∈ (K : Set G)}
          (fun g hg hgt => ht (by
            change g * ⁅p.1, p.2⁆ ∈ K at hgt
            simpa using K.mul_mem (K.inv_mem hg) hgt))
        dsimp [gap]
        linarith [bound n]
      have gap_nonneg (p : G × G) : 0 ≤ gap p := by
        by_cases ht : ⁅p.1, p.2⁆ ∈ K
        · simp only [gap, shift_eq K ht, sub_self, le_refl]
        · exact he.le.trans (off p ht)
      have hsum := (off (x, y) hxy).trans
        (Finset.single_le_sum (f := gap) (fun p _ => gap_nonneg p) hp)
      simp only [gap, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      rw [prob]
      change _ / D ≤ _
      apply (div_le_iff₀ hd).2
      rw [sub_mul, hδD, mul_comm (prob S n K) D]
      exact le_sub_comm.mp hsum
    have upper (n : ℕ) : prob S n K ≤ 1 - (n : ℝ) * δ := by
      induction n with
      | zero => simp [prob, K.one_mem]
      | succ n ih =>
        push_cast
        linarith [drop n]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn' := (div_lt_iff₀ hδ).1 hn
    linarith [upper n, bound n]
  · intro h
    refine ⟨1, by norm_num, fun n => ?_⟩
    suffices prob S n K = 1 by simp [this]
    induction n with
    | zero => simp [prob, K.one_mem]
    | succ n ih =>
      rw [prob]
      have hsum : (∑ p ∈ S ×ˢ S, prob S n {g | g * ⁅p.1, p.2⁆ ∈ (K : Set G)}) =
          ∑ p ∈ S ×ˢ S, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
        rw [shift_eq K (h _ h₁ _ h₂), ih]
      rw [hsum]
      simpa using div_self (sample_pos hS).ne'

lemma step_eq (H : Subgroup G) : step H = ⁅H, H⁆ := by
  classical
  apply le_antisymm
  · apply sInf_le
    intro S hS hSH
    exact (passes_iff hS _).2 fun x hx y hy =>
      Subgroup.commutator_mem_commutator (hSH hx) (hSH hy)
  · apply le_sInf
    intro K hK
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    let S : Finset G := {x, y}
    have hS : S.Nonempty := ⟨x, by simp [S]⟩
    have hSH : (↑S : Set G) ⊆ H := by
      intro z hz
      have hz' : z = x ∨ z = y := by simpa [S] using hz
      rcases hz' with rfl | rfl
      · exact hx
      · exact hy
    exact (passes_iff hS K).1 (hK S hS hSH) x (by simp [S]) y (by simp [S])

end OMA.P_mo_224086

open OMA.P_mo_224086

theorem OMA.solution : type_of% @OMA.S_mo_224086.main := by
  intro G inst
  have hs (a : Ordinal.{0}) : series (step (G := G)) a = derived G a := by
    refine Ordinal.limitRecOn a ?_ (fun b ih => ?_) (fun b hb ih => ?_)
    · simp [series, derived]
    · simpa only [derived, series, Ordinal.limitRecOn_add_one, step_eq]
    · unfold derived series
      rw [Ordinal.limitRecOn_limit _ _ _ _ hb, Ordinal.limitRecOn_limit _ _ _ _ hb]
      exact congrArg iInf (funext fun i => ih i.val i.property)
  exact ⟨fun S hS K => passes_iff hS K, hs, by simp only [hypoabelian, hs]⟩
