import OMAStatements.S_mo_392146
import Mathlib
open OMA.S_mo_392146 Finset Matrix

theorem hadd {p n : ℕ} (D D' : Input p n) (x u) : selected (D + D') x *ᵥ u = selected D x *ᵥ u + selected D' x *ᵥ u := by
  rw [← add_mulVec]; congr; ext; simp only [selected, Prod.fst_add, Prod.snd_add, Matrix.add_apply]; split_ifs <;> ring

theorem hE {p n : ℕ} (a b e u : Fin (n+1) → ZMod p) (x) : selected (vecMulVec a e, vecMulVec b e) x *ᵥ u = fun r => (a r + if x r then b r else 0) * (e ⬝ᵥ u) := by
  ext r
  simp [selected, mulVec, vecMulVec, dotProduct, mul_sum]
  congr! 1; split_ifs <;> ring

theorem key {p n : ℕ} [Fact p.Prime] (x x' : Assignment n) (u u' : Fin (n+1) → ZMod p) {W : Type} [Fintype W] (E : W → Input p n) (h : ∀ c, selected (E c) x *ᵥ u = 0)
    (hj : Function.Injective fun c => selected (E c) x' *ᵥ u') :
      Fintype.card W * #{D : Input p n | selected D x *ᵥ u = 0 ∧ selected D x' *ᵥ u' = 0} ≤ #{D : Input p n | selected D x *ᵥ u = 0} := by
    rw [← card_univ, ← card_product]
    refine card_le_card_of_injOn (fun z => z.2 + E z.1) ?_ ?_
    · intro z; simp +contextual [h, hadd]
    · intro a ha b hb hab
      have h := congr_arg (selected · x' *ᵥ u') hab
      simp [hadd] at ha hb h
      have := hj (by simpa [ha, hb] using h : selected (E a.1) x' *ᵥ u' = selected (E b.1) x' *ᵥ u')
      ext1
      · exact this
      · simpa [this] using hab

theorem h1 {p n : ℕ} [Fact p.Prime] (x : Assignment n) (v : Fin n → ZMod p) :
    Fintype.card (Input p n) ≤ #{D : Input p n | selected D x *ᵥ vecCons 1 v = 0} * p ^ (n+1) := by
  have := card_le_mul_card_image_of_maps_to (s := univ) (t := univ) (f := fun D : Input p n => selected D x *ᵥ vecCons 1 v) (by simp) #{D : Input p n | selected D x *ᵥ vecCons 1 v = 0} fun b _ => card_le_card_of_injOn (· + ((vecMulVec (-b) (vecCons 1 0), vecMulVec 0 (vecCons 1 0)) : Input p n)) ?_ (add_left_injective _).injOn
  · simpa [ZMod.card] using this
  · intro D hD
    simp at hD
    rw [mem_coe, mem_filter_univ, hadd, hE, hD]
    ext; simp

theorem h2 {p n : ℕ} [Fact p.Prime] (x x' : Assignment n) (v v' : Fin n → ZMod p) (h : v ≠ v') :
      p ^ (n+1) * #{D : Input p n | selected D x *ᵥ vecCons 1 v = 0 ∧ selected D x' *ᵥ vecCons 1 v' = 0} ≤ #{D : Input p n | selected D x *ᵥ vecCons 1 v = 0} := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    convert key x x' (vecCons 1 v) (vecCons 1 v') (fun c : Fin (n+1) → ZMod p => (vecMulVec c (vecCons (-v l) (Pi.single l 1)), vecMulVec 0 (vecCons (-v l) (Pi.single l 1)))) ?_ ?_
    · simp [ZMod.card]
    · intro c; ext r; simp only [hE]; simp
    · intro c d h; ext r; have := congr_fun h r; simp only [hE] at this; simp at this; have := sub_ne_zero.2 hl; grind

theorem h3 {p n : ℕ} [Fact p.Prime] (x x' : Assignment n) (v : Fin n → ZMod p) (h : x ≠ x') :
      p * #{D : Input p n | selected D x *ᵥ vecCons 1 v = 0 ∧ selected D x' *ᵥ vecCons 1 v = 0} ≤ #{D : Input p n | selected D x *ᵥ vecCons 1 v = 0} := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    convert key x x' (vecCons 1 v) (vecCons 1 v) (fun c : ZMod p => (vecMulVec (fun r => if r = l ∧ x l then -c else 0) (vecCons 1 0), vecMulVec (Pi.single l c) (vecCons 1 0))) ?_ ?_
    · simp [ZMod.card]
    · intro c; ext r; simp only [hE]; simp [Pi.single_apply]; grind
    · intro c d h; have := congr_fun h l; simp only [hE] at this; simp at this; grind

theorem OMA.solution : type_of% @OMA.S_mo_392146.main := by
  classical
  intro p n _ hp
  refine ⟨?_, fun S hS => ?_⟩
  · simpa using exists_subset_card_eq (s := (univ : Finset (Assignment n))) (n := p) (by simpa)
  let f (i : S × (Fin n → ZMod p)) (D : Input p n) := selected D i.1 *ᵥ vecCons 1 i.2
  have hp0 : 0 < p := Nat.pos_of_neZero p
  -- second moment
  have h4 i : ∑ j, #{D | f i D = 0 ∧ f j D = 0} ≤ 3 * #{D | f i D = 0} := by
    have h5 j : p ^ (n+1) * #{D | f i D = 0 ∧ f j D = 0} ≤ #{D | f i D = 0} * (1 + if i.2 = j.2 then p ^ n + if i.1 = j.1 then p ^ (n+1) else 0 else 0) := by
      by_cases h : i.2 = j.2
      · by_cases h' : i.1 = j.1
        · obtain rfl : i = j := Prod.ext h' h
          simp; nlinarith [Nat.zero_le (#{D | f i D = 0} * p ^ n)]
        · have := h3 i.1 j.1 i.2 (fun h => h' (Subtype.ext h))
          simp only [f, ← h, h', if_true, if_false]
          calc _ = p ^ n * (p * _) := by rw [pow_succ, mul_assoc]
            _ ≤ p ^ n * _ := Nat.mul_le_mul_left _ this
            _ ≤ _ := by nlinarith
      · simpa [h] using h2 i.1 j.1 i.2 j.2 h
    have h6 := sum_le_sum fun j (_ : j ∈ univ) => h5 j
    rw [← mul_sum, ← mul_sum] at h6
    have h7 : ∑ j : S × (Fin n → ZMod p), (1 + if i.2 = j.2 then p ^ n + if i.1 = j.1 then p ^ (n+1) else 0 else 0) = 3 * p ^ (n+1) := by
      simp [Fintype.sum_prod_type, sum_add_distrib, hS, ZMod.card]; ring
    rw [h7] at h6
    have : 0 < p ^ (n+1) := by positivity
    nlinarith
  have h8 : Fintype.card (Input p n) ≤ ∑ i, #{D | f i D = 0} := by
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset (S × (Fin n → ZMod p)))) => h1 i.1 i.2
    rw [← sum_mul, sum_const, card_univ] at this
    simp only [Fintype.card_prod S, Fintype.card_coe, hS, ZMod.card, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at this
    rw [mul_comm, ← pow_succ'] at this
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  -- pointwise
  have h9 (D : Input p n) : 6 * #{i | f i D = 0} ≤ 9 * (if ∃ x ∈ S, (selected D x).det = 0 then 1 else 0) + #{i | f i D = 0} * #{i | f i D = 0} := by
    split_ifs with h
    · have := sq_nonneg ((#{i | f i D = 0} : ℤ) - 3)
      zify; nlinarith
    · have : ({i | f i D = 0} : Finset _) = ∅ := filter_eq_empty_iff.2 fun {i} _ hi => h ⟨i.1, i.1.2, exists_mulVec_eq_zero_iff.1 ⟨vecCons 1 i.2, fun h => by simpa using congr_fun h 0, hi⟩⟩
      simp [this]
  have h10 := sum_le_sum fun D (_ : D ∈ univ) => h9 D
  have h11 : ∑ D, #{i | f i D = 0} = ∑ i, #{D | f i D = 0} := by
    simp only [card_filter]; exact sum_comm
  have h12 : ∑ D, #{i | f i D = 0} * #{i | f i D = 0} = ∑ i, ∑ j, #{D | f i D = 0 ∧ f j D = 0} := by
    simp only [card_filter, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun D _ => ?_
    split_ifs <;> simp_all
  rw [← mul_sum, sum_add_distrib, h11, h12, ← mul_sum] at h10
  have h13 := sum_le_sum fun i (_ : i ∈ univ) => h4 i
  rw [← mul_sum] at h13
  rw [success, le_div_iff₀ (by simp)]
  have : Fintype.card (Input p n) ≤ 3 * ∑ D : Input p n, if ∃ x ∈ S, (selected D x).det = 0 then 1 else 0 := by omega
  have h14 : (Fintype.card (Input p n) : ℝ) ≤ 3 * ∑ D : Input p n, if ∃ x ∈ S, (selected D x).det = 0 then 1 else 0 := by exact_mod_cast this
  linarith
