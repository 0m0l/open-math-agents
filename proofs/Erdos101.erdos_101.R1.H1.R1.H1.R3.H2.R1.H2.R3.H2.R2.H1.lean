import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3_H2_R2

/-! Double counting and Cauchy-Schwarz for common neighbors.
The imported reduction is from lefttosolve2/open-math-agents main, Apache-2.0.
-/

open scoped BigOperators Classical

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3_H2_R2.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3_H2_R2.H1
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (6000 / η ^ 2)
  refine ⟨N, ?_⟩
  intro W T hsize hdis hdense _hcolor
  let S := W.attach
  let n : ℝ := W.card
  let L : ℝ := η ^ 2 / 6000 * n
  have hSn : (S.card : ℝ) = n := by simp [S, n]
  have hsizeR : (N : ℝ) ≤ n := by
    change (N : ℝ) ≤ (W.card : ℝ)
    exact_mod_cast hsize
  have hnlarge : 6000 / η ^ 2 < n := hN.trans_le hsizeR
  have hη2 : 0 < η ^ 2 := pow_pos hη 2
  have hn : 0 < n := lt_trans (by positivity) hnlarge
  have hL : 1 ≤ L := by
    have hh := (div_lt_iff₀ hη2).mp hnlarge
    dsimp only [L]
    nlinarith only [hh]
  let R : W → W → Prop := fun x y => ∃ z : W, (x, y, z) ∈ T
  let A : W → W → ℝ := fun x y => if R x y then 1 else 0
  let d : W → ℝ := fun y => ∑ x ∈ S, A x y
  let K : W → W → ℝ := fun x x' => ∑ y ∈ S, A x y * A x' y
  let E : Finset (W × W) := T.image (fun e => (e.1, e.2.1))
  have hEcard : E.card = T.card := by
    dsimp only [E]
    apply Finset.card_image_of_injOn
    rintro ⟨a,b,c⟩ ha ⟨a',b',c'⟩ hb he
    change (a,b) = (a',b') at he
    have h₁ : a = a' := congrArg Prod.fst he
    have h₂ : b = b' := congrArg Prod.snd he
    subst a'
    subst b'
    have h₃ : c = c' := hdis.inj₂ ha hb
    subst c'
    rfl
  have hE : E = (S ×ˢ S).filter (fun p => R p.1 p.2) := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro hp
      change (x,y) ∈ T.image (fun e => (e.1,e.2.1)) at hp
      obtain ⟨⟨a,b,z⟩, ht, he⟩ := Finset.mem_image.mp hp
      change (a,b) = (x,y) at he
      have ha : a = x := congrArg Prod.fst he
      have hb : b = y := congrArg Prod.snd he
      subst a
      subst b
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨by simp [S], by simp [S]⟩, ⟨z,ht⟩⟩
    · intro hp
      obtain ⟨z,hz⟩ := (Finset.mem_filter.mp hp).2
      change (x,y) ∈ T.image (fun e => (e.1,e.2.1))
      exact Finset.mem_image.mpr ⟨(x,y,z), hz, rfl⟩
  have hmass : (∑ y ∈ S, d y) = (T.card : ℝ) := by
    calc
      (∑ y ∈ S, d y) = ∑ x ∈ S, ∑ y ∈ S, A x y := by
        dsimp only [d]
        exact Finset.sum_comm
      _ = ∑ p ∈ S ×ˢ S, (if R p.1 p.2 then (1 : ℝ) else 0) := by
        rw [Finset.sum_product]
      _ = (E.card : ℝ) := by
        rw [hE, Finset.sum_boole]
      _ = (T.card : ℝ) := by rw [hEcard]
  have hK (x x' : W) :
      K x x' = ((S.filter (fun y => R x y ∧ R x' y)).card : ℝ) := by
    calc
      K x x' = ∑ y ∈ S, (if R x y ∧ R x' y then (1 : ℝ) else 0) := by
        dsimp only [K]
        apply Finset.sum_congr rfl
        intro y hy
        by_cases h : R x y <;> by_cases h' : R x' y <;> simp [A, h, h']
      _ = _ := Finset.sum_boole _ _
  have hKle (x x' : W) : K x x' ≤ n := by
    rw [hK]
    have hh : (S.filter (fun y => R x y ∧ R x' y)).card ≤ W.card := by
      calc
        _ ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = W.card := by simp [S]
    change ((S.filter (fun y => R x y ∧ R x' y)).card : ℝ) ≤ (W.card : ℝ)
    exact_mod_cast hh
  have hcount : (∑ x ∈ S, ∑ x' ∈ S, K x x') = ∑ y ∈ S, d y ^ 2 := by
    dsimp only [K, d]
    calc
      (∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ S, A x y * A x' y) =
          ∑ x ∈ S, ∑ y ∈ S, ∑ x' ∈ S, A x y * A x' y := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Finset.sum_comm
      _ = ∑ y ∈ S, ∑ x ∈ S, ∑ x' ∈ S, A x y * A x' y := Finset.sum_comm
      _ = ∑ y ∈ S, (∑ x ∈ S, A x y) ^ 2 := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [pow_two, Finset.sum_mul_sum]
  by_contra hbad
  have hpoint (x x' : W) : K x x' ≤ L + (if x' = x then n else 0) := by
    by_cases he : x' = x
    · rw [if_pos he]
      linarith only [hKle x x', hL]
    · have hh : ¬ L ≤ K x x' := by
        intro hk
        apply hbad
        refine ⟨x, x', Ne.symm he, ?_⟩
        rw [hK] at hk
        simpa only [L, n, S, R] using hk
      simpa [he] using (lt_of_not_ge hh).le
  have hinner (x : W) (hx : x ∈ S) :
      (∑ x' ∈ S, (L + (if x' = x then n else 0))) = n * L + n := by
    have hs : (∑ x' ∈ S, (if x' = x then n else 0)) = n := by
      calc
        _ = (if x = x then n else 0) :=
          Finset.sum_eq_single_of_mem x hx (fun b hb hne => if_neg hne)
        _ = n := by simp
    rw [Finset.sum_add_distrib, hs, Finset.sum_const, nsmul_eq_mul, hSn]
  have hupper : (∑ x ∈ S, ∑ x' ∈ S, K x x') ≤ n * (n * L + n) := by
    calc
      _ ≤ ∑ x ∈ S, ∑ x' ∈ S, (L + (if x' = x then n else 0)) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro x' hx'
        exact hpoint x x'
      _ = ∑ x ∈ S, (n * L + n) := Finset.sum_congr rfl hinner
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hSn]
  have hcs : (∑ y ∈ S, d y) ^ 2 ≤ n * ∑ y ∈ S, d y ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hSn] using
      (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) d)
  rw [hmass, ← hcount] at hcs
  have hd : (η / 54) * n ^ 2 ≤ (T.card : ℝ) := hdense
  have hd0 : 0 ≤ (η / 54) * n ^ 2 := by positivity
  have hsq : ((η / 54) * n ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 := by
    have hh := mul_le_mul hd hd (by exact hd0) (by positivity : 0 ≤ (T.card : ℝ))
    simpa only [pow_two] using hh
  have hlo : ((η / 54) * n ^ 2) ^ 2 ≤ n * (n * (n * L + n)) :=
    hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left hupper hn.le))
  have hnl : n ≤ n * L := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hL hn.le)
  have hadd : n * L + n ≤ n * L + n * L :=
    add_le_add (le_refl (n * L)) hnl
  have hu : n * (n * (n * L + n)) ≤ n * (n * (n * L + n * L)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hadd hn.le) hn.le
  have hstrict : n * (n * (n * L + n * L)) < ((η / 54) * n ^ 2) ^ 2 := by
    dsimp only [L]
    have hpos : 0 < η ^ 2 * n ^ 4 := by positivity
    nlinarith only [hpos]
  exact (not_lt_of_ge (hlo.trans hu)) hstrict
